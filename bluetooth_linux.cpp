#include <QApplication>
#include <QAction>
#include <QCursor>
#include <QDateTime>
#include <QDir>
#include <QElapsedTimer>
#include <QEvent>
#include <QFile>
#include <QFileInfo>
#include <QFont>
#include <QFontDatabase>
#include <QFontMetrics>
#include <QGuiApplication>
#include <QIcon>
#include <QKeyEvent>
#include <QLockFile>
#include <QMap>
#include <QMenu>
#include <QMouseEvent>
#include <QPainter>
#include <QPainterPath>
#include <QProcess>
#include <QRegularExpression>
#include <QScreen>
#include <QSettings>
#include <QStandardPaths>
#include <QStringConverter>
#include <QSystemTrayIcon>
#include <QTextStream>
#include <QTimer>
#include <QVector>
#include <QLinearGradient>
#include <QPointF>
#include <QRectF>
#include <QStringList>
#include <QWidget>
#include <QSysInfo>

#include <algorithm>
#include <cmath>
#include <functional>
#include <memory>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

// ---------------------------------------------------------------------------
// Data
// ---------------------------------------------------------------------------

struct Device {
    QString name;
    QString mac;
    bool connected = false;
};

static QString cleanAnsi(QString s) {
    static const QRegularExpression ansi(QStringLiteral("\\x1b\\[[0-9;]*m"));
    return s.remove(ansi);
}

static QString fontFamily() {
    static QString family;
    if (!family.isEmpty()) return family;
    const QStringList families = QFontDatabase::families();
    if (families.contains(QStringLiteral("Noto Sans CJK SC"))) family = QStringLiteral("Noto Sans CJK SC");
    else if (families.contains(QStringLiteral("Noto Sans CJK"))) family = QStringLiteral("Noto Sans CJK");
    else if (families.contains(QStringLiteral("WenQuanYi Micro Hei"))) family = QStringLiteral("WenQuanYi Micro Hei");
    else family = QStringLiteral("DejaVu Sans");
    return family;
}

// ---------------------------------------------------------------------------
// Bluetooth backend: uses the standard bluetoothctl CLI so there is no build
// dependency on Qt Bluetooth / BlueZ development headers.
// ---------------------------------------------------------------------------

class Bt : public QObject {
    Q_OBJECT
public:
    explicit Bt(QObject* parent = nullptr) : QObject(parent) {}

    bool known() const { return m_known; }
    bool powered() const { return m_powered; }
    bool scanning() const { return m_scanning; }

    QVector<Device> devices() const {
        QVector<Device> out;
        out.reserve(m_devices.size());
        for (const auto& d : m_devices) out.push_back(d);
        std::sort(out.begin(), out.end(), [](const Device& a, const Device& b) {
            if (a.connected != b.connected) return a.connected > b.connected;
            return QString::localeAwareCompare(a.name, b.name) < 0;
        });
        return out;
    }
    int hidden() const { return m_hidden; }

public slots:
    void refreshState() {
        run({QStringLiteral("show")}, [this](int code, const QString& out, const QString& err) {
            Q_UNUSED(err);
            if (code != 0) {
                m_known = false;
                emit stateChanged(false, false);
                return;
            }
            auto m = QRegularExpression(QStringLiteral("Powered:\\s*(yes|no)")).match(out);
            if (!m.hasMatch()) {
                m_known = false;
                emit stateChanged(false, false);
                return;
            }
            m_known = true;
            m_powered = (m.captured(1) == QStringLiteral("yes"));
            emit stateChanged(m_powered, true);
        });
    }

    void setPowered(bool on) {
        if (m_busy) return;
        m_busy = true;
        emit busyChanged(true);
        run({QStringLiteral("power"), on ? QStringLiteral("on") : QStringLiteral("off")},
            [this, on](int code, const QString& out, const QString& err) {
                m_busy = false;
                emit busyChanged(false);
                const QString text = out + QLatin1Char('\n') + err;
                if (code != 0 || text.contains(QStringLiteral("Failed"), Qt::CaseInsensitive)) {
                    emit failed(on ? QStringLiteral("打开蓝牙失败，请检查 BlueZ / 权限")
                                   : QStringLiteral("关闭蓝牙失败"));
                } else {
                    emit message(on ? QStringLiteral("蓝牙已开启") : QStringLiteral("蓝牙已关闭"));
                }
                refreshState();
                if (on) QTimer::singleShot(400, this, &Bt::startScan);
            });
    }

    void startScan() {
        if (m_scanning) return;
        if (!m_powered) {
            emit failed(QStringLiteral("请先打开蓝牙"));
            return;
        }
        if (m_scan) {
            m_scan->deleteLater();
            m_scan = nullptr;
        }
        m_scanning = true;
        m_scanDone = false;
        m_scanBuf.clear();
        m_devices.clear();
        m_hidden = 0;
        emit scanStarted();

        m_scan = new QProcess(this);
        m_scan->setProgram(QStringLiteral("bluetoothctl"));
        m_scan->setArguments({QStringLiteral("--timeout"), QStringLiteral("8"),
                              QStringLiteral("scan"), QStringLiteral("on")});
        connect(m_scan, &QProcess::readyReadStandardOutput, this, [this]() {
            if (!m_scan) return;
            m_scanBuf += QString::fromUtf8(m_scan->readAllStandardOutput());
            int nl;
            while ((nl = m_scanBuf.indexOf(QLatin1Char('\n'))) >= 0) {
                const QString line = m_scanBuf.left(nl);
                m_scanBuf.remove(0, nl + 1);
                parseScanLine(line);
            }
        });
        connect(m_scan, &QProcess::readyReadStandardError, this, [this]() {
            if (!m_scan) return;
            const QString s = QString::fromUtf8(m_scan->readAllStandardError());
            const auto lines = s.split(QLatin1Char('\n'));
            for (const auto& l : lines) if (!l.trimmed().isEmpty()) parseScanLine(l);
        });
        connect(m_scan, QOverload<int, QProcess::ExitStatus>::of(&QProcess::finished), this,
            [this](int, QProcess::ExitStatus) { finishScan(); });
        connect(m_scan, &QProcess::errorOccurred, this, [this](QProcess::ProcessError) {
            if (m_scanning) emit failed(QStringLiteral("无法启动 bluetoothctl，请安装 bluez"));
            finishScan();
        });
        m_scan->start();
        QTimer::singleShot(12000, this, [this]() {
            if (m_scan && m_scan->state() != QProcess::NotRunning) m_scan->kill();
        });
    }

    void connectDevice(const QString& mac) {
        emit message(QStringLiteral("正在连接 %1 …").arg(mac));
        run({QStringLiteral("connect"), mac}, [this, mac](int code, const QString& out, const QString& err) {
            const QString text = out + QLatin1Char('\n') + err;
            if (code == 0 && !text.contains(QStringLiteral("Failed"), Qt::CaseInsensitive) &&
                !text.contains(QStringLiteral("not available"), Qt::CaseInsensitive)) {
                emit message(QStringLiteral("已连接 %1").arg(mac));
                return;
            }
            run({QStringLiteral("pair"), mac}, [this, mac](int pcode, const QString& pout, const QString& perr) {
                const QString ptext = pout + QLatin1Char('\n') + perr;
                if (pcode != 0 && !ptext.contains(QStringLiteral("AlreadyExists"), Qt::CaseInsensitive)) {
                    emit failed(QStringLiteral("配对失败，请打开系统蓝牙设置完成配对"));
                    return;
                }
                run({QStringLiteral("connect"), mac}, [this](int ccode, const QString& cout, const QString& cerr) {
                    const QString ctext = cout + QLatin1Char('\n') + cerr;
                    if (ccode == 0 && !ctext.contains(QStringLiteral("Failed"), Qt::CaseInsensitive)) {
                        emit message(QStringLiteral("连接成功"));
                        QTimer::singleShot(500, this, &Bt::refreshState);
                    } else {
                        emit failed(QStringLiteral("连接失败，请确认设备处于配对模式"));
                    }
                });
            });
        });
    }

signals:
    void stateChanged(bool on, bool known);
    void scanStarted();
    void scanFinished();
    void busyChanged(bool busy);
    void message(const QString& text);
    void failed(const QString& text);

private:
    void run(const QStringList& args,
        std::function<void(int, const QString&, const QString&)> cb, int timeoutMs = 15000) {
        if (QStandardPaths::findExecutable(QStringLiteral("bluetoothctl")).isEmpty()) {
            emit failed(QStringLiteral("未找到 bluetoothctl，请先安装 bluez"));
            cb(-1, QString(), QStringLiteral("bluetoothctl missing"));
            return;
        }
        auto* p = new QProcess(this);
        auto done = std::make_shared<bool>(false);
        auto finish = [p, cb, done](int code, const QString& out, const QString& err) {
            if (*done) return;
            *done = true;
            cb(code, out, err);
            p->deleteLater();
        };
        connect(p, QOverload<int, QProcess::ExitStatus>::of(&QProcess::finished), this,
            [p, finish](int code, QProcess::ExitStatus) {
                finish(code, QString::fromUtf8(p->readAllStandardOutput()),
                    QString::fromUtf8(p->readAllStandardError()));
            });
        connect(p, &QProcess::errorOccurred, this, [finish](QProcess::ProcessError) {
            finish(-1, QString(), QStringLiteral("process error"));
        });
        QTimer::singleShot(timeoutMs, p, [p]() {
            if (p->state() != QProcess::NotRunning) p->kill();
        });
        p->start(QStringLiteral("bluetoothctl"), args);
    }

    void parseScanLine(const QString& raw) {
        const QString line = cleanAnsi(raw).trimmed();
        if (line.isEmpty()) return;
        static const QRegularExpression re(
            QStringLiteral("^\\[NEW\\]\\s+Device\\s+([0-9A-Fa-f:]{17})(?:\\s+(.*))?$"));
        auto m = re.match(line);
        if (!m.hasMatch()) return;
        const QString mac = m.captured(1).toUpper();
        const QString name = m.captured(2).trimmed();
        if (name.isEmpty() || name == QStringLiteral("Unknown") ||
            name == QStringLiteral("未知设备")) {
            ++m_hidden;
            return;
        }
        Device d;
        d.name = name;
        d.mac = mac;
        auto it = m_devices.find(mac);
        if (it == m_devices.end()) m_devices.insert(mac, d);
        else it->name = name;
    }

    void finishScan() {
        if (m_scanDone) return;
        m_scanDone = true;
        if (m_scan) {
            m_scanBuf += QString::fromUtf8(m_scan->readAllStandardOutput());
            const auto lines = m_scanBuf.split(QLatin1Char('\n'));
            for (const auto& line : lines) parseScanLine(line);
            m_scan->deleteLater();
            m_scan = nullptr;
        }
        m_scanning = false;

        run({QStringLiteral("devices"), QStringLiteral("Connected")},
            [this](int code, const QString& out, const QString&) {
                if (code == 0) {
                    static const QRegularExpression re(
                        QStringLiteral("Device\\s+([0-9A-Fa-f:]{17})"));
                    auto it = re.globalMatch(out);
                    while (it.hasNext()) {
                        const QString mac = it.next().captured(1).toUpper();
                        auto d = m_devices.find(mac);
                        if (d != m_devices.end()) d->connected = true;
                    }
                }
                emit scanFinished();
            });
    }

    QMap<QString, Device> m_devices;
    QProcess* m_scan = nullptr;
    QString m_scanBuf;
    int m_hidden = 0;
    bool m_known = false;
    bool m_powered = false;
    bool m_scanning = false;
    bool m_scanDone = false;
    bool m_busy = false;
};

// ---------------------------------------------------------------------------
// Panel
// ---------------------------------------------------------------------------

static const int SHADOW = 20;
static const int PANEL_W = 382;
static const int PANEL_H = 660;

class Panel : public QWidget {
    Q_OBJECT
public:
    explicit Panel(Bt* bt, QWidget* parent = nullptr) : QWidget(parent), m_bt(bt) {
        setWindowFlags(Qt::FramelessWindowHint | Qt::Tool | Qt::WindowStaysOnTopHint);
        setAttribute(Qt::WA_TranslucentBackground);
        setFixedSize(PANEL_W + SHADOW * 2, PANEL_H + SHADOW * 2);
        setFocusPolicy(Qt::StrongFocus);
        loadCache();

        m_anim.setInterval(16);
        connect(&m_anim, &QTimer::timeout, this, [this]() {
            bool need = false;
            const qreal target = m_on ? 1.0 : 0.0;
            if (std::abs(m_toggleT - target) > 0.01) {
                m_toggleT += (target - m_toggleT) * 0.25;
                if (std::abs(m_toggleT - target) < 0.01) m_toggleT = target;
                need = true;
            }
            if (m_scanning) {
                m_spinner += 7.0;
                need = true;
            }
            if (m_toastUntil > QDateTime::currentMSecsSinceEpoch()) need = true;
            if (need) update();
            else m_anim.stop();
        });

        if (m_bt) {
            connect(m_bt, &Bt::stateChanged, this, [this](bool on, bool known) {
                m_known = known;
                m_on = on;
                m_hover = -1;
                if (!m_scanned && on) {
                    m_scanned = true;
                    QTimer::singleShot(300, m_bt, &Bt::startScan);
                }
                update();
            });
            connect(m_bt, &Bt::scanStarted, this, [this]() {
                m_scanning = true;
                m_scanElapsed.start();
                m_anim.start();
                update();
            });
            connect(m_bt, &Bt::scanFinished, this, [this]() {
                m_scanning = false;
                m_devices = m_bt->devices();
                m_hidden = m_bt->hidden();
                saveCache();
                m_anim.start();
                update();
            });
            connect(m_bt, &Bt::busyChanged, this, [this](bool busy) {
                m_busy = busy;
                m_anim.start();
                update();
            });
            connect(m_bt, &Bt::message, this, &Panel::showToast);
            connect(m_bt, &Bt::failed, this, &Panel::showToast);
        }
    }

    void showPanel() {
        if (!m_bt) {
            show();
            return;
        }
        QScreen* screen = QGuiApplication::screenAt(QCursor::pos());
        if (!screen) screen = QGuiApplication::primaryScreen();
        const QRect g = screen->availableGeometry();
        move(g.right() - width() - 10, g.bottom() - height() - 10);
        show();
        raise();
        activateWindow();
        m_suppressUntil = QDateTime::currentMSecsSinceEpoch() + 300;
        m_anim.start();
        if (m_on && !m_scanned && !m_scanning) {
            m_scanned = true;
            QTimer::singleShot(250, m_bt, &Bt::startScan);
        }
    }

    void setDemo(bool on, const QVector<Device>& devices, int hidden) {
        m_on = on;
        m_known = true;
        m_toggleT = on ? 1.0 : 0.0;
        m_devices = devices;
        m_hidden = hidden;
        update();
    }

    void renderPreview(const QString& path) {
        resize(PANEL_W + SHADOW * 2, PANEL_H + SHADOW * 2);
        QPixmap pm(size());
        pm.fill(Qt::transparent);
        render(&pm);
        pm.save(path);
    }

protected:
    void paintEvent(QPaintEvent*) override {
        buildHits();
        QPainter p(this);
        p.setRenderHint(QPainter::Antialiasing, true);
        p.setRenderHint(QPainter::TextAntialiasing, true);
        p.setRenderHint(QPainter::SmoothPixmapTransform, true);

        for (int i = 10; i >= 1; --i) {
            p.setPen(Qt::NoPen);
            p.setBrush(QColor(0, 0, 0, 3 + (10 - i)));
            p.drawRoundedRect(QRectF(SHADOW - i, SHADOW - i + 3,
                PANEL_W + i * 2, PANEL_H + i * 2), 14 + i, 14 + i);
        }

        const QRectF panel(SHADOW, SHADOW, PANEL_W, PANEL_H);
        p.setBrush(QColor(248, 248, 248));
        p.setPen(QPen(QColor(218, 218, 218), 1));
        p.drawRoundedRect(panel, 14, 14);

        drawHeader(p);
        drawHero(p);
        drawSection(p);
        drawDevices(p);
        drawActions(p);
        drawFooter(p);
        drawToast(p);
    }

    void mouseMoveEvent(QMouseEvent* e) override {
        int hover = hitTest(e->position());
        if (hover != m_hover) {
            m_hover = hover;
            update();
        }
    }

    void leaveEvent(QEvent*) override {
        if (m_hover != -1) {
            m_hover = -1;
            update();
        }
    }

    void mousePressEvent(QMouseEvent* e) override {
        if (e->button() != Qt::LeftButton) return;
        const Hit h = hitAt(e->position());
        switch (h.id) {
        case HIT_TOGGLE:
            if (m_bt && !m_busy) m_bt->setPowered(!m_on);
            break;
        case HIT_SCAN:
            if (m_bt && !m_scanning) m_bt->startScan();
            break;
        case HIT_DEVICE:
        case HIT_PAIR:
            if (m_bt && h.index >= 0 && h.index < m_devices.size())
                m_bt->connectDevice(m_devices[h.index].mac);
            break;
        case HIT_ADD:
            if (m_bt && !m_scanning) m_bt->startScan();
            showToast(QStringLiteral("正在扫描，点击设备右侧“连接”进行配对"));
            break;
        case HIT_SEND: {
            bool ok = QProcess::startDetached(QStringLiteral("bluetooth-sendto"), {});
            if (!ok) showToast(QStringLiteral("未找到 bluetooth-sendto，请安装 bluez-tools"));
            break;
        }
        case HIT_SETTINGS: {
            hide();
            if (!QProcess::startDetached(QStringLiteral("gnome-control-center"), {QStringLiteral("bluetooth")}))
                if (!QProcess::startDetached(QStringLiteral("systemsettings5"), {QStringLiteral("kcm_bluetooth")}))
                    showToast(QStringLiteral("未找到系统蓝牙设置，请使用 bluetoothctl"));
            break;
        }
        case HIT_REPAIR:
            runRepair();
            break;
        case HIT_AUTOSTART:
            setAutostart(!isAutostart());
            break;
        default:
            break;
        }
    }

    void keyPressEvent(QKeyEvent* e) override {
        if (e->key() == Qt::Key_Escape) hide();
        else QWidget::keyPressEvent(e);
    }

    bool event(QEvent* e) override {
        if (e->type() == QEvent::WindowDeactivate && isVisible() && m_bt &&
            QDateTime::currentMSecsSinceEpoch() > m_suppressUntil) {
            hide();
        }
        return QWidget::event(e);
    }

private:
    enum HitId {
        HIT_NONE = 0, HIT_TOGGLE, HIT_SCAN, HIT_DEVICE, HIT_PAIR,
        HIT_ADD, HIT_SEND, HIT_SETTINGS, HIT_REPAIR, HIT_AUTOSTART
    };
    struct Hit {
        QRectF r;
        int id = HIT_NONE;
        int index = -1;
    };

    static QRectF rr(qreal x, qreal y, qreal w, qreal h) { return QRectF(x, y, w, h); }

    void addHit(const QRectF& r, int id, int index = -1) {
        m_hits.push_back({r, id, index});
    }

    void buildHits() {
        m_hits.clear();
        addHit(rr(SHADOW + 318, SHADOW + 28, 46, 26), HIT_TOGGLE);
        addHit(rr(SHADOW + 298, SHADOW + 193, 68, 24), HIT_SCAN);
        int rows = (int)m_devices.size();
        if (rows > 3) rows = 3;
        if (!m_on) rows = 0;
        if (m_scanning && m_devices.isEmpty()) rows = 0;
        for (int i = 0; i < rows; ++i) {
            const qreal y = SHADOW + 236 + 6 + i * 64;
            addHit(rr(SHADOW + 17, y, 348, 64), HIT_DEVICE, i);
            addHit(rr(SHADOW + 16 + 350 - 70, y + 19, 54, 26), HIT_PAIR, i);
        }
        addHit(rr(SHADOW + 16, SHADOW + 508, 110, 64), HIT_ADD);
        addHit(rr(SHADOW + 136, SHADOW + 508, 110, 64), HIT_SEND);
        addHit(rr(SHADOW + 256, SHADOW + 508, 110, 64), HIT_SETTINGS);
        addHit(rr(SHADOW + 252, SHADOW + 623, 40, 20), HIT_REPAIR);
        addHit(rr(SHADOW + 296, SHADOW + 623, 72, 20), HIT_AUTOSTART);
    }

    int hitTest(const QPointF& pos) {
        for (int i = (int)m_hits.size() - 1; i >= 0; --i)
            if (m_hits[i].r.contains(pos)) return i;
        return -1;
    }

    Hit hitAt(const QPointF& pos) {
        const int idx = hitTest(pos);
        if (idx < 0) return {};
        return m_hits[idx];
    }

    void drawText(QPainter& p, const QString& s, const QRectF& r, int px, const QColor& c,
        QFont::Weight weight = QFont::Normal, int align = Qt::AlignLeft | Qt::AlignVCenter) {
        QFont f(fontFamily());
        f.setPixelSize(px);
        f.setWeight(weight);
        p.setFont(f);
        p.setPen(c);
        const QString elided = p.fontMetrics().elidedText(s, Qt::ElideRight, int(r.width()));
        p.drawText(r, align, elided);
    }

    void drawRune(QPainter& p, const QRectF& r, const QColor& c, qreal width = 2.2) {
        const qreal cx = r.center().x();
        const qreal top = r.top() + r.height() * 0.16;
        const qreal bot = r.bottom() - r.height() * 0.16;
        const qreal left = r.left() + r.width() * 0.24;
        const qreal right = r.right() - r.width() * 0.24;
        QPainterPath path;
        path.moveTo(cx, top);
        path.lineTo(right, top + (bot - top) * 0.30);
        path.lineTo(left, top + (bot - top) * 0.70);
        path.lineTo(cx, bot);
        path.lineTo(right, top + (bot - top) * 0.70);
        path.lineTo(left, top + (bot - top) * 0.30);
        path.lineTo(cx, top);
        QPen pen(c, width, Qt::SolidLine, Qt::RoundCap, Qt::RoundJoin);
        p.setPen(pen);
        p.setBrush(Qt::NoBrush);
        p.drawPath(path);
    }

    void drawPlus(QPainter& p, const QRectF& r, const QColor& c) {
        QPen pen(c, 2.2, Qt::SolidLine, Qt::RoundCap);
        p.setPen(pen);
        p.drawLine(QPointF(r.center().x(), r.top()), QPointF(r.center().x(), r.bottom()));
        p.drawLine(QPointF(r.left(), r.center().y()), QPointF(r.right(), r.center().y()));
    }

    void drawSend(QPainter& p, const QRectF& r, const QColor& c) {
        QPainterPath path;
        path.moveTo(r.left() + r.width() * 0.10, r.center().y() - r.height() * 0.12);
        path.lineTo(r.right() - r.width() * 0.10, r.center().y());
        path.lineTo(r.left() + r.width() * 0.10, r.center().y() + r.height() * 0.22);
        path.lineTo(r.left() + r.width() * 0.22, r.center().y());
        path.closeSubpath();
        p.setPen(Qt::NoPen);
        p.setBrush(c);
        p.drawPath(path);
    }

    void drawGear(QPainter& p, const QRectF& r, const QColor& c) {
        QPen pen(c, 1.8, Qt::SolidLine, Qt::RoundCap);
        p.setPen(pen);
        p.setBrush(Qt::NoBrush);
        const QPointF center = r.center();
        const qreal rad = r.width() * 0.28;
        p.drawEllipse(center, rad, rad);
        p.drawEllipse(center, rad * 0.42, rad * 0.42);
        for (int i = 0; i < 8; ++i) {
            const qreal a = i * M_PI / 4.0;
            p.drawLine(QPointF(center.x() + std::cos(a) * rad, center.y() + std::sin(a) * rad),
                QPointF(center.x() + std::cos(a) * (rad + 4), center.y() + std::sin(a) * (rad + 4)));
        }
    }

    void drawDeviceGlyph(QPainter& p, const QRectF& r, const QString& name) {
        const QColor c(0, 103, 192);
        const QString n = name.toLower();
        QPen pen(c, 1.8, Qt::SolidLine, Qt::RoundCap, Qt::RoundJoin);
        p.setPen(pen);
        p.setBrush(Qt::NoBrush);
        if (n.contains(QStringLiteral("mouse")) || n.contains(QStringLiteral("鼠标"))) {
            p.drawRoundedRect(QRectF(r.center().x() - 5, r.top() + 4, 10, 18), 5, 5);
            p.drawLine(QPointF(r.center().x(), r.top() + 6), QPointF(r.center().x(), r.top() + 12));
        } else if (n.contains(QStringLiteral("watch")) || n.contains(QStringLiteral("fit")) ||
                   n.contains(QStringLiteral("band")) || n.contains(QStringLiteral("手表"))) {
            p.drawRoundedRect(QRectF(r.center().x() - 7, r.center().y() - 8, 14, 16), 4, 4);
            p.drawLine(QPointF(r.center().x() - 4, r.top() + 4), QPointF(r.center().x() + 4, r.top() + 4));
            p.drawLine(QPointF(r.center().x() - 4, r.bottom() - 4), QPointF(r.center().x() + 4, r.bottom() - 4));
        } else if (n.contains(QStringLiteral("phone")) || n.contains(QStringLiteral("redmi")) ||
                   n.contains(QStringLiteral("huawei")) || n.contains(QStringLiteral("honor")) ||
                   n.contains(QStringLiteral("手机"))) {
            p.drawRoundedRect(QRectF(r.center().x() - 6, r.top() + 3, 12, 20), 3, 3);
            p.drawLine(QPointF(r.center().x() - 2, r.bottom() - 5), QPointF(r.center().x() + 2, r.bottom() - 5));
        } else if (n.contains(QStringLiteral("head")) || n.contains(QStringLiteral("buds")) ||
                   n.contains(QStringLiteral("airpod")) || n.contains(QStringLiteral("tws")) ||
                   n.contains(QStringLiteral("耳机"))) {
            p.drawArc(QRectF(r.center().x() - 9, r.top() + 3, 18, 18), 0, 180 * 16);
            p.drawRoundedRect(QRectF(r.center().x() - 10, r.center().y() + 2, 4, 9), 2, 2);
            p.drawRoundedRect(QRectF(r.center().x() + 6, r.center().y() + 2, 4, 9), 2, 2);
        } else if (n.contains(QStringLiteral("xbox")) || n.contains(QStringLiteral("game")) ||
                   n.contains(QStringLiteral("controller")) || n.contains(QStringLiteral("手柄"))) {
            p.drawRoundedRect(QRectF(r.center().x() - 10, r.center().y() - 6, 20, 12), 5, 5);
            p.drawEllipse(QPointF(r.center().x() - 4, r.center().y()), 1.5, 1.5);
            p.drawEllipse(QPointF(r.center().x() + 4, r.center().y()), 1.5, 1.5);
        } else {
            drawRune(p, r, c, 1.8);
        }
    }

    void drawHeader(QPainter& p) {
        QRectF icon(SHADOW + 18, SHADOW + 20, 40, 40);
        p.setPen(Qt::NoPen);
        p.setBrush(QColor(0, 103, 192));
        p.drawRoundedRect(icon, 12, 12);
        drawRune(p, icon.adjusted(9, 9, -9, -9), Qt::white, 2.0);

        drawText(p, QStringLiteral("蓝牙"), rr(SHADOW + 72, SHADOW + 17, 200, 26), 22,
            QColor(24, 24, 24), QFont::Bold);
        QString sub;
        if (m_busy) sub = QStringLiteral("正在切换…");
        else if (!m_known) sub = QStringLiteral("蓝牙状态未知");
        else if (m_on) sub = QStringLiteral("已开启 · 可被附近设备发现");
        else sub = QStringLiteral("已关闭");
        drawText(p, sub, rr(SHADOW + 72, SHADOW + 45, 230, 18), 11, QColor(100, 100, 100));

        QRectF toggle(SHADOW + 318, SHADOW + 28, 46, 26);
        p.setPen(Qt::NoPen);
        p.setBrush(QColor(198 - (int)((198 - 0) * m_toggleT),
            198 - (int)((198 - 103) * m_toggleT),
            198 - (int)((198 - 192) * m_toggleT)));
        p.drawRoundedRect(toggle, 13, 13);
        const qreal kd = toggle.height() - 6;
        const qreal kx = toggle.x() + 3 + m_toggleT * (toggle.width() - kd - 6);
        p.setBrush(QColor(0, 0, 0, 28));
        p.drawEllipse(QRectF(kx - 1, toggle.y() + 4, kd + 2, kd + 2));
        p.setBrush(Qt::white);
        p.drawEllipse(QRectF(kx, toggle.y() + 3, kd, kd));
        if (m_busy) {
            p.setPen(QPen(QColor(0, 103, 192), 2));
            p.setBrush(Qt::NoBrush);
            const QRectF sp(kx + 5, toggle.y() + 8, kd - 10, kd - 10);
            p.drawArc(sp, (int)(m_spinner * 16), 240 * 16);
        }
    }

    void drawHero(QPainter& p) {
        const QRectF r(SHADOW + 16, SHADOW + 86, 350, 92);
        const bool on = m_busy ? !m_on : m_on;
        QPainterPath path;
        path.addRoundedRect(r, 14, 14);
        if (on) {
            QLinearGradient g(r.topLeft(), r.bottomRight());
            g.setColorAt(0, QColor(234, 243, 255));
            g.setColorAt(1, QColor(249, 252, 255));
            p.fillPath(path, g);
            p.setPen(QPen(QColor(211, 229, 250), 1));
        } else {
            p.fillPath(path, QColor(245, 245, 245));
            p.setPen(QPen(QColor(232, 232, 232), 1));
        }
        p.drawPath(path);

        p.setPen(Qt::NoPen);
        p.setBrush(on ? QColor(0, 103, 192, 28) : QColor(235, 235, 235));
        p.drawEllipse(QRectF(r.x() + 16, r.y() + 18, 36, 36));
        drawRune(p, QRectF(r.x() + 22, r.y() + 24, 24, 24), on ? QColor(0, 103, 192) : QColor(100, 100, 100), 1.8);
        p.setOpacity(0.10);
        drawRune(p, QRectF(r.right() - 80, r.y() + 6, 70, 80), QColor(0, 103, 192), 2.2);
        p.setOpacity(1.0);

        const QString title = m_busy ? QStringLiteral("正在切换蓝牙…")
                                     : (m_on ? QStringLiteral("蓝牙已开启") : QStringLiteral("蓝牙已关闭"));
        const QString sub = m_busy ? QStringLiteral("请稍候")
            : (m_on ? QStringLiteral("此电脑可被发现为 “%1”").arg(QSysInfo::machineHostName())
                    : QStringLiteral("打开开关以连接耳机、鼠标或手柄"));
        drawText(p, title, QRectF(r.x() + 62, r.y() + 16, r.width() - 140, 24), 16,
            on ? QColor(24, 24, 24) : QColor(90, 90, 90), QFont::DemiBold);
        drawText(p, sub, QRectF(r.x() + 62, r.y() + 44, r.width() - 130, 22), 11,
            QColor(100, 100, 100));
    }

    void drawSection(QPainter& p) {
        drawText(p, QStringLiteral("附近设备"), rr(SHADOW + 20, SHADOW + 196, 160, 22), 14,
            QColor(24, 24, 24), QFont::DemiBold);
        QString sub;
        if (!m_on) sub = QStringLiteral("打开蓝牙后查看附近设备");
        else if (m_scanning) sub = QStringLiteral("正在扫描附近设备… %1s").arg(m_scanElapsed.elapsed() / 1000);
        else if (m_hidden > 0) sub = QStringLiteral("已过滤 %1 个未命名设备").arg(m_hidden);
        else if (m_devices.isEmpty()) sub = QStringLiteral("确保设备处于配对模式");
        else sub = QStringLiteral("点击设备右侧“连接”完成配对");
        drawText(p, sub, rr(SHADOW + 20, SHADOW + 216, 300, 18), 10.5, QColor(100, 100, 100));

        QColor scanColor = (m_on && !m_scanning) ? QColor(0, 103, 192) : QColor(170, 170, 170);
        p.setPen(QPen(scanColor, 1.6, Qt::SolidLine, Qt::RoundCap));
        p.setBrush(Qt::NoBrush);
        const QRectF ico(SHADOW + 298, SHADOW + 195, 16, 16);
        p.drawArc(ico, 30 * 16, 300 * 16);
        p.drawLine(QPointF(ico.right() - 2, ico.top() + 2), QPointF(ico.right() + 2, ico.top() + 6));
        drawText(p, m_scanning ? QStringLiteral("扫描中") : QStringLiteral("刷新"),
            rr(SHADOW + 318, SHADOW + 193, 48, 22), 11, scanColor);
    }

    void drawDevices(QPainter& p) {
        int rows = (int)m_devices.size();
        if (rows > 3) rows = 3;
        if (!m_on) rows = 0;
        if (m_scanning && m_devices.isEmpty()) rows = 0;
        const qreal ch = rows > 0 ? rows * 64.0 + 12.0 : 150.0;
        const QRectF card(SHADOW + 16, SHADOW + 236, 350, ch);
        p.setPen(QPen(QColor(229, 229, 229), 1));
        p.setBrush(Qt::white);
        p.drawRoundedRect(card, 14, 14);

        if (rows > 0) {
            for (int i = 0; i < rows; ++i) {
                const Device& d = m_devices[i];
                const qreal y = card.y() + 6 + i * 64;
                bool hover = false;
                if (m_hover >= 0 && m_hover < (int)m_hits.size()) {
                    const Hit& h = m_hits[m_hover];
                    hover = (h.id == HIT_DEVICE || h.id == HIT_PAIR) && h.index == i;
                }
                if (hover) {
                    p.setPen(Qt::NoPen);
                    p.setBrush(QColor(247, 247, 247));
                    p.drawRoundedRect(QRectF(card.x() + 4, y + 2, card.width() - 8, 60), 10, 10);
                }
                p.setPen(Qt::NoPen);
                p.setBrush(QColor(232, 241, 251));
                p.drawEllipse(QRectF(card.x() + 12, y + 15, 34, 34));
                drawDeviceGlyph(p, QRectF(card.x() + 20, y + 23, 18, 18), d.name);

                drawText(p, d.name, QRectF(card.x() + 56, y + 11, card.width() - 140, 22), 13,
                    QColor(24, 24, 24), QFont::DemiBold);
                drawText(p, d.connected ? QStringLiteral("已连接") : QStringLiteral("蓝牙设备 · 附近"),
                    QRectF(card.x() + 56, y + 33, card.width() - 140, 18), 10.5, QColor(100, 100, 100));

                const QRectF btn(card.x() + card.width() - 70, y + 19, 54, 26);
                bool btnHover = false;
                if (m_hover >= 0 && m_hover < (int)m_hits.size()) {
                    const Hit& h = m_hits[m_hover];
                    btnHover = h.id == HIT_PAIR && h.index == i;
                }
                p.setPen(Qt::NoPen);
                p.setBrush(btnHover ? QColor(0, 103, 192) : QColor(232, 241, 251));
                p.drawRoundedRect(btn, 13, 13);
                drawText(p, QStringLiteral("连接"), btn, 10.5,
                    btnHover ? Qt::white : QColor(0, 103, 192), QFont::Normal, Qt::AlignCenter);

                if (i < rows - 1) {
                    p.setPen(QPen(QColor(240, 240, 240), 1));
                    p.drawLine(QPointF(card.x() + 56, y + 63.5),
                        QPointF(card.x() + card.width() - 14, y + 63.5));
                }
            }
            return;
        }

        if (m_scanning) {
            const QRectF spin(card.center().x() - 18, card.y() + 26, 36, 36);
            p.setPen(QPen(QColor(225, 225, 225), 3));
            p.setBrush(Qt::NoBrush);
            p.drawEllipse(spin);
            p.setPen(QPen(QColor(0, 103, 192), 3, Qt::SolidLine, Qt::RoundCap));
            p.drawArc(spin, (int)(m_spinner * 16), 110 * 16);
            drawText(p, QStringLiteral("正在扫描附近设备…"),
                QRectF(card.x() + 20, card.y() + 72, card.width() - 40, 24), 14,
                QColor(24, 24, 24), QFont::DemiBold, Qt::AlignCenter);
            drawText(p, QStringLiteral("BlueZ 扫描通常需要 8–12 秒"),
                QRectF(card.x() + 20, card.y() + 98, card.width() - 40, 20), 10.5,
                QColor(100, 100, 100), QFont::Normal, Qt::AlignCenter);
            return;
        }

        p.setPen(Qt::NoPen);
        p.setBrush(QColor(232, 241, 251));
        p.drawEllipse(QRectF(card.center().x() - 25, card.y() + 22, 50, 50));
        drawRune(p, QRectF(card.center().x() - 15, card.y() + 32, 30, 30), QColor(0, 103, 192), 2.0);
        drawText(p, m_on ? QStringLiteral("未发现命名设备") : QStringLiteral("蓝牙已关闭"),
            QRectF(card.x() + 20, card.y() + 80, card.width() - 40, 22), 14,
            QColor(24, 24, 24), QFont::DemiBold, Qt::AlignCenter);
        QString sub = !m_on ? QStringLiteral("打开开关后即可查看附近设备")
            : (m_hidden > 0 ? QStringLiteral("已过滤 %1 个未命名设备，试试重新扫描").arg(m_hidden)
                            : QStringLiteral("点击右上角“刷新”开始扫描"));
        drawText(p, sub, QRectF(card.x() + 20, card.y() + 106, card.width() - 40, 30), 10.5,
            QColor(100, 100, 100), QFont::Normal, Qt::AlignCenter);
    }

    void drawActions(QPainter& p) {
        drawText(p, QStringLiteral("快速操作"), rr(SHADOW + 20, SHADOW + 484, 160, 22), 13,
            QColor(24, 24, 24), QFont::DemiBold);
        const QString labels[3] = { QStringLiteral("添加设备"), QStringLiteral("发送文件"), QStringLiteral("蓝牙设置") };
        for (int i = 0; i < 3; ++i) {
            const QRectF r(SHADOW + 16 + i * 120, SHADOW + 508, 110, 64);
            bool hover = false;
            if (m_hover >= 0 && m_hover < (int)m_hits.size()) {
                const Hit& h = m_hits[m_hover];
                hover = (h.id == HIT_ADD && i == 0) || (h.id == HIT_SEND && i == 1) ||
                        (h.id == HIT_SETTINGS && i == 2);
            }
            p.setPen(QPen(QColor(229, 229, 229), 1));
            p.setBrush(hover ? QColor(247, 247, 247) : Qt::white);
            p.drawRoundedRect(r, 12, 12);
            if (i == 0) drawPlus(p, QRectF(r.center().x() - 11, r.y() + 10, 22, 22), QColor(0, 103, 192));
            else if (i == 1) drawSend(p, QRectF(r.center().x() - 11, r.y() + 10, 22, 22), QColor(0, 103, 192));
            else drawGear(p, QRectF(r.center().x() - 11, r.y() + 9, 22, 22), QColor(0, 103, 192));
            drawText(p, labels[i], QRectF(r.x(), r.y() + 36, r.width(), 20), 11,
                QColor(24, 24, 24), QFont::Normal, Qt::AlignCenter);
        }
    }

    void drawFooter(QPainter& p) {
        p.setPen(QPen(QColor(232, 232, 232), 1));
        p.drawLine(QPointF(SHADOW + 20, SHADOW + 610), QPointF(SHADOW + PANEL_W - 20, SHADOW + 610));
        drawText(p, QStringLiteral("Bluetooth Panel Sweetger  v1.0"),
            rr(SHADOW + 20, SHADOW + 623, 220, 20), 9.5, QColor(100, 100, 100));
        drawText(p, QStringLiteral("修复"), rr(SHADOW + 252, SHADOW + 623, 40, 20), 9.5,
            QColor(0, 103, 192), QFont::Normal, Qt::AlignCenter);

        const QRectF box(SHADOW + 296, SHADOW + 626, 13, 13);
        if (isAutostart()) {
            p.setPen(Qt::NoPen);
            p.setBrush(QColor(0, 103, 192));
            p.drawRoundedRect(box, 6.5, 6.5);
            p.setPen(QPen(Qt::white, 1.6, Qt::SolidLine, Qt::RoundCap, Qt::RoundJoin));
            p.drawLine(QPointF(box.x() + 3, box.center().y()),
                QPointF(box.x() + 5.5, box.bottom() - 3));
            p.drawLine(QPointF(box.x() + 5.5, box.bottom() - 3),
                QPointF(box.right() - 3, box.top() + 3));
        } else {
            p.setPen(QPen(QColor(170, 170, 170), 1.2));
            p.setBrush(Qt::NoBrush);
            p.drawRoundedRect(box, 6.5, 6.5);
        }
        drawText(p, QStringLiteral("开机自启"), rr(SHADOW + 314, SHADOW + 623, 60, 20), 9.5,
            isAutostart() ? QColor(24, 24, 24) : QColor(100, 100, 100));
    }

    void drawToast(QPainter& p) {
        const qint64 now = QDateTime::currentMSecsSinceEpoch();
        if (m_toast.isEmpty() || now >= m_toastUntil) return;
        QFont f(fontFamily());
        f.setPixelSize(10);
        p.setFont(f);
        QFontMetrics fm(f);
        const int tw = std::min(340, fm.horizontalAdvance(m_toast) + 34);
        const QRectF r(SHADOW + (PANEL_W - tw) / 2.0, SHADOW + 566, tw, 34);
        p.setPen(Qt::NoPen);
        p.setBrush(QColor(28, 28, 30, 235));
        p.drawRoundedRect(r, 17, 17);
        p.setPen(QColor(255, 255, 255));
        p.drawText(r, Qt::AlignCenter, m_toast);
    }

    void showToast(const QString& text) {
        m_toast = text;
        m_toastUntil = QDateTime::currentMSecsSinceEpoch() + 2600;
        m_anim.start();
        update();
    }

    QString autostartPath() const {
        return QStandardPaths::writableLocation(QStandardPaths::ConfigLocation) +
               QStringLiteral("/autostart/bluetooth-panel-sweetger.desktop");
    }

    bool isAutostart() const { return QFile::exists(autostartPath()); }

    void setAutostart(bool on) {
        const QString path = autostartPath();
        if (on) {
            QDir().mkpath(QFileInfo(path).absolutePath());
            QFile f(path);
            if (f.open(QIODevice::WriteOnly | QIODevice::Truncate)) {
                QTextStream ts(&f);
                ts << "[Desktop Entry]\n"
                   << "Type=Application\n"
                   << "Name=蓝牙快控 Sweetger\n"
                   << "Comment=Bluetooth quick panel\n"
                   << "Exec=\"" << QCoreApplication::applicationFilePath() << "\" --startup\n"
                   << "Icon=bluetooth-panel-sweetger\n"
                   << "Terminal=false\n"
                   << "X-GNOME-Autostart-enabled=true\n";
                f.close();
                showToast(QStringLiteral("已设为开机自启动"));
            } else {
                showToast(QStringLiteral("无法写入开机自启动文件"));
            }
        } else {
            QFile::remove(path);
            showToast(QStringLiteral("已取消开机自启动"));
        }
        QSettings s;
        s.setValue(QStringLiteral("autostartConfigured"), true);
        update();
    }

    void runRepair() {
        const QString script = QStringLiteral("/usr/lib/bluetooth-panel-sweetger/repair-bluetooth.sh");
        if (!QFile::exists(script)) {
            showToast(QStringLiteral("未找到修复脚本"));
            return;
        }
        if (!QProcess::startDetached(QStringLiteral("pkexec"), {script})) {
            showToast(QStringLiteral("修复需要 pkexec / 管理员授权"));
        }
    }

    QString cachePath() const {
        return QStandardPaths::writableLocation(QStandardPaths::GenericCacheLocation) +
               QStringLiteral("/bluetooth-panel-sweetger/devices.txt");
    }

    void loadCache() {
        QFile f(cachePath());
        if (!f.open(QIODevice::ReadOnly | QIODevice::Text)) return;
        QTextStream ts(&f);
        ts.setEncoding(QStringConverter::Utf8);
        while (!ts.atEnd()) {
            const QString line = ts.readLine();
            const auto parts = line.split(QLatin1Char('\t'));
            if (parts.size() >= 3) {
                Device d;
                d.mac = parts[0];
                d.name = parts[1];
                d.connected = parts[2] == QStringLiteral("1");
                if (!d.name.isEmpty()) m_devices.push_back(d);
            }
        }
    }

    void saveCache() const {
        const QString path = cachePath();
        QDir().mkpath(QFileInfo(path).absolutePath());
        QFile f(path);
        if (!f.open(QIODevice::WriteOnly | QIODevice::Truncate | QIODevice::Text)) return;
        QTextStream ts(&f);
        ts.setEncoding(QStringConverter::Utf8);
        for (const Device& d : m_devices)
            ts << d.mac << '\t' << d.name << '\t' << (d.connected ? 1 : 0) << '\n';
    }

    Bt* m_bt = nullptr;
    bool m_on = false;
    bool m_known = false;
    bool m_busy = false;
    bool m_scanning = false;
    bool m_scanned = false;
    int m_hidden = 0;
    int m_hover = -1;
    qreal m_toggleT = 0.0;
    qreal m_spinner = 0.0;
    qint64 m_toastUntil = 0;
    qint64 m_suppressUntil = 0;
    QString m_toast;
    QVector<Device> m_devices;
    QVector<Hit> m_hits;
    QTimer m_anim;
    QElapsedTimer m_scanElapsed;
};

// ---------------------------------------------------------------------------
// Entry point
// ---------------------------------------------------------------------------

int main(int argc, char** argv) {
    QApplication app(argc, argv);
    QApplication::setApplicationName(QStringLiteral("Bluetooth Panel Sweetger"));
    QApplication::setOrganizationName(QStringLiteral("Local"));
    QApplication::setQuitOnLastWindowClosed(false);

    bool startup = false;
    bool noAutostart = false;
    QString screenshot;
    for (int i = 1; i < argc; ++i) {
        const QString a = QString::fromLocal8Bit(argv[i]);
        if (a == QStringLiteral("--startup")) startup = true;
        else if (a == QStringLiteral("--no-autostart")) noAutostart = true;
        else if (a == QStringLiteral("--screenshot") && i + 1 < argc) screenshot = QString::fromLocal8Bit(argv[++i]);
    }

    if (!screenshot.isEmpty()) {
        Panel panel(nullptr);
        QVector<Device> demoDevices;
        demoDevices.push_back({QStringLiteral("HUAWEI Mouse CD26-R"), QStringLiteral("C5:DB:81:41:76:41"), false});
        demoDevices.push_back({QStringLiteral("HUAWEI WATCH FIT 3-94E"), QStringLiteral("C0:D0:12:24:59:4E"), false});
        demoDevices.push_back({QStringLiteral("MAGIC-UART"), QStringLiteral("BC:F2:12:D6:DC:E7"), false});
        panel.setDemo(true, demoDevices, 28);
        panel.renderPreview(screenshot);
        return 0;
    }

    QLockFile lock(QDir::temp().filePath(QStringLiteral("bluetooth-panel-sweetger.lock")));
    lock.setStaleLockTime(30000);
    if (!lock.tryLock(100)) return 0;

    Bt bt;

    QSettings settings;
    if (!noAutostart && !settings.value(QStringLiteral("autostartConfigured"), false).toBool()) {
        const QString path = QStandardPaths::writableLocation(QStandardPaths::ConfigLocation) +
                             QStringLiteral("/autostart/bluetooth-panel-sweetger.desktop");
        QDir().mkpath(QFileInfo(path).absolutePath());
        QFile f(path);
        if (f.open(QIODevice::WriteOnly | QIODevice::Truncate)) {
            QTextStream ts(&f);
            ts << "[Desktop Entry]\n"
               << "Type=Application\n"
               << "Name=蓝牙快控 Sweetger\n"
               << "Comment=Bluetooth quick panel\n"
               << "Exec=\"" << QCoreApplication::applicationFilePath() << "\" --startup\n"
               << "Icon=bluetooth-panel-sweetger\n"
               << "Terminal=false\n"
               << "X-GNOME-Autostart-enabled=true\n";
            f.close();
        }
        settings.setValue(QStringLiteral("autostartConfigured"), true);
    }

    Panel panel(&bt);
    QSystemTrayIcon tray(QIcon(QStringLiteral(":/icon.png")));
    tray.setToolTip(QStringLiteral("蓝牙快控 Sweetger"));
    QMenu menu;
    QAction* openAct = menu.addAction(QStringLiteral("打开蓝牙面板"));
    QAction* powerAct = menu.addAction(QStringLiteral("蓝牙开关"));
    QAction* scanAct = menu.addAction(QStringLiteral("扫描附近设备"));
    menu.addSeparator();
    QAction* autoAct = menu.addAction(QStringLiteral("开机自启动"));
    autoAct->setCheckable(true);
    autoAct->setChecked(QFile::exists(QStandardPaths::writableLocation(QStandardPaths::ConfigLocation) +
        QStringLiteral("/autostart/bluetooth-panel-sweetger.desktop")));
    QAction* settingsAct = menu.addAction(QStringLiteral("系统蓝牙设置"));
    menu.addSeparator();
    QAction* quitAct = menu.addAction(QStringLiteral("退出"));

    QObject::connect(openAct, &QAction::triggered, &panel, &Panel::showPanel);
    QObject::connect(powerAct, &QAction::triggered, &bt, [&bt]() { bt.setPowered(!bt.powered()); });
    QObject::connect(scanAct, &QAction::triggered, &bt, &Bt::startScan);
    QObject::connect(settingsAct, &QAction::triggered, &panel, []() {
        QProcess::startDetached(QStringLiteral("gnome-control-center"), {QStringLiteral("bluetooth")});
    });
    QObject::connect(quitAct, &QAction::triggered, &app, [&app]() { app.quit(); });
    QObject::connect(autoAct, &QAction::triggered, &panel, [&panel, autoAct]() {
        const QString path = QStandardPaths::writableLocation(QStandardPaths::ConfigLocation) +
                             QStringLiteral("/autostart/bluetooth-panel-sweetger.desktop");
        if (QFile::exists(path)) {
            QFile::remove(path);
            autoAct->setChecked(false);
        } else {
            QDir().mkpath(QFileInfo(path).absolutePath());
            QFile f(path);
            if (f.open(QIODevice::WriteOnly | QIODevice::Truncate)) {
                QTextStream ts(&f);
                ts << "[Desktop Entry]\nType=Application\nName=蓝牙快控 Sweetger\n"
                   << "Exec=\"" << QCoreApplication::applicationFilePath() << "\" --startup\n"
                   << "Icon=bluetooth-panel-sweetger\nTerminal=false\nX-GNOME-Autostart-enabled=true\n";
                f.close();
            }
            autoAct->setChecked(true);
        }
        QSettings s;
        s.setValue(QStringLiteral("autostartConfigured"), true);
    });

    QObject::connect(&tray, &QSystemTrayIcon::activated, &panel,
        [&panel](QSystemTrayIcon::ActivationReason reason) {
            if (reason == QSystemTrayIcon::Trigger) panel.showPanel();
        });
    tray.setContextMenu(&menu);
    tray.show();

    QObject::connect(&bt, &Bt::stateChanged, &panel, [&panel, powerAct](bool on, bool known) {
        Q_UNUSED(panel);
        if (known) powerAct->setText(on ? QStringLiteral("关闭蓝牙") : QStringLiteral("打开蓝牙"));
    });

    bt.refreshState();
    if (!startup) {
        panel.showPanel();
    } else if (!QSystemTrayIcon::isSystemTrayAvailable()) {
        panel.showPanel();
    }

    return app.exec();
}

#include "main.moc"
