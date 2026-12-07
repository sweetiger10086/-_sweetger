#include <windows.h>
#include <windowsx.h>
#include <shellapi.h>
#include <shlobj.h>
#include <shlwapi.h>
#include <gdiplus.h>

#include <algorithm>
#include <cmath>
#include <cstdio>
#include <fstream>
#include <string>
#include <thread>
#include <vector>

#include "bt.h"

using namespace Gdiplus;
using namespace std;

#define WM_APP_TRAY       (WM_APP + 1)
#define WM_APP_SCAN_DONE  (WM_APP + 2)
#define WM_APP_RADIO_DONE (WM_APP + 3)
#define WM_APP_SHOW       (WM_APP + 4)

static const wchar_t kClassName[] = L"BthQuickPanelWnd";
static const wchar_t kMutexName[] = L"Local\\BthQuickPanel.SingleInstance";
static const UINT kTrayId = 1;
static const UINT_PTR kAnimTimer = 1;

static const int kMenuOpen = 100;
static const int kMenuToggle = 101;
static const int kMenuScan = 102;
static const int kMenuSettings = 103;
static const int kMenuAutostart = 104;
static const int kMenuRepair = 105;
static const int kMenuExit = 106;

// Logical design units (96 dpi).
static const float kShadow = 22.0f;
static const float kPanelW = 382.0f;
static const float kPanelH = 660.0f;
static const float kWinW = kPanelW + kShadow * 2.0f;
static const float kWinH = kPanelH + kShadow * 2.0f;

static const Color kBg(255, 243, 243, 243);
static const Color kPanel(255, 248, 248, 248);
static const Color kCard(255, 255, 255, 255);
static const Color kBorder(255, 229, 229, 229);
static const Color kText(255, 24, 24, 24);
static const Color kSub(255, 100, 100, 100);
static const Color kAccent(255, 0, 103, 192);
static const Color kAccentDark(255, 0, 81, 158);
static const Color kAccentSoft(255, 232, 241, 251);
static const Color kHover(255, 247, 247, 247);

enum HitId {
    HIT_NONE = 0,
    HIT_TOGGLE,
    HIT_SCAN,
    HIT_DEVICE,
    HIT_PAIR,
    HIT_ADD,
    HIT_SEND,
    HIT_SETTINGS,
    HIT_REPAIR,
    HIT_AUTOSTART,
};

struct Hit {
    RectF r;
    HitId id;
    int index;
};

struct Layout {
    RectF panel;
    RectF headerIcon;
    RectF toggle;
    RectF hero;
    float sectionY;
    RectF scanLink;
    RectF card;
    int rows;
    RectF row[3];
    RectF pair[3];
    float cardBottom;
    float actionsTitleY;
    float actionY;
    RectF action[3];
    float footerLineY;
    float footerY;
    RectF repair;
    RectF autostart;
};

struct UiState {
    bool radioOn = false;
    bool radioKnown = false;
    bool radioBusy = false;
    bool pendingOn = false;
    bool scanning = false;
    bool fromCache = false;
    bool scannedThisRun = false;
    int hidden = 0;
    int total = 0;
    DWORD scanStart = 0;
    DWORD toastUntil = 0;
    wstring toast;
    wstring pcName = L"ELIO";
    vector<BtDevice> nearby;
    bool autostart = false;
    float toggleT = 0.0f;
    float spinner = 0.0f;
    float showT = 1.0f;
    int hover = -1;
};

struct Canvas {
    HDC dc = nullptr;
    HBITMAP bmp = nullptr;
    void* bits = nullptr;
    Graphics* g = nullptr;
    int w = 0;
    int h = 0;

    ~Canvas() { destroy(); }

    void destroy() {
        delete g;
        g = nullptr;
        if (dc) {
            SelectObject(dc, (HGDIOBJ)GetStockObject(BLACK_BRUSH));
            DeleteDC(dc);
            dc = nullptr;
        }
        if (bmp) {
            DeleteObject(bmp);
            bmp = nullptr;
        }
        bits = nullptr;
        w = h = 0;
    }

    void resize(int nw, int nh) {
        if (nw == w && nh == h && g) return;
        destroy();
        HDC screen = GetDC(nullptr);
        BITMAPINFO bmi = {};
        bmi.bmiHeader.biSize = sizeof(BITMAPINFOHEADER);
        bmi.bmiHeader.biWidth = nw;
        bmi.bmiHeader.biHeight = -nh;
        bmi.bmiHeader.biPlanes = 1;
        bmi.bmiHeader.biBitCount = 32;
        bmi.bmiHeader.biCompression = BI_RGB;
        dc = CreateCompatibleDC(screen);
        bmp = CreateDIBSection(screen, &bmi, DIB_RGB_COLORS, &bits, nullptr, 0);
        if (bmp) SelectObject(dc, bmp);
        g = new Graphics(dc);
        ReleaseDC(nullptr, screen);
        w = nw;
        h = nh;
    }

    void begin() {
        g->ResetTransform();
        g->Clear(Color(0, 0, 0, 0));
        g->SetSmoothingMode(SmoothingModeAntiAlias);
        g->SetPixelOffsetMode(PixelOffsetModeHalf);
        g->SetTextRenderingHint(TextRenderingHintAntiAliasGridFit);
        g->SetInterpolationMode(InterpolationModeHighQualityBicubic);
    }

    void present(HWND hwnd, int x, int y, BYTE alpha) {
        HDC screen = GetDC(nullptr);
        POINT dst = { x, y };
        SIZE size = { w, h };
        POINT src = { 0, 0 };
        BLENDFUNCTION bf = { AC_SRC_OVER, 0, alpha, AC_SRC_ALPHA };
        BOOL ok = UpdateLayeredWindow(hwnd, screen, &dst, &size, dc, &src, 0, &bf, ULW_ALPHA);
        (void)ok;
        ReleaseDC(nullptr, screen);
    }
};

static HINSTANCE g_hinst = nullptr;
static HWND g_hwnd = nullptr;
static HICON g_icon = nullptr;
static ULONG_PTR g_gdiToken = 0;
static UINT g_taskbarCreated = 0;
static NOTIFYICONDATAW g_nid = {};
static Canvas g_canvas;
static UiState g_ui;
static float g_dpi = 96.0f;
static float g_scale = 1.0f;
static int g_winW = 0;
static int g_winH = 0;
static int g_x = 0;
static int g_y = 0;
static int g_curY = 0;
static bool g_visible = false;
static bool g_tracking = false;
static DWORD g_suppressUntil = 0;
static DWORD g_hideAt = 0;
static HANDLE g_mutex = nullptr;

static wstring g_exePath;
static wstring g_exeDir;
static wstring g_cacheDir;
static wstring g_cacheFile;

// ---------------------------------------------------------------------------
// Small helpers
// ---------------------------------------------------------------------------

static wstring getExePath() {
    wchar_t buf[MAX_PATH * 2] = {};
    DWORD n = GetModuleFileNameW(nullptr, buf, (DWORD)(sizeof(buf) / sizeof(buf[0])));
    return wstring(buf, n);
}

static wstring dirName(const wstring& path) {
    size_t p = path.find_last_of(L"\\/");
    return p == wstring::npos ? path : path.substr(0, p);
}

static wstring localAppData() {
    wchar_t buf[MAX_PATH] = {};
    if (SUCCEEDED(SHGetFolderPathW(nullptr, CSIDL_LOCAL_APPDATA | CSIDL_FLAG_CREATE, nullptr, 0, buf)))
        return buf;
    return L".";
}

static bool fileExists(const wstring& p) {
    DWORD a = GetFileAttributesW(p.c_str());
    return a != INVALID_FILE_ATTRIBUTES && !(a & FILE_ATTRIBUTE_DIRECTORY);
}

static string toUtf8(const wstring& s) {
    if (s.empty()) return "";
    int n = WideCharToMultiByte(CP_UTF8, 0, s.c_str(), (int)s.size(), nullptr, 0, nullptr, nullptr);
    string r(n, '\0');
    WideCharToMultiByte(CP_UTF8, 0, s.c_str(), (int)s.size(), &r[0], n, nullptr, nullptr);
    return r;
}

static wstring fromUtf8(const string& s) {
    if (s.empty()) return L"";
    int n = MultiByteToWideChar(CP_UTF8, 0, s.c_str(), (int)s.size(), nullptr, 0);
    wstring r(n, L'\0');
    MultiByteToWideChar(CP_UTF8, 0, s.c_str(), (int)s.size(), &r[0], n);
    return r;
}

static bool contains(const wstring& hay, const wchar_t* needle) {
    return hay.find(needle) != wstring::npos;
}

static Color blend(Color a, Color b, float t) {
    t = max(0.0f, min(1.0f, t));
    return Color(255,
        (BYTE)(a.GetR() + (b.GetR() - a.GetR()) * t),
        (BYTE)(a.GetG() + (b.GetG() - a.GetG()) * t),
        (BYTE)(a.GetB() + (b.GetB() - a.GetB()) * t));
}

static void fillRound(Graphics& g, const RectF& r, float rad, Color c) {
    if (r.Width <= 0 || r.Height <= 0) return;
    float d = min(rad * 2.0f, min(r.Width, r.Height));
    GraphicsPath p;
    p.AddArc(r.X, r.Y, d, d, 180, 90);
    p.AddArc(r.X + r.Width - d, r.Y, d, d, 270, 90);
    p.AddArc(r.X + r.Width - d, r.Y + r.Height - d, d, d, 0, 90);
    p.AddArc(r.X, r.Y + r.Height - d, d, d, 90, 90);
    p.CloseFigure();
    SolidBrush b(c);
    g.FillPath(&b, &p);
}

static void strokeRound(Graphics& g, const RectF& r, float rad, Color c, float width = 1.0f) {
    if (r.Width <= 0 || r.Height <= 0) return;
    float d = min(rad * 2.0f, min(r.Width, r.Height));
    GraphicsPath p;
    p.AddArc(r.X, r.Y, d, d, 180, 90);
    p.AddArc(r.X + r.Width - d, r.Y, d, d, 270, 90);
    p.AddArc(r.X + r.Width - d, r.Y + r.Height - d, d, d, 0, 90);
    p.AddArc(r.X, r.Y + r.Height - d, d, d, 90, 90);
    p.CloseFigure();
    Pen pen(c, width);
    g.DrawPath(&pen, &p);
}

static void drawText(Graphics& g, const wstring& s, const RectF& r, float size, Color c,
    int style = FontStyleRegular, StringAlignment align = StringAlignmentNear,
    StringAlignment line = StringAlignmentCenter) {
    if (s.empty()) return;
    const wchar_t* face = L"Microsoft YaHei UI";
    FontFamily probe(face);
    if (!probe.IsAvailable()) face = L"Segoe UI";
    FontFamily family(face);
    Font font(&family, size, style, UnitPixel);
    StringFormat fmt;
    fmt.SetAlignment(align);
    fmt.SetLineAlignment(line);
    fmt.SetTrimming(StringTrimmingEllipsisCharacter);
    fmt.SetFormatFlags(StringFormatFlagsNoWrap);
    SolidBrush brush(c);
    g.DrawString(s.c_str(), (INT)s.size(), &font, r, &fmt, &brush);
}

static void drawIcon(Graphics& g, const wchar_t* glyph, const RectF& r, float size, Color c) {
    const wchar_t* face = L"Segoe MDL2 Assets";
    FontFamily probe(face);
    if (!probe.IsAvailable()) face = L"Segoe UI Symbol";
    FontFamily family(face);
    Font font(&family, size, FontStyleRegular, UnitPixel);
    StringFormat fmt;
    fmt.SetAlignment(StringAlignmentCenter);
    fmt.SetLineAlignment(StringAlignmentCenter);
    fmt.SetFormatFlags(StringFormatFlagsNoWrap);
    SolidBrush brush(c);
    g.DrawString(glyph, 1, &font, r, &fmt, &brush);
}

static const wchar_t* deviceGlyph(const wstring& name) {
    wstring n = name;
    for (auto& ch : n) ch = (wchar_t)towlower(ch);
    if (contains(n, L"mouse") || contains(n, L"鼠标")) return L"\uE962";
    if (contains(n, L"watch") || contains(n, L"fit") || contains(n, L"band") || contains(n, L"手表")) return L"\uE916";
    if (contains(n, L"phone") || contains(n, L"redmi") || contains(n, L"huawei") || contains(n, L"honor") ||
        contains(n, L"play") || contains(n, L"手机")) return L"\uE8EA";
    if (contains(n, L"head") || contains(n, L"buds") || contains(n, L"airpod") || contains(n, L"tws") ||
        contains(n, L"speaker") || contains(n, L"耳机") || contains(n, L"音箱")) return L"\uE7F6";
    if (contains(n, L"xbox") || contains(n, L"game") || contains(n, L"controller") || contains(n, L"手柄")) return L"\uE7FC";
    if (contains(n, L"keyboard") || contains(n, L"键盘")) return L"\uE765";
    return L"\uE702";
}

static wstring computerName() {
    wchar_t buf[256] = {};
    DWORD n = 256;
    if (GetComputerNameW(buf, &n)) return buf;
    return L"此电脑";
}

// ---------------------------------------------------------------------------
// Autostart
// ---------------------------------------------------------------------------

static bool isAutostart() {
    wchar_t buf[2048] = {};
    DWORD size = sizeof(buf);
    HKEY key = nullptr;
    if (RegOpenKeyExW(HKEY_CURRENT_USER, L"Software\\Microsoft\\Windows\\CurrentVersion\\Run", 0, KEY_READ, &key) != ERROR_SUCCESS)
        return false;
    LSTATUS st = RegQueryValueExW(key, L"BluetoothPanel", nullptr, nullptr, (LPBYTE)buf, &size);
    RegCloseKey(key);
    return st == ERROR_SUCCESS && buf[0] != 0;
}

static bool setAutostart(bool enable) {
    HKEY key = nullptr;
    if (RegCreateKeyExW(HKEY_CURRENT_USER, L"Software\\Microsoft\\Windows\\CurrentVersion\\Run", 0, nullptr, 0,
        KEY_SET_VALUE, nullptr, &key, nullptr) != ERROR_SUCCESS)
        return false;
    LSTATUS st;
    if (enable) {
        wstring value = L"\"" + g_exePath + L"\" --startup";
        st = RegSetValueExW(key, L"BluetoothPanel", 0, REG_SZ, (const BYTE*)value.c_str(),
            (DWORD)((value.size() + 1) * sizeof(wchar_t)));
    } else {
        st = RegDeleteValueW(key, L"BluetoothPanel");
        if (st == ERROR_FILE_NOT_FOUND) st = ERROR_SUCCESS;
    }
    RegCloseKey(key);
    return st == ERROR_SUCCESS;
}

static bool autostartConfigured() {
    HKEY key = nullptr;
    if (RegOpenKeyExW(HKEY_CURRENT_USER, L"Software\\BluetoothPanel", 0, KEY_READ, &key) != ERROR_SUCCESS)
        return false;
    DWORD value = 0, size = sizeof(value), type = 0;
    LSTATUS st = RegQueryValueExW(key, L"AutostartConfigured", nullptr, &type, (LPBYTE)&value, &size);
    RegCloseKey(key);
    return st == ERROR_SUCCESS && type == REG_DWORD && value == 1;
}

static void markAutostartConfigured() {
    DWORD one = 1;
    RegSetKeyValueW(HKEY_CURRENT_USER, L"Software\\BluetoothPanel", L"AutostartConfigured",
        REG_DWORD, &one, sizeof(one));
}

// ---------------------------------------------------------------------------
// Cache
// ---------------------------------------------------------------------------

static void loadCache() {
    g_ui.nearby.clear();
    g_ui.fromCache = false;
    if (!fileExists(g_cacheFile)) return;
    ifstream f(g_cacheFile.c_str(), ios::binary);
    if (!f) return;
    string all((istreambuf_iterator<char>(f)), istreambuf_iterator<char>());
    wstring text = fromUtf8(all);
    size_t pos = 0;
    while (pos < text.size()) {
        size_t end = text.find(L'\n', pos);
        if (end == wstring::npos) end = text.size();
        wstring line = text.substr(pos, end - pos);
        pos = end + 1;
        if (line.empty() || (line[0] != L'B' && line[0] != L'C')) continue;
        size_t t1 = line.find(L'\t');
        if (t1 == wstring::npos) continue;
        size_t t2 = line.find(L'\t', t1 + 1);
        if (t2 == wstring::npos) continue;
        BtDevice d;
        d.ble = line[0] == L'B';
        d.address = line.substr(t1 + 1, t2 - t1 - 1);
        d.name = line.substr(t2 + 1);
        if (!d.name.empty()) g_ui.nearby.push_back(d);
    }
    g_ui.fromCache = !g_ui.nearby.empty();
}

static void saveCache() {
    if (g_cacheDir.empty()) return;
    CreateDirectoryW(g_cacheDir.c_str(), nullptr);
    string out;
    for (const auto& d : g_ui.nearby) {
        if (d.name.empty()) continue;
        wstring name = d.name;
        for (auto& ch : name) if (ch == L'\t' || ch == L'\r' || ch == L'\n') ch = L' ';
        wstring line = (d.ble ? L"B\t" : L"C\t") + d.address + L"\t" + name + L"\n";
        out += toUtf8(line);
    }
    ofstream f(g_cacheFile.c_str(), ios::binary | ios::trunc);
    if (f) f.write(out.data(), (streamsize)out.size());
}

// ---------------------------------------------------------------------------
// Layout & drawing
// ---------------------------------------------------------------------------

static Layout computeLayout() {
    Layout L;
    L.panel = RectF(kShadow, kShadow, kPanelW, kPanelH);
    L.headerIcon = RectF(kShadow + 18, kShadow + 20, 40, 40);
    L.toggle = RectF(kShadow + 318, kShadow + 28, 46, 26);
    L.hero = RectF(kShadow + 16, kShadow + 86, 350, 92);
    L.sectionY = kShadow + 196;
    L.scanLink = RectF(kShadow + 298, kShadow + 193, 68, 24);

    int rows = (int)g_ui.nearby.size();
    if (rows > 3) rows = 3;
    if (!g_ui.radioOn) rows = 0;
    if (g_ui.scanning && g_ui.nearby.empty()) rows = 0;
    L.card = RectF(kShadow + 16, kShadow + 236, 350, rows > 0 ? rows * 64.0f + 12.0f : 150.0f);
    L.rows = rows;
    for (int i = 0; i < rows; ++i) {
        L.row[i] = RectF(L.card.X + 1, L.card.Y + 6 + i * 64.0f, L.card.Width - 2, 64);
        L.pair[i] = RectF(L.card.X + L.card.Width - 70, L.row[i].Y + 19, 54, 26);
    }
    L.cardBottom = L.card.Y + L.card.Height;
    L.actionsTitleY = kShadow + 462;
    L.actionY = L.actionsTitleY + 24;
    L.action[0] = RectF(kShadow + 16, L.actionY, 110, 64);
    L.action[1] = RectF(kShadow + 136, L.actionY, 110, 64);
    L.action[2] = RectF(kShadow + 256, L.actionY, 110, 64);
    L.footerLineY = kShadow + kPanelH - 50;
    L.footerY = kShadow + kPanelH - 34;
    L.repair = RectF(kShadow + 256, L.footerY - 3, 34, 20);
    L.autostart = RectF(kShadow + 296, L.footerY - 3, 70, 20);
    return L;
}

static void addHit(vector<Hit>& hits, const RectF& r, HitId id, int index = 0) {
    hits.push_back({ r, id, index });
}

static void buildHits(const Layout& L) {
    vector<Hit> hits;
    addHit(hits, L.toggle, HIT_TOGGLE);
    addHit(hits, L.scanLink, HIT_SCAN);
    for (int i = 0; i < L.rows; ++i) {
        addHit(hits, L.row[i], HIT_DEVICE, i);
        addHit(hits, L.pair[i], HIT_PAIR, i);
    }
    addHit(hits, L.action[0], HIT_ADD);
    addHit(hits, L.action[1], HIT_SEND);
    addHit(hits, L.action[2], HIT_SETTINGS);
    addHit(hits, L.repair, HIT_REPAIR);
    addHit(hits, L.autostart, HIT_AUTOSTART);

    POINT pt;
    GetCursorPos(&pt);
    ScreenToClient(g_hwnd, &pt);
    float mx = pt.x / g_scale;
    float my = pt.y / g_scale;
    int hover = -1;
    for (int i = (int)hits.size() - 1; i >= 0; --i) {
        if (hits[i].r.Contains(mx, my)) {
            hover = i;
            break;
        }
    }
    if (hover != g_ui.hover) {
        g_ui.hover = hover;
    }
    // Stash hits in a function-local static is not thread safe, so keep a copy
    // in the window's user data via a small allocated vector.
    vector<Hit>* old = (vector<Hit>*)GetPropW(g_hwnd, L"bth_hits");
    if (old) delete old;
    SetPropW(g_hwnd, L"bth_hits", (HANDLE)new vector<Hit>(hits));
}

static Hit hitAt(float x, float y) {
    vector<Hit>* hits = (vector<Hit>*)GetPropW(g_hwnd, L"bth_hits");
    if (!hits) return { RectF(), HIT_NONE, 0 };
    for (int i = (int)hits->size() - 1; i >= 0; --i) {
        if ((*hits)[i].r.Contains(x, y)) return (*hits)[i];
    }
    return { RectF(), HIT_NONE, 0 };
}

static void drawDeviceRow(Graphics& g, const Layout& L, int i, const BtDevice& d) {
    RectF row = L.row[i];
    bool hover = false;
    vector<Hit>* hits = (vector<Hit>*)GetPropW(g_hwnd, L"bth_hits");
    if (hits && g_ui.hover >= 0 && g_ui.hover < (int)hits->size()) {
        const Hit& h = (*hits)[g_ui.hover];
        hover = (h.id == HIT_DEVICE || h.id == HIT_PAIR) && h.index == i;
    }
    if (hover) fillRound(g, RectF(row.X + 4, row.Y + 2, row.Width - 8, row.Height - 4), 10, kHover);

    RectF circle(row.X + 12, row.Y + 15, 34, 34);
    fillRound(g, circle, 17, kAccentSoft);
    drawIcon(g, deviceGlyph(d.name), circle, 17, kAccent);

    wstring sub = d.connected ? L"已连接" : L"蓝牙设备 · 附近";
    if (!d.ble) sub = d.connected ? L"已连接" : L"经典蓝牙 · 附近";
    drawText(g, d.name, RectF(row.X + 56, row.Y + 11, row.Width - 140, 22), 12.5f, kText,
        FontStyleBold, StringAlignmentNear, StringAlignmentCenter);
    drawText(g, sub, RectF(row.X + 56, row.Y + 33, row.Width - 140, 18), 9.8f, kSub);

    RectF btn = L.pair[i];
    bool btnHover = false;
    if (hits && g_ui.hover >= 0 && g_ui.hover < (int)hits->size()) {
        const Hit& h = (*hits)[g_ui.hover];
        btnHover = h.id == HIT_PAIR && h.index == i;
    }
    fillRound(g, btn, 13, btnHover ? kAccent : kAccentSoft);
    drawText(g, L"配对", btn, 10.0f, btnHover ? Color(255, 255, 255, 255) : kAccent,
        FontStyleRegular, StringAlignmentCenter);

    if (i < L.rows - 1) {
        Pen pen(Color(255, 240, 240, 240), 1);
        g.DrawLine(&pen, row.X + 56, row.Y + row.Height - 0.5f, row.X + row.Width - 14, row.Y + row.Height - 0.5f);
    }
}

static void drawToggle(Graphics& g, const Layout& L) {
    RectF r = L.toggle;
    float t = g_ui.toggleT;
    Color off(255, 198, 198, 198);
    Color on = kAccent;
    fillRound(g, r, r.Height / 2, blend(off, on, t));
    float knobD = r.Height - 6;
    float knobX = r.X + 3 + t * (r.Width - knobD - 6);
    float knobY = r.Y + 3;
    // Soft shadow under the knob.
    SolidBrush shadow(Color(30, 0, 0, 0));
    g.FillEllipse(&shadow, RectF(knobX - 1, knobY + 1, knobD + 2, knobD + 2));
    SolidBrush white(Color(255, 255, 255, 255));
    g.FillEllipse(&white, RectF(knobX, knobY, knobD, knobD));
    if (g_ui.radioBusy) {
        Pen pen(Color(255, 0, 103, 192), 2);
        g.DrawArc(&pen, RectF(knobX + 5, knobY + 5, knobD - 10, knobD - 10), g_ui.spinner * 40, 240);
    }
}

static void drawHeader(Graphics& g, const Layout& L) {
    // Icon badge.
    fillRound(g, L.headerIcon, 12, kAccent);
    drawIcon(g, L"\uE702", L.headerIcon, 22, Color(255, 255, 255, 255));

    drawText(g, L"蓝牙", RectF(L.headerIcon.X + 54, L.headerIcon.Y - 3, 200, 26), 18.0f, kText,
        FontStyleBold, StringAlignmentNear, StringAlignmentCenter);
    wstring sub;
    if (g_ui.radioBusy) sub = L"正在切换…";
    else if (!g_ui.radioKnown) sub = L"蓝牙状态未知";
    else if (g_ui.radioOn) sub = L"已开启 · 可被附近设备发现";
    else sub = L"已关闭";
    drawText(g, sub, RectF(L.headerIcon.X + 54, L.headerIcon.Y + 22, 230, 18), 10.0f, kSub);
    drawToggle(g, L);
}

static void drawHero(Graphics& g, const Layout& L) {
    RectF r = L.hero;
    bool on = g_ui.radioBusy ? g_ui.pendingOn : g_ui.radioOn;
    // GDI+ needs a path for a rounded gradient fill.
    {
        float d = 28.0f;
        GraphicsPath p;
        p.AddArc(r.X, r.Y, d, d, 180, 90);
        p.AddArc(r.X + r.Width - d, r.Y, d, d, 270, 90);
        p.AddArc(r.X + r.Width - d, r.Y + r.Height - d, d, d, 0, 90);
        p.AddArc(r.X, r.Y + r.Height - d, d, d, 90, 90);
        p.CloseFigure();
        if (on) {
            LinearGradientBrush bg(r, Color(255, 234, 243, 255), Color(255, 249, 252, 255),
                LinearGradientModeForwardDiagonal);
            g.FillPath(&bg, &p);
            Pen border(Color(255, 211, 229, 250), 1);
            g.DrawPath(&border, &p);
        } else {
            SolidBrush bg(Color(255, 245, 245, 245));
            g.FillPath(&bg, &p);
            Pen border(Color(255, 232, 232, 232), 1);
            g.DrawPath(&border, &p);
        }
    }

    // Decorative glyph.
    RectF deco(r.X + r.Width - 76, r.Y + 8, 68, 76);
    drawIcon(g, L"\uE702", deco, 54, on ? Color(28, 0, 103, 192) : Color(24, 0, 0, 0));

    RectF icon(r.X + 16, r.Y + 18, 36, 36);
    fillRound(g, icon, 18, on ? Color(38, 0, 103, 192) : Color(255, 235, 235, 235));
    drawIcon(g, L"\uE702", icon, 18, on ? kAccent : kSub);

    wstring title = g_ui.radioBusy ? L"正在切换蓝牙…" : (g_ui.radioOn ? L"蓝牙已开启" : L"蓝牙已关闭");
    wstring sub = g_ui.radioBusy ? L"请稍候" :
        (g_ui.radioOn ? (L"此电脑可被发现为 “" + g_ui.pcName + L"”") : L"打开开关以连接耳机、鼠标或手柄");
    drawText(g, title, RectF(r.X + 62, r.Y + 16, r.Width - 140, 24), 14.0f, on ? kText : Color(255, 90, 90, 90),
        FontStyleBold);
    drawText(g, sub, RectF(r.X + 62, r.Y + 42, r.Width - 130, 22), 10.0f, kSub);
}

static void drawSection(Graphics& g, const Layout& L) {
    drawText(g, L"附近设备", RectF(kShadow + 20, L.sectionY, 160, 22), 12.5f, kText, FontStyleBold);

    wstring sub;
    if (!g_ui.radioOn) {
        sub = L"打开蓝牙后查看附近设备";
    } else if (g_ui.scanning) {
        DWORD sec = (GetTickCount() - g_ui.scanStart) / 1000;
        wchar_t buf[64];
        swprintf(buf, 64, L"正在扫描附近设备… %lus", (unsigned long)sec);
        sub = buf;
    } else if (g_ui.hidden > 0) {
        wchar_t buf[64];
        swprintf(buf, 64, L"已过滤 %d 个未命名设备", g_ui.hidden);
        sub = buf;
    } else if (g_ui.fromCache) {
        sub = L"上次扫描结果";
    } else if (g_ui.nearby.empty()) {
        sub = L"确保设备处于配对模式";
    } else {
        sub = L"点击设备即可打开 Windows 配对向导";
    }
    drawText(g, sub, RectF(kShadow + 20, L.sectionY + 20, 280, 18), 9.6f, kSub);

    bool canScan = g_ui.radioOn && !g_ui.scanning;
    wstring scanText = g_ui.scanning ? L"扫描中" : L"刷新";
    drawIcon(g, L"\uE72C", RectF(L.scanLink.X, L.scanLink.Y + 2, 16, 16), 13,
        canScan ? kAccent : Color(255, 170, 170, 170));
    drawText(g, scanText, RectF(L.scanLink.X + 19, L.scanLink.Y, 48, 22), 10.2f,
        canScan ? kAccent : Color(255, 170, 170, 170));
}

static void drawCard(Graphics& g, const Layout& L) {
    fillRound(g, L.card, 14, kCard);
    strokeRound(g, L.card, 14, kBorder);

    if (L.rows > 0) {
        for (int i = 0; i < L.rows; ++i) drawDeviceRow(g, L, i, g_ui.nearby[i]);
        return;
    }

    if (g_ui.scanning) {
        RectF spin(L.card.X + L.card.Width / 2 - 18, L.card.Y + 26, 36, 36);
        Pen pen(Color(255, 225, 225, 225), 3);
        g.DrawEllipse(&pen, spin);
        Pen pen2(kAccent, 3);
        pen2.SetStartCap(LineCapRound);
        pen2.SetEndCap(LineCapRound);
        g.DrawArc(&pen2, spin, g_ui.spinner * 45, 110);
        drawText(g, L"正在扫描附近设备…", RectF(L.card.X + 20, L.card.Y + 72, L.card.Width - 40, 24),
            12.0f, kText, FontStyleBold, StringAlignmentCenter);
        drawText(g, L"Windows 蓝牙扫描可能需要 10–30 秒，请稍候",
            RectF(L.card.X + 20, L.card.Y + 96, L.card.Width - 40, 20), 9.4f, kSub,
            FontStyleRegular, StringAlignmentCenter);
        return;
    }

    RectF ic(L.card.X + L.card.Width / 2 - 25, L.card.Y + 22, 50, 50);
    fillRound(g, ic, 25, kAccentSoft);
    drawIcon(g, L"\uE702", ic, 22, kAccent);
    wstring title = g_ui.radioOn ? L"未发现命名设备" : L"蓝牙已关闭";
    wstring sub;
    if (!g_ui.radioOn) sub = L"打开开关后即可查看附近设备";
    else if (g_ui.hidden > 0) {
        wchar_t buf[96];
        swprintf(buf, 96, L"已过滤 %d 个未命名设备，试试重新扫描", g_ui.hidden);
        sub = buf;
    } else sub = L"点击右上角“刷新”开始扫描";
    drawText(g, title, RectF(L.card.X + 20, L.card.Y + 80, L.card.Width - 40, 22), 12.0f, kText,
        FontStyleBold, StringAlignmentCenter);
    drawText(g, sub, RectF(L.card.X + 20, L.card.Y + 105, L.card.Width - 40, 30), 9.4f, kSub,
        FontStyleRegular, StringAlignmentCenter);
}

static void drawActions(Graphics& g, const Layout& L) {
    drawText(g, L"快速操作", RectF(kShadow + 20, L.actionsTitleY, 160, 22), 12.0f, kText, FontStyleBold);

    const wchar_t* icons[3] = { L"\uE710", L"\uE724", L"\uE713" };
    const wchar_t* labels[3] = { L"添加设备", L"发送文件", L"蓝牙设置" };
    for (int i = 0; i < 3; ++i) {
        bool hover = false;
        vector<Hit>* hits = (vector<Hit>*)GetPropW(g_hwnd, L"bth_hits");
        if (hits && g_ui.hover >= 0 && g_ui.hover < (int)hits->size()) {
            const Hit& h = (*hits)[g_ui.hover];
            hover = (h.id == HIT_ADD && i == 0) || (h.id == HIT_SEND && i == 1) || (h.id == HIT_SETTINGS && i == 2);
        }
        fillRound(g, L.action[i], 12, hover ? kHover : kCard);
        strokeRound(g, L.action[i], 12, kBorder);
        RectF ic(L.action[i].X + L.action[i].Width / 2 - 11, L.action[i].Y + 9, 22, 22);
        drawIcon(g, icons[i], ic, 17, kAccent);
        drawText(g, labels[i], RectF(L.action[i].X, L.action[i].Y + 34, L.action[i].Width, 20),
            10.2f, kText, FontStyleRegular, StringAlignmentCenter);
    }
}

static void drawFooter(Graphics& g, const Layout& L) {
    Pen line(Color(255, 232, 232, 232), 1);
    g.DrawLine(&line, kShadow + 20, L.footerLineY, kShadow + kPanelW - 20, L.footerLineY);

    drawText(g, L"Bluetooth Panel  v1.0", RectF(kShadow + 20, L.footerY - 3, 220, 20), 9.2f, kSub);

    drawText(g, L"修复", L.repair, 9.2f, kAccent, FontStyleRegular, StringAlignmentCenter);
    RectF box(L.autostart.X, L.autostart.Y + 2, 13, 13);
    if (g_ui.autostart) {
        fillRound(g, box, 6.5f, kAccent);
        drawIcon(g, L"\uE73E", box, 8, Color(255, 255, 255, 255));
    } else {
        strokeRound(g, box, 6.5f, Color(255, 170, 170, 170), 1.2f);
    }
    drawText(g, L"开机自启", RectF(L.autostart.X + 18, L.autostart.Y, 60, 18), 9.0f,
        g_ui.autostart ? kText : kSub);
}

static void drawToast(Graphics& g) {    DWORD now = GetTickCount();
    if (g_ui.toast.empty() || (int32_t)(g_ui.toastUntil - now) <= 0) return;
    int remain = (int)(g_ui.toastUntil - now);
    BYTE a = (BYTE)min(235, 80 + remain);
    RectF measure(0, 0, 340, 34);
    FontFamily family(L"Microsoft YaHei UI");
    Font font(&family, 9.8f, FontStyleRegular, UnitPixel);
    StringFormat fmt;
    fmt.SetAlignment(StringAlignmentCenter);
    fmt.SetLineAlignment(StringAlignmentCenter);
    RectF box(0, 0, 340, 34);
    RectF out;
    g.MeasureString(g_ui.toast.c_str(), (INT)g_ui.toast.size(), &font, box, &fmt, &out);
    float w = min(340.0f, out.Width + 34);
    RectF r(kShadow + (kPanelW - w) / 2, kShadow + kPanelH - 94, w, 34);
    fillRound(g, r, 17, Color(a, 28, 28, 30));
    SolidBrush b(Color(245, 255, 255, 255));
    g.DrawString(g_ui.toast.c_str(), (INT)g_ui.toast.size(), &font, r, &fmt, &b);
}

static void render() {
    if (!g_hwnd) return;
    if (g_winW <= 0 || g_winH <= 0) return;
    g_canvas.resize(g_winW, g_winH);
    g_canvas.begin();
    Graphics& g = *g_canvas.g;
    g.ScaleTransform(g_scale, g_scale);

    Layout L = computeLayout();
    buildHits(L);

    // Soft shadow.
    for (int i = 12; i >= 1; --i) {
        float a = 3.0f + (12 - i) * 0.7f;
        RectF sr(L.panel.X - i, L.panel.Y - i + 3, L.panel.Width + i * 2, L.panel.Height + i * 2);
        fillRound(g, sr, 14 + i, Color((BYTE)a, 0, 0, 0));
    }
    fillRound(g, L.panel, 14, kPanel);
    strokeRound(g, L.panel, 14, Color(255, 218, 218, 218));

    drawHeader(g, L);
    drawHero(g, L);
    drawSection(g, L);
    drawCard(g, L);
    drawActions(g, L);
    drawFooter(g, L);
    drawToast(g);

    float alphaF = g_ui.showT;
    BYTE alpha = (BYTE)(min(255.0f, 220.0f * alphaF + 35.0f));
    int dy = (int)((1.0f - g_ui.showT) * 12.0f * g_scale);
    g_curY = g_y + dy;
    g_canvas.present(g_hwnd, g_x, g_curY, alpha);
}

// ---------------------------------------------------------------------------
// Actions
// ---------------------------------------------------------------------------

static void showToast(const wstring& text) {
    g_ui.toast = text;
    g_ui.toastUntil = GetTickCount() + 2600;
    SetTimer(g_hwnd, kAnimTimer, 16, nullptr);
    render();
}

static void hidePanel() {
    if (!g_visible) return;
    g_visible = false;
    g_hideAt = GetTickCount();
    ShowWindow(g_hwnd, SW_HIDE);
}

static void startAnim() {
    SetTimer(g_hwnd, kAnimTimer, 16, nullptr);
}

static void startScan();

static void showPanel() {
    if (!g_hwnd) return;
    RECT work = {};
    SystemParametersInfoW(SPI_GETWORKAREA, 0, &work, 0);
    g_winW = (int)lround(kWinW * g_scale);
    g_winH = (int)lround(kWinH * g_scale);
    g_x = work.right - g_winW - (int)lround(8 * g_scale);
    g_y = work.bottom - g_winH - (int)lround(8 * g_scale);
    g_curY = g_y + (int)lround(12 * g_scale);
    g_ui.showT = 0.0f;
    g_canvas.resize(g_winW, g_winH);
    SetWindowPos(g_hwnd, HWND_TOPMOST, g_x, g_y, g_winW, g_winH, SWP_NOACTIVATE | SWP_SHOWWINDOW);
    ShowWindow(g_hwnd, SW_SHOW);
    SetForegroundWindow(g_hwnd);
    g_visible = true;
    g_suppressUntil = GetTickCount() + 260;
    g_ui.hover = -1;
    startAnim();
    render();

    if (g_ui.radioKnown && g_ui.radioOn && !g_ui.scanning && !g_ui.scannedThisRun) {
        startScan();
    }
}

static void togglePanel() {
    if (g_visible) hidePanel();
    else showPanel();
}

static void openSettings() {
    hidePanel();
    ShellExecuteW(nullptr, L"open", L"ms-settings:bluetooth", nullptr, nullptr, SW_SHOWNORMAL);
}

static void openPairingWizard() {
    wchar_t sys[MAX_PATH] = {};
    GetSystemDirectoryW(sys, MAX_PATH);
    wstring exe = wstring(sys) + L"\\DevicePairingWizard.exe";
    hidePanel();
    if (fileExists(exe)) {
        ShellExecuteW(nullptr, L"open", exe.c_str(), nullptr, nullptr, SW_SHOWNORMAL);
    } else {
        ShellExecuteW(nullptr, L"open", L"ms-settings:bluetooth", nullptr, nullptr, SW_SHOWNORMAL);
    }
}

static void sendFile() {
    hidePanel();
    wchar_t sys[MAX_PATH] = {};
    GetSystemDirectoryW(sys, MAX_PATH);
    wstring exe = wstring(sys) + L"\\fsquirt.exe";
    if (fileExists(exe)) {
        wstring args = L"-send";
        ShellExecuteW(nullptr, L"open", exe.c_str(), args.c_str(), nullptr, SW_SHOWNORMAL);
    } else {
        showToast(L"未找到 Windows 蓝牙文件传输组件");
    }
}

static void runRepair() {
    wstring script = g_exeDir + L"\\repair-bluetooth.ps1";
    if (!fileExists(script)) {
        showToast(L"未找到修复脚本，请重新安装完整包");
        return;
    }
    hidePanel();
    wstring params = L"-NoProfile -ExecutionPolicy Bypass -File \"" + script + L"\"";
    SHELLEXECUTEINFOW sei = {};
    sei.cbSize = sizeof(sei);
    sei.lpVerb = L"runas";
    sei.lpFile = L"powershell.exe";
    sei.lpParameters = params.c_str();
    sei.nShow = SW_SHOWNORMAL;
    if (!ShellExecuteExW(&sei)) {
        showToast(L"修复需要管理员权限，操作已取消");
    }
}

static void startScan() {
    if (g_ui.scanning) return;
    if (!g_ui.radioOn) {
        showToast(L"请先打开蓝牙");
        return;
    }
    g_ui.scanning = true;
    g_ui.scanStart = GetTickCount();
    g_ui.fromCache = false;
    g_ui.scannedThisRun = true;
    startAnim();
    render();
    HWND hwnd = g_hwnd;
    thread([hwnd]() {
        BtScanResult* r = new BtScanResult(BtService::scanNearby());
        PostMessageW(hwnd, WM_APP_SCAN_DONE, 0, (LPARAM)r);
    }).detach();
}

static void doToggle() {
    if (g_ui.radioBusy) return;
    if (!g_ui.radioKnown) {
        showToast(L"未检测到蓝牙适配器");
        return;
    }
    bool target = !g_ui.radioOn;
    g_ui.radioBusy = true;
    g_ui.pendingOn = target;
    startAnim();
    render();
    HWND hwnd = g_hwnd;
    thread([hwnd, target]() {
        bool ok = BtService::setRadioState(target);
        PostMessageW(hwnd, WM_APP_RADIO_DONE, ok ? 1 : 0, target ? 1 : 0);
    }).detach();
}

static void activateHit(const Hit& h) {
    switch (h.id) {
    case HIT_TOGGLE:
        doToggle();
        break;
    case HIT_SCAN:
        startScan();
        break;
    case HIT_DEVICE:
    case HIT_PAIR:
        openPairingWizard();
        break;
    case HIT_ADD:
        openPairingWizard();
        break;
    case HIT_SEND:
        sendFile();
        break;
    case HIT_SETTINGS:
        openSettings();
        break;
    case HIT_REPAIR:
        runRepair();
        break;
    case HIT_AUTOSTART:
        g_ui.autostart = !g_ui.autostart;
        if (!setAutostart(g_ui.autostart)) {
            g_ui.autostart = !g_ui.autostart;
            showToast(L"无法修改开机自启设置");
        } else {
            markAutostartConfigured();
            showToast(g_ui.autostart ? L"已设为开机自启动" : L"已取消开机自启动");
        }
        render();
        break;
    default:
        break;
    }
}

// ---------------------------------------------------------------------------
// Tray & menu
// ---------------------------------------------------------------------------

static void addTrayIcon() {
    g_nid = {};
    g_nid.cbSize = sizeof(g_nid);
    g_nid.hWnd = g_hwnd;
    g_nid.uID = kTrayId;
    g_nid.uFlags = NIF_ICON | NIF_MESSAGE | NIF_TIP | NIF_SHOWTIP;
    g_nid.uCallbackMessage = WM_APP_TRAY;
    g_nid.hIcon = g_icon ? g_icon : LoadIconW(nullptr, IDI_APPLICATION);
    wcscpy_s(g_nid.szTip, L"蓝牙快控");
    Shell_NotifyIconW(NIM_ADD, &g_nid);
    g_nid.uVersion = NOTIFYICON_VERSION_4;
    Shell_NotifyIconW(NIM_SETVERSION, &g_nid);
}

static void removeTrayIcon() {
    Shell_NotifyIconW(NIM_DELETE, &g_nid);
}

static void showTrayMenu() {
    POINT pt;
    GetCursorPos(&pt);
    HMENU menu = CreatePopupMenu();
    AppendMenuW(menu, MF_STRING, kMenuOpen, L"打开蓝牙面板");
    AppendMenuW(menu, MF_STRING, kMenuToggle, g_ui.radioOn ? L"关闭蓝牙" : L"打开蓝牙");
    AppendMenuW(menu, MF_STRING, kMenuScan, L"扫描附近设备");
    AppendMenuW(menu, MF_SEPARATOR, 0, nullptr);
    AppendMenuW(menu, MF_STRING | (g_ui.autostart ? MF_CHECKED : 0), kMenuAutostart, L"开机自启动");
    AppendMenuW(menu, MF_STRING, kMenuRepair, L"修复蓝牙连接（管理员）");
    AppendMenuW(menu, MF_SEPARATOR, 0, nullptr);
    AppendMenuW(menu, MF_STRING, kMenuSettings, L"Windows 蓝牙设置");
    AppendMenuW(menu, MF_SEPARATOR, 0, nullptr);
    AppendMenuW(menu, MF_STRING, kMenuExit, L"退出");
    SetForegroundWindow(g_hwnd);
    g_suppressUntil = GetTickCount() + 300;
    int cmd = TrackPopupMenu(menu, TPM_RETURNCMD | TPM_RIGHTBUTTON | TPM_NONOTIFY, pt.x, pt.y, 0, g_hwnd, nullptr);
    DestroyMenu(menu);
    PostMessageW(g_hwnd, WM_NULL, 0, 0);
    if (cmd) PostMessageW(g_hwnd, WM_COMMAND, cmd, 0);
}

// ---------------------------------------------------------------------------
// Window procedure
// ---------------------------------------------------------------------------

static void onTimer() {
    bool need = false;
    DWORD now = GetTickCount();
    if (g_ui.showT < 1.0f) {
        g_ui.showT = min(1.0f, g_ui.showT + 0.16f);
        need = true;
    }
    float target = g_ui.radioBusy ? (g_ui.pendingOn ? 1.0f : 0.0f) : (g_ui.radioOn ? 1.0f : 0.0f);
    if (fabs(g_ui.toggleT - target) > 0.01f) {
        g_ui.toggleT += (target - g_ui.toggleT) * 0.28f;
        if (fabs(g_ui.toggleT - target) < 0.01f) g_ui.toggleT = target;
        need = true;
    }
    if (g_ui.scanning) {
        g_ui.spinner += 0.23f;
        need = true;
    }
    if (g_ui.toastUntil && (int32_t)(g_ui.toastUntil - now) > 0) need = true;
    else if (g_ui.toastUntil && (int32_t)(g_ui.toastUntil - now) <= 0) {
        g_ui.toast.clear();
        g_ui.toastUntil = 0;
        need = true;
    }
    render();
    if (!need) KillTimer(g_hwnd, kAnimTimer);
}

static LRESULT CALLBACK WndProc(HWND hwnd, UINT msg, WPARAM wParam, LPARAM lParam) {
    switch (msg) {
    case WM_CREATE:
        g_hwnd = hwnd;
        addTrayIcon();
        return 0;

    case WM_ERASEBKGND:
        return 1;

    case WM_PAINT: {
        PAINTSTRUCT ps;
        BeginPaint(hwnd, &ps);
        EndPaint(hwnd, &ps);
        render();
        return 0;
    }

    case WM_MOUSEMOVE: {
        if (!g_tracking) {
            TRACKMOUSEEVENT tme = { sizeof(tme), TME_LEAVE, hwnd, 0 };
            TrackMouseEvent(&tme);
            g_tracking = true;
        }
        float x = GET_X_LPARAM(lParam) / g_scale;
        float y = GET_Y_LPARAM(lParam) / g_scale;
        vector<Hit>* hits = (vector<Hit>*)GetPropW(hwnd, L"bth_hits");
        int old = g_ui.hover;
        g_ui.hover = -1;
        if (hits) {
            for (int i = (int)hits->size() - 1; i >= 0; --i) {
                if ((*hits)[i].r.Contains(x, y)) {
                    g_ui.hover = i;
                    break;
                }
            }
        }
        if (old != g_ui.hover) render();
        return 0;
    }

    case WM_MOUSELEAVE:
        g_tracking = false;
        if (g_ui.hover != -1) {
            g_ui.hover = -1;
            render();
        }
        return 0;

    case WM_LBUTTONUP: {
        float x = GET_X_LPARAM(lParam) / g_scale;
        float y = GET_Y_LPARAM(lParam) / g_scale;
        Hit h = hitAt(x, y);
        if (h.id != HIT_NONE) activateHit(h);
        return 0;
    }

    case WM_KEYDOWN:
        if (wParam == VK_ESCAPE) hidePanel();
        return 0;

    case WM_ACTIVATE:
        if (LOWORD(wParam) == WA_INACTIVE) {
            DWORD now = GetTickCount();
            if (g_visible && now > g_suppressUntil) hidePanel();
        }
        return 0;

    case WM_TIMER:
        if (wParam == kAnimTimer) {
            onTimer();
            return 0;
        }
        break;

    case WM_APP_TRAY: {
        UINT ev = LOWORD(lParam);
        if (ev == WM_LBUTTONUP || ev == NIN_SELECT || ev == NIN_KEYSELECT) {
            if (g_visible && GetTickCount() - g_hideAt < 250) {
                // The click that hid the flyout should not immediately reopen it.
                return 0;
            }
            togglePanel();
        } else if (ev == WM_RBUTTONUP || ev == WM_CONTEXTMENU) {
            showTrayMenu();
        }
        return 0;
    }

    case WM_COMMAND:
        switch (LOWORD(wParam)) {
        case kMenuOpen: showPanel(); break;
        case kMenuToggle:
            if (!g_visible) showPanel();
            doToggle();
            break;
        case kMenuScan:
            showPanel();
            startScan();
            break;
        case kMenuSettings: openSettings(); break;
        case kMenuAutostart:
            g_ui.autostart = !g_ui.autostart;
            if (!setAutostart(g_ui.autostart)) {
                g_ui.autostart = !g_ui.autostart;
                showToast(L"无法修改开机自启设置");
            } else {
                markAutostartConfigured();
                showToast(g_ui.autostart ? L"已设为开机自启动" : L"已取消开机自启动");
            }
            break;
        case kMenuRepair: runRepair(); break;
        case kMenuExit: DestroyWindow(hwnd); break;
        default: break;
        }
        return 0;

    case WM_APP_SCAN_DONE: {
        BtScanResult* r = (BtScanResult*)lParam;
        g_ui.scanning = false;
        if (r) {
            if (SUCCEEDED(r->hr) && r->radioOn) {
                g_ui.nearby = r->devices;
                g_ui.hidden = r->hidden;
                g_ui.total = r->total;
                g_ui.fromCache = false;
                saveCache();
                if (g_ui.nearby.empty()) {
                    wchar_t buf[96];
                    swprintf(buf, 96, L"未发现命名设备，已过滤 %d 个未知设备", g_ui.hidden);
                    showToast(buf);
                }
            } else {
                showToast(L"扫描失败，请检查蓝牙服务");
            }
            delete r;
        }
        startAnim();
        render();
        return 0;
    }

    case WM_APP_RADIO_DONE: {
        bool ok = wParam != 0;
        bool target = lParam != 0;
        g_ui.radioBusy = false;
        if (ok) {
            g_ui.radioOn = target;
            g_ui.radioKnown = true;
            showToast(target ? L"蓝牙已开启" : L"蓝牙已关闭");
            if (target) {
                startScan();
            } else {
                g_ui.scanning = false;
            }
        } else {
            showToast(L"切换失败，请检查蓝牙服务");
        }
        startAnim();
        render();
        return 0;
    }

    case WM_APP_SHOW:
        showPanel();
        return 0;

    case WM_DPICHANGED: {
        g_dpi = (float)HIWORD(wParam);
        g_scale = g_dpi / 96.0f;
        if (g_visible) {
            g_winW = (int)lround(kWinW * g_scale);
            g_winH = (int)lround(kWinH * g_scale);
            g_canvas.resize(g_winW, g_winH);
            showPanel();
        }
        return 0;
    }

    case WM_DISPLAYCHANGE:
        if (g_visible) showPanel();
        return 0;

    case WM_DESTROY:
        removeTrayIcon();
        vector<Hit>* hits = (vector<Hit>*)GetPropW(hwnd, L"bth_hits");
        if (hits) {
            delete hits;
            RemovePropW(hwnd, L"bth_hits");
        }
        PostQuitMessage(0);
        return 0;
    }

    if (msg == g_taskbarCreated && g_taskbarCreated != 0) {
        addTrayIcon();
        return 0;
    }
    return DefWindowProcW(hwnd, msg, wParam, lParam);
}

// ---------------------------------------------------------------------------
// Entry point
// ---------------------------------------------------------------------------

static bool hasArg(const wchar_t* arg) {
    int argc = 0;
    LPWSTR* argv = CommandLineToArgvW(GetCommandLineW(), &argc);
    bool found = false;
    for (int i = 1; i < argc; ++i) {
        if (_wcsicmp(argv[i], arg) == 0) found = true;
    }
    LocalFree(argv);
    return found;
}

int WINAPI wWinMain(HINSTANCE hinst, HINSTANCE, PWSTR, int) {
    g_hinst = hinst;
    g_exePath = getExePath();
    g_exeDir = dirName(g_exePath);
    g_cacheDir = localAppData() + L"\\BluetoothPanel";
    g_cacheFile = g_cacheDir + L"\\devices.txt";
    g_ui.pcName = computerName();

    // Single instance.
    g_mutex = CreateMutexW(nullptr, FALSE, kMutexName);
    if (g_mutex && GetLastError() == ERROR_ALREADY_EXISTS) {
        HWND old = FindWindowW(kClassName, nullptr);
        if (old) PostMessageW(old, WM_APP_SHOW, 0, 0);
        return 0;
    }

    GdiplusStartupInput gdiInput;
    GdiplusStartup(&g_gdiToken, &gdiInput, nullptr);

    HDC screen = GetDC(nullptr);
    g_dpi = (float)GetDeviceCaps(screen, LOGPIXELSX);
    ReleaseDC(nullptr, screen);
    if (g_dpi < 96.0f) g_dpi = 96.0f;
    g_scale = g_dpi / 96.0f;
    g_winW = (int)lround(kWinW * g_scale);
    g_winH = (int)lround(kWinH * g_scale);

    BtService::initialize();
    BtRadioState initialRadio = BtService::radioState();
    g_ui.radioOn = initialRadio == BtRadioState::On;
    g_ui.radioKnown = initialRadio != BtRadioState::Unknown;
    g_ui.toggleT = g_ui.radioOn ? 1.0f : 0.0f;
    loadCache();

    bool startup = hasArg(L"--startup");
    bool noAutostart = hasArg(L"--no-autostart");
    if (!noAutostart && !autostartConfigured()) {
        setAutostart(true);
        markAutostartConfigured();
    }
    g_ui.autostart = isAutostart();

    WNDCLASSEXW wc = {};
    wc.cbSize = sizeof(wc);
    wc.lpfnWndProc = WndProc;
    wc.hInstance = hinst;
    wc.hCursor = LoadCursorW(nullptr, IDC_ARROW);
    wc.lpszClassName = kClassName;
    wc.hIcon = (HICON)LoadImageW(hinst, MAKEINTRESOURCEW(101), IMAGE_ICON, 32, 32, LR_DEFAULTCOLOR);
    wc.hIconSm = (HICON)LoadImageW(hinst, MAKEINTRESOURCEW(101), IMAGE_ICON, 16, 16, LR_DEFAULTCOLOR);
    RegisterClassExW(&wc);

    g_icon = (HICON)LoadImageW(hinst, MAKEINTRESOURCEW(101), IMAGE_ICON, 32, 32, LR_DEFAULTCOLOR);
    if (!g_icon) g_icon = LoadIconW(nullptr, IDI_APPLICATION);

    g_hwnd = CreateWindowExW(WS_EX_LAYERED | WS_EX_TOOLWINDOW | WS_EX_TOPMOST, kClassName, L"蓝牙快控",
        WS_POPUP, 0, 0, g_winW, g_winH, nullptr, nullptr, hinst, nullptr);
    if (!g_hwnd) return 1;

    g_taskbarCreated = RegisterWindowMessageW(L"TaskbarCreated");
    g_canvas.resize(g_winW, g_winH);

    if (!startup) {
        showPanel();
    }

    MSG msg;
    while (GetMessageW(&msg, nullptr, 0, 0) > 0) {
        TranslateMessage(&msg);
        DispatchMessageW(&msg);
    }

    if (g_mutex) CloseHandle(g_mutex);
    GdiplusShutdown(g_gdiToken);
    BtService::shutdown();
    return 0;
}
