#!/usr/bin/env python3
"""
Plex Music Rater
---------------------------------------------------------------
Dark-mode tkinter GUI for browsing and rating music in your Plex library.

Requirements:   pip install plexapi
Plex token:     https://support.plex.tv/articles/204059436
"""

import tkinter as tk
from tkinter import ttk, messagebox
import threading, json, os, pathlib, math, urllib.request, io, hashlib

try:
    from plexapi.server import PlexServer
    _HAVE_PLEX = True
except ImportError:
    _HAVE_PLEX = False

# ── Palette ──────────────────────────────────────────────────┐
BG     = '#121214'
SIDE   = '#0c0c0e'
SURF   = '#1a1a1e'
PANEL  = '#232328'
ACCENT = '#7c5cfc'
TEXT   = '#f0f0f5'
MUTED  = '#8b8b9a'
DIM    = '#555560'
BORD   = '#2a2a32'
SELBG  = '#322e4a'
STAR_G = '#ffd24d'
STAR_D = '#3e3e48'
GREEN  = '#3ee08e'
ORANGE = '#fca15d'
WHITE  = '#ffffff'

# ── Fonts ────────────────────────────────────────────────
FT = ('Inter', 18, 'bold')
FB = ('Inter', 11, 'bold')
FU = ('Inter', 11)
FS = ('Inter',  9)
FM = ('Inter', 10)

# ── Config helpers ──────────────────────────────────────────────────
CONFIG_DIR = pathlib.Path.home() / '.config' / 'plex_music_rater'
CONFIG_FILE = CONFIG_DIR / 'config.json'

def _load_config():
    if CONFIG_FILE.exists():
        try:
            with open(CONFIG_FILE, 'r', encoding='utf-8') as f:
                return json.load(f)
        except Exception:
            pass
    return {}

def _save_config(data):
    CONFIG_DIR.mkdir(parents=True, exist_ok=True)
    with open(CONFIG_FILE, 'w', encoding='utf-8') as f:
        json.dump(data, f, indent=2)

# ── Rating helpers ──────────────────────────────────────────────
def _to_stars(plex_r):
    if not plex_r:
        return 0
    return max(1, min(5, int(float(plex_r) / 2 + 0.5)))

def _to_plex(stars):
    return float(stars * 2)

def _dur(ms):
    if not ms:
        return '–'
    s = int(ms) // 1000
    m, sec = divmod(s, 60)
    h, m = divmod(m, 60)
    if h:
        return f'{h}:{m:02d}:{sec:02d}'
    return f'{m}:{sec:02d}'


# ─── Rounded Button (canvas-based) ───────────────────────────
class RoundedButton(tk.Canvas):
    def __init__(self, parent, text='', command=None, font=FU,
                 bg=ACCENT, fg=WHITE, active_bg=None, radius=8,
                 padx=20, pady=6, width=None, height=None, **kw):
        self._bg = bg
        self._fg = fg
        self._active_bg = active_bg or self._darker(bg, 0.85)
        self._radius = radius
        self._command = command
        self._text = text
        self._font = font
        self._padx = padx
        self._pady = pady
        self._hover = False

        tmp = tk.Label(parent)
        tmp.config(font=font, text=text)
        tw = tmp.winfo_reqwidth() + padx * 2
        th = tmp.winfo_reqheight() + pady * 2
        tmp.destroy()

        w = width or tw
        h = height or th
        super().__init__(parent, width=w, height=h, bg=parent['bg'],
                         highlightthickness=0, **kw)
        self.bind('<Enter>', self._on_enter)
        self.bind('<Leave>', self._on_leave)
        self.bind('<Button-1>', self._on_click)
        self._draw()

    def _darker(self, hexcol, factor):
        r = int(hexcol[1:3], 16)
        g = int(hexcol[3:5], 16)
        b = int(hexcol[5:7], 16)
        r, g, b = int(r * factor), int(g * factor), int(b * factor)
        return f'#{r:02x}{g:02x}{b:02x}'

    def _draw(self):
        self.delete('all')
        w = int(self.winfo_reqwidth())
        h = int(self.winfo_reqheight())
        r = self._radius
        fill = self._active_bg if self._hover else self._bg
        self.create_oval(0, 0, r * 2, r * 2, outline='', fill=fill)
        self.create_oval(w - r * 2, 0, w, r * 2, outline='', fill=fill)
        self.create_oval(0, h - r * 2, r * 2, h, outline='', fill=fill)
        self.create_oval(w - r * 2, h - r * 2, w, h, outline='', fill=fill)
        self.create_rectangle(r, 0, w - r, h, outline='', fill=fill)
        self.create_rectangle(0, r, w, h - r, outline='', fill=fill)
        self.create_text(w // 2, h // 2, text=self._text,
                         fill=self._fg, font=self._font, anchor='center')

    def _on_enter(self, _):
        self._hover = True
        self._draw()
        self.config(cursor='hand2')

    def _on_leave(self, _):
        self._hover = False
        self._draw()
        self.config(cursor='')

    def _on_click(self, _):
        if self._command:
            self._command()

    def set_text(self, text):
        self._text = text
        self._draw()


# ─── Application ──────────────────────────────────────────────────
class PlexMusicRater(tk.Tk):

    def __init__(self):
        super().__init__()
        self.title('Plex Music Rater')
        self.geometry('1260x800')
        self.minsize(900, 600)
        self.configure(bg=BG)

        self._plex        = None
        self._lib_secs    = []
        self._all_art     = []
        self._vis_art     = []
        self._iid_track   = {}
        self._hdr_iids    = set()
        self._hover_iid   = None
        self._hover_col   = None
        self._album_cache = {}   # key -> PhotoImage
        self._rating_db   = {}   # (artist, title, stars) -> bool for dupe check
        self._config      = _load_config()

        self._build()
        self._restore_geometry()

    def _restore_geometry(self):
        geo = self._config.get('geometry')
        if geo:
            self.geometry(geo)

    def _do_save_settings(self):
        self._config['geometry']    = self.geometry()
        self._config['last_url']    = self._url.get()
        self._config['last_token']  = self._tok.get()
        _save_config(self._config)

    # ── Construction ──────────────────────────────────────────────────
    def _build(self):
        if not _HAVE_PLEX:
            self._show_err('plexapi is not installed.\n\npip install plexapi')
            return
        self._style_ttk()
        self._build_topbar()
        tk.Frame(self, height=1, bg=BORD).pack(fill='x')
        body = tk.Frame(self, bg=BG)
        body.pack(fill='both', expand=True)
        self._build_sidebar(body)
        sep = tk.Frame(body, width=1, bg=BORD)
        sep.pack(side='left', fill='y')
        self._build_tracks(body)
        self._build_statusbar()
        self.protocol('WM_DELETE_WINDOW', self._on_close)

    def _show_err(self, msg):
        f = tk.Frame(self, bg=BG)
        f.pack(expand=True)
        tk.Label(f, text='✕', font=('Inter', 40), fg=ACCENT,
                 bg=BG).pack(pady=(0, 10))
        tk.Label(f, text=msg, font=FU, fg=MUTED, bg=BG,
                 justify='center').pack()

    def _on_close(self):
        self._do_save_settings()
        self.destroy()

    def _style_ttk(self):
        s = ttk.Style(self)
        s.theme_use('clam')
        s.configure('Plex.Treeview',
                      background=BG, foreground=TEXT,
                      fieldbackground=BG, borderwidth=0,
                      font=FU, rowheight=36)
        s.configure('Plex.Treeview.Heading',
                      background=SURF, foreground=MUTED,
                      font=FS, relief='flat')
        s.map('Plex.Treeview',
              background=[('selected', SELBG)],
              foreground=[('selected', TEXT)])
        s.configure('Vertical.TScrollbar',
                      background=SURF, troughcolor=BG,
                      arrowcolor=DIM, bordercolor=BG, width=10)

    def _build_topbar(self):
        bar = tk.Frame(self, bg=SURF, padx=20, pady=12)
        bar.pack(fill='x')

        tk.Label(bar, text='◈', font=('Inter', 20, 'bold'),
                 fg=ACCENT, bg=SURF).pack(side='left')
        tk.Label(bar, text=' Plex Music Rater', font=FT, fg=TEXT,
                 bg=SURF).pack(side='left', padx=(4, 30))

        tk.Label(bar, text='Server', fg=MUTED, bg=SURF,
                 font=FS).pack(side='left')
        last_url = self._config.get('last_url', 'http://localhost:32400')
        self._url = tk.StringVar(value=last_url)
        ue = tk.Entry(bar, textvariable=self._url, width=28,
                      bg=PANEL, fg=TEXT, insertbackground=TEXT,
                      relief='flat', font=FM, bd=0)
        ue.pack(side='left', padx=(6, 18), ipady=4)
        ue.bind('<Return>', lambda _: self._connect())

        tk.Label(bar, text='Token', fg=MUTED, bg=SURF,
                 font=FS).pack(side='left')
        last_tok = self._config.get('last_token', '')
        self._tok = tk.StringVar(value=last_tok)
        te = tk.Entry(bar, textvariable=self._tok, width=32,
                      show='•', bg=PANEL, fg=TEXT,
                      insertbackground=TEXT, relief='flat',
                      font=FM, bd=0)
        te.pack(side='left', padx=(6, 16), ipady=4)
        te.bind('<Return>', lambda _: self._connect())

        self._cbtn = RoundedButton(bar, text='Connect',
                                   command=self._connect,
                                   bg=ACCENT, fg=WHITE, font=FM,
                                   padx=22, pady=5)
        self._cbtn.pack(side='left', padx=(0, 8))

        self._cmsg = tk.Label(bar, text='', fg=MUTED, bg=SURF, font=FS)
        self._cmsg.pack(side='left', padx=10)

    def _build_sidebar(self, parent):
        sb = tk.Frame(parent, bg=SIDE, width=250)
        sb.pack(side='left', fill='y')
        sb.pack_propagate(False)

        f = tk.Frame(sb, bg=SIDE)
        f.pack(fill='x', pady=(18, 0), padx=16)
        tk.Label(f, text='LIBRARIES', font=FS, fg=DIM, bg=SIDE,
                 anchor='w').pack(fill='x')
        tk.Frame(f, height=1, bg=BORD).pack(fill='x', pady=(4, 0))

        self._lib_box = tk.Listbox(sb, bg=SIDE, fg=TEXT,
                                    selectbackground=ACCENT,
                                    selectforeground=WHITE,
                                    relief='flat', bd=0,
                                    highlightthickness=0,
                                    font=FU, activestyle='none',
                                    cursor='hand2', height=3)
        self._lib_box.pack(fill='x', padx=12, pady=(6, 0))
        self._lib_box.bind('<<ListboxSelect>>', self._on_lib)

        tk.Frame(sb, height=1, bg=BORD).pack(fill='x', pady=14, padx=16)

        f = tk.Frame(sb, bg=SIDE, padx=16)
        f.pack(fill='x', pady=(0, 8))
        tk.Label(f, text='ARTISTS', font=FS, fg=DIM, bg=SIDE,
                 anchor='w').pack(fill='x')

        self._sq = tk.StringVar()
        self._art_search = tk.Entry(f, textvariable=self._sq, width=99,
                                    bg=PANEL, fg=MUTED,
                                    insertbackground=TEXT,
                                    relief='flat', font=FS, bd=0)
        self._art_search.pack(fill='x', ipady=5, pady=(4, 0))
        PH = 'Search artists...'
        self._art_search.insert(0, PH)

        def fi(e, w=self._art_search):
            if w.get() == PH:
                w.delete(0, 'end')
                w.config(fg=TEXT)

        def fo(e, w=self._art_search):
            if not w.get():
                w.insert(0, PH)
                w.config(fg=MUTED)

        self._art_search.bind('<FocusIn>',  fi)
        self._art_search.bind('<FocusOut>', fo)
        self._sq.trace_add('write', lambda *_: self._filter())

        af = tk.Frame(sb, bg=SIDE)
        af.pack(fill='both', expand=True, padx=12, pady=(0, 10))
        asb = ttk.Scrollbar(af)
        asb.pack(side='right', fill='y')
        self._art_box = tk.Listbox(af, bg=SIDE, fg=TEXT,
                                    selectbackground=ACCENT,
                                    selectforeground=WHITE,
                                    relief='flat', bd=0,
                                    highlightthickness=0,
                                    font=FU, activestyle='none',
                                    cursor='hand2',
                                    yscrollcommand=asb.set)
        self._art_box.pack(fill='both', expand=True)
        asb.config(command=self._art_box.yview)
        self._art_box.bind('<<ListboxSelect>>', self._on_artist)

    def _build_tracks(self, parent):
        main = tk.Frame(parent, bg=BG)
        main.pack(side='left', fill='both', expand=True)

        self._crumb = tk.Label(main,
                               text='Connect to your Plex server to begin',
                               fg=MUTED, bg=SURF, font=FM,
                               anchor='w', padx=18, pady=10)
        self._crumb.pack(fill='x')
        tk.Frame(main, height=1, bg=BORD).pack(fill='x')

        cols = ('thumb', 'num', 'title', 'album', 'dur', 'rating')
        self._tree = ttk.Treeview(main, columns=cols, show='headings',
                                   style='Plex.Treeview',
                                   selectmode='browse')

        for col_id, heading, anchor, width, stretch in [
            ('thumb',  '',         'center',  48, False),
            ('num',    '#',        'e',       42, False),
            ('title',  'Title',    'w',      340, True),
            ('album',  'Album',    'w',      230, True),
            ('dur',    'Duration', 'center',  72, False),
            ('rating', 'Rating',   'w',      115, False),
        ]:
            self._tree.heading(col_id, text=heading, anchor=anchor)
            self._tree.column(col_id, width=width, anchor=anchor,
                               stretch=stretch, minwidth=max(30, width // 2))

        self._tree.tag_configure('odd',     background=BG)
        self._tree.tag_configure('even',    background=SURF)
        self._tree.tag_configure('alb_hdr', background='#1a1a1e',
                                  foreground=MUTED, font=FB)

        vsb = ttk.Scrollbar(main, command=self._tree.yview)
        self._tree.configure(yscrollcommand=vsb.set)
        vsb.pack(side='right', fill='y')
        self._tree.pack(fill='both', expand=True, padx=1, pady=1)

        self._tree.bind('<Button-1>', self._on_click)
        self._tree.bind('<Motion>',   self._on_motion)

    def _build_statusbar(self):
        bar = tk.Frame(self, bg=SURF)
        bar.pack(fill='x', side='bottom')
        tk.Frame(bar, height=1, bg=BORD).pack(fill='x', side='top')

        self._stat_dot = tk.Canvas(bar, width=8, height=8, bg=SURF,
                                   highlightthickness=0)
        self._stat_dot.pack(side='left', padx=(12, 0))
        self._draw_dot('idle')

        self._sv = tk.StringVar(value='Not connected')
        tk.Label(bar, textvariable=self._sv, fg=MUTED, bg=SURF,
                 font=FS, anchor='w', padx=8, pady=2).pack(side='left')
        self._cv = tk.StringVar()
        tk.Label(bar, textvariable=self._cv, fg=DIM, bg=SURF,
                 font=FS, anchor='e', padx=12).pack(side='right')

    def _draw_dot(self, state):
        self._stat_dot.delete('all')
        colors = {'idle': DIM, 'busy': ORANGE, 'ok': GREEN, 'err': '#f04e4e'}
        c = colors.get(state, DIM)
        self._stat_dot.create_oval(0, 0, 8, 8, fill=c, outline='')

    # ── Connect ──────────────────────────────────────────────────────────
    def _connect(self):
        url = self._url.get().strip().rstrip('/')
        tok = self._tok.get().strip()
        if not url or not tok:
            self._cmsg.config(text='URL and token required.', fg=ORANGE)
            return
        self._do_save_settings()
        self._cbtn.set_text('Connecting...')
        self._cmsg.config(text='', fg=MUTED)
        self._draw_dot('busy')
        threading.Thread(target=self._connect_bg,
                         args=(url, tok), daemon=True).start()

    def _connect_bg(self, url, tok):
        try:
            srv = PlexServer(url, tok, timeout=12)
            self.after(0, lambda: self._connected(srv))
        except Exception as e:
            m = str(e)[:70]
            self.after(0, lambda: self._conn_fail(m))

    def _connected(self, srv):
        self._plex = srv
        self._cbtn.set_text('Connected')
        self._cmsg.config(text=f'  {srv.friendlyName}', fg=GREEN)
        self._st(f'Connected  ·  {srv.friendlyName}')
        self._draw_dot('ok')
        self._load_libs()

    def _conn_fail(self, msg):
        self._draw_dot('err')
        self._cbtn._command = self._connect
        self._cbtn.set_text('Connect')
        self._cmsg.config(text=f'  {msg}', fg='#f04e4e')

    # ── Libraries ─────────────────────────────────────────────────────────
    def _load_libs(self):
        secs = [s for s in self._plex.library.sections() if s.type == 'artist']
        self._lib_secs = secs
        self._lib_box.delete(0, 'end')
        for s in secs:
            self._lib_box.insert('end', f'  ♪  {s.title}')
        self._lib_box.config(height=max(1, min(6, len(secs))))
        if secs:
            self._lib_box.selection_set(0)
            self._on_lib(None)

    def _on_lib(self, _):
        sel = self._lib_box.curselection()
        if not sel:
            return
        sec = self._lib_secs[sel[0]]
        self._st(f'Loading "{sec.title}"...')
        self._clear_tracks()
        self._crumb.config(text=f'  {sec.title}  --  select an artist')
        self._art_box.delete(0, 'end')
        self._all_art.clear()
        self._vis_art.clear()
        threading.Thread(target=self._load_art_bg,
                         args=(sec,), daemon=True).start()

    def _load_art_bg(self, sec):
        try:
            arts = sec.all()
            self.after(0, lambda: self._set_arts(arts, sec.title))
        except Exception as e:
            self.after(0, lambda: self._st(f'Library load failed: {e}'))

    def _set_arts(self, arts, lib):
        self._all_art = arts
        self._filter()
        self._crumb.config(text=f'  {lib}  --  select an artist')
        self._st(f'{lib}  ·  {len(arts)} artist{"s" if len(arts) != 1 else ""}')

    # ── Artist filter ─────────────────────────────────────────────────────
    def _filter(self):
        raw = self._sq.get()
        q = '' if raw == 'Search artists...' else raw.lower()
        self._art_box.delete(0, 'end')
        self._vis_art = [a for a in self._all_art
                         if not q or q in a.title.lower()]
        for a in self._vis_art:
            self._art_box.insert('end', f'  {a.title}')

    # ── Tracks ────────────────────────────────────────────────────────────
    def _on_artist(self, _):
        sel = self._art_box.curselection()
        if not sel:
            return
        artist = self._vis_art[sel[0]]
        self._crumb.config(text=f'  {artist.title}')
        self._st(f'Loading tracks for "{artist.title}"...')
        self._clear_tracks()
        threading.Thread(target=self._load_tracks_bg,
                         args=(artist,), daemon=True).start()

    def _load_tracks_bg(self, artist):
        try:
            tracks = sorted(artist.tracks(),
                            key=lambda t: (t.parentTitle or '', t.index or 0))
            self.after(0, lambda: self._render(tracks))
        except Exception as e:
            self.after(0, lambda: self._st(f'Track load failed: {e}'))

    def _clear_tracks(self):
        self._tree.delete(*self._tree.get_children())
        self._iid_track.clear()
        self._hdr_iids.clear()
        self._cv.set('')

    def _get_thumb(self, track):
        try:
            thumb_url = track.thumbUrl
            if not thumb_url:
                return None
            key = hashlib.md5(thumb_url.encode()).hexdigest()[:16]
            if key in self._album_cache:
                return self._album_cache[key]
            return None
        except Exception:
            return None

    def _render(self, tracks):
        self._clear_tracks()
        prev_album = None
        row_n = 0

        for t in tracks:
            album = t.parentTitle or '–'

            if album != prev_album:
                hid = self._tree.insert('', 'end', tags=('alb_hdr',),
                                         values=('', '', f'  {album}', '', '', ''))
                self._hdr_iids.add(hid)
                prev_album = album
                row_n = 0

            row_n += 1
            stars = _to_stars(t.userRating)
            tag = 'even' if row_n % 2 == 0 else 'odd'
            iid = self._tree.insert('', 'end', tags=(tag,), values=(
                '',
                t.index or row_n,
                t.title or '–',
                album,
                _dur(t.duration),
                '★' * stars + '☆' * (5 - stars),
            ))
            self._iid_track[iid] = t

        n = len(tracks)
        self._cv.set(f'{n} track{"s" if n != 1 else ""}')
        self._st(f'Showing {n} track{"s" if n != 1 else ""}  --  click a ★ to rate')

    # ── Rating ────────────────────────────────────────────────────────────
    def _on_click(self, event):
        col = self._tree.identify_column(event.x)
        row = self._tree.identify_row(event.y)
        if not row or col != '#6' or row in self._hdr_iids:
            return
        bbox = self._tree.bbox(row, col)
        if not bbox:
            return
        cx, _, cw, _ = bbox
        offset = max(0, event.x - cx)
        clicked = max(1, min(5, int(offset * 5 / max(1, cw * 0.70)) + 1))

        track = self._iid_track.get(row)
        if track is None:
            return
        current = _to_stars(track.userRating)
        new_stars = 0 if clicked == current else clicked
        self._apply_rating(row, track, new_stars)

    def _on_motion(self, event):
        col = self._tree.identify_column(event.x)
        row = self._tree.identify_row(event.y)
        if col == '#6' and row and row not in self._hdr_iids:
            self._tree.config(cursor='hand2')
        else:
            self._tree.config(cursor='')

    def _apply_rating(self, iid, track, stars):
        old_stars = _to_stars(track.userRating)
        artist_name = getattr(track, 'grandparentTitle', '') or getattr(track, 'parentTitle', '')
        song_title = track.title or '–'

        if stars and old_stars == stars:
            messagebox.showwarning(
                'Duplicate Rating',
                f'"{song_title}" by {artist_name}\nalready has a {stars}-star rating.',
                parent=self
            )
            return

        v = list(self._tree.item(iid, 'values'))
        v[5] = '★' * stars + '☆' * (5 - stars)
        self._tree.item(iid, values=v)

        plex_val = _to_plex(stars)
        threading.Thread(target=self._rate_bg,
                         args=(iid, track, plex_val, stars, old_stars),
                         daemon=True).start()

    def _rate_bg(self, iid, track, plex_val, stars, old_stars):
        try:
            track.rate(plex_val)
            track.userRating = plex_val
            lbl = 'cleared' if not stars else '★' * stars + '☆' * (5 - stars)
            self.after(0, lambda: self._st(f'"{track.title}"  →  {lbl}'))
        except Exception as ex:
            def revert():
                if self._tree.exists(iid):
                    v = list(self._tree.item(iid, 'values'))
                    v[5] = '★' * old_stars + '☆' * (5 - old_stars)
                    self._tree.item(iid, values=v)
                self._st(f'Rating failed: {ex}')
            self.after(0, revert)

    # ── Status helper ─────────────────────────────────────────────────────
    def _st(self, msg):
        self._sv.set(msg)


if __name__ == '__main__':
    if not _HAVE_PLEX:
        print('Error: plexapi not installed.')
        print('Run:   pip install plexapi')
    else:
        PlexMusicRater().mainloop()