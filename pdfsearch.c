/*
 * Copyright (c) 2026, Barry Martin
 * SPDX-License-Identifier: BSD-2-Clause
 */

/*
 * pdfsearch - search a PDF (local file or URL) and show matches in context.
 *
 * Build:   cc -O2 -Wall -Wextra -o pdfsearch pdfsearch.c
 * Needs:   pdftotext (poppler-utils)  +  fetch (FreeBSD) or curl, for URLs
 *
 * Highlights
 *   - No shell: external tools are run with fork/execvp (no command injection)
 *   - Phrases match across line breaks, hyphenated line-ends and ligatures
 *   - Whole-word, regex (POSIX ERE), multi-term OR / same-page AND searches
 *   - Matches merged into readable result blocks, grouped under page headings
 *   - Summary header with hit-density map of the whole document
 *   - Extraction cache, argv interface and an interactive browser
 *   - Export to plain text or Markdown
 */

#define _GNU_SOURCE
#include <ctype.h>
#include <errno.h>
#include <getopt.h>
#include <limits.h>
#include <regex.h>
#include <signal.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <sys/ioctl.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

#ifndef PATH_MAX
#define PATH_MAX 4096
#endif

#define VERSION        "1.1"
#define DEFAULT_CTX    3
#define EXPAND_CTX     10
#define MAX_EXPRS      64
#define MAX_WRAP       120
#define MAX_RULE       100
#define MAP_CELLS      60
#define TOP_PAGES      8

/* Realistic browser User-Agent so CDNs/servers do not reject fetch/curl outright. */
static const char *USER_AGENT =
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/124.0 Safari/537.36";

/* ------------------------------------------------------------------ */
/* Small utilities                                                     */
/* ------------------------------------------------------------------ */

/* Print an error message prefixed with the program name and exit with status 1. */
static void die(const char *fmt, ...) __attribute__((noreturn, format(printf, 1, 2)));
static void die(const char *fmt, ...) {
    va_list ap;
    fprintf(stderr, "pdfsearch: ");
    va_start(ap, fmt);
    vfprintf(stderr, fmt, ap);
    va_end(ap);
    fputc('\n', stderr);
    exit(1);
}

/* Checked memory allocation wrappers: fail fast rather than propagating NULL. */
static void *xmalloc(size_t n) {
    void *p = malloc(n ? n : 1);
    if (!p) die("out of memory");
    return p;
}
static void *xcalloc(size_t n, size_t sz) {
    void *p = calloc(n ? n : 1, sz ? sz : 1);
    if (!p) die("out of memory");
    return p;
}
static void *xrealloc(void *p, size_t n) {
    p = realloc(p, n ? n : 1);
    if (!p) die("out of memory");
    return p;
}
static char *xstrdup(const char *s) {
    char *p = strdup(s);
    if (!p) die("out of memory");
    return p;
}

/* Generic dynamic array append macro with exponential capacity growth. */
#define VEC_PUSH(arr, n, cap, val)                                         \
    do {                                                                   \
        if ((n) >= (cap)) {                                                \
            (cap) = (cap) ? (cap) * 2 : 64;                                \
            (arr) = xrealloc((arr), (cap) * sizeof(*(arr)));               \
        }                                                                  \
        (arr)[(n)++] = (val);                                              \
    } while (0)

/* Number of decimal digits required to format a non-negative integer. */
static int digits(int n) {
    int d = 1;
    while (n >= 10) { n /= 10; d++; }
    return d;
}

static int min_i(int a, int b) { return a < b ? a : b; }
static int max_i(int a, int b) { return a > b ? a : b; }

/*
 * Advance byte offset `pos` to the start of the next UTF-8 code point within
 * a buffer of length `len`. Skips continuation bytes (10xxxxxx).
 */
static size_t utf8_next(const char *s, size_t len, size_t pos) {
    if (pos >= len) return len;
    pos++;
    while (pos < len && ((unsigned char)s[pos] & 0xC0) == 0x80) pos++;
    return pos;
}

/* Number of terminal columns (approximate: one column per UTF-8 code point). */
static int utf8_cols(const char *s, int a, int b) {
    int n = 0;
    for (int i = a; i < b; i++)
        if (((unsigned char)s[i] & 0xC0) != 0x80) n++;
    return n;
}

/* Detect whether the active locale uses UTF-8 encoding. */
static bool utf8_locale(void) {
    const char *v = getenv("LC_ALL");
    if (!v || !*v) v = getenv("LC_CTYPE");
    if (!v || !*v) v = getenv("LANG");
    return v && (strcasestr(v, "utf-8") || strcasestr(v, "utf8"));
}

/*
 * Search $PATH for an executable named `name` without invoking a shell.
 * Used to give clear installation diagnostics before fork/execvp.
 */
static bool have_cmd(const char *name) {
    const char *path = getenv("PATH");
    if (!path) path = "/usr/bin:/bin";
    char *copy = xstrdup(path), *save = NULL;
    bool found = false;
    for (char *d = strtok_r(copy, ":", &save); d; d = strtok_r(NULL, ":", &save)) {
        char full[PATH_MAX];
        snprintf(full, sizeof full, "%s/%s", *d ? d : ".", name);
        if (access(full, X_OK) == 0) { found = true; break; }
    }
    free(copy);
    return found;
}

/*
 * Execute an external program directly via fork + execvp (never through /bin/sh).
 * If `set_ua` is true, sets HTTP_USER_AGENT in the child environment (honored
 * by FreeBSD's libfetch / fetch(1)). Returns the child's exit code, or -1.
 */
static int run_argv(char *const argv[], bool set_ua) {
    pid_t pid = fork();
    if (pid < 0) return -1;
    if (pid == 0) {
        if (set_ua) setenv("HTTP_USER_AGENT", USER_AGENT, 1);
        execvp(argv[0], argv);
        _exit(127);
    }
    int st;
    while (waitpid(pid, &st, 0) < 0)
        if (errno != EINTR) return -1;
    return WIFEXITED(st) ? WEXITSTATUS(st) : -1;
}

/*
 * Read a line of arbitrary length from `fp` using POSIX getline() and strip
 * trailing CR/LF characters. Returns false on EOF or read error.
 */
static bool read_line_dyn(FILE *fp, char **buf, size_t *cap) {
    ssize_t n = getline(buf, cap, fp);
    if (n < 0) return false;
    while (n > 0 && ((*buf)[n - 1] == '\n' || (*buf)[n - 1] == '\r'))
        (*buf)[--n] = 0;
    return true;
}

/* ------------------------------------------------------------------ */
/* Temp files & cleanup                                                */
/* ------------------------------------------------------------------ */

/*
 * Paths to temporary files/directories are stored in static buffers so both
 * atexit() and async signal handlers can remove them cleanly without malloc().
 */
static char g_tmpdir[PATH_MAX], g_tmp_pdf[PATH_MAX + 64], g_tmp_txt[PATH_MAX + 64],
            g_cache_part[PATH_MAX + 128];

/* Only async-signal-safe calls (unlink/rmdir) so it may run in a signal handler. */
static void cleanup_tmp(void) {
    if (g_tmp_pdf[0])    unlink(g_tmp_pdf);
    if (g_tmp_txt[0])    unlink(g_tmp_txt);
    if (g_cache_part[0]) unlink(g_cache_part);
    if (g_tmpdir[0])     rmdir(g_tmpdir);
}

static void on_signal(int sig) {
    cleanup_tmp();
    _exit(128 + sig);
}

/* Lazily create a private temporary directory under $TMPDIR or /tmp. */
static void make_tmpdir(void) {
    if (g_tmpdir[0]) return;
    const char *base = getenv("TMPDIR");
    if (!base || !*base) base = "/tmp";
    if (strlen(base) + 20 >= sizeof g_tmpdir)
        die("TMPDIR path is too long");
    snprintf(g_tmpdir, sizeof g_tmpdir, "%s/pdfsearch.XXXXXX", base);
    if (!mkdtemp(g_tmpdir)) {
        g_tmpdir[0] = 0;
        die("cannot create temporary directory: %s", strerror(errno));
    }
}

/* Recursively create directories (mode 0700), similar to `mkdir -p`. */
static bool mkdir_p(const char *path) {
    char buf[PATH_MAX];
    size_t len = strlen(path);
    if (!path || !*path || len >= sizeof buf) return false;
    memcpy(buf, path, len + 1);
    for (char *p = buf + 1; *p; p++) {
        if (*p == '/') {
            *p = 0;
            if (mkdir(buf, 0700) < 0 && errno != EEXIST) return false;
            *p = '/';
        }
    }
    return mkdir(buf, 0700) == 0 || errno == EEXIST;
}

/* 64-bit FNV-1a hash used to name per-source cache files deterministically. */
static unsigned long long fnv1a(const char *s) {
    unsigned long long h = 1469598103934665603ULL;
    for (; *s; s++) { h ^= (unsigned char)*s; h *= 1099511628211ULL; }
    return h;
}

/* ------------------------------------------------------------------ */
/* Configuration                                                       */
/* ------------------------------------------------------------------ */

typedef struct {
    int   ctx;                  /* lines of surrounding context */
    bool  word, regex, casesens, all_terms;
    int   first, last;          /* page range, 0 = unset */
    bool  layout;               /* pass -layout to pdftotext */
    const char *outfile;        /* export path (-o), NULL for terminal */
    bool  interactive, batch, refresh, nocache, summary_only, ascii, quiet, is_text;
    int   color;                /* 0 auto, 1 always, 2 never */
} Config;

static void info(const Config *c, const char *fmt, ...) {
    if (c->quiet) return;
    va_list ap;
    va_start(ap, fmt);
    vfprintf(stderr, fmt, ap);
    va_end(ap);
    fputc('\n', stderr);
}

/* ------------------------------------------------------------------ */
/* Document model                                                      */
/* ------------------------------------------------------------------ */

typedef struct { char *text; int len; int page; int num; } Line;
typedef struct { int first_line; int count; int number; } Page;

typedef struct {
    char *buf;                  /* raw backing buffer; lines point into it */
    Line *lines; size_t nlines, caplines;
    Page *pages; size_t npages, cappages;
    int   first_page;
} Doc;

/*
 * Clean a line in place (output is strictly <= input length):
 *  - drops C0/DEL control characters and UTF-8 C1 controls (U+0080..U+009F),
 *    preventing hostile PDFs from injecting terminal escape sequences
 *  - converts tabs, NBSP, and Unicode thin/line spaces into ASCII spaces
 *  - strips soft hyphens (U+00AD), zero-width spaces/joiners, and BOM
 *  - straightens curly quotes and Unicode dashes/hyphens (U+2010/U+2011)
 *  - expands typographic ligatures (ff, fi, fl, ffi, ffl, st) to ASCII
 *    so searches match what the user types
 */
static size_t sanitize(char *s, size_t len) {
    size_t r = 0, w = 0;
    while (r < len) {
        unsigned char c = (unsigned char)s[r];
        if (c < 0x20) {
            if (c == '\t') s[w++] = ' ';
            r++;
        } else if (c == 0x7f) {
            r++;
        } else if (c == 0xC2 && r + 1 < len) {
            unsigned char d = (unsigned char)s[r + 1];
            if (d == 0xA0)               { s[w++] = ' '; }
            else if (d == 0xAD)          { /* soft hyphen */ }
            else if (d >= 0x80 && d <= 0x9F) { /* C1 control */ }
            else { s[w++] = (char)c; s[w++] = (char)d; }
            r += 2;
        } else if (c == 0xE2 && r + 2 < len && (unsigned char)s[r + 1] == 0x80) {
            unsigned char d = (unsigned char)s[r + 2];
            if ((d >= 0x80 && d <= 0x8A) || d == 0xAF || d == 0xA8 || d == 0xA9)
                s[w++] = ' ';
            else if (d >= 0x8B && d <= 0x8F) { /* zero-width / marks */ }
            else if (d == 0x90 || d == 0x91) s[w++] = '-';
            else if (d == 0x98 || d == 0x99) s[w++] = '\'';
            else if (d == 0x9C || d == 0x9D) s[w++] = '"';
            else { s[w++] = (char)c; s[w++] = s[r + 1]; s[w++] = (char)d; }
            r += 3;
        } else if (c == 0xEF && r + 2 < len) {
            unsigned char b = (unsigned char)s[r + 1], d = (unsigned char)s[r + 2];
            if (b == 0xAC && d >= 0x80 && d <= 0x86) {
                static const char *lig[] = { "ff", "fi", "fl", "ffi", "ffl", "st", "st" };
                for (const char *p = lig[d - 0x80]; *p; p++) s[w++] = *p;
            } else if (b == 0xBB && d == 0xBF) {
                /* UTF-8 BOM */
            } else {
                s[w++] = (char)c; s[w++] = (char)b; s[w++] = (char)d;
            }
            r += 3;
        } else {
            s[w++] = (char)c;
            r++;
        }
    }
    return w;
}

static void doc_add_line(Doc *d, char *start, size_t len, int page_no, int num) {
    len = sanitize(start, len);
    while (len && start[len - 1] == ' ') len--;      /* trim trailing blanks */
    start[len] = 0;
    Line L = { start, (int)len, page_no, num };
    VEC_PUSH(d->lines, d->nlines, d->caplines, L);
}

/*
 * Load extracted text (from pdftotext or -T input) into memory. Pages are
 * delimited by ASCII form-feed ('\f'). Returns the number of non-whitespace
 * bytes observed; 0 indicates a scanned/image-only PDF with no text layer.
 */
static size_t doc_load(Doc *d, const char *path, int first_page) {
    memset(d, 0, sizeof *d);
    d->first_page = first_page;

    FILE *f = fopen(path, "rb");
    if (!f) die("cannot open '%s': %s", path, strerror(errno));
    struct stat st;
    if (fstat(fileno(f), &st) != 0) die("cannot stat '%s': %s", path, strerror(errno));
    size_t n = (size_t)st.st_size;
    d->buf = xmalloc(n + 1);
    if (n > 0 && fread(d->buf, 1, n, f) != n) die("read error on '%s'", path);
    fclose(f);
    d->buf[n] = 0;

    size_t nonblank = 0;
    for (size_t i = 0; i < n; i++)
        if (!isspace((unsigned char)d->buf[i])) nonblank++;

    char *p = d->buf, *bend = d->buf + n;
    int page_no = first_page;
    while (p < bend) {
        char *ff = memchr(p, '\f', (size_t)(bend - p));
        char *cend = ff ? ff : bend;
        *cend = 0;                                 /* terminate the page chunk */

        /*
         * pdftotext normally emits '\f' at the end of every page (occasionally
         * followed by a final newline). If we are past the last '\f' and
         * already loaded at least one page, ignore trailing whitespace so we
         * do not create a spurious extra page. Interior blank pages (\f\f)
         * still have ff != NULL and are kept to preserve page numbers.
         */
        if (!ff && d->npages > 0) {
            bool only_ws = true;
            for (const char *q = p; q < cend; q++) {
                if (!isspace((unsigned char)*q)) { only_ws = false; break; }
            }
            if (only_ws) break;
        }

        Page pg = { (int)d->nlines, 0, page_no };
        int num = 1;
        char *ls = p;
        while (ls < cend) {
            char *nl = memchr(ls, '\n', (size_t)(cend - ls));
            size_t len = nl ? (size_t)(nl - ls) : (size_t)(cend - ls);
            if (nl) *nl = 0;
            doc_add_line(d, ls, len, page_no, num++);
            if (!nl) break;
            ls = nl + 1;
        }
        while (d->nlines > (size_t)pg.first_line && d->lines[d->nlines - 1].len == 0)
            d->nlines--;                           /* drop trailing blank lines */
        pg.count = (int)d->nlines - pg.first_line;
        VEC_PUSH(d->pages, d->npages, d->cappages, pg);

        page_no++;
        if (!ff) break;
        p = ff + 1;
    }
    return nonblank;
}

static void doc_free(Doc *d) {
    free(d->buf); free(d->lines); free(d->pages);
    memset(d, 0, sizeof *d);
}

/* ------------------------------------------------------------------ */
/* Search terms                                                        */
/* ------------------------------------------------------------------ */

typedef struct {
    char   *text;
    size_t  len;
    regex_t re;
    bool    is_re;
} Term;

static void free_terms(Term *t, int n) {
    for (int i = 0; i < n; i++) {
        free(t[i].text);
        if (t[i].is_re) regfree(&t[i].re);
    }
    free(t);
}

/*
 * Normalize a user-supplied search term the same way document lines are
 * normalized (ligatures, curly quotes, collapsed spaces) and optionally compile
 * it as a POSIX Extended Regular Expression.
 */
static bool compile_term(Term *t, const char *src, const Config *c,
                         char *err, size_t errsz) {
    memset(t, 0, sizeof *t);
    char *s = xstrdup(src);
    size_t len = sanitize(s, strlen(s));
    s[len] = 0;

    /* Trim leading/trailing spaces and collapse internal runs of spaces. */
    size_t w = 0;
    bool pend = false;
    for (size_t i = 0; i < len; i++) {
        if (s[i] == ' ') { pend = true; continue; }
        if (pend && w) s[w++] = ' ';
        pend = false;
        s[w++] = s[i];
    }
    s[w] = 0;
    if (w == 0) {
        snprintf(err, errsz, "empty search term");
        free(s);
        return false;
    }
    t->text = s;
    t->len = w;
    if (c->regex) {
        int rc = regcomp(&t->re, s, REG_EXTENDED | (c->casesens ? 0 : REG_ICASE));
        if (rc != 0) {
            char msg[200];
            regerror(rc, &t->re, msg, sizeof msg);
            snprintf(err, errsz, "bad regular expression '%s': %s", s, msg);
            free(s);
            t->text = NULL;
            return false;
        }
        t->is_re = true;
    }
    return true;
}

/* ------------------------------------------------------------------ */
/* Results                                                             */
/* ------------------------------------------------------------------ */

typedef struct { int line; int c0, c1; } Span;                  /* per-line highlight */
typedef struct { int page_idx; size_t span_a, span_b; int line_a, line_b; } Hit;
typedef struct { int page_idx, start, end; size_t hit_a, hit_b; } Block;
typedef struct { size_t s, e; int term; } Range;                /* match in norm[] */

typedef struct {
    Hit   *hits;   size_t nhits,   caphits;
    Span  *spans;  size_t nspans,  capspans;
    Block *blocks; size_t nblocks, capblocks;
    int   *line_span;           /* index of first Span for each line (size nlines+1) */
    int   *page_hits;           /* match count per page */
    int    pages_with_hits;
} Results;

typedef struct {
    Config cfg;
    Doc    doc;
    Term  *terms; int nterms;
    Results res;
    char   source[PATH_MAX + 8];
} Session;

static void free_results(Results *r) {
    free(r->hits); free(r->spans); free(r->blocks);
    free(r->line_span); free(r->page_hits);
    memset(r, 0, sizeof *r);
}

/* Word-constituent check for -w (treats non-ASCII UTF-8 bytes as word chars). */
static inline bool is_word(unsigned char c) {
    return isalnum(c) || c == '_' || c >= 0x80;
}

static bool word_ok(const char *n, size_t nlen, size_t s, size_t e) {
    if (is_word((unsigned char)n[s]) && s > 0 && is_word((unsigned char)n[s - 1])) return false;
    if (is_word((unsigned char)n[e - 1]) && e < nlen && is_word((unsigned char)n[e])) return false;
    return true;
}

/*
 * Flatten one page into a contiguous search buffer `norm`:
 *  - consecutive spaces and line breaks collapse into a single space
 *  - soft line-break hyphenation ("instruc-\ntor") is rejoined when a letter
 *    precedes '-' and a lowercase ASCII letter begins the next line
 *  - parallel arrays `lof[]` and `cof[]` map each byte of `norm` back to its
 *    exact (line, column) in the original Doc lines; lof[i] == -1 marks a
 *    synthetic space inserted at a line break so multi-line matches highlight
 *    cleanly across lines without false column offsets
 */
static size_t normalize_page(const Doc *d, const Page *pg, char *norm, int *lof, int *cof) {
    size_t n = 0;
    bool pending = false, joined = false;
    int pl = -1, pc = 0;

    for (int k = 0; k < pg->count; k++) {
        int li = pg->first_line + k;
        const char *t = d->lines[li].text;
        int len = d->lines[li].len, i = 0, end = len;
        bool join = false;

        if (joined) { while (i < len && t[i] == ' ') i++; joined = false; }

        if (len >= 2 && t[len - 1] == '-' && k + 1 < pg->count &&
            (isalpha((unsigned char)t[len - 2]) || (unsigned char)t[len - 2] >= 0x80)) {
            const char *nx = d->lines[li + 1].text;
            while (*nx == ' ') nx++;
            if (islower((unsigned char)*nx)) { join = true; end = len - 1; }
        }

        for (; i < end; i++) {
            if (t[i] == ' ') {
                if (!pending) { pending = true; pl = li; pc = i; }
                continue;
            }
            if (pending) {
                if (n > 0) { norm[n] = ' '; lof[n] = pl; cof[n] = pc; n++; }
                pending = false;
            }
            norm[n] = t[i]; lof[n] = li; cof[n] = i; n++;
        }
        if (join) joined = true;
        else if (!pending) { pending = true; pl = -1; pc = 0; }
    }
    norm[n] = 0;
    return n;
}

/* Sort match ranges by start offset ascending, then longest match first. */
static int range_cmp(const void *a, const void *b) {
    const Range *x = a, *y = b;
    if (x->s != y->s) return x->s < y->s ? -1 : 1;
    if (x->e != y->e) return x->e > y->e ? -1 : 1;
    return 0;
}

/*
 * Locate all occurrences of term `t` in normalized page text `norm` and
 * append them to `rg`. Returns true if at least one match was recorded.
 */
static bool find_all(const Term *t, int ti, const char *norm, size_t nlen,
                     const Config *c, Range **rg, size_t *n, size_t *cap) {
    bool any = false;
    if (t->is_re) {
        size_t off = 0;
        while (off <= nlen) {
            regmatch_t pm;
            if (regexec(&t->re, norm + off, 1, &pm, off ? REG_NOTBOL : 0) != 0) break;
            size_t s = off + (size_t)pm.rm_so, e = off + (size_t)pm.rm_eo;
            if (e == s) {
                if (s >= nlen) break;
                off = utf8_next(norm, nlen, s);
                continue;
            }
            if (c->word && !word_ok(norm, nlen, s, e)) {
                off = utf8_next(norm, nlen, s);
                continue;
            }
            Range r = { s, e, ti };
            VEC_PUSH(*rg, *n, *cap, r);
            any = true;
            off = e;
        }
    } else {
        const char *p = norm, *m;
        while ((m = c->casesens ? strstr(p, t->text) : strcasestr(p, t->text)) != NULL) {
            size_t s = (size_t)(m - norm), e = s + t->len;
            if (c->word && !word_ok(norm, nlen, s, e)) {
                p = norm + utf8_next(norm, nlen, s);
                continue;
            }
            Range r = { s, e, ti };
            VEC_PUSH(*rg, *n, *cap, r);
            any = true;
            p = m + t->len;
        }
    }
    return any;
}

/*
 * Group hits into display blocks by expanding each hit by cfg.ctx lines and
 * merging any blocks on the same page that overlap or touch.
 */
static void build_blocks(Session *s) {
    Results *r = &s->res;
    free(r->blocks);
    r->blocks = NULL; r->nblocks = r->capblocks = 0;

    for (size_t i = 0; i < r->nhits; i++) {
        const Hit *h = &r->hits[i];
        const Page *pg = &s->doc.pages[h->page_idx];
        int lo = max_i(pg->first_line, h->line_a - s->cfg.ctx);
        int hi = min_i(pg->first_line + pg->count - 1, h->line_b + s->cfg.ctx);
        if (r->nblocks) {
            Block *b = &r->blocks[r->nblocks - 1];
            if (b->page_idx == h->page_idx && lo <= b->end + 1) {
                b->end = max_i(b->end, hi);
                b->hit_b = i + 1;
                continue;
            }
        }
        Block nb = { h->page_idx, lo, hi, i, i + 1 };
        VEC_PUSH(r->blocks, r->nblocks, r->capblocks, nb);
    }
}

/* Execute the search across every loaded page and populate `s->res`. */
static void search_doc(Session *s) {
    const Doc *d = &s->doc;
    Results *r = &s->res;
    memset(r, 0, sizeof *r);
    r->page_hits = xcalloc(d->npages, sizeof(int));

    /* Size reusable page normalization buffers to the largest page. */
    size_t maxb = 0;
    for (size_t p = 0; p < d->npages; p++) {
        size_t b = 1;
        for (int k = 0; k < d->pages[p].count; k++)
            b += (size_t)d->lines[d->pages[p].first_line + k].len + 1;
        if (b > maxb) maxb = b;
    }
    char *norm = xmalloc(maxb + 2);
    int *lof = xmalloc((maxb + 2) * sizeof(int));
    int *cof = xmalloc((maxb + 2) * sizeof(int));
    bool *found = xcalloc((size_t)s->nterms, sizeof(bool));
    Range *rg = NULL; size_t nrg = 0, caprg = 0;

    for (size_t pi = 0; pi < d->npages; pi++) {
        size_t nlen = normalize_page(d, &d->pages[pi], norm, lof, cof);
        nrg = 0;
        for (int t = 0; t < s->nterms; t++)
            found[t] = find_all(&s->terms[t], t, norm, nlen, &s->cfg, &rg, &nrg, &caprg);
        if (s->cfg.all_terms) {
            bool ok = true;
            for (int t = 0; t < s->nterms; t++) if (!found[t]) ok = false;
            if (!ok) continue;
        }
        if (!nrg) continue;
        qsort(rg, nrg, sizeof *rg, range_cmp);

        /*
         * Merge overlapping ranges (e.g. from multiple -e terms) into single
         * Hits, then project each Hit back onto per-line highlight Spans.
         * Because pages and merged ranges are processed in strictly ascending
         * order, emitted Spans are monotonically non-decreasing by line index.
         */
        size_t i = 0;
        while (i < nrg) {
            size_t rs = rg[i].s, re = rg[i].e;
            for (i++; i < nrg && rg[i].s < re; i++)
                if (rg[i].e > re) re = rg[i].e;

            size_t span_a = r->nspans;
            int cur = -1, c0 = 0, c1 = 0;
            for (size_t o = rs; o <= re; o++) {
                int ln = o < re ? lof[o] : -2;      /* -2 = flush sentinel */
                if (ln >= 0 && ln == cur) { c1 = cof[o] + 1; continue; }
                if (cur >= 0) {
                    const char *tx = d->lines[cur].text;
                    /* Expand span bounds to enclose full UTF-8 code points. */
                    while (c0 > 0 && ((unsigned char)tx[c0] & 0xC0) == 0x80) c0--;
                    while (tx[c1] && ((unsigned char)tx[c1] & 0xC0) == 0x80) c1++;
                    Span sp = { cur, c0, c1 };
                    VEC_PUSH(r->spans, r->nspans, r->capspans, sp);
                    cur = -1;
                }
                if (ln >= 0) { cur = ln; c0 = cof[o]; c1 = cof[o] + 1; }
            }
            if (r->nspans == span_a) continue;
            Hit h = { (int)pi, span_a, r->nspans,
                      r->spans[span_a].line, r->spans[r->nspans - 1].line };
            VEC_PUSH(r->hits, r->nhits, r->caphits, h);
            r->page_hits[pi]++;
        }
        if (r->page_hits[pi]) r->pages_with_hits++;
    }
    free(norm); free(lof); free(cof); free(found); free(rg);

    /* Build O(1) index from line number -> slice of spans[] for rendering. */
    r->line_span = xmalloc((d->nlines + 1) * sizeof(int));
    size_t si = 0;
    for (size_t j = 0; j < d->nlines; j++) {
        while (si < r->nspans && (size_t)r->spans[si].line < j) si++;
        r->line_span[j] = (int)si;
    }
    r->line_span[d->nlines] = (int)r->nspans;

    build_blocks(s);
}

/* Replace the session's search terms and rerun the search. */
static bool session_search(Session *s, char **strs, int n, char *err, size_t errsz) {
    Term *nt = xcalloc((size_t)n, sizeof *nt);
    for (int i = 0; i < n; i++) {
        if (!compile_term(&nt[i], strs[i], &s->cfg, err, errsz)) {
            free_terms(nt, i);
            return false;
        }
    }
    free_results(&s->res);
    if (s->terms) free_terms(s->terms, s->nterms);
    s->terms = nt;
    s->nterms = n;
    search_doc(s);
    return true;
}

/* ------------------------------------------------------------------ */
/* Output                                                              */
/* ------------------------------------------------------------------ */

typedef enum { M_TEXT, M_MD } Mode;

typedef struct {
    FILE *fp;
    bool  popened;
    Mode  mode;
    bool  color, uni;
    int   width;                 /* 0 = no wrapping */
    void (*old_int)(int);
} Out;

#define RESET  "\033[0m"
#define BOLD   "\033[1m"
#define DIM    "\033[2m"
#define CYAN   "\033[1;36m"
#define YELLOW "\033[1;33m"
#define HITCOL "\033[1;30;43m"

static const char *sg(const Out *o, const char *code) { return o->color ? code : ""; }
static const char *gl(const Out *o, const char *u, const char *a) { return o->uni ? u : a; }

static const char *hit_open(const Out *o) {
    if (o->color) return HITCOL;
    return o->mode == M_MD ? "**" : gl(o, "»", ">>");
}
static const char *hit_close(const Out *o) {
    if (o->color) return RESET;
    return o->mode == M_MD ? "**" : gl(o, "«", "<<");
}

/*
 * Configure terminal output (color, Unicode box glyphs, column width) and
 * optionally pipe output through $PAGER (defaulting to `less -RFX`).
 * While the pager owns the terminal, SIGINT is temporarily ignored in the
 * parent so Ctrl-C interrupts the pager rather than killing pdfsearch.
 */
static void out_open(Out *o, const Config *c, bool page) {
    memset(o, 0, sizeof *o);
    o->fp = stdout;
    o->mode = M_TEXT;
    o->uni = !c->ascii && utf8_locale();
    bool tty = isatty(STDOUT_FILENO);
    const char *term = getenv("TERM");
    o->color = c->color == 1 ||
               (c->color == 0 && tty && !getenv("NO_COLOR") &&
                !(term && strcmp(term, "dumb") == 0));
    if (tty) {
        struct winsize ws;
        int w = 80;
        if (ioctl(STDOUT_FILENO, TIOCGWINSZ, &ws) == 0 && ws.ws_col > 0) w = ws.ws_col;
        else if (getenv("COLUMNS")) w = atoi(getenv("COLUMNS"));
        o->width = min_i(max_i(w, 40), MAX_WRAP);
    }
    if (page && tty && !c->batch) {
        const char *pager = getenv("PAGER");
        if (!pager || !*pager) pager = "less";
        setenv("LESS", "-RFX", 0);
        if (!strstr(pager, "less")) o->color = false;   /* others may not pass SGR */
        FILE *p = popen(pager, "w");
        if (p) {
            o->fp = p;
            o->popened = true;
            o->old_int = signal(SIGINT, SIG_IGN);
        }
    }
}

static void out_close(Out *o) {
    if (o->popened) {
        pclose(o->fp);
        signal(SIGINT, o->old_int);
    } else {
        fflush(o->fp);
    }
}

static void rep(const Out *o, const char *g, int n) {
    while (n-- > 0) fputs(g, o->fp);
}

static void emit_text(const Out *o, const char *s, int a, int b) {
    if (o->mode != M_MD) { fwrite(s + a, 1, (size_t)(b - a), o->fp); return; }
    for (int i = a; i < b; i++) {
        if (strchr("\\`*_[]<>#|", s[i])) fputc('\\', o->fp);
        fputc(s[i], o->fp);
    }
}

/* Find the byte index where a wrapped line segment starting at `pos` ends. */
static int wrap_end(const char *s, int len, int pos, int avail) {
    int cols = 0, i = pos, lastsp = -1;
    while (i < len) {
        if (cols >= avail) {
            if (s[i] == ' ') return i;
            return lastsp > pos ? lastsp : i;
        }
        if (s[i] == ' ') lastsp = i;
        i++;
        while (i < len && ((unsigned char)s[i] & 0xC0) == 0x80) i++;
        cols++;
    }
    return len;
}

static void render_chunk(const Out *o, const Session *s, int li, int a, int b, bool hit) {
    const char *t = s->doc.lines[li].text;
    if (!hit) {
        fputs(sg(o, DIM), o->fp);
        emit_text(o, t, a, b);
        fputs(sg(o, RESET), o->fp);
        return;
    }
    int pos = a;
    for (int i = s->res.line_span[li]; i < s->res.line_span[li + 1]; i++) {
        int c0 = max_i(s->res.spans[i].c0, a), c1 = min_i(s->res.spans[i].c1, b);
        if (c1 <= c0 || c0 < pos) continue;
        emit_text(o, t, pos, c0);
        fputs(hit_open(o), o->fp);
        emit_text(o, t, c0, c1);
        fputs(hit_close(o), o->fp);
        pos = c1;
    }
    emit_text(o, t, pos, b);
}

static void print_line(const Out *o, const Session *s, int li, int numw) {
    const Line *L = &s->doc.lines[li];
    bool hit = s->res.line_span[li + 1] > s->res.line_span[li];
    FILE *fp = o->fp;

    if (o->mode == M_MD) {
        fprintf(fp, "> `%*d` ", numw, L->num);
        render_chunk(o, s, li, 0, L->len, hit);
        fputs("  \n", fp);
        return;
    }

    int gw = 2 + numw + 3;
    int avail = o->width > 0 ? max_i(o->width - gw, 20) : 0;
    int pos = 0;
    bool first = true;
    do {
        int end = avail ? wrap_end(L->text, L->len, pos, avail) : L->len;
        if (hit && first)
            fprintf(fp, "%s%s%s ", sg(o, YELLOW), gl(o, "▶", ">"), sg(o, RESET));
        else
            fputs("  ", fp);
        if (first) fprintf(fp, "%s%*d%s", sg(o, DIM), numw, L->num, sg(o, RESET));
        else       fprintf(fp, "%*s", numw, "");
        fprintf(fp, "%s %s %s", sg(o, DIM), gl(o, "│", "|"), sg(o, RESET));
        render_chunk(o, s, li, pos, end, hit);
        fputc('\n', fp);
        pos = end;
        if (end < L->len) while (pos < L->len && L->text[pos] == ' ') pos++;
        first = false;
    } while (pos < L->len);
}

static int rule_width(const Out *o) { return o->width > 0 ? min_i(o->width, MAX_RULE) : 80; }

/* Render a full-width horizontal heading bar: "━━━ text ━━━━━━━━━━━" */
static void heading(const Out *o, const char *glyph, const char *style, const char *text) {
    int fill = rule_width(o) - 5 - utf8_cols(text, 0, (int)strlen(text));
    fputs(sg(o, style), o->fp);
    rep(o, glyph, 3);
    fprintf(o->fp, " %s ", text);
    rep(o, glyph, max_i(fill, 3));
    fputs(sg(o, RESET), o->fp);
    fputc('\n', o->fp);
}

static const Page *page_of(const Session *s, int idx) { return &s->doc.pages[idx]; }

static void print_page_heading(const Out *o, const Session *s, int pi) {
    char buf[128];
    int n = s->res.page_hits[pi];
    const Page *pg = page_of(s, pi);
    if (o->mode == M_MD) {
        fprintf(o->fp, "\n## PDF page %d\n\n", pg->number);
        return;
    }
    const char *sep = o->uni ? "  ·  " : "  -  ";
    if (n > 0)
        snprintf(buf, sizeof buf, "PDF page %d%s%d match%s", pg->number, sep, n, n == 1 ? "" : "es");
    else
        snprintf(buf, sizeof buf, "PDF page %d", pg->number);
    fputc('\n', o->fp);
    heading(o, gl(o, "━", "="), CYAN, buf);
}

static void print_block(const Out *o, const Session *s, const Block *b, int number) {
    const Results *r = &s->res;
    const Page *pg = page_of(s, b->page_idx);
    int nm = (int)(b->hit_b - b->hit_a);
    int numw = digits(max_i(pg->count, 1));
    char head[160];

    snprintf(head, sizeof head, "Result %d/%d%s%d match%s%slines %d-%d",
             number, (int)r->nblocks,
             o->uni ? " · " : " - ", nm, nm == 1 ? "" : "es",
             o->uni ? " · " : " - ",
             s->doc.lines[b->start].num, s->doc.lines[b->end].num);

    if (o->mode == M_MD) fprintf(o->fp, "**%s**\n\n", head);
    else fprintf(o->fp, "%s  %s %s%s\n", sg(o, BOLD), gl(o, "▸", ">"), head, sg(o, RESET));

    for (int j = b->start; j <= b->end; j++) {
        print_line(o, s, j, numw);
        if (ferror(o->fp)) return;
    }
    fputc('\n', o->fp);
}

static void describe_terms(const Session *s, char *buf, size_t sz) {
    size_t n = 0;
    buf[0] = 0;
    for (int i = 0; i < s->nterms && n + 8 < sz; i++)
        n += (size_t)snprintf(buf + n, sz - n, "%s\"%s\"", i ? (s->cfg.all_terms ? " & " : " | ") : "",
                              s->terms[i].text);
    const Config *c = &s->cfg;
    char flags[96] = "";
    if (c->word)     strcat(flags, "whole word, ");
    if (c->regex)    strcat(flags, "regex, ");
    if (c->casesens) strcat(flags, "case-sensitive, ");
    if (c->all_terms && s->nterms > 1) strcat(flags, "all on same page, ");
    if (flags[0]) {
        flags[strlen(flags) - 2] = 0;
        snprintf(buf + n, sz - n > 0 ? sz - n : 0, "  [%s]", flags);
    }
}

/* Render a sparkline hit-density map across all pages in the document. */
static void print_map(const Out *o, const Session *s) {
    int np = (int)s->doc.npages;
    if (np < 2 || s->res.nhits == 0) return;
    static const char *bu[8] = { "▁", "▂", "▃", "▄", "▅", "▆", "▇", "█" };
    static const char *ba[8] = { ".", ":", "-", "=", "+", "*", "#", "@" };
    int cells = min_i(np, MAP_CELLS);
    int *sum = xcalloc((size_t)cells, sizeof(int));
    int mx = 0;
    for (int c = 0; c < cells; c++) {
        int a = (int)((long)c * np / cells), b = (int)((long)(c + 1) * np / cells);
        for (int p = a; p < b; p++) sum[c] += s->res.page_hits[p];
        if (sum[c] > mx) mx = sum[c];
    }
    fprintf(o->fp, "%s %s %s Map     p%d ", sg(o, CYAN), gl(o, "│", "|"), sg(o, RESET),
            s->doc.pages[0].number);
    for (int c = 0; c < cells; c++) {
        if (!sum[c]) { fputs(sg(o, DIM), o->fp); fputs(gl(o, "·", " "), o->fp); fputs(sg(o, RESET), o->fp); continue; }
        int lvl = max_i(1, min_i(8, (sum[c] * 8 + mx - 1) / mx));
        fputs(sg(o, YELLOW), o->fp);
        fputs(o->uni ? bu[lvl - 1] : ba[lvl - 1], o->fp);
        fputs(sg(o, RESET), o->fp);
    }
    fprintf(o->fp, " p%d\n", s->doc.pages[np - 1].number);
    free(sum);
}

static void print_summary(const Out *o, const Session *s) {
    const Results *r = &s->res;
    char terms[512];
    describe_terms(s, terms, sizeof terms);
    int np = (int)s->doc.npages;
    const char *name = strrchr(s->source, '/');
    name = name && name[1] ? name + 1 : s->source;
    FILE *fp = o->fp;

    if (o->mode == M_MD) {
        fprintf(fp, "# pdfsearch results\n\n");
        fprintf(fp, "- **Source:** %s\n- **Pages:** %d (PDF pages %d-%d)\n",
                name, np, np ? s->doc.pages[0].number : 0, np ? s->doc.pages[np - 1].number : 0);
        fprintf(fp, "- **Search:** %s\n", terms);
        fprintf(fp, "- **Found:** %d matches in %d results on %d pages\n",
                (int)r->nhits, (int)r->nblocks, r->pages_with_hits);
        return;
    }

    const char *V = gl(o, "│", "|");
    fprintf(fp, "%s%s%s %s%s\n", sg(o, CYAN), gl(o, "┌─", "+-"), sg(o, RESET),
            sg(o, BOLD), name);
    fputs(sg(o, RESET), fp);
    fprintf(fp, "%s %s %s Pages   %d  (PDF p.%d%s%d)  %s  %d lines\n", sg(o, CYAN), V, sg(o, RESET),
            np, np ? s->doc.pages[0].number : 0, o->uni ? "–" : "-",
            np ? s->doc.pages[np - 1].number : 0, o->uni ? "·" : "/", (int)s->doc.nlines);
    fprintf(fp, "%s %s %s Search  %s\n", sg(o, CYAN), V, sg(o, RESET), terms);
    if (r->nhits == 0) {
        fprintf(fp, "%s %s %s Found   %sno matches%s\n", sg(o, CYAN), V, sg(o, RESET),
                sg(o, BOLD), sg(o, RESET));
    } else {
        fprintf(fp, "%s %s %s Found   %s%d match%s%s in %d result%s on %d page%s\n",
                sg(o, CYAN), V, sg(o, RESET), sg(o, BOLD), (int)r->nhits,
                r->nhits == 1 ? "" : "es", sg(o, RESET), (int)r->nblocks,
                r->nblocks == 1 ? "" : "s", r->pages_with_hits, r->pages_with_hits == 1 ? "" : "s");
        print_map(o, s);

        /* List up to TOP_PAGES pages that have more than 1 match. */
        int *top = xcalloc(TOP_PAGES, sizeof(int)), nt = 0;
        bool *used = xcalloc((size_t)np, sizeof(bool));
        for (int k = 0; k < TOP_PAGES; k++) {
            int best = -1;
            for (int p = 0; p < np; p++)
                if (!used[p] && r->page_hits[p] > 1 && (best < 0 || r->page_hits[p] > r->page_hits[best]))
                    best = p;
            if (best < 0) break;
            used[best] = true;
            top[nt++] = best;
        }
        if (nt) {
            fprintf(fp, "%s %s %s Busiest ", sg(o, CYAN), V, sg(o, RESET));
            for (int k = 0; k < nt; k++)
                fprintf(fp, "%sp.%d %s%d%s", k ? "   " : "", s->doc.pages[top[k]].number,
                        sg(o, DIM), r->page_hits[top[k]], sg(o, RESET));
            fputc('\n', fp);
        }
        free(top); free(used);
    }
    fprintf(fp, "%s%s%s\n", sg(o, CYAN), gl(o, "└──", "+--"), sg(o, RESET));
}

static void print_results(const Out *o, const Session *s) {
    print_summary(o, s);
    if (s->cfg.summary_only || s->res.nhits == 0) return;
    int prev_page = -1;
    for (size_t i = 0; i < s->res.nblocks; i++) {
        const Block *b = &s->res.blocks[i];
        if (b->page_idx != prev_page) {
            print_page_heading(o, s, b->page_idx);
            prev_page = b->page_idx;
        }
        print_block(o, s, b, (int)i + 1);
        if (ferror(o->fp)) return;
    }
}

/* ------------------------------------------------------------------ */
/* Text acquisition: download, pdftotext, cache                        */
/* ------------------------------------------------------------------ */

/* Scan the first 1024 bytes for a "%PDF-" signature (some PDFs have leading BOM/junk). */
static bool looks_like_pdf(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) return false;
    char head[1024];
    size_t n = fread(head, 1, sizeof head - 1, f);
    fclose(f);
    head[n] = 0;
    for (size_t i = 0; i + 5 <= n; i++)
        if (memcmp(head + i, "%PDF-", 5) == 0) return true;
    return false;
}

/*
 * Download a remote PDF into `dest` using FreeBSD `fetch` first, falling back
 * to `curl` if `fetch` fails or receives a non-PDF response (e.g. due to TLS
 * or HTTP handling differences).
 */
static void download(const Config *c, const char *url, const char *dest) {
    char *argv_fetch[] = { "fetch", "-q", "-T", "120", "-o", (char *)dest, (char *)url, NULL };
    char *argv_curl[]  = { "curl", "-fsSL", "-m", "120", "-A", (char *)USER_AGENT,
                           "-o", (char *)dest, (char *)url, NULL };
    bool has_fetch = have_cmd("fetch");
    bool has_curl  = have_cmd("curl");
    if (!has_fetch && !has_curl)
        die("neither 'fetch' nor 'curl' is installed; download the file manually");

    info(c, "Downloading PDF...");
    bool ok = false;
    int last_rc = -1;

    if (has_fetch) {
        last_rc = run_argv(argv_fetch, true);
        if (last_rc == 0 && looks_like_pdf(dest)) {
            ok = true;
        } else {
            unlink(dest);
            if (has_curl)
                info(c, "fetch did not retrieve a valid PDF; retrying with curl...");
        }
    }

    if (!ok && has_curl) {
        last_rc = run_argv(argv_curl, false);
        if (last_rc == 0 && looks_like_pdf(dest)) {
            ok = true;
        } else {
            unlink(dest);
        }
    }

    if (!ok) {
        if (last_rc != 0)
            die("download failed (exit status %d)", last_rc);
        fprintf(stderr,
            "pdfsearch: the server did not return a valid PDF\n"
            "    (probably an HTML anti-bot page or a 'please wait' response).\n"
            "--> Download it in a browser and run pdfsearch on the local file.\n");
        exit(1);
    }
}

/*
 * Obtain the extracted plain-text path (heap-allocated) for `input`.
 * Uses a persistent cache keyed by canonical file path + mtime + size + flags
 * (or URL + flags). Extracts via `pdftotext` into a PID-suffixed temp file
 * before atomically renaming into the cache.
 */
static char *obtain_text(const Config *c, const char *input) {
    if (c->is_text) {
        if (access(input, R_OK) != 0) die("cannot read '%s': %s", input, strerror(errno));
        return xstrdup(input);
    }

    bool is_url = strncasecmp(input, "http://", 7) == 0 || strncasecmp(input, "https://", 8) == 0;
    char flags[64];
    snprintf(flags, sizeof flags, "|L%d|f%d|l%d", c->layout, c->first, c->last);

    char key[PATH_MAX * 2 + 128];
    if (is_url) {
        snprintf(key, sizeof key, "url|%s%s", input, flags);
    } else {
        struct stat st;
        if (stat(input, &st) != 0) die("local file '%s' not found", input);
        if (!S_ISREG(st.st_mode)) die("'%s' is not a regular file", input);
        char rp[PATH_MAX];
        if (!realpath(input, rp)) snprintf(rp, sizeof rp, "%s", input);
        snprintf(key, sizeof key, "file|%s|%lld|%lld%s", rp,
                 (long long)st.st_mtime, (long long)st.st_size, flags);
    }

    char cache_path[PATH_MAX + 64] = "";
    if (!c->nocache) {
        char dir[PATH_MAX];
        const char *xdg = getenv("XDG_CACHE_HOME"), *home = getenv("HOME");
        if (xdg && *xdg)        snprintf(dir, sizeof dir, "%s/pdfsearch", xdg);
        else if (home && *home) snprintf(dir, sizeof dir, "%s/.cache/pdfsearch", home);
        else dir[0] = 0;
        if (dir[0] && mkdir_p(dir))
            snprintf(cache_path, sizeof cache_path, "%s/%016llx.txt", dir, fnv1a(key));
    }

    struct stat cst;
    if (cache_path[0] && !c->refresh && stat(cache_path, &cst) == 0 && cst.st_size > 0) {
        info(c, "Using cached text extraction.");
        return xstrdup(cache_path);
    }

    const char *pdf;
    if (is_url) {
        make_tmpdir();
        snprintf(g_tmp_pdf, sizeof g_tmp_pdf, "%s/download.pdf", g_tmpdir);
        download(c, input, g_tmp_pdf);
        pdf = g_tmp_pdf;
    } else {
        if (!looks_like_pdf(input))
            die("'%s' does not look like a PDF (no %%PDF header)", input);
        pdf = input;
    }

    if (!have_cmd("pdftotext"))
        die("pdftotext not found. Install poppler-utils "
            "(FreeBSD: pkg install poppler-utils; Debian/Ubuntu: apt install poppler-utils)");

    const char *target;
    if (cache_path[0]) {
        snprintf(g_cache_part, sizeof g_cache_part, "%s.part.%ld", cache_path, (long)getpid());
        target = g_cache_part;
    } else {
        make_tmpdir();
        snprintf(g_tmp_txt, sizeof g_tmp_txt, "%s/extracted.txt", g_tmpdir);
        target = g_tmp_txt;
    }

    char *argv[16];
    int ac = 0;
    char fb[16], lb[16];
    argv[ac++] = "pdftotext";
    if (c->layout) argv[ac++] = "-layout";
    if (c->first) { snprintf(fb, sizeof fb, "%d", c->first); argv[ac++] = "-f"; argv[ac++] = fb; }
    if (c->last)  { snprintf(lb, sizeof lb, "%d", c->last);  argv[ac++] = "-l"; argv[ac++] = lb; }
    argv[ac++] = "-enc"; argv[ac++] = "UTF-8";
    argv[ac++] = "--";           /* never let a filename be read as an option */
    argv[ac++] = (char *)pdf;
    argv[ac++] = (char *)target;
    argv[ac] = NULL;

    info(c, "Extracting text from PDF...");
    if (run_argv(argv, false) != 0)
        die("text extraction failed (encrypted or damaged PDF?)");

    if (cache_path[0]) {
        if (rename(g_cache_part, cache_path) != 0) die("cannot write cache: %s", strerror(errno));
        g_cache_part[0] = 0;
        return xstrdup(cache_path);
    }
    return xstrdup(g_tmp_txt);
}

/* ------------------------------------------------------------------ */
/* Interactive browser                                                 */
/* ------------------------------------------------------------------ */

static void show_all(Session *s) {
    Out o;
    out_open(&o, &s->cfg, true);
    print_results(&o, s);
    out_close(&o);
}

static void show_blocks(Session *s, int a, int b, int ctx) {
    Out o;
    out_open(&o, &s->cfg, true);
    int prev = -1;
    for (int i = a; i <= b; i++) {
        Block bb = s->res.blocks[i - 1];
        const Page *pg = page_of(s, bb.page_idx);
        bb.start = max_i(pg->first_line, s->res.hits[bb.hit_a].line_a - ctx);
        bb.end = min_i(pg->first_line + pg->count - 1, s->res.hits[bb.hit_b - 1].line_b + ctx);
        if (bb.page_idx != prev) { print_page_heading(&o, s, bb.page_idx); prev = bb.page_idx; }
        print_block(&o, s, &bb, i);
        if (ferror(o.fp)) break;
    }
    out_close(&o);
}

static void show_page(Session *s, int number) {
    int idx = number - s->doc.first_page;
    if (idx < 0 || idx >= (int)s->doc.npages) {
        printf("Page %d is outside the loaded range (%d-%d).\n", number, s->doc.first_page,
               s->doc.first_page + (int)s->doc.npages - 1);
        return;
    }
    const Page *pg = page_of(s, idx);
    Out o;
    out_open(&o, &s->cfg, true);
    print_page_heading(&o, s, idx);
    int numw = digits(max_i(pg->count, 1));
    for (int j = pg->first_line; j < pg->first_line + pg->count; j++) {
        print_line(&o, s, j, numw);
        if (ferror(o.fp)) break;
    }
    out_close(&o);
}

static void interactive_help(void) {
    puts("  N        show result N with more context      N-M   show a range of results\n"
         "  n / p    next / previous result               a     show all results again\n"
         "  pg N     dump PDF page N with highlights      c N   set context to N lines, redisplay\n"
         "  /text    search again for 'text'              h     this help\n"
         "  q        quit");
}

static bool parse_int(const char *s, int *out) {
    char *end;
    errno = 0;
    long v = strtol(s, &end, 10);
    if (end == s || *end || errno || v < 0 || v > 1000000) return false;
    *out = (int)v;
    return true;
}

static void interactive(Session *s) {
    char *line = NULL;
    size_t cap = 0;
    int last = 0;
    for (;;) {
        printf("\n[%d result%s]  N, n/p, pg N, c N, /text, a, h, q > ",
               (int)s->res.nblocks, s->res.nblocks == 1 ? "" : "s");
        fflush(stdout);
        if (!read_line_dyn(stdin, &line, &cap)) break;
        size_t l = strlen(line);
        while (l && line[l - 1] == ' ') line[--l] = 0;
        char *cmd = line;
        while (*cmd == ' ') cmd++;
        int total = (int)s->res.nblocks;

        if (!*cmd) continue;
        if (!strcmp(cmd, "q") || !strcmp(cmd, "Q") || !strcmp(cmd, "quit")) break;
        if (!strcmp(cmd, "h") || !strcmp(cmd, "?")) { interactive_help(); continue; }
        if (!strcmp(cmd, "a")) { show_all(s); continue; }

        if (!strcmp(cmd, "n") || !strcmp(cmd, "p")) {
            int t = *cmd == 'n' ? last + 1 : last - 1;
            if (t < 1 || t > total) { puts(total ? "No more results in that direction." : "No results."); continue; }
            last = t;
            show_blocks(s, t, t, EXPAND_CTX);
            continue;
        }
        if (!strncmp(cmd, "pg ", 3) || !strncmp(cmd, "page ", 5)) {
            int n;
            if (parse_int(strchr(cmd, ' ') + 1, &n)) show_page(s, n);
            else puts("Usage: pg N");
            continue;
        }
        if (!strncmp(cmd, "c ", 2)) {
            int n;
            if (!parse_int(cmd + 2, &n) || n > 200) { puts("Usage: c N   (0-200)"); continue; }
            s->cfg.ctx = n;
            build_blocks(s);
            last = 0;
            show_all(s);
            continue;
        }
        if (*cmd == '/') {
            char err[256], *arg = cmd + 1;
            char *terms[1] = { arg };
            if (!session_search(s, terms, 1, err, sizeof err)) { printf("%s\n", err); continue; }
            last = 0;
            show_all(s);
            continue;
        }
        if (isdigit((unsigned char)*cmd)) {
            int a, b;
            char *dash = strchr(cmd, '-');
            bool ok;
            if (dash) { *dash = 0; ok = parse_int(cmd, &a) && parse_int(dash + 1, &b); }
            else      { ok = parse_int(cmd, &a); b = a; }
            if (ok && a >= 1 && b >= a && b <= total) {
                last = b;
                show_blocks(s, a, b, EXPAND_CTX);
                continue;
            }
        }
        if (total) printf("Not understood. Enter a result number between 1 and %d, or h for help.\n", total);
        else puts("Not understood. Try /text to search again, or q to quit.");
    }
    free(line);
}

/* ------------------------------------------------------------------ */
/* Export                                                              */
/* ------------------------------------------------------------------ */

static void export_results(Session *s, const char *path) {
    Out o;
    memset(&o, 0, sizeof o);
    o.fp = fopen(path, "w");
    if (!o.fp) die("cannot write '%s': %s", path, strerror(errno));
    size_t pl = strlen(path);
    bool md = (pl > 3 && !strcasecmp(path + pl - 3, ".md")) ||
              (pl > 9 && !strcasecmp(path + pl - 9, ".markdown"));
    o.mode = md ? M_MD : M_TEXT;
    o.uni = !s->cfg.ascii;
    o.color = false;
    o.width = 0;
    s->cfg.summary_only = false;
    print_results(&o, s);

    bool write_err = ferror(o.fp) != 0;
    int saved_errno = write_err ? errno : 0;
    if (fclose(o.fp) != 0) {
        if (!write_err) saved_errno = errno;
        write_err = true;
    }
    if (write_err)
        die("write error on '%s': %s", path, saved_errno ? strerror(saved_errno) : "I/O error");

    info(&s->cfg, "Wrote %d results (%d matches) to %s",
         (int)s->res.nblocks, (int)s->res.nhits, path);
}

/* ------------------------------------------------------------------ */
/* main                                                                */
/* ------------------------------------------------------------------ */

static void usage(FILE *f) {
    fputs(
"pdfsearch " VERSION " - search a PDF and show matches in context\n"
"\n"
"Usage: pdfsearch [options] FILE-OR-URL TERM...\n"
"       pdfsearch                    (prompts for file and term)\n"
"\n"
"Several words after FILE form one phrase. Use -e for multiple terms.\n"
"\n"
"Search:\n"
"  -e TERM         add a search term (repeatable; any term matches)\n"
"  -a              with several -e terms, only report pages containing all of them\n"
"  -w              whole words only\n"
"  -r              terms are POSIX extended regular expressions\n"
"  -s              case-sensitive (default: case-insensitive)\n"
"  -f N, -l N      only extract PDF pages N.. / ..N\n"
"  -L              keep physical layout (tables/columns), see pdftotext -layout\n"
"\n"
"Output:\n"
"  -C N            lines of context around each match (default 3)\n"
"  -S              summary only (counts and page map)\n"
"  -o FILE         write results to FILE (Markdown if it ends in .md) and exit\n"
"  -i              after showing results, stay in an interactive browser\n"
"  -n              batch mode: no pager, no interactive prompt\n"
"  -A              ASCII-only drawing characters\n"
"  --color=WHEN    auto, always or never\n"
"  -q              no status messages\n"
"\n"
"Input / cache:\n"
"  -T              input is already-extracted text (pages split by form feed)\n"
"  -R              refresh: ignore cached extraction\n"
"  -N              do not use the cache\n"
"\n"
"Exit status: 0 = matches found, 1 = no matches or error.\n"
"Page numbers are PDF page indexes, which can differ from printed page numbers.\n", f);
}

static const struct option longopts[] = {
    { "context", 1, 0, 'C' }, { "word", 0, 0, 'w' },   { "regex", 0, 0, 'r' },
    { "case", 0, 0, 's' },    { "expr", 1, 0, 'e' },   { "all", 0, 0, 'a' },
    { "first", 1, 0, 'f' },   { "last", 1, 0, 'l' },   { "layout", 0, 0, 'L' },
    { "output", 1, 0, 'o' }, { "interactive", 0, 0, 'i' },  { "batch", 0, 0, 'n' },  { "refresh", 0, 0, 'R' },
    { "no-cache", 0, 0, 'N' },{ "summary", 0, 0, 'S' },{ "ascii", 0, 0, 'A' },
    { "quiet", 0, 0, 'q' },   { "text", 0, 0, 'T' },   { "color", 1, 0, 1000 },
    { "help", 0, 0, 'h' },    { 0, 0, 0, 0 }
};

/* Prompt interactively on stdout and return a heap-allocated line from stdin. */
static char *prompt(const char *msg) {
    printf("%s", msg);
    fflush(stdout);
    char *buf = NULL;
    size_t cap = 0;
    if (!read_line_dyn(stdin, &buf, &cap)) {
        free(buf);
        exit(1);
    }
    return buf;
}

int main(int argc, char **argv) {
    /*
     * Ignore SIGPIPE so quitting a pager early produces EPIPE/ferror() instead
     * of killing the process, and ensure temp files are cleaned up on exit or
     * termination signals.
     */
    signal(SIGPIPE, SIG_IGN);
    atexit(cleanup_tmp);
    signal(SIGINT, on_signal);
    signal(SIGTERM, on_signal);
    signal(SIGHUP, on_signal);

    Session s;
    memset(&s, 0, sizeof s);
    Config *c = &s.cfg;
    c->ctx = DEFAULT_CTX;

    char *exprs[MAX_EXPRS];
    int nexpr = 0, opt;
    while ((opt = getopt_long(argc, argv, "C:wrse:af:l:Lo:inRNSAqTh", longopts, NULL)) != -1) {
        switch (opt) {
        case 'C': if (!parse_int(optarg, &c->ctx) || c->ctx > 200) die("bad context size '%s'", optarg); break;
        case 'w': c->word = true; break;
        case 'r': c->regex = true; break;
        case 's': c->casesens = true; break;
        case 'e': if (nexpr >= MAX_EXPRS) die("too many -e terms"); exprs[nexpr++] = optarg; break;
        case 'a': c->all_terms = true; break;
        case 'f': if (!parse_int(optarg, &c->first) || c->first < 1) die("bad first page '%s'", optarg); break;
        case 'l': if (!parse_int(optarg, &c->last) || c->last < 1) die("bad last page '%s'", optarg); break;
        case 'L': c->layout = true; break;
        case 'o': c->outfile = optarg; break;
        case 'i': c->interactive = true; break;
        case 'n': c->batch = true; break;
        case 'R': c->refresh = true; break;
        case 'N': c->nocache = true; break;
        case 'S': c->summary_only = true; break;
        case 'A': c->ascii = true; break;
        case 'q': c->quiet = true; break;
        case 'T': c->is_text = true; break;
        case 1000:
            if (!strcmp(optarg, "always")) c->color = 1;
            else if (!strcmp(optarg, "never")) c->color = 2;
            else if (!strcmp(optarg, "auto")) c->color = 0;
            else die("--color expects auto, always or never");
            break;
        case 'h': usage(stdout); return 0;
        default:  usage(stderr); return 1;
        }
    }
    if (c->first && c->last && c->last < c->first) die("last page is before first page");

    bool tty_in = isatty(STDIN_FILENO);
    char *prompt_in = NULL, *prompt_term = NULL, *joined = NULL;
    const char *input = NULL;

    if (optind < argc) {
        input = argv[optind++];
    } else if (tty_in) {
        prompt_in = prompt("Enter PDF URL or local filename (e.g. document.pdf): ");
        input = prompt_in;
        while (*input == ' ') input++;
        if (!*input) die("no file or URL given");
        c->interactive = true;          /* prompted mode keeps the browser */
    } else {
        usage(stderr);
        return 1;
    }

    if (nexpr == 0) {
        if (optind < argc) {            /* remaining argv words form one phrase */
            size_t total_len = 1;
            for (int i = optind; i < argc; i++)
                total_len += strlen(argv[i]) + 1;
            joined = xmalloc(total_len);
            joined[0] = 0;
            for (int i = optind; i < argc; i++) {
                if (i > optind) strcat(joined, " ");
                strcat(joined, argv[i]);
            }
            exprs[nexpr++] = joined;
        }
    } else if (optind < argc) {
        die("give terms either with -e or as plain words, not both");
    }

    snprintf(s.source, sizeof s.source, "%s", input);
    char *text_path = obtain_text(c, input);
    free(prompt_in);
    size_t nonblank = doc_load(&s.doc, text_path, c->first ? c->first : 1);
    free(text_path);
    if (nonblank == 0)
        die("no text found. The PDF is probably scanned images; run it through OCR "
            "first (e.g. ocrmypdf in.pdf out.pdf)");

    if (nexpr == 0) {
        if (!tty_in) die("no search term given");
        prompt_term = prompt("Enter search word or string: ");
        exprs[nexpr++] = prompt_term;
    }

    char err[256];
    if (!session_search(&s, exprs, nexpr, err, sizeof err)) die("%s", err);
    free(joined);
    free(prompt_term);

    bool interactive_mode = c->interactive && tty_in && isatty(STDOUT_FILENO) &&
                            !c->batch && !c->summary_only;

    if (c->outfile) {
        export_results(&s, c->outfile);
    } else if (s.res.nhits == 0 && !interactive_mode) {
        Out o;
        out_open(&o, c, false);
        print_summary(&o, &s);
        out_close(&o);
    } else {
        show_all(&s);
        if (interactive_mode) interactive(&s);
    }

    int status = s.res.nhits ? 0 : 1;
    free_results(&s.res);
    if (s.terms) free_terms(s.terms, s.nterms);
    doc_free(&s.doc);
    return status;
}
