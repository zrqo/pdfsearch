# pdfsearch

Search a PDF (local file or URL) and display matches in context, grouped by PDF page, with a hit-density map and an interactive browser.

Unlike piping `pdftotext` into `grep`, `pdfsearch` flattens each page before searching so phrases match across line breaks, hyphenated line-ends (e.g. `instruc-\ntor`), and typographic ligatures (`fi`, `fl`, `ff`, `ffi`, `ffl`, `st`).

## Features

- **Local files and URLs**: Accepts local PDFs, already-extracted text (`-T`), or `http://` / `https://` URLs (using `fetch` on FreeBSD with automatic fallback to `curl`).
- **Smart matching**: Matches across line wraps and hyphenated line breaks; normalizes ligatures, curly quotes, and non-breaking spaces; strips terminal control sequences.
- **Search modes**: Phrase search, multi-term OR (`-e`), same-page AND (`-a`), whole-word (`-w`), POSIX extended regular expressions (`-r`), case-sensitive (`-s`), page ranges (`-f` / `-l`), and layout preservation (`-L`).
- **Readable output**: Merges nearby hits into context blocks under page headings, with a summary box, hit-density sparkline map, and busiest-page breakdown.
- **Interactive browser**: Inspect results with expanded context, jump to full PDF pages (`pg N`), adjust context size (`c N`), or run new searches (`/text`) without re-extracting the PDF.
- **Export & caching**: Export results to plain text or Markdown (`-o file.md`), and cache extracted text in `$XDG_CACHE_HOME/pdfsearch` (or `~/.cache/pdfsearch`).
- **No shell execution**: External tools (`pdftotext`, `fetch`, `curl`) are invoked directly via `fork`/`execvp`.

## Requirements

- **Build**: A C compiler (`cc`) and `make`
- **Runtime**:
  - `pdftotext` (`poppler-utils` on FreeBSD/Debian/Ubuntu; `poppler` on macOS/Arch)
  - `fetch` (included in FreeBSD base) or `curl` (required only for URLs)

Install dependencies on FreeBSD:

```sh
pkg install poppler-utils
