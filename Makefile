PREFIX  ?= /usr/local
BINDIR  ?= $(PREFIX)/bin
MANDIR  ?= $(PREFIX)/share/man/man1
CC      ?= cc
CFLAGS  ?= -O2 -Wall -Wextra

all: pdfsearch

pdfsearch: pdfsearch.c
	$(CC) $(CFLAGS) $(CPPFLAGS) $(LDFLAGS) -o $@ pdfsearch.c

install: pdfsearch pdfsearch.1
	install -d "$(DESTDIR)$(BINDIR)" "$(DESTDIR)$(MANDIR)"
	install -m 0755 pdfsearch "$(DESTDIR)$(BINDIR)/pdfsearch"
	install -m 0644 pdfsearch.1 "$(DESTDIR)$(MANDIR)/pdfsearch.1"

uninstall:
	rm -f "$(DESTDIR)$(BINDIR)/pdfsearch" "$(DESTDIR)$(MANDIR)/pdfsearch.1"

clean:
	rm -f pdfsearch
