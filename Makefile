PREFIX ?= $(HOME)/.local
CFLAGS ?= -O3 -fno-math-errno
# layer-shell has to be linked before GTK's Wayland library
PKGS = gtk4-layer-shell-0 gtk4 gtk4-wayland gtk4-x11 json-glib-1.0 x11

pixel-weather: pixel-weather.c
	$(CC) $(CPPFLAGS) $(CFLAGS) -Wall -Wextra $(LDFLAGS) -o $@ $< $$(pkg-config --cflags --libs $(PKGS)) -lm

# Headless frame streamer used by the NextKDE DeskCenter widget (no layer-shell).
pixel-weather-stream: pixel-weather.c
	$(CC) $(CPPFLAGS) $(CFLAGS) -DSTREAM_ONLY -Wall -Wextra $(LDFLAGS) -o $@ $< $$(pkg-config --cflags --libs gtk4 json-glib-1.0 x11) -lm

install: pixel-weather
	install -Dm755 pixel-weather $(DESTDIR)$(PREFIX)/bin/pixel-weather

uninstall:
	rm -f $(DESTDIR)$(PREFIX)/bin/pixel-weather

clean:
	rm -f pixel-weather

.PHONY: install uninstall clean
