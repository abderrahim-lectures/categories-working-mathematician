#!/usr/bin/env bash
# Build the book: render the HTML cover (three.js + KaTeX), compile the LaTeX
# book with LuaLaTeX, and merge cover + book into the named PDF.
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$HERE"
CHROME="$(command -v google-chrome || command -v chromium || command -v chromium-browser)"
[[ -n "$CHROME" ]] || { echo "build.sh: no Chrome/Chromium for the cover" >&2; exit 1; }
mkdir -p build pdf
PORT="$(python3 -I -c 'import socket; s=socket.socket(); s.bind(("127.0.0.1",0)); print(s.getsockname()[1]); s.close()')"
python3 -m http.server "$PORT" --bind 127.0.0.1 --directory "$HERE/cover" >/dev/null 2>&1 &
SRV=$!
trap 'kill "$SRV" 2>/dev/null || true' EXIT
sleep 1
"$CHROME" --headless=new --no-sandbox --disable-gpu --use-gl=angle --use-angle=swiftshader \
  --enable-unsafe-swiftshader --virtual-time-budget=10000 --no-pdf-header-footer \
  --print-to-pdf="$HERE/cover/cover.pdf" "http://127.0.0.1:$PORT/cover.html" >/dev/null 2>&1
kill "$SRV" 2>/dev/null || true
trap - EXIT
lualatex -interaction=nonstopmode -halt-on-error -output-directory=build book.tex >/dev/null
lualatex -interaction=nonstopmode -halt-on-error -output-directory=build book.tex >/dev/null
OUT="$HERE/pdf/Categories-for-the-Working-Mathematician-An-Undergraduate-Rewrite.pdf"
pdfunite "$HERE/cover/cover.pdf" "$HERE/build/book.pdf" "$OUT"
echo "$OUT"
