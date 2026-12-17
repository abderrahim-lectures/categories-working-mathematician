#!/usr/bin/env bash
# Build the book: render the HTML front and back covers (three.js + KaTeX),
# compile the LaTeX book with LuaLaTeX, and merge cover + book + back cover.
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$HERE"
CHROME="$(command -v google-chrome || command -v chromium || command -v chromium-browser)"
[[ -n "$CHROME" ]] || { echo "build.sh: no Chrome/Chromium for the covers" >&2; exit 1; }
mkdir -p build pdf
PORT="$(python3 -I -c 'import socket; s=socket.socket(); s.bind(("127.0.0.1",0)); print(s.getsockname()[1]); s.close()')"
python3 -m http.server "$PORT" --bind 127.0.0.1 --directory "$HERE/cover" >/dev/null 2>&1 &
SRV=$!
trap 'kill "$SRV" 2>/dev/null || true' EXIT
sleep 1
for page in cover back; do
  "$CHROME" --headless=new --no-sandbox --disable-gpu --use-gl=angle --use-angle=swiftshader \
    --enable-unsafe-swiftshader --virtual-time-budget=10000 --no-pdf-header-footer \
    --print-to-pdf="$HERE/cover/$page.pdf" "http://127.0.0.1:$PORT/$page.html" >/dev/null 2>&1
done
kill "$SRV" 2>/dev/null || true
trap - EXIT
lualatex -interaction=nonstopmode -halt-on-error -output-directory=build book.tex >/dev/null
lualatex -interaction=nonstopmode -halt-on-error -output-directory=build book.tex >/dev/null
lualatex -interaction=nonstopmode -halt-on-error -output-directory=build book.tex >/dev/null
OUT="$HERE/pdf/Categories-for-the-Working-Mathematician-An-Undergraduate-Rewrite.pdf"
pdfunite "$HERE/cover/cover.pdf" "$HERE/build/book.pdf" "$HERE/cover/back.pdf" "$OUT"
echo "$OUT"
