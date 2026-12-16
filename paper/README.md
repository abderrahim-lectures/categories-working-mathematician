# Categories for the Working Mathematician — An Undergraduate Rewrite (source)

Abderrahim Adrabi, Faculty of Sciences and Faculty of Educational Sciences,
Mohammed V University in Rabat, Morocco.

Public repository: https://github.com/abderrahim-lectures/categories-working-mathematician

LaTeX source of the book: [`book.tex`](https://github.com/abderrahim-lectures/categories-working-mathematician/blob/main/paper/book.tex), chapters under
[`chapters`](https://github.com/abderrahim-lectures/categories-working-mathematician/tree/main/paper/chapters), front matter under
[`frontmatter`](https://github.com/abderrahim-lectures/categories-working-mathematician/tree/main/paper/frontmatter), style in
[`style/bookstyle.sty`](https://github.com/abderrahim-lectures/categories-working-mathematician/blob/main/paper/style/bookstyle.sty), and the front and back
covers in [`cover`](https://github.com/abderrahim-lectures/categories-working-mathematician/tree/main/paper/cover). Lean 4 companion:
[`lean`](https://github.com/abderrahim-lectures/categories-working-mathematician/tree/main/lean).

Build the PDF in this directory with `bash build.sh` (LuaLaTeX, Chrome/Chromium
for the covers, `pdfunite`). Build the Lean code in the `lean` directory of the
repository with `lake build`. Corrections to Mac Lane's original text are listed
in [`CORRECTIONS.md`](https://github.com/abderrahim-lectures/categories-working-mathematician/blob/main/CORRECTIONS.md).
