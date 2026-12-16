# Book source

LaTeX source of *Categories for the Working Mathematician — An Undergraduate Rewrite*:
`book.tex`, `style/bookstyle.sty`, `frontmatter/`, `chapters/`, and the cover under
`cover/` (HTML with three.js and KaTeX).

- Build the PDF: `bash build.sh` (LuaLaTeX, Chrome/Chromium for the cover, `pdfunite`).
- Build the Lean companion: `cd ../lean && lake build` (Lean 4 v4.36.0, Mathlib v4.36.0).

Corrections to Mac Lane's original text are listed in `../CORRECTIONS.md`.
Licenses: text CC BY-SA 4.0 (`../LICENSE`), code Apache-2.0 (`../LICENSE-CODE`).
