# Categories for the Working Mathematician — An Undergraduate Rewrite

![Front cover](https://github.com/abderrahim-lectures/categories-working-mathematician/raw/main/paper/cover/cover.png)

**A complete undergraduate rewrite of Saunders Mac Lane's *Categories for the Working Mathematician*, in the style and rigor of Rotman's *An Introduction to Homological Algebra*, with a Lean 4 companion for every chapter.**

Author: Abderrahim Adrabi, Faculty of Sciences and Faculty of Educational Sciences, Mohammed V University in Rabat, Morocco.  
Current version: **v0.13**.  
PDF: [`Categories-for-the-Working-Mathematician-An-Undergraduate-Rewrite.pdf`](https://github.com/abderrahim-lectures/categories-working-mathematician/blob/main/pdf/Categories-for-the-Working-Mathematician-An-Undergraduate-Rewrite.pdf)

Supported by [Open Math OS](https://www.openmathmodel.org/).

## The idea of the book

Mac Lane's book is the standard introduction to category theory, and it is famous for being hard to read. Its statements are compressed, its proofs often leave steps to the reader, and its notation and examples come from the 1970s. This book rewrites all twelve chapters for a student who meets categories for the first time. It keeps Mac Lane's plan, his order of topics, his examples and his original ideas. It adds the piece-by-piece explanation of Rotman's textbook: every definition is explained, every proof is written out step by step, and every chapter ends with exercises and selected answers.

The book uses modern mathematical language in clear B2 US English. Sentences are short and technical terms are defined where they first appear. Every theorem, proposition, lemma, example and proof has a matching Lean 4 declaration in the companion package. Each code block is captioned as a Lean definition, example or proof, and starts with a comment saying what it formalizes. The Lean code carries the imports and opens it needs and line numbers, so a reader can copy a block into a file and check it.

The rewrite also corrects the errors found in Mac Lane's original text. Each correction is marked by a remark in the book and listed in [`CORRECTIONS.md`](https://github.com/abderrahim-lectures/categories-working-mathematician/blob/main/CORRECTIONS.md).

## Contents

- Chapter I. Categories, Functors, and Natural Transformations
- Chapter II. Constructions on Categories
- Chapter III. Universals and Limits
- Chapter IV. Adjoints
- Chapter V. Limits
- Chapter VI. Monads and Algebras
- Chapter VII. Monoids
- Chapter VIII. Abelian Categories
- Chapter IX. Special Limits
- Chapter X. Kan Extensions
- Chapter XI. Symmetry and Braiding in Monoidal Categories
- Chapter XII. Structures in Categories

## Repository layout

| Path | Content |
|---|---|
| [`paper`](https://github.com/abderrahim-lectures/categories-working-mathematician/tree/main/paper) | LaTeX source: [`book.tex`](https://github.com/abderrahim-lectures/categories-working-mathematician/blob/main/paper/book.tex), [`style/bookstyle.sty`](https://github.com/abderrahim-lectures/categories-working-mathematician/blob/main/paper/style/bookstyle.sty), `frontmatter/`, `chapters/`, `cover/` (three.js + KaTeX front and back covers), [`build.sh`](https://github.com/abderrahim-lectures/categories-working-mathematician/blob/main/paper/build.sh) |
| [`pdf`](https://github.com/abderrahim-lectures/categories-working-mathematician/tree/main/pdf) | the [PDF of the current version](https://github.com/abderrahim-lectures/categories-working-mathematician/blob/main/pdf/Categories-for-the-Working-Mathematician-An-Undergraduate-Rewrite.pdf) |
| [`lean`](https://github.com/abderrahim-lectures/categories-working-mathematician/tree/main/lean) | Lean 4 companion: [`CategoriesBook.lean`](https://github.com/abderrahim-lectures/categories-working-mathematician/blob/main/lean/CategoriesBook.lean) and `CategoriesBook/Chapter1..12/Basic.lean` |
| [`CORRECTIONS.md`](https://github.com/abderrahim-lectures/categories-working-mathematician/blob/main/CORRECTIONS.md) | errors found in Mac Lane's original text and corrected in this rewrite |
| [`CONTRIBUTING.md`](https://github.com/abderrahim-lectures/categories-working-mathematician/blob/main/CONTRIBUTING.md) | how to report errors and contribute LaTeX or Lean changes |
| [`LICENSE`](https://github.com/abderrahim-lectures/categories-working-mathematician/blob/main/LICENSE), [`LICENSE-CODE`](https://github.com/abderrahim-lectures/categories-working-mathematician/blob/main/LICENSE-CODE) | licenses for the book text and for the code |

## Building

**PDF.** Clone the repository and build the source in [`paper`](https://github.com/abderrahim-lectures/categories-working-mathematician/tree/main/paper):

```
git clone https://github.com/abderrahim-lectures/categories-working-mathematician.git
cd categories-working-mathematician/paper
bash build.sh
```

`bash build.sh` needs LuaLaTeX, Chrome/Chromium with WebGL for the three.js cover, and `pdfunite`. It renders [`cover/cover.html`](https://github.com/abderrahim-lectures/categories-working-mathematician/blob/main/paper/cover/cover.html) and [`cover/back.html`](https://github.com/abderrahim-lectures/categories-working-mathematician/blob/main/paper/cover/back.html) to PDF, compiles [`book.tex`](https://github.com/abderrahim-lectures/categories-working-mathematician/blob/main/paper/book.tex) twice with LuaLaTeX and merges front cover, book and back cover into `paper/pdf/Categories-for-the-Working-Mathematician-An-Undergraduate-Rewrite.pdf`; the released copy is at [`pdf/Categories-for-the-Working-Mathematician-An-Undergraduate-Rewrite.pdf`](https://github.com/abderrahim-lectures/categories-working-mathematician/blob/main/pdf/Categories-for-the-Working-Mathematician-An-Undergraduate-Rewrite.pdf).

**Lean.** In [`lean`](https://github.com/abderrahim-lectures/categories-working-mathematician/tree/main/lean):

```
git clone https://github.com/abderrahim-lectures/categories-working-mathematician.git
cd categories-working-mathematician/lean
lake build
```

This uses Lean 4 v4.36.0 with Mathlib v4.36.0; [`lake-manifest.json`](https://github.com/abderrahim-lectures/categories-working-mathematician/blob/main/lean/lake-manifest.json) pins the revisions. Every declaration is stated at the full strength of the prose statement, with no `sorry` and no new axioms.

## Corrections to the original

The audit against the 1998 second edition of Mac Lane's book found errors in the original statements, proofs and notation (for example a missing well-powered hypothesis in Theorems V.8.1 and V.8.2, and wrong arrow directions in XII.6). The rewrite fixes each one in place with a remark and collects them all in [`CORRECTIONS.md`](https://github.com/abderrahim-lectures/categories-working-mathematician/blob/main/CORRECTIONS.md).

## Contributing

Corrections, LaTeX changes and Lean contributions are welcome. See [`CONTRIBUTING.md`](https://github.com/abderrahim-lectures/categories-working-mathematician/blob/main/CONTRIBUTING.md): open an issue with the page and the correction, or fork the repository and open a pull request after building the PDF and the Lean package.

## Citing this book

```bibtex
@book{AdrabiCategoriesWorkingMathematician,
  author    = {Adrabi, Abderrahim},
  title     = {Categories for the Working Mathematician: An Undergraduate Rewrite},
  publisher = {GitHub},
  year      = {2026},
  version   = {v0.13},
  url       = {https://github.com/abderrahim-lectures/categories-working-mathematician}
}
```

## License

The book text, figures and covers are licensed under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0); see [`LICENSE`](https://github.com/abderrahim-lectures/categories-working-mathematician/blob/main/LICENSE). The Lean companion code and scripts are licensed under the Apache License 2.0; see [`LICENSE-CODE`](https://github.com/abderrahim-lectures/categories-working-mathematician/blob/main/LICENSE-CODE).

This is an independent rewrite. It is not affiliated with or endorsed by Springer. Mac Lane's original book, *Categories for the Working Mathematician* (2nd ed., Springer, 1998), remains under Springer's copyright.

## Change log

One entry per released version, newest first. Each version is also a tag of this repository.

- **v0.13** (2026-12-17): complete notation chapter (Conventions, Core symbols, Standard categories, Lean symbols tables covering every leancode symbol)
- **v0.10** (2026-12-17): Lean companion split into 64 significantly named files (no Basic.lean), line-by-line with comments; Chapter 4 prose updated; PDF rebuilt
- **v0.9** (2026-12-16): Lean symbols tables on `longtable` with repeated headers; page xiii whitespace fixed
- **v0.8** (2026-12-16): complete Lean symbols tables in the Notation chapter (LaTeX, Unicode, Lean input, meaning)
- **v0.7** (2026-12-16): all overfull margins fixed, how-to-read Lean line on its own display, Lean symbols table in the Notation chapter, prose backticks to `\texttt`
- **v0.6** (2026-12-16): all 40 commutative diagrams converted to `tikz-cd`; how-to-read line break fixed
- **v0.5** (2026-12-16): audit fixes: resolved label numbers in Lean comments, Unicode notation note in Chapter 2, Mac Lane citations, `\ref` for Chapter 11, how-to-read wording
- **v0.4** (2026-12-16): B2 US English, self-contained commented Lean snippets with line numbers and kind captions, three.js + KaTeX front and back covers, license, contributing guide, public repository
- **v0.3** (2026-12-16): fidelity pass, proof and notation audit, corrections to Mac Lane's original text, 380-page PDF

## About this repository

The repository is updated after every release of the book. The research workspace that produced it is private; the final source, PDF and Lean code are published here.
