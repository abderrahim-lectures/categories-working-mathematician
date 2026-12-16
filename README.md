# Categories for the Working Mathematician — An Undergraduate Rewrite

**A complete undergraduate rewrite of Saunders Mac Lane's *Categories for the Working Mathematician*, in the style and rigor of Rotman's *An Introduction to Homological Algebra*, with a Lean 4 companion for every chapter.**

Author: Abderrahim Adrabi, Mohammed V University in Rabat.
Current version: **v0.3**.
PDF: [`pdf/Categories-for-the-Working-Mathematician-An-Undergraduate-Rewrite.pdf`](pdf/Categories-for-the-Working-Mathematician-An-Undergraduate-Rewrite.pdf)

Supported by [Open Math OS](https://www.openmathmodel.org/).

## The idea of the book

Mac Lane's book is the standard introduction to category theory, and it is famous for being hard to read. Its statements are compressed, its proofs often leave steps to the reader, and its notation and examples come from the 1970s. This book rewrites all twelve chapters for a student who meets categories for the first time. It keeps Mac Lane's plan, his order of topics, his examples and his original ideas. It adds the piece-by-piece explanation of Rotman's textbook: every definition is explained, every proof is written out step by step, and every chapter ends with exercises and selected answers.

The book uses modern mathematical language in clear B2 US English. Sentences are short and technical terms are defined where they first appear. Every theorem, proposition, lemma, example and proof has a matching Lean 4 declaration in the companion package. The Lean code shown in the book is self-contained: each snippet carries the imports and opens it needs, so a reader can copy it into a file and check it. Code listings carry line numbers.

The rewrite also corrects the errors found in Mac Lane's original text. Each correction is marked by a remark in the book and listed in [`CORRECTIONS.md`](CORRECTIONS.md).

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
| `paper/` | LaTeX source: `book.tex`, `style/bookstyle.sty`, `frontmatter/`, `chapters/`, `cover/`, `build.sh` |
| `pdf/` | the PDF of the current version |
| `lean/` | Lean 4 companion: `CategoriesBook/Chapter1..12/Basic.lean` |
| `CORRECTIONS.md` | errors found in Mac Lane's original text and corrected in this rewrite |
| `LICENSE`, `LICENSE-CODE` | licenses for the book text and for the code |

## Building

**PDF.** In `paper/`: `bash build.sh` (needs LuaLaTeX, Chrome/Chromium with WebGL for the three.js cover, and `pdfunite`). It renders `cover/cover.html` (three.js prism, KaTeX labels) to `cover/cover.pdf`, compiles `book.tex` twice with LuaLaTeX and merges cover and book into `paper/pdf/Categories-for-the-Working-Mathematician-An-Undergraduate-Rewrite.pdf`; the released copy is in `pdf/`.

**Lean.** In `lean/`: `lake build` (Lean 4 v4.36.0 with Mathlib v4.36.0; `lake-manifest.json` pins the revisions). Every declaration is stated at the full strength of the prose statement, with no `sorry` and no new axioms.

## Corrections to the original

The audit against the 1998 second edition of Mac Lane's book found errors in the original statements, proofs and notation (for example a missing well-powered hypothesis in Theorems V.8.1 and V.8.2, and wrong arrow directions in XII.6). The rewrite fixes each one in place with a remark and collects them all in [`CORRECTIONS.md`](CORRECTIONS.md).

## Citing this book

```bibtex
@book{AdrabiCategoriesWorkingMathematician,
  author    = {Adrabi, Abderrahim},
  title     = {Categories for the Working Mathematician: An Undergraduate Rewrite},
  publisher = {GitHub},
  year      = {2026},
  version   = {v0.3},
  url       = {https://github.com/abderrahim-lectures/categories-working-mathematician}
}
```

## License

The book text, figures and cover are licensed under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0); see [`LICENSE`](LICENSE). The Lean companion code and scripts are licensed under the Apache License 2.0; see [`LICENSE-CODE`](LICENSE-CODE).

This is an independent rewrite. It is not affiliated with or endorsed by Springer. Mac Lane's original book, *Categories for the Working Mathematician* (2nd ed., Springer, 1998), remains under Springer's copyright.

## About this repository

The repository is updated after every release of the book. The research workspace that produced it is private; the final source, PDF and Lean code are published here.
