# Categories for the Working Mathematician — undergraduate rewrite: plan

## Objective
Rewrite Mac Lane's *Categories for the Working Mathematician* for undergraduates
in the rigor and style of Rotman's *An Introduction to Homological Algebra*.
LaTeX text, with Lean 4 code for each proof and example.

## Source
Affiliation: Mohammed V University in Rabat, Morocco
Source PDF: paper/maths/braided-sym-deriv/references/Categories for the Working Mathematician-Springer (1998).pdf

The real book (2nd ed., 332 pages) is the reference. Its table of contents matches the OCR text `corpus/staging/books/batch-053/Categories for the Working Mathematician-Springer (2010).md`, which is an aid only: statements and proofs are verified against the PDF pages.

## Audit
The correctness, notation and Lean-fidelity audit is recorded in `CORRECTIONS.md` (errors in the original text, fixed with in-place remarks) and in the chapter remarks.

## Chapter map (Mac Lane, 2nd ed.)
| Ch | Mac Lane title | status |
|----|----------------|--------|
| I   | Categories, Functors, and Natural Transformations | written and audited (v0.3) |
| II | Constructions on Categories | written and audited (v0.3) |
| III | Universals and Limits | written and audited (v0.3) |
| IV | Adjoints | written and audited (v0.3) |
| V | Limits | written and audited (v0.3) |
| VI | Monads and Algebras | written and audited (v0.3) |
| VII | Monoids | written and audited (v0.3) |
| VIII | Abelian Categories | written and audited (v0.3) |
| IX | Special Limits | written and audited (v0.3) |
| X | Kan Extensions | written and audited (v0.3) |
| XI | Symmetry and Braiding in Monoidal Categories | written and audited (v0.3) |
| XII | Structures in Categories | written and audited (v0.3) |

## Style guide (Rotman model)
- Short sentences, one idea each (at most 30 words).
- Motivate each definition with a concrete example first.
- State the hypotheses of every result in full; no "clearly".
- Give worked examples of each new notion.
- Put exercises after the section, with selected answers.

## Lean binding
- Every definition, theorem, proposition and example carries `\lean{Name}`.
- The declaration with that name lives in `lean/CategoriesBook/...`.
- The package `lean/` path-requires the shared `Research` library (one global
  Mathlib v4.36 and TauCeti). `.lake` is a symlink to the shared cache.
- Check with `bash tools/scripts/book/check-book.sh book/categories-working-mathematician`
  and `lake build` in `lean/`.

Lean files: significant names
