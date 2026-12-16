# Contributing

Thank you for helping improve the book. Contributions of errata, LaTeX edits and Lean code are welcome.

## Report an error

Open an issue with:

- the chapter, section and page (the printed page number);
- the exact sentence, formula or proof step;
- what is wrong and the correction;
- for a correction to Mac Lane's original text, the page of the 1998 second edition.

## Correct the LaTeX

1. Fork the repository and create a branch.
2. Edit the chapter files under [`paper/chapters`](https://github.com/abderrahim-lectures/categories-working-mathematician/tree/main/paper/chapters) (front matter in [`paper/frontmatter`](https://github.com/abderrahim-lectures/categories-working-mathematician/tree/main/paper/frontmatter), the style in [`paper/style/bookstyle.sty`](https://github.com/abderrahim-lectures/categories-working-mathematician/blob/main/paper/style/bookstyle.sty)).
3. Follow the book's rules:
   - B2 US English: short sentences (at most 25–30 words), common words, technical terms defined at first use;
   - plain prose: state the positive claim directly;
   - keep Mac Lane's structure, statements, examples and notation;
   - every `\lean{...}` tag must name a declaration in [`lean/CategoriesBook`](https://github.com/abderrahim-lectures/categories-working-mathematician/tree/main/lean/CategoriesBook);
   - every `\label` must be unique and every `\ref` must resolve.
4. Build and check: from the repository root run `cd paper && bash build.sh` (LuaLaTeX, Chrome/Chromium for the covers, `pdfunite`). The PDF is written to `paper/pdf/`. Repository: https://github.com/abderrahim-lectures/categories-working-mathematician
5. Commit and open a pull request with a short description and the pages affected.

## Correct or extend the Lean companion

1. Edit [`lean/CategoriesBook/ChapterN/Basic.lean`](https://github.com/abderrahim-lectures/categories-working-mathematician/tree/main/lean/CategoriesBook).
2. Keep each declaration's statement matched to the prose statement at full strength.
3. No `sorry`, no `admit`, no new axioms, and no bare terminal `simp`/`aesop`/`omega`/`decide`/`tauto`.
4. Put each declaration on short lines and comment every declaration and non-obvious proof step in plain English.
5. Keep the matching `\begin{leancode}...\end{leancode}` block in the chapter in sync: the block starts with the imports and opens it needs and compiles on its own.
6. Build: from the repository root run `cd lean && lake build` (Lean 4 v4.36.0 with Mathlib v4.36.0).

## Licensing

By contributing you agree that your text and figure contributions are licensed under CC BY-SA 4.0 and your code contributions under Apache-2.0, the licenses of this repository.
