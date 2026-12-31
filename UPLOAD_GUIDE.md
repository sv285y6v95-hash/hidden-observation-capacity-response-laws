# Upload guide

## GitHub

Create an empty repository and upload the contents of `three-paper-release-v1/` as the repository root. Keep the three directories under `papers/` unchanged. The top-level PDFs are intended for readers who do not need to compile TeX.

The repository contains no compiled Lean cache. A fresh Lean build will create local `.lake` files that are ignored by `.gitignore`.

## arXiv

Submit these archives separately.

1. `arxiv-source/01-hidden-induced-observations.tar.gz` for Paper I. Submit `main.tex` as the primary manuscript. `supplement.tex` can be kept as supplementary source or appended if the target venue requires one file.
2. `arxiv-source/02-response-laws.tar.gz` for Paper II.
3. `arxiv-source/03-deletion-decks.tar.gz` for Paper III.

A single arXiv submission cannot represent three independent papers. Each paper needs its own title, abstract, metadata, and submission record. The author name in all three sources is Ben Teng.

Before public posting, check the arXiv category, license selection, and whether the supplement should be included in the primary source. No upload has been performed by this package.
