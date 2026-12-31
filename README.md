# Three Mathematical Papers

Author: Ben Teng

This release contains three related English manuscripts and their source files. The three papers are separated by mathematical question and can be cited independently.

## Contents

- `papers/01-hidden-induced-observations/`
- `papers/02-response-laws/`
- `papers/03-deletion-decks/`
- `arxiv-source/` contains three separate source archives.
- `code/` contains the local reproducibility and Lean material used by the manuscripts.
- `docs/` contains the claim map, priority boundary, and verification checklist.

## Reproducing the formal checks

With Git, Python 3 and Lean's toolchain manager Elan installed, run the following from the repository root.

```sh
python3 code/verify_lean.py --with-tables
```

The command builds both pinned projects, runs all eight auxiliary checks and both axiom audits, and asks Lean's kernel to replay every local module. The [verification guide](docs/VERIFICATION.md) also explains how to regenerate the finite matrices from graph edges and compare them with the Lean input.

The formal proofs cover specific parts of the three articles. The [scope and hypotheses](code/trees/FORMALIZATION_SCOPE.md), [formalization status](docs/formalization/STATUS.md), and [three-paper coverage audit](docs/formalization/COVERAGE.md) distinguish verified results from arguments that still require mathematical review.

## arXiv use

Submit one archive from `arxiv-source/` per arXiv submission. Paper I has a main source and a supplementary source file in the same archive. Papers II and III are independent source archives. arXiv treats them as separate submissions, so the three papers must be submitted separately if all three are posted.

## Local verification

The PDFs were compiled locally with Tectonic and checked for page structure, embedded fonts and links. The source archives were extracted and compiled again after packaging.

## Authorship and license

The author line is `Ben Teng`. No license is granted by this package. Choose a GitHub license before public release if reuse rights should be granted.

The public GitHub repository for this release is available at https://github.com/sv285y6v95-hash/hidden-observation-capacity-response-laws. arXiv submission remains subject to the account's category endorsement and submission workflow.
