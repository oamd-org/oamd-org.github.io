# The zero forcing number of every power of a rectangular grid

**Candidate discovery** · Graph theory · OAMD-2026-0024 · version 4 · 2026-12-25

In a colouring game on a graph, a black vertex with exactly one white neighbour turns it black. How many black vertices must we start with to turn everything black? For powers of rectangular grids, Abiad, Flagg, Ghasemi Nezhad and Zeijlemaker conjectured a formula in 2026. As others noticed, the printed version fails for some grids. We prove the corrected conjecture, and find the answer for all larger powers. Up to three rows the corrected conjecture was known (J. Budnitz and others). Part of the rest follows from known results.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0024/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Abiad, Flagg, Ghasemi Nezhad and Zeijlemaker, arXiv:2610.03892v1, Conjecture 12 (Section 3, page 7)](https://arxiv.org/abs/2610.03892v1).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 4, 2026-12-25**

- For grids with two rows, and for three rows with k at least 2, J. Budnitz had proved the formula and the result on matrices before us, in a manuscript of 14 December 2026 on GitHub. We had missed it. The text now credits it, and it claims the lower bound as new only for k at least 2 and grids with at least four rows and four columns.
- The statement on the AI systems named one model for the checks of all studies. It now names the model for the checks of this study only.
- No theorem, proof or Lean file changed.

**Version 3, 2026-12-25**

- Abiad, Flagg, Ghasemi Nezhad and Zeijlemaker say that their values for powers of paths and cycles can be read off from earlier work on matrices. We had credited these values to them alone. The text and the page on earlier work now say it as they do.
- The page on earlier work now says that Theorem 3 was known for grids with one row.
- A comment in the check program described the search in the wrong order, and the text called an example "the smallest case", which it is not. The program itself and its results were right.
- The page on Lean said that we compared the formal statements with the text or the source "by hand". A reader could think that a person did this. AI systems did it by reading both, and the page now says so.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- Section 1 stated the minimum rank problem without the condition that the other entries must not be zero. As written, the answer would have been 0. The condition is now there. Theorem 3 always had it.
- We said that others had noticed that the printed conjecture fails for all grids with more rows than columns. They recorded one such grid, with three rows and two columns, and the text now says so.
- Section 10 now credits the bound by the pathwidth to Aazami and to Barioli and coauthors, and it describes correctly which cases two known routes do not reach: the largest values of k, also on long grids.
- Two slips: the source mentions power dominating sets, not power networks, and Section 9 spoke of pictures that do not exist.
- No theorem, proof or Lean file changed.

Earlier versions: [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0024-v3/research/OAMD-2026-0024), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0024-v2/research/OAMD-2026-0024), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0024-v1/research/OAMD-2026-0024)
