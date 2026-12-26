# The zero forcing number of every power of a rectangular grid

**Candidate discovery** · Graph theory · OAMD-2026-0024 · version 7 · 2026-12-26

In a colouring game on a graph, a black vertex with exactly one white neighbour turns it black. How few black vertices can turn everything black? For k-th powers of b×l grids, Abiad, Flagg, Ghasemi Nezhad and Zeijlemaker conjectured a formula in 2026. As others noticed, it fails for some grids. We prove the corrected conjecture and a formula for larger powers. Up to three rows the conjecture was known (J. Budnitz and others). For l ≥ b ≥ 4 it follows from known theorems, except for the b−3 largest k < l.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0024/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Abiad, Flagg, Ghasemi Nezhad and Zeijlemaker, arXiv:2610.03892v1, Conjecture 12 (Section 3, page 7)](https://arxiv.org/abs/2610.03892v1).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 7, 2026-12-26**

- Section 5 said: “Define monic polynomials q_0, q_1, … with q_t of degree t by the Gram-Schmidt rule”. It did not say where the list ends, so the definition was wrong. From q_(n+1) on the rule divides zero by zero, even for the sequences that the proof uses, and for other sequences this can happen earlier. The text now defines only q_0 to q_n. If a denominator is zero, the construction stops, and the sequence is not good for n. The proofs use no other polynomials. GPT-6.3 Astra, a model of the second AI family, found this on 25 December 2026 when it read version 6.
- The page on Lean now says how the formal definition treats a zero denominator, and why it gives the same good sequences. The page on the AI systems now names the GPT session.
- No theorem, proof or Lean file changed.

**Version 6, 2026-12-25**

- The page on the reviews said about the review of the mathematics: “It asked for no changes.” That was wrong or not exact. It now says: “It required no changes.”
- The page on the reviews said about the review of the mathematics: “Version 2: a new session compared every changed sentence with the theorem and the Lean statement and passed the corrected text.” That was wrong or not exact. It now says: “Version 2: a new session checked the changed sentences against the theorems and the source and passed the corrected text.”
- The page on AI systems said that the sessions that checked the study had no part in the research. That was not exact: at least one of them supplied something that is now in the study. The page now says so.
- No theorem, proof or Lean statement changed.

**Version 5, 2026-12-25**

- The text said, on the basis of a computation, which part of the lower bound follows from known theorems. It now gives the short argument for this part, which is k at most l - b + 2 for a grid with b rows and l columns, b at most l. It also says that the argument through the pathwidth cannot give more.
- The text counted the lower bound as new for all k from 2 on when the grid has at least four rows and four columns. That was too much. For all but the b - 3 largest values of k below l it follows from known theorems, and the text now says so everywhere.
- The page on earlier work said that the manuscript of J. Budnitz came ten days before our first version. The number was false: the dates are 14 and 25 December. The page now says only that the manuscript came before.
- The page on the AI systems now says that its account is of the first version, and that other AI sessions made the later corrections.
- No theorem, proof or Lean file changed.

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

Earlier versions: [version 6](https://github.com/oamd-org/research/tree/OAMD-2026-0024-v6/research/OAMD-2026-0024), [version 5](https://github.com/oamd-org/research/tree/OAMD-2026-0024-v5/research/OAMD-2026-0024), [version 4](https://github.com/oamd-org/research/tree/OAMD-2026-0024-v4/research/OAMD-2026-0024), [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0024-v3/research/OAMD-2026-0024), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0024-v2/research/OAMD-2026-0024), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0024-v1/research/OAMD-2026-0024)
