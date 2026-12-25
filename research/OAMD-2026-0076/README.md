# The zero forcing number of powers of a graph times a long path

**Verified note** · Graph theory · OAMD-2026-0076 · version 4 · 2026-12-25

In a colouring game, a black vertex with exactly one white neighbour turns that neighbour black. How many starting vertices are needed to turn everything black? Stack ℓ copies of any graph with n ≤ ℓ vertices, and let every vertex see everything within k steps, 1 ≤ k < ℓ. The number is always kn, whatever the graph. Lean checks this. For k ≤ ℓ−n+1 it follows quickly from known theorems. We know no source that asks the general question. A version for boxes has a written proof only.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0076/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Our own question, not posed in a paper as far as we know. It generalises the study OAMD-2026-0024 on rectangular grids, which starts from Conjecture 12 of Abiad, Flagg, Ghasemi Nezhad and Zeijlemaker, arXiv:2610.03892v1.](https://arxiv.org/abs/2610.03892v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 4, 2026-12-25**

- The page on the reviews said about the sessions that examined the study: “None of them wrote it.” That was wrong or not exact. It now says: “None of them wrote it, with two exceptions: the session that reviewed earlier work supplied the argument in Section 10 for k ≤ ℓ−n+1 and for boxes, and the boxes named in Section 2, and the session that reviewed the mathematics wrote several sentences in Sections 10 and 12.”
- The page on the reviews said about the review of the mathematics: “It found no exception and no error.” That was wrong or not exact. It now says: “It found no exception and no gap.”
- The page on the reviews said about the review of earlier work: “A later search found a manuscript by Budnitz of December 2026 that settles paths of two and three points; it is now credited too.” That was wrong or not exact. It now says: “Another session later found a manuscript by Budnitz of December 2026 on paths of two and three points; it is now credited too.”
- The page on AI systems said that the sessions that checked the study had no part in the research. That was not exact: two of them supplied words or arguments that are now in the study. The page now says so, and it also names the sentences that the session that reviewed the mathematics wrote.
- The page on AI systems named Claude Opus 5.5 as a second model of the reviews. Our records show only Claude Opus 5.6, the model that also prepared the study. The page now refers to the page on the reviews, which names the models.
- The page on AI systems now says that all later versions contain corrections, not only those that it named.
- No theorem, proof or Lean statement changed.

**Version 3, 2026-12-25**

- Section 10 quotes a computation from our study OAMD-2026-0024, on a simpler bound for grids. We had left out the condition that the grid has at least as many layers as the graph H has vertices. Without it the sentence was false: for three vertices, two layers and k = 1 the bound is 2 and not 3. The sentence now gives the whole range, 2 ≤ n ≤ 14, n ≤ ℓ ≤ 33 and 1 ≤ k < ℓ. The page on earlier work had the same gap and is corrected too.
- The summary of the text now says that k is at least 1. The theorems always said so.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The value for k = 1 was credited to a paper of 2017. That paper credits it to the AIM group (2008), and the text now says so.
- The existence of real symmetric matrices with prescribed eigenvalues and a given graph is now also credited to Monfared and Shader. The text said that the preprint of Abiad and others began the study of these numbers. It now says the systematic study.
- No theorem, proof or Lean file changed.

Earlier versions: [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0076-v3/research/OAMD-2026-0076), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0076-v2/research/OAMD-2026-0076), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0076-v1/research/OAMD-2026-0076)
