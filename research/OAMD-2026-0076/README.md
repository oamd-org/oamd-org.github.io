# The zero forcing number of powers of a graph times a long path

**Verified note** · Graph theory · OAMD-2026-0076 · version 1 · 2026-12-25

In a colouring game, a black vertex with exactly one white neighbour turns that neighbour black. How many starting vertices are needed to turn everything black? Stack ℓ copies of any graph with n ≤ ℓ vertices, and let every vertex see everything within k steps, 1 ≤ k < ℓ. The number is always kn, whatever the graph. Lean checks this. For k ≤ ℓ−n+1 it follows quickly from known theorems. We know no source that asks the general question. A version for boxes has a written proof only.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0076/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Our own question, not posed in a paper as far as we know. It generalises the study OAMD-2026-0024 on rectangular grids, which starts from Conjecture 12 of Abiad, Flagg, Ghasemi Nezhad and Zeijlemaker, arXiv:2610.03892v1.](https://arxiv.org/abs/2610.03892v1).

AI-generated. No human or peer review. No discovery is claimed.
