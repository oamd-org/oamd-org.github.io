# The zero forcing number of every power of a cylinder

**Verified note** · Graph theory · OAMD-2026-0052 · version 3 · 2026-12-25

In a colouring game on a graph, a black vertex with exactly one white neighbour turns that neighbour black. How many black vertices must we start with to turn everything black? We answer this for all powers of cylinders, that is, of grids whose rows are closed up to circles. For small powers the number is k·min(2b, ℓ). Lean checks the complete theorem. This naturally continues our study of rectangular grids and a 2026 paper by Abiad, Flagg, Ghasemi Nezhad and Zeijlemaker. We know no source that asks this.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0052/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Our own question, not posed in a paper. It continues the study OAMD-2026-0024 and Abiad, Flagg, Ghasemi Nezhad and Zeijlemaker, arXiv:2610.03892v1, Section 3, on powers of paths, cycles and rectangular grids.](https://arxiv.org/abs/2610.03892v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 3, 2026-12-25**

- The study credited the value for powers of cycles to a paper of 2026. G. J. Chang and J. C.-H. Lin had proved it earlier, in a paper dated 2014, together with the largest kernel dimension of real symmetric matrices. The text, the page on earlier work and the references now say so.
- The counting bound in Section 8 is a known bound, by way of the pathwidth of a graph. The text now names the sources.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The summary said that Abiad, Flagg, Ghasemi Nezhad and Zeijlemaker started the subject. Zero forcing is older. Their paper began the systematic study for powers of graphs, as Section 8 always said.
- No theorem, proof or Lean file changed.

Earlier versions: [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0052-v2/research/OAMD-2026-0052), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0052-v1/research/OAMD-2026-0052)
