# Small cliques, no induced four-cycle: a better bound for triangles

**Verified note** · Extremal graph theory · OAMD-2026-0063 · version 2 · 2026-12-25

How many triangles can a graph have if every four-cycle has a diagonal and all cliques are small? An earlier study of ours left open the best exponent in one kind of bound, somewhere between 1/2 and 4/5. This note shows that it is at least 3/4. The ingredients are known, and for bounded clique size the result follows from a theorem of Fox and coauthors. The note adds one explicit bound for all clique sizes and a proof checked in Lean. No discovery is claimed.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0063/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [OAMD-2026-0015, Section 8, which left the best exponent open; and G. Fløystad and A. F. Holmsen, Clique number and triangle densities in C4-free graphs, arXiv:2608.19686, version 1, Section 6, which asks for the best bound on the triangle density in terms of edge density and clique number.](https://arxiv.org/abs/2608.19686v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 2, 2026-12-25**

- Section 5 said that we do not know whether graphs of a certain kind exist. As worded this was wrong, because complete graphs are of that kind. The open case is the one in which the clique number is small compared with the number of vertices, and the text now says so.
- No theorem, proof or Lean file changed.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0063-v1/research/OAMD-2026-0063)
