# Small cliques, no induced four-cycle: a better bound for triangles

**Verified note** · Extremal graph theory · OAMD-2026-0063 · version 3 · 2026-12-25

How many triangles can a graph have if every four-cycle has a diagonal and all cliques are small? An earlier study of ours left open the best exponent in one kind of bound, somewhere between 1/2 and 4/5. This note shows that it is at least 3/4. The result follows in a few lines from a theorem of Gyárfás, Hubenko and Solymosi of 2002. The note states it with an explicit constant and adds a proof checked in Lean. No discovery is claimed.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0063/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [OAMD-2026-0015, Section 8, which left the best exponent open; and G. Fløystad and A. F. Holmsen, Clique number and triangle densities in C4-free graphs, arXiv:2608.19686, version 1, Section 6, which asks for the best bound on the triangle density in terms of edge density and clique number.](https://arxiv.org/abs/2608.19686v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 3, 2026-12-25**

- Corollary 3 was false as printed. It left out the condition that the graph has no induced four-cycle. The text now states it. The proof and the Lean theorem always had it. The headline formula and the page on Lean left out the same condition, and they now state it too.
- The text understated earlier work. Theorem 1, even with a smaller constant, follows in a few lines from a theorem of Gyárfás, Hubenko and Solymosi (2002). The text, the summary and the page on earlier work now say so, and Section 6 gives the argument. The note adds the statement with an explicit constant and a proof checked in Lean.
- The description of a theorem of Fox and coauthors was wrong. Its second part bounds the number of cliques with j+1 vertices by means of the number with j vertices, so the case of triangles is j = 2.
- Section 3 said that a certain number is never large in a graph without induced four-cycles. This is false if the graph has large cliques. The text now gives the bound that holds: two vertices that are not joined have at most as many common neighbours as the largest clique has vertices.
- The page on the use of AI said that one session prepared this edition. One session wrote the first version, and other sessions made corrections. The page now says so.
- No proof and no Lean file changed.

**Version 2, 2026-12-25**

- Section 5 said that we do not know whether graphs of a certain kind exist. As worded this was wrong, because complete graphs are of that kind. The open case is the one in which the clique number is small compared with the number of vertices, and the text now says so.
- No theorem, proof or Lean file changed.

Earlier versions: [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0063-v2/research/OAMD-2026-0063), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0063-v1/research/OAMD-2026-0063)
