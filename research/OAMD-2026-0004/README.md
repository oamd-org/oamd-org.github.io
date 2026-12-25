# Adding universal vertices preserves a triangle-density bound

**Candidate discovery** · Graph theory and combinatorics · OAMD-2026-0004 · version 3 · 2026-12-25

Fløystad and Holmsen bound the triangles in certain graphs without induced four-cycles. They left open whether the bound survives when we add vertices joined to everything. For the graphs their theorem covers, it does at once. We prove it for all other graphs without induced four-cycles that satisfy the bound, and show that it becomes strict unless the graph is complete. We also characterise the graphs of any kind that keep the bound. Without induced four-cycles it can still fail (see OAMD-2026-0015), but enough added vertices repair it.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0004/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [G. Fløystad and A. F. Holmsen, Clique number and triangle densities in C4-free graphs, arXiv:2608.19686, version 1 (20 August 2026): the question in the paragraph after Lemma 21, about inequality (6).](https://arxiv.org/abs/2608.19686v1).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 3, 2026-12-25**

- The text said that a separate program recounted everything. One half of Theorem 2, Part 2 was tested on a single graph only: that the bound fails after many additions when too few edges are missing. The text now says so. Lean checks the proof of that half.
- The PDF said that Fløystad and Holmsen left open only the graphs that their theorem does not cover. Their paper does not say that its theorem settles a part of the question. The PDF now says this.
- Our lower bound for the number of missing edges is not the best possible. The text now says so and gives a slightly better one. It also credits a theorem of Han and Kwak (2012), which already implies ours in small cases.
- The negative answer to the wider question of Fløystad and Holmsen also follows from a theorem of 2006. The text now says so and refers to study OAMD-2026-0015.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- Several sentences about the paper of Fløystad and Holmsen left out a condition. Their Theorem 2 and Proposition 19 are for graphs without an induced four-cycle. The text now says so.
- No theorem, proof or Lean file changed.

Earlier versions: [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0004-v2/research/OAMD-2026-0004), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0004-v1/research/OAMD-2026-0004)
