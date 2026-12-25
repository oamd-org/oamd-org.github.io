# When does adding universal vertices repair a triangle-density bound?

**Verified note** · Graph theory and combinatorics · OAMD-2026-0100 · version 3 · 2026-12-25

Fløystad and Holmsen bound the triangle density of certain graphs, and did not know whether the bound survives adding universal vertices, which are joined to all others. Study OAMD-2026-0004 settled this and began the case of arbitrary graphs, continued here. For every graph with at least three vertices that is not complete, the numbers of added vertices for which the bound holds have no gaps. We say exactly when they are unbounded. One graph on 32 vertices obeys the bound only after 9 to 16 additions.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0100/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [G. Fløystad and A. F. Holmsen, Clique number and triangle densities in C4-free graphs, arXiv:2608.19686, version 1 (20 August 2026): inequality (6) and the paragraph after Lemma 21. The case of arbitrary graphs was begun in OAMD-2026-0004.](https://arxiv.org/abs/2608.19686v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 3, 2026-12-25**

- The text said that the test program checks Step 3 on many values. The program tested only the order of the three numbers in that step. It now also tests that the other four numbers in that step have no valley, and the text says exactly what is tested.
- The text said that the separate Lean file states Theorems 1 to 4 again. For the first graph of Theorem 4 it states only that the set is empty. The equality in the same sentence of the theorem follows from the counts in the main Lean file. The text now says so.
- The text now also says which cases the random graphs in the test did not reach.
- The page on the AI systems said that one session prepared this study. That was true only of the first version, and the page now says so. No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The section on earlier work said that study OAMD-2026-0004 had settled the equality case only for one kind of graph. Part 1 of its Theorem 2 also settles the graphs that satisfy the bound themselves. The text now says so.
- The footer of the PDF now has the number of the study.
- No theorem, proof or Lean file changed.

Earlier versions: [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0100-v2/research/OAMD-2026-0100), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0100-v1/research/OAMD-2026-0100)
