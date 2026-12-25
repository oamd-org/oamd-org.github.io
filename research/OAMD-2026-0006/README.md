# Laplacian energy of a tree from a connected core

**Verified note** · Spectral graph theory · OAMD-2026-0006 · version 3 · 2026-12-25

Laplacian energy measures how widely the eigenvalues of a graph spread around their average. We prove a lower bound for trees of diameter at least four that needs only the number of vertices and two leaf counts: ℓ, and ℓ′ after all leaves are removed. It improves a published leaf bound. For many trees, especially long ones, other known bounds are stronger. So this is a verified note, not a discovery: the bound is correct and machine-checked, and large subdivided stars come arbitrarily close to equality.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0006/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [The Radenković–Gutman problem on trees of smallest Laplacian energy, and the lower bounds for trees in Ganie, Rather and Pirzada, On a conjecture of Laplacian energy of trees](https://arxiv.org/abs/2107.09162).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 3, 2026-12-25**

- The page on the reviews said about the review of the mathematics: “It restated the main bounds for the standard Laplacian matrix of a graph and proved them from the study's Lean code.” That was wrong or not exact. It now says: “It restated bounds (2), (3) and (5) for the standard Laplacian matrix of a graph and proved them from the study's Lean code.”
- The page on the reviews said about the review of earlier work: “This session compared the bounds with earlier ones by Das and Mojallal, by Ganie, Rather and Pirzada, and others, and corrected two citations.” That was wrong or not exact. It now says: “This session compared the bounds with earlier ones by Das and Mojallal, by Ganie, Rather and Pirzada, and others. It asked for two corrections of citations, and they were made.”
- The page on the reviews said about the review of earlier work: “Two of the manuscripts cited could not be verified in full.” That was wrong or not exact. It now says: “Several related papers were not read in full.”
- The page on the reviews said about the independent proof: “It proved all three bounds independently, showed that the first one holds for every n with a little room to spare, and confirmed that the leading constant cannot be improved.” That was wrong or not exact. It now says: “It proved bounds (1) to (3), but was not given (4) and (5), the bounds with leaves. It showed that (3) holds for every n and that the leading constant cannot be improved.”
- The page on AI systems left out two things that reviewing sessions supplied. The session that searched the literature supplied the example of the path on four vertices. The session that reviewed the mathematics worded the passage on cores that contain leaves. The page now says so.
- No theorem, proof or Lean statement changed.

**Version 2, 2026-12-25**

- The first lines said that a published lower bound for trees depends only on the number of leaves. That was wrong: it depends on the number of vertices too. The text now says so.
- The section on adding edges spoke of a core of a connected graph, but a core was defined for trees only. The section now states the conditions itself: the set is not empty, it is connected inside the graph, and every vertex is within distance two of it.
- Theorem 1 began with trees on at least two vertices and then stated bound (3) for every order. It now says plainly that (3) holds for every tree with a core, also for the tree with one vertex.
- No claim of a theorem, no proof and no Lean file changed.

Earlier versions: [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0006-v2/research/OAMD-2026-0006), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0006-v1/research/OAMD-2026-0006)
