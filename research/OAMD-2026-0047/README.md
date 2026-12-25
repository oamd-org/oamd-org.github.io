# Cycles and short paths minimise the variance of the random resolving time

**Verified note** · Graph theory · OAMD-2026-0047 · version 2 · 2026-12-25

Draw random vertices of a connected graph until the distances to them tell all vertices apart. Geneson, Lu and Worley asked which graphs of each order minimise and maximise the variance of the number of draws. We settle the minimum for every order n ≥ 4: the path for n = 4, 6, 8, 10, and the cycle otherwise. The same holds when edges must be told apart. The proofs combine known facts. The mixed version stays open. The asymptotic maximum was found earlier by Blake Stone.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0047/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Geneson, Lu and Worley, Probabilistic metric dimension of graphs, arXiv:2612.35538v1, Question 8.6 (page 30)](https://arxiv.org/abs/2612.35538v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 2, 2026-12-25**

- Version 1 claimed too much. It called the statement that many pairs of vertices fail to resolve the graph its main step. For 11 or more vertices this follows in a few lines from an argument that D. Garijo, A. González and A. Márquez published in 2013, in a paper that this study already cited for something else. The same argument is enough for the answer in the vertex version for every even order from 6 on.
- Section 6 now gives this shorter proof, in writing only. The summary, Sections 2, 8 and 12 and the page on earlier work say what is known.
- The study is now called a note and no longer a candidate discovery. We still found no earlier statement of the answer itself.
- Section 10 said that the edge version first has other graphs with the largest variance for five vertices. This happens already for four vertices. The text now says so.
- Section 10 now says how the two bounds on the random time give the variance bound. A reader who inserts them in the usual formula gets too little.
- No theorem and no Lean file changed. The longer proof is still there.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0047-v1/research/OAMD-2026-0047)
