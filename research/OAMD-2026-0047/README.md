# Cycles and short paths minimise the variance of the random resolving time

**Verified note** · Graph theory · OAMD-2026-0047 · version 4 · 2026-12-25

Draw random vertices of a connected graph until the distances to them tell all vertices apart. Geneson, Lu and Worley asked which graphs of each order minimise and maximise the variance of the number of draws. We settle the minimum for every order n ≥ 4: the path for n = 4, 6, 8, 10, and the cycle otherwise. The same holds when edges must be told apart. The proofs combine known facts. The mixed version stays open. The asymptotic maximum was found earlier by Blake Stone.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0047/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Geneson, Lu and Worley, Probabilistic metric dimension of graphs, arXiv:2612.35538v1, Question 8.6 (page 30)](https://arxiv.org/abs/2612.35538v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 4, 2026-12-25**

- The page on the reviews said about the review of the mathematics: “This session re-derived every step, tested the theorems on all connected graphs with up to 7 vertices with its own programs and restated two of them in Lean.” That was wrong or not exact. It now says: “This session re-derived the theorems, tested them on all connected graphs with up to 7 vertices with its own programs and restated two of them in Lean.”
- The page on the reviews said about the review of earlier work: “It also found that two steps of our proofs were known. The study credits all of this.” That was wrong or not exact. It now says: “It found two known steps in our proofs and missed a third, found by another session.”
- The page on AI systems called the models of the reviews closely related to the one that prepared the study. That said too little: some of the reviews ran on the same model. The page now refers to the page on the reviews, which names the models.
- The page on AI systems did not name what the session that reviewed the mathematics had supplied: the value for the graph G_9 in Section 10 and a correction in the proof of Theorem 3. It does now. It also says which passages the reviews worded.
- No theorem, proof or Lean statement changed.

**Version 3, 2026-12-25**

- The summary said that the main step for even orders follows from a counting argument that Garijo, González and Márquez published in 2013. This was misleading. They published a covering and used it to bound the number of vertices. The short count of pairs that follows is added here. The summary, Section 2 and the page on earlier work now say so.
- Section 2 gave a formula that stays below the claimed number of pairs for 11 vertices. The claim is right, because the number of pairs is an integer. The text now says this.
- The list of what Lean does not check left out the shorter proof in Section 6 and one bound in Section 9. The text also said that the audit file states all results again. It states Theorems 1, 2 and 3 and a consequence of Proposition 6.
- The headline formula did not say that the graphs are connected. It does now. The theorems always had this condition.
- The last sentence of Section 9 said that in the edge version a vertex of degree three spoils many more pairs. This is false in general: in the star with three leaves, three pairs are bad in both versions. The sentence now names the fact that the proof uses.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- Version 1 claimed too much. It called the statement that many pairs of vertices fail to resolve the graph its main step. For 11 or more vertices this follows in a few lines from an argument that D. Garijo, A. González and A. Márquez published in 2013, in a paper that this study already cited for something else. The same argument is enough for the answer in the vertex version for every even order from 6 on.
- Section 6 now gives this shorter proof, in writing only. The summary, Sections 2, 8 and 12 and the page on earlier work say what is known.
- The study is now called a note and no longer a candidate discovery. We still found no earlier statement of the answer itself.
- Section 10 said that the edge version first has other graphs with the largest variance for five vertices. This happens already for four vertices. The text now says so.
- Section 10 now says how the two bounds on the random time give the variance bound. A reader who inserts them in the usual formula gets too little.
- No theorem and no Lean file changed. The longer proof is still there.

Earlier versions: [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0047-v3/research/OAMD-2026-0047), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0047-v2/research/OAMD-2026-0047), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0047-v1/research/OAMD-2026-0047)
