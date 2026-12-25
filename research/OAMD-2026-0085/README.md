# When more than n sets of odd size k force five odd intersections

**Candidate discovery** · Extremal combinatorics · OAMD-2026-0085 · version 4 · 2026-12-25

A town with n people has more than n different clubs, all with k members, where k is odd. J. O'Neill proved that at least three pairs of clubs share an odd number of members. The same paper asks whether there are at least four such pairs for k = 3 and at least five for larger k. If k ≡ 1 (mod 4), five are forced for every n. If k ≡ 3 (mod 4), three can be enough. For k = 3 O'Neill's paper contains an example.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0085/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [J. O'Neill, A short note on supersaturation for oddtown and eventown, Discrete Applied Mathematics 334 (2023) 63-67; Problem 3 on p. 7 of arXiv:2109.09925v2](https://arxiv.org/abs/2109.09925v2).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 4, 2026-12-25**

- The page on the reviews said about the review of earlier work: “It noted that some steps are standard and that a few older papers could not be opened.” That was wrong or not exact. It now says: “It noted that some steps are standard. It did not read a few older papers.”
- The page on AI systems said that the sessions that checked the study had no part in the research. That was not exact: the session that reviewed the mathematics supplied a remark in Section 9, some sentences in Section 8 and some wording elsewhere. The page now says so.
- The page on AI systems called the models of the reviews closely related to the one that prepared the study. That said too little: some of the reviews ran on the same model. The page now refers to the page on the reviews, which names the models.
- Section 7 said that the least values use O'Neill's bound of three odd pairs. Only the least value 3 uses it, and the text now says so.
- No theorem, proof or Lean statement changed.

**Version 3, 2026-12-25**

- The note on version 2 and the page on earlier work said that the condition on n in Theorem C follows from Brown's theorem in about ten lines. That claimed too much. Only the last step of the proof follows, once one knows that there are n + 1 sets and that the three odd pairs are disjoint. Section 8 had this right, and the page on earlier work now says the same.
- The proof of Theorem C uses O'Neill's bound of three odd pairs, which we quote from the source and do not prove. Section 6 said so, but the list of what Lean does not check did not. Section 7 and that list now name it.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- Steps 1 to 3 of the first proof are a special case of a known theorem, the classification by E. H. Brown (1972) of quadratic forms with values modulo 4. An expert gets Theorem A and the condition on n in Theorem C from it in about ten lines each. The text had only called the tools standard. It now names the theorem. The families of Theorem B do not follow from it.
- No theorem, proof or Lean file changed.

Earlier versions: [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0085-v3/research/OAMD-2026-0085), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0085-v2/research/OAMD-2026-0085), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0085-v1/research/OAMD-2026-0085)
