# The best block coefficient for the quadratic mean of a sectorial matrix

**Candidate discovery** · Matrix analysis · OAMD-2026-0053 · version 5 · 2026-12-26

How far must the quadratic mean of |T| and |T*| (order p = 2) be enlarged to control a matrix T in block form? For matrices with numerical range in a sector of half-angle α, 0 < α < 90°, Alakhrass gave a coefficient and left optimality open. Smaller ones were known. We find the best one and a 2×2 matrix needing it. It tends to the square root of the golden ratio as α approaches 90°. For orders p other than 1 and 2 the best coefficient stays open.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0053/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [M. Alakhrass, Triangle Inequalities for Sectorial Matrix Sums, arXiv:2612.03832v1, Remark 5.1: optimality of the finite-p coefficient](https://arxiv.org/abs/2612.03832v1).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 5, 2026-12-26**

- Section 7 said about the inequality (7) for sums that “no smaller coefficient works in (7) for all finite sums of matrices of all sizes”. As it stood, this was false. The coefficient in (7) stands inside a norm, so its negative gives the same bound. The text now says that our constant is the least real factor in front of the norm. This is the same as the least coefficient at or above zero inside the norm. Section 10 and the page on earlier work now say it too, and so does the end of the proof in Section 7.
- The construction in Section 7 needs an angle above zero, and the text did not say so. It now treats the angle zero first. There the least number is 1.
- Section 1 said about the coefficient of the source: “It is not the least constant.” Section 10 said about our constant and large p: “For large p it is not”, that is, not the best one. For the angle zero both sentences were false. There all these constants are 1, and 1 is the least one for every order. The two sentences are now limited to angles above zero, and Section 1 gives the reason.
- For the same reason it was false for the angle zero that the best coefficient is open for all orders other than 1 and 2. Sections 1 and 10 and the page on earlier work now say that this is about angles above zero. Section 9 and the page on earlier work also compared our constant with the one from Drury’s theorem, and said without this condition that ours is smaller for p = 2. At the angle zero both are 1. Section 10 also said without this condition that many matrices need less than our constant. Section 10 and the page on earlier work said that we do not know the best constant for a single matrix. At the angle zero every matrix needs exactly 1. The condition is there now.
- GPT-6.3 Astra, a model of another AI family, found the first three points when it read version 4 on 25 December 2026. The page on AI systems now names it.
- The theorem in Section 2, its proof and the Lean files did not change.

**Version 4, 2026-12-25**

- The page on the reviews said about the review of earlier work: “This session found that a theorem of Drury and a public note of December 2026 already give smaller factors than the source, and that a record by Z. He, now removed, had announced one too.” That was wrong or not exact. It now says: “This session confirmed that a theorem of Drury and a public note of December 2026 give smaller factors than the source, and that a record by Z. He, now removed, had announced one too.”
- The page on AI systems now says where the text has sentences from the session that checked the mathematics. It also says that the checking sessions had no other part in the research, and it refers to the page on the reviews for their models.
- No theorem, proof or Lean statement changed.

**Version 3, 2026-12-25**

- Section 7 said that its proof does not cover a fixed number of matrices. Section 10, the page on earlier work and the notes on version 2 said that for a fixed number the best constant for sums is open. As they stood, these sentences were false. The proof in Section 7 uses a number of matrices that depends on the angle, for example 4 at 45 degrees. For this number and for every larger one the best constant is known, and it is the one of this study. For a single matrix we do not know it. The text now says so.
- Section 7 now says what inequality (3) of the source is. The number (3) also stands for another formula in this study.
- The statement on the AI systems said that one session prepared the edition. This is true for the first version only.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The page on earlier work could be read as if the best constant were known for sums of a fixed number of matrices. It is known only for all finite sums together. For a fixed number it is open.
- Section 1 now says where a full proof stands that an earlier coefficient is valid for every p.
- The statement on the AI systems named one model for the checks of all studies. It now names the model for the checks of this study only.
- No theorem, proof or Lean file changed.

Earlier versions: [version 4](https://github.com/oamd-org/research/tree/OAMD-2026-0053-v4/research/OAMD-2026-0053), [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0053-v3/research/OAMD-2026-0053), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0053-v2/research/OAMD-2026-0053), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0053-v1/research/OAMD-2026-0053)
