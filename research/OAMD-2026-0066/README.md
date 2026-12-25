# The lower circular von Neumann–Jordan constant of complex ℓ₁ⁿ

**Verified note** · Functional analysis · OAMD-2026-0066 · version 5 · 2026-12-25

Fix two vectors x and y of n complex numbers, with length the sum of absolute values. Rotate y through a full turn and average the squared length of x+y. In a Hilbert space the average is always ‖x‖²+‖y‖². Here it can be smaller. Li, Zhao and Li bounded the smallest factor from both sides in 2026. They did not pose the exact value as a question. We give it for every n: 1 for n=1, about 0.818 for n=2, then decreasing towards 8/π²≈0.811.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0066/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Li, Zhao and Li, arXiv:2611.29266v1, Corollary 7.5, which bounds this constant from both sides and does not pose its exact value as a problem](https://arxiv.org/abs/2611.29266v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 5, 2026-12-25**

- The page on the reviews said about the review of the mathematics: “It found no error in the mathematics.” That was wrong or not exact. It now says: “It found one gap in (b), now closed.”
- The page on the reviews said about the review of the mathematics: “For version 3 it confirmed the sentence on the equality conditions and the remark that the theorem of 2024 holds in every dimension.” That was wrong or not exact. It now says: “For version 3 it confirmed the sentences on the equality conditions and on Linhart's conjecture in every dimension.”
- The page on the reviews said about the review of earlier work: “This session found that J. Linhart proved the polygon statement behind the result for equal segments in 1988.” That was wrong or not exact. It now says: “This session found that J. Linhart proved the polygon step for two or three equal segments in 1988.”
- The page on the reviews said about the review of earlier work: “After version 1 was public it found that a 2024 theorem of S. Borodachov and five co-authors also covers unequal segments.” That was wrong or not exact. It now says: “Later another reviewer found that a 2024 theorem of S. Borodachov and five co-authors also covers unequal segments.”
- The page on AI systems called the models of the reviews closely related to the one that prepared the study. That said too little: some of the reviews ran on the same model. The page now refers to the page on the reviews, which names the models.
- The text on the conjecture of Linhart now uses the name instead of pronouns.
- The page on AI systems said that the sessions that checked the study had no part in the research. That was not exact: two of them supplied passages of the first version. The page now names these passages.
- Section 1 defined the constants for every complex normed space and said that 1 lies between them. For the zero space this was false, because it has no quotient at all. The text now excludes this space. The theorem was not affected.
- No theorem, proof or Lean statement changed.

**Version 4, 2026-12-25**

- Section 1 said that our earlier study OAMD-2026-0034 named the case of three or more coordinates among its limits. Its present version refers to this study for that case, and the text now says so.
- The page on earlier work credited the extremal pair to H. Li, Y. Zhao and Y. Li for two coordinates only. It now says, as Section 8 does, that the same pair is in their paper for every number of coordinates, where it attains the upper constant for the maximum norm.
- Section 7 said that the main statement in Lean contains the fact that the pair in the theorem attains the value. That statement says only that some pair does. The stronger fact was already a step of the Lean proof. The audit file now states it on its own, and Section 7 names both statements.
- Section 2 called the link with the maximum norm only a comparison of two formulas. There is a reason for it: one pair attains both values. Section 2 now says how.
- The page on the AI systems now says that one session prepared the first version only.
- No theorem and no proof changed. In Lean only the audit file has one more statement.

**Version 3, 2026-12-25**

- The study listed the pairs that attain the constant as its own addition. A large part of that description, the angles and the equal weights, already follows from the conditions for equality in a theorem that S. Borodachov and five co-authors published in 2024. The text and the page on earlier work now say so.
- The text now says that the same theorem settles Linhart's conjecture in every dimension, not only in the plane, and names our later study OAMD-2026-0084.
- The page on earlier work said that our study OAMD-2026-0034 names the case of three or more coordinates as unknown. Its present version refers to this study instead.
- The pair of vectors that attains the constant is already in a proof of the paper by Li, Zhao and Li, for every number of coordinates and the maximum norm. The credit was missing for more than two coordinates.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- Version 1 claimed too much. It said that this study adds the polygon statement of Section 4 for segments of different lengths. That statement already follows from a theorem of S. Borodachov, P. Boyvalenkov, P. Dragnev, D. Hardin, E. Saff and M. Stoyanova (arXiv:2412.07442, Theorem 7.1 and Corollary 7.5). We had missed their paper.
- Together with Step 1 of our proof, their theorem also gives the value of the constant. Sections 4 and 8, the references and the page on earlier work now say so.
- The study is now called a note and no longer a candidate discovery.
- No theorem, proof or Lean file changed.

Earlier versions: [version 4](https://github.com/oamd-org/research/tree/OAMD-2026-0066-v4/research/OAMD-2026-0066), [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0066-v3/research/OAMD-2026-0066), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0066-v2/research/OAMD-2026-0066), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0066-v1/research/OAMD-2026-0066)
