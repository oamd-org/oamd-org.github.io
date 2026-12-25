# Sharp constants for an operator Wielandt inequality, with a golden-ratio threshold

**Candidate discovery** · Matrix inequalities · OAMD-2026-0056 · version 4 · 2026-12-25

For a positive matrix with spectrum in [m, M], Lin (2013) conjectured a norm form of Wielandt's inequality with constant ((M−m)/(M+m))². The trureturing project refuted it with an example where M/m = 325. For isometries X, Y with orthogonal ranges and unital 2-positive maps we find the best constant for every ratio M/m. Lin's constant is right exactly when (M+m)/(2√(Mm)) is at most the golden ratio. For the real part the limit is 2. For partial isometries, the original wording, no constant depending only on m and M works.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0056/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [M. Lin, On an operator Kantorovich inequality for positive linear maps, J. Math. Anal. Appl. 402 (2013), arXiv:1212.5690v1, Conjecture 3.4 and Proposition 3.5](https://arxiv.org/abs/1212.5690v1).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 4, 2026-12-25**

- The page on the reviews said about the review of the mathematics: “This session re-derived every step, checked the identities by computer algebra and restated the main results in Lean.” That was wrong or not exact. It now says: “This session re-derived every step, checked the identities by computer algebra and restated some results in Lean.”
- The page on the reviews said about the review of the mathematics: “It asked for small corrections of the text, mainly to list more completely what Lean does not check.” That was wrong or not exact. It now says: “It asked for five small corrections, among them a fuller list of what Lean does not check.” The next sentence was: “They are made; the theorems are not affected.” It is now: “Four are made. The fifth was not needed, because the session that did the research was reported to have confirmed its account of how the constants were found. The theorems are not affected.”
- The page on the reviews said about the independent proof: “This session was given only the claims and proved all three again in its own way, with different extremal examples.” That was wrong or not exact. It now says: “This session was given only the claims and proved all three again in its own way, in part with other examples.”
- The page on AI systems now says that all later versions contain corrections, not only those that it named.
- The page on AI systems said that the sessions that checked the study had no part in the research. That was not exact: some of them supplied words or ideas that are now in the study. The page now names what came from the review of the mathematics and from the review of earlier work. It also says that the report on the independent proof has an example of its own with a map that is not unital. For the models of these sessions the page now refers to the page on the reviews.
- Section 9 names papers that also treat powers of the two factors of Γ. It left out the paper of Fu and Yang, and it now names it.
- No theorem, proof or Lean statement changed.

**Version 3, 2026-12-25**

- Section 8 said that the bound of Gumus is stronger than a bound on the page of the trureturing project. This is true only when both are stated in terms of M/m alone. For data in which the condition number is small, the bound on that page is the smaller one. The text now says this.
- Section 8 said that Fu and He proved a weaker constant. According to its review in zbMATH, the paper of Gumus points out a gap in their paper. We have read neither paper, and the text now says only that the constant was published.
- The list of formal statements said that the audit file states all of Theorem 2 again. It leaves out that the upper bound for the real part is attained. That part is proved in the main Lean file only.
- The lists of what is not checked by Lean left out the remark on prescribed sizes. It is now in both.
- Section 2 said that two pairs of expressions differ by a square. They differ by a square times a positive factor.
- Two more papers that we could not read are now named.
- In the entry for version 2, the case in which the product is a number means the case in which it is a multiple of the identity.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The section on limits said that we do not study how the constants change when the sizes are prescribed. The examples of the study already show that they do not change, apart from the case in which the product is a number. The section now says this, with the reason.
- The short texts left out the condition that the two isometries have orthogonal ranges. It is in Theorem 1, and the short texts now have it too.
- The statement on the AI systems named one model for the checks of all studies. It now names the model for the checks of this study only, and it says that a review session supplied the remark on sizes.
- No theorem, proof or Lean file changed.

Earlier versions: [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0056-v3/research/OAMD-2026-0056), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0056-v2/research/OAMD-2026-0056), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0056-v1/research/OAMD-2026-0056)
