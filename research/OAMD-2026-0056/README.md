# Sharp constants for an operator Wielandt inequality, with a golden-ratio threshold

**Candidate discovery** · Matrix inequalities · OAMD-2026-0056 · version 2 · 2026-12-25

For a positive matrix with spectrum in [m, M], Lin (2013) conjectured a norm form of Wielandt's inequality with constant ((M−m)/(M+m))². The trureturing project refuted it with an example where M/m = 325. For isometries X, Y with orthogonal ranges and unital 2-positive maps we find the best constant for every ratio M/m. Lin's constant is right exactly when (M+m)/(2√(Mm)) is at most the golden ratio. For the real part the limit is 2. For partial isometries, the original wording, no constant depending only on m and M works.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0056/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [M. Lin, On an operator Kantorovich inequality for positive linear maps, J. Math. Anal. Appl. 402 (2013), arXiv:1212.5690v1, Conjecture 3.4 and Proposition 3.5](https://arxiv.org/abs/1212.5690v1).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 2, 2026-12-25**

- The section on limits said that we do not study how the constants change when the sizes are prescribed. The examples of the study already show that they do not change, apart from the case in which the product is a number. The section now says this, with the reason.
- The short texts left out the condition that the two isometries have orthogonal ranges. It is in Theorem 1, and the short texts now have it too.
- The statement on the AI systems named one model for the checks of all studies. It now names the model for the checks of this study only, and it says that a review session supplied the remark on sizes.
- No theorem, proof or Lean file changed.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0056-v1/research/OAMD-2026-0056)
