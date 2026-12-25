# How far a growing circle can reach in the ℓ₁-sum of two Hilbert spaces

**Verified note** · Functional analysis · OAMD-2026-0075 · version 4 · 2026-12-25

In a complex normed space, take a circle whose centre has length 1 and let its radius grow from r to t. By what factor can its farthest distance from the origin grow? For the ℓ₁-sum of two nonzero complex Hilbert spaces we give the exact largest factor for all 0 < r < t. It does not depend on the two spaces. So the circular Dunkl–Williams constant of Li, Zhao and Li is the same for all of them, about 2.0998. For three nonzero summands it is larger.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0075/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [A follow-up to the companion study OAMD-2026-0017. The constant is from Li, Zhao and Li, arXiv:2612.38658v1, formula (1)](https://arxiv.org/abs/2612.38658v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 4, 2026-12-25**

- The page on the reviews said about the review of earlier work: “It compared every statement about other papers with those papers and asked for no change in version 1.” That was wrong or not exact. It now says: “It compared all but one statement about other papers with them and asked for no change in version 1.”
- The page on the reviews said about the review of the mathematics: “This session re-derived both theorems and the corollary step by step, checked every identity in exact arithmetic and compared the Lean statements with the text. It found no error.” That was not exact. It checked the polynomial identities in exact arithmetic, and it found no error in the theorems, the proofs or the Lean statements. The page now says so, and it says that this review had missed the faults that versions 2 and 3 corrected.
- The page on the AI systems said that the sessions that checked the study had no part in the research. That was not exact: the one that reviewed the mathematics had proposed some of the wording in Section 6 and on the page on Lean. The page now says so. It also names the session that supplied the argument in Section 7 for all pairs of spaces. For the models of the reviews it now refers to the page on the reviews.
- Section 6 named Theorem 2 for two copies of the complex numbers next to special cases of results of Li, Zhao and Li, and did not say that it is from the companion study OAMD-2026-0017. It now says so.
- No theorem, proof or Lean statement changed.

**Version 3, 2026-12-25**

- The formula at the head of the page did not say in which space u and v lie, and it did not explain M. They are unit vectors of the ℓ₁-sum of two nonzero complex Hilbert spaces. In other spaces the formula can be false.
- Version 2 said only for two copies of the complex numbers that one inequality in the proof also follows from a theorem of Davie, Haagerup and Tonge. The theorem gives this inequality for all pairs of nonzero complex Hilbert spaces. The text now says so and shows how.
- The line under the title of the PDF and a sentence in Section 7 spoke of the exact growth and the exact quotient. The study finds the largest quotient over all unit vectors, and the text now says so.
- Corollary 3 now repeats its conditions: p lies between 0 and 1, and u and v are unit vectors of the spaces in Theorem 1. The equation for p has other real solutions, and for them the formula is wrong.
- Section 1 now defines the constant for nonzero complex spaces only, and Section 8 asks its question for nonzero spaces only.
- The page on earlier work gave the value 2 − r to the complex plane with the maximum norm. It belongs to the space of pairs of complex numbers with that norm.
- The page on Lean now says that Theorem 2 also allows r = 0, that the program prints two numbers of the worked example without testing them, and that Lean does not check the remark on the known theorem in Section 7 and the statements in Section 8.
- The page on the AI systems said that one session prepared this edition. One session wrote the first version, and other sessions suggested or made corrections.
- Apart from these conditions no theorem changed. No proof and no Lean file changed.

**Version 2, 2026-12-25**

- For two copies of the complex numbers, one inequality in the proof also follows from a theorem of Davie, Haagerup and Tonge on 2×2 matrices, as version 5 of the companion study OAMD-2026-0017 says. The text now says so.
- The footer of the PDF of version 1 named another study by mistake. It now has the right number.
- The page on Lean said that "we" compared the formal definitions with the source. AI systems did this, and no human. The page now says so.
- No theorem, proof or Lean file changed.

Earlier versions: [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0075-v3/research/OAMD-2026-0075), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0075-v2/research/OAMD-2026-0075), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0075-v1/research/OAMD-2026-0075)
