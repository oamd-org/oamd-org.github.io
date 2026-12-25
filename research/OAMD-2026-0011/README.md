# The sharp variance factor for tangent copies of a stationary process

**Verified note** · Probability theory · OAMD-2026-0011 · version 4 · 2026-12-25

Replace each of n consecutive terms of a stationary process by a fresh draw from its conditional distribution given the whole past. How much smaller can the variance of the sum become? A recent theorem gives the factor 2 for all dependent sequences. For stationary processes the best factor is 1+√(1−1/n), already over finite Markov chains, and for n>1 equality needs both variances to be zero. We also treat finite linear memory. The constants follow from known results on prediction and polynomials. We found no earlier link to tangent copies.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0011/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [De la Peña, Yao, Alemayehu and de la Peña, Electronic Communications in Probability 31 (2026), 1–11, Theorem 3.3 and Remark 3.5: the factor 2 is sharp for general sequences](https://arxiv.org/abs/2512.19063v2).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 4, 2026-12-25**

- The text said that the example of the source is not stationary because its two terms have different innovation variances. The two terms are equal. What is not stationary is the terms together with the information about them, because nothing is known at the start. The text now says this.
- Section 1 used this example a second time without naming its source. It now does.
- No theorem, proof or Lean file changed.

**Version 3, 2026-12-25**

- The study called its results a candidate discovery. The constant for the full past follows from classical prediction theory. The constant for finite memory follows from a formula of Bénéteau, Manolaki and Seco (2021) on polynomial approximation, which we had missed. The text now says so, and the study is now called a note.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The one-line description could be read as a statement about the sum of the variances of the tangent copies. In that reading it is false. It now says that the bound is about the variance of their sum, as in the theorem.
- The page on earlier work said that we had read only the abstract of a preprint of December 2026 on decoupling. We have since read its first pages and searched its full text, and the page says what we found.
- No theorem, proof or Lean file changed.

Earlier versions: [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0011-v3/research/OAMD-2026-0011), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0011-v2/research/OAMD-2026-0011), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0011-v1/research/OAMD-2026-0011)
