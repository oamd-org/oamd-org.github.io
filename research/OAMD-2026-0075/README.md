# How far a growing circle can reach in the ℓ₁-sum of two Hilbert spaces

**Verified note** · Functional analysis · OAMD-2026-0075 · version 2 · 2026-12-25

In a complex normed space, take a circle whose centre has length 1 and let its radius grow from r to t. By what factor can its farthest distance from the origin grow? For the ℓ₁-sum of two nonzero complex Hilbert spaces we give the exact largest factor for all 0 < r < t. It does not depend on the two spaces. So the circular Dunkl–Williams constant of Li, Zhao and Li is the same for all of them, about 2.0998. For three nonzero summands it is larger.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0075/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [A follow-up to the companion study OAMD-2026-0017. The constant is from Li, Zhao and Li, arXiv:2612.38658v1, formula (1)](https://arxiv.org/abs/2612.38658v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 2, 2026-12-25**

- For two copies of the complex numbers, one inequality in the proof also follows from a theorem of Davie, Haagerup and Tonge on 2×2 matrices, as version 5 of the companion study OAMD-2026-0017 says. The text now says so.
- The footer of the PDF of version 1 named another study by mistake. It now has the right number.
- The page on Lean said that "we" compared the formal definitions with the source. AI systems did this, and no human. The page now says so.
- No theorem, proof or Lean file changed.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0075-v1/research/OAMD-2026-0075)
