# The exact variance factor for tangent copies of a reversible Markov chain

**Verified note** · Probability theory · OAMD-2026-0064 · version 2 · 2026-12-25

Replace each of n terms of a stationary Markov chain by a fresh draw given the previous state. How much smaller can the variance of the sum become? For stationary processes with a known past the best factor is 1+√(1−1/n). For reversible chains, a common kind in simulation, we find the exact factor for every n. It is smaller, and a chain with two states reaches it. It is 4/3 for two terms and grows towards 2. The proof combines the spectral theorem with a one-variable maximum.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0064/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Bou-Rabee and de la Peña, Decoupling for Markov chains, arXiv:2512.19351v1 (2025), Theorem 3.1: the factor 2 for every number of terms; the reversible case was left open in Section 11 of OAMD-2026-0011](https://arxiv.org/abs/2512.19351v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 2, 2026-12-25**

- The first comment in the Lean file Audit.lean said that its statements use no definition of this study except in the last section. The first two theorems do use them. The comment now says so. No Lean statement and no Lean proof changed.
- The equation for the number x₃ in Section 9 is stated in the text only and is not checked by Lean. The two lists of what Lean does not check left this out, and now name it.
- No theorem and no proof changed.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0064-v1/research/OAMD-2026-0064)
