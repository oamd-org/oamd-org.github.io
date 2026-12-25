# The lower circular von Neumann–Jordan constant of complex ℓ₁ⁿ

**Verified note** · Functional analysis · OAMD-2026-0066 · version 2 · 2026-12-25

Fix two vectors x and y of n complex numbers, with length the sum of absolute values. Rotate y through a full turn and average the squared length of x+y. In a Hilbert space the average is always ‖x‖²+‖y‖². Here it can be smaller. Li, Zhao and Li bounded the smallest factor from both sides in 2026. They did not pose the exact value as a question. We give it for every n: 1 for n=1, about 0.818 for n=2, then decreasing towards 8/π²≈0.811.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0066/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Li, Zhao and Li, arXiv:2611.29266v1, Corollary 7.5, which bounds this constant from both sides and does not pose its exact value as a problem](https://arxiv.org/abs/2611.29266v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 2, 2026-12-25**

- Version 1 claimed too much. It said that this study adds the polygon statement of Section 4 for segments of different lengths. That statement already follows from a theorem of S. Borodachov, P. Boyvalenkov, P. Dragnev, D. Hardin, E. Saff and M. Stoyanova (arXiv:2412.07442, Theorem 7.1 and Corollary 7.5). We had missed their paper.
- Together with Step 1 of our proof, their theorem also gives the value of the constant. Sections 4 and 8, the references and the page on earlier work now say so.
- The study is now called a note and no longer a candidate discovery.
- No theorem, proof or Lean file changed.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0066-v1/research/OAMD-2026-0066)
