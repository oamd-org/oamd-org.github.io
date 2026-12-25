# Circular means of any exponent in the complex ℓₚ plane

**Verified note** · Functional analysis · OAMD-2026-0072 · version 2 · 2026-12-25

Take vectors x and y of two complex numbers, with the ℓₚ norm. Rotate y through a full turn and average the q-th power of the length of x+y. How large or small is this if ‖x‖²+‖y‖² is fixed? For every q>0 we give the largest value if 2≤p<∞ and the smallest if 1≤p≤2. The pair (1,1), (1,−1) is extreme on one side of q=p, and (1,0), (1,0) on the other. The case q=2 was known, and the second pair's cases are known or standard. This is not a discovery.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0072/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Li, Zhao and Li, arXiv:2611.29266v1, Section 11 (Open problems for this work), problem (3), which proposes general exponents as a project; and study OAMD-2026-0034, the case q = 2](https://arxiv.org/abs/2611.29266v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 2, 2026-12-25**

- The PDF of version 1 called itself version 2 in the footer. The number is now right.
- The remark on more coordinates called all other cases open. For even p with q at most p and enough coordinates, the proof in this note already gives the value. The text now says so.
- The credit to Pavlović (1988) now names the remark that extends the theorem to exponents up to 2.
- No theorem, proof or Lean file changed.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0072-v1/research/OAMD-2026-0072)
