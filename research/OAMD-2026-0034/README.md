# The circular von Neumann–Jordan constant of the complex ℓₚ plane

**Verified note** · Functional analysis · OAMD-2026-0034 · version 5 · 2026-12-25

Fix vectors x, y in a complex normed space and average the squared length of x+ζy over all rotations ζ. In a Hilbert space this gives ‖x‖²+‖y‖². The circular von Neumann–Jordan constants are the extreme factors by which it can differ. Li, Zhao and Li asked whether their explicit number Bₚ is exact for pairs of complex numbers with the ℓₚ norm. It is: the largest factor for 2≤p<∞, the smallest for 1≤p≤2. This result is a short consequence of a classical rearrangement theorem.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0034/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Li, Zhao and Li, arXiv:2611.29266v1, Section 11 (Open problems for this work), problem (1), and Remark 7.9](https://arxiv.org/abs/2611.29266v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 5, 2026-12-25**

- The page on the reviews said about the review of the mathematics: “The formal theorem covers the whole result. It asked for no changes.” That was wrong or not exact. It now says: “Lean covers the whole result. The session asked for two changes in version 3.”
- The page on the reviews said about the review of earlier work: “The study was cut down to the one theorem for which it found no earlier proof.” That was wrong or not exact. It now says: “One theorem was left. This session missed that it follows from a known one.”
- The page on AI systems said that the sessions that checked the study had no part in the research. That was not exact: two of them supplied something that is now in the study. The page now says what. It no longer names the model of these sessions itself but refers to the page on the reviews, which does.
- No theorem, proof or Lean statement changed.

**Version 4, 2026-12-25**

- Section 1 defined the constants for every complex normed space and said that 1 lies between them. For the zero space this was false, because it has no quotient at all. The text now excludes this space. Theorem 1 was not affected.
- Section 5 defines a modulus with an exponent q and did not say that q must be positive. The 1988 paper of Pavlović does. The text now says so, and it states the remark on what may have been meant for 0 < q ≤ p ≤ 2.
- The summary and Section 2 now name the range of the result: all finite p ≥ 1.
- The page on the AI systems said that one session prepared this edition. That was true only of the first version. Other AI sessions made the later corrections, and the page now says so.
- No theorem, proof or Lean file changed.

**Version 3, 2026-12-25**

- The study called its theorem a candidate discovery. The main inequality in the proof is a case of a classical theorem on rearrangements that goes back to Lorentz (1953), so the theorem is a short consequence of it. The text now says so, and the study is now called a note.
- Section 9 now says that a later study in this collection, OAMD-2026-0066, gives the constant for p = 1 in every dimension.
- The statement on the AI systems named one model for the checks of all studies. It now names the model for the checks of this study only.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The text called two numbers "the upper bounds known before". Older theorems together give closer bounds, as Section 6 of the study says itself. Sections 1 and 3 now say so too, and Section 1 names the better lower bound for p = 1 in the source.
- Section 5 now says that the modulus it uses was introduced by Davis, Garling and Tomczak-Jaegermann (1984). Pavlović names them in his paper. Our text had left this out.
- A proof step is now explained more precisely. For p between 1 and 2 the text said that every inequality changes direction. Three auxiliary inequalities do not, and the text now names them.
- Some words suggested that a person had checked a calculation by hand. No person did. The one-line description no longer uses a name that it does not explain, and Section 9 now says what this study leaves open, not what is unknown.
- No theorem and no Lean file changed. The argument of the proof is the same.

Earlier versions: [version 4](https://github.com/oamd-org/research/tree/OAMD-2026-0034-v4/research/OAMD-2026-0034), [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0034-v3/research/OAMD-2026-0034), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0034-v2/research/OAMD-2026-0034), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0034-v1/research/OAMD-2026-0034)
