# The circular von Neumann–Jordan constant of the complex ℓₚ plane

**Candidate discovery** · Functional analysis · OAMD-2026-0034 · version 2 · 2026-12-25

Fix two vectors x and y in a complex normed space, rotate y through a full turn and average the squared length of x+y. In a Hilbert space the average is always ‖x‖²+‖y‖². The circular von Neumann–Jordan constants are the largest and smallest factors by which it can differ. Li, Zhao and Li asked whether their explicit number Bₚ is exact for pairs of complex numbers with the ℓₚ norm. It is: the largest factor for 2≤p<∞, the smallest for 1≤p≤2.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0034/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Li, Zhao and Li, arXiv:2611.29266v1, Section 11 (Open problems for this work), problem (1), and Remark 7.9](https://arxiv.org/abs/2611.29266v1).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 2, 2026-12-25**

- The text called two numbers "the upper bounds known before". Older theorems together give closer bounds, as Section 6 of the study says itself. Sections 1 and 3 now say so too, and Section 1 names the better lower bound for p = 1 in the source.
- Section 5 now says that the modulus it uses was introduced by Davis, Garling and Tomczak-Jaegermann (1984). Pavlović names them in his paper. Our text had left this out.
- A proof step is now explained more precisely. For p between 1 and 2 the text said that every inequality changes direction. Three auxiliary inequalities do not, and the text now names them.
- Some words suggested that a person had checked a calculation by hand. No person did. The one-line description no longer uses a name that it does not explain, and Section 9 now says what this study leaves open, not what is unknown.
- No theorem and no Lean file changed. The argument of the proof is the same.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0034-v1/research/OAMD-2026-0034)
