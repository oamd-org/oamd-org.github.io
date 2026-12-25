# The best constant in an integral stability test with several delays

**Candidate discovery** · Delay differential equations · OAMD-2026-0050 · version 4 · 2026-12-25

For equations with n delayed terms, add up the strength each term gathers during its delay. A 2026 review asked whether solutions must decay when this total stays below 1, and for the best constant. For nonnegative bounded coefficients that do not fade out, and bounded delays, the answer is yes for n=1 and no for n≥2. The best constants for n=1,2,3 are 3/2, about 0.7483 and about 0.4845; for n≥4 it is 1/(n−1). Lean checks n≥4 for normalised equations.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0050/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Berezansky, Braverman and Domoshnitsky, arXiv:2601.03454v1, Section 6, second open problem (page 21)](https://arxiv.org/abs/2601.03454v1).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 4, 2026-12-25**

- The last check in lean/Audit.lean, that the class of equations is not empty, left out that the coefficients and the delays are measurable. It now states this too. The theorem behind it, class_nonempty, always had it.
- Section 9 said that we had not opened the paper of Malygina of 2023. We have now read it in the Russian original. Its theorem holds for several terms too, but it measures the sum of all coefficients over the longest delay, so it does not answer the question.
- Section 9 now credits a paper of Malygina and Chudinov of 2023. It decides by one test equation whether a whole family of equations with several delays is stable.
- We could not open a paper of Berezansky and Braverman of 2011 whose abstract announces open problems on related constants. The text now says so.
- The statement on the AI systems now says that later versions contain corrections by other sessions.
- No theorem and no proof changed.

**Version 3, 2026-12-25**

- The definition of the decay in Section 1 now says that solutions start at a time zero or later. The conditions of Theorem 1 only speak about these times, and without these words the first part of the theorem would not be true.
- Section 5 now says what happens at the times at which all coefficients are zero.
- The argument of the proof is the same, and no Lean file changed.

**Version 2, 2026-12-25**

- A remark in Section 8 said that the coefficients jump in the example on the border. For an equation with one term it is the delay that jumps. The remark now covers both cases.
- A proof step is now explained more precisely. Section 6 used a formula for a solution without saying why it holds.
- No theorem and no Lean file changed. The argument of the proof is the same.

Earlier versions: [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0050-v3/research/OAMD-2026-0050), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0050-v2/research/OAMD-2026-0050), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0050-v1/research/OAMD-2026-0050)
