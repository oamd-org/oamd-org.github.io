# The best constant in an integral stability test with several delays

**Candidate discovery** · Delay differential equations · OAMD-2026-0050 · version 5 · 2026-12-26

For equations with n delayed terms, add up the strength each term gathers during its delay. A 2026 review asked whether solutions must decay when this total stays below 1, and for the best constant. For nonnegative bounded coefficients that do not fade out, and bounded delays, the answer is yes for n=1 and no for n≥2. The best constants for n=1,2,3 are 3/2, about 0.7483 and about 0.4845; for n≥4 it is 1/(n−1). Lean checks n≥4 for normalised equations.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0050/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Berezansky, Braverman and Domoshnitsky, arXiv:2601.03454v1, Section 6, second open problem (page 21)](https://arxiv.org/abs/2601.03454v1).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 5, 2026-12-26**

- GPT-6.3 Astra, an AI model of another company than the one that prepared this study, read version 4 on 25 December 2026 and found the faults listed here. No theorem and no Lean file changed.
- The last step of Section 8, from cycles with jumps to continuous coefficients and delays, was not proved as printed. Version 4 inserted short pauses into the cycle and said: "The equations differ only on a set of times of length O(ε)". For two and three terms this is false: the pauses shift the last phase, in which the look-back point moves with the time, so there the equations differ at times whose total length does not tend to zero. The statement that Q grows only a little also lacked a reason. The new text keeps the length of the cycle, changes the equation only in short intervals before each jump, and gives a complete proof with explicit bounds.
- Below Proposition 3, version 4 said: "In words: if x was at most 1 for a long time and then crosses zero, it falls below zero by at most (n-1)M+m(M)." This was false: it left out the error term of the proposition, which only tends to zero. The new sentence includes it.
- Section 5 said of the change of time that Q "does not change". This was false in general: Q can change at single moments of the new time, those that come from times at which all coefficients are zero. The text now defines the new coefficients and delays at every moment and shows that a bound on Q that holds from some time on is kept.
- Section 7 said that x is nonincreasing "from s+2D+W on". This was false: it holds only up to the time t of the claim. The proof uses it only up to t.
- Section 9 described a known test with the constant 1+1/e without saying that its quotients need a positive sum of the coefficients. It now says so.
- Section 10 said that a solution "may have any measurable history" before its starting time in the stability statement. This was misleading: the history must also be bounded by B. The text now lists what the Lean statement asks for, and theorem_mapping.md does so too.
- Section 11 said: "We do not know the best constant when the delays are also bounded by a given number." This was misleading. Such a bound alone does not change the constant, because time can be sped up. Together with a condition on the size of the coefficients, for example that their sum is 1, it can matter. The text does not determine the best constant for that case and now says so.
- AI_DISCLOSURE.md now names the contributions of GPT-6.3 Astra, and novelty_assessment.md says that we also read the statement of Theorem 1 in arXiv:0806.3234.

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

Earlier versions: [version 4](https://github.com/oamd-org/research/tree/OAMD-2026-0050-v4/research/OAMD-2026-0050), [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0050-v3/research/OAMD-2026-0050), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0050-v2/research/OAMD-2026-0050), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0050-v1/research/OAMD-2026-0050)
