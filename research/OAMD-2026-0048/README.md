# When is the Maclaurin inequality on the faces of a simplex an equality?

**Verified note** · Extremal combinatorics · OAMD-2026-0048 · version 5 · 2026-12-25

Put nonnegative numbers on all faces of one dimension of a simplex. In December 2026 Snellman proved a sharp bound for a sum of products of these numbers, a step that Sós and Straus had called easy in 1982. Equal numbers reach the bound. The paper shows that no others do when the faces are corners, and leaves the other dimensions open. We show that no others do in any dimension, and add a term that measures part of the loss. The proof is short and follows the paper's induction. The result can also be deduced from published entropy inequalities.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0048/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [J. Snellman, A Maclaurin inequality on the faces of a simplex, arXiv:2612.38604v1, Remark 7 (a remark on the equality cases of Theorem 1, not stated as a problem)](https://arxiv.org/abs/2612.38604v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 5, 2026-12-25**

- The page on the reviews said about the sessions that examined the study: “None of them wrote it.” That was wrong or not exact. It now says: “None of them wrote it, with two exceptions: the session that proved the claims without seeing our proof found the stronger loss term in Section 10, and the session that reviewed earlier work found the route through entropy inequalities and wrote the passage about it at the end of Section 5.”
- The page on AI systems said that the sessions that checked the study had no part in the research. That was not exact: two of them supplied arguments that are now in the study. The page now says so, and it refers to the page on the reviews for the models.
- That page had also named only a part of what these sessions wrote. It now says that the session that reviewed earlier work wrote the passage at the end of Section 5 and worded several remarks on earlier work, and that the session that reviewed the mathematics wrote two sentences in Section 8 on what the test program covers. It also says that the later session that wrote the words on the stronger loss term is not one of the three on the page on the reviews.
- No theorem, proof or Lean statement changed.

**Version 4, 2026-12-25**

- Section 6 could be read as if equality in the bound on the shadow held for every family whose number of sets is binomial(r, k) times the k-th power of an integer. That is false: four pairs that all contain one fixed vertex are a counterexample. The source reports only that equality occurred exactly at these sizes. The text now says so and gives the counterexample. Theorem C was always right.
- The introduction called the case of product weights a classical inequality of Maclaurin without its conditions. The numbers must not be negative, and the inequality is about their (k-1)-th powers. Both are now stated.
- We said that we wrote our own Lean proof, but not that the definitions of the two sums have the same names and the same form as in the files of the source. The text now says so.
- The text said that a program computes the table in Section 3 with exact fractions. The two bounds in that table are rounded floating-point numbers, and the text now says so.
- The page on the AI systems now says that its account is of the first version, and that other AI sessions made the later corrections.
- No theorem and no Lean file changed.

**Version 3, 2026-12-25**

- The page on the use of AI said that we had no report of a blind check of Theorem C. There was one: the session that did not see our proofs confirmed Theorem C as well.
- The text did not say that Hölder's inequality, which the source uses, gives a slightly stronger loss term than our step with Bernoulli's inequality. Section 10 now states it, with a written proof only.
- The source leaves the equality cases open in a numbered remark, Remark 7. We called it an unlabelled remark, which was unclear.
- The statement on the AI systems named one model for the checks of all studies. It now names the model for the checks of this study only.
- No theorem and no Lean file changed.

**Version 2, 2026-12-25**

- The text called the equality cases "new" for faces larger than single corners, although this study claims no discovery and the result also follows from published inequalities. It now says only what this study adds.
- No theorem, proof or Lean file changed.

Earlier versions: [version 4](https://github.com/oamd-org/research/tree/OAMD-2026-0048-v4/research/OAMD-2026-0048), [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0048-v3/research/OAMD-2026-0048), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0048-v2/research/OAMD-2026-0048), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0048-v1/research/OAMD-2026-0048)
