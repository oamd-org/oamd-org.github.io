# The set-tuple inequality of O'Neill and Verstraëte is not tight beyond t = 2

**Candidate discovery** · Extremal combinatorics · OAMD-2026-0071 · version 3 · 2026-12-25

In 1965 Bollobás proved an inequality for pairs of sets that is now a standard tool. O'Neill and Verstraëte generalised it from pairs to tuples in 2021, with a parameter t. For t = 2 their bound 1 is reached. They asked whether it is always tight. It is not. For every t ≥ 3 the sum is at most 1/2, and it tends to 0 when the number of indices grows. The six permutations of 1, 2, 3 give exactly 1/2 for t = 3. The proof is short.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0071/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [J. O'Neill and J. Verstraëte, A generalization of the Bollobás set pairs inequality, Electronic Journal of Combinatorics 28(3) (2021), P3.8, first concluding remark (Section 4)](https://doi.org/10.37236/9627).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 3, 2026-12-25**

- Theorem B says which examples reach the value 1/2. Its statement did not repeat the condition t ≥ 3. Without that condition it is false: for t = 2 other examples also reach 1/2. The condition is now in the theorem and wherever it is repeated. The proof always used it, and the Lean statement always had it.
- Section 3 now says that the sequences in its last examples have t distinct indices.
- No proof, number or Lean file changed.

**Version 2, 2026-12-25**

- The subtitle and the one-line description said that six permutations reach the bound 1/2, without saying for which t. This holds for t = 3 only. For larger t the sum is at most 4/11. Both now say so.
- No theorem, proof or Lean file changed.

Earlier versions: [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0071-v2/research/OAMD-2026-0071), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0071-v1/research/OAMD-2026-0071)
