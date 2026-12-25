# The random-order bound for permanents is not the best row-by-row bound

**Candidate discovery** · Matrix inequalities · OAMD-2026-0069 · version 1 · 2026-12-25

The permanent of a nonnegative matrix is hard to compute, so one bounds it by a product of one number per row. In December 2026 T. Nguyen asked whether the numbers from a random-order entropy argument are the smallest possible. No: for rows (1,t,t) with 0 < t ≤ 1/20 an explicit rule gives less. For rows with two nonzero entries no rule gives less. A written proof, not checked by Lean, covers all rows: only rows with at most two nonzero entries, or equal nonzero entries, allow no improvement.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0069/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [T. Nguyen, Random-order entropy bounds for permanents and two conjectures of Gurvits and Samorodnitsky, arXiv:2612.40351v1, Section 11, open problem 5](https://arxiv.org/abs/2612.40351v1).

AI-generated. No human or peer review. Novelty is not established.
