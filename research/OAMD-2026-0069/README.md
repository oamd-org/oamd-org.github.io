# The random-order bound for permanents is not the best row-by-row bound

**Verified note** · Matrix inequalities · OAMD-2026-0069 · version 4 · 2026-12-25

The permanent of a nonnegative matrix is hard to compute, so one bounds it by a product of one number per row. In December 2026 T. Nguyen asked whether the numbers from a random-order entropy argument are the smallest possible. No: for rows (1,t,t) with 0 < t ≤ 1/20 an explicit rule gives less. This part follows quickly from a theorem of MacMahon. A written proof, not checked by Lean, covers all rows: only rows with at most two nonzero entries, or equal nonzero entries, allow no improvement.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0069/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [T. Nguyen, Random-order entropy bounds for permanents and two conjectures of Gurvits and Samorodnitsky, arXiv:2612.40351v1, Section 11, open problem 5](https://arxiv.org/abs/2612.40351v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 4, 2026-12-25**

- The page on the reviews said about the review of the mathematics: “It asked us to say more exactly what Lean covers: Lean proves Theorems 1 and 2, and nothing about rows of a general form. Theorem 3 has a written proof only.” That was wrong or not exact. It now says: “It asked us to say more exactly what Lean covers: for example, Theorem 2 only for vectors with two coordinates. Theorem 3 has a written proof only.”
- The page on the AI systems said that the second session of the independent proof had seen only the statement and a short reduction from the first report, and that it used a different route. The page on the reviews said nearly the same. That was not exact. The session was also given ideas to try, among them the loss in the entropy proof, and its proof starts from the same formula for the loss as ours. Both pages now say so.
- The page on the AI systems said that the sessions that checked the study had no part in the research. That was not exact: two of them wrote sentences that are in the study. The page now names these passages. For the models of the reviews it now refers to the page on the reviews.
- No theorem, proof or Lean statement changed.

**Version 3, 2026-12-25**

- Section 2 called the random-order bound R a row factor, but gave it no value at a row of zeros. The value there is now set to 0. No proof uses this case.
- The page on the Lean proof gave a wrong reason why a term with p_j = 0 in the formula for Lambda is 0. The reason is the factor p_j itself, not the rule of Lean for division by zero.
- The text version of the paper now says at the top that it is AI-generated and that no human has reviewed it. The PDF already said so. Two printing errors in the PDF are repaired.
- The page on the AI systems said that one session prepared this edition. That is true for the first version only, and the page now says so.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- A later check found that the bound for permanents behind Theorem 1 follows in a few lines from a classical theorem, MacMahon's Master Theorem, and that this gives a slightly smaller value on a longer range of t. Section 4 now says this and gives the argument. The study is now a note and no longer a candidate discovery. What may be new is Theorem 3, which Lean does not check.
- The text gave no credit to the source for two things. The source also writes down what the entropy method loses and uses it, and it states that the function is strictly concave with a unique maximiser. Both are credited now.
- Section 3 said that the new value cannot be improved by much. The known room below it is about six times its gain, and the text now gives both numbers.
- The record of the search now names the later searches.
- No theorem, proof or Lean file changed.

Earlier versions: [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0069-v3/research/OAMD-2026-0069), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0069-v2/research/OAMD-2026-0069), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0069-v1/research/OAMD-2026-0069)
