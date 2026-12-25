# What is known and what is not claimed

**Status.** Verified note. No discovery is claimed. For p = 1 the upper bound follows from a known theorem. We found
no earlier proof that the coefficient √(1+sin²α) cannot be lowered. Novelty is not established.

## The source

M. Alakhrass, *Triangle Inequalities for Sectorial Matrix Sums*,
[arXiv:2612.03832v1](https://arxiv.org/abs/2612.03832v1) (2 December 2026). On 25 December 2026 the arXiv listed
only version 1. We read the paper.

| Item | Place in the source |
|---|---|
| The set D(T) of dominating matrices | Section 2, before Proposition 2.1 |
| The average modulus is below every power mean of order at least 1 | Proposition 2.3 |
| The coefficient min(2^(1/p), sec α) is admissible | Lemma 5.1 |
| Triangle inequalities for sums | Theorem 5.1 |
| "The optimality of the finite-p coefficient cp(αk) for general positive sectorial angles remains open." | Remark 5.1, last sentence |

## What belongs to others

- The question, the coefficient min(2^(1/p), sec α) and its use for sums are due to Alakhrass.
- The symmetric power means were introduced by J.-C. Bourin and T. Zhang,
  [arXiv:2610.30538](https://arxiv.org/abs/2610.30538), as the source reports.
- For arbitrary matrices the coefficient 2^(1/p) is sharp in the triangle inequality:
  M. Alakhrass, [arXiv:2611.39002](https://arxiv.org/abs/2611.39002).
- **The upper bound for p = 1.** S. Drury,
  [Linear Algebra Appl. 687 (2024), 108–116](https://doi.org/10.1016/j.laa.2024.01.019),
  proved ‖Z‖ ≤ √(1+sin²α) w(Z) for sectorial Z, where w is the
  numerical radius. We know it through C.-K. Li and K.-Z. Wang, [arXiv:2409.18135](https://arxiv.org/abs/2409.18135),
  eq. (1.2) and Theorem 2.1. Section 9 of the paper derives part 1 from it in a few lines.
- **The coefficient of the source is not optimal.** Z. He, "Strict improvement of Alakhrass's finite-power triangle
  coefficient for sectorial matrix sums", Zenodo, 5 December 2026, gave the smaller value (2/(1+cos^(2p) α))^(1/p) for
  all p ≥ 1, also for sums. Zenodo removed the record on 18 December 2026. The abstract is
  [still at DataCite](https://api.datacite.org/dois/10.5281/zenodo.24859663). It says that Drury's bound already shows
  non-optimality for 1 ≤ p ≤ 2, and "The result does not determine the least coefficient at positive angles". We could
  not read the full text.
- [Issue 45250](https://github.com/the-omega-institute/trureturing/issues/45250) in the repository
  the-omega-institute/trureturing, 17 December 2026, twelve days after that record, proposes the same value with a
  sketch of the proof and names Drury's inequality as related work. We checked the sketch and give the argument in
  Section 7 of the paper. It says: "The best replacement coefficient remains a separate question." On 25 December 2026
  it was open and had no comments.

## What this note adds

- A 2×2 matrix that needs the coefficient √(1+sin²α). With Drury's bound this makes it the exact best coefficient for
  p = 1 in the block condition of Lemma 5.1 of the source, for every angle between 0 and 90 degrees.
- A short direct proof of the upper bound, checked in Lean.
- The same number is best in the triangle inequality (3) for sums, Theorem 5.1 of the source, and in the operator norm
  bound, for p = 1 and equal angles, if one coefficient has to work for sums of every number of matrices of every size. For
  some other norms, such as the trace norm, a smaller coefficient is enough. This
  part is a written proof only.
- For orders 1 ≤ p ≤ 2 the same number is also smaller than the earlier public value.

The proofs are short and use standard tools.

## What this note does not settle

- The best coefficient for every p > 1.
- The best constant in inequality (3) of the source for fewer matrices than Step 7 uses, for instance one, also for p = 1.

## The search and its limits

On 25 December 2026 an AI system made six web searches for the source, its author, sectorial matrices, symmetric
moduli and the expression √(1+sin²α). It searched GitHub issues and Zenodo records for the source and its author. It
searched the text of [arXiv:2610.30538](https://arxiv.org/abs/2610.30538),
[arXiv:2611.39002](https://arxiv.org/abs/2611.39002), [arXiv:2609.20094](https://arxiv.org/abs/2609.20094) and
[arXiv:2606.29188](https://arxiv.org/abs/2606.29188) for sectorial and accretive matrices and found nothing on this
coefficient. A second AI session searched GitHub, Zenodo, DataCite, arXiv, zbMATH and
Semantic Scholar on the same day. MathSciNet and Google Scholar were not searched. The question is three weeks old and others are
working on it, so parallel work is likely. We have not contacted the author.
