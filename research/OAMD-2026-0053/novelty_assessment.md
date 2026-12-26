# What is known and what may be new

**Status.** Candidate discovery for the exact coefficient at p = 2. We found no earlier statement or proof of that
value. Novelty is not established. The bare fact that the published coefficient is not optimal was public before
this study and is not claimed. The case p = 1 is in our verified note OAMD-2026-0042, which is not
claimed as a discovery. For every other order and every angle above 0 the best coefficient stays open.

## The source

M. Alakhrass, *Triangle Inequalities for Sectorial Matrix Sums*,
[arXiv:2612.03832v1](https://arxiv.org/abs/2612.03832v1) (2 December 2026). On 25 December 2026 the arXiv listed
only version 1. We read Sections 1 and 2 in part and Section 5 up to Remark 5.2.

| Item | Place in the source |
|---|---|
| The set D(T) of dominating matrices | Section 2, before Proposition 2.1 |
| The power means increase with their order, from order 1 on | Proposition 2.3 |
| The coefficient min(2^(1/p), sec α) is admissible | Lemma 5.1 |
| Triangle inequalities for sums | Theorem 5.1 |
| The case p = 2, and "The optimality of the finite-p coefficient cp(αk) for general positive sectorial angles remains open." | Remark 5.1 |

## What belongs to others

- The question, the coefficient min(2^(1/p), sec α) and its use for sums are due to Alakhrass.
- The symmetric power means were introduced by J.-C. Bourin and T. Zhang,
  [arXiv:2610.30538](https://arxiv.org/abs/2610.30538), as the source reports.
- For arbitrary matrices the coefficient 2^(1/p) is sharp in the triangle inequality:
  M. Alakhrass, [arXiv:2611.39002](https://arxiv.org/abs/2611.39002), as the source reports.
- **The coefficient of the source is not optimal for any angle α > 0.** Z. He, "Strict improvement of Alakhrass's finite-power triangle
  coefficient for sectorial matrix sums", Zenodo, 5 December 2026, gave the smaller value (2/(1+cos^(2p) α))^(1/p) for
  all finite p ≥ 1, also for sums. Zenodo removed the record on 18 December 2026. The abstract is
  [still at DataCite](https://api.datacite.org/dois/10.5281/zenodo.24859663). It says: "The result does not determine the least
  coefficient at positive angles". We could not read the full text.
- A public note of 17 December 2026, [issue 45250](https://github.com/the-omega-institute/trureturing/issues/45250) in the
  repository the-omega-institute/trureturing, proposes the same value with a short sketch of the proof. It says: "The best
  replacement coefficient remains a separate question." On 25 December 2026 the issue was open and had no comments.
- **√(1+sin²α) is a valid coefficient for every p ≥ 1, so also for p = 2.** This follows from a theorem of S. Drury,
  [Linear Algebra Appl. 687 (2024), 108–116](https://doi.org/10.1016/j.laa.2024.01.019): ‖Z‖ ≤ √(1+sin²α) w(Z) for sectorial Z,
  where w is the numerical radius. We know it through C.-K. Li and K.-Z. Wang,
  [arXiv:2409.18135](https://arxiv.org/abs/2409.18135), eq. (1.2) and Theorem 2.1. Section 9 of the paper gives the short derivation.
  The abstract of the Zenodo record says that Drury's bound already shows non-optimality for 1 ≤ p ≤ 2. At every angle above 0 the best value for p = 2 is
  smaller, and this argument does not give it.

## What belongs to our verified note OAMD-2026-0042

- A 2×2 matrix that needs √(1+sin²α) for p = 1. With Drury's bound this makes it the best coefficient there.
- The construction that carries sharpness over to sums. Section 7 repeats it for p = 2.
- The numerical remark that the best coefficient for p = 2 is smaller than √(1+sin²α) at angles above 0. The session that wrote it had also
  guessed the formula for p = 2 from numerical data, without a proof of the upper bound.

## The candidate contribution

- The exact best coefficient g/√(2g−1), with g > 1 and g + 1/g = 2 + sin²α, for p = 2 in the block condition of
  Lemma 5.1 of the source, for every angle between 0 and 90 degrees.
- The 2×2 matrix that needs this coefficient.
- The reduction to size two through the inequality ½(T⊗T* + T*⊗T) ≤ |T|₂⊗|T|₂, and the sharp inequality in size two.
- As a consequence, the same number is the least coefficient γ ≥ 0 in the operator norm triangle inequality, if the inequality must hold for all
  finite sums of matrices of one angle, of every number and every size. The proof covers every fixed
  number of matrices that is large enough for the angle. For a single matrix and an angle above 0 we do not know the best constant. This part is a written proof only.

The inequality ½(T⊗T* + T*⊗T) ≤ |T|₂⊗|T|₂ follows quickly from the known extremal property of the geometric mean. We do not
claim it as new.

## What stays open

- The best coefficient for every order other than 1 and 2, at every angle above 0. At angle 0 it is 1 for every order p ≥ 1.
- The best constant in inequality (3) of the source for a single matrix, at angles above 0.

## The search and its limits

On 25 December 2026 an AI system searched GitHub issues, pull requests and code for the arXiv number, the author and
descriptions of the coefficient, and Zenodo for the arXiv number, the author, sectorial matrices and symmetric moduli.
It looked at the alphaXiv page of the source and searched the site isitsolved.com, and it made two web searches. Some GitHub searches were refused because of rate limits. It read the
descriptions of four Zenodo records on neighbouring questions (23395582, 23820106, 24658455, 25021436). None gives a coefficient for
the block condition of the source. The DataCite abstract and the two papers on the numerical radius came to us from another AI session
after the first version of this text. We then read the abstract, and the introduction and the statement of Theorem 2.1 in the paper by Li and Wang. We did not search MathSciNet, zbMATH or Google Scholar. The question is three weeks old and others are
working on it, so parallel work is likely. We have not contacted the author.
