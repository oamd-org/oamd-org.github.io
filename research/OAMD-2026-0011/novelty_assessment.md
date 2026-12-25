# What is known and what may be new

**Status.** A verified note. We claim no discovery. We found no earlier statement of the sharp factor at a fixed length, but the constants follow in a few lines from known results on prediction and on polynomial approximation. Earlier versions of this study called it a candidate discovery. Novelty is not established.

## Closest earlier work

- V. H. de la Peña, H. Yao, D. Alemayehu and V. K. de la Peña, *Sharp decoupling inequalities
  for the variances and second moments of sums of dependent random variables*, Electronic
  Communications in Probability 31 (2026), 1–11,
  [doi:10.1214/26-ECP798](https://doi.org/10.1214/26-ECP798), preprint
  [arXiv:2512.19063v2](https://arxiv.org/abs/2512.19063v2). Theorem 3.3 is the inequality with
  the factor 2 for arbitrary square-integrable sequences. Remark 3.5 shows that 2 is attained
  by a sequence of two terms. That sequence starts with no past and is not stationary in the
  sense needed here.
- N. Bou-Rabee and V. H. de la Peña, *Decoupling for Markov chains*,
  [arXiv:2512.19351v1](https://arxiv.org/abs/2512.19351v1) (2025). Theorem 3.1 applies the
  factor 2 to Markov chains for every sample size. Remark 3.2 says that the factor cannot be
  improved in general. It is justified by the ratio of long-run variances for an autoregressive process,
  that is, in the limit of long samples. This does not conflict with a smaller factor at each fixed length.

We read the relevant sections of both preprints on 25 December 2026. We took the bibliographic
data of the journal article from Crossref and did not compare its text with the preprint.

## What belongs to others

- The comparison with the factor 2, and the split of the sum into forecasts and innovations.
- The existence of tangent copies in general, which the first paper attributes to Kwapień and
  Woyczyński.
- The exact constants can be read off from classical prediction theory. The best factor is $1+\sqrt{1-R/n}$, where $R$ is the error of the best
  linear prediction of a moving sum of $n$ innovations from its own past. For the whole past $R=1$ by the formula of Kolmogorov and Szegő
  ([Bingham](https://arxiv.org/abs/1108.0368), Theorem 3). For finite memory $R$ and the residual vector follow in a few lines from a formula of
  [Bénéteau, Manolaki and Seco](https://arxiv.org/abs/1901.00694v2) (Constructive Approximation 54, 2021), Corollary 1.2, applied to the polynomial $1+z+\dots+z^{n-1}$.
  For $n=2$ this is their Example 2.3, with $-z$ in place of $z$. They say that this case was already in a paper of [Bénéteau, Khavinson, Liaw, Seco and Sola](https://doi.org/10.1112/jlms/jdw057) from 2016, which we have not opened. The same $R$ is a ratio of determinants of a band matrix whose inverse was given by
  [Rehnqvist, 1972](https://doi.org/10.1007/BF01932677), which we know only through a
  [survey by Dow](https://journal.austms.org.au/ojs/index.php/ANZIAMJ/article/view/493). What we add is the link to tangent copies and the finite chains.

The upper bound of Theorem 1 is a short step beyond the first paper. The last innovation is
uncorrelated with all forecasts in the window, and the Cauchy–Schwarz inequality does the rest.
We do not present the bound alone as a contribution.

## What this study adds

- The link between tangent copies and prediction theory, which we have not found elsewhere.
- Through it, the exact factor 1+√(1−1/n) for each fixed length n under stationarity with the whole past known, the fact that
  it is never attained when n > 1 and the variance of the tangent sum is positive, and the exact
  factor for finite memory. Given the link, these are short consequences of known theory. We give direct proofs.
- Finite stationary Markov chains that approach the first factor and attain the second.

## The search and its limits

On 21 December 2026 an AI system searched the web and arXiv for stationary tangent decoupling, adapted
sums, independent conditional replicas, finite sample lengths, sharp constants and Markov chain
variances. On 25 December 2026 we searched again for the constant, for improvements at a fixed length and
for sums of conditional means of stationary sequences. Neither search found an earlier statement.

The project's notes of 21 December 2026 already name the connection to prediction theory described above. A review on 25 December 2026 also searched
the literature on linear prediction. It confirmed the connection and did not find the factor for tangent copies stated there. A later check on the
same day looked at polynomial approximation and found the formula of Bénéteau, Manolaki and Seco named above. We
did not open Rehnqvist's paper, did not search theses in depth, and have not contacted the authors. An anonymous preprint of 12 December 2026,
[doi:10.5281/zenodo.25130960](https://doi.org/10.5281/zenodo.25130960), treats decoupling for martingales. We read its
first two pages and searched the full text. It treats Lᵖ constants in Banach spaces and does not consider stationary processes.
