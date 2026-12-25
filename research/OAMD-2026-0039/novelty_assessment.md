# What is known and what may be new

**Status.** Candidate discovery. We found no earlier proof of the upper bound $4-3/m$ for all $m\ge3$. Novelty is not established.

## The source

F. E. Kizilkaya, Y. H. Kalayci, D. Kempe and E. Micha,
[arXiv:2612.20914v1](https://arxiv.org/abs/2612.20914v1) (13 December 2026). On 25 December 2026 the arXiv listed only version 1.
We read its Sections 1, 2, 3, 7 and 8 and Appendices B, C, D and F.1.

| Item | Place in the source |
|---|---|
| Every randomized rule has median distortion at least 4 − 3/m (m odd), 4 − 4/m (m even) | Theorem 7, Corollary 4 |
| A rule with median distortion at most 4 − 1/m | Theorem 1, Corollary 3 |
| "closing this gap could be of interest" | Section 8, last paragraph |
| Costs at most 3 and 5 times the optimum along one and two arrows | Lemmas 10 and 11 |
| Cost 1 is counted when the lottery picks the best candidate (for C1-Maximal Lotteries) | Proof of Theorem 11 |
| The bound 4 − 1/m for the total distance, and the remark that a small gap to 4 − 3/m is left | Corollary 6 and the text after it |

## The closest earlier work

F. Frank and P. Lederer, The Metric Distortion of Randomized Social Choice Functions: C1 Maximal Lottery Rules and Simulations, AAMAS 2025,
[arXiv:2403.18340v2](https://arxiv.org/abs/2403.18340v2). It treats the total distance, not the median. We read Section 3 and the proofs that belong to it.

| Item | Place |
|---|---|
| The cost along a path with ℓ arrows is at most 1 + 2ℓ times the optimum. For rules that use only the majority relation this is exact | Proposition 1 |
| Such rules have distortion at least 4 − 3/m for odd m, and at least 4 − 3/(m−1) for even m, by adding a candidate who loses to everybody | Theorem 1 |
| The bound 4 − 3/m is attained for odd m ≤ 9, by computer | Remark 2 |

So the problem behind our proof was known, although Frank and Lederer do not describe it as a game, and the values for m = 3, 5, 7, 9 were known for the total distance. With the bound for paths, the same computer result gives our upper bound for the median for these m. We found this paper only
after we had our proof. An expert who knows both papers may see the median result for m ≤ 9 at once.

## What else belongs to others

- The question about the median, the lower bound for odd m with its construction, and the bound 4 − 1/m belong to the source. The definitions are older. The source credits the median cost in this setting to Anshelevich, Bhardwaj, Elkind, Postl and Skowron (2018).
- E. Anshelevich and J. Postl, [Randomized Social Choice Functions Under Metric Preferences](https://arxiv.org/abs/1512.07590),
  proved the bounds 3 (Theorem 12) and 4 (Theorem 16) for randomized rules and the median. Their rule draws from the uncovered set by a linear program.
  The proof of their Theorem 15 counts the costs 1, 3 and 5, with 1 for the best candidate.
- The bounds along one and two arrows go back to E. Anshelevich, O. Bhardwaj, E. Elkind, J. Postl and P. Skowron,
  [Artificial Intelligence 264 (2018)](https://doi.org/10.1016/j.artint.2018.07.006). We did not open that article. We know it through the papers above.
- The minimax theorem is classical.

## The candidate contribution

- The key lemma: in every tournament with m ≥ 3 candidates some lottery guarantees the payoff 3/m in the game described above. The proof removes candidates in groups.
- Hence the median distortion 4 − 3/m for every m ≥ 3, and the exact value for every odd m ≥ 3.
- Hence also the exact value 4 − 3/m for the total distance and rules that use only the majority relation, for every odd m ≥ 3. The lower bound there is by Frank and Lederer.
- For the median, the lower bound 4 − 3/(m−1) for even m. It is a small remark on the source's construction, and Frank and Lederer use the same idea for the total distance.
  It is larger than 4 − 4/m for m ≥ 6 and equal to it for m = 4.

An expert would find everything except the key lemma routine. For tournaments in which no candidate is covered, for example those in which every
candidate wins the same number of duels, the key lemma takes one line. The new work concerns tournaments with covered candidates.

## The search and its limits

On 25 December 2026 we searched the web, arXiv, Zenodo and GitHub (repositories, issues and pull requests). The queries were the arXiv numbers of the source and of Frank and Lederer, the authors' names together with "distortion",
"percentile distortion", "median distortion", "metric distortion" with "lotteries", "voting" and "majoritarian", "maximal lotteries", "majority distance" and "uncovered set". Some Zenodo queries matched thousands of records, and we looked at the most recent ones only.
Several recent records on Zenodo and GitHub treat the total distance, for example with lotteries over two candidates or with exactly four candidates. We judged most of them by their titles.
We also searched the text of Charikar, Ramakrishnan, Tan and Wang, [arXiv:2505.13630](https://arxiv.org/abs/2505.13630), for a bound of this form and found none.
We did not search Google Scholar or MathSciNet. We have not contacted the authors. Unindexed work, talks and results stated in other terminology may have been missed.
