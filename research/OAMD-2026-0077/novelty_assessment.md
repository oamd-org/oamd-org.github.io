# What is known and what may be new

**Status.** Note. No discovery is claimed. The main tool was known for the total distance, and two earlier studies in this series contain most of the values. This text joins them into one statement and proves it in Lean.

## What was known

| Item | Where |
|---|---|
| For the total distance, the path bounds are exact for rules that see only the majority relation. This is the equivalence of (b) and (c) in Theorem 1, for m ≥ 3 | F. Frank and P. Lederer, [arXiv:2403.18340v2](https://arxiv.org/abs/2403.18340v2), AAMAS 2025, Proposition 1 and Remark 2 |
| Total distance: at least 4 − 3/m for odd m and at least 4 − 3/(m−1) for even m; equality for odd m ≤ 9 by computer | the same paper, Theorem 1 and Remark 2 |
| 4 − 3/m can be guaranteed for every m ≥ 3, for the median and the total distance; 29/9 for four candidates | OAMD-2026-0039 |
| Median, odd m: no randomized rule can guarantee less than 4 − 3/m | F. E. Kizilkaya, Y. H. Kalayci, D. Kempe and E. Micha, [arXiv:2612.20914v1](https://arxiv.org/abs/2612.20914v1), Corollary 4 |
| Median, rules that see only the majority relation, m a power of 3: at least 4 − 3/m | the same paper, Corollary 5 |
| Median and total distance: a rule that sees only the majority relation and guarantees 4 − 1/m | the same paper, Corollaries 3 and 6 |
| Median, m = 6, 10, 14, …: no rule that sees only the majority relation can guarantee less than 4 − 3/m (written proof) | OAMD-2026-0065, Section 9 |
| The same for the total distance, noted in one sentence | OAMD-2026-0065, Section 11 |
| Median, four candidates: no randomized rule can guarantee less than 29/9 | OAMD-2026-0065 |
| The case of equality in the key lemma leads to balanced pairs, which is impossible if 4 divides m | OAMD-2026-0065, Section 7.2, Steps A to D |

## What this note adds

- The equivalence of (a) and (c) for every tournament. So the best guarantee of rules that see only the majority relation is the same for the median and for the total distance, for every number of candidates.
- The remark that this best guarantee is below 4 − 3/m if 4 divides m. With the known values this gives one statement for all m ≥ 3: equality holds exactly when 4 does not divide m.
- The value 29/9 for four candidates and the total distance.
- A Lean proof of both theorems. It includes the result of OAMD-2026-0065, Section 9, which had only a written proof.

An expert who knows Proposition 1 of Frank and Lederer would find the equivalence for the median routine once the election of Section 4.3 is given.

## Search limits

For this note we read Sections 2 and 3 of the paper by Frank and Lederer and its proof of Proposition 1, and Section 2.1, parts of Sections 1, 7 and 8, and Corollary 5 of the paper by Kizilkaya, Kalayci, Kempe and Micha. For other work we rely on the searches described in OAMD-2026-0039 and OAMD-2026-0065, which were made on the same day. They covered the arXiv, Zenodo, GitHub and general web searches, and did not cover Google Scholar or MathSciNet.
We found no earlier statement of the equivalence for the median. Unindexed work, talks and results stated in other terminology may have been missed. We have not contacted the authors.
