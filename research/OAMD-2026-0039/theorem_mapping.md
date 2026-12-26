# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| Lottery, consistent metric, median cost (Section 1) | [OAMD.MedianDistortion.IsLottery](lean/Main.lean#L944) (line 944), [OAMD.MedianDistortion.IsConsistentMetric](lean/Main.lean#L948) (line 948), [OAMD.MedianDistortion.IsMedianCost](lean/Main.lean#L954) (line 954) |
| For all rankings some lottery has median distortion at most D (Section 1) | [OAMD.MedianDistortion.Achievable](lean/Main.lean#L958) (line 958) |
| Upper bound 4 − 3/m for every m ≥ 3 (Theorem, part 1) | [OAMD.MedianDistortion.achievable](lean/Main.lean#L991) (line 991), [OAMD.MedianDistortion.median_distortion_le](lean/Main.lean#L744) (line 744) |
| One lottery with the factor 4 − 3/m for the t-th smallest distance, t > n/2, and for the total distance (Theorem, part 4) | [OAMD.MedianDistortion.one_lottery](lean/Main.lean#L646) (line 646) |
| Exact value 4 − 3/m for m = 2k+1, k ≥ 1 (Theorem, part 2) | [OAMD.MedianDistortion.optimal_odd](lean/Main.lean#L999) (line 999) |
| Lower bound 4 − 3/(m−1) for m = 2k+2, k ≥ 1 (Theorem, part 3) | [OAMD.MedianDistortion.lower_even](lean/Main.lean#L1025) (line 1025) |
| A majority tournament with ties broken (Step 0) | [OAMD.MedianDistortion.exists_tournament](lean/Main.lean#L542) (line 542) |
| One more arrow adds 2 to the factor (Step 1) | [OAMD.MedianDistortion.step](lean/Main.lean#L578) (line 578) |
| One more arrow adds twice the total distance of the best candidate (Step 6) | [OAMD.MedianDistortion.step_sum](lean/Main.lean#L605) (line 605) |
| Covering is transitive; every covered candidate has an uncovered coverer (Step 2) | [OAMD.MedianDistortion.Cov](lean/Main.lean#L30) (line 30), [OAMD.MedianDistortion.Cov.trans](lean/Main.lean#L48) (line 48), [OAMD.MedianDistortion.exists_unc_cover](lean/Main.lean#L53) (line 53) |
| The payoff S and reaching candidates (Step 2) | [OAMD.MedianDistortion.S](lean/Main.lean#L37) (line 37), [OAMD.MedianDistortion.Reach](lean/Main.lean#L378) (line 378) |
| Facts (i) and (ii) about S (Step 3) | [OAMD.MedianDistortion.S_col](lean/Main.lean#L84) (line 84), [OAMD.MedianDistortion.S_anti](lean/Main.lean#L98) (line 98) |
| The groups star, pair and triple; one of them always applies (Step 4) | [OAMD.MedianDistortion.star](lean/Main.lean#L131) (line 131), [OAMD.MedianDistortion.pair](lean/Main.lean#L177) (line 177), [OAMD.MedianDistortion.triple](lean/Main.lean#L217) (line 217), [OAMD.MedianDistortion.exists_group](lean/Main.lean#L256) (line 256) |
| For candidates in different groups, the two opposite ordered terms have nonnegative sum (Step 4) | [OAMD.MedianDistortion.cross](lean/Main.lean#L106) (line 106) |
| The map τ with properties (A) and (B) (Step 4) | [OAMD.MedianDistortion.Adm](lean/Main.lean#L121) (line 121), [OAMD.MedianDistortion.peel](lean/Main.lean#L307) (line 307) |
| Key lemma (Step 4) | [OAMD.MedianDistortion.exists_reply](lean/Main.lean#L381) (line 381) |
| The minimax theorem in the form used (Step 5) | [OAMD.MedianDistortion.minimax](lean/Main.lean#L446) (line 446) |
| Positions and distances of the lower bound (Section 5) | [OAMD.MedianDistortion.pos](lean/Main.lean#L767) (line 767), [OAMD.MedianDistortion.dist'](lean/Main.lean#L826) (line 826), [OAMD.MedianDistortion.med'](lean/Main.lean#L830) (line 830) |
| The distances satisfy the inequality for d, and their median costs (Section 5) | [OAMD.MedianDistortion.dist'_quad](lean/Main.lean#L836) (line 836), [OAMD.MedianDistortion.dist'_med](lean/Main.lean#L846) (line 846) |
| The sum of the median costs is 8k+1 (Section 5) | [OAMD.MedianDistortion.sum_med](lean/Main.lean#L898) (line 898) |
| Every lottery is bad for one of the metrics, m odd (Section 5) | [OAMD.MedianDistortion.median_distortion_ge](lean/Main.lean#L912) (line 912) |
| Every assignment of distances to a nonempty set of voters has median costs (check of the definitions) | [OAMD.MedianDistortion.exists_medianCost](lean/Main.lean#L964) (line 964) |

## How to read the formal statements

- `rank v c` is the position of candidate `c` in the ranking of voter `v`. Smaller is better, and different candidates have different positions.
- `IsConsistentMetric rank d` lists the three conditions of Section 1: distances are not negative, the inequality for four distances, and consistency with the rankings.
- `IsMedianCost d med` says that `med c` is the least `r` such that more than half of the voters are within distance `r` of `c`. This is the second description in Section 1.
- `Achievable C D` says: for every nonempty finite set of voters and all rankings of the candidates in `C` there is one lottery `p` such that the expected median cost of `p` is at most
  `D` times the median cost of every candidate, for every consistent metric. The lottery is chosen before the metric.
- In `one_lottery` the number `cost c` is the least `r` such that at least `t` voters are within distance `r` of `c`, that is, the `t`-th smallest distance.
- `optimal_odd` says that `4 - 3/(2k+1)` is the least element of the set of all achievable `D`, so it contains both the upper and the lower bound.
- In `lower_even` the candidates are the numbers 0 to 2k and one more element.
- In `S`, `Cov b a` means that `b` covers `a`. `Unc a` means that nobody covers `a`.
- `lean/Audit.lean` restates the bounds in the four parts of the theorem, the key lemma and the existence of median costs in basic terms, without the definitions of this study, and derives them from the
  declarations above. For Part 2 it says that no factor below 4 − 3/m works for all rankings. The theorem says more: the same rankings by m voters are bad for every lottery.
  This is proved in `median_distortion_ge`, and `lean/Audit.lean` does not restate it.

## What Lean does not check

- That the formal definitions match the wording of the source. AI systems compared them by reading both. No human has.
- That the inequality for `d` is equivalent to the existence of a pseudometric that extends `d` to all voters and candidates, that is, distances that obey the triangle inequality and may be zero between different points. The source states this.
- That the lottery depends only on the majority tournament and can be computed by a linear program. The proof shows it, but the formal statement does not mention it.
- The consequence stated after the theorem. It combines `one_lottery` with a lower bound of Frank and Lederer that is not formalized here.
- The worked example, the table in Section 2 and all of Section 6. The program `tests/check.py` checks the example, the tables of Section 6 and the six-candidate example of Section 3 in exact arithmetic.
- Novelty, credit and the text itself.
