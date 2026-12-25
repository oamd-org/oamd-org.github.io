# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| Lottery, consistent metric, median cost (Section 1) | [OAMD.MedianEven.IsLottery](lean/Main.lean#L39) (line 39), [OAMD.MedianEven.IsConsistentMetric](lean/Main.lean#L43) (line 43), [OAMD.MedianEven.IsMedianCost](lean/Main.lean#L49) (line 49) |
| For given rankings, or for all rankings, some lottery has median distortion at most D (Section 1) | [OAMD.MedianEven.Solvable](lean/Main.lean#L53) (line 53), [OAMD.MedianEven.Achievable](lean/Main.lean#L58) (line 58) |
| The number L(m) (Section 2) | [OAMD.MedianEven.evenValue](lean/Main.lean#L3422) (line 3422) |
| L(m) ≤ D(m) < 4 − 3/m for every even m ≥ 4 (Theorem, part 1) | [OAMD.MedianEven.even_bounds](lean/Main.lean#L3485) (line 3485), [OAMD.MedianEven.lower_even](lean/Main.lean#L3438) (line 3438), [OAMD.MedianEven.strict_upper](lean/Main.lean#L3399) (line 3399) |
| D(4) = 29/9 and D(6) = 547/157 (Theorem, part 2) | [OAMD.MedianEven.optimal_four](lean/Main.lean#L3468) (line 3468), [OAMD.MedianEven.optimal_six](lean/Main.lean#L3476) (line 3476) |
| For m ≥ 3 the value 4 − 3/m is optimal if and only if m is odd (after the Theorem) | [OAMD.MedianEven.optimal_iff_odd](lean/Main.lean#L3492) (line 3492) |
| L(m) lies strictly between 4 − 3/(m−1) and 4 − 3/m (Section 2) | [OAMD.MedianEven.evenValue_between](lean/Main.lean#L3448) (line 3448) |
| The bound 4 − 3/m for every m ≥ 3 and its optimality for odd m, repeated from OAMD-2026-0039 | [OAMD.MedianEven.achievable](lean/Main.lean#L1384) (line 1384), [OAMD.MedianEven.optimal_odd](lean/Main.lean#L1392) (line 1392) |
| A majority tournament with ties broken; two sets of voters that must meet (Section 4) | [OAMD.MedianEven.exists_tournament](lean/Main.lean#L1063) (line 1063), [OAMD.MedianEven.inter](lean/Main.lean#L191) (line 191) |
| Costs from above, with paths in the digraph of the near voters (Section 4) | [OAMD.MedianEven.walk_cost](lean/Main.lean#L3073) (line 3073), [OAMD.MedianEven.solvable_of](lean/Main.lean#L3087) (line 3087) |
| Costs from below, from layers (Section 4) | [OAMD.MedianEven.layer_metric](lean/Main.lean#L1423) (line 1423), [OAMD.MedianEven.lower_of_layers](lean/Main.lean#L1509) (line 1509) |
| The election with 4k+1 voters, its layers and the voters near each optimum (Section 5) | [OAMD.MedianEven.rk](lean/Main.lean#L1546) (line 1546), [OAMD.MedianEven.lay](lean/Main.lean#L1555) (line 1555), [OAMD.MedianEven.Nr](lean/Main.lean#L1562) (line 1562) |
| These voters fit the layers, contain the voters needed, and are a smallest majority (Section 5) | [OAMD.MedianEven.fit](lean/Main.lean#L1618) (line 1618), [OAMD.MedianEven.wit](lean/Main.lean#L1653) (line 1653), [OAMD.MedianEven.card_Nr](lean/Main.lean#L1753) (line 1753) |
| The weights and the Claim (Section 5) | [OAMD.MedianEven.wt](lean/Main.lean#L1790) (line 1790), [OAMD.MedianEven.equalize](lean/Main.lean#L1879) (line 1879), [OAMD.MedianEven.sum_wt](lean/Main.lean#L1867) (line 1867) |
| No lottery is better than L(m) for this election (Section 5) | [OAMD.MedianEven.lower_rk](lean/Main.lean#L1971) (line 1971) |
| Four candidates: the lotteries, checked by the kernel (Section 6) | [OAMD.MedianEven.cert4](lean/Main.lean#L282) (line 282), [OAMD.MedianEven.cert4_ok](lean/Main.lean#L294) (line 294), [OAMD.MedianEven.achievable_four](lean/Main.lean#L297) (line 297) |
| Six candidates: 55 tournaments, checked by the kernel (Section 6) | [OAMD.MedianEven.cert6](lean/Main.lean#L311) (line 311), [OAMD.MedianEven.cert6_ok](lean/Main.lean#L351) (line 351), [OAMD.MedianEven.normal_form](lean/Main.lean#L451) (line 451) |
| Six candidates: one ranking satisfies at most three of six conditions (Section 6) | [OAMD.MedianEven.fits_le](lean/Main.lean#L374) (line 374) |
| Six candidates: the exceptional tournament and the upper bound (Section 6) | [OAMD.MedianEven.special](lean/Main.lean#L412) (line 412), [OAMD.MedianEven.achievable_six](lean/Main.lean#L530) (line 530) |
| Covering, the payoff S and reaching candidates (Section 7.1) | [OAMD.MedianEven.Cov](lean/Main.lean#L551) (line 551), [OAMD.MedianEven.S](lean/Main.lean#L558) (line 558), [OAMD.MedianEven.Reach](lean/Main.lean#L899) (line 899) |
| Facts (i) and (ii) (Section 7.1) | [OAMD.MedianEven.S_col](lean/Main.lean#L605) (line 605), [OAMD.MedianEven.S_anti](lean/Main.lean#L619) (line 619) |
| Key lemma (Section 7.1) | [OAMD.MedianEven.exists_reply](lean/Main.lean#L902) (line 902) |
| The minimax theorem in the two forms used (Section 7.2) | [OAMD.MedianEven.minimax](lean/Main.lean#L967) (line 967), [OAMD.MedianEven.minimax_strict](lean/Main.lean#L2416) (line 2416) |
| A tournament that is not strongly connected (Step A) | [OAMD.MedianEven.solve_top](lean/Main.lean#L3216) (line 3216) |
| An adversary who leaves out a candidate (Step B) | [OAMD.MedianEven.reply_zero](lean/Main.lean#L2454) (line 2454) |
| Equality in the groups star, pair and triple, and in the whole estimate (Step C) | [OAMD.MedianEven.starS](lean/Main.lean#L2006) (line 2006), [OAMD.MedianEven.pairS](lean/Main.lean#L2056) (line 2056), [OAMD.MedianEven.tripleS](lean/Main.lean#L2132) (line 2132), [OAMD.MedianEven.peelS](lean/Main.lean#L2225) (line 2225) |
| Equality forces balanced pairs (Step D) | [OAMD.MedianEven.Special](lean/Main.lean#L2510) (line 2510), [OAMD.MedianEven.special_of_tight](lean/Main.lean#L2553) (line 2553), [OAMD.MedianEven.reply_full](lean/Main.lean#L2684) (line 2684) |
| The lottery 3/(4g), 1/(4g) (Step E) | [OAMD.MedianEven.Special.equalizer](lean/Main.lean#L2890) (line 2890) |
| One ranking fits at most half of the layerings (Step F) | [OAMD.MedianEven.Special.back](lean/Main.lean#L2757) (line 2757), [OAMD.MedianEven.Special.fit_both](lean/Main.lean#L2792) (line 2792), [OAMD.MedianEven.Special.fit_card](lean/Main.lean#L2814) (line 2814) |
| A better lottery if one layering has no majority (Steps E and F) | [OAMD.MedianEven.Special.better](lean/Main.lean#L2989) (line 2989), [OAMD.MedianEven.Special.solve](lean/Main.lean#L3135) (line 3135) |
| One bound below 4 − 3/m for each tournament (Section 7.2) | [OAMD.MedianEven.per_tournament](lean/Main.lean#L3326) (line 3326) |
| Every assignment of distances to a nonempty set of voters has median costs (check of the definitions) | [OAMD.MedianEven.exists_medianCost](lean/Main.lean#L3507) (line 3507) |

## How to read the formal statements

- `rank v c` is the position of candidate `c` in the ranking of voter `v`. Smaller is better, and different candidates have different positions.
- `IsConsistentMetric rank d` lists the three conditions of Section 1: distances are not negative, the inequality for four distances, and consistency with the rankings.
- `IsMedianCost d med` says that `med c` is the least `r` such that more than half of the voters are within distance `r` of `c`. This is the second description in Section 1.
- `Solvable rank D` says that for these rankings one lottery has median distortion at most `D`. The lottery is chosen before the metric.
- `Achievable C D` says that this holds for every nonempty finite set of voters and all rankings of the candidates in `C`.
- `even_bounds` has two parts for every even `m ≥ 4`: every achievable `D` is at least `evenValue m`, which is L(m), and some `D < 4 - 3/m` is achievable. The strict bound may depend on `m`. No formula is given for it.
- `optimal_four`, `optimal_six` and `optimal_odd` say that a number is the least element of the set of all achievable `D`. So they contain the upper and the lower bound.
- `optimal_iff_odd` says for `m ≥ 3`: the number `4 - 3/m` is the least achievable `D` if and only if `m` is odd.
- `Cov T u a` means that `u` covers `a`. `Walk T k a b` means that there is a path of `k` arrows from `a` to `b`. `gain T a b` is 3 minus twice the length of a shortest path. If there is no path, it is set to 3, and the
  proofs use it only where a path exists.
- `Special T τ π` describes a tournament of balanced pairs: `π` exchanges the two members of a pair, and `τ` sends both to the head.
- `lean/Audit.lean` restates the theorem, the bounds for L(m), the key lemma with its paths of three arrows, and the existence of median costs in basic terms, without the definitions of this study, and derives them from the declarations above.
  There the median cost is the least `r` such that at least ⌊n/2⌋ + 1 voters are within distance `r`.

## Where the Lean proof differs from the text

- Section 7.2 argues by contradiction with the finitely many games given by a tournament and the ballots. The Lean proof fixes the tournament. If it consists of balanced pairs, the proof finds for each layering a lottery that is
  good when this layering has no majority. Otherwise one lottery is good for all ballots with this tournament. At the end the proof takes the largest bound over the finitely many tournaments.
- For six candidates the Lean proof uses a decision tree over the arrows of the tournament. It does not list the 56 tournaments up to renaming.

## What Lean does not check

- That the formal definitions match the wording of the source. The AI system that prepared this edition compared them.
- That the inequality for `d` is equivalent to the existence of a metric on all voters and candidates. The source states this.
- The values for eight and ten candidates (Section 8). They come from the programs `tests/upper_exact.py` and `tests/ten.sh`.
- The proposition about rules that see only the majority tournament (Section 9). It has a written proof.
- Whether D(m) = L(m) for every even m. This is an open question for m ≥ 12.
- The existence of a least number D(m) for even m ≥ 8, the bounds for e_m and for the length of the interval in Section 2, and the example of Section 3. The program `tests/check.py` checks the example, the table, the elections of Section 5 for m ≤ 14, the
  lotteries of Section 6 for the exceptional tournaments, and the elections of Section 9 for m = 6, 10, 14, 18 in exact arithmetic.
- Novelty, credit and the text itself.
