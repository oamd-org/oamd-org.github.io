# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| Lottery, consistent metric, median cost, tournament (Section 1) | [OAMD.MajorityOnly.IsLottery](lean/Main.lean#L41) (line 41), [OAMD.MajorityOnly.IsConsistentMetric](lean/Main.lean#L45) (line 45), [OAMD.MajorityOnly.IsMedianCost](lean/Main.lean#L51) (line 51), [OAMD.MajorityOnly.IsTournament](lean/Main.lean#L85) (line 85) |
| Majority relation (Section 1) | [OAMD.MajorityOnly.SMaj](lean/Main.lean#L1585) (line 1585) |
| Some majority rule has median, or total, distortion at most D (Section 1) | [OAMD.MajorityOnly.MedianAchievable](lean/Main.lean#L1589) (line 1589), [OAMD.MajorityOnly.TotalAchievable](lean/Main.lean#L1596) (line 1596) |
| Paths and distances in a tournament (Section 1) | [OAMD.MajorityOnly.Walk](lean/Main.lean#L1115) (line 1115), [OAMD.MajorityOnly.dst](lean/Main.lean#L1132) (line 1132) |
| The condition in part (c) for one tournament (Theorem 1) | [OAMD.MajorityOnly.TSol](lean/Main.lean#L1603) (line 1603) |
| (a) if and only if (c) (Theorem 1) | [OAMD.MajorityOnly.median_iff](lean/Main.lean#L2161) (line 2161) |
| (b) if and only if (c) (Theorem 1) | [OAMD.MajorityOnly.total_iff](lean/Main.lean#L2187) (line 2187) |
| (a) if and only if (b) (Theorem 1) | [OAMD.MajorityOnly.median_iff_total](lean/Main.lean#L2809) (line 2809) |
| 4 − 3/m can be guaranteed for every m ≥ 3, both costs (Theorem 2) | [OAMD.MajorityOnly.achievable](lean/Main.lean#L2813) (line 2813) |
| 4 − 3/m is the least such number if and only if 4 does not divide m ≥ 3, both costs (Theorem 2) | [OAMD.MajorityOnly.optimal_iff](lean/Main.lean#L2819) (line 2819) |
| V(4) = 29/9, both costs (Theorem 2) | [OAMD.MajorityOnly.optimal_four](lean/Main.lean#L2843) (line 2843) |
| A tournament that contains the majority relation, ties broken by numbers (Section 4.1) | [OAMD.MajorityOnly.brk](lean/Main.lean#L1686) (line 1686), [OAMD.MajorityOnly.brk_tournament](lean/Main.lean#L1700) (line 1700), [OAMD.MajorityOnly.brk_half](lean/Main.lean#L1720) (line 1720) |
| Path bounds for the median (Section 4.1) | [OAMD.MajorityOnly.walk_cost](lean/Main.lean#L1526) (line 1526), [OAMD.MajorityOnly.median_of_tsol](lean/Main.lean#L1630) (line 1630) |
| Path bounds for the total distance (Section 4.1) | [OAMD.MajorityOnly.step_sum](lean/Main.lean#L1542) (line 1542), [OAMD.MajorityOnly.walk_sum](lean/Main.lean#L1660) (line 1660), [OAMD.MajorityOnly.total_of_tsol](lean/Main.lean#L1670) (line 1670) |
| Near arrows, the base ranking and the pairs of voters (Section 4.2) | [OAMD.MajorityOnly.Near](lean/Main.lean#L1786) (line 1786), [OAMD.MajorityOnly.base](lean/Main.lean#L1753) (line 1753), [OAMD.MajorityOnly.r1](lean/Main.lean#L1790) (line 1790), [OAMD.MajorityOnly.r2](lean/Main.lean#L1797) (line 1797), [OAMD.MajorityOnly.pair_votes](lean/Main.lean#L1837) (line 1837) |
| The majority relation of the elections is T (Sections 4.3 and 4.4) | [OAMD.MajorityOnly.vote](lean/Main.lean#L1878) (line 1878), [OAMD.MajorityOnly.vote_maj](lean/Main.lean#L1896) (line 1896) |
| The metric for the median, and its median costs (Section 4.3) | [OAMD.MajorityOnly.layer_metric](lean/Main.lean#L661) (line 661), [OAMD.MajorityOnly.vote_med](lean/Main.lean#L1925) (line 1925) |
| The two groups of voters and the metric for the total distance (Section 4.4) | [OAMD.MajorityOnly.big](lean/Main.lean#L1986) (line 1986), [OAMD.MajorityOnly.fld](lean/Main.lean#L2041) (line 2041), [OAMD.MajorityOnly.vote_tot](lean/Main.lean#L2046) (line 2046) |
| From the inequalities for all layers to part (c) (Sections 4.3 and 4.4) | [OAMD.MajorityOnly.tsol_of_layers](lean/Main.lean#L2105) (line 2105) |
| Covering, the payoff S and reaching candidates (Section 5.1) | [OAMD.MajorityOnly.Cov](lean/Main.lean#L90) (line 90), [OAMD.MajorityOnly.S](lean/Main.lean#L97) (line 97), [OAMD.MajorityOnly.Reach](lean/Main.lean#L438) (line 438), [OAMD.MajorityOnly.S_le_gain](lean/Main.lean#L1153) (line 1153) |
| Facts (i) and (ii) (Section 5.1) | [OAMD.MajorityOnly.S_col](lean/Main.lean#L144) (line 144), [OAMD.MajorityOnly.S_anti](lean/Main.lean#L158) (line 158) |
| Key lemma (Section 5.1) | [OAMD.MajorityOnly.exists_reply](lean/Main.lean#L441) (line 441) |
| The minimax theorem in the two forms used | [OAMD.MajorityOnly.minimax](lean/Main.lean#L506) (line 506), [OAMD.MajorityOnly.minimax_strict](lean/Main.lean#L1175) (line 1175) |
| The bound 4 − 3/m for every tournament (Section 5.1) | [OAMD.MajorityOnly.key_lottery](lean/Main.lean#L2288) (line 2288), [OAMD.MajorityOnly.tsol_upper](lean/Main.lean#L2305) (line 2305) |
| The tool for lower bounds (Section 5.2) | [OAMD.MajorityOnly.lower_avg](lean/Main.lean#L2238) (line 2238), [OAMD.MajorityOnly.lower_model](lean/Main.lean#L2492) (line 2492) |
| Odd numbers of candidates (Section 5.3) | [OAMD.MajorityOnly.cycT](lean/Main.lean#L2517) (line 2517), [OAMD.MajorityOnly.cl](lean/Main.lean#L2531) (line 2531), [OAMD.MajorityOnly.lower_odd](lean/Main.lean#L2558) (line 2558) |
| Six, ten, fourteen, … candidates (Section 5.4) | [OAMD.MajorityOnly.pairT](lean/Main.lean#L2572) (line 2572), [OAMD.MajorityOnly.pl](lean/Main.lean#L2595) (line 2595), [OAMD.MajorityOnly.lower_pairs](lean/Main.lean#L2625) (line 2625) |
| Four candidates (Section 5.5) | [OAMD.MajorityOnly.cert4](lean/Main.lean#L2769) (line 2769), [OAMD.MajorityOnly.cert4_ok](lean/Main.lean#L2781) (line 2781), [OAMD.MajorityOnly.upper_four](lean/Main.lean#L2783) (line 2783), [OAMD.MajorityOnly.T4](lean/Main.lean#L2788) (line 2788), [OAMD.MajorityOnly.d4](lean/Main.lean#L2795) (line 2795), [OAMD.MajorityOnly.lower_four](lean/Main.lean#L2797) (line 2797) |
| A tournament in which some candidate cannot reach another (Section 6, Step A) | [OAMD.MajorityOnly.tsol_top](lean/Main.lean#L2337) (line 2337) |
| The second player needs all candidates (Section 6, Step B) | [OAMD.MajorityOnly.reply_zero](lean/Main.lean#L1213) (line 1213) |
| Equality in the key lemma (Section 6, Step C) | [OAMD.MajorityOnly.starS](lean/Main.lean#L765) (line 765), [OAMD.MajorityOnly.pairS](lean/Main.lean#L815) (line 815), [OAMD.MajorityOnly.tripleS](lean/Main.lean#L891) (line 891), [OAMD.MajorityOnly.peelS](lean/Main.lean#L984) (line 984) |
| Balanced pairs, and the contradiction if 4 divides m (Section 6, Step D) | [OAMD.MajorityOnly.Special](lean/Main.lean#L1269) (line 1269), [OAMD.MajorityOnly.special_of_tight](lean/Main.lean#L1312) (line 1312), [OAMD.MajorityOnly.reply_full](lean/Main.lean#L1443) (line 1443), [OAMD.MajorityOnly.Special.card_out](lean/Main.lean#L1493) (line 1493), [OAMD.MajorityOnly.Special.not_four](lean/Main.lean#L2419) (line 2419) |
| One bound below 4 − 3/m for each tournament, and for all of them (Section 6) | [OAMD.MajorityOnly.tsol_strict](lean/Main.lean#L2436) (line 2436), [OAMD.MajorityOnly.all_strict](lean/Main.lean#L2473) (line 2473) |
| Every assignment of distances to a nonempty finite set of voters has median costs (check of the definitions) | [OAMD.MajorityOnly.exists_medianCost](lean/Main.lean#L2849) (line 2849) |

## How to read the formal statements

- `rank v c` is the position of candidate `c` in the ranking of voter `v`. Smaller is better, and different candidates have different positions.
- `IsConsistentMetric rank d` lists the three conditions of Section 1: distances are not negative, the inequality for four distances, and consistency with the rankings.
- `IsMedianCost d med` says that `med c` is the least `r` such that more than half of the voters are within distance `r` of `c`.
- `SMaj rank a b` says that strictly more voters rank `a` above `b` than `b` above `a`.
- `MedianAchievable C D` and `TotalAchievable C D` are the statements (a) and (b). The rule `f` is chosen first. It assigns a lottery to every relation on `C`. The bound must hold for every nonempty finite set of voters, all rankings, all consistent metrics and every candidate `o`.
- `Walk T k a b` means that there is a path of `k` arrows from `a` to `b`. `dst T a b` is the length of a shortest path. If there is no path it is set to 0, so `TSol` also demands a path to every `o` from every candidate with positive probability.
- `optimal_iff` says for a finite set with `m ≥ 3` candidates: the number `4 - 3/m` is the least achievable `D` if and only if `4` does not divide `m`. With `achievable` this gives a smaller achievable `D` if `4` divides `m`. No formula is given for it.
- `optimal_four` says that `29/9` is the least achievable `D` for four candidates, for both costs.
- `gain T a b` is 3 minus twice the length of a shortest path. `Special T τ π` describes a tournament of balanced pairs: `π` exchanges the two members of a pair, and `τ` sends both to the head.
- `lean/Audit.lean` states Theorem 1, Theorem 2 and the existence of median costs in basic terms, without the definitions of this study, and derives them from the declarations above. There part (c) is stated with explicit lists of candidates as paths.

## Where the Lean proof differs from the text

- Section 4.2 uses two voters for each near arrow. The Lean proof uses two voters for every ordered pair of candidates. If the pair is not a near arrow, they have the base ranking and its reverse, which cancel.
- In Section 4.4 the distance of the voters in E is M = 2 + 2 max h. The Lean proof uses 2 plus twice the sum of all layers.
- In Section 4.2 all candidates that do not reach o are in one layer H. The Lean proof uses a number that is larger than all finite distances together.
- Section 5.4 needs g ≥ 3. The Lean lemma `lower_pairs` also covers g = 1, where it gives the true but weak bound 5/2 for two candidates.
- For the upper bound with four candidates the Lean proof uses a decision tree over the arrows, checked by the kernel, and not the three cases of Section 5.5.
- Section 6 argues by contradiction with an optimal strategy of the second player. The Lean proof shows that every mixed strategy of the second player has a reply with payoff larger than 3/m, and then uses a strict form of the minimax theorem. In Step D it counts the candidates whom a head beats outside its pair. Their number is even, because they come in pairs.

## What Lean does not check

- That the formal definitions match the wording of the cited papers. The AI system that prepared this edition compared them.
- That the inequality for `d` is equivalent to the existence of a metric on all voters and candidates. The paper arXiv:2612.20914v1 states this.
- These statements have a written argument only: the existence of the least number V(m) for m = 1, 2 and for multiples of 4 other than 4; the values V(1) = 1 and V(2) = 3; that one rule is good for both costs at once; the comparison of V(m) with the best guarantee D(m) of rules that see complete rankings; and the bound L(m) ≤ V(m) for the total distance.
- The values V(8) = 3.6190… and D(8) = 3019/835 are computed only. They are taken from OAMD-2026-0065.
- The example of Section 3. The program `tests/check.py` checks it in exact arithmetic. It also checks the numbers of Sections 5.3 to 5.5 for m ≤ 22, and the elections of Sections 4.3 and 4.4 for all tournaments with three and four candidates and for some random ones with five to seven.
- Novelty, credit and the text itself.
