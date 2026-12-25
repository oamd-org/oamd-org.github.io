# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| Utility and welfare (Section 1) | [OAMD.RandomDictator.util](lean/Main.lean#L30) (line 30), [OAMD.RandomDictator.welfare](lean/Main.lean#L34) (line 34) |
| Random dictatorship with a tie-breaking rule, and its expected welfare (Section 1) | [OAMD.RandomDictator.choice](lean/Main.lean#L39) (line 39), [OAMD.RandomDictator.rdWelfare](lean/Main.lean#L43) (line 43) |
| The proportional rule and p-RD (Section 1) | [OAMD.RandomDictator.approvers](lean/Main.lean#L52) (line 52), [OAMD.RandomDictator.propTie](lean/Main.lean#L56) (line 56), [OAMD.RandomDictator.fixedTie](lean/Main.lean#L60) (line 60) |
| Positions in [0,1], at least one approval per agent; "ratio at most ρ" (Section 1) | [OAMD.RandomDictator.Valid](lean/Main.lean#L63) (line 63), [OAMD.RandomDictator.Guarantee](lean/Main.lean#L67) (line 67) |
| **Theorem 1**: the ratio of the proportional rule is exactly 3/2 | [OAMD.RandomDictator.proportional_ratio](lean/Main.lean#L503) (line 503) |
| **Theorem 1**: no tie-breaking rule gives less than 3/2 | [OAMD.RandomDictator.any_tie_lower](lean/Main.lean#L495) (line 495) |
| **Theorem 2**: the ratio of p-RD is exactly ρ(p), for every p in [0,1] | [OAMD.RandomDictator.fixed_ratio](lean/Main.lean#L616) (line 616) |
| **Theorem 2**: ρ(1/2) = 2(2+√11)/7, and no p gives less | [OAMD.RandomDictator.fixed_half](lean/Main.lean#L621) (line 621), [OAMD.RandomDictator.fixed_best](lean/Main.lean#L630) (line 630) |
| **Proposition 3**: the proportional rule is strategyproof | [OAMD.RandomDictator.proportional_strategyproof](lean/Main.lean#L697) (line 697) |
| Section 4, 1−|a−b| as an integral over thresholds, and rounding | [OAMD.RandomDictator.K](lean/Main.lean#L225) (line 225), [OAMD.RandomDictator.integral_K](lean/Main.lean#L248) (line 248), [OAMD.RandomDictator.round](lean/Main.lean#L261) (line 261) |
| Section 4, counting agents by type and side; the formula for S_P | [OAMD.RandomDictator.mA](lean/Main.lean#L277) (line 277), [OAMD.RandomDictator.mC](lean/Main.lean#L281) (line 281), [OAMD.RandomDictator.card_eq](lean/Main.lean#L309) (line 309), [OAMD.RandomDictator.approvers_eq](lean/Main.lean#L302) (line 302), [OAMD.RandomDictator.rd_two_sides](lean/Main.lean#L328) (line 328) |
| Section 4, the reduction to two locations | [OAMD.RandomDictator.master](lean/Main.lean#L365) (line 365) |
| Section 5, nW ≤ ρ S_P for a fixed probability | [OAMD.RandomDictator.poly_fixed](lean/Main.lean#L183) (line 183), [OAMD.RandomDictator.fixed_upper](lean/Main.lean#L521) (line 521) |
| Section 6, the instances with k and m agents, and the limit | [OAMD.RandomDictator.fixed_instance](lean/Main.lean#L544) (line 544), [OAMD.RandomDictator.fixed_lower](lean/Main.lean#L576) (line 576) |
| Section 7, H ≥ 0 for d ≤ e and for d > e | [OAMD.RandomDictator.core_k3](lean/Main.lean#L71) (line 71), [OAMD.RandomDictator.core_small](lean/Main.lean#L86) (line 86), [OAMD.RandomDictator.core_large](lean/Main.lean#L122) (line 122) |
| Section 7, L ≥ 0, and the upper bound 3/2 | [OAMD.RandomDictator.poly_prop](lean/Main.lean#L157) (line 157), [OAMD.RandomDictator.proportional_upper](lean/Main.lean#L452) (line 452) |
| Sections 3 and 7, the six agents with ratio 3/2 | [OAMD.RandomDictator.lower_instance](lean/Main.lean#L475) (line 475) |
| Section 8, a lie cannot raise the probability of the wanted facility | [OAMD.RandomDictator.propTie_update_le](lean/Main.lean#L662) (line 662) |

## How to read the formal statements

- The two facilities are the Booleans `true` and `false`. For p-RD, `true` is facility 1.
- `Guarantee w ρ` says that on every finite set of agents the welfare of every facility at every point of [0,1] is at most ρ times the
  expected welfare. `IsLeast {ρ | Guarantee w ρ} c` says that c is the smallest such ρ. This is the approximation ratio.
- `Valid` requires positions in [0,1] and at least one approved facility for every agent. Every theorem on ratios and on lies assumes it.
- An instance without agents is allowed in Lean. Both sides are then 0, so it has no influence.
- In `any_tie_lower` the probability used on ties may depend on the approvals of all agents. The theorem `no_better_ties` in the audit file allows
  it to depend on the positions as well. In both, all dictators who approve both facilities use the same probability.
- In `proportional_strategyproof` one agent replaces position and approvals by any other position in [0,1] and any other approvals with at least one
  facility. The comparison uses the true position and the true approvals of that agent, and expected utility.
- `lean/Audit.lean` restates the theorems with its own definitions (`conjecture_7_3`, `no_better_ties`, `ratio_p_RD`, `best_p`, `truthful`) and derives them from
  the declarations above. It also prints the axioms used.

## What Lean does not check

- That the formal definitions match those of the source. AI systems compared them by reading both. No human has.
- That p = 1/2 is the only best probability. This is proved in the text only.
- That the ratio for p = 1/2 is a supremum that no instance attains. This is proved in the text only.
- The remark in Section 2 about a rule that draws a pair of an agent and a facility. It is proved in the text only.
- The remark in Section 8 about groups of agents who lie together. It is proved in the text only.
- The value of ρ(p) at p = 0 and p = 1, and the worked example with 50 agents. The program `tests/check.py` recomputes the example.
- Anything about rules that are not random dictatorships.
- Novelty, credit and the text itself.
