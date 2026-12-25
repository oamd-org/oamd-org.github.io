# What Lean checks

Each row gives a claim of the paper and the Lean declarations that state or prove it. The audit file states the main theorems again, without the definitions of the proof file.

| Claim in the paper | Proof file | Audit file |
|---|---|---|
| Part 1, the bound, in every real inner product space | [OAMD.FTL.regret_le](lean/Main.lean#L219) (line 219) | [audit_upper](lean/Audit.lean#L10) (line 10) |
| Part 2, the bound is the greatest regret for every n, for games in ℝⁿ⁺¹ | [OAMD.FTL.exact_regret](lean/Main.lean#L563) (line 563) | [audit_exact](lean/Audit.lean#L30) (line 30) |
| Part 3, unique leaders and linear losses, for games in ℝⁿ⁺¹ | [OAMD.FTL.unique_leaders](lean/Main.lean#L583) (line 583) | [audit_unique_leaders](lean/Audit.lean#L46) (line 46) |
| Part 5, the size of Vₙ | [OAMD.FTL.V_bounds](lean/Main.lean#L608) (line 608) | [audit_size](lean/Audit.lean#L56) (line 56) |
| The number Vₙ (Section 2) | [OAMD.FTL.V](lean/Main.lean#L144) (line 144) | written out in each statement |
| Section 4, Step 1: averages over later points | [OAMD.FTL.averages](lean/Main.lean#L52) (line 52) | |
| Section 4, Step 3: the first identity for T | [OAMD.FTL.T_succ](lean/Main.lean#L86) (line 86) | |
| Section 4, Step 3: T is at most mD²/2 | [OAMD.FTL.T_le](lean/Main.lean#L99) (line 99) | |
| Section 4, Step 4: summation by parts | [OAMD.FTL.abel](lean/Main.lean#L130) (line 130) | |
| Section 4, Steps 3 and 4 together | [OAMD.FTL.centroid_sum](lean/Main.lean#L148) (line 148) | |
| Section 5: the game on the simplex, with and without ties | [OAMD.FTL.simplex_run](lean/Main.lean#L417) (line 417) | |

## How the statements are set up

- Rounds are counted from 0 to n − 1. The point `x t` minimises the sum of the losses with numbers below `t`. For `t = 0` this sum is empty, so the first point is arbitrary.
- If several points minimise the sum, the statement allows any of them.
- The set of regrets in `audit_exact` contains the regret against every point `u` of `Q`, so its greatest element is also the greatest value of the largest regret.
- "Greatest element" (`IsGreatest`) says two things: some game has this regret, and no game has a larger one. So the statement is not empty.
- The number of rounds may be 0. Both sides are then 0.
- `audit_exact` writes the sum with terms √((k+2)/(2(k+1))) for k = 0, …, n − 1. This is the sum of the paper with k moved by one. `audit_upper` uses the form of the paper.

## What Lean does not check

- Part 4, the case of equality, and the remark in Section 8 that games in a dimension below n do not come arbitrarily close to the bound.
- That dimension n is enough in part 2. The formal game takes place in ℝⁿ⁺¹.
- That the bound is attained with linear losses. The proof of `exact_regret` uses them, but its statement speaks of convex losses only. The formal statement about linear losses is `audit_unique_leaders`.
- The worked example, the decimals of Vₙ and the comparison with PEPit. The program `tests/check.py` computes the decimals and the simplex game in floating-point arithmetic. It prints the value of the formula for M = 1, D = 1/2 and two rounds next to the number printed by PEPit, but does not run PEPit.
- That the formal definitions match the wording of the source. An AI system compared them with the source. No human has.
- Novelty, credit and the text itself.
