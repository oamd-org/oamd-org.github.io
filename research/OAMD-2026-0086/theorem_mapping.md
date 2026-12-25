# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| Inequality (2) of Step 1 | [OAMD.RatioOrder.ratio_le](lean/Main.lean#L33) (line 33) |
| Inequality (3) of Step 1 | [OAMD.RatioOrder.prod_le](lean/Main.lean#L54) (line 54) |
| Step 2, for two arbitrary pairs of positive terms, with both strict statements | [OAMD.RatioOrder.contr](lean/Main.lean#L186) (line 186) |
| Theorem, part 1: the distance between any two positive solutions never increases | [OAMD.RatioOrder.contraction](lean/Main.lean#L497) (line 497) |
| Step 3, strict decrease in two steps, when one of the two solutions is the equilibrium | [OAMD.RatioOrder.V_G_lt](lean/Main.lean#L345) (line 345) |
| Step 4, from the strict decrease to convergence | [OAMD.RatioOrder.lasalle](lean/Main.lean#L76) (line 76) |
| Theorem, part 2: attraction of all positive solutions, and stability | [OAMD.RatioOrder.global_stability](lean/Main.lean#L536) (line 536) |
| Theorem, part 2: there is no second positive equilibrium | [OAMD.RatioOrder.unique_equilibrium](lean/Main.lean#L550) (line 550) |
| Theorem, part 3: a positive equilibrium exists for α, B > 0 | [OAMD.RatioOrder.exists_eq](lean/Main.lean#L448) (line 448) |
| Theorem, part 3: nonnegative starting values, for α, A, B > 0 (existence, attraction and stability together) | [OAMD.RatioOrder.global_stability_nonneg](lean/Main.lean#L561) (line 561) |
| Corollary, #11 with A < α: the whole of Conjecture 12.1 | [OAMD.RatioOrder.equation11_stable](lean/Main.lean#L646) (line 646) |
| Corollary, #14 for all α, A > 0: Conjecture 3.7 | [OAMD.RatioOrder.equation14](lean/Main.lean#L630) (line 630) |
| Corollary, #22 for all α, β > 0: Conjecture 11.1 | [OAMD.RatioOrder.equation22](lean/Main.lean#L658) (line 658) |
| Corollary, #1 for all α > 0: Conjecture 2.2 | [OAMD.RatioOrder.equation1](lean/Main.lean#L665) (line 665) |
| Corollary, #7 for all β > 0: Conjecture 8.1 | [OAMD.RatioOrder.equation7](lean/Main.lean#L673) (line 673) |
| Corollary, #25 for α ≤ γ | [OAMD.RatioOrder.equation25](lean/Main.lean#L683) (line 683) |
| Corollary, #27 for βA ≤ α | [OAMD.RatioOrder.equation27](lean/Main.lean#L691) (line 691) |
| Corollary, #30 for β/B ≤ α/A ≤ 1 | [OAMD.RatioOrder.equation30](lean/Main.lean#L700) (line 700) |

## How to read the formal statements

- The coefficients α, β, γ, A, B, C are called `a`, `b`, `g`, `A`, `B`, `C`. A solution is a function `x` on the numbers 0, 1, 2, …, so the starting values
  are `x 0` and `x 1`, and the recurrence reads `x (n + 2) = …`. The source starts at −1.
- `F` is the right-hand side of the recurrence with the newer term first. `Good` collects the conditions of the theorem.
- An equilibrium `e` is a positive number with `F … e e = e`, written out as a fraction in the main statements.
- Lean divides by zero without an error, with the value 0. In all main statements the denominators are positive, because the terms are positive or because `A > 0`.
- "Has a finite limit" is the statement that some `e > 0` exists to which the solution converges.
- `Audit.lean` restates the main Lean theorems without using any definition of this study. It also shows on one example that the conditions can be met.

## Not checked by Lean

- Strict decrease of the distance in two steps for two arbitrary solutions. Only the case in which one of them is the equilibrium is a Lean theorem.
- For #1, #7, #14, #22, #25, #27 and #30: that the limit is the equilibrium, the same for all solutions, and that it is stable. The Lean theorems for these equations state only that each solution has a positive limit. The rest follows by inserting the coefficients into the general theorem.
- Section 5: the origin of the distance, and the proof that the first three conditions cannot be weakened for it.
- The worked example of Section 3. The script `tests/check.py` recomputes it with exact fractions.
- That the formal statements say what the source says, all statements about the literature, and novelty.
