# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| **Theorem 1**: (Q) passes from d to dᵃ, 0 < a ≤ 1 | [OAMD.Quadruple.snowflake](lean/Main.lean#L757) (line 757) |
| **Theorem 2**: the four constants | [OAMD.Quadruple.quadruple_constants](lean/Main.lean#L789) (line 789) |
| The sets of ratios whose suprema are the four constants (Section 2) | [OAMD.Quadruple.KPow](lean/Main.lean#L531) (line 531), [OAMD.Quadruple.JPow](lean/Main.lean#L539) (line 539), [OAMD.Quadruple.KS0](lean/Main.lean#L547) (line 547), [OAMD.Quadruple.JS0](lean/Main.lean#L555) (line 555) |
| The class 𝒮₀ (Section 2) | [OAMD.Quadruple.InS0](lean/Main.lean#L242) (line 242) |
| The four triangle inequalities in (1) | [OAMD.Quadruple.tri](lean/Main.lean#L563) (line 563) |
| Exchanging the names of the points, so that B ≤ C and D ≤ A | [OAMD.Quadruple.relabel](lean/Main.lean#L222) (line 222) |
| h is concave for τ in 𝒮₀, and for powers | [OAMD.Quadruple.InS0.concave_sqrt](lean/Main.lean#L255) (line 255), [OAMD.Quadruple.concave_rpow](lean/Main.lean#L395) (line 395) |
| Increments of a concave function decrease; subadditivity | [OAMD.Quadruple.concave_incr](lean/Main.lean#L170) (line 170), [OAMD.Quadruple.concave_subadd](lean/Main.lean#L179) (line 179) |
| Step 1, all orders but one | [OAMD.Quadruple.easy_orders](lean/Main.lean#L186) (line 186) |
| Step 2, the upper bounds 4 and 2 | [OAMD.Quadruple.s0_bound](lean/Main.lean#L287) (line 287), [OAMD.Quadruple.s0_metric](lean/Main.lean#L579) (line 579), [OAMD.Quadruple.InS0.am_gm](lean/Main.lean#L329) (line 329) |
| Step 3, the Huber function is in 𝒮₀ | [OAMD.Quadruple.huber](lean/Main.lean#L341) (line 341), [OAMD.Quadruple.hasDerivAt_huber](lean/Main.lean#L343) (line 343), [OAMD.Quadruple.huber_inS0](lean/Main.lean#L365) (line 365) |
| Step 3, the four points and their ratios | [OAMD.Quadruple.dtab](lean/Main.lean#L665) (line 665), [OAMD.Quadruple.fourPoint](lean/Main.lean#L670) (line 670), [OAMD.Quadruple.huber_values](lean/Main.lean#L681) (line 681), [OAMD.Quadruple.s0_witness](lean/Main.lean#L689) (line 689) |
| Step 4 (a) and the bound for powers | [OAMD.Quadruple.power_bound](lean/Main.lean#L463) (line 463), [OAMD.Quadruple.power_metric](lean/Main.lean#L571) (line 571) |
| Step 4 (b), estimates (3) and (4) | [OAMD.Quadruple.mixed_rpow](lean/Main.lean#L53) (line 53), [OAMD.Quadruple.trapezoid_rpow](lean/Main.lean#L121) (line 121) |
| Step 4 (c), inequality (2) | [OAMD.Quadruple.extremal_ineq](lean/Main.lean#L409) (line 409) |
| Step 5, points on the line | [OAMD.Quadruple.line_points](lean/Main.lean#L588) (line 588) |
| K_α = 2 and J_α = 1 | [OAMD.Quadruple.KPow_isLUB](lean/Main.lean#L600) (line 600), [OAMD.Quadruple.JPow_isLUB](lean/Main.lean#L625) (line 625) |
| K = 4 and J = 2 for the class 𝒮₀ | [OAMD.Quadruple.KS0_isLUB](lean/Main.lean#L720) (line 720), [OAMD.Quadruple.JS0_isLUB](lean/Main.lean#L737) (line 737) |

## How to read the formal statements

- Everything is stated for actual metric spaces (`MetricSpace`). In Theorem 1 the space is arbitrary, and the four points need not be
  distinct. The sets behind the four constants use distinct points, as in the source.
- `IsLUB s c` says that c is the least upper bound of the set s. This is the supremum.
- 𝒮₀ is stated for functions on the real line, but only their values on [0, ∞) matter. The derivative at 0 is one-sided.
- The zero function is excluded in the two constants for 𝒮₀, because the ratio would be 0/0. In Lean this is a separate condition in the
  definitions of `KS0` and `JS0`, since `InS0` itself allows the zero function.
- In all four constants, (Q) is required for the four points in one given order, as in the source. In particular J = 2 for the class 𝒮₀ is proved in
  this reading only. If (Q) is required in every order, the value may be smaller.
- The metric spaces in the four sets are types in Lean's lowest universe. Four points suffice for each ratio, so nothing is lost.
- `lean/Audit.lean` restates both theorems without any definition of this study and derives them from the declarations above. It also
  prints the axioms used.

## What Lean does not check

- That the formal definitions match those of the source. AI systems compared them with the source. No human has.
- The formula that links (Q) to the Cauchy–Schwarz inequality.
- That dᵃ is again a metric. This is well known.
- The worked example and the example from Table 1 of the cited 2026 paper. The program `tests/check.py` checks them with exact fractions.
- That a function in 𝒮₀ other than the zero function is positive for all t > 0, so that no ratio has denominator 0. The paper proves this in
  Section 5. In Lean a quotient with denominator 0 is 0.
- The remark on (Q) in every order of the points. The program checks the formulas behind the example for K = 4 with exact fractions, and
  the ratio numerically. The value of J for the class 𝒮₀ in that
  reading is open here.
- The comparison with CAT(0) spaces, and results credited to others that the proof does not use.
- Novelty, credit and the text itself.
- The argument in Section 7 for exponents up to a₀ ≈ 0.8548.
