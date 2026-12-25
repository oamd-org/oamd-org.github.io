# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| The function φ (Section 2) | [OAMD.IsoscelesSine.phi](lean/Main.lean#L118) (line 118) |
| s(w, x), P_I(x) and c_B as an iterated infimum, as in the source (Section 1) | [OAMD.IsoscelesSine.sine](lean/Main.lean#L272) (line 272), [OAMD.IsoscelesSine.innerProjection](lean/Main.lean#L276) (line 276), [OAMD.IsoscelesSine.cBSource](lean/Main.lean#L282) (line 282) |
| **Theorem 1**, lower bound, in every real normed space | [OAMD.IsoscelesSine.profile_lower](lean/Main.lean#L124) (line 124) |
| **Theorem 1**, equality in ℝ² with the maximum norm, for every r > 0 | [OAMD.IsoscelesSine.profile_sharp](lean/Main.lean#L214) (line 214) |
| Theorem 1, in the form "φ(r) is the least value over all normed planes" | [OAMD.IsoscelesSine.profile_isLeast](lean/Main.lean#L256) (line 256) |
| **Theorem 2**: ½ is the least value of c_B over all normed planes | [OAMD.IsoscelesSine.cB_isLeast](lean/Main.lean#L629) (line 629) |
| **Theorem 2**: equality exactly for parallelograms | [OAMD.IsoscelesSine.cB_eq_half_iff](lean/Main.lean#L611) (line 611) |
| Each single value s(w, x) is larger than ½ | [OAMD.IsoscelesSine.half_lt_of_mem](lean/Main.lean#L313) (line 313) |
| **Corollary 3**, first bound | [OAMD.IsoscelesSine.dunkl_williams_linear](lean/Main.lean#L202) (line 202) |
| **Corollary 3**, second bound | [OAMD.IsoscelesSine.dunkl_williams_phi](lean/Main.lean#L192) (line 192) |
| Step 1: the inequalities (a), (b), (c) and the case t ≥ 1 | [OAMD.IsoscelesSine.basic_ineq](lean/Main.lean#L32) (line 32) |
| Steps 2 and 3: the two branches, for t ≥ 0 | [OAMD.IsoscelesSine.unit_lower](lean/Main.lean#L71) (line 71), [OAMD.IsoscelesSine.unit_lower_small](lean/Main.lean#L88) (line 88) |
| φ(r) > r/2 for r > 0 | [OAMD.IsoscelesSine.half_lt_phi_div](lean/Main.lean#L294) (line 294) |
| The bounds without normalisation (end of Section 5) | [OAMD.IsoscelesSine.iso_lower_phi](lean/Main.lean#L164) (line 164), [OAMD.IsoscelesSine.iso_lower](lean/Main.lean#L139) (line 139) |
| P_I(x) is not empty (Section 6) | [OAMD.IsoscelesSine.exists_isosceles](lean/Main.lean#L319) (line 319) |
| The iterated infimum equals one infimum over pairs | [OAMD.IsoscelesSine.cBSource_eq](lean/Main.lean#L381) (line 381) |
| c_B ≥ ½, and c_B ≤ ½ for parallelograms (Section 6) | [OAMD.IsoscelesSine.half_le_cB](lean/Main.lean#L401) (line 401), [OAMD.IsoscelesSine.cB_le_of_isometry](lean/Main.lean#L405) (line 405) |
| Equality case: the estimates with ε, the limit, the norm in the limit | [OAMD.IsoscelesSine.near_half](lean/Main.lean#L448) (line 448), [OAMD.IsoscelesSine.exists_limit](lean/Main.lean#L560) (line 560), [OAMD.IsoscelesSine.norm_of_limit](lean/Main.lean#L522) (line 522) |
| The identity in Section 7 | [OAMD.IsoscelesSine.angular_identity](lean/Main.lean#L179) (line 179) |

## How to read the formal statements

- A normed plane is a real normed space E with `Module.finrank ℝ E = 2`. In `profile_isLeast` and `cB_isLeast` the planes range over the types in Lean's lowest universe. The lower bounds `profile_lower` and `half_le_cB` have no such restriction.
- `cBSource` is an infimum over unit vectors x of an infimum over the set P_I(x). In Lean the infimum of an empty set of real numbers is 0. This does not matter here, because `exists_isosceles` shows that the sets are not empty in a plane.
- `Nonempty (E ≃ₗᵢ[ℝ] ℝ × ℝ)` says that there is a linear isometry from E onto ℝ × ℝ. The norm of ℝ × ℝ in Mathlib is the maximum norm. This is our formal version of "the unit circle is a parallelogram".
- `IsLeast` includes that the value is attained, so the statements are not vacuous.
- `phi` is defined with "if r ≤ 2 - √2". At r = 2 - √2 both formulas agree. For r ≥ 0 no division by zero occurs. In `dunkl_williams_phi` the hypothesis u + v ≠ 0 makes the quotient meaningful.
- `lean/Audit.lean` restates Theorems 1 and 2 and Corollary 3 without the definitions of this study and derives them from the declarations above.

## What Lean does not check

- Section 3: that the answer follows from the results of James and Mizuguchi, and the comparison of Theorem 1 with the inequalities of James and of Ji and Wu.
- That a plane is linearly isometric to ℝ² with the maximum norm exactly when its unit circle is a parallelogram.
- That the second bound of Corollary 3 is stronger than the Dunkl–Williams inequality for u ≠ ±v, and that this bound is best possible.
- The hexagonal norm in Section 8, and the numbers in the example of Section 4. The first is tested numerically in `tests/check.py`.
- That the formal definitions match the wording of the source. An AI system compared them with the source. No human has.
- Novelty, credit and the text itself.
