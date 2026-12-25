# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| **Theorem 1**: for σ_X = r ≥ 1, σ_Y = 1, 0 < \|ϱ\| < 1, the formula holds if and only if 2r ≤ \|ϱ\|(1 + r²) | [OAMD.EarthMover.conjecture_iff](lean/Main.lean#L851) (line 851) |
| Theorem 1, below the threshold: eCor is strictly smaller than conjectured | [OAMD.EarthMover.eCor_lt_conjecture](lean/Main.lean#L794) (line 794) |
| Theorem 1 for equal variances | [OAMD.EarthMover.eCor_lt_equal_variances](lean/Main.lean#L803) (line 803) |
| Theorem 1, from the threshold on: the formula is true | [OAMD.EarthMover.eCor_eq_conjecture](lean/Main.lean#L808) (line 808) |
| **Theorem 2**, only the inequality "≥" | [OAMD.EarthMover.eCor_lower_bound](lean/Main.lean#L858) (line 858) |
| Definitions of eCov, eVar and eCor (Section 1) | [OAMD.EarthMover.eCov](lean/Main.lean#L629) (line 629), [OAMD.EarthMover.eVar](lean/Main.lean#L635) (line 635), [OAMD.EarthMover.eCor](lean/Main.lean#L638) (line 638) |
| The standard normal law, and the normal pair (Section 4) | [OAMD.EarthMover.stdNormal](lean/Main.lean#L341) (line 341), [OAMD.EarthMover.binormal](lean/Main.lean#L625) (line 625) |
| E\|ax + bz\| = m√(a² + b²), by invariance under rotations (Section 4) | [OAMD.EarthMover.rotation](lean/Main.lean#L443) (line 443), [OAMD.EarthMover.mean_abs_linear](lean/Main.lean#L505) (line 505) |
| Both marginals of the normal pair, and the smaller eVar (Section 4) | [OAMD.EarthMover.binormal_fst](lean/Main.lean#L644) (line 644), [OAMD.EarthMover.binormal_snd](lean/Main.lean#L649) (line 649), [OAMD.EarthMover.eVar_scaled](lean/Main.lean#L665) (line 665), [OAMD.EarthMover.eCor_binormal](lean/Main.lean#L675) (line 675) |
| (1), the threshold in terms of k | [OAMD.EarthMover.threshold_iff](lean/Main.lean#L54) (line 54) |
| Cost of the vertical plan (Section 4) | [OAMD.EarthMover.vertical_cost](lean/Main.lean#L709) (line 709), [OAMD.EarthMover.vertical_mem](lean/Main.lean#L722) (line 722) |
| Lemma 1, the lower bound (2) | [OAMD.EarthMover.coupling_lower_bound](lean/Main.lean#L114) (line 114), [OAMD.EarthMover.eCov_lower](lean/Main.lean#L761) (line 761) |
| Section 5, Step 1: the cycle of points | [OAMD.EarthMover.exists_cycle_pos](lean/Main.lean#L528) (line 528), [OAMD.EarthMover.exists_cycle](lean/Main.lean#L605) (line 605) |
| Section 5, Step 2: from points to mass | [OAMD.EarthMover.cycle_improves](lean/Main.lean#L177) (line 177), [OAMD.EarthMover.normal2_lower](lean/Main.lean#L468) (line 468), [OAMD.EarthMover.eCov_lt](lean/Main.lean#L733) (line 733) |
| Section 6, Step 1: a plan that moves all mass towards the line y = rx is optimal, with its cost | [OAMD.EarthMover.Toward](lean/Main.lean#L129) (line 129), [OAMD.EarthMover.toward_optimal](lean/Main.lean#L146) (line 146) |

## How to read the formal statements

- `binormal r ϱ` is the law of (r x, ϱ x + √(1 − ϱ²) z) for independent standard normal x and z. So X has standard deviation r and Y has standard
  deviation 1. The theorems assume r ≥ 1. The paper reduces all other cases to this one.
- `stdNormal` is the measure with density exp(−x²/2) on the line, divided by its total mass.
- `eCov P` is the infimum of the costs of all plans from P to the product of the two marginals of P. A plan is a measure on pairs of points with
  these two marginals. The cost is the integral of the Manhattan distance.
- Lean gives the value 0 to an integral that does not converge. This does not matter here, because every plan between two laws with finite means has a
  convergent cost. `lean/Audit.lean` states this for the plans in question, and also that the denominator of eCor is positive.
- `eVar μ` is defined as the mean of |x − x″| for independent x, x″ with law μ, which is Gini's mean difference.
- `lean/Audit.lean` restates the results without any definition of this study and derives them from the declarations above: the exact range, the strict
  inequality below the threshold, the case of equal variances, the inequality "≥" in Theorem 2, and the optimality of a plan that moves all mass towards the
  line. It also prints the axioms used.

## What Lean does not check

- **The inequality "≤" in Theorem 2.** It is a written proof: Strassen's theorem, the triangle lemma and the step for finite unions (Section 6).
  So Lean proves that the conjectured value is wrong below the threshold, but not what the exact value is there.
- That the formal definitions match those of the source. AI systems compared them with the source. No human has.
- That eCov(X, X) equals Gini's mean difference. This is Theorem 3.2 of the source.
- That the law called `binormal r ϱ` is the bivariate normal law with these standard deviations and this correlation. This is standard.
- The reduction of general means and standard deviations to the normalised case, and the cases ϱ = 0 and ϱ = ±1.
- The worked example, which `tests/check.py` checks with exact fractions, and the approximations in Section 2.
- The remarks in Section 7 on other distances, on Conjecture 2, on a change of one unit and on the bound in the source.
- The lower bound from the special case in Section 9, and the short proof of Theorem 1 from the duality theorem there. Lean checks Theorem 1 by the cycle.
- Novelty, credit and the text itself.
