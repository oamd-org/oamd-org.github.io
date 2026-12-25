# What Lean checks

Each row gives a claim of the paper and the Lean declarations that state or prove it. Names that begin with `OAMD.HunterAudit` are in the
statement file `lean/Audit.lean`. It defines h_j, critical points, slopes and second derivatives again from scratch and derives the main statements for them.

| Claim in the paper | Lean declaration |
|---|---|
| Definition of h_j, by the recursion over the entries (Section 1) | [OAMD.Hunter.hom](lean/Main.lean#L49) (line 49), [OAMD.HunterAudit.h](lean/Audit.lean#L14) (line 14) |
| The number L, the function Φ and the slope δ (Section 3) | [OAMD.Hunter.poly](lean/Main.lean#L54) (line 54), [OAMD.Hunter.delta](lean/Main.lean#L57) (line 57), [OAMD.HunterAudit.slope](lean/Audit.lean#L47) (line 47) |
| Critical point on the unit sphere (Section 3) | [OAMD.Hunter.Stationary](lean/Main.lean#L1091) (line 1091), [OAMD.HunterAudit.CriticalPoint](lean/Audit.lean#L42) (line 42) |
| A list with three values, multiplicities A, B, C ≥ 1, and h_{2k−1}(z,x) = Lz at the three values | [OAMD.Hunter.Crit](lean/Main.lean#L314) (line 314) |
| Critical points satisfy these three equations with L = 2k h_{2k}(x) (Section 5, Step 2) | [OAMD.Hunter.critical](lean/Main.lean#L1156) (line 1156), [OAMD.HunterAudit.toCrit](lean/Audit.lean#L86) (line 86) |
| Difference formula and Euler's identity (Step 1) | [OAMD.Hunter.peel](lean/Main.lean#L60) (line 60), [OAMD.Hunter.eulerSum](lean/Main.lean#L153) (line 153) |
| Positive power sums make all h_j positive, in the form used here (Step 1) | [OAMD.Hunter.allPositive](lean/Main.lean#L487) (line 487) |
| Hunter's theorem: h_{2j} is positive away from the origin | [OAMD.Hunter.positive](lean/Main.lean#L246) (line 246) |
| h_{2k−3}(y) = 0, h_{2k−2}(y) = L, δ = F′Q, and part 1 of Theorem 1 (Step 2) | [OAMD.Hunter.Crit.vanish](lean/Main.lean#L356) (line 356), [OAMD.Hunter.Crit.multiplier](lean/Main.lean#L359) (line 359), [OAMD.Hunter.Crit.slopes](lean/Main.lean#L367) (line 367), [OAMD.Hunter.Crit.signs](lean/Main.lean#L373) (line 373) |
| The formula for the slopes (Step 3) | [OAMD.Hunter.Crit.slopeLaw](lean/Main.lean#L400) (line 400) |
| The differential equation for Q (Step 4) | [OAMD.Hunter.Crit.flow](lean/Main.lean#L448) (line 448) |
| The slope sum as one value (Step 5) | [OAMD.Hunter.Crit.residue](lean/Main.lean#L694) (line 694), [OAMD.Hunter.Crit.residueQ](lean/Main.lean#L727) (line 727) |
| Reflection x → −x, and a < 0 < b < θ < c (Step 6) | [OAMD.Hunter.Crit.reflect](lean/Main.lean#L848) (line 848), [OAMD.Hunter.Crit.order](lean/Main.lean#L540) (line 540) |
| Degree six: h₁(y) ≥ 0 for every B (Step 7) | [OAMD.Hunter.Crit.firstNonneg](lean/Main.lean#L741) (line 741) |
| |a| > c when B ≤ 2k−2 (Step 8) | [OAMD.Hunter.Crit.farther](lean/Main.lean#L567) (line 567) |
| The function J and its derivative; G(θ) < 0 (Step 8) | [OAMD.Hunter.Crit.bump](lean/Main.lean#L614) (line 614), [OAMD.Hunter.Crit.bumpDeriv](lean/Main.lean#L617) (line 617), [OAMD.Hunter.Crit.cubicNeg](lean/Main.lean#L656) (line 656) |
| Strict inequality for σ > 0 (Steps 7 and 8) | [OAMD.Hunter.Crit.strictRight](lean/Main.lean#L778) (line 778) |
| σ = 0 exactly when b = 0; then a = −c, A = C and equality (Step 9) | [OAMD.Hunter.Crit.centre](lean/Main.lean#L861) (line 861), [OAMD.Hunter.Crit.symmetric](lean/Main.lean#L881) (line 881), [OAMD.Hunter.Crit.attained](lean/Main.lean#L906) (line 906) |
| **Theorem 1** | [OAMD.Hunter.Crit.sharp](lean/Main.lean#L960) (line 960), [OAMD.HunterAudit.sharp](lean/Audit.lean#L128) (line 128) |
| The constant of Theorem 1 is attained in every degree 2k ≥ 6, by the list (−r, 0, r) with r² = 1/2 (Section 3) | [OAMD.HunterAudit.symmetricPoint](lean/Audit.lean#L316) (line 316), [OAMD.HunterAudit.constantAttained](lean/Audit.lean#L339) (line 339) |
| Pattern (ii) as the source states it: B = 1, A ≠ C, strict inequality | [OAMD.HunterAudit.prediction](lean/Audit.lean#L154) (line 154) |
| **Theorem 2**, the bound for Δ and the case of equality | [OAMD.Hunter.Crit.factor](lean/Main.lean#L1170) (line 1170), [OAMD.HunterAudit.factor](lean/Audit.lean#L163) (line 163) |
| The form S on vectors that are constant on the three groups (Section 6) | [OAMD.Hunter.Crit.blockForm](lean/Main.lean#L1554) (line 1554) |
| Subtracting the component along x lowers S by M L τ² (Section 6) | [OAMD.Hunter.Crit.project](lean/Main.lean#L1581) (line 1581) |
| **Theorem 2**, a tangent vector v with S(v) < 0 | [OAMD.Hunter.Crit.saddle](lean/Main.lean#L1595) (line 1595), [OAMD.HunterAudit.saddle](lean/Audit.lean#L193) (line 193) |
| The point of Theorem 3, with the bounds for a and b (Section 7) | [OAMD.Hunter.point](lean/Main.lean#L1310) (line 1310) |
| **Theorem 3**, both inequalities | [OAMD.Hunter.vectorFails](lean/Main.lean#L1434) (line 1434), [OAMD.HunterAudit.vectorFails](lean/Audit.lean#L279) (line 279) |

## How to read the formal statements

- A point is a list of real numbers. In `Main.lean` the degree is written 2k = 2i+6 with i ≥ 0. In `Audit.lean` it is 2k with k ≥ 3.
- In `Audit.lean` a critical point is a list x of length one (sum of squares) such that, for every list v of the same number of entries orthogonal to x, the function
  t ↦ h_{2k}(x+tv) has derivative 0 at t = 0. The condition on the values is that x is a rearrangement of A copies of a, B copies of b and C copies of c.
- The slope is Mathlib's derivative of t ↦ h_{2k−1}(t,x) − 2k h_{2k}(x) t. The form S(v) is the second derivative of t ↦ h_{2k}(x+tv) at 0, minus 2k h_{2k}(x) times
  the sum of the squares of v.
- `OAMD.HunterAudit.sharp` assumes B ≤ 2k−2 or k = 3. For k ≥ 4 and B > 2k−2 the files do not prove the inequality. The signs of the slopes, the slope
  formula and the case b = 0 are proved for every B in `Main.lean`.
- In `OAMD.HunterAudit.vectorFails` the vector is written `[1, 1-(9+6-2), 1, 1, 1, 1, 1, 1, 1]`, so the reading of e_0 as the middle coordinate is visible in the statement.
- `OAMD.HunterAudit.constantAttained` shows that the hypotheses can be met in every degree 2k ≥ 6, by a list (−r, 0, r). Theorem 3 shows the same for
  unequal outer multiplicities in degree six.

## What Lean does not check

- That these definitions agree with those of the source, and that e_0 in the source means the middle coordinate.
- That a tangent vector v with S(v) < 0 excludes a local minimum. This is the standard second derivative test, written at the end of Section 6.
- Unit length only fixes the scale (Section 3).
- The probabilistic meaning of h_j in Section 1.
- The worked example in Section 4, except that (−1,0,1)/√2 is a critical point and attains the bound of Theorem 1. Lean proves this in every degree 2k ≥ 6.
- The approximate values in Theorem 3, the explanation why the vector fails, and the list of other failures (Section 7). The programs in `tests/` compute them.
- The computation at symmetric points in Section 8. `tests/check.py` confirms it exactly for r ≤ 5 and degrees 6 to 20.
- Every statement about minima, in particular Section 9, and Eriksson's theorems.
- Novelty, credit and the text itself.
