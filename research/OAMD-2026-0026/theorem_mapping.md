# What Lean checks

Each row gives a claim of the text and the Lean declaration that states or proves it.

| Claim in the text | Lean declaration |
|---|---|
| The uniform law on [−1,1], as Lebesgue measure conditioned on the interval | [OAMD.FourNodes.unif](lean/Main.lean#L1046) (line 1046) |
| The event: moments of orders 1, 2, 3 within ε/√4 of the integrals of x, x², x³ (Section 1) | [OAMD.FourNodes.Match](lean/Main.lean#L1074) (line 1074) |
| The probability p(ε) (Section 2) | [OAMD.FourNodes.p](lean/Main.lean#L1078) (line 1078) |
| The true moments are 0, 1/3, 0 and √4 = 2, so the event is the one written in Section 2 | [OAMD.FourNodes.moment](lean/Main.lean#L1057) (line 1057), [OAMD.FourNodes.mem_Match](lean/Main.lean#L1080) (line 1080) |
| **Theorem**, both bounds, for all 0 < ε ≤ 1/100 | [OAMD.FourNodes.four_nodes](lean/Main.lean#L1154) (line 1154) |
| Corollary, part 1: explicit error for 0 < ε ≤ 1/100, and O(ε⁴ log(1/ε)) as ε → 0 | [OAMD.FourNodes.four_nodes_error](lean/Main.lean#L1167) (line 1167), [OAMD.FourNodes.four_nodes_isBigO](lean/Main.lean#L1188) (line 1188) |
| Corollary, part 2 | [OAMD.FourNodes.four_nodes_limit](lean/Main.lean#L1208) (line 1208) |
| Corollary, part 3 | [OAMD.FourNodes.four_nodes_leading](lean/Main.lean#L1237) (line 1237), [OAMD.FourNodes.four_nodes_unbounded](lean/Main.lean#L1253) (line 1253) |
| Λ(ε) > 0 for 0 < ε ≤ 1/100, so the lower bound is not vacuous | [OAMD.FourNodes.lam_pos](lean/Main.lean#L956) (line 956) |
| p(ε) is a four-dimensional volume divided by 16 (used in Section 4) | [OAMD.FourNodes.p_volume](lean/Main.lean#L1263) (line 1263), [OAMD.FourNodes.pi_unif](lean/Main.lean#L1107) (line 1107) |
| With sum zero, the third power sum vanishes exactly for two opposite pairs (Section 2) | [OAMD.FourNodes.opposite_pairs](lean/Main.lean#L1281) (line 1281) |
| Step 1: the linear map, its effect on volume, and p(ε) = vol(S) | [OAMD.FourNodes.N](lean/Main.lean#L589) (line 589), [OAMD.FourNodes.vol_preimage](lean/Main.lean#L543) (line 543), [OAMD.FourNodes.preimage_N](lean/Main.lean#L1118) (line 1118), [OAMD.FourNodes.p_eq](lean/Main.lean#L1147) (line 1147) |
| Step 2: the cube imposes nothing | [OAMD.FourNodes.support](lean/Main.lean#L294) (line 294) |
| Step 3: 48 pieces of equal volume | [OAMD.FourNodes.half](lean/Main.lean#L565) (line 565), [OAMD.FourNodes.chambers](lean/Main.lean#L648) (line 648) |
| Step 4: the coordinates (y, t, a, σ) with factor 1/2, and the description of D by (1) and (2) | [OAMD.FourNodes.coord](lean/Main.lean#L76) (line 76), [OAMD.FourNodes.vol_D](lean/Main.lean#L818) (line 818), [OAMD.FourNodes.mem_D](lean/Main.lean#L846) (line 846) |
| Section 5: the bound on R | [OAMD.FourNodes.lin_part](lean/Main.lean#L340) (line 340) |
| Section 5: upper bound, pointwise and integrated over σ | [OAMD.FourNodes.upper](lean/Main.lean#L354) (line 354), [OAMD.FourNodes.inner_upper](lean/Main.lean#L896) (line 896) |
| Section 5: lower bound, pointwise and integrated over σ | [OAMD.FourNodes.lower](lean/Main.lean#L440) (line 440), [OAMD.FourNodes.inner_lower](lean/Main.lean#L924) (line 924) |
| Section 6: the closed form of I(E, β) | [OAMD.FourNodes.leading](lean/Main.lean#L229) (line 229), [OAMD.FourNodes.model](lean/Main.lean#L779) (line 779) |
| Section 6: the bounds for vol(S) | [OAMD.FourNodes.volS_upper](lean/Main.lean#L961) (line 961), [OAMD.FourNodes.volS_lower](lean/Main.lean#L1000) (line 1000) |

## How to read the formal statements

- `p e` is the measure of the event under the product of four copies of the uniform law. Independence is
  expressed by this product measure. The audit file adds a version for any four random variables whose joint law is that product.
- The logarithm is the natural logarithm. The name `lam e` stands for Λ(ε).
- In Lean the four points are numbered 0 to 3, and the new coordinates are stored in the order d, c, b, a. The letter `s` in
  `coord`, `mem_D`, `upper` and `lower` is the σ of the text.
- `lean/Audit.lean` restates the theorem, the explicit error bound for the four-dimensional volume, the random-variable version, all the limits and
  the positivity of the lower bound in terms of Mathlib only, without the definitions of this study, and derives them from the declarations above.

## What Lean does not check

- The consequence that the moment vector has no density bounded near the target (Section 2). Lean checks the limit it follows from.
- The explanation of near misses and the unit-square model in Section 1.
- The formula for the third power sum as a displayed identity in Section 2. It is a step inside the proof of `opposite_pairs`. The remaining condition u² + v² = 2/3 is written only.
- The decimal numbers in the worked example, and both numerical checks in `tests/`.
- Everything in Section 8: the comparison with the known density, the short derivation from it and the remark on saddle points.
- That the formal definitions match the wording of the source. AI systems compared them by reading both. No human has.
- Novelty, credit and the text itself.
