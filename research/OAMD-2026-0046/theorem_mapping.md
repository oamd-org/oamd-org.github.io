# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it. A state is (x, y, z, w) with the newest term w last. R is the region x ≥ w ≥ y ≥ z ≥ 0.

| Claim in the paper | Lean declaration |
|---|---|
| The map F (Section 1) | [OAMD.MaxFour.F](lean/Main.lean#L24) (line 24) |
| The two earlier integrals V₁ and V₂ | [OAMD.MaxFour.V1](lean/Main.lean#L28) (line 28), [OAMD.MaxFour.V2](lean/Main.lean#L33) (line 33) |
| The level of a block, and V₃ (Section 3) | [OAMD.MaxFour.run3](lean/Main.lean#L39) (line 39), [OAMD.MaxFour.V3](lean/Main.lean#L43) (line 43) |
| The region R | [OAMD.MaxFour.Region](lean/Main.lean#L990) (line 990) |
| (a) V₃ is continuous on ℝ⁴ | [OAMD.MaxFour.V3_continuous](lean/Main.lean#L778) (line 778) |
| (a) V₃(F(p)) = V₃(p) for every p | [OAMD.MaxFour.V3_invariant](lean/Main.lean#L528) (line 528) |
| Ten blocks fail at (90, 100, 40, 0) (Section 5) | [OAMD.MaxFour.ten_not_enough](lean/Main.lean#L1052) (line 1052) |
| (b) The values V₁ = x, V₂ = x + w − z, V₃ = max{z, x − w} on R | [OAMD.MaxFour.V1_value](lean/Main.lean#L724) (line 724), [OAMD.MaxFour.V2_value](lean/Main.lean#L733) (line 733), [OAMD.MaxFour.V3_value](lean/Main.lean#L674) (line 674) |
| (b) The image of R₁ under (V₁, V₂, V₃) is exactly the set a < b, b + c < 2a, 2a − b < 2c | [OAMD.MaxFour.image_open_piece](lean/Main.lean#L1026) (line 1026) |
| (b) Every (a, b, c) in that set is a value at a point with x > w > y > z > 0 | [OAMD.MaxFour.independent](lean/Main.lean#L787) (line 787) |
| (c) A continuous first integral does not depend on y on R | [OAMD.MaxFour.no_fourth](lean/Main.lean#L938) (line 938) |
| (c) The formula for z ≥ x − w | [OAMD.MaxFour.function_of_three](lean/Main.lean#L965) (line 965) |
| (c) The formula for z ≤ x − w | [OAMD.MaxFour.function_of_three'](lean/Main.lean#L975) (line 975) |
| (c) At each point of R, H agrees with one of two continuous functions of V₁, V₂, V₃ | [OAMD.MaxFour.two_graphs](lean/Main.lean#L995) (line 995) |
| (c) No independent fourth: for a continuous first integral H the values of (V₁, V₂, V₃, H) on R contain no nonempty open subset of ℝ⁴ | [OAMD.MaxFour.no_independent_fourth](lean/Main.lean#L1008) (line 1008) |
| V₁ and V₂ are first integrals (known) | [OAMD.MaxFour.V1_invariant](lean/Main.lean#L744) (line 744), [OAMD.MaxFour.V2_invariant](lean/Main.lean#L759) (line 759) |
| Decreasing starts have period 11 (known, Section 7) | [OAMD.MaxFour.decreasing_periodic](lean/Main.lean#L1061) (line 1061) |
| Step 1, a low term forces a high block | [OAMD.MaxFour.below](lean/Main.lean#L100) (line 100) |
| Step 2, high blocks come back | [OAMD.MaxFour.persist_pos](lean/Main.lean#L108) (line 108), [OAMD.MaxFour.persist](lean/Main.lean#L461) (line 461) |
| Section 6, relations 1 to 4 | [OAMD.MaxFour.swap](lean/Main.lean#L841) (line 841), [OAMD.MaxFour.t3](lean/Main.lean#L627) (line 627), [OAMD.MaxFour.t2](lean/Main.lean#L642) (line 642), [OAMD.MaxFour.t1](lean/Main.lean#L656) (line 656) |
| Section 6, a continuous function with two periods of irrational ratio is constant | [OAMD.MaxFour.periodic_const](lean/Main.lean#L801) (line 801) |
| Section 6, the case where x/(w − z) is irrational | [OAMD.MaxFour.const_of_good](lean/Main.lean#L845) (line 845) |

## The audit file

`lean/Audit.lean` restates the main results and derives them from the declarations above. The first three statements do not use the definitions of `lean/Main.lean`.
The file also prints the axioms on which the main theorems depend.

| Statement | Place |
|---|---|
| (a) for any real sequence that obeys the recurrence, with V₃ written out | [example](lean/Audit.lean#L9) (line 9) |
| (c), independence of y, with the map and the region written out | [example](lean/Audit.lean#L42) (line 42) |
| (a), (b) and (c) together: a continuous first integral V exists such that (V₁, V₂, V) takes every value in the open set, and no continuous first integral H gives values (V₁, V₂, V, H) on R that contain a nonempty open subset of ℝ⁴. V₁, V₂ and R are written out | [example](lean/Audit.lean#L53) (line 53) |
| The open set in (b) is not empty | [example](lean/Audit.lean#L75) (line 75) |
| V₃(5, 2, 1, 3) = 2, the worked example | [example](lean/Audit.lean#L78) (line 78) |
| The two formulas in (c) agree where z = x − w | [example](lean/Audit.lean#L83) (line 83) |

## How to read the formal statements

- `V3` takes the maximum over j = 0, ..., 10 of the level of the first three entries of the j-th iterate of `F`. In the paper the blocks are numbered from 1 to 11.
- `independent` and `image_open_piece` state only which values occur. They do not mention functional independence.
- The name `no_fourth` belongs to the statement that `H` does not depend on y. The statement that there is no independent fourth is `no_independent_fourth`.
- Some comments in the Lean files are too strong, but the theorems are right. The comment above `independent` says that no relation R(V₁, V₂, V₃) = 0 holds on the set. In fact such a relation can hold, but only if R is 0 at all values in the open set. The heading before part (c) and the comments above `no_fourth` and `no_independent_fourth` leave out the word "independent". Where a comment says "no open subset", a nonempty one is meant.
- In the theorems for part (c), `H` is continuous on all of ℝ⁴ and invariant at every point. The lemmas for relations 1 to 4 need only the invariance. The conclusion is about points of R only.

## What Lean does not check

- That (V₁, V₂, V₃) maps every nonempty open part of R₁ and of R₂ onto a set with an interior point. The paper gives the short argument by rank. For R₂ only the values are checked.
- That fewer than ten blocks fail. The paper gives the argument.
- The remarks after the theorem on locally Lipschitz functions, on maps from an interval onto a cube, and on pairs of points with equal V₁, V₂, V₃ in different halves of R.
- That V₁ = V₂ = x on the set x > y > z > w > 0 (Section 7).
- That four independent first integrals exist near points of the set x > y > z > w > 0 (Section 7). Lean checks only the period 11.
- The comparison of V₃ with the smallest term and with the lower limit of the sequence, and the failure of continuity of the lower limit (Section 7).
- The period 97 of the two orbits in Section 4 and that they have no state in common. The program `tests/check.py` computes this exactly.
- Anything about the Lyness map.
- The wording of the source, the abstract of He's record, novelty, credit and the text itself.
