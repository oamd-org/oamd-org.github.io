# What Lean checks

Each row gives a claim of the paper and the Lean declarations that state or prove it. The audit file states the main theorems again, without the definitions of the proof file.

| Claim in the paper | Proof file | Audit file |
|---|---|---|
| Theorem 1, the bounds 0 ≤ det T_q(f) ≤ 1 for both classes and every q | [OAMD.Toeplitz.bounds](lean/Main.lean#L748) (line 748) | [audit_bounds](lean/Audit.lean#L9) (line 9) |
| Theorem 1 as a whole: the bounds, and every number in [0,1] is attained for q ≥ 2 | [OAMD.Toeplitz.conjecture](lean/Main.lean#L905) (line 905) | [audit_bounds](lean/Audit.lean#L9) (line 9) and [audit_attained](lean/Audit.lean#L20) (line 20) |
| Theorem 3 (b): the determinant is 1 exactly when a₂ = … = a_q = 0 | [OAMD.Toeplitz.upper_iff](lean/Main.lean#L754) (line 754) | [audit_upper](lean/Audit.lean#L33) (line 33) |
| Section 4, Step 5, last sentence: the bounds need only Re f(z)/z ≥ 1/2 | [OAMD.Toeplitz.bounds_of_re](lean/Main.lean#L740) (line 740) |  |
| Definition of the two classes (Section 1) | [OAMD.Toeplitz.StarlikeHalf](lean/Main.lean#L335) (line 335), [OAMD.Toeplitz.ConvexFn](lean/Main.lean#L340) (line 340) | written out in each statement |
| Coefficients and the matrix T_q(f) (Section 1) | [OAMD.Toeplitz.coeff](lean/Main.lean#L480) (line 480), [OAMD.Toeplitz.herm](lean/Main.lean#L484) (line 484) | written out in each statement |
| Step 1, Jack's lemma | [OAMD.Toeplitz.boundary](lean/Main.lean#L119) (line 119), [OAMD.Toeplitz.jack](lean/Main.lean#L173) (line 173) |  |
| Step 2, Re f(z)/z > 1/2 | [OAMD.Toeplitz.starlike_re](lean/Main.lean#L382) (line 382) |  |
| Step 3, convex functions are starlike of order 1/2 | [OAMD.Toeplitz.convex_starlike](lean/Main.lean#L426) (line 426) |  |
| Step 4, T_q(f) is positive semidefinite | [OAMD.Toeplitz.quad_nonneg](lean/Main.lean#L647) (line 647), [OAMD.Toeplitz.herm_posSemidef](lean/Main.lean#L711) (line 711) |  |
| Step 5, 0 ≤ det ≤ product of the diagonal, in place of the inequality of the means | [OAMD.Toeplitz.det_mem](lean/Main.lean#L50) (line 50) |  |
| Section 6, part (b), the case of equality for matrices | [OAMD.Toeplitz.det_diag](lean/Main.lean#L241) (line 241) |  |
| Step 6, the functions z/(1 − tz) and the intermediate values | [OAMD.Toeplitz.disk_convex](lean/Main.lean#L840) (line 840), [OAMD.Toeplitz.disk_herm](lean/Main.lean#L867) (line 867), [OAMD.Toeplitz.attained](lean/Main.lean#L877) (line 877) |  |

## How the statements are set up

- A function is a map f from ℂ to ℂ that is complex differentiable on the open unit disk, with f(0) = 0 and f′(0) = 1. Its values outside the disk do not matter.
- The coefficient aₙ is the n-th iterated derivative at 0 divided by n!.
- Starlike of order 1/2 means Re(z f′(z)/f(z)) > 1/2 for all z ≠ 0 in the disk. In Lean a quotient with denominator 0 is 0. So a zero of f at some z ≠ 0 would violate the condition, and f(z) ≠ 0 is included.
- Convex means f′(z) ≠ 0 and Re(1 + z f″(z)/f′(z)) > 0 in the disk. Here f′(z) ≠ 0 is written out, because the convention for quotients would hide it.
- Rows and columns are counted from 0. The entry in row i and column j is a₍ⱼ₋ᵢ₊₁₎ for i ≤ j and the complex conjugate of a₍ᵢ₋ⱼ₊₁₎ for i > j. This is the matrix of Section 1.
- The determinant is a complex number. In Lean's order on ℂ, 0 ≤ w means that w is real and not negative. So `audit_bounds` also says that the determinant is real.
- `audit_bounds` and `audit_upper` hold for q = 0 and q = 1 too. There the determinant is 1. `audit_attained` needs q ≥ 2.
- `audit_attained` gives one function that satisfies both conditions. So neither class is empty, and the bounds cannot be improved in either class.

## What Lean does not check

- Theorem 2, the sharp bounds for functions of order α, and all of Section 5.
- Theorem 3 (a), the functions with equality on the left. For the determinant 0 Lean shows only that it occurs.
- The formula (1 − t²)^(q−1) in Step 6, the examples in Section 3, and the formula for det T₃(s_α) in Section 8.
- That the analytic conditions describe the maps onto convex and starlike regions. This is classical.
- That the statements match the wording of the source. An AI system compared them with the conjecture as quoted in the paper of 2023. No human has.
- The program `tests/check.py` tests Theorem 2 and the examples in floating-point and exact arithmetic. That is not a proof.
- Novelty, credit and the text itself.
