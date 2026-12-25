# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| The condition Kr(A) ≤ K (Section 1), with invertibility of z − A | [OAMD.KreissTwo.KreissBounded](lean/Main.lean#L813) (line 813) |
| Kr(A) and M(A) as least upper bounds (Section 1) | [OAMD.KreissTwo.IsKr](lean/Main.lean#L1052) (line 1052), [OAMD.KreissTwo.IsM](lean/Main.lean#L1054) (line 1054) |
| Stable matrices (Section 1) | [OAMD.KreissTwo.Stable](lean/Main.lean#L992) (line 992) |
| Step 0, from the norm bound to the determinant inequality | [OAMD.KreissTwo.det_of_lower](lean/Main.lean#L298) (line 298) |
| Step 0, from the determinant inequality to the norm bound | [OAMD.KreissTwo.lower_of_det](lean/Main.lean#L317) (line 317), [OAMD.KreissTwo.upper_of_det](lean/Main.lean#L333) (line 333) |
| Steps 1 and 2, the point z at which equality holds | [OAMD.KreissTwo.best_point](lean/Main.lean#L94) (line 94) |
| Steps 1 and 2, the bound for c from the resolvent at that point | [OAMD.KreissTwo.c2_bound](lean/Main.lean#L563) (line 563) |
| Step 3, inequality (3) for the exponential | [OAMD.KreissTwo.sp_exp](lean/Main.lean#L260) (line 260) |
| Step 3, the exponential as a combination of 1 and A | [OAMD.KreissTwo.exp_two](lean/Main.lean#L472) (line 472) |
| Step 4, the factorisation and inequality (4) | [OAMD.KreissTwo.final_scalar](lean/Main.lean#L103) (line 103), [OAMD.KreissTwo.final_real](lean/Main.lean#L355) (line 355) |
| Step 4, the upper bound when both eigenvalues have negative real part | [OAMD.KreissTwo.core](lean/Main.lean#L634) (line 634) |
| Step 5, the upper bound of Theorem 1 for all A | [OAMD.KreissTwo.upper](lean/Main.lean#L757) (line 757) |
| Step 6, the extremal matrix has Kr(A) ≤ K | [OAMD.KreissTwo.Aex](lean/Main.lean#L830) (line 830), [OAMD.KreissTwo.Aex_kreiss](lean/Main.lean#L847) (line 847) |
| Step 6, its exponential at π/2 and its norm (at least h) | [OAMD.KreissTwo.Aex_exp](lean/Main.lean#L924) (line 924), [OAMD.KreissTwo.Aex_norm](lean/Main.lean#L957) (line 957) |
| **Theorem 1**: the largest value of the norm is K + √(K² − 1) | [OAMD.KreissTwo.sharp_kreiss_two](lean/Main.lean#L970) (line 970) |
| Step 6, Kr(A) ≥ 1 | [OAMD.KreissTwo.one_le_of_kreiss](lean/Main.lean#L995) (line 995) |
| Step 6, the damped extremal matrix | [OAMD.KreissTwo.Ash](lean/Main.lean#L1028) (line 1028), [OAMD.KreissTwo.Ash_mem](lean/Main.lean#L1035) (line 1035), [OAMD.KreissTwo.Ash_exp](lean/Main.lean#L1044) (line 1044) |
| **Corollary 2** for complex matrices: the supremum is 2 and is not attained | [OAMD.KreissTwo.ratio_two](lean/Main.lean#L1064) (line 1064) |

## How to read the formal statements

- A matrix is a continuous linear map from ℂ² to itself, where ℂ² is `EuclideanSpace ℂ (Fin 2)`. The norm is the operator norm for the Euclidean length. Coordinates are numbered 0 and 1.
- `KreissBounded K A` says: for every z with positive real part, z − A is invertible and Re z · ‖(z − A)⁻¹‖ ≤ K. The invertibility has to be stated, because Mathlib gives the resolvent the value 0 where the inverse does not exist.
- `sharp_kreiss_two` says that K + √(K² − 1) is the greatest element of the set of all ‖exp(tA)‖ with `KreissBounded K A` and t ≥ 0. So it contains the upper bound and the fact that it is attained, for every K ≥ 1.
- `IsKr A K` and `IsM A M` say that K and M are the least upper bounds of the two sets in the definitions of Kr(A) and M(A). `ratio_two` speaks about all quotients M/K of such numbers for stable A. `Stable A` says that every point of the spectrum has negative real part, so z − A is invertible for Re z > 0.
- The first part of `ratio_two` says that 2 is the least upper bound of these quotients. This would be false if there were no quotients, so the statement is not empty. The second part says that every quotient is smaller than 2.
- `lean/Audit.lean` states Theorem 1 and both parts of Corollary 2 again with Mathlib notions only, and derives them from the declarations above.
- In Lean the eigenvalues are two numbers with the right sum and product. The quantity c² of the paper is expressed by the entries of the matrix. Step 3 is proved with inequalities for real exponentials and the cosine instead of an integral.

## What Lean does not check

- Theorem 3, the closed formula for Kr(A). It has a written proof only.
- Theorem 4 on general holomorphic functions. It has a written proof only.
- The inequality in the Lemma of Step 2 for general matrices. It is needed for Theorem 3. For the extremal matrix Lean proves the bound directly.
- That Kr(A) is equal to K for the extremal matrix. Lean has Kr(A) ≤ K, and equality follows from the upper bound.
- That real matrices suffice in Corollary 2. The matrices in Step 6 are real, but the Lean statement does not say so.
- The worked examples and the table in Section 3. The program `tests/check.py` computes them with floating-point numbers.
- Section 5 on Lyapunov certificates.
- The two short arguments in Section 7: the bound that follows from the theorem on powers, and the equality for one Möbius map.
- That the formal definitions match the wording of the source. An AI system compared them by reading both.
- Novelty, credit and the text itself.
