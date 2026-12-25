# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| Lower and upper Lipschitz bounds, squared, with distances up to sign (Section 1) | [OAMD.PhaseFrames.IsLower](lean/Main.lean#L34) (line 34), [OAMD.PhaseFrames.IsUpper](lean/Main.lean#L39) (line 39) |
| Optimal frame and tight frame (Section 1) | [OAMD.PhaseFrames.IsOptimal](lean/Main.lean#L44) (line 44), [OAMD.PhaseFrames.IsTight](lean/Main.lean#L49) (line 49) |
| Lemma 1 as a statement about sums of minima, in every dimension (Section 4) | [OAMD.PhaseFrames.isLower_iff](lean/Main.lean#L61) (line 61), [OAMD.PhaseFrames.isUpper_iff](lean/Main.lean#L81) (line 81) |
| Lemma 1, formula (1), for planar frames | [OAMD.PhaseFrames.lower_iff_val](lean/Main.lean#L816) (line 816) |
| The smaller eigenvalue of a symmetric 2 × 2 matrix and its unit vector | [OAMD.PhaseFrames.lam](lean/Main.lean#L703) (line 703), [OAMD.PhaseFrames.lam_le](lean/Main.lean#L717) (line 717), [OAMD.PhaseFrames.lam_attained](lean/Main.lean#L735) (line 735) |
| Theorem 1, Step 2, inequality (2) and its equality case (3) | [OAMD.PhaseFrames.lam_stretch](lean/Main.lean#L767) (line 767) |
| Theorem 1, Steps 1 to 4: a planar frame with largest eigenvalue 1 that is not tight can be improved | [OAMD.PhaseFrames.improve](lean/Main.lean#L867) (line 867) |
| **Theorem 1**: every optimal planar frame is tight | [OAMD.PhaseFrames.planar_tight](lean/Main.lean#L1054) (line 1054) |
| Inequality (4) for six vectors (Section 6) | [OAMD.PhaseFrames.erase_two](lean/Main.lean#L208) (line 208) |
| The projection P and inequality (5) for six vectors (Section 6) | [OAMD.PhaseFrames.proj_data](lean/Main.lean#L244) (line 244) |
| Lemma 2, the inequality, for six vectors: bounds for the entries of P | [OAMD.PhaseFrames.welch_core](lean/Main.lean#L103) (line 103) |
| The sum (6) and the bound for λ (Section 7) | [OAMD.PhaseFrames.welch](lean/Main.lean#L160) (line 160) |
| **Theorem 2**, bound: L² ≤ (5−√5)/10 · U² | [OAMD.PhaseFrames.six_bound](lean/Main.lean#L329) (line 329) |
| The icosahedral frame and its constants L² ≥ 2, U² ≤ 5+√5 (Section 7) | [OAMD.PhaseFrames.icosa](lean/Main.lean#L339) (line 339), [OAMD.PhaseFrames.icosa_lower](lean/Main.lean#L438) (line 438), [OAMD.PhaseFrames.icosa_upper](lean/Main.lean#L484) (line 484) |
| **Theorem 2**: the icosahedral frame is optimal | [OAMD.PhaseFrames.icosa_optimal](lean/Main.lean#L686) (line 686) |
| Equality: all diagonal entries of P are 1/2 and the squares of the others 1/20 | [OAMD.PhaseFrames.welch_eq](lean/Main.lean#L496) (line 496) |
| At the least ratio the frame is tight | [OAMD.PhaseFrames.six_tight](lean/Main.lean#L548) (line 548) |
| **Theorem 2**: every optimal frame of six vectors in space is tight | [OAMD.PhaseFrames.six_optimal_tight](lean/Main.lean#L673) (line 673) |

## How to read the formal statements

- A system of m vectors in dimension d is a function `A : Fin m → Fin d → ℝ`. `IsLower A ℓ` says that ℓ is a lower bound for the squared quotient in Section 1, for all x and y. `IsUpper A u` is the upper bound. The best possible ℓ and u are the squares of L and U.
- `IsOptimal A` says that A has bounds ℓ > 0 and u such that ℓ′/u′ ≤ ℓ/u for all bounds ℓ′, u′ of all systems of m vectors. It is written without division. This means that the condition number of A is finite and least.
- `planar_tight` holds for every m. For m ≤ 2 no planar system has a lower bound ℓ > 0, so the statement is empty there. For m ≥ 3 optimal planar frames exist, by the written argument in Section 4. Lean does not prove their existence.
- `lean/Audit.lean` states the results again for vectors in Euclidean space, with norms and with the condition number as a quotient U/L: `plane` (Theorem 1), `six_value`, `six_attained` and `six` (Theorem 2), and `six_exists`, which shows that `six` is not an empty statement. These statements do not use definitions from `Main.lean`.
- In two places the Lean proof takes another way than the text. For the lower bound of the icosahedral frame it uses ten triples of vectors, one of which lies in one class of every splitting. For tightness it adds up the equalities over all pairs instead of using the eigenspace K.

## What Lean does not check

- That the formal definitions match the wording of the source. An AI system compared them by reading both.
- That the icosahedral frame is the only optimal frame of six vectors in space, up to rotation, reflection, order, signs and a common factor (last part of Section 7).
- Theorem 3 on five vectors in space, with all its parts, including the planar inequality in (7), which was known (Acevedo, Blekherman, Debus, Lee and Riener; Colbrook).
- The existence of optimal frames for general m and d (Section 4).
- The consequence at the end of Section 5 about polygons. It rests on Theorem 3.1 and Remark 3.2 of the source, which we did not check.
- The examples in Section 3. The program `tests/check.py` checks them with floating-point numbers.
- Novelty, credit and the text itself.
