# What Lean checks

Each row gives a claim of the paper and the Lean declarations that state or prove it.

| Claim in the paper | Lean declaration |
|---|---|
| **Finite chains and both variances** |  |
| Transition matrix, stationary law, reversibility (Section 1) | [OAMD.Reversible.IsStochastic](lean/Main.lean#L45) (line 45), [OAMD.Reversible.IsStationary](lean/Main.lean#L48) (line 48), [OAMD.Reversible.IsReversible](lean/Main.lean#L903) (line 903) |
| Path law, law of the copies, the two variances as finite sums (Section 1) | [OAMD.Reversible.pathWeight](lean/Main.lean#L52) (line 52), [OAMD.Reversible.copyWeight](lean/Main.lean#L57) (line 57), [OAMD.Reversible.varOriginal](lean/Main.lean#L65) (line 65), [OAMD.Reversible.varCopy](lean/Main.lean#L69) (line 69) |
| **Step 1, for finite chains** |  |
| Var X as a double sum of covariances | [OAMD.Reversible.varOriginal_eq](lean/Main.lean#L348) (line 348) |
| Var Y as the variance of the conditional mean plus the mean conditional variance | [OAMD.Reversible.varCopy_eq](lean/Main.lean#L367) (line 367) |
| The norm of P is at most 1, in the form used | [OAMD.Reversible.symOp_bound](lean/Main.lean#L925) (line 925) |
| Eigenvectors, and the positive measure on [−1, 1] | [OAMD.Reversible.exists_eigenvector](lean/Main.lean#L434) (line 434), [OAMD.Reversible.exists_moments](lean/Main.lean#L505) (line 505), [OAMD.Reversible.corr_moments](lean/Main.lean#L990) (line 990) |
| Var X = ∫ V_n dμ and Var Y = ∫ D_n dμ | [OAMD.Reversible.modes](lean/Main.lean#L1010) (line 1010) |
| **The polynomials and the factor** |  |
| V_n and D_n | [OAMD.Reversible.V](lean/Main.lean#L585) (line 585), [OAMD.Reversible.D](lean/Main.lean#L588) (line 588) |
| C_n, and that the maximum is taken | [OAMD.Reversible.revFactor](lean/Main.lean#L666) (line 666), [OAMD.Reversible.revFactor_isGreatest](lean/Main.lean#L673) (line 673) |
| Step 2: V_n is a double sum of powers, V_n ≥ 0, D_n ≥ 0, D_n − V_n = (1 − x²)(n − V_n), signs, values at −1 and 1 | [OAMD.Reversible.V_eq_sum](lean/Main.lean#L600) (line 600), [OAMD.Reversible.V_nonneg](lean/Main.lean#L1106) (line 1106), [OAMD.Reversible.D_nonneg](lean/Main.lean#L1111) (line 1111), [OAMD.Reversible.D_sub_V](lean/Main.lean#L652) (line 652), [OAMD.Reversible.V_le](lean/Main.lean#L633) (line 633), [OAMD.Reversible.le_V](lean/Main.lean#L624) (line 624), [OAMD.Reversible.lt_V](lean/Main.lean#L1258) (line 1258), [OAMD.Reversible.V_neg_one](lean/Main.lean#L1480) (line 1480), [OAMD.Reversible.V_one](lean/Main.lean#L660) (line 660) |
| C_n > 1 for n ≥ 2 | [OAMD.Reversible.one_lt_revFactor](lean/Main.lean#L700) (line 700) |
| **The theorem** |  |
| Step 3 and part (a), the bound | [OAMD.Reversible.V_le_mul_D](lean/Main.lean#L1126) (line 1126), [OAMD.Reversible.reversible_bound](lean/Main.lean#L1138) (line 1138) |
| Step 4, the inequality for tails and for V_n | [OAMD.Reversible.tail_ratio](lean/Main.lean#L786) (line 786), [OAMD.Reversible.second_moment](lean/Main.lean#L861) (line 861), [OAMD.Reversible.V_mul_V2_le](lean/Main.lean#L1299) (line 1299) |
| Step 5 and part (b), the maximum is taken once, inside (0, 1) | [OAMD.Reversible.G1_strictMono](lean/Main.lean#L1413) (line 1413), [OAMD.Reversible.exists_unique_max](lean/Main.lean#L1434) (line 1434) |
| Step 6, zeros of C_nD_n − V_n on [−1, 1] | [OAMD.Reversible.V_eq_iff](lean/Main.lean#L1497) (line 1497) |
| Part (c), equality, as an equation for P at the states of positive mass | [OAMD.Reversible.equality_iff](lean/Main.lean#L1565) (line 1565) |
| Part (c), the two-state chain: its variances are V_n(x) and D_n(x), and it reaches C_n | [OAMD.Reversible.two_variances](lean/Main.lean#L1088) (line 1088), [OAMD.Reversible.two_attains](lean/Main.lean#L1199) (line 1199) |
| C_n is the largest ratio over stationary reversible finite chains with a power of the transition matrix that has only positive entries | [OAMD.Reversible.ReversibleChain](lean/Main.lean#L1156) (line 1156), [OAMD.Reversible.ratios](lean/Main.lean#L1195) (line 1195), [OAMD.Reversible.sharp_factor](lean/Main.lean#L1209) (line 1209) |
| Part (d), C_2 = 4/3 | [OAMD.Reversible.revFactor_two](lean/Main.lean#L722) (line 722) |
| The factor 4/3 for two terms, as a bound and as the largest ratio | [OAMD.Reversible.two_term_bound](lean/Main.lean#L1149) (line 1149), [OAMD.Reversible.two_terms](lean/Main.lean#L1227) (line 1227) |

The file `lean/Audit.lean` states the main results again with every sum written out, and without the definitions of this study: the bound with the cases
of equality, the existence of a chain that reaches the factor, the bound 4/3 for two terms, and the value 4/3 of the maximum for n = 2. Its last section unfolds the short names.

## How to read the formal statements

- Finite chains start at time 0 in the stationary law. The sums run over the states at times 1 to n. The copy for time t is drawn from the state at time t − 1.
- `forecastOp P f` is the function Pf, and `mean π f` is the mean of f. The factor `revFactor n` is defined as a supremum over [0, 1], and
  `revFactor_isGreatest` proves for n ≥ 1 that it is a maximum. So it is not a default value.
- `ratios n` contains only chains with Var Y > 0. `IsGreatest` means largest element, so `sharp_factor` includes the existence of a chain that reaches the factor.
- `ReversibleChain` asks that some power of the transition matrix has only positive entries. For a finite chain this is equivalent to being irreducible and aperiodic. The bound
  `reversible_bound` and the theorem `equality_iff` do not need this, and they allow states of mass zero.
- In `equality_iff` the case Var Y = 0 is allowed. Then both sides of the equivalence can hold with a zero variance.

## What Lean does not check

- The theorem for infinite state spaces, including Step 1 and the spectral theorem in that generality.
- That the finite sums in the Lean file are the variances described in Section 1. This is a matter of reading the definitions.
- The translation of the equations for equality into the decomposition f̄ = g + h of part (c), and that Var Y > 0 exactly when ⟨g, g⟩ > 0.
- In part (d): that C_n increases, that C_n < 1 + √(1 − 1/n), which rests on OAMD-2026-0011, and the expansion 2 − 4/(3n) + O(1/n²).
- The location x₂ = 1/2 as a separate statement. Lean proves the value 4/3 and, for every n ≥ 2, that the maximum is taken once.
- The identity of Section 4, the worked example of Section 3, the table, the lower bound at x = 1/2, the equation for x₃ in Section 9, and the remarks of Section 6.
- All statements about other papers.
