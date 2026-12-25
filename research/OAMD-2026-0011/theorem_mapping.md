# What Lean checks

Each row gives a claim of the paper and the Lean declarations that state or prove it.

| Claim in the paper | Lean declaration |
|---|---|
| **General processes** |  |
| Hypotheses: consequences of Step 1 and Assumption (S) (Sections 1 and 4) | [OAMD.Tangent.SecondOrder](lean/Main.lean#L272) (line 272) |
| The number 1 + √(1 − 1/n) | [OAMD.Tangent.factor](lean/Main.lean#L45) (line 45) |
| The identity of Step 3 (Section 4) | [OAMD.Tangent.deficit](lean/Main.lean#L48) (line 48) |
| Theorem 1, the bound | [OAMD.Tangent.SecondOrder.bound](lean/Main.lean#L306) (line 306) |
| Theorem 1, strict inequality for n > 1 | [OAMD.Tangent.SecondOrder.strict](lean/Main.lean#L337) (line 337) |
| The formula for the gap (Section 5) | [OAMD.Tangent.SecondOrder.remainder](lean/Main.lean#L322) (line 322) |
| The recursion for the coefficients and Bessel's inequality (Section 5) | [OAMD.Tangent.horizon_equality](lean/Main.lean#L149) (line 149) |
| Theorem 3, the bound | [OAMD.Tangent.SecondOrder.memory_bound](lean/Main.lean#L770) (line 770) |
| The case m = 0 | [OAMD.Tangent.SecondOrder.memory_zero](lean/Main.lean#L789) (line 789) |
| **The constant in Theorem 3** |  |
| The numbers L_r, H, R and the factor 1 + √(1 − R/n) (Section 6) | [OAMD.Tangent.count](lean/Main.lean#L390) (line 390), [OAMD.Tangent.recip](lean/Main.lean#L393) (line 393), [OAMD.Tangent.loss](lean/Main.lean#L396) (line 396), [OAMD.Tangent.memFactor](lean/Main.lean#L399) (line 399) |
| The closed form with p = ⌈m/n⌉ | [OAMD.Tangent.memFactor_closed](lean/Main.lean#L2268) (line 2268) |
| Special cases m = 1, n = 2, and m a multiple of n | [OAMD.Tangent.memFactor_one](lean/Main.lean#L1017) (line 1017), [OAMD.Tangent.memFactor_two](lean/Main.lean#L1036) (line 1036), [OAMD.Tangent.memFactor_mul](lean/Main.lean#L2230) (line 2230) |
| The factor is smaller than 1 + √(1 − 1/n), and approaches it | [OAMD.Tangent.memFactor_lt_factor](lean/Main.lean#L1003) (line 1003), [OAMD.Tangent.exists_memory](lean/Main.lean#L973) (line 973) |
| **The optimal filter** |  |
| The residual vector and properties (i), (ii), (iii) (Section 6) | [OAMD.Tangent.resid](lean/Main.lean#L409) (line 409), [OAMD.Tangent.resid_window](lean/Main.lean#L549) (line 549), [OAMD.Tangent.resid_head](lean/Main.lean#L540) (line 540), [OAMD.Tangent.resid_sq](lean/Main.lean#L520) (line 520) |
| E[UW] = 0 and the size of Π (Section 6) | [OAMD.Tangent.memory_projection](lean/Main.lean#L665) (line 665) |
| The numbers S_j and properties (iv), (v), (vi) (Section 7) | [OAMD.Tangent.partialSum](lean/Main.lean#L414) (line 414), [OAMD.Tangent.partialSum_head](lean/Main.lean#L566) (line 566), [OAMD.Tangent.partialSum_step](lean/Main.lean#L575) (line 575), [OAMD.Tangent.partialSum_tail](lean/Main.lean#L587) (line 587) |
| Summation by parts, and cU = Π (Section 7) | [OAMD.Tangent.abel](lean/Main.lean#L851) (line 851), [OAMD.Tangent.optimal_window](lean/Main.lean#L876) (line 876) |
| The filter attains the bound (Section 7) | [OAMD.Tangent.optFilter](lean/Main.lean#L419) (line 419), [OAMD.Tangent.memory_attained](lean/Main.lean#L927) (line 927) |
| Finite filters come arbitrarily close to 1 + √(1 − 1/n) | [OAMD.Tangent.filter_sharp](lean/Main.lean#L1055) (line 1055) |
| **Finite Markov chains** |  |
| Transition matrix, stationary law | [OAMD.Tangent.IsStochastic](lean/Main.lean#L1150) (line 1150), [OAMD.Tangent.IsStationary](lean/Main.lean#L1153) (line 1153) |
| Weights of paths and of copies, and the two variances | [OAMD.Tangent.pathWeight](lean/Main.lean#L1157) (line 1157), [OAMD.Tangent.copyWeight](lean/Main.lean#L1162) (line 1162), [OAMD.Tangent.varOriginal](lean/Main.lean#L1170) (line 1170), [OAMD.Tangent.varCopy](lean/Main.lean#L1174) (line 1174) |
| Step 2 for finite chains | [OAMD.Tangent.varCopy_eq](lean/Main.lean#L1594) (line 1594) |
| Step 1 and Assumption (S) for finite chains | [OAMD.Tangent.innovation_cov](lean/Main.lean#L1359) (line 1359), [OAMD.Tangent.forecast_cov](lean/Main.lean#L1398) (line 1398) |
| Theorem 1 for finite chains | [OAMD.Tangent.markov_bound](lean/Main.lean#L1794) (line 1794), [OAMD.Tangent.markov_strict](lean/Main.lean#L1801) (line 1801) |
| The memory condition, and the bound of Theorem 3 for finite chains | [OAMD.Tangent.HasMemory](lean/Main.lean#L1716) (line 1716), [OAMD.Tangent.markov_memory_bound](lean/Main.lean#L1809) (line 1809) |
| The case m = 0 for finite chains | [OAMD.Tangent.markov_memory_zero](lean/Main.lean#L2196) (line 2196) |
| The chain of Section 8 and its 2^(m+1) states | [OAMD.Tangent.signP](lean/Main.lean#L1831) (line 1831), [OAMD.Tangent.signπ](lean/Main.lean#L1835) (line 1835), [OAMD.Tangent.obs](lean/Main.lean#L1838) (line 1838), [OAMD.Tangent.signs_card](lean/Main.lean#L2321) (line 2321) |
| It is a stationary chain, irreducible and aperiodic | [OAMD.Tangent.signP_stochastic](lean/Main.lean#L1840) (line 1840), [OAMD.Tangent.signπ_stationary](lean/Main.lean#L1874) (line 1874), [OAMD.Tangent.sign_primitive](lean/Main.lean#L2111) (line 2111) |
| Its two variances are those of the filter model | [OAMD.Tangent.sign_variances](lean/Main.lean#L2033) (line 2033) |
| It attains the bound of Theorem 3 | [OAMD.Tangent.signs_attain](lean/Main.lean#L2324) (line 2324) |
| **Headline statements over all stationary irreducible aperiodic finite chains** |  |
| The class of chains and the sets of ratios | [OAMD.Tangent.ErgodicChain](lean/Main.lean#L2121) (line 2121), [OAMD.Tangent.ratios](lean/Main.lean#L2159) (line 2159), [OAMD.Tangent.memoryRatios](lean/Main.lean#L2163) (line 2163) |
| Theorem 2: the supremum is 1 + √(1 − 1/n) | [OAMD.Tangent.sharp_factor](lean/Main.lean#L2169) (line 2169) |
| Theorem 2: it is not attained for n > 1 | [OAMD.Tangent.factor_not_attained](lean/Main.lean#L2189) (line 2189) |
| Theorem 3: the factor is the largest ratio | [OAMD.Tangent.memory_factor](lean/Main.lean#L2339) (line 2339) |

## How to read the formal statements

- In the general statements the forecasts `A t` and innovations `Z t` are vectors in a real vector
  space with a positive semidefinite inner product, for all integers `t`. Square-integrable random
  variables with the inner product E[UV] are such a space. The number `s` stands for σ².
  `SecondOrder` lists the hypotheses. The window consists of the times 0 to n−1 instead of 1 to n.
- In the general statements the variance of the tangent sum is written as ‖ΣA‖² + n·s. For finite
  chains it is defined as the variance of a sum over all paths and copies, and the formula is a theorem.
- Finite chains start at time 0 in the stationary law. The forecast for time t uses the state at time
  t−1. By the Markov property this is the same as using the whole past.
- `ErgodicChain` asks that some power of the transition matrix has only positive entries. For a
  finite chain this is equivalent to being irreducible and aperiodic.
- `IsLUB` means least upper bound, and `IsGreatest` means largest element. Both sets of ratios contain
  only chains with a positive tangent variance. A least upper bound in the real numbers exists only
  for a nonempty set, so `sharp_factor` is not true for a trivial reason.
- `HasMemory` asks that the forecast from the state at time d is uncorrelated with the innovation at
  time 1, for all d > m.
- `lean/Audit.lean` restates the main theorems with the sums and constants written out, and derives
  them from the declarations above. Two kinds of statements there use names of this study: the exact constant with
  memory m uses `ErgodicChain`, `varOriginal` and `varCopy`, and the special values use `memFactor`. The end of the
  file writes out `factor`, `varOriginal`, `varCopy` and `memFactor`. It also proves that L_r counts what the paper says.

## What Lean does not check

- That conditional expectations and Assumption (S) give the hypotheses of `SecondOrder` for general
  processes, and Step 2 for general processes. These are the short written arguments of Section 4.
- That a general stationary process and its information satisfy Assumption (S).
- The worked example of Section 3, the two examples in Section 1 with information starting at time 1, the numerical
  values, and the expansion for large n. The program `tests/check.py` checks the two examples in Section 1.
- The link to prediction theory and the determinants in Section 10, and the equality example without
  stationarity in Section 11. The program compares the determinants with the closed form.
- The equivalence of a positive matrix power with irreducible and aperiodic.
- The statements about earlier work, credit, novelty, and the text itself.
