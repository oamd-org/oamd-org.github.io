# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| A solution of equation (1), in integrated form (Section 1) | [OAMD.DelayConstant.IsSolution](lean/Main.lean#L26) (line 26) |
| The normalised equations (6) with n terms, bound M and largest delay D (Section 5) | [OAMD.DelayConstant.Admissible](lean/Main.lean#L33) (line 33) |
| Uniform exponential stability of all normalised equations with n terms and bound M | [OAMD.DelayConstant.UES](lean/Main.lean#L1228) (line 1228) |
| Theorems 1 and 2 for n ≥ 4, normalised equations: stable below 1/(n−1), an unbounded solution above | [OAMD.DelayConstant.best_constant](lean/Main.lean#L1523) (line 1523) |
| The same as a least upper bound | [OAMD.DelayConstant.best_constant_isLUB](lean/Main.lean#L1541) (line 1541) |
| Stability if n ≥ 1, M ≤ 1/e and (n−1)M < 1 (Section 7, this range only) | [OAMD.DelayConstant.stable](lean/Main.lean#L1233) (line 1233) |
| Unbounded solutions for N+1 terms if NM > 1 (Section 8, “Four or more terms”) | [OAMD.DelayConstant.unstable](lean/Main.lean#L436) (line 436) |
| The worked example with two terms and M = 4/5 (Section 3) | [OAMD.DelayConstant.unstable_two](lean/Main.lean#L1449) (line 1449) |
| For every n ≥ 2 some bound M < 1 does not imply decay (Section 2) | [OAMD.DelayConstant.no_for_two_or_more](lean/Main.lean#L1490) (line 1490) |
| An unbounded solution excludes uniform exponential stability | [OAMD.DelayConstant.not_UES](lean/Main.lean#L1470) (line 1470) |
| Proposition 3 for M ≤ 1/e, with the simpler weight (Section 5) | [OAMD.DelayConstant.key](lean/Main.lean#L755) (line 755) |
| The simpler weight (Section 10) | [OAMD.DelayConstant.gg](lean/Main.lean#L550) (line 550) |
| One level of the estimate (Section 5, Step 3, simpler weight) | [OAMD.DelayConstant.level_ineq](lean/Main.lean#L590) (line 590) |
| Decay over one long time step (the Claim in Section 7) | [OAMD.DelayConstant.decay](lean/Main.lean#L1159) (line 1159) |
| Repeating a cycle gives a solution (Section 8) | [OAMD.DelayConstant.xg_sol](lean/Main.lean#L209) (line 209) |
| The class of equations is not empty | [OAMD.DelayConstant.class_nonempty](lean/Main.lean#L1559) (line 1559) |

## How to read the formal statements

- The equations are normalised: the coefficients are nonnegative and add up to 1 at every time. Coefficients and
  delays are measurable functions on the whole real line, and each delay lies between 0 and D.
- `Admissible M D a h` asks for the bound M at all times, not only in the limit.
- `IsSolution a h t₀ x` asks that x is Borel measurable, continuous from t₀ on, and satisfies the integrated equation from t₀ on. Before t₀
  it need not be continuous.
- `UES n M` says: for every D there are constants K and ν > 0 such that every solution of every such equation, from every
  starting time t₀, satisfies the exponential bound |x(t)| ≤ K B exp(−ν(t−t₀)) for t ≥ t₀, if |x(t)| ≤ B for every t ≤ t₀. K and ν do not depend on the equation. If D is negative, no equation
  satisfies the conditions and nothing is claimed. `class_nonempty` shows that for D ≥ 0 and M ≥ 0 there are such equations.
- The unbounded solutions are continuous and at most 1 in absolute value before time 0.
- `lean/Audit.lean` restates both directions for n ≥ 4, the statement for n ≥ 2, the worked example and the check that the
  class is not empty. It writes them without the definitions of this study and derives them from the declarations above.

## What Lean does not check

- That the formal statements match the wording of the source. AI systems compared them with the source. No human has.
- The step from general coefficients, and from a bound on the limsup, to normalised equations with a bound at all times (Section 5).
- The exact constants for n = 1, 2 and 3, the function m(M), and Proposition 3 for M > 1/e. These are written proofs.
- The examples with continuous coefficients and delays, and the remark on the border (Section 8).
- The decimals of the constants. The program `tests/check.py` computes them.
- Novelty, credit and the text itself.
