# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| Switched system with one input and one output (Section 1) | [OAMD.DwellGain.SwitchedSystem](lean/Main.lean#L31) (line 31) |
| Signals with dwell time τ (Section 1) | [OAMD.DwellGain.DwellSignal](lean/Main.lean#L38) (line 38) |
| Solutions of x' = Ax + Bu with x(0) = 0, output, energy (Section 1) | [OAMD.DwellGain.rhs](lean/Main.lean#L46) (line 46), [OAMD.DwellGain.IsSolution](lean/Main.lean#L51) (line 51), [OAMD.DwellGain.output](lean/Main.lean#L56) (line 56), [OAMD.DwellGain.energy](lean/Main.lean#L60) (line 60) |
| The energy inequality and the gain g(τ) (Section 1) | [OAMD.DwellGain.IsGainBound](lean/Main.lean#L63) (line 63), [OAMD.DwellGain.gain](lean/Main.lean#L69) (line 69) |
| g never increases (Section 1) | [OAMD.DwellGain.gain_antitone](lean/Main.lean#L1260) (line 1260) |
| The two systems of Theorems 1 and 2 | [OAMD.DwellGain.twoSys](lean/Main.lean#L420) (line 420), [OAMD.DwellGain.jumpSys](lean/Main.lean#L426) (line 426) |
| All matrices A_p are Hurwitz (Section 2) | [OAMD.DwellGain.Hurwitz](lean/Main.lean#L1372) (line 1372), [OAMD.DwellGain.twoSys_hurwitz](lean/Main.lean#L1401) (line 1401), [OAMD.DwellGain.jumpSys_hurwitz](lean/Main.lean#L1406) (line 1406) |
| Lemma A | [OAMD.DwellGain.shear_contract](lean/Main.lean#L384) (line 384) |
| Lemma B | [OAMD.DwellGain.sinh_ratio](lean/Main.lean#L457) (line 457), [OAMD.DwellGain.self_le_sinh](lean/Main.lean#L1263) (line 1263) |
| The bookkeeping over the intervals of a signal (Section 5, Step 1) | [OAMD.DwellGain.isGainBound_of_upper](lean/Main.lean#L266) (line 266) |
| Theorem 1, upper bound | [OAMD.DwellGain.two_bound](lean/Main.lean#L477) (line 477) |
| Theorem 1, lower bound for τ > 0 | [OAMD.DwellGain.two_lower](lean/Main.lean#L877) (line 877) |
| Theorem 1, g(τ) = τ/sinh τ for τ > 0 | [OAMD.DwellGain.gain_twoSys](lean/Main.lean#L1274) (line 1274) |
| Theorem 1, g(0) = 1 | [OAMD.DwellGain.gain_twoSys_zero](lean/Main.lean#L1281) (line 1281) |
| Theorem 1, g is finite | [OAMD.DwellGain.gain_twoSys_ne_top](lean/Main.lean#L1323) (line 1323) |
| Theorem 1, g is not convex on [0, ∞) | [OAMD.DwellGain.gain_not_convex](lean/Main.lean#L1346) (line 1346) |
| Theorem 2, g ≤ 1 for τ ≥ T | [OAMD.DwellGain.jump_bound](lean/Main.lean#L533) (line 533) |
| Theorem 2, g ≥ 1 | [OAMD.DwellGain.jump_one](lean/Main.lean#L1201) (line 1201) |
| Theorem 2, growth of the double steps | [OAMD.DwellGain.st_growth](lean/Main.lean#L1022) (line 1022) |
| Theorem 2, g = ∞ for 0 < τ < T | [OAMD.DwellGain.jump_top](lean/Main.lean#L1092) (line 1092) |
| Theorem 2, all values: ∞ for 0 ≤ τ < T and 1 for τ ≥ T | [OAMD.DwellGain.gain_jumpSys](lean/Main.lean#L1298) (line 1298) |
| Theorem 2, g is not continuous at T | [OAMD.DwellGain.gain_not_continuous](lean/Main.lean#L1309) (line 1309) |

## How to read the formal statements

- Modes and coordinates are numbered from 0. Mode 1 of the paper is mode 0 in Lean, and the coordinate x₁ is `x 0`.
- `DwellSignal τ σ` says that there is a set of switching times, finite in every bounded interval, with distances at least τ, such that σ is
  constant on every open interval in [0, ∞) that avoids the set. The time from 0 to the first switch may be shorter than τ. The values of σ
  at the switching times are free, because they do not influence the integrals.
- `IsSolution` is the integral equation x(t) = ∫₀ᵗ (A_σ x + B_σ u), together with the integrability of the right side.
- `gain` takes values in [0, ∞]. It is the infimum of all γ for which the energy inequality holds for all signals with dwell time τ, all
  square-integrable inputs and all solutions. The lower bounds in Lean construct signals, inputs and solutions explicitly, so the
  definition is not empty.
- `gain_not_convex` speaks about the real-valued function on [0, ∞). The gain is finite there by `gain_twoSys_ne_top`.
- `gain_not_continuous` speaks about continuity at T within [0, ∞), for values in [0, ∞] with its usual topology.
- `lean/Audit.lean` restates Theorems 1 and 2 and the statement on eigenvalues in basic terms, without the definitions of this study, and
  derives them from the declarations above.

## What Lean does not check

- Propositions 3 and 4 and Example 5. They are written proofs. Proposition 3 also uses Theorem 27, Remark 24 and Proposition 32 of Chitour, Mason and Sigalotti.
- That the formal definitions match the wording of the source. AI systems compared them with the source. No human has.
- The remark that Theorems 1 and 2 stay true if the first interval must also last at least τ.
- The numbers in the worked example. The program `tests/check.py` computes them in floating-point arithmetic.
- The remarks on earlier work in Section 9 and the limits in Section 10.
- Novelty, credit and the text itself.
