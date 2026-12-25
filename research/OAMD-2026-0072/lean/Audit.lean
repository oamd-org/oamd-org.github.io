import Main
/-! Independent restatement: only Mathlib notions appear in the statements below, except in `audit_hilbert`. -/
open Real

/-- The norm used is the usual `ℓ_p` norm on `ℂ²`. -/
theorem audit_norm (p : ENNReal) (hp : 0 < p.toReal) (x : PiLp p (fun _ : Fin 2 => ℂ)) :
    ‖x‖ = (‖x 0‖ ^ p.toReal + ‖x 1‖ ^ p.toReal) ^ (1 / p.toReal) := by
  rw [PiLp.norm_eq_sum hp, Fin.sum_univ_two]

/-- Largest value for `2 ≤ p < ∞`, `0 < q ≤ p`. -/
theorem audit_max_H (p : ENNReal) [Fact (1 ≤ p)] (h2 : 2 ≤ p) (ht : p ≠ ⊤) (q : ℝ) (hq : 0 < q) (hqp : q ≤ p.toReal) :
    IsGreatest {v : ℝ | ∃ x y : PiLp p (fun _ : Fin 2 => ℂ), (x, y) ≠ 0 ∧
        v = ((∫ t in (0:ℝ)..(2 * π), ‖x + Complex.exp ((t : ℂ) * Complex.I) • y‖ ^ q) / (2 * π))
              / (‖x‖ ^ 2 + ‖y‖ ^ 2) ^ (q / 2)}
      ((2:ℝ) ^ (-(q / p.toReal)) * ((∫ t in (0:ℝ)..(2 * π),
        ((1 + cos t) ^ (p.toReal / 2) + (1 - cos t) ^ (p.toReal / 2)) ^ (q / p.toReal)) / (2 * π))) :=
  OAMD.CircularMeans.max_H p h2 ht hq hqp

/-- Largest value for `2 ≤ p < ∞`, `q ≥ p`. -/
theorem audit_max_K (p : ENNReal) [Fact (1 ≤ p)] (h2 : 2 ≤ p) (ht : p ≠ ⊤) (q : ℝ) (hqp : p.toReal ≤ q) :
    IsGreatest {v : ℝ | ∃ x y : PiLp p (fun _ : Fin 2 => ℂ), (x, y) ≠ 0 ∧
        v = ((∫ t in (0:ℝ)..(2 * π), ‖x + Complex.exp ((t : ℂ) * Complex.I) • y‖ ^ q) / (2 * π))
              / (‖x‖ ^ 2 + ‖y‖ ^ 2) ^ (q / 2)}
      ((∫ t in (0:ℝ)..(2 * π), (1 + cos t) ^ (q / 2)) / (2 * π)) :=
  OAMD.CircularMeans.max_K p h2 ht hqp

/-- Smallest value for `1 ≤ p ≤ 2`, `q ≥ p`. -/
theorem audit_min_H (p : ENNReal) [Fact (1 ≤ p)] (h2 : p ≤ 2) (q : ℝ) (hqp : p.toReal ≤ q) :
    IsLeast {v : ℝ | ∃ x y : PiLp p (fun _ : Fin 2 => ℂ), (x, y) ≠ 0 ∧
        v = ((∫ t in (0:ℝ)..(2 * π), ‖x + Complex.exp ((t : ℂ) * Complex.I) • y‖ ^ q) / (2 * π))
              / (‖x‖ ^ 2 + ‖y‖ ^ 2) ^ (q / 2)}
      ((2:ℝ) ^ (-(q / p.toReal)) * ((∫ t in (0:ℝ)..(2 * π),
        ((1 + cos t) ^ (p.toReal / 2) + (1 - cos t) ^ (p.toReal / 2)) ^ (q / p.toReal)) / (2 * π))) :=
  OAMD.CircularMeans.min_H p h2 hqp

/-- Smallest value for `1 ≤ p ≤ 2`, `0 < q ≤ p`. -/
theorem audit_min_K (p : ENNReal) [Fact (1 ≤ p)] (h2 : p ≤ 2) (q : ℝ) (hq : 0 < q) (hqp : q ≤ p.toReal) :
    IsLeast {v : ℝ | ∃ x y : PiLp p (fun _ : Fin 2 => ℂ), (x, y) ≠ 0 ∧
        v = ((∫ t in (0:ℝ)..(2 * π), ‖x + Complex.exp ((t : ℂ) * Complex.I) • y‖ ^ q) / (2 * π))
              / (‖x‖ ^ 2 + ‖y‖ ^ 2) ^ (q / 2)}
      ((∫ t in (0:ℝ)..(2 * π), (1 + cos t) ^ (q / 2)) / (2 * π)) :=
  OAMD.CircularMeans.min_K p h2 hq hqp

/-- Sanity check: both formulas give `1` for `p = q = 2`, as they must in a Hilbert space. -/
theorem audit_hilbert : OAMD.CircularMeans.H 2 2 = 1 ∧ OAMD.CircularMeans.K 2 = 1 := by
  have h : (2 * π) ≠ 0 := by positivity
  constructor
  · unfold OAMD.CircularMeans.H
    have e : ∀ t : ℝ, ((1 + cos t) ^ ((2:ℝ) / 2) + (1 - cos t) ^ ((2:ℝ) / 2)) ^ ((2:ℝ) / 2) = 2 := by
      intro t; norm_num
    simp only [e, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [show (-((2:ℝ) / 2)) = -1 by norm_num, rpow_neg_one]
    field_simp
  · unfold OAMD.CircularMeans.K
    have e : ∀ t : ℝ, (1 + cos t) ^ ((2:ℝ) / 2) = 1 + cos t := by intro t; norm_num
    simp only [e]
    rw [intervalIntegral.integral_add (by simp) (continuous_cos.intervalIntegrable _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_sin x) (continuous_cos.intervalIntegrable _ _)]
    simp [h]

#print axioms audit_norm
#print axioms audit_max_H
#print axioms audit_max_K
#print axioms audit_min_H
#print axioms audit_min_K
#print axioms audit_hilbert
