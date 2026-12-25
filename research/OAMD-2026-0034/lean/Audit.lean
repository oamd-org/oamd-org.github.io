import Main
/-! Independent restatement: only Mathlib notions appear in the statements below. -/
open Real

/-- The norm used is the usual `ℓ_p` norm on `ℂ²`. -/
theorem audit_norm (p : ENNReal) (hp : 0 < p.toReal) (x : PiLp p (fun _ : Fin 2 => ℂ)) :
    ‖x‖ = (‖x 0‖ ^ p.toReal + ‖x 1‖ ^ p.toReal) ^ (1 / p.toReal) := by
  rw [PiLp.norm_eq_sum hp, Fin.sum_univ_two]

/-- `U(ℓ_p^2) = B_p`, attained, for `2 ≤ p < ∞`. -/
theorem audit_upper (p : ENNReal) [Fact (1 ≤ p)] (h2 : 2 ≤ p) (ht : p ≠ ⊤) :
    IsGreatest {q : ℝ | ∃ x y : PiLp p (fun _ : Fin 2 => ℂ), (x, y) ≠ 0 ∧
        q = ((∫ t in (0:ℝ)..(2 * π), ‖x + Complex.exp ((t : ℂ) * Complex.I) • y‖ ^ 2) / (2 * π))
              / (‖x‖ ^ 2 + ‖y‖ ^ 2)}
      ((2:ℝ) ^ (1 - 2 / p.toReal) * (2 / π) *
        ∫ s in (0:ℝ)..(π / 2), (cos s ^ p.toReal + sin s ^ p.toReal) ^ (2 / p.toReal)) :=
  OAMD.CircularNJ.upper p h2 ht

/-- `L(ℓ_p^2) = B_p`, attained, for `1 ≤ p ≤ 2`. -/
theorem audit_lower (p : ENNReal) [Fact (1 ≤ p)] (h2 : p ≤ 2) :
    IsLeast {q : ℝ | ∃ x y : PiLp p (fun _ : Fin 2 => ℂ), (x, y) ≠ 0 ∧
        q = ((∫ t in (0:ℝ)..(2 * π), ‖x + Complex.exp ((t : ℂ) * Complex.I) • y‖ ^ 2) / (2 * π))
              / (‖x‖ ^ 2 + ‖y‖ ^ 2)}
      ((2:ℝ) ^ (1 - 2 / p.toReal) * (2 / π) *
        ∫ s in (0:ℝ)..(π / 2), (cos s ^ p.toReal + sin s ^ p.toReal) ^ (2 / p.toReal)) :=
  OAMD.CircularNJ.lower p h2

#print axioms audit_norm
#print axioms audit_upper
#print axioms audit_lower
