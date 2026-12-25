import Main
/-! Independent restatement: only Mathlib notions appear in the statements below. -/
open Real

/-- The norm used is the usual `ℓ_1` norm on `ℂ^n`. -/
theorem audit_norm (n : ℕ) (x : PiLp 1 (fun _ : Fin n => ℂ)) : ‖x‖ = ∑ i, ‖x i‖ :=
  PiLp.norm_eq_of_L1 x

/-- The lower circular von Neumann–Jordan constant of complex `ℓ_1^n`, attained, for every `n ≥ 1`. -/
theorem audit_lower_l1 (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {q : ℝ | ∃ x y : PiLp 1 (fun _ : Fin n => ℂ), (x, y) ≠ 0 ∧
        q = ((∫ t in (0:ℝ)..(2 * π), ‖x + Complex.exp ((t : ℂ) * Complex.I) • y‖ ^ 2) / (2 * π))
              / (‖x‖ ^ 2 + ‖y‖ ^ 2)}
      ((π + n * sin (π / n)) / (π * n ^ 2 * sin (π / (2 * n)) ^ 2)) :=
  OAMD.CircularL1.lower_l1 n hn

/-- For `n = 3` the value is below the bound `1/2 + 1/π` of (7.5b). -/
theorem audit_three : (π + (3:ℕ) * sin (π / (3:ℕ))) / (π * (3:ℕ) ^ 2 * sin (π / (2 * (3:ℕ))) ^ 2) < 1/2 + 1/π :=
  OAMD.CircularL1.V_three_lt

/-- The value does not increase with `n`. -/
theorem audit_mono (n : ℕ) (hn : 1 ≤ n) :
    (π + ((n+1 : ℕ):ℝ) * sin (π / ((n+1 : ℕ):ℝ))) / (π * ((n+1 : ℕ):ℝ) ^ 2 * sin (π / (2 * ((n+1 : ℕ):ℝ))) ^ 2)
      ≤ (π + n * sin (π / n)) / (π * n ^ 2 * sin (π / (2 * n)) ^ 2) :=
  OAMD.CircularL1.V_succ_le n hn

#print axioms audit_norm
#print axioms audit_lower_l1
#print axioms audit_three
#print axioms audit_mono
