import Main

/-!
# Audit

The main statements again, written with Mathlib notions only. No definition of this study occurs in
them. `PiLp 1 (fun _ : Fin n => ℂ)` is complex `ℓ₁ⁿ`. The sets below consist of the quotients in
formula (1) of arXiv:2612.38658v1, with the maximum over `|ζ| = 1` written as a supremum over the
unit circle. `audit_max` shows that this supremum is a maximum.
-/

/-- The norm is the sum of the moduli of the coordinates. -/
theorem audit_norm (n : ℕ) (x : PiLp 1 (fun _ : Fin n => ℂ)) : ‖x‖ = ∑ i, ‖x i‖ :=
  PiLp.norm_eq_of_L1 x

/-- The supremum over the unit circle is attained. -/
theorem audit_max {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (u v : X) (r : ℝ) :
    ∃ ζ₀ : ℂ, ‖ζ₀‖ = 1 ∧ (⨆ ζ : {z : ℂ // ‖z‖ = 1}, ‖u + ((r : ℂ) * ζ.1) • v‖) =
      ‖u + ((r : ℂ) * ζ₀) • v‖ :=
  OAMD.CircularDW.circMax_attained u v r

/-- Theorem 1: the exact value for complex `ℓ₁²`. -/
theorem audit_two :
    sSup {q : ℝ | ∃ u v : PiLp 1 (fun _ : Fin 2 => ℂ), ∃ r : ℝ,
        ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ 0 ≤ r ∧ r ≤ 1 ∧
        q = (1 + r) * ((⨆ ζ : {z : ℂ // ‖z‖ = 1}, ‖u + (((1 : ℝ) : ℂ) * ζ.1) • v‖) /
          (⨆ ζ : {z : ℂ // ‖z‖ = 1}, ‖u + ((r : ℂ) * ζ.1) • v‖))}
      = (1 + (Real.sqrt 17 - 1) / 4) * Real.sqrt (2 - ((Real.sqrt 17 - 1) / 4) ^ 2) :=
  OAMD.CircularDW.dwc_l1_two_eq

/-- Theorem 1, second part: the supremum is attained. -/
theorem audit_two_attained :
    ∃ u v : PiLp 1 (fun _ : Fin 2 => ℂ), ∃ r : ℝ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ 0 ≤ r ∧ r ≤ 1 ∧
      (1 + (Real.sqrt 17 - 1) / 4) * Real.sqrt (2 - ((Real.sqrt 17 - 1) / 4) ^ 2) =
        (1 + r) * ((⨆ ζ : {z : ℂ // ‖z‖ = 1}, ‖u + (((1 : ℝ) : ℂ) * ζ.1) • v‖) /
          (⨆ ζ : {z : ℂ // ‖z‖ = 1}, ‖u + ((r : ℂ) * ζ.1) • v‖)) :=
  OAMD.CircularDW.dwc_l1_two.1

/-- Theorem 2: the value for complex `ℓ₁²` is below `21/10`, the one for `ℓ₁³` is above. -/
theorem audit_three :
    (1 + (Real.sqrt 17 - 1) / 4) * Real.sqrt (2 - ((Real.sqrt 17 - 1) / 4) ^ 2) < 21 / 10 ∧
    21 / 10 < sSup {q : ℝ | ∃ u v : PiLp 1 (fun _ : Fin 3 => ℂ), ∃ r : ℝ,
        ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ 0 ≤ r ∧ r ≤ 1 ∧
        q = (1 + r) * ((⨆ ζ : {z : ℂ // ‖z‖ = 1}, ‖u + (((1 : ℝ) : ℂ) * ζ.1) • v‖) /
          (⨆ ζ : {z : ℂ // ‖z‖ = 1}, ‖u + ((r : ℂ) * ζ.1) • v‖))} := by
  have h := OAMD.CircularDW.dwc_l1_two_lt_three
  rw [OAMD.CircularDW.dwc_l1_two_eq] at h
  exact h

#print axioms audit_max
#print axioms audit_two
#print axioms audit_two_attained
#print axioms audit_three
