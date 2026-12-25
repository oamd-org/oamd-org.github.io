import Main

/-!
# Audit

The main statements again, written with Mathlib notions only. No definition of this study occurs in
them. `WithLp 1 (E × F)` is the space of pairs with the norm `‖x‖ + ‖y‖`. The maximum over `|ζ| = 1`
is written as a supremum over the unit circle; `audit_max` shows that it is a maximum.
-/

section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Nontrivial F]

omit [InnerProductSpace ℂ E] [Nontrivial E] [InnerProductSpace ℂ F] [Nontrivial F] in
/-- The norm of a pair is the sum of the two norms. -/
theorem audit_norm (x : E) (y : F) : ‖(WithLp.toLp 1 (x, y) : WithLp 1 (E × F))‖ = ‖x‖ + ‖y‖ :=
  WithLp.prod_norm_eq_of_L1 _

/-- The supremum over the unit circle is attained. -/
theorem audit_max {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (u v : X) (r : ℝ) :
    ∃ ζ₀ : ℂ, ‖ζ₀‖ = 1 ∧ (⨆ ζ : {z : ℂ // ‖z‖ = 1}, ‖u + ((r : ℂ) * ζ.1) • v‖) =
      ‖u + ((r : ℂ) * ζ₀) • v‖ :=
  OAMD.TwoRadii.circMax_attained u v r

/-- Theorem 1: the number `p` exists and is unique, and it gives the largest quotient. -/
theorem audit_two_radii {r t : ℝ} (hr : 0 < r) (hrt : r < t) :
    (∃! p : ℝ, 0 < p ∧ p < 1 ∧ (1 - p ^ 2) ^ 2 = r ^ 2 * (2 * p ^ 2 + t * p - 1)) ∧
    ∀ p : ℝ, 0 < p → p < 1 → (1 - p ^ 2) ^ 2 = r ^ 2 * (2 * p ^ 2 + t * p - 1) →
      IsGreatest {q : ℝ | ∃ u v : WithLp 1 (E × F), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
          q = (⨆ ζ : {z : ℂ // ‖z‖ = 1}, ‖u + ((t : ℂ) * ζ.1) • v‖) /
            (⨆ ζ : {z : ℂ // ‖z‖ = 1}, ‖u + ((r : ℂ) * ζ.1) • v‖)}
        ((1 - p ^ 2) / r * Real.sqrt (1 + t / p)) :=
  ⟨OAMD.TwoRadii.exists_unique_p hr (hr.trans hrt),
    fun _ h0 h1 h => OAMD.TwoRadii.two_radii hr hrt h0 h1 h⟩

/-- Corollary 3: the case `t = 1`. -/
theorem audit_one_and_r {r p : ℝ} (hr : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hp : r ^ 2 * (2 * p - 1) = (1 - p) ^ 2 * (1 + p)) :
    IsGreatest {q : ℝ | ∃ u v : WithLp 1 (E × F), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
        q = (⨆ ζ : {z : ℂ // ‖z‖ = 1}, ‖u + (((1 : ℝ) : ℂ) * ζ.1) • v‖) /
          (⨆ ζ : {z : ℂ // ‖z‖ = 1}, ‖u + ((r : ℂ) * ζ.1) • v‖)}
      ((1 + p) * Real.sqrt (2 - 1 / p)) :=
  OAMD.TwoRadii.one_and_r hr hr1 hp0 hp1 hp

/-- Theorem 2: the circular Dunkl-Williams constant, and that it is attained. -/
theorem audit_dwc :
    IsGreatest {q : ℝ | ∃ u v : WithLp 1 (E × F), ∃ r : ℝ,
        ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ 0 ≤ r ∧ r ≤ 1 ∧
        q = (1 + r) * ((⨆ ζ : {z : ℂ // ‖z‖ = 1}, ‖u + (((1 : ℝ) : ℂ) * ζ.1) • v‖) /
          (⨆ ζ : {z : ℂ // ‖z‖ = 1}, ‖u + ((r : ℂ) * ζ.1) • v‖))}
      ((1 + (Real.sqrt 17 - 1) / 4) * Real.sqrt (2 - ((Real.sqrt 17 - 1) / 4) ^ 2)) :=
  OAMD.TwoRadii.dwc_sum

end

/-- The smallest case, `E = F = ℂ`: all assumptions on the spaces are met. -/
example : IsGreatest (OAMD.TwoRadii.quotients (WithLp 1 (ℂ × ℂ)))
    ((1 + (Real.sqrt 17 - 1) / 4) * Real.sqrt (2 - ((Real.sqrt 17 - 1) / 4) ^ 2)) :=
  OAMD.TwoRadii.dwc_sum

#print axioms audit_norm
#print axioms audit_max
#print axioms audit_two_radii
#print axioms audit_one_and_r
#print axioms audit_dwc
