import Main
open Matrix
open scoped ComplexOrder

/- Restated from scratch. No definition of Main.lean appears in the statements below.
   |T|₂ is written as the positive semidefinite S with S * S = (Tᴴ * T + T * Tᴴ) / 2. Sectorial: every
   unit x has Re x*Tx > 0 and |Im x*Tx| ≤ tan α · Re x*Tx. The coefficient is written out in full. -/

/-- Validity of the coefficient, all sizes. -/
example (α : ℝ) (h0 : 0 < α) (h1 : α < Real.pi / 2) (m : ℕ) (T S : Matrix (Fin m) (Fin m) ℂ)
    (hT : ∀ x : Fin m → ℂ, star x ⬝ᵥ x = 1 → 0 < (star x ⬝ᵥ (T *ᵥ x)).re ∧
      |(star x ⬝ᵥ (T *ᵥ x)).im| ≤ Real.tan α * (star x ⬝ᵥ (T *ᵥ x)).re)
    (hS : S.PosSemidef) (hS2 : S * S = (1 / 2 : ℂ) • (Tᴴ * T + T * Tᴴ)) :
    (fromBlocks
      (((Real.sqrt (1 + 2 * Real.sin α ^ 2 /
        (2 - Real.sin α ^ 2 + Real.sin α * Real.sqrt (4 + Real.sin α ^ 2))) : ℝ) : ℂ) • S) T Tᴴ
      (((Real.sqrt (1 + 2 * Real.sin α ^ 2 /
        (2 - Real.sin α ^ 2 + Real.sin α * Real.sqrt (4 + Real.sin α ^ 2))) : ℝ) : ℂ) • S)).PosSemidef :=
  ((OAMD.SectorialQuadratic.sharp_coefficient h0 h1).1 m T S hT hS hS2).2

/-- Sharpness, already for `2 × 2` matrices. -/
example (α : ℝ) (h0 : 0 < α) (h1 : α < Real.pi / 2) :
    ∃ T S : Matrix (Fin 2) (Fin 2) ℂ,
      (∀ x : Fin 2 → ℂ, star x ⬝ᵥ x = 1 → 0 < (star x ⬝ᵥ (T *ᵥ x)).re ∧
        |(star x ⬝ᵥ (T *ᵥ x)).im| ≤ Real.tan α * (star x ⬝ᵥ (T *ᵥ x)).re) ∧
      S.PosSemidef ∧ S * S = (1 / 2 : ℂ) • (Tᴴ * T + T * Tᴴ) ∧
      ∀ γ : ℝ, ((γ : ℂ) • S).PosSemidef →
        (fromBlocks ((γ : ℂ) • S) T Tᴴ ((γ : ℂ) • S)).PosSemidef →
        Real.sqrt (1 + 2 * Real.sin α ^ 2 /
          (2 - Real.sin α ^ 2 + Real.sin α * Real.sqrt (4 + Real.sin α ^ 2))) ≤ γ := by
  obtain ⟨-, T, S, hT, hS, hS2, b⟩ := OAMD.SectorialQuadratic.sharp_coefficient h0 h1
  exact ⟨T, S, hT, hS, hS2, fun γ h h' => b γ ⟨h, h'⟩⟩

/-- Any `P ≥ |T|₂` may replace `|T|₂` (with `|T|₂ ≤ |T|ₚ` this covers every power mean `p ≥ 2`). -/
example (α : ℝ) (h0 : 0 < α) (h1 : α < Real.pi / 2) (m : ℕ) (T S P : Matrix (Fin m) (Fin m) ℂ)
    (hT : ∀ x : Fin m → ℂ, star x ⬝ᵥ x = 1 → 0 < (star x ⬝ᵥ (T *ᵥ x)).re ∧
      |(star x ⬝ᵥ (T *ᵥ x)).im| ≤ Real.tan α * (star x ⬝ᵥ (T *ᵥ x)).re)
    (hS : S.PosSemidef) (hS2 : S * S = (1 / 2 : ℂ) • (Tᴴ * T + T * Tᴴ))
    (hP : P.PosSemidef) (hle : (P - S).PosSemidef) :
    (fromBlocks
      (((Real.sqrt (1 + 2 * Real.sin α ^ 2 /
        (2 - Real.sin α ^ 2 + Real.sin α * Real.sqrt (4 + Real.sin α ^ 2))) : ℝ) : ℂ) • P) T Tᴴ
      (((Real.sqrt (1 + 2 * Real.sin α ^ 2 /
        (2 - Real.sin α ^ 2 + Real.sin α * Real.sqrt (4 + Real.sin α ^ 2))) : ℝ) : ℂ) • P)).PosSemidef :=
  (OAMD.SectorialQuadratic.upper h0 h1 hT hS hS2 hP hle).2

/-- The coefficient is above `1` and below `√(1 + sin² α)`, `√2`, `sec α` and the earlier value. -/
example (α : ℝ) (h0 : 0 < α) (h1 : α < Real.pi / 2) :
    let c := Real.sqrt (1 + 2 * Real.sin α ^ 2 /
      (2 - Real.sin α ^ 2 + Real.sin α * Real.sqrt (4 + Real.sin α ^ 2)))
    1 < c ∧ c < Real.sqrt (1 + Real.sin α ^ 2) ∧ c < min (Real.sqrt 2) (1 / Real.cos α) ∧
      c < Real.sqrt (2 / (1 + Real.cos α ^ 4)) :=
  ⟨(OAMD.SectorialQuadratic.coeff_lt h0 h1).1, (OAMD.SectorialQuadratic.coeff_lt h0 h1).2.1,
    (OAMD.SectorialQuadratic.coeff_lt h0 h1).2.2, OAMD.SectorialQuadratic.below_earlier_value h0 h1⟩

/-- The second closed form. -/
example (α : ℝ) (h0 : 0 < α) (h1 : α < Real.pi / 2) :
    ∃ g : ℝ, 1 < g ∧ g + 1 / g = 2 + Real.sin α ^ 2 ∧
      Real.sqrt (1 + 2 * Real.sin α ^ 2 /
        (2 - Real.sin α ^ 2 + Real.sin α * Real.sqrt (4 + Real.sin α ^ 2))) = g / Real.sqrt (2 * g - 1) :=
  OAMD.SectorialQuadratic.coeff_closed_form h0 h1

#print axioms OAMD.SectorialQuadratic.sharp_coefficient
#print axioms OAMD.SectorialQuadratic.least_coefficient
#print axioms OAMD.SectorialQuadratic.upper
#print axioms OAMD.SectorialQuadratic.coeff_lt
#print axioms OAMD.SectorialQuadratic.coeff_closed_form
#print axioms OAMD.SectorialQuadratic.below_earlier_value
