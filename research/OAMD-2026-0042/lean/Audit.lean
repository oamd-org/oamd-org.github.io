import Main
open Matrix
open scoped ComplexOrder

/- Restated from scratch. No definition of Main.lean appears in the statements below.
   |T| is written as the positive semidefinite H with H * H = Tᴴ * T, and |T*| as the positive
   semidefinite K with K * K = T * Tᴴ. Sectorial: every unit x has Re x*Tx > 0 and
   |Im x*Tx| ≤ tan α · Re x*Tx. -/

/-- Validity of the coefficient, all sizes. -/
example (α : ℝ) (h0 : 0 < α) (h1 : α < Real.pi / 2) (m : ℕ) (T H K : Matrix (Fin m) (Fin m) ℂ)
    (hT : ∀ x : Fin m → ℂ, star x ⬝ᵥ x = 1 → 0 < (star x ⬝ᵥ (T *ᵥ x)).re ∧
      |(star x ⬝ᵥ (T *ᵥ x)).im| ≤ Real.tan α * (star x ⬝ᵥ (T *ᵥ x)).re)
    (hH : H.PosSemidef) (hH2 : H * H = Tᴴ * T) (hK : K.PosSemidef) (hK2 : K * K = T * Tᴴ) :
    (fromBlocks (((Real.sqrt (1 + Real.sin α ^ 2) / 2 : ℝ) : ℂ) • (H + K)) T Tᴴ
      (((Real.sqrt (1 + Real.sin α ^ 2) / 2 : ℝ) : ℂ) • (H + K))).PosSemidef :=
  ((OAMD.SectorialModulus.sharp_coefficient h0 h1).1 m T H K hT ⟨hH, hH2⟩
    ⟨hK, by rw [hK2, conjTranspose_conjTranspose]⟩).2

/-- Sharpness, already for `2 × 2` matrices. -/
example (α : ℝ) (h0 : 0 < α) (h1 : α < Real.pi / 2) :
    ∃ T H K : Matrix (Fin 2) (Fin 2) ℂ,
      (∀ x : Fin 2 → ℂ, star x ⬝ᵥ x = 1 → 0 < (star x ⬝ᵥ (T *ᵥ x)).re ∧
        |(star x ⬝ᵥ (T *ᵥ x)).im| ≤ Real.tan α * (star x ⬝ᵥ (T *ᵥ x)).re) ∧
      H.PosSemidef ∧ H * H = Tᴴ * T ∧ K.PosSemidef ∧ K * K = T * Tᴴ ∧
      ∀ γ : ℝ, (((γ / 2 : ℝ) : ℂ) • (H + K)).PosSemidef →
        (fromBlocks (((γ / 2 : ℝ) : ℂ) • (H + K)) T Tᴴ (((γ / 2 : ℝ) : ℂ) • (H + K))).PosSemidef →
        Real.sqrt (1 + Real.sin α ^ 2) ≤ γ := by
  obtain ⟨-, ⟨T, H, K, hT, hH, hK, b⟩, -⟩ := OAMD.SectorialModulus.sharp_coefficient h0 h1
  exact ⟨T, H, K, hT, hH.1, hH.2, hK.1, by rw [hK.2, conjTranspose_conjTranspose],
    fun γ h h' => b γ ⟨h, h'⟩⟩

/-- The coefficient beats `min(2^{1/p}, sec α)` for `p = 1` and `p = 2`. -/
example (α : ℝ) (h0 : 0 < α) (h1 : α < Real.pi / 2) :
    Real.sqrt (1 + Real.sin α ^ 2) < min 2 (1 / Real.cos α) ∧
    Real.sqrt (1 + Real.sin α ^ 2) < min (Real.sqrt 2) (1 / Real.cos α) :=
  (OAMD.SectorialModulus.sharp_coefficient h0 h1).2.2

/-- It also beats the earlier public value `(2 / (1 + cos^(2p) α))^(1/p)` for `p = 1` and `p = 2`. -/
example (α : ℝ) (h0 : 0 < α) (h1 : α < Real.pi / 2) :
    Real.sqrt (1 + Real.sin α ^ 2) < 2 / (1 + Real.cos α ^ 2) ∧
    Real.sqrt (1 + Real.sin α ^ 2) < Real.sqrt (2 / (1 + Real.cos α ^ 4)) :=
  OAMD.SectorialModulus.below_earlier_value h0 h1

/-- Any `P ≥ (|T| + |T*|)/2` may replace the arithmetic mean (for the power
means of order `p ≥ 1` this also needs `|T|_1 ≤ |T|_p`, which is not formalised). -/
example (α : ℝ) (h0 : 0 < α) (h1 : α < Real.pi / 2) (m : ℕ) (T H K P : Matrix (Fin m) (Fin m) ℂ)
    (hT : ∀ x : Fin m → ℂ, star x ⬝ᵥ x = 1 → 0 < (star x ⬝ᵥ (T *ᵥ x)).re ∧
      |(star x ⬝ᵥ (T *ᵥ x)).im| ≤ Real.tan α * (star x ⬝ᵥ (T *ᵥ x)).re)
    (hH : H.PosSemidef) (hH2 : H * H = Tᴴ * T) (hK : K.PosSemidef) (hK2 : K * K = T * Tᴴ)
    (hP : P.PosSemidef) (hle : (P - (1 / 2 : ℂ) • (H + K)).PosSemidef) :
    (fromBlocks ((Real.sqrt (1 + Real.sin α ^ 2) : ℂ) • P) T Tᴴ
      ((Real.sqrt (1 + Real.sin α ^ 2) : ℂ) • P)).PosSemidef :=
  (OAMD.SectorialModulus.upper h0 h1 hT ⟨hH, hH2⟩ ⟨hK, by rw [hK2, conjTranspose_conjTranspose]⟩
    hP hle).2

/-- The quadratic symmetric modulus, `p = 2`. The moduli `H`, `K` enter only as witnesses. -/
example (α : ℝ) (h0 : 0 < α) (h1 : α < Real.pi / 2) (m : ℕ) (T H K G : Matrix (Fin m) (Fin m) ℂ)
    (hT : ∀ x : Fin m → ℂ, star x ⬝ᵥ x = 1 → 0 < (star x ⬝ᵥ (T *ᵥ x)).re ∧
      |(star x ⬝ᵥ (T *ᵥ x)).im| ≤ Real.tan α * (star x ⬝ᵥ (T *ᵥ x)).re)
    (hH : H.PosSemidef) (hH2 : H * H = Tᴴ * T) (hK : K.PosSemidef) (hK2 : K * K = T * Tᴴ)
    (hG : G.PosSemidef) (hG2 : G * G = (1 / 2 : ℂ) • (Tᴴ * T + T * Tᴴ)) :
    (fromBlocks ((Real.sqrt (1 + Real.sin α ^ 2) : ℂ) • G) T Tᴴ
      ((Real.sqrt (1 + Real.sin α ^ 2) : ℂ) • G)).PosSemidef :=
  (OAMD.SectorialModulus.quadratic_modulus h0 h1 hT ⟨hH, hH2⟩
    ⟨hK, by rw [hK2, conjTranspose_conjTranspose]⟩ hG hG2).2

#print axioms OAMD.SectorialModulus.sharp_coefficient
#print axioms OAMD.SectorialModulus.least_coefficient
#print axioms OAMD.SectorialModulus.quadratic_modulus
#print axioms OAMD.SectorialModulus.upper
#print axioms OAMD.SectorialModulus.below_earlier_value
