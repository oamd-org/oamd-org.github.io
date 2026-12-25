import Main

/-!
Restatement from scratch.  Only Mathlib notions are used: `EuclideanSpace ℂ (Fin 2)` is `ℂ²` with the
Euclidean norm, `‖·‖` on `→L[ℂ]` is the operator (spectral) norm, `resolvent A z = (z - A)⁻¹`.
-/

/-- The exact constant for every `K ≥ 1`. -/
theorem audit_sharp (K : ℝ) (hK : 1 ≤ K) :
    IsGreatest
      {x : ℝ | ∃ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
        (∀ z : ℂ, 0 < z.re → z ∈ resolventSet ℂ A ∧ z.re * ‖resolvent A z‖ ≤ K) ∧
        ∃ t : ℝ, 0 ≤ t ∧ x = ‖NormedSpace.exp ((t : ℂ) • A)‖}
      (K + Real.sqrt (K ^ 2 - 1)) :=
  OAMD.KreissTwo.sharp_kreiss_two K hK

/-- The supremum of `M(A) / Kr(A)` over stable `A` is `2`. -/
theorem audit_ratio :
    IsLUB
      {ρ : ℝ | ∃ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
        (∀ z ∈ spectrum ℂ A, z.re < 0) ∧ ∃ K M : ℝ,
          IsLUB {x : ℝ | ∃ z : ℂ, 0 < z.re ∧ x = z.re * ‖resolvent A z‖} K ∧
          IsLUB {x : ℝ | ∃ t : ℝ, 0 ≤ t ∧ x = ‖NormedSpace.exp ((t : ℂ) • A)‖} M ∧ ρ = M / K} 2 :=
  OAMD.KreissTwo.ratio_two.1

/-- The value `2` is not attained. -/
theorem audit_ratio_strict (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (hA : ∀ z ∈ spectrum ℂ A, z.re < 0) (K M : ℝ)
    (hK : IsLUB {x : ℝ | ∃ z : ℂ, 0 < z.re ∧ x = z.re * ‖resolvent A z‖} K)
    (hM : IsLUB {x : ℝ | ∃ t : ℝ, 0 ≤ t ∧ x = ‖NormedSpace.exp ((t : ℂ) • A)‖} M) : M / K < 2 :=
  OAMD.KreissTwo.ratio_two.2 A hA K M hK hM

#print axioms audit_sharp
#print axioms audit_ratio
#print axioms audit_ratio_strict
