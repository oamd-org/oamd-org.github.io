import Main
open MonoidAlgebra OAMD.FrobeniusMonoid

/-! The theorems repeated without any definition of this study.  "`ℂ₀M` is Frobenius" is written out as: there is a linear
form on `ℂM` that kills the zero of `M` and whose left and right radicals are exactly `ℂ·0`.  Membership in `I_χ` is written
out with left stabilisers. -/

/-- Theorem 1. -/
example (G : Type) [Group G] [Fintype G] :
    ∃ (M : Type) (_ : MonoidWithZero M) (_ : Fintype M),
      Nonempty (Mˣ ≃* G) ∧ Fintype.card M = 4 * Fintype.card G + 5 ∧
      (∀ m n : M, ¬ IsUnit m → ¬ IsUnit (m * n) ∧ ¬ IsUnit (n * m)) ∧
      (∀ l : List M, l.length = 4 → (∀ m ∈ l, ¬ IsUnit m) → l.prod = 0) ∧
      (∃ m n k : M, ¬ IsUnit m ∧ ¬ IsUnit n ∧ ¬ IsUnit k ∧ m * n * k ≠ 0) ∧
      (∀ e : M, e * e = e → e = 0 ∨ e = 1) ∧
      (Nontrivial G → ∃ (m : M) (g : Mˣ), ∀ h : Mˣ, m * g ≠ h * m) ∧
      (∃ l : MonoidAlgebra ℂ M →ₗ[ℂ] ℂ, l (single 0 1) = 0 ∧
        (∀ x, (∀ y, l (x * y) = 0) → ∃ c : ℂ, x = single 0 c) ∧
        ∀ y, (∀ x, l (x * y) = 0) → ∃ c : ℂ, y = single 0 c) ∧
      ∃ a x : M, ∀ χ : Mˣ →* ℂˣ, (∃ g, χ g ≠ 1) →
        (∃ g : Mˣ, g * a = a ∧ χ g ≠ 1) ∧ ∀ g : Mˣ, g * (x * a) = x * a → χ g = 1 := by
  obtain ⟨M, i, j, h1, h2, ⟨h3, -, -⟩, h4, h5, h6, h7, h8, a, x, h9⟩ := every_group G
  refine ⟨M, i, j, h1, h2, h3, h5, h6, h4, h7, isFrobenius_iff.1 h8, a, x, ?_⟩
  rintro χ ⟨g, hg⟩
  obtain ⟨u, v⟩ := h9 χ (fun e => hg (by rw [e]; rfl))
  refine ⟨u, fun g hg => ?_⟩
  by_contra h
  exact v ⟨g, hg, h⟩

/-- Theorem 2. -/
example {M : Type} [MonoidWithZero M] [Fintype M] (cyc : IsCyclic Mˣ)
    (F : ∃ l : MonoidAlgebra ℂ M →ₗ[ℂ] ℂ, l (single 0 1) = 0 ∧
        (∀ x, (∀ y, l (x * y) = 0) → ∃ c : ℂ, x = single 0 c) ∧
        ∀ y, (∀ x, l (x * y) = 0) → ∃ c : ℂ, y = single 0 c)
    (wd : ∀ (m : M) (g : Mˣ), ∃ h : Mˣ, m * g = h * m) (χ : Mˣ →* ℂˣ) (a x : M)
    (ha : ∃ g : Mˣ, g * a = a ∧ χ g ≠ 1) :
    (∃ g : Mˣ, g * (x * a) = x * a ∧ χ g ≠ 1) ∧ ∃ g : Mˣ, g * (a * x) = a * x ∧ χ g ≠ 1 :=
  cyclic_ideal (isFrobenius_iff.2 F) wd χ a ha x

/-- The known fact on products of three nonunits. -/
example {M : Type} [MonoidWithZero M] [Fintype M]
    (F : ∃ l : MonoidAlgebra ℂ M →ₗ[ℂ] ℂ, l (single 0 1) = 0 ∧
        (∀ x, (∀ y, l (x * y) = 0) → ∃ c : ℂ, x = single 0 c) ∧
        ∀ y, (∀ x, l (x * y) = 0) → ∃ c : ℂ, y = single 0 c)
    (N3 : ∀ m n k : M, ¬ IsUnit m → ¬ IsUnit n → ¬ IsUnit k → m * n * k = 0) (χ : Mˣ →* ℂˣ) (a x : M)
    (ha : ∃ g : Mˣ, g * a = a ∧ χ g ≠ 1) :
    (∃ g : Mˣ, g * (x * a) = x * a ∧ χ g ≠ 1) ∧ ∃ g : Mˣ, g * (a * x) = a * x ∧ χ g ≠ 1 :=
  ideal_of_cube_zero (isFrobenius_iff.2 F) N3 χ a ha x

#print axioms every_group
#print axioms cyclic_ideal
#print axioms ideal_of_cube_zero
#print axioms isFrobenius_iff
