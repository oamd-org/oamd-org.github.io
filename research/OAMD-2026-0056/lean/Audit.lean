import Main

open Matrix
open scoped ComplexOrder

/-- Largest norm. The set is written out: `m ≤ A ≤ M`, `X` and `Y` have orthonormal columns and orthogonal ranges,
`Φ` is linear, unital and 2-positive; the norm is that of the operator on the Euclidean space. -/
theorem audit_norm (m M : ℝ) (hm : 0 < m) (hmM : m < M) :
    IsGreatest {c : ℝ | ∃ (h d k : Type) (_ : Fintype h) (_ : DecidableEq h) (_ : Fintype d) (_ : DecidableEq d)
      (_ : Fintype k) (_ : DecidableEq k) (A : Matrix h h ℂ) (X Y : Matrix h d ℂ)
      (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix k k ℂ),
      (A - (m : ℂ) • 1).PosSemidef ∧ ((M : ℂ) • 1 - A).PosSemidef ∧ Xᴴ * X = 1 ∧ Yᴴ * Y = 1 ∧ Xᴴ * Y = 0 ∧
      Φ 1 = 1 ∧ (∀ P Q R S : Matrix d d ℂ, (fromBlocks P Q R S).PosSemidef →
        (fromBlocks (Φ P) (Φ Q) (Φ R) (Φ S)).PosSemidef) ∧
      c = ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
        (Φ (Xᴴ * A * Y) * (Φ (Yᴴ * A * Y))⁻¹ * Φ (Yᴴ * A * X) * (Φ (Xᴴ * A * X))⁻¹))‖}
      (if M + m ≤ (1 + √5) * √(m * M) then ((M - m) / (M + m)) ^ 2
        else (M + m) ^ 2 / (4 * √(m * M) * (M + m + √(m * M)))) := by
  have H := OAMD.Wielandt.norm_sharp hm hmM
  constructor
  · obtain ⟨h, d, k, i1, i2, i3, i4, i5, i6, A, X, Y, Φ, a, hc⟩ := H.1
    exact ⟨h, d, k, i1, i2, i3, i4, i5, i6, A, X, Y, Φ, a.lower, a.upper, a.isoX, a.isoY, a.orth, a.phi.map_one,
      a.phi.two_pos, hc⟩
  · rintro c ⟨h, d, k, i1, i2, i3, i4, i5, i6, A, X, Y, Φ, a1, a2, a3, a4, a5, a6, a7, hc⟩
    exact H.2 ⟨h, d, k, i1, i2, i3, i4, i5, i6, A, X, Y, Φ, ⟨a1, a2, a3, a4, a5, ⟨a6, a7⟩⟩, hc⟩

/-- Largest `|⟨u, Γ u⟩|` over unit vectors `u`. -/
theorem audit_radius (m M : ℝ) (hm : 0 < m) (hmM : m < M) :
    IsGreatest {c : ℝ | ∃ (h d k : Type) (_ : Fintype h) (_ : DecidableEq h) (_ : Fintype d) (_ : DecidableEq d)
      (_ : Fintype k) (_ : DecidableEq k) (A : Matrix h h ℂ) (X Y : Matrix h d ℂ)
      (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix k k ℂ) (u : k → ℂ),
      (A - (m : ℂ) • 1).PosSemidef ∧ ((M : ℂ) • 1 - A).PosSemidef ∧ Xᴴ * X = 1 ∧ Yᴴ * Y = 1 ∧ Xᴴ * Y = 0 ∧
      Φ 1 = 1 ∧ (∀ P Q R S : Matrix d d ℂ, (fromBlocks P Q R S).PosSemidef →
        (fromBlocks (Φ P) (Φ Q) (Φ R) (Φ S)).PosSemidef) ∧ star u ⬝ᵥ u = 1 ∧
      c = ‖star u ⬝ᵥ ((Φ (Xᴴ * A * Y) * (Φ (Yᴴ * A * Y))⁻¹ * Φ (Yᴴ * A * X) * (Φ (Xᴴ * A * X))⁻¹) *ᵥ u)‖}
      (if M + m ≤ 4 * √(m * M) then ((M - m) / (M + m)) ^ 2 else (M + m + 2 * √(m * M)) / (8 * √(m * M))) := by
  have H := OAMD.Wielandt.radius_sharp hm hmM
  constructor
  · obtain ⟨h, d, k, i1, i2, i3, i4, i5, i6, A, X, Y, Φ, u, a, hu, hc⟩ := H.1
    exact ⟨h, d, k, i1, i2, i3, i4, i5, i6, A, X, Y, Φ, u, a.lower, a.upper, a.isoX, a.isoY, a.orth, a.phi.map_one,
      a.phi.two_pos, hu, hc⟩
  · rintro c ⟨h, d, k, i1, i2, i3, i4, i5, i6, A, X, Y, Φ, u, a1, a2, a3, a4, a5, a6, a7, hu, hc⟩
    exact H.2 ⟨h, d, k, i1, i2, i3, i4, i5, i6, A, X, Y, Φ, u, ⟨a1, a2, a3, a4, a5, ⟨a6, a7⟩⟩, hu, hc⟩

/-- Lin's constant bounds the norm for all isometries and all `Φ` exactly when `M + m ≤ (1 + √5) √(mM)`. -/
theorem audit_norm_iff (m M : ℝ) (hm : 0 < m) (hmM : m < M) :
    (∀ (h d k : Type) (_ : Fintype h) (_ : DecidableEq h) (_ : Fintype d) (_ : DecidableEq d)
      (_ : Fintype k) (_ : DecidableEq k) (A : Matrix h h ℂ) (X Y : Matrix h d ℂ)
      (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix k k ℂ),
      (A - (m : ℂ) • 1).PosSemidef → ((M : ℂ) • 1 - A).PosSemidef → Xᴴ * X = 1 → Yᴴ * Y = 1 → Xᴴ * Y = 0 →
      Φ 1 = 1 → (∀ P Q R S : Matrix d d ℂ, (fromBlocks P Q R S).PosSemidef →
        (fromBlocks (Φ P) (Φ Q) (Φ R) (Φ S)).PosSemidef) →
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
        (Φ (Xᴴ * A * Y) * (Φ (Yᴴ * A * Y))⁻¹ * Φ (Yᴴ * A * X) * (Φ (Xᴴ * A * X))⁻¹))‖ ≤ ((M - m) / (M + m)) ^ 2)
    ↔ M + m ≤ (1 + √5) * √(m * M) := by
  rw [← OAMD.Wielandt.lin_norm_iff hm hmM]
  constructor
  · rintro H c ⟨h, d, k, i1, i2, i3, i4, i5, i6, A, X, Y, Φ, a, rfl⟩
    exact H h d k i1 i2 i3 i4 i5 i6 A X Y Φ a.lower a.upper a.isoX a.isoY a.orth a.phi.map_one a.phi.two_pos
  · intro H h d k i1 i2 i3 i4 i5 i6 A X Y Φ a1 a2 a3 a4 a5 a6 a7
    exact H _ ⟨h, d, k, i1, i2, i3, i4, i5, i6, A, X, Y, Φ, ⟨a1, a2, a3, a4, a5, ⟨a6, a7⟩⟩, rfl⟩

/-- The real part version holds for all isometries and all `Φ` exactly when `M + m ≤ 4 √(mM)`. -/
theorem audit_real_part_iff (m M : ℝ) (hm : 0 < m) (hmM : m < M) :
    (∀ (h d k : Type) (_ : Fintype h) (_ : DecidableEq h) (_ : Fintype d) (_ : DecidableEq d)
      (_ : Fintype k) (_ : DecidableEq k) (A : Matrix h h ℂ) (X Y : Matrix h d ℂ)
      (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix k k ℂ) (Γ : Matrix k k ℂ),
      (A - (m : ℂ) • 1).PosSemidef → ((M : ℂ) • 1 - A).PosSemidef → Xᴴ * X = 1 → Yᴴ * Y = 1 → Xᴴ * Y = 0 →
      Φ 1 = 1 → (∀ P Q R S : Matrix d d ℂ, (fromBlocks P Q R S).PosSemidef →
        (fromBlocks (Φ P) (Φ Q) (Φ R) (Φ S)).PosSemidef) →
      Γ = Φ (Xᴴ * A * Y) * (Φ (Yᴴ * A * Y))⁻¹ * Φ (Yᴴ * A * X) * (Φ (Xᴴ * A * X))⁻¹ →
      ((((M - m) / (M + m)) ^ 2 : ℝ) • (1 : Matrix k k ℂ) - (1 / 2 : ℝ) • (Γ + Γᴴ)).PosSemidef)
    ↔ M + m ≤ 4 * √(m * M) := by
  rw [← OAMD.Wielandt.lin_real_part_iff hm hmM]
  constructor
  · intro H h d k i1 i2 i3 i4 i5 i6 A X Y Φ a
    exact H h d k i1 i2 i3 i4 i5 i6 A X Y Φ _ a.lower a.upper a.isoX a.isoY a.orth a.phi.map_one a.phi.two_pos rfl
  · rintro H h d k i1 i2 i3 i4 i5 i6 A X Y Φ Γ a1 a2 a3 a4 a5 a6 a7 rfl
    exact H h d k i1 i2 i3 i4 i5 i6 A X Y Φ ⟨a1, a2, a3, a4, a5, ⟨a6, a7⟩⟩

/-- Two-sided bound for the real part of `Γ`, with the constant of `audit_radius`. -/
theorem audit_real_part_bound (m M : ℝ) (hm : 0 < m) (hmM : m < M)
    (h d k : Type) [Fintype h] [DecidableEq h] [Fintype d] [DecidableEq d] [Fintype k] [DecidableEq k]
    (A : Matrix h h ℂ) (X Y : Matrix h d ℂ) (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix k k ℂ) (Γ : Matrix k k ℂ) (c : ℝ)
    (a1 : (A - (m : ℂ) • 1).PosSemidef) (a2 : ((M : ℂ) • 1 - A).PosSemidef)
    (a3 : Xᴴ * X = 1) (a4 : Yᴴ * Y = 1) (a5 : Xᴴ * Y = 0) (a6 : Φ 1 = 1)
    (a7 : ∀ P Q R S : Matrix d d ℂ, (fromBlocks P Q R S).PosSemidef →
      (fromBlocks (Φ P) (Φ Q) (Φ R) (Φ S)).PosSemidef)
    (hΓ : Γ = Φ (Xᴴ * A * Y) * (Φ (Yᴴ * A * Y))⁻¹ * Φ (Yᴴ * A * X) * (Φ (Xᴴ * A * X))⁻¹)
    (hc : c = if M + m ≤ 4 * √(m * M) then ((M - m) / (M + m)) ^ 2
      else (M + m + 2 * √(m * M)) / (8 * √(m * M))) :
    ((c : ℂ) • (1 : Matrix k k ℂ) - (1 / 2 : ℂ) • (Γ + Γᴴ)).PosSemidef ∧
    ((c : ℂ) • (1 : Matrix k k ℂ) + (1 / 2 : ℂ) • (Γ + Γᴴ)).PosSemidef := by
  subst hΓ hc
  exact OAMD.Wielandt.real_part_bound hm hmM ⟨a1, a2, a3, a4, a5, ⟨a6, a7⟩⟩

/-- With partial isometries on one space (`X X* X = X`, `Y Y* Y = Y`, `X* Y = 0`), as in the original wording, and with
both inverses genuine, the norm exceeds every `K` for every `0 < m < M`, already on a four-dimensional space. -/
theorem audit_partial_isometries (m M : ℝ) (hm : 0 < m) (hmM : m < M) (K : ℝ) :
    ∃ (h : Type) (_ : Fintype h) (_ : DecidableEq h) (A X Y : Matrix h h ℂ)
      (Φ : Matrix h h ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ), Fintype.card h = 4 ∧
      (A - (m : ℂ) • 1).PosSemidef ∧ ((M : ℂ) • 1 - A).PosSemidef ∧ X * Xᴴ * X = X ∧ Y * Yᴴ * Y = Y ∧ Xᴴ * Y = 0 ∧
      Φ 1 = 1 ∧ (∀ P Q R S : Matrix h h ℂ, (fromBlocks P Q R S).PosSemidef →
        (fromBlocks (Φ P) (Φ Q) (Φ R) (Φ S)).PosSemidef) ∧
      IsUnit (Φ (Xᴴ * A * X)).det ∧ IsUnit (Φ (Yᴴ * A * Y)).det ∧
      K < ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
        (Φ (Xᴴ * A * Y) * (Φ (Yᴴ * A * Y))⁻¹ * Φ (Yᴴ * A * X) * (Φ (Xᴴ * A * X))⁻¹))‖ := by
  obtain ⟨A, X, Y, Φ, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := OAMD.Wielandt.partial_isometries_unbounded hm hmM K
  exact ⟨Fin 2 ⊕ Fin 2, inferInstance, inferInstance, A, X, Y, Φ, rfl, a1, a2, a3, a4, a5, a6.map_one, a6.two_pos,
    a7, a8, a9⟩

#print axioms audit_norm
#print axioms audit_radius
#print axioms audit_norm_iff
#print axioms audit_real_part_iff
#print axioms audit_real_part_bound
#print axioms audit_partial_isometries
#print axioms OAMD.Wielandt.example_integer
