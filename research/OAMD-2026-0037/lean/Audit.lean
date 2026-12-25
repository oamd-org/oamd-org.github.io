import Main

/-!
The main statements written out in Mathlib terms, without the definitions of `Main.lean`.
`GL (Fin n) K` is Mathlib's group of invertible `n × n` matrices, `Sylow p G` its type of Sylow
`p`-subgroups, `orderOf` the order of a group element. Each statement is derived from the theorem
of `Main.lean` that it restates.
-/

open Matrix

/-- Conjecture 17 of arXiv:2601.12613v1 for one field `K` with `q` elements and one `n ≥ 2` says:
a set `F` of matrices is a largest pairwise `p`-singular family if and only if it is `a P b` for
some Sylow `p`-subgroup `P`. This is true exactly when `q = 2` and `n ≤ 3`. -/
theorem audit_main (K : Type*) [Field K] [Fintype K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (n : ℕ) (hn : 2 ≤ n) :
    (∀ F : Finset (GL (Fin n) K),
      ((∀ g ∈ F, ∀ h ∈ F, g ≠ h → p ∣ orderOf (g * h⁻¹)) ∧
        ∀ F' : Finset (GL (Fin n) K),
          (∀ g ∈ F', ∀ h ∈ F', g ≠ h → p ∣ orderOf (g * h⁻¹)) → F'.card ≤ F.card) ↔
      ∃ (P : Sylow p (GL (Fin n) K)) (a b : GL (Fin n) K),
        ∀ x, x ∈ F ↔ ∃ u ∈ P, x = a * u * b) ↔
    (Fintype.card K = 2 ∧ n ≤ 3) :=
  OAMD.SylowTwist.sylowExtremal_GL_iff p n hn

/-- In every other case some pairwise `p`-singular family has exactly as many members as a Sylow
`p`-subgroup but is not of the form `a P b`. -/
theorem audit_family (K : Type*) [Field K] [Fintype K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (n : ℕ) (hn : 2 ≤ n) (h : ¬ (Fintype.card K = 2 ∧ n ≤ 3)) :
    ∃ F : Finset (GL (Fin n) K),
      (∀ g ∈ F, ∀ h ∈ F, g ≠ h → p ∣ orderOf (g * h⁻¹)) ∧
      (∀ P : Sylow p (GL (Fin n) K), F.card = Nat.card P) ∧
      ¬ ∃ (P : Sylow p (GL (Fin n) K)) (a b : GL (Fin n) K),
          ∀ x, x ∈ F ↔ ∃ u ∈ P, x = a * u * b :=
  OAMD.SylowTwist.hasTwist_GL p n hn h

/-- For `n ≥ 3`, except `q = 2`, `n = 3`, some pairwise `p`-singular family of the size of a Sylow
`p`-subgroup does not become a set `a P b` when each member `g` is multiplied by a scalar `c g`,
for any choice of the nonzero scalars. -/
theorem audit_scalar_family (K : Type*) [Field K] [Fintype K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (n : ℕ) (hn : 3 ≤ n) (h : ¬ (Fintype.card K = 2 ∧ n = 3)) :
    ∃ F : Finset (GL (Fin n) K),
      (∀ g ∈ F, ∀ h ∈ F, g ≠ h → p ∣ orderOf (g * h⁻¹)) ∧
      (∀ P : Sylow p (GL (Fin n) K), F.card = Nat.card P) ∧
      ¬ ∃ (c : GL (Fin n) K → Kˣ) (P : Sylow p (GL (Fin n) K)) (a b : GL (Fin n) K),
          ∀ x : GL (Fin n) K,
            (∃ g ∈ F, (x : Matrix (Fin n) (Fin n) K) = (c g : K) • (g : Matrix (Fin n) (Fin n) K)) ↔
              ∃ u ∈ P, x = a * u * b :=
  OAMD.SylowTwist.hasScalarTwist_GL p n hn h

/-- For `n ≥ 3`: the pairwise `p`-singular families of largest size are exactly those that some
choice of scalars turns into a set `a P b` if and only if `q = 2` and `n = 3`. -/
theorem audit_scalar_main (K : Type*) [Field K] [Fintype K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (n : ℕ) (hn : 3 ≤ n) :
    (∀ F : Finset (GL (Fin n) K), (∀ g ∈ F, ∀ h ∈ F, g ≠ h → p ∣ orderOf (g * h⁻¹)) →
      (((∀ g ∈ F, ∀ h ∈ F, g ≠ h → p ∣ orderOf (g * h⁻¹)) ∧
        ∀ F' : Finset (GL (Fin n) K),
          (∀ g ∈ F', ∀ h ∈ F', g ≠ h → p ∣ orderOf (g * h⁻¹)) → F'.card ≤ F.card) ↔
      ∃ (c : GL (Fin n) K → Kˣ) (P : Sylow p (GL (Fin n) K)) (a b : GL (Fin n) K),
        ∀ x : GL (Fin n) K,
          (∃ g ∈ F, (x : Matrix (Fin n) (Fin n) K) = (c g : K) • (g : Matrix (Fin n) (Fin n) K)) ↔
            ∃ u ∈ P, x = a * u * b)) ↔
    (Fintype.card K = 2 ∧ n = 3) :=
  OAMD.SylowTwist.scalarSylowExtremal_GL_iff p n hn

/-- The order of a Sylow `p`-subgroup of `GL n K` is `q ^ (0 + 1 + ⋯ + (n - 1))`. -/
theorem audit_card (K : Type*) [Field K] [Fintype K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (n : ℕ) (P : Sylow p (GL (Fin n) K)) :
    Nat.card P = Fintype.card K ^ (n * (n - 1) / 2) := by
  rw [OAMD.SylowTwist.card_sylow n P, Fin.sum_univ_eq_sum_range (fun i => i) n,
    Finset.sum_range_id]

/-- The symmetric group on `n ≥ 5` points, with `p = 2`: some family of the size of a Sylow
`2`-subgroup, in which all quotients of distinct members have even order, is not of the form
`a P b`. -/
theorem audit_perm (n : ℕ) (hn : 5 ≤ n) :
    ∃ F : Finset (Equiv.Perm (Fin n)),
      (∀ g ∈ F, ∀ h ∈ F, g ≠ h → 2 ∣ orderOf (g * h⁻¹)) ∧
      (∀ P : Sylow 2 (Equiv.Perm (Fin n)), F.card = Nat.card P) ∧
      ¬ ∃ (P : Sylow 2 (Equiv.Perm (Fin n))) (a b : Equiv.Perm (Fin n)),
          ∀ x, x ∈ F ↔ ∃ u ∈ P, x = a * u * b := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  exact OAMD.SylowTwist.hasTwist_perm m

#print axioms audit_main
#print axioms audit_family
#print axioms audit_scalar_family
#print axioms audit_scalar_main
#print axioms audit_card
#print axioms audit_perm
