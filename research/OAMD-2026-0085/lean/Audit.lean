import Main
open Finset

/-- The question of O'Neill, answered: for odd `k`, more than `n` sets of size `k` on `n` points
always have at least five pairs with odd intersection exactly when `k = 1 mod 4`.
The number of pairs is written out. -/
theorem question (k : ℕ) (hk : Odd k) :
    (∀ n : ℕ, ∀ F : Finset (Finset (Fin n)), (∀ A ∈ F, A.card = k) → n + 1 ≤ F.card →
      5 ≤ ((F.powersetCard 2).filter
        fun P => ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧ Odd (A ∩ B).card).card)
      ↔ k % 4 = 1 :=
  OAMD.Oddtown.uniform_iff k (Nat.odd_iff.1 hk)

/-- The question as it is printed, with the bound 4 for `k = 3` and the bound 5 for larger odd `k`:
the answer is yes exactly when `k = 1 mod 4`. -/
theorem printed_question (k : ℕ) (hk : Odd k) (_h3 : 3 ≤ k) :
    (∀ n : ℕ, ∀ F : Finset (Finset (Fin n)), (∀ A ∈ F, A.card = k) → n + 1 ≤ F.card →
      (if k = 3 then 4 else 5) ≤ ((F.powersetCard 2).filter
        fun P => ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧ Odd (A ∩ B).card).card)
      ↔ k % 4 = 1 := by
  have odd := Nat.odd_iff.1 hk
  constructor
  · intro h
    by_contra no
    obtain ⟨n, -, F, a, b, c⟩ := OAMD.Oddtown.three_odd_pairs_large k (by omega) 0
    have d := h n F a b.ge
    change _ ≤ OAMD.Oddtown.op F at d
    rw [c] at d
    split at d <;> omega
  · intro h n F a b
    rw [ite_eq_right (by omega : k ≠ 3)]
    exact (question k hk).2 h n F a b

/-- For `k = 3 mod 4` three pairs are possible, with `n + 1` sets and `n` as large as we like. -/
theorem three (k : ℕ) (hk : k % 4 = 3) (N : ℕ) :
    ∃ n ≥ N, ∃ F : Finset (Finset (Fin n)), (∀ A ∈ F, A.card = k) ∧ F.card = n + 1 ∧
      ((F.powersetCard 2).filter
        fun P => ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧ Odd (A ∩ B).card).card = 3 :=
  OAMD.Oddtown.three_odd_pairs_large k hk N

/-- The case `k = 3`: six triples on five points with only three odd intersections. -/
theorem six_triples : ∃ F : Finset (Finset (Fin 5)), (∀ A ∈ F, A.card = 3) ∧ F.card = 5 + 1 ∧
    ((F.powersetCard 2).filter
      fun P => ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧ Odd (A ∩ B).card).card = 3 :=
  ⟨OAMD.Oddtown.small, OAMD.Oddtown.small_spec⟩

/-- The lower bound needs only sizes `1 mod 4`, on any finite ground set. -/
theorem five {α : Type*} [Fintype α] [DecidableEq α] (F : Finset (Finset α))
    (h : ∀ A ∈ F, A.card % 4 = 1) (big : Fintype.card α < F.card) :
    5 ≤ ((F.powersetCard 2).filter
      fun P => ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧ Odd (A ∩ B).card).card :=
  OAMD.Oddtown.five_le_op F h big

#print axioms question
#print axioms printed_question
#print axioms three
#print axioms six_triples
#print axioms five
