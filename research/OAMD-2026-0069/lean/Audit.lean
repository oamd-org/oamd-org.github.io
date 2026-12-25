import Main

/-! The main statements again, without the definitions of `Main.lean`. -/

open Finset

/-- For every `0 < t ≤ 1/20` there is a function `N` of nonnegative vectors that is symmetric, unchanged
by adding a zero coordinate, and bounds the permanent of every nonnegative square matrix by the product of
its values at the rows, and that is smaller at `(1, t, t)` than the random-order factor. -/
theorem audit_not_minimal (t : ℝ) (ht : 0 < t) (ht20 : t ≤ 1 / 20) :
    ∃ N : (n : ℕ) → (Fin n → ℝ) → ℝ,
      (∀ n (a : Fin n → ℝ), (∀ j, 0 ≤ a j) → 0 ≤ N n a) ∧
      (∀ n (a : Fin n → ℝ) (e : Equiv.Perm (Fin n)), N n (fun j => a (e j)) = N n a) ∧
      (∀ n (a : Fin n → ℝ), N (n + 1) (Fin.snoc (α := fun _ => ℝ) a 0) = N n a) ∧
      (∀ n (A : Fin n → Fin n → ℝ), (∀ i j, 0 ≤ A i j) →
        ∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i) ≤ ∏ i, N n (A i)) ∧
      N 3 ![1, t, t] = Real.exp (t ^ 2 + 4 * t ^ 3 / (1 - 2 * t)) ∧
      N 3 ![1, t, t] < Real.exp (sSup {v : ℝ | ∃ p : Fin 3 → ℝ, (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧
        (∀ j, (![1, t, t] : Fin 3 → ℝ) j = 0 → p j = 0) ∧
        v = (∑ π : Equiv.Perm (Fin 3), ∑ j,
              p j * Real.log ((∑ k, if π j ≤ π k then p k else 0) / p j)) / (Nat.factorial 3 : ℝ)
            + ∑ j, p j * Real.log ((![1, t, t] : Fin 3 → ℝ) j)}) := by
  obtain ⟨N, hN, h1, h2⟩ := OAMD.RowFactor.not_minimal ht ht20
  exact ⟨N, hN.nonneg, hN.symm, hN.pad, hN.bound, h1, h2⟩

/-- The bound for matrices in which every row has one entry `1`, two entries `t` and zeros. -/
theorem audit_per_le (t : ℝ) (ht : 0 < t) (ht4 : t ≤ 1 / 4) (n : ℕ) (A : Fin n → Fin n → ℝ)
    (h1 : ∀ i, (univ.filter fun j => A i j = 1).card = 1)
    (h2 : ∀ i, (univ.filter fun j => A i j = t).card = 2)
    (h3 : ∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = t) :
    ∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i)
      ≤ Real.exp (t ^ 2 + 4 * t ^ 3 / (1 - 2 * t)) ^ n :=
  OAMD.RowFactor.per_le ht ht4 A fun i =>
    ⟨by rw [← card_filter]; exact h1 i, by rw [← card_filter]; exact h2 i, h3 i⟩

/-- With two positive entries no admissible function is smaller than the random-order factor. -/
theorem audit_minimal_two (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (N : (n : ℕ) → (Fin n → ℝ) → ℝ)
    (N0 : ∀ n (a : Fin n → ℝ), (∀ j, 0 ≤ a j) → 0 ≤ N n a)
    (N1 : ∀ n (a : Fin n → ℝ) (e : Equiv.Perm (Fin n)), N n (fun j => a (e j)) = N n a)
    (N2 : ∀ n (a : Fin n → ℝ), N (n + 1) (Fin.snoc (α := fun _ => ℝ) a 0) = N n a)
    (N3 : ∀ n (A : Fin n → Fin n → ℝ), (∀ i j, 0 ≤ A i j) →
      ∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i) ≤ ∏ i, N n (A i)) :
    Real.exp (sSup {v : ℝ | ∃ p : Fin 2 → ℝ, (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧
        (∀ j, (![a, b] : Fin 2 → ℝ) j = 0 → p j = 0) ∧
        v = (∑ π : Equiv.Perm (Fin 2), ∑ j,
              p j * Real.log ((∑ k, if π j ≤ π k then p k else 0) / p j)) / (Nat.factorial 2 : ℝ)
            + ∑ j, p j * Real.log ((![a, b] : Fin 2 → ℝ) j)}) ≤ N 2 ![a, b] :=
  OAMD.RowFactor.minimal_two ha hb ⟨N0, N1, N2, N3⟩

#print axioms audit_not_minimal
#print axioms audit_per_le
#print axioms audit_minimal_two
