import Main

/-! Audit: the headline statements restated from scratch, with the helper predicates
`HasIdemSub` and `HasOneSub` written out, and closed by the theorems of `Main`.
A "subsequence" of `t : Fin ℓ → R` is a nonempty set of positions `s`; its product is
`∏ a ∈ s, t a`; "idempotent" is written as `x * x = x`. -/

open Finset

/-- Theorem A, for any exponents `k M` with `M ^ k M = M ^ (k M + 1)`. -/
theorem audit_ring {R : Type*} [CommRing R] [Finite R] (k : MaximalSpectrum R → ℕ)
    (hk : ∀ M : MaximalSpectrum R, M.asIdeal ^ k M = M.asIdeal ^ (k M + 1)) (ℓ : ℕ)
    (hD : ∀ u : Fin ℓ → Rˣ × (∀ M : MaximalSpectrum R, Multiplicative (ZMod (k M))),
      ∃ s : Finset (Fin ℓ), s.Nonempty ∧ ∏ a ∈ s, u a = 1)
    (t : Fin ℓ → R) :
    ∃ s : Finset (Fin ℓ), s.Nonempty ∧ (∏ a ∈ s, t a) * (∏ a ∈ s, t a) = ∏ a ∈ s, t a :=
  EBLift.ring_hasIdemSub k hk ℓ hD t

/-- The index used in `Main` is Wang's `Ind`: the least `k` with `I ^ k = I ^ (k + 1)`. -/
theorem audit_ind {R : Type*} [CommRing R] [Finite R] (I : Ideal R) :
    I ^ EBLift.ind I = I ^ (EBLift.ind I + 1) ∧ ∀ j < EBLift.ind I, I ^ j ≠ I ^ (j + 1) :=
  ⟨EBLift.ind_spec I, fun _ hj => EBLift.ind_min I hj⟩

/-- Theorem A with Wang's index. -/
theorem audit_ring_ind {R : Type*} [CommRing R] [Finite R] (ℓ : ℕ)
    (hD : ∀ u : Fin ℓ → Rˣ × (∀ M : MaximalSpectrum R, Multiplicative (ZMod (EBLift.ind M.asIdeal))),
      ∃ s : Finset (Fin ℓ), s.Nonempty ∧ ∏ a ∈ s, u a = 1)
    (t : Fin ℓ → R) :
    ∃ s : Finset (Fin ℓ), s.Nonempty ∧ (∏ a ∈ s, t a) * (∏ a ∈ s, t a) = ∏ a ∈ s, t a :=
  EBLift.ring_hasIdemSub_ind ℓ hD t

/-- Wang's lower-bound construction. -/
theorem audit_lower {R : Type*} [CommRing R] [Finite R] [Fintype (MaximalSpectrum R)] {L0 : ℕ}
    (a : Fin L0 → Rˣ) (ha : ¬ ∃ s : Finset (Fin L0), s.Nonempty ∧ ∏ i ∈ s, a i = 1) :
    ∃ t : Fin (L0 + ∑ M : MaximalSpectrum R, (EBLift.ind M.asIdeal - 1)) → R,
      ¬ ∃ s : Finset (Fin (L0 + ∑ M : MaximalSpectrum R, (EBLift.ind M.asIdeal - 1))),
        s.Nonempty ∧ (∏ i ∈ s, t i) * (∏ i ∈ s, t i) = ∏ i ∈ s, t i :=
  EBLift.exists_free_seq a ha

/-- Corollary B. -/
theorem audit_corollaryB {R : Type*} [CommRing R] [Finite R] [Fintype (MaximalSpectrum R)]
    (L0 : ℕ) (a : Fin L0 → Rˣ) (ha : ¬ ∃ s : Finset (Fin L0), s.Nonempty ∧ ∏ i ∈ s, a i = 1)
    (hD : ∀ u : Fin (L0 + 1 + ∑ M : MaximalSpectrum R, (EBLift.ind M.asIdeal - 1)) →
      Rˣ × (∀ M : MaximalSpectrum R, Multiplicative (ZMod (EBLift.ind M.asIdeal))),
      ∃ s : Finset _, s.Nonempty ∧ ∏ i ∈ s, u i = 1) :
    (∀ t : Fin (L0 + 1 + ∑ M : MaximalSpectrum R, (EBLift.ind M.asIdeal - 1)) → R,
      ∃ s : Finset _, s.Nonempty ∧ (∏ i ∈ s, t i) * (∏ i ∈ s, t i) = ∏ i ∈ s, t i) ∧
    (∃ t : Fin (L0 + ∑ M : MaximalSpectrum R, (EBLift.ind M.asIdeal - 1)) → R,
      ¬ ∃ s : Finset _, s.Nonempty ∧ (∏ i ∈ s, t i) * (∏ i ∈ s, t i) = ∏ i ∈ s, t i) :=
  EBLift.corollaryB L0 a ha hD

/-- `ℤ/nℤ` in product form. -/
theorem audit_zmod (n : ℕ) (hn : n ≠ 0) (ℓ : ℕ)
    (hD : ∀ u : Fin ℓ → (∀ p : n.primeFactors, (ZMod ((p : ℕ) ^ n.factorization p))ˣ) ×
        (∀ p : n.primeFactors, Multiplicative (ZMod (n.factorization p))),
        ∃ s : Finset (Fin ℓ), s.Nonempty ∧ ∏ a ∈ s, u a = 1)
    (t : Fin ℓ → ZMod n) :
    ∃ s : Finset (Fin ℓ), s.Nonempty ∧ (∏ a ∈ s, t a) * (∏ a ∈ s, t a) = ∏ a ∈ s, t a :=
  EBLift.zmod_hasIdemSub n hn ℓ hD t

/-- The hypothesis of Theorem A is satisfiable: in a finite commutative group every sequence of
length `|G|` has a nonempty subsequence with product one. -/
theorem audit_nonvacuous {G : Type*} [CommGroup G] [Finite G] (u : Fin (Nat.card G) → G) :
    ∃ s : Finset (Fin (Nat.card G)), s.Nonempty ∧ ∏ a ∈ s, u a = 1 :=
  EBLift.hasOneSub_of_card u
