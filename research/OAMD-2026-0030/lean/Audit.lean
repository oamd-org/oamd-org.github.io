import Main
open Matrix Filter Topology

/-! The main statements again, written only with Mathlib notions. No definition of `Main.lean`
appears in the statements below. The iterated supremum is the largest absolute row sum (the operator
norm for the sup norm) over all products of length `k`, so the first clause of each statement says
that the joint spectral radius is one. -/

/-- Theorem 5.4 of arXiv:1111.3427v2 is attained in every dimension `n ≥ 1`, with the inequalities
(5.1) as printed there and `r = 1 / γ`. -/
example (n : ℕ) (hn : 0 < n) :
    ∃ (m : ℕ) (A : Fin m → Matrix (Fin n) (Fin n) ℝ),
      Tendsto (fun k : ℕ =>
        (⨆ w : Fin k → Fin m, ⨆ i, ∑ j, |(List.ofFn fun t => A (w t)).prod i j|) ^ (1 / (k : ℝ)))
        atTop (𝓝 1) ∧
      IsLeast {r : ℝ | 0 < r ∧ ∃ P : Fin m → Matrix (Fin n) (Fin n) ℝ, (∀ i, (P i).PosDef) ∧
        ∀ i j, (r ^ 2 • P i - (A i)ᵀ * P j * A i).PosSemidef} ((n : ℝ) ^ (1 / 4 : ℝ)) :=
  OAMD.PathTight.tight_one n hn

/-- Theorem 6.1 there is attained too: one finite set of matrices for every path length `M`, with
the inequalities (6.2) and `l = M + 1`. -/
example (n : ℕ) (hn : 0 < n) :
    ∃ (m : ℕ) (A : Fin m → Matrix (Fin n) (Fin n) ℝ),
      Tendsto (fun k : ℕ =>
        (⨆ w : Fin k → Fin m, ⨆ i, ∑ j, |(List.ofFn fun t => A (w t)).prod i j|) ^ (1 / (k : ℝ)))
        atTop (𝓝 1) ∧
      ∀ M : ℕ, IsLeast {r : ℝ | 0 < r ∧
          ∃ P : (Fin M → Fin m) → Matrix (Fin n) (Fin n) ℝ, (∀ w, (P w).PosDef) ∧
            ∀ e : Fin (M + 1) → Fin m,
              (r ^ 2 • P (Fin.tail e) -
                (A (e (Fin.last M)))ᵀ * P (Fin.init e) * A (e (Fin.last M))).PosSemidef}
        ((n : ℝ) ^ (1 / (2 * (M + 1) : ℝ))) :=
  OAMD.PathTight.tight n hn

/-- The dual graph ((5.2) when `M = 1`): no smaller rate is possible. -/
example (n : ℕ) (hn : 0 < n) :
    ∃ (m : ℕ) (A : Fin m → Matrix (Fin n) (Fin n) ℝ),
      Tendsto (fun k : ℕ =>
        (⨆ w : Fin k → Fin m, ⨆ i, ∑ j, |(List.ofFn fun t => A (w t)).prod i j|) ^ (1 / (k : ℝ)))
        atTop (𝓝 1) ∧
      ∀ (M : ℕ) (r : ℝ), 0 < r →
        (∃ P : (Fin M → Fin m) → Matrix (Fin n) (Fin n) ℝ, (∀ w, (P w).PosDef) ∧
          ∀ e : Fin (M + 1) → Fin m,
            (r ^ 2 • P (Fin.init e) -
              (A (e (Fin.last M)))ᵀ * P (Fin.tail e) * A (e (Fin.last M))).PosSemidef) →
        (n : ℝ) ^ (1 / (2 * (M + 1) : ℝ)) ≤ r :=
  OAMD.PathTight.tight_dual n hn

/-- The transfer theorem for path length one: if one matrix is the identity, (5.1) with rate `r`
gives one common quadratic form with rate `r ^ 2`. -/
example {n m : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (o : Fin m) (ho : A o = 1) (r : ℝ)
    (P : Fin m → Matrix (Fin n) (Fin n) ℝ) (hP : ∀ i, (P i).PosDef)
    (h : ∀ i j, (r ^ 2 • P i - (A i)ᵀ * P j * A i).PosSemidef) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef ∧
      ∀ i, ((r ^ 2) ^ 2 • Q - (A i)ᵀ * Q * A i).PosSemidef :=
  OAMD.PathTight.transfer ho ((OAMD.PathTight.cert_one_iff A r).2 ⟨P, hP, h⟩)

/-- Dimension two: the pair of Example 5.2 of the source, with the identity added. -/
example :
    let A : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := ![1, !![1, 0; 1, 0], !![0, 1; 0, -1]]
    Tendsto (fun k : ℕ =>
        (⨆ w : Fin k → Fin 3, ⨆ i, ∑ j, |(List.ofFn fun t => A (w t)).prod i j|) ^ (1 / (k : ℝ)))
        atTop (𝓝 1) ∧
      IsLeast {r : ℝ | 0 < r ∧ ∃ P : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ, (∀ i, (P i).PosDef) ∧
        ∀ i j, (r ^ 2 • P i - (A i)ᵀ * P j * A i).PosSemidef} ((2 : ℝ) ^ (1 / 4 : ℝ)) := by
  intro A
  refine ⟨OAMD.PathTight.tight_two.1, ?_⟩
  have h := OAMD.PathTight.tight_two.2 1
  simp only [OAMD.PathTight.cert_one_iff] at h
  norm_num at h ⊢
  exact h

/-- The same pair without the identity: every rate above one is certified. -/
example (r : ℝ) (hr : 1 < r) :
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![!![1, 0; 1, 0], !![0, 1; 0, -1]]
    ∃ P : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ, (∀ i, (P i).PosDef) ∧
      ∀ i j, (r ^ 2 • P i - (A i)ᵀ * P j * A i).PosSemidef :=
  (OAMD.PathTight.cert_one_iff _ r).1 (OAMD.PathTight.pair_exact hr)

/-- Two `2 × 2` matrices of joint spectral radius one for which (5.1) has no rate below `√1.296`. -/
example :
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![!![0, -1; 1, 0], !![0, 1; 0, 1]]
    Tendsto (fun k : ℕ =>
        (⨆ w : Fin k → Fin 2, ⨆ i, ∑ j, |(List.ofFn fun t => A (w t)).prod i j|) ^ (1 / (k : ℝ)))
        atTop (𝓝 1) ∧
      ∀ r : ℝ, (∃ P : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ, (∀ i, (P i).PosDef) ∧
        ∀ i j, (r ^ 2 • P i - (A i)ᵀ * P j * A i).PosSemidef) → (1.296 : ℝ) ≤ r ^ 2 := by
  intro A
  exact ⟨OAMD.PathTight.pair_jsr, fun r h =>
    OAMD.PathTight.pair_lower ((OAMD.PathTight.cert_one_iff _ r).2 h)⟩

#print axioms OAMD.PathTight.tight
#print axioms OAMD.PathTight.tight_one
#print axioms OAMD.PathTight.tight_hadamard
#print axioms OAMD.PathTight.tight_two
#print axioms OAMD.PathTight.tight_dual
#print axioms OAMD.PathTight.transfer
#print axioms OAMD.PathTight.pair_exact
#print axioms OAMD.PathTight.pair_lower
#print axioms OAMD.PathTight.pair_jsr
