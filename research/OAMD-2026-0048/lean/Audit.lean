import Main

/-!
Independent restatement of the results of `Main.lean`, using Mathlib notions only.
`V` is a finite set with `r = V.card` elements, `u` a weight on its subsets of size `k - 1`.
-/

/-- Equality in Theorem 1 of arXiv:2612.38604v1 holds exactly for constant weights. -/
theorem audit_equality {ι : Type*} [DecidableEq ι] (V : Finset ι) (k : ℕ) (hk : 2 ≤ k)
    (hkV : k ≤ V.card) (u : Finset ι → ℝ) (hu : ∀ B, B ⊆ V → B.card = k - 1 → 0 ≤ u B) :
    ((∑ A ∈ V.powersetCard k, ∏ B ∈ A.powersetCard (k - 1), u B) / (V.card.choose k : ℝ)) ^
          (1 / (k : ℝ)) =
        ((∑ B ∈ V.powersetCard (k - 1), u B ^ (k - 1)) / (V.card.choose (k - 1) : ℝ)) ^
          (1 / ((k : ℝ) - 1)) ↔
      ∃ c : ℝ, ∀ B, B ⊆ V → B.card = k - 1 → u B = c := by
  have hu' : ∀ B ∈ V.powersetCard (k - 1), 0 ≤ u B := fun B hB =>
    hu B (Finset.mem_powersetCard.1 hB).1 (Finset.mem_powersetCard.1 hB).2
  refine (OAMD.FaceMaclaurin.equality_iff hk hkV hu').trans ⟨fun h => ?_, fun ⟨c, hc⟩ => ?_⟩
  · obtain ⟨B₀, hB₀⟩ : (V.powersetCard (k - 1)).Nonempty :=
      Finset.powersetCard_nonempty.2 (by omega)
    exact ⟨u B₀, fun B hB hB' => h B (Finset.mem_powersetCard.2 ⟨hB, hB'⟩) B₀ hB₀⟩
  · intro B hB B' hB'
    rw [hc B (Finset.mem_powersetCard.1 hB).1 (Finset.mem_powersetCard.1 hB).2,
      hc B' (Finset.mem_powersetCard.1 hB').1 (Finset.mem_powersetCard.1 hB').2]

/-- The strict form on `Fin r`: a nonconstant weight never reaches the bound. -/
theorem audit_strict (r k : ℕ) (hk : 2 ≤ k) (hr : k ≤ r) (u : Finset (Fin r) → ℝ)
    (hu : ∀ B, 0 ≤ u B) (B B' : Finset (Fin r)) (hB : B.card = k - 1) (hB' : B'.card = k - 1)
    (hne : u B ≠ u B') :
    ((∑ A ∈ Finset.univ.powersetCard k, ∏ B ∈ A.powersetCard (k - 1), u B) /
          (r.choose k : ℝ)) ^ (1 / (k : ℝ)) <
      ((∑ B ∈ Finset.univ.powersetCard (k - 1), u B ^ (k - 1)) / (r.choose (k - 1) : ℝ)) ^
          (1 / ((k : ℝ) - 1)) := by
  have hV : k ≤ (Finset.univ : Finset (Fin r)).card := by simpa using hr
  have h1 := OAMD.FaceMaclaurin.maclaurin_le hk hV (u := u) fun B _ => hu B
  have h2 := audit_equality Finset.univ k hk hV u fun B _ _ => hu B
  rw [OAMD.FaceMaclaurin.cliqueSum, OAMD.FaceMaclaurin.powerSum] at h1
  rw [Finset.card_fin] at h1 h2
  refine lt_of_le_of_ne h1 fun h => hne ?_
  obtain ⟨c, hc⟩ := h2.1 h
  rw [hc B (Finset.subset_univ _) hB, hc B' (Finset.subset_univ _) hB']

/-- The inequality with its loss term; `d i` is the part of `S` on the faces through `i`. -/
theorem audit_loss {ι : Type*} [DecidableEq ι] (V : Finset ι) (k : ℕ) (hk : 2 ≤ k)
    (hkV : k ≤ V.card) (u : Finset ι → ℝ) (hu : ∀ B, B ⊆ V → B.card = k - 1 → 0 ≤ u B)
    (S : ℝ) (hS : S = ∑ B ∈ V.powersetCard (k - 1), u B ^ (k - 1)) (hS0 : 0 < S)
    (d : ι → ℝ) (hd : ∀ i, d i = ∑ B ∈ V.powersetCard (k - 1) with i ∈ B, u B ^ (k - 1)) :
    (∑ A ∈ V.powersetCard k, ∏ B ∈ A.powersetCard (k - 1), u B) / (V.card.choose k : ℝ) ≤
      (S / (V.card.choose (k - 1) : ℝ)) ^ ((k : ℝ) / ((k : ℝ) - 1)) *
        (1 - V.card * (∑ i ∈ V, (d i - ((k : ℝ) - 1) * S / V.card) ^ 2) /
          (((k : ℝ) - 1) ^ 2 * (V.card - ((k : ℝ) - 1)) * S ^ 2)) := by
  subst hS
  obtain rfl : d = fun i => ∑ B ∈ V.powersetCard (k - 1) with i ∈ B, u B ^ (k - 1) := funext hd
  exact OAMD.FaceMaclaurin.maclaurin_with_loss hk hkV
    (fun B hB => hu B (Finset.mem_powersetCard.1 hB).1 (Finset.mem_powersetCard.1 hB).2) hS0

#print axioms audit_equality
#print axioms audit_strict
#print axioms audit_loss
