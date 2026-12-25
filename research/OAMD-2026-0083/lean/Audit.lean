import Main

/-! Audit: the statements restated from scratch, without the definitions of `Main`. -/

open Finsupp

-- The law of `X + Y`, of `X - Y`, and the entropy, spelled out.
example {G : Type*} [AddCommGroup G] (p : G →₀ ℝ) :
    OAMD.SumDiff.sumLaw p = p.sum fun x a => p.sum fun y b => single (x + y) (a * b) := rfl
example {G : Type*} [AddCommGroup G] (p : G →₀ ℝ) :
    OAMD.SumDiff.diffLaw p = p.sum fun x a => p.sum fun y b => single (x - y) (a * b) := rfl
example {G : Type*} (r : G →₀ ℝ) :
    OAMD.SumDiff.entropy r = ∑ g ∈ r.support, -(r g * Real.log (r g)) := rfl

/-- Main theorem, restated. -/
theorem audit_main (G : Type*) [AddCommGroup G] :
    (∃ p : G →₀ ℝ, ((∀ x, 0 ≤ p x) ∧ ∑ x ∈ p.support, p x = 1) ∧
      ((p.sum fun x a => p.sum fun y b => single (x - y) (a * b)).sum
          fun _ t => -(t * Real.log t)) <
        ((p.sum fun x a => p.sum fun y b => single (x + y) (a * b)).sum
          fun _ t => -(t * Real.log t))) ↔
      ¬ (∀ g : G, g + g = 0) ∧ Nat.card G ≠ 3 :=
  OAMD.SumDiff.sumCanExceed_iff

/-- Remark 3 of the source: the smallest modulus is `4`. -/
theorem audit_zmod (m : ℕ) (hm : 1 ≤ m) :
    (∃ p : ZMod m →₀ ℝ, ((∀ x, 0 ≤ p x) ∧ ∑ x ∈ p.support, p x = 1) ∧
      ((p.sum fun x a => p.sum fun y b => single (x - y) (a * b)).sum
          fun _ t => -(t * Real.log t)) <
        ((p.sum fun x a => p.sum fun y b => single (x + y) (a * b)).sum
          fun _ t => -(t * Real.log t))) ↔ 4 ≤ m :=
  (OAMD.SumDiff.zmod_iff m).trans ⟨fun h => h.resolve_left (by omega), Or.inr⟩

/-- Remark 2 of the source: at most five integers are needed (the source had eight). -/
theorem audit_int :
    ∃ p : ℤ →₀ ℝ, ((∀ x, 0 ≤ p x) ∧ ∑ x ∈ p.support, p x = 1) ∧ p.support.card ≤ 5 ∧
      ((p.sum fun x a => p.sum fun y b => single (x - y) (a * b)).sum
          fun _ t => -(t * Real.log t)) <
        ((p.sum fun x a => p.sum fun y b => single (x + y) (a * b)).sum
          fun _ t => -(t * Real.log t)) := by
  obtain ⟨p, hp, hs, hlt⟩ := OAMD.SumDiff.int_five
  exact ⟨p, hp, (Finset.card_le_card hs).trans (by decide), hlt⟩

/-- Three atoms are needed in every abelian group, and are enough in the cyclic group of order four. -/
theorem audit_three :
    (∀ (G : Type) [AddCommGroup G] (p : G →₀ ℝ), (∀ x, 0 ≤ p x) →
      ((p.sum fun x a => p.sum fun y b => single (x - y) (a * b)).sum
          fun _ t => -(t * Real.log t)) <
        ((p.sum fun x a => p.sum fun y b => single (x + y) (a * b)).sum
          fun _ t => -(t * Real.log t)) → 3 ≤ p.support.card) ∧
    ∃ p : ZMod 4 →₀ ℝ, ((∀ x, 0 ≤ p x) ∧ ∑ x ∈ p.support, p x = 1) ∧ p.support.card = 3 ∧
      ((p.sum fun x a => p.sum fun y b => single (x - y) (a * b)).sum
          fun _ t => -(t * Real.log t)) <
        ((p.sum fun x a => p.sum fun y b => single (x + y) (a * b)).sum
          fun _ t => -(t * Real.log t)) :=
  ⟨fun _ _ _ hp h => OAMD.SumDiff.three_le_support hp h, OAMD.SumDiff.z4_three⟩

#print axioms audit_main
#print axioms audit_zmod
#print axioms audit_int
#print axioms audit_three
