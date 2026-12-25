import Main
import Mathlib.Data.Rat.Floor

/-! Restatement of the main results without any definition from `Main.lean`.
Dominating: every vertex is in the set or has a neighbour in it.
Unique minimum dominating set `D`: `D` dominates, and every dominating set with at most `|D|`
elements is `D`. `Colorable 2` is Mathlib's bipartiteness. -/

open Finset

/-- Upper bound, isolated vertices allowed. -/
theorem audit_upper {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Colorable 2)
    (D : Finset V) (hdom : ∀ v, v ∈ D ∨ ∃ u ∈ D, G.Adj u v)
    (huniq : ∀ S : Finset V, (∀ v, v ∈ S ∨ ∃ u ∈ S, G.Adj u v) → S.card ≤ D.card → S = D) :
    G.edgeSet.ncard ≤ (Fintype.card V - D.card + 1) ^ 2 / 4 :=
  OAMD.UniqueDom.upper_bound G hG D ⟨hdom, huniq⟩

/-- The bound is attained for all `g ≥ 2`, `n ≥ 5g - 4`, by graphs without isolated vertices. -/
theorem audit_attained (n g : ℕ) (hg : 2 ≤ g) (hn : 5 * g ≤ n + 4) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (D : Finset V),
      Fintype.card V = n ∧ G.Colorable 2 ∧ (∀ v, ∃ w, G.Adj v w) ∧ D.card = g ∧
      (∀ v, v ∈ D ∨ ∃ u ∈ D, G.Adj u v) ∧
      (∀ S : Finset V, (∀ v, v ∈ S ∨ ∃ u ∈ S, G.Adj u v) → S.card ≤ D.card → S = D) ∧
      G.edgeSet.ncard = (n - g + 1) ^ 2 / 4 := by
  obtain ⟨V, i, G, D, h1, h2, h3, h4, h5, h6⟩ := (OAMD.UniqueDom.max_edges n g hg hn).1
  exact ⟨V, i, G, D, h1, h2, h3, h5, h4.1, h4.2, h6⟩

/-- Koch-Narayan Conjecture 1 fails for every `g ≥ 4` and `n ≥ 5g - 4`. Here `(g+1)/2 = ⌈g/2⌉`,
`g/2 = ⌊g/2⌋`; the number of summands is the larger (corrected) reading of `Φ`. -/
theorem audit_conjecture_false (n g : ℕ) (hg : 4 ≤ g) (hn : 5 * g ≤ n + 4) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (D : Finset V),
      Fintype.card V = n ∧ G.Colorable 2 ∧ (∀ v, ∃ w, G.Adj v w) ∧ D.card = g ∧
      (∀ v, v ∈ D ∨ ∃ u ∈ D, G.Adj u v) ∧
      (∀ S : Finset V, (∀ v, v ∈ S ∨ ∃ u ∈ S, G.Adj u v) → S.card ≤ D.card → S = D) ∧
      2 * g + 2 * ((g + 1) / 2) * (g / 2)
        + min (n - 3 * g) (2 * ((g + 1) / 2) - g / 2 + 1) * (2 * ((g + 1) / 2) + 1)
        + ∑ i ∈ Icc 1 (n - (3 * g + (2 * ((g + 1) / 2) - g / 2 + 1))),
            ((2 * ((g + 1) / 2) + 1) + (i + 1) / 2)
        < G.edgeSet.ncard := by
  obtain ⟨e, ⟨V, i, G, D, h1, h2, h3, h4, h5, h6⟩, h7, -⟩ := OAMD.UniqueDom.conjecture_false n g hg hn
  exact ⟨V, i, G, D, h1, h2, h3, h5, h4.1, h4.2, h6 ▸ h7⟩

/-- For `g = 3` and `n ≥ 11` the conjectured bound is correct. -/
theorem audit_three (n : ℕ) (hn : 11 ≤ n) {V : Type} [Fintype V] (G : SimpleGraph V)
    (hV : Fintype.card V = n) (hG : G.Colorable 2) (D : Finset V) (hD3 : D.card = 3)
    (hdom : ∀ v, v ∈ D ∨ ∃ u ∈ D, G.Adj u v)
    (huniq : ∀ S : Finset V, (∀ v, v ∈ S ∨ ∃ u ∈ S, G.Adj u v) → S.card ≤ D.card → S = D) :
    G.edgeSet.ncard ≤ 10 + min (n - 9) 4 * 5 + ∑ i ∈ Icc 1 (n - 13), (5 + (i + 1) / 2) := by
  have h := audit_upper G hG D hdom huniq
  rw [hV, hD3, ← OAMD.UniqueDom.kn_three hn] at h
  exact h

/-- A graph on 14 vertices with 28 edges; the conjectured maximum for `n = 14`, `g = 4` is 26. -/
theorem audit_14 :
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (D : Finset V),
      Fintype.card V = 14 ∧ G.Colorable 2 ∧ (∀ v, ∃ w, G.Adj v w) ∧ D.card = 4 ∧
      (∀ v, v ∈ D ∨ ∃ u ∈ D, G.Adj u v) ∧
      (∀ S : Finset V, (∀ v, v ∈ S ∨ ∃ u ∈ S, G.Adj u v) → S.card ≤ D.card → S = D) ∧
      G.edgeSet.ncard = 28) ∧
    2 * 4 + 2 * 2 * 2 + min (14 - 3 * 4) (2 * 2 - 2 + 1) * (2 * 2 + 1) = 26 := by
  obtain ⟨V, i, G, D, h1, h2, h3, h4, h5, h6⟩ := OAMD.UniqueDom.counterexample_14.1
  exact ⟨⟨V, i, G, D, h1, h2, h3, h5, h4.1, h4.2, h6⟩, by norm_num⟩

/-- The rounding used above is the usual ceiling and floor. -/
theorem audit_rounding (i : ℕ) :
    ⌈(i : ℚ) / 2⌉ = ((i + 1) / 2 : ℕ) ∧ ⌊(i : ℚ) / 2⌋ = (i / 2 : ℕ) := by
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · rw [show (2 * k + 1) / 2 = k by omega, show 2 * k / 2 = k by omega]
    constructor
    · rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
    · rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega]
    constructor
    · rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
    · rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith

/-- The two readings of the number `Φ` of summands, in integers, without truncated subtraction.
First the formula as printed in the source, then the one used in its proof of tightness. -/
theorem audit_phi (n g : ℕ) :
    ((n + 1 - (3 * g + 2 * ((g + 1) / 2) + g / 2) : ℕ) : ℤ)
        = max 0 ((n : ℤ) - 3 * g - 2 * ((g + 1) / 2 : ℕ) - (g / 2 : ℕ) + 1) ∧
    ((n - (3 * g + (2 * ((g + 1) / 2) - g / 2 + 1)) : ℕ) : ℤ)
        = max 0 ((n : ℤ) - (3 * g + 2 * ((g + 1) / 2 : ℕ) - (g / 2 : ℕ) + 1)) := by
  constructor <;> omega

/-- The same failure for the formula exactly as printed, with `Φ` an integer maximum. -/
theorem audit_printed_false (g : ℕ) (hg : 4 ≤ g) :
    ∃ n : ℕ, 3 * g ≤ n ∧ ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (D : Finset V),
      Fintype.card V = n ∧ G.Colorable 2 ∧ (∀ v, ∃ w, G.Adj v w) ∧ D.card = g ∧
      (∀ v, v ∈ D ∨ ∃ u ∈ D, G.Adj u v) ∧
      (∀ S : Finset V, (∀ v, v ∈ S ∨ ∃ u ∈ S, G.Adj u v) → S.card ≤ D.card → S = D) ∧
      ∀ Φ : ℕ, (Φ : ℤ) = max 0 ((n : ℤ) - 3 * g - 2 * ((g + 1) / 2 : ℕ) - (g / 2 : ℕ) + 1) →
        2 * g + 2 * ((g + 1) / 2) * (g / 2)
          + min (n - 3 * g) (2 * ((g + 1) / 2) - g / 2 + 1) * (2 * ((g + 1) / 2) + 1)
          + ∑ i ∈ Icc 1 Φ, ((2 * ((g + 1) / 2) + 1) + (i + 1) / 2)
        < G.edgeSet.ncard := by
  obtain ⟨e, ⟨V, i, G, D, h1, h2, h3, h4, h5, h6⟩, -, h7⟩ :=
    OAMD.UniqueDom.conjecture_false (5 * g) g hg (by omega)
  refine ⟨5 * g, by omega, V, i, G, D, h1, h2, h3, h5, h4.1, h4.2, fun Φ hΦ => ?_⟩
  rw [← (audit_phi (5 * g) g).1] at hΦ
  rw [h6, Nat.cast_injective hΦ]
  exact h7

#print axioms audit_upper
#print axioms audit_printed_false
#print axioms audit_attained
#print axioms audit_conjecture_false
#print axioms audit_three
#print axioms audit_14
