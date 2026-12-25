import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Order.Lattice

/-!
# Conserved quantities of a fourth-order max recurrence

The recurrence is `x (n+4) = max {x (n+3), x (n+2), x (n+1), 0} - x n`.
`V1` and `V2` are the two first integrals in Linero Bas, Mañosa and Nieves Roldán,
arXiv:2306.12061v1. `V3` is a third one, continuous on `ℝ⁴`. An earlier record by Z. He
announced a third integral, so no priority is claimed for its existence.
-/

open Set

namespace OAMD.MaxFour

/-- The map of `ℝ⁴` attached to `x (n+4) = max {x (n+3), x (n+2), x (n+1), 0} - x n`. -/
def F (p : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (p.2.1, p.2.2.1, p.2.2.2, max (max (max p.2.1 p.2.2.1) p.2.2.2) 0 - p.1)

/-- The first of the two integrals in the source, which credits it to Barbeau and Tanny (1996). -/
def V1 (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  max (max (max (max 0 p.1) p.2.1) p.2.2.1) p.2.2.2
    + max 0 (-p.1) + max 0 (-p.2.1) + max 0 (-p.2.2.1) + max 0 (-p.2.2.2)

/-- The second integral in the source (Proposition 4 there). -/
def V2 (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  max (max (max (max (max 0 p.1) p.2.1) p.2.2.1) p.2.2.2) (p.1 + p.2.2.2)
    + max (max 0 p.1) p.2.1 + max (max 0 p.2.1) p.2.2.1 + max (max 0 p.2.2.1) p.2.2.2
    - p.1 - p.2.1 - p.2.2.1 - p.2.2.2

/-- The smallest of three consecutive terms. -/
def run3 (p : ℝ × ℝ × ℝ × ℝ) : ℝ := min (min p.1 p.2.1) p.2.2.1

/-- The highest level that three consecutive terms reach together, over eleven consecutive
starting places. -/
noncomputable def V3 (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (Finset.range 11).sup' ⟨0, by simp⟩ (fun j => run3 (F^[j] p))

/-! ### One step of the recurrence -/

/-- `a, b, c, d, e` are five consecutive terms. -/
def Step (a b c d e : ℝ) : Prop := e = max (max (max b c) d) 0 - a

lemma Step.bounds {a b c d e : ℝ} (h : Step a b c d e) :
    b ≤ a + e ∧ c ≤ a + e ∧ d ≤ a + e ∧ 0 ≤ a + e := by
  have h' : a + e = max (max (max b c) d) 0 := by unfold Step at h; linarith
  rw [h']
  exact ⟨by simp, by simp, by simp, by simp⟩

lemma Step.cases {a b c d e : ℝ} (h : Step a b c d e) :
    (e = b - a ∧ c ≤ b ∧ d ≤ b ∧ 0 ≤ b) ∨ (e = c - a ∧ b < c ∧ d ≤ c ∧ 0 ≤ c) ∨
    (e = d - a ∧ b < d ∧ c < d ∧ 0 ≤ d) ∨ (e = 0 - a ∧ b < 0 ∧ c < 0 ∧ d < 0) := by
  have h' : a + e = max (max (max b c) d) 0 := by unfold Step at h; linarith
  have hb : b ≤ a + e := by rw [h']; simp
  have hc : c ≤ a + e := by rw [h']; simp
  have hd : d ≤ a + e := by rw [h']; simp
  have h0 : 0 ≤ a + e := by rw [h']; simp
  have h1 : a + e = b ∨ a + e = c ∨ a + e = d ∨ a + e = 0 := by
    rw [h']
    rcases max_choice (max (max b c) d) 0 with h1 | h1 <;> rw [h1]
    · rcases max_choice (max b c) d with h2 | h2 <;> rw [h2]
      · rcases max_choice b c with h3 | h3 <;> rw [h3] <;> simp
      · simp
    · simp
  by_cases kb : b = a + e
  · left; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  by_cases kc : c = a + e
  · right; left; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | (have := lt_of_le_of_ne hb kb; linarith)
  by_cases kd : d = a + e
  · right; right; left
    have := lt_of_le_of_ne hb kb
    have := lt_of_le_of_ne hc kc
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · right; right; right
    have k0 : a + e = 0 := by
      rcases h1 with h1 | h1 | h1 | h1
      · exact absurd h1.symm kb
      · exact absurd h1.symm kc
      · exact absurd h1.symm kd
      · exact h1
    have := lt_of_le_of_ne hb kb
    have := lt_of_le_of_ne hc kc
    have := lt_of_le_of_ne hd kd
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

lemma Step.symm {a b c d e : ℝ} (h : Step a b c d e) : Step e d c b a := by
  unfold Step at *
  have : max (max (max d c) b) 0 = max (max (max b c) d) 0 := by
    rw [max_comm d c, max_assoc c d b, max_comm d b, ← max_assoc, max_comm c b]
  rw [this]; linarith

/-- A term `≤ -m` with `0 ≤ m` forces the fourth, fifth and sixth terms after it to be `≥ m`. -/
lemma below {m p q r s t u v : ℝ} (hp : p ≤ -m) (h1 : Step p q r s t) (h2 : Step q r s t u)
    (h3 : Step r s t u v) : m ≤ t ∧ m ≤ u ∧ m ≤ v := by
  obtain ⟨a1, a2, a3, a4⟩ := h1.bounds
  obtain ⟨b1, b2, b3, b4⟩ := h2.bounds
  obtain ⟨c1, c2, c3, c4⟩ := h3.bounds
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The remaining case, by following the (few) linear pieces. -/
lemma persist_pos {m a b c d e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 : ℝ}
    (ha : m ≤ a) (hb : m ≤ b) (hc : m ≤ c) (hd : d < m) (k4 : -m < d)
    (k5 : -m < e5) (k6 : -m < e6) (k7 : -m < e7) (k8 : -m < e8)
    (h5 : Step a b c d e5) (h6 : Step b c d e5 e6) (h7 : Step c d e5 e6 e7)
    (h8 : Step d e5 e6 e7 e8) (h9 : Step e5 e6 e7 e8 e9) (h10 : Step e6 e7 e8 e9 e10)
    (h11 : Step e7 e8 e9 e10 e11) (h12 : Step e8 e9 e10 e11 e12)
    (h13 : Step e9 e10 e11 e12 e13) (h14 : Step e10 e11 e12 e13 e14) :
    m ≤ e12 ∧ m ≤ e13 ∧ (m ≤ e11 ∨ m ≤ e14) := by
  rcases h5.cases with ⟨rfl, u5, v5, w5⟩ | ⟨rfl, u5, v5, w5⟩ | ⟨rfl, u5, v5, w5⟩ | ⟨rfl, u5, v5, w5⟩
  ·
    rcases h6.cases with ⟨rfl, u6, v6, w6⟩ | ⟨rfl, u6, v6, w6⟩ | ⟨rfl, u6, v6, w6⟩ | ⟨rfl, u6, v6, w6⟩
    ·
      rcases h7.cases with ⟨rfl, u7, v7, w7⟩ | ⟨rfl, u7, v7, w7⟩ | ⟨rfl, u7, v7, w7⟩ | ⟨rfl, u7, v7, w7⟩
      ·
        rcases h8.cases with ⟨rfl, u8, v8, w8⟩ | ⟨rfl, u8, v8, w8⟩ | ⟨rfl, u8, v8, w8⟩ | ⟨rfl, u8, v8, w8⟩
        ·
          rcases h9.cases with ⟨rfl, u9, v9, w9⟩ | ⟨rfl, u9, v9, w9⟩ | ⟨rfl, u9, v9, w9⟩ | ⟨rfl, u9, v9, w9⟩
          ·
            rcases h10.cases with ⟨rfl, u10, v10, w10⟩ | ⟨rfl, u10, v10, w10⟩ | ⟨rfl, u10, v10, w10⟩ | ⟨rfl, u10, v10, w10⟩
            · exfalso; linarith
            · exfalso; linarith
            ·
              rcases h11.cases with ⟨rfl, u11, v11, w11⟩ | ⟨rfl, u11, v11, w11⟩ | ⟨rfl, u11, v11, w11⟩ | ⟨rfl, u11, v11, w11⟩
              · exfalso; linarith
              ·
                rcases h12.cases with ⟨rfl, u12, v12, w12⟩ | ⟨rfl, u12, v12, w12⟩ | ⟨rfl, u12, v12, w12⟩ | ⟨rfl, u12, v12, w12⟩
                · exfalso; linarith
                · exfalso; linarith
                ·
                  rcases h13.cases with ⟨rfl, u13, v13, w13⟩ | ⟨rfl, u13, v13, w13⟩ | ⟨rfl, u13, v13, w13⟩ | ⟨rfl, u13, v13, w13⟩
                  · exfalso; linarith
                  · exfalso; linarith
                  ·
                    rcases h14.cases with ⟨rfl, u14, v14, w14⟩ | ⟨rfl, u14, v14, w14⟩ | ⟨rfl, u14, v14, w14⟩ | ⟨rfl, u14, v14, w14⟩
                    · exfalso; linarith
                    ·
                      exact ⟨by linarith, by linarith, Or.inr (by linarith)⟩
                    · exfalso; linarith
                    · exfalso; linarith
                  · exfalso; linarith
                · exfalso; linarith
              · exfalso; linarith
              · exfalso; linarith
            ·
              rcases h11.cases with ⟨rfl, u11, v11, w11⟩ | ⟨rfl, u11, v11, w11⟩ | ⟨rfl, u11, v11, w11⟩ | ⟨rfl, u11, v11, w11⟩
              · exfalso; linarith
              · exfalso; linarith
              ·
                rcases h12.cases with ⟨rfl, u12, v12, w12⟩ | ⟨rfl, u12, v12, w12⟩ | ⟨rfl, u12, v12, w12⟩ | ⟨rfl, u12, v12, w12⟩
                · exfalso; linarith
                · exfalso; linarith
                ·
                  rcases h13.cases with ⟨rfl, u13, v13, w13⟩ | ⟨rfl, u13, v13, w13⟩ | ⟨rfl, u13, v13, w13⟩ | ⟨rfl, u13, v13, w13⟩
                  · exfalso; linarith
                  · exfalso; linarith
                  ·
                    rcases h14.cases with ⟨rfl, u14, v14, w14⟩ | ⟨rfl, u14, v14, w14⟩ | ⟨rfl, u14, v14, w14⟩ | ⟨rfl, u14, v14, w14⟩
                    · exfalso; linarith
                    · exfalso; linarith
                    ·
                      exact ⟨by linarith, by linarith, Or.inr (by linarith)⟩
                    · exfalso; linarith
                  · exfalso; linarith
                · exfalso; linarith
              · exfalso; linarith
          · exfalso; linarith
          ·
            rcases h10.cases with ⟨rfl, u10, v10, w10⟩ | ⟨rfl, u10, v10, w10⟩ | ⟨rfl, u10, v10, w10⟩ | ⟨rfl, u10, v10, w10⟩
            · exfalso; linarith
            ·
              rcases h11.cases with ⟨rfl, u11, v11, w11⟩ | ⟨rfl, u11, v11, w11⟩ | ⟨rfl, u11, v11, w11⟩ | ⟨rfl, u11, v11, w11⟩
              · exfalso; linarith
              · exfalso; linarith
              ·
                rcases h12.cases with ⟨rfl, u12, v12, w12⟩ | ⟨rfl, u12, v12, w12⟩ | ⟨rfl, u12, v12, w12⟩ | ⟨rfl, u12, v12, w12⟩
                · exfalso; linarith
                · exfalso; linarith
                ·
                  rcases h13.cases with ⟨rfl, u13, v13, w13⟩ | ⟨rfl, u13, v13, w13⟩ | ⟨rfl, u13, v13, w13⟩ | ⟨rfl, u13, v13, w13⟩
                  · exfalso; linarith
                  ·
                    rcases h14.cases with ⟨rfl, u14, v14, w14⟩ | ⟨rfl, u14, v14, w14⟩ | ⟨rfl, u14, v14, w14⟩ | ⟨rfl, u14, v14, w14⟩
                    · exfalso; linarith
                    · exfalso; linarith
                    ·
                      exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩
                    · exfalso; linarith
                  · exfalso; linarith
                  · exfalso; linarith
                · exfalso; linarith
              · exfalso; linarith
            · exfalso; linarith
            · exfalso; linarith
          ·
            rcases h10.cases with ⟨rfl, u10, v10, w10⟩ | ⟨rfl, u10, v10, w10⟩ | ⟨rfl, u10, v10, w10⟩ | ⟨rfl, u10, v10, w10⟩
            · exfalso; linarith
            · exfalso; linarith
            ·
              rcases h11.cases with ⟨rfl, u11, v11, w11⟩ | ⟨rfl, u11, v11, w11⟩ | ⟨rfl, u11, v11, w11⟩ | ⟨rfl, u11, v11, w11⟩
              · exfalso; linarith
              · exfalso; linarith
              ·
                rcases h12.cases with ⟨rfl, u12, v12, w12⟩ | ⟨rfl, u12, v12, w12⟩ | ⟨rfl, u12, v12, w12⟩ | ⟨rfl, u12, v12, w12⟩
                · exfalso; linarith
                · exfalso; linarith
                ·
                  rcases h13.cases with ⟨rfl, u13, v13, w13⟩ | ⟨rfl, u13, v13, w13⟩ | ⟨rfl, u13, v13, w13⟩ | ⟨rfl, u13, v13, w13⟩
                  · exfalso; linarith
                  · exfalso; linarith
                  ·
                    rcases h14.cases with ⟨rfl, u14, v14, w14⟩ | ⟨rfl, u14, v14, w14⟩ | ⟨rfl, u14, v14, w14⟩ | ⟨rfl, u14, v14, w14⟩
                    · exfalso; linarith
                    ·
                      exact ⟨by linarith, by linarith, Or.inr (by linarith)⟩
                    · exfalso; linarith
                    · exfalso; linarith
                  · exfalso; linarith
                · exfalso; linarith
              · exfalso; linarith
            ·
              rcases h11.cases with ⟨rfl, u11, v11, w11⟩ | ⟨rfl, u11, v11, w11⟩ | ⟨rfl, u11, v11, w11⟩ | ⟨rfl, u11, v11, w11⟩
              · exfalso; linarith
              · exfalso; linarith
              ·
                rcases h12.cases with ⟨rfl, u12, v12, w12⟩ | ⟨rfl, u12, v12, w12⟩ | ⟨rfl, u12, v12, w12⟩ | ⟨rfl, u12, v12, w12⟩
                · exfalso; linarith
                · exfalso; linarith
                ·
                  rcases h13.cases with ⟨rfl, u13, v13, w13⟩ | ⟨rfl, u13, v13, w13⟩ | ⟨rfl, u13, v13, w13⟩ | ⟨rfl, u13, v13, w13⟩
                  · exfalso; linarith
                  · exfalso; linarith
                  ·
                    rcases h14.cases with ⟨rfl, u14, v14, w14⟩ | ⟨rfl, u14, v14, w14⟩ | ⟨rfl, u14, v14, w14⟩ | ⟨rfl, u14, v14, w14⟩
                    · exfalso; linarith
                    · exfalso; linarith
                    ·
                      exact ⟨by linarith, by linarith, Or.inr (by linarith)⟩
                    · exfalso; linarith
                  · exfalso; linarith
                · exfalso; linarith
              · exfalso; linarith
        ·
          rcases h9.cases with ⟨rfl, u9, v9, w9⟩ | ⟨rfl, u9, v9, w9⟩ | ⟨rfl, u9, v9, w9⟩ | ⟨rfl, u9, v9, w9⟩
          ·
            rcases h10.cases with ⟨rfl, u10, v10, w10⟩ | ⟨rfl, u10, v10, w10⟩ | ⟨rfl, u10, v10, w10⟩ | ⟨rfl, u10, v10, w10⟩
            · exfalso; linarith
            · exfalso; linarith
            ·
              rcases h11.cases with ⟨rfl, u11, v11, w11⟩ | ⟨rfl, u11, v11, w11⟩ | ⟨rfl, u11, v11, w11⟩ | ⟨rfl, u11, v11, w11⟩
              · exfalso; linarith
              ·
                rcases h12.cases with ⟨rfl, u12, v12, w12⟩ | ⟨rfl, u12, v12, w12⟩ | ⟨rfl, u12, v12, w12⟩ | ⟨rfl, u12, v12, w12⟩
                · exfalso; linarith
                · exfalso; linarith
                ·
                  rcases h13.cases with ⟨rfl, u13, v13, w13⟩ | ⟨rfl, u13, v13, w13⟩ | ⟨rfl, u13, v13, w13⟩ | ⟨rfl, u13, v13, w13⟩
                  · exfalso; linarith
                  · exfalso; linarith
                  ·
                    rcases h14.cases with ⟨rfl, u14, v14, w14⟩ | ⟨rfl, u14, v14, w14⟩ | ⟨rfl, u14, v14, w14⟩ | ⟨rfl, u14, v14, w14⟩
                    · exfalso; linarith
                    ·
                      exact ⟨by linarith, by linarith, Or.inr (by linarith)⟩
                    · exfalso; linarith
                    · exfalso; linarith
                  · exfalso; linarith
                · exfalso; linarith
              · exfalso; linarith
              · exfalso; linarith
            · exfalso; linarith
          · exfalso; linarith
          · exfalso; linarith
          · exfalso; linarith
        · exfalso; linarith
        ·
          rcases h9.cases with ⟨rfl, u9, v9, w9⟩ | ⟨rfl, u9, v9, w9⟩ | ⟨rfl, u9, v9, w9⟩ | ⟨rfl, u9, v9, w9⟩
          · exfalso; linarith
          · exfalso; linarith
          · exfalso; linarith
          ·
            rcases h10.cases with ⟨rfl, u10, v10, w10⟩ | ⟨rfl, u10, v10, w10⟩ | ⟨rfl, u10, v10, w10⟩ | ⟨rfl, u10, v10, w10⟩
            · exfalso; linarith
            · exfalso; linarith
            ·
              rcases h11.cases with ⟨rfl, u11, v11, w11⟩ | ⟨rfl, u11, v11, w11⟩ | ⟨rfl, u11, v11, w11⟩ | ⟨rfl, u11, v11, w11⟩
              · exfalso; linarith
              · exfalso; linarith
              ·
                rcases h12.cases with ⟨rfl, u12, v12, w12⟩ | ⟨rfl, u12, v12, w12⟩ | ⟨rfl, u12, v12, w12⟩ | ⟨rfl, u12, v12, w12⟩
                · exfalso; linarith
                · exfalso; linarith
                ·
                  rcases h13.cases with ⟨rfl, u13, v13, w13⟩ | ⟨rfl, u13, v13, w13⟩ | ⟨rfl, u13, v13, w13⟩ | ⟨rfl, u13, v13, w13⟩
                  · exfalso; linarith
                  · exfalso; linarith
                  ·
                    rcases h14.cases with ⟨rfl, u14, v14, w14⟩ | ⟨rfl, u14, v14, w14⟩ | ⟨rfl, u14, v14, w14⟩ | ⟨rfl, u14, v14, w14⟩
                    · exfalso; linarith
                    ·
                      exact ⟨by linarith, by linarith, Or.inr (by linarith)⟩
                    · exfalso; linarith
                    · exfalso; linarith
                  · exfalso; linarith
                · exfalso; linarith
              · exfalso; linarith
            · exfalso; linarith
      ·
        rcases h8.cases with ⟨rfl, u8, v8, w8⟩ | ⟨rfl, u8, v8, w8⟩ | ⟨rfl, u8, v8, w8⟩ | ⟨rfl, u8, v8, w8⟩
        ·
          rcases h9.cases with ⟨rfl, u9, v9, w9⟩ | ⟨rfl, u9, v9, w9⟩ | ⟨rfl, u9, v9, w9⟩ | ⟨rfl, u9, v9, w9⟩
          · exfalso; linarith
          · exfalso; linarith
          ·
            rcases h10.cases with ⟨rfl, u10, v10, w10⟩ | ⟨rfl, u10, v10, w10⟩ | ⟨rfl, u10, v10, w10⟩ | ⟨rfl, u10, v10, w10⟩
            · exfalso; linarith
            ·
              rcases h11.cases with ⟨rfl, u11, v11, w11⟩ | ⟨rfl, u11, v11, w11⟩ | ⟨rfl, u11, v11, w11⟩ | ⟨rfl, u11, v11, w11⟩
              · exfalso; linarith
              · exfalso; linarith
              ·
                rcases h12.cases with ⟨rfl, u12, v12, w12⟩ | ⟨rfl, u12, v12, w12⟩ | ⟨rfl, u12, v12, w12⟩ | ⟨rfl, u12, v12, w12⟩
                · exfalso; linarith
                · exfalso; linarith
                ·
                  rcases h13.cases with ⟨rfl, u13, v13, w13⟩ | ⟨rfl, u13, v13, w13⟩ | ⟨rfl, u13, v13, w13⟩ | ⟨rfl, u13, v13, w13⟩
                  · exfalso; linarith
                  ·
                    rcases h14.cases with ⟨rfl, u14, v14, w14⟩ | ⟨rfl, u14, v14, w14⟩ | ⟨rfl, u14, v14, w14⟩ | ⟨rfl, u14, v14, w14⟩
                    ·
                      exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩
                    · exfalso; linarith
                    ·
                      exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩
                    · exfalso; linarith
                  · exfalso; linarith
                  · exfalso; linarith
                · exfalso; linarith
              · exfalso; linarith
            · exfalso; linarith
            · exfalso; linarith
          · exfalso; linarith
        · exfalso; linarith
        · exfalso; linarith
        · exfalso; linarith
      · exfalso; linarith
      · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
  ·
    rcases h6.cases with ⟨rfl, u6, v6, w6⟩ | ⟨rfl, u6, v6, w6⟩ | ⟨rfl, u6, v6, w6⟩ | ⟨rfl, u6, v6, w6⟩
    ·
      rcases h7.cases with ⟨rfl, u7, v7, w7⟩ | ⟨rfl, u7, v7, w7⟩ | ⟨rfl, u7, v7, w7⟩ | ⟨rfl, u7, v7, w7⟩
      ·
        rcases h8.cases with ⟨rfl, u8, v8, w8⟩ | ⟨rfl, u8, v8, w8⟩ | ⟨rfl, u8, v8, w8⟩ | ⟨rfl, u8, v8, w8⟩
        ·
          rcases h9.cases with ⟨rfl, u9, v9, w9⟩ | ⟨rfl, u9, v9, w9⟩ | ⟨rfl, u9, v9, w9⟩ | ⟨rfl, u9, v9, w9⟩
          ·
            rcases h10.cases with ⟨rfl, u10, v10, w10⟩ | ⟨rfl, u10, v10, w10⟩ | ⟨rfl, u10, v10, w10⟩ | ⟨rfl, u10, v10, w10⟩
            · exfalso; linarith
            · exfalso; linarith
            ·
              rcases h11.cases with ⟨rfl, u11, v11, w11⟩ | ⟨rfl, u11, v11, w11⟩ | ⟨rfl, u11, v11, w11⟩ | ⟨rfl, u11, v11, w11⟩
              · exfalso; linarith
              ·
                rcases h12.cases with ⟨rfl, u12, v12, w12⟩ | ⟨rfl, u12, v12, w12⟩ | ⟨rfl, u12, v12, w12⟩ | ⟨rfl, u12, v12, w12⟩
                · exfalso; linarith
                · exfalso; linarith
                ·
                  rcases h13.cases with ⟨rfl, u13, v13, w13⟩ | ⟨rfl, u13, v13, w13⟩ | ⟨rfl, u13, v13, w13⟩ | ⟨rfl, u13, v13, w13⟩
                  · exfalso; linarith
                  · exfalso; linarith
                  ·
                    rcases h14.cases with ⟨rfl, u14, v14, w14⟩ | ⟨rfl, u14, v14, w14⟩ | ⟨rfl, u14, v14, w14⟩ | ⟨rfl, u14, v14, w14⟩
                    · exfalso; linarith
                    ·
                      exact ⟨by linarith, by linarith, Or.inr (by linarith)⟩
                    · exfalso; linarith
                    · exfalso; linarith
                  · exfalso; linarith
                · exfalso; linarith
              · exfalso; linarith
              · exfalso; linarith
            ·
              rcases h11.cases with ⟨rfl, u11, v11, w11⟩ | ⟨rfl, u11, v11, w11⟩ | ⟨rfl, u11, v11, w11⟩ | ⟨rfl, u11, v11, w11⟩
              · exfalso; linarith
              · exfalso; linarith
              · exfalso; linarith
              ·
                rcases h12.cases with ⟨rfl, u12, v12, w12⟩ | ⟨rfl, u12, v12, w12⟩ | ⟨rfl, u12, v12, w12⟩ | ⟨rfl, u12, v12, w12⟩
                · exfalso; linarith
                · exfalso; linarith
                ·
                  rcases h13.cases with ⟨rfl, u13, v13, w13⟩ | ⟨rfl, u13, v13, w13⟩ | ⟨rfl, u13, v13, w13⟩ | ⟨rfl, u13, v13, w13⟩
                  · exfalso; linarith
                  · exfalso; linarith
                  ·
                    rcases h14.cases with ⟨rfl, u14, v14, w14⟩ | ⟨rfl, u14, v14, w14⟩ | ⟨rfl, u14, v14, w14⟩ | ⟨rfl, u14, v14, w14⟩
                    · exfalso; linarith
                    · exfalso; linarith
                    ·
                      exact ⟨by linarith, by linarith, Or.inr (by linarith)⟩
                    · exfalso; linarith
                  · exfalso; linarith
                · exfalso; linarith
          · exfalso; linarith
          · exfalso; linarith
          · exfalso; linarith
        ·
          rcases h9.cases with ⟨rfl, u9, v9, w9⟩ | ⟨rfl, u9, v9, w9⟩ | ⟨rfl, u9, v9, w9⟩ | ⟨rfl, u9, v9, w9⟩
          ·
            rcases h10.cases with ⟨rfl, u10, v10, w10⟩ | ⟨rfl, u10, v10, w10⟩ | ⟨rfl, u10, v10, w10⟩ | ⟨rfl, u10, v10, w10⟩
            · exfalso; linarith
            · exfalso; linarith
            ·
              rcases h11.cases with ⟨rfl, u11, v11, w11⟩ | ⟨rfl, u11, v11, w11⟩ | ⟨rfl, u11, v11, w11⟩ | ⟨rfl, u11, v11, w11⟩
              · exfalso; linarith
              ·
                rcases h12.cases with ⟨rfl, u12, v12, w12⟩ | ⟨rfl, u12, v12, w12⟩ | ⟨rfl, u12, v12, w12⟩ | ⟨rfl, u12, v12, w12⟩
                · exfalso; linarith
                · exfalso; linarith
                ·
                  rcases h13.cases with ⟨rfl, u13, v13, w13⟩ | ⟨rfl, u13, v13, w13⟩ | ⟨rfl, u13, v13, w13⟩ | ⟨rfl, u13, v13, w13⟩
                  · exfalso; linarith
                  · exfalso; linarith
                  ·
                    rcases h14.cases with ⟨rfl, u14, v14, w14⟩ | ⟨rfl, u14, v14, w14⟩ | ⟨rfl, u14, v14, w14⟩ | ⟨rfl, u14, v14, w14⟩
                    · exfalso; linarith
                    ·
                      exact ⟨by linarith, by linarith, Or.inr (by linarith)⟩
                    · exfalso; linarith
                    · exfalso; linarith
                  · exfalso; linarith
                · exfalso; linarith
              · exfalso; linarith
              · exfalso; linarith
            · exfalso; linarith
          · exfalso; linarith
          · exfalso; linarith
          · exfalso; linarith
        · exfalso; linarith
        · exfalso; linarith
      · exfalso; linarith
      · exfalso; linarith
      · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith

/-! ### Three consecutive terms at a level come back -/

lemma persist (t : ℕ → ℝ)
    (ht : ∀ n ≤ 9, Step (t n) (t (n + 1)) (t (n + 2)) (t (n + 3)) (t (n + 4))) :
    ∃ j < 11, min (min (t 0) (t 1)) (t 2) ≤ min (min (t (j + 1)) (t (j + 2))) (t (j + 3)) := by
  obtain ⟨m, hm⟩ : ∃ m, m = min (min (t 0) (t 1)) (t 2) := ⟨_, rfl⟩
  have ha : m ≤ t 0 := by rw [hm]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hb : m ≤ t 1 := by rw [hm]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hc : m ≤ t 2 := by rw [hm]; exact min_le_right _ _
  rw [← hm]
  have key : ∀ j < 11, m ≤ t (j + 1) → m ≤ t (j + 2) → m ≤ t (j + 3) →
      ∃ j < 11, m ≤ min (min (t (j + 1)) (t (j + 2))) (t (j + 3)) :=
    fun j hj h1 h2 h3 => ⟨j, hj, le_min (le_min h1 h2) h3⟩
  have h0 := ht 0 (by norm_num)
  have h1 := ht 1 (by norm_num)
  have h2 := ht 2 (by norm_num)
  have h3 := ht 3 (by norm_num)
  have h4 := ht 4 (by norm_num)
  have h5 := ht 5 (by norm_num)
  have h6 := ht 6 (by norm_num)
  have h7 := ht 7 (by norm_num)
  have h8 := ht 8 (by norm_num)
  have h9 := ht 9 (by norm_num)
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  rcases le_or_gt m (t 3) with hd | hd
  · exact key 0 (by norm_num) hb hc hd
  rcases le_or_gt (t 3) (-m) with k3 | k3
  · obtain ⟨u1, u2, u3⟩ := below k3 h3 h4 h5
    exact key 6 (by norm_num) u1 u2 u3
  rcases le_or_gt (t 4) (-m) with k4 | k4
  · obtain ⟨u1, u2, u3⟩ := below k4 h4 h5 h6
    exact key 7 (by norm_num) u1 u2 u3
  rcases le_or_gt (t 5) (-m) with k5 | k5
  · obtain ⟨u1, u2, u3⟩ := below k5 h5 h6 h7
    exact key 8 (by norm_num) u1 u2 u3
  rcases le_or_gt (t 6) (-m) with k6 | k6
  · obtain ⟨u1, u2, u3⟩ := below k6 h6 h7 h8
    exact key 9 (by norm_num) u1 u2 u3
  rcases le_or_gt (t 7) (-m) with k7 | k7
  · obtain ⟨u1, u2, u3⟩ := below k7 h7 h8 h9
    exact key 10 (by norm_num) u1 u2 u3
  obtain ⟨u1, u2, u3⟩ := persist_pos ha hb hc hd k3 k4 k5 k6 k7 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  rcases u3 with u3 | u3
  · exact key 9 (by norm_num) u3 u1 u2
  · exact key 10 (by norm_num) u1 u2 u3

lemma F_step {a b c d e : ℝ} (h : Step a b c d e) : F (a, b, c, d) = (b, c, d, e) := by
  unfold Step at h
  simp only [F, h]

/-- The sequence generated by `p`. -/
noncomputable def sq (p : ℝ × ℝ × ℝ × ℝ) (n : ℕ) : ℝ := (F^[n] p).1

lemma iter_eq (p : ℝ × ℝ × ℝ × ℝ) (n : ℕ) :
    F^[n] p = (sq p n, sq p (n + 1), sq p (n + 2), sq p (n + 3)) := by
  simp only [sq, Function.iterate_succ_apply', F]

lemma sq_step (p : ℝ × ℝ × ℝ × ℝ) (n : ℕ) :
    Step (sq p n) (sq p (n + 1)) (sq p (n + 2)) (sq p (n + 3)) (sq p (n + 4)) := by
  simp only [sq, Function.iterate_succ_apply', F, Step]

lemma run3_iter (p : ℝ × ℝ × ℝ × ℝ) (n : ℕ) :
    run3 (F^[n] p) = min (min (sq p n) (sq p (n + 1))) (sq p (n + 2)) := by
  rw [iter_eq]; rfl

lemma rev3 (a b c : ℝ) : min (min a b) c = min (min c b) a := by
  rw [min_comm, min_comm a b, min_assoc]

/-- **`V3` is a first integral of `F` on all of `ℝ⁴`.** -/
theorem V3_invariant (p : ℝ × ℝ × ℝ × ℝ) : V3 (F p) = V3 p := by
  have hit : ∀ j, run3 (F^[j] (F p)) = run3 (F^[j + 1] p) := fun j => by
    rw [Function.iterate_succ_apply]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [hit]
    rcases Nat.lt_or_ge (j + 1) 11 with h | h
    · exact Finset.le_sup' (fun j => run3 (F^[j] p)) (Finset.mem_range.2 h)
    · obtain rfl : j = 10 := by omega
      obtain ⟨i, hi, hle⟩ := persist (fun n => sq p (13 - n)) (fun n hn => by
        have h := (sq_step p (9 - n)).symm
        have e1 : 9 - n + 4 = 13 - n := by omega
        have e2 : 9 - n + 3 = 13 - (n + 1) := by omega
        have e3 : 9 - n + 2 = 13 - (n + 2) := by omega
        have e4 : 9 - n + 1 = 13 - (n + 3) := by omega
        have e5 : 9 - n = 13 - (n + 4) := by omega
        rw [e1, e2, e3, e4, e5] at h
        exact h)
      have h1 : run3 (F^[10 + 1] p) ≤ run3 (F^[10 - i] p) := by
        rw [run3_iter, run3_iter]
        have e1 : 13 - (i + 1) = 10 - i + 2 := by omega
        have e2 : 13 - (i + 2) = 10 - i + 1 := by omega
        have e3 : 13 - (i + 3) = 10 - i := by omega
        simp only [e1, e2, e3] at hle
        rw [rev3, rev3 (sq p (10 - i))]
        exact hle
      exact h1.trans (Finset.le_sup' (fun j => run3 (F^[j] p)) (Finset.mem_range.2 (by omega)))
  · refine Finset.sup'_le _ _ fun j hj => ?_
    rw [Finset.mem_range] at hj
    rcases Nat.eq_zero_or_pos j with rfl | h
    · obtain ⟨i, hi, hle⟩ := persist (sq p) (fun n _ => sq_step p n)
      have h1 : run3 (F^[0] p) ≤ run3 (F^[i] (F p)) := by
        rw [hit, run3_iter, run3_iter]; exact hle
      exact h1.trans (Finset.le_sup' (fun j => run3 (F^[j] (F p))) (Finset.mem_range.2 hi))
    · have h1 : run3 (F^[j] p) = run3 (F^[j - 1] (F p)) := by
        rw [hit]; congr 2; omega
      rw [h1]
      exact Finset.le_sup' (fun j => run3 (F^[j] (F p))) (Finset.mem_range.2 (by omega))

/-! ### Explicit orbits -/

lemma Step.mk1 {a b c d e : ℝ} (h1 : c ≤ b) (h2 : d ≤ b) (h3 : 0 ≤ b) (h : e = b - a) :
    Step a b c d e := by
  unfold Step; rw [max_eq_left h1, max_eq_left h2, max_eq_left h3, h]

lemma Step.mk2 {a b c d e : ℝ} (h1 : b ≤ c) (h2 : d ≤ c) (h3 : 0 ≤ c) (h : e = c - a) :
    Step a b c d e := by
  unfold Step; rw [max_eq_right h1, max_eq_left h2, max_eq_left h3, h]

lemma Step.mk3 {a b c d e : ℝ} (h1 : b ≤ d) (h2 : c ≤ d) (h3 : 0 ≤ d) (h : e = d - a) :
    Step a b c d e := by
  unfold Step; rw [max_eq_right (max_le h1 h2), max_eq_left h3, h]

lemma Step.mk4 {a b c d e : ℝ} (h1 : b ≤ 0) (h2 : c ≤ 0) (h3 : d ≤ 0) (h : e = 0 - a) :
    Step a b c d e := by
  unfold Step; rw [max_eq_right (max_le (max_le h1 h2) h3), h]

macro "step_tac" : tactic => `(tactic| first
  | (refine Step.mk1 ?_ ?_ ?_ ?_ <;> linarith)
  | (refine Step.mk2 ?_ ?_ ?_ ?_ <;> linarith)
  | (refine Step.mk3 ?_ ?_ ?_ ?_ <;> linarith)
  | (refine Step.mk4 ?_ ?_ ?_ ?_ <;> linarith))

variable {H : ℝ × ℝ × ℝ × ℝ → ℝ}

lemma adv (hF : ∀ p, H (F p) = H p) {a b c d e : ℝ} (h : Step a b c d e) :
    H (a, b, c, d) = H (b, c, d, e) := by rw [← F_step h, hF]

lemma t4 (hF : ∀ p, H (F p) = H p) {x y z w : ℝ} (h1 : 0 ≤ z) (h2 : z ≤ y) (h3 : y ≤ w) (h4 : w ≤ x) :
    H (x, y, z, w) = H (x, z, -y + z + w, w) := by
  have s0 := adv hF (show Step (x) (y) (z) (w) (-x + w) by step_tac)
  have s1 := adv hF (show Step (y) (z) (w) (-x + w) (-y + w) by step_tac)
  have s2 := adv hF (show Step (z) (w) (-x + w) (-y + w) (-z + w) by step_tac)
  have s3 := adv hF (show Step (w) (-x + w) (-y + w) (-z + w) (-z) by step_tac)
  have s4 := adv hF (show Step (-x + w) (-y + w) (-z + w) (-z) (x - z) by step_tac)
  have s5 := adv hF (show Step (-y + w) (-z + w) (-z) (x - z) (x + y - z - w) by step_tac)
  have s6 := adv hF (show Step (-z + w) (-z) (x - z) (x + y - z - w) (x - w) by step_tac)
  have s7 := adv hF (show Step (-z) (x - z) (x + y - z - w) (x - w) (x) by step_tac)
  have s8 := adv hF (show Step (x - z) (x + y - z - w) (x - w) (x) (z) by step_tac)
  have s9 := adv hF (show Step (x + y - z - w) (x - w) (x) (z) (-y + z + w) by step_tac)
  have s10 := adv hF (show Step (x - w) (x) (z) (-y + z + w) (w) by step_tac)
  rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]

lemma t5 (hF : ∀ p, H (F p) = H p) {x y z w : ℝ} (h1 : 0 ≤ z) (h2 : z ≤ y) (h3 : y ≤ w) (h4 : w ≤ x) :
    H (x, z, -y + z + w, w) = H (x, z, w, y) := by
  have s0 := adv hF (show Step (x) (z) (-y + z + w) (w) (-x + w) by step_tac)
  have s1 := adv hF (show Step (z) (-y + z + w) (w) (-x + w) (-z + w) by step_tac)
  have s2 := adv hF (show Step (-y + z + w) (w) (-x + w) (-z + w) (y - z) by step_tac)
  have s3 := adv hF (show Step (w) (-x + w) (-z + w) (y - z) (-z) by step_tac)
  have s4 := adv hF (show Step (-x + w) (-z + w) (y - z) (-z) (x - z) by step_tac)
  have s5 := adv hF (show Step (-z + w) (y - z) (-z) (x - z) (x - w) by step_tac)
  have s6 := adv hF (show Step (y - z) (-z) (x - z) (x - w) (x - y) by step_tac)
  have s7 := adv hF (show Step (-z) (x - z) (x - w) (x - y) (x) by step_tac)
  have s8 := adv hF (show Step (x - z) (x - w) (x - y) (x) (z) by step_tac)
  have s9 := adv hF (show Step (x - w) (x - y) (x) (z) (w) by step_tac)
  have s10 := adv hF (show Step (x - y) (x) (z) (w) (y) by step_tac)
  rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]

lemma t3 (hF : ∀ p, H (F p) = H p) {x t z w : ℝ} (h1 : 0 ≤ z) (h2 : w - z ≤ t) (h3 : t ≤ w) (h4 : w ≤ x) (h5 : z ≤ w) :
    H (x, z, w, t) = H (x, z, w, t + z - w) := by
  have s0 := adv hF (show Step (x) (z) (w) (t) (-x + w) by step_tac)
  have s1 := adv hF (show Step (z) (w) (t) (-x + w) (-z + w) by step_tac)
  have s2 := adv hF (show Step (w) (t) (-x + w) (-z + w) (t - w) by step_tac)
  have s3 := adv hF (show Step (t) (-x + w) (-z + w) (t - w) (-t - z + w) by step_tac)
  have s4 := adv hF (show Step (-x + w) (-z + w) (t - w) (-t - z + w) (x - z) by step_tac)
  have s5 := adv hF (show Step (-z + w) (t - w) (-t - z + w) (x - z) (x - w) by step_tac)
  have s6 := adv hF (show Step (t - w) (-t - z + w) (x - z) (x - w) (x - t - z + w) by step_tac)
  have s7 := adv hF (show Step (-t - z + w) (x - z) (x - w) (x - t - z + w) (x) by step_tac)
  have s8 := adv hF (show Step (x - z) (x - w) (x - t - z + w) (x) (z) by step_tac)
  have s9 := adv hF (show Step (x - w) (x - t - z + w) (x) (z) (w) by step_tac)
  have s10 := adv hF (show Step (x - t - z + w) (x) (z) (w) (t + z - w) by step_tac)
  rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]

lemma t2 (hF : ∀ p, H (F p) = H p) {x t z w : ℝ} (h1 : 0 ≤ z) (h2 : 0 ≤ t) (h3 : t ≤ w - z) (h4 : w ≤ x) (_h5 : z ≤ w) :
    H (x, z, w, t) = H (x, x + t + z - w, z, w) := by
  have s0 := adv hF (show Step (x) (z) (w) (t) (-x + w) by step_tac)
  have s1 := adv hF (show Step (z) (w) (t) (-x + w) (-z + w) by step_tac)
  have s2 := adv hF (show Step (w) (t) (-x + w) (-z + w) (-z) by step_tac)
  have s3 := adv hF (show Step (t) (-x + w) (-z + w) (-z) (-t - z + w) by step_tac)
  have s4 := adv hF (show Step (-x + w) (-z + w) (-z) (-t - z + w) (x - z) by step_tac)
  have s5 := adv hF (show Step (-z + w) (-z) (-t - z + w) (x - z) (x - w) by step_tac)
  have s6 := adv hF (show Step (-z) (-t - z + w) (x - z) (x - w) (x) by step_tac)
  have s7 := adv hF (show Step (-t - z + w) (x - z) (x - w) (x) (x + t + z - w) by step_tac)
  have s8 := adv hF (show Step (x - z) (x - w) (x) (x + t + z - w) (z) by step_tac)
  have s9 := adv hF (show Step (x - w) (x) (x + t + z - w) (z) (w) by step_tac)
  rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9]

lemma t1 (hF : ∀ p, H (F p) = H p) {x t z w : ℝ} (h1 : 0 ≤ z) (h2 : z ≤ w) (h3 : w ≤ t) (h4 : t ≤ x) :
    H (x, t, z, w) = H (x, t + z - w, z, w) := by
  have s0 := adv hF (show Step (x) (t) (z) (w) (-x + t) by step_tac)
  have s1 := adv hF (show Step (t) (z) (w) (-x + t) (-t + w) by step_tac)
  have s2 := adv hF (show Step (z) (w) (-x + t) (-t + w) (-z + w) by step_tac)
  have s3 := adv hF (show Step (w) (-x + t) (-t + w) (-z + w) (-z) by step_tac)
  have s4 := adv hF (show Step (-x + t) (-t + w) (-z + w) (-z) (x - t - z + w) by step_tac)
  have s5 := adv hF (show Step (-t + w) (-z + w) (-z) (x - t - z + w) (x - z) by step_tac)
  have s6 := adv hF (show Step (-z + w) (-z) (x - t - z + w) (x - z) (x - w) by step_tac)
  have s7 := adv hF (show Step (-z) (x - t - z + w) (x - z) (x - w) (x) by step_tac)
  have s8 := adv hF (show Step (x - t - z + w) (x - z) (x - w) (x) (t + z - w) by step_tac)
  have s9 := adv hF (show Step (x - z) (x - w) (x) (t + z - w) (z) by step_tac)
  have s10 := adv hF (show Step (x - w) (x) (t + z - w) (z) (w) by step_tac)
  rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]


/-! ### Values on the set `x ≥ w ≥ y ≥ z ≥ 0` -/

theorem V3_value {x y z w : ℝ} (h1 : 0 ≤ z) (h2 : z ≤ y) (h3 : y ≤ w) (h4 : w ≤ x) :
    V3 (x, y, z, w) = max z (x - w) := by
  have i0 : F^[0] (x, y, z, w) = (x, y, z, w) := rfl
  have i1 : F^[1] (x, y, z, w) = (y, z, w, -x + w) := by
    rw [Function.iterate_succ_apply', i0]; exact F_step (by step_tac)
  have i2 : F^[2] (x, y, z, w) = (z, w, -x + w, -y + w) := by
    rw [Function.iterate_succ_apply', i1]; exact F_step (by step_tac)
  have i3 : F^[3] (x, y, z, w) = (w, -x + w, -y + w, -z + w) := by
    rw [Function.iterate_succ_apply', i2]; exact F_step (by step_tac)
  have i4 : F^[4] (x, y, z, w) = (-x + w, -y + w, -z + w, -z) := by
    rw [Function.iterate_succ_apply', i3]; exact F_step (by step_tac)
  have i5 : F^[5] (x, y, z, w) = (-y + w, -z + w, -z, x - z) := by
    rw [Function.iterate_succ_apply', i4]; exact F_step (by step_tac)
  have i6 : F^[6] (x, y, z, w) = (-z + w, -z, x - z, x + y - z - w) := by
    rw [Function.iterate_succ_apply', i5]; exact F_step (by step_tac)
  have i7 : F^[7] (x, y, z, w) = (-z, x - z, x + y - z - w, x - w) := by
    rw [Function.iterate_succ_apply', i6]; exact F_step (by step_tac)
  have i8 : F^[8] (x, y, z, w) = (x - z, x + y - z - w, x - w, x) := by
    rw [Function.iterate_succ_apply', i7]; exact F_step (by step_tac)
  have i9 : F^[9] (x, y, z, w) = (x + y - z - w, x - w, x, z) := by
    rw [Function.iterate_succ_apply', i8]; exact F_step (by step_tac)
  have i10 : F^[10] (x, y, z, w) = (x - w, x, z, -y + z + w) := by
    rw [Function.iterate_succ_apply', i9]; exact F_step (by step_tac)
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hz : z ≤ max z (x - w) := le_max_left _ _
    have hw : x - w ≤ max z (x - w) := le_max_right _ _
    interval_cases j
    · rw [i0]; exact (min_le_right _ _).trans hz
    · rw [i1]; exact ((min_le_left _ _).trans (min_le_right _ _)).trans hz
    · rw [i2]; exact ((min_le_left _ _).trans (min_le_left _ _)).trans hz
    · rw [i3]; exact ((min_le_left _ _).trans (min_le_right _ _)).trans (by simp only; linarith)
    · rw [i4]; exact ((min_le_left _ _).trans (min_le_left _ _)).trans (by simp only; linarith)
    · rw [i5]; exact (min_le_right _ _).trans (by simp only; linarith)
    · rw [i6]; exact ((min_le_left _ _).trans (min_le_right _ _)).trans (by simp only; linarith)
    · rw [i7]; exact ((min_le_left _ _).trans (min_le_left _ _)).trans (by simp only; linarith)
    · rw [i8]; exact (min_le_right _ _).trans hw
    · rw [i9]; exact ((min_le_left _ _).trans (min_le_right _ _)).trans hw
    · rw [i10]; exact ((min_le_left _ _).trans (min_le_left _ _)).trans hw
  · refine max_le ?_ ?_
    · have h : z ≤ run3 (F^[0] (x, y, z, w)) := by
        rw [i0]; exact le_min (le_min (by simp only; linarith) h2) le_rfl
      exact h.trans (Finset.le_sup' (fun j => run3 (F^[j] (x, y, z, w)))
        (Finset.mem_range.2 (by norm_num)))
    · have h : x - w ≤ run3 (F^[8] (x, y, z, w)) := by
        rw [i8]; exact le_min (le_min (by simp only; linarith) (by simp only; linarith)) le_rfl
      exact h.trans (Finset.le_sup' (fun j => run3 (F^[j] (x, y, z, w)))
        (Finset.mem_range.2 (by norm_num)))

theorem V1_value {x y z w : ℝ} (h1 : 0 ≤ z) (h2 : z ≤ y) (h3 : y ≤ w) (h4 : w ≤ x) :
    V1 (x, y, z, w) = x := by
  simp only [V1]
  rw [max_eq_right (show (0 : ℝ) ≤ x by linarith), max_eq_left (show y ≤ x by linarith),
    max_eq_left (show z ≤ x by linarith), max_eq_left h4, max_eq_left (show -x ≤ 0 by linarith),
    max_eq_left (show -y ≤ 0 by linarith), max_eq_left (show -z ≤ 0 by linarith),
    max_eq_left (show -w ≤ 0 by linarith)]
  ring

theorem V2_value {x y z w : ℝ} (h1 : 0 ≤ z) (h2 : z ≤ y) (h3 : y ≤ w) (h4 : w ≤ x) :
    V2 (x, y, z, w) = x + w - z := by
  simp only [V2]
  rw [max_eq_right (show (0 : ℝ) ≤ x by linarith), max_eq_left (show y ≤ x by linarith),
    max_eq_left (show z ≤ x by linarith), max_eq_left h4,
    max_eq_right (show x ≤ x + w by linarith), max_eq_right (show (0 : ℝ) ≤ y by linarith),
    max_eq_left h2, max_eq_right h1, max_eq_right (show z ≤ w by linarith)]
  ring

/-! ### `V1` and `V2` are first integrals (known; included for completeness) -/

theorem V1_invariant (p : ℝ × ℝ × ℝ × ℝ) : V1 (F p) = V1 p := by
  obtain ⟨x, y, z, w⟩ := p
  obtain ⟨M, hM⟩ : ∃ M, M = max (max (max y z) w) 0 := ⟨_, rfl⟩
  have e1 : max (max (max (max 0 y) z) w) (M - x) = max M (M - x) := by
    rw [hM]; congr 1; rw [max_comm _ (0 : ℝ), ← max_assoc, ← max_assoc]
  have e2 : max (max (max (max 0 x) y) z) w = max M x := by
    rw [hM]; ac_rfl
  have hM0 : 0 ≤ M := by rw [hM]; exact le_max_right _ _
  simp only [V1, F, ← hM]
  rw [e1, e2]
  have : max M (M - x) + max 0 (-(M - x)) = max M x + max 0 (-x) := by
    rcases le_total 0 x with h | h <;> rcases le_total M x with h' | h' <;>
    simp only [max_def] <;> split_ifs <;> linarith
  linarith

theorem V2_invariant (p : ℝ × ℝ × ℝ × ℝ) : V2 (F p) = V2 p := by
  obtain ⟨x, y, z, w⟩ := p
  obtain ⟨M, hM⟩ : ∃ M, M = max (max (max y z) w) 0 := ⟨_, rfl⟩
  have e1 : max (max (max (max 0 y) z) w) (M - x) = max M (M - x) := by
    rw [hM]; congr 1; rw [max_comm _ (0 : ℝ), ← max_assoc, ← max_assoc]
  have e2 : max (max (max (max 0 x) y) z) w = max M x := by
    rw [hM]; ac_rfl
  simp only [V2, F, ← hM]
  rw [e1, e2]
  have h1 : max (max M (M - x)) (y + (M - x)) = M - x + max (max 0 x) y := by
    simp only [max_def]; split_ifs <;> linarith
  have h2 : max (max 0 w) (M - x) = max (max M x) (x + w) - x := by
    simp only [max_def]; split_ifs <;> linarith
  rw [h1, h2]; ring

/-! ### Continuity and independence -/

lemma F_continuous : Continuous F := by unfold F; fun_prop

theorem V3_continuous : Continuous V3 := by
  unfold V3
  refine Continuous.finset_sup'_apply _ fun j _ => ?_
  have h : Continuous (F^[j]) := F_continuous.iterate j
  unfold run3
  fun_prop

/-- The triple `(V1, V2, V3)` maps the set `x > w > y > z > 0` onto a set that contains a
nonempty open subset of `ℝ³`; a relation `R (V1, V2, V3) = 0` there forces `R = 0` on it. -/
theorem independent (a b c : ℝ) (h1 : a < b) (h2 : b + c < 2 * a) (h3 : 2 * a - b < 2 * c) :
    ∃ x y z w : ℝ, 0 < z ∧ z < y ∧ y < w ∧ w < x ∧
      V1 (x, y, z, w) = a ∧ V2 (x, y, z, w) = b ∧ V3 (x, y, z, w) = c := by
  have k1 : 0 ≤ c := by linarith
  have k2 : c ≤ (b - a + 2 * c) / 2 := by linarith
  have k3 : (b - a + 2 * c) / 2 ≤ b - a + c := by linarith
  have k4 : b - a + c ≤ a := by linarith
  refine ⟨a, (b - a + 2 * c) / 2, c, b - a + c, by linarith, by linarith, by linarith,
    by linarith, V1_value k1 k2 k3 k4, ?_, ?_⟩
  · rw [V2_value k1 k2 k3 k4]; ring
  · rw [V3_value k1 k2 k3 k4]; exact max_eq_left (by linarith)

/-! ### There is no independent fourth continuous first integral on this set -/

lemma periodic_const {P : ℝ → ℝ} (hP : Continuous P) {a c : ℝ} (hc : c ≠ 0)
    (ha : ∀ q : ℚ, a ≠ q * c) (h1 : ∀ t, P (t + a) = P t) (h2 : ∀ t, P (t + c) = P t) :
    ∀ s t, P s = P t := by
  let S : AddSubgroup ℝ :=
    { carrier := {s | ∀ t, P (t + s) = P t}
      zero_mem' := fun t => by simp
      add_mem' := fun {u v} hu hv t => by rw [← add_assoc, hv, hu]
      neg_mem' := fun {u} hu t => by
        have := hu (t + -u)
        rw [neg_add_cancel_right] at this
        exact this.symm }
  have haS : a ∈ S := h1
  have hcS : c ∈ S := h2
  have hd : Dense (S : Set ℝ) := by
    apply AddSubgroup.dense_of_no_min
    · intro h
      rw [h, AddSubgroup.mem_bot] at hcS
      exact hc hcS
    · rintro ⟨g, hg⟩
      have hS := AddSubgroup.zmultiples_eq_of_isLeast_mem_and_pos hg
      rw [← hS, AddSubgroup.mem_zmultiples_iff] at haS hcS
      obtain ⟨m, hm⟩ := haS
      obtain ⟨n, hn⟩ := hcS
      rw [zsmul_eq_mul] at hm hn
      have hn0 : (n : ℝ) ≠ 0 := by
        intro h
        apply hc
        rw [← hn, h, zero_mul]
      apply ha ((m : ℚ) / n)
      rw [← hm, ← hn]
      push_cast
      field_simp
  have key : ∀ t s, P (t + s) = P t := fun t s =>
    congrFun (Continuous.ext_on hd (hP.comp (continuous_const.add continuous_id))
      continuous_const (fun s hs => hs t)) s
  intro s t
  have h := key t (s - t)
  rw [add_sub_cancel] at h
  exact h

lemma swap (hF : ∀ p, H (F p) = H p) {x y z w : ℝ} (h1 : 0 ≤ z) (h2 : z ≤ y) (h3 : y ≤ w)
    (h4 : w ≤ x) : H (x, y, z, w) = H (x, z, w, y) :=
  (t4 hF h1 h2 h3 h4).trans (t5 hF h1 h2 h3 h4)

lemma const_of_good (hc : Continuous H) (hF : ∀ p, H (F p) = H p) {x z w : ℝ} (hz : 0 ≤ z)
    (hzw : z < w) (hwx : w ≤ x) (hx : ∀ q : ℚ, x ≠ q * (w - z)) {y y' : ℝ}
    (h1 : z ≤ y) (h2 : y ≤ w) (h1' : z ≤ y') (h2' : y' ≤ w) :
    H (x, y, z, w) = H (x, y', z, w) := by
  obtain ⟨c, hcd⟩ : ∃ c, c = w - z := ⟨_, rfl⟩
  have hc0 : 0 < c := by linarith
  rw [← hcd] at hx
  let Q : ℝ → ℝ := fun t => H (x, z, w, c * Int.fract (t / c))
  have hQc : Continuous Q := by
    have h : Continuous ((fun s => H (x, z, w, c * s)) ∘ Int.fract) := by
      apply ContinuousOn.comp_fract''
      · exact Continuous.continuousOn (by fun_prop)
      · have h := t3 hF (x := x) (t := c) hz (by linarith) (by linarith) hwx hzw.le
        have e : c + z - w = 0 := by linarith
        rw [e] at h
        simp only [mul_zero, mul_one]
        exact h.symm
    exact h.comp (continuous_id.div_const c)
  have hQi : ∀ (t : ℝ) (n : ℤ), Q (t + n * c) = Q t := by
    intro t n
    have e : (t + n * c) / c = t / c + n := by field_simp
    simp only [Q, e, Int.fract_add_intCast]
  have hQ1 : ∀ t, Q (t + c) = Q t := fun t => by
    have h := hQi t 1
    rwa [Int.cast_one, one_mul] at h
  have hQ1' : ∀ t, Q (t + z - w) = Q t := fun t => by
    rw [← hQ1 (t + z - w)]; congr 1; linarith
  have hQ0 : ∀ t, 0 ≤ t → t < c → Q t = H (x, z, w, t) := by
    intro t h0 h1
    have e : Int.fract (t / c) = t / c :=
      Int.fract_eq_self.2 ⟨div_nonneg h0 hc0.le, (div_lt_one hc0).2 h1⟩
    simp only [Q, e]
    rw [mul_div_cancel₀ t hc0.ne']
  have hA : ∀ n : ℕ, ∀ t, 0 ≤ t → t ≤ w → t < (n + 1) * c → H (x, z, w, t) = Q t := by
    intro n
    induction n with
    | zero => intro t h0 _ h; exact (hQ0 t h0 (by simpa using h)).symm
    | succ n ih =>
      intro t h0 hw h
      rcases lt_or_ge t c with h' | h'
      · exact (hQ0 t h0 h').symm
      · rw [t3 hF hz (by linarith) hw hwx hzw.le, ← hQ1' t]
        push_cast at h
        exact ih _ (by linarith) (by linarith) (by linarith)
  have hA' : ∀ t, 0 ≤ t → t ≤ w → H (x, z, w, t) = Q t := by
    intro t h0 hw
    obtain ⟨n, hn⟩ := exists_nat_gt (t / c)
    exact hA n t h0 hw (by rw [div_lt_iff₀ hc0] at hn; linarith)
  have hB : ∀ n : ℕ, ∀ X, z ≤ X → X ≤ x → X ≤ w + n * c → H (x, X, z, w) = Q X := by
    intro n
    induction n with
    | zero =>
      intro X h0 _ h
      have h' : X ≤ w := by simpa using h
      rw [swap hF hz h0 h' hwx, hA' X (by linarith) h']
    | succ n ih =>
      intro X h0 hX h
      rcases le_total X w with h' | h'
      · rw [swap hF hz h0 h' hwx, hA' X (by linarith) h']
      · rw [t1 hF hz hzw.le h' hX, ← hQ1' X]
        push_cast at h
        exact ih _ (by linarith) (by linarith) (by linarith)
  have hB' : ∀ X, z ≤ X → X ≤ x → H (x, X, z, w) = Q X := by
    intro X h0 hX
    obtain ⟨n, hn⟩ := exists_nat_gt ((X - w) / c)
    exact hB n X h0 hX (by rw [div_lt_iff₀ hc0] at hn; linarith)
  have hQx : ∀ t, Q (t + x) = Q t := by
    intro t
    obtain ⟨r, hr⟩ : ∃ r, r = c * Int.fract (t / c) := ⟨_, rfl⟩
    have r0 : 0 ≤ r := by rw [hr]; exact mul_nonneg hc0.le (Int.fract_nonneg _)
    have r1 : r < c := by
      rw [hr]
      calc c * Int.fract (t / c) < c * 1 := mul_lt_mul_of_pos_left (Int.fract_lt_one _) hc0
        _ = c := mul_one c
    have et : t = r + (⌊t / c⌋ : ℤ) * c := by
      have h := Int.floor_add_fract (t / c)
      have h' : t = (t / c) * c := by field_simp
      rw [hr]
      nlinarith [h, h']
    have e1 : Q t = Q r := by
      conv_lhs => rw [et]
      exact hQi r _
    have e2 : Q (t + x) = Q (r + x) := by
      have : t + x = (r + x) + (⌊t / c⌋ : ℤ) * c := by linarith
      rw [this]
      exact hQi _ _
    rw [e1, e2, hQ0 r r0 r1, t2 hF hz r0 (by linarith) hwx hzw.le,
      hB' _ (by linarith) (by linarith), hQ1' (x + r), add_comm x r]
  rw [hB' y h1 (by linarith), hB' y' h1' (by linarith)]
  exact periodic_const hQc hc0.ne' hx hQx hQ1 y y'

/-- **Main step for "no independent fourth".** On `x ≥ w ≥ y ≥ z ≥ 0` a continuous first integral
of `F` does not depend on `y`. -/
theorem no_fourth (hc : Continuous H) (hF : ∀ p, H (F p) = H p) {x y y' z w : ℝ} (hz : 0 ≤ z)
    (h1 : z ≤ y) (h2 : y ≤ w) (h1' : z ≤ y') (h2' : y' ≤ w) (hwx : w ≤ x) :
    H (x, y, z, w) = H (x, y', z, w) := by
  rcases eq_or_lt_of_le (h1.trans h2) with h | hzw
  · have e1 : y = z := by linarith
    have e2 : y' = z := by linarith
    rw [e1, e2]
  have hcl : IsClosed {s : ℝ | H (s, y, z, w) = H (s, y', z, w)} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have hmem : x ∈ closure {s : ℝ | H (s, y, z, w) = H (s, y', z, w)} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hex : ∃ s ∈ Ioo x (x + ε), s ∉ range (fun q : ℚ => (q : ℝ) * (w - z)) := by
      by_contra hcon
      push Not at hcon
      have h3 : (Ioo x (x + ε)).Countable := (countable_range _).mono hcon
      rw [Cardinal.Real.Ioo_countable_iff] at h3
      linarith
    obtain ⟨s, hs, hs'⟩ := hex
    refine ⟨s, const_of_good hc hF hz hzw (hwx.trans hs.1.le)
      (fun q hq => hs' ⟨q, hq.symm⟩) h1 h2 h1' h2', ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  rw [hcl.closure_eq] at hmem
  exact hmem

/-- On `x ≥ w ≥ y ≥ z ≥ 0` with `x - w ≤ z`, a continuous first integral is an explicit function of `V1, V2, V3`. -/
theorem function_of_three (hc : Continuous H) (hF : ∀ p, H (F p) = H p) {x y z w : ℝ}
    (hz : 0 ≤ z) (h1 : z ≤ y) (h2 : y ≤ w) (hwx : w ≤ x) (h : x - w ≤ z) :
    H (x, y, z, w) = H (V1 (x, y, z, w), V3 (x, y, z, w), V3 (x, y, z, w),
      V2 (x, y, z, w) - V1 (x, y, z, w) + V3 (x, y, z, w)) := by
  rw [V1_value hz h1 h2 hwx, V2_value hz h1 h2 hwx, V3_value hz h1 h2 hwx, max_eq_left h]
  have e : x + w - z - x + z = w := by ring
  rw [e]
  exact no_fourth hc hF hz h1 h2 le_rfl (h1.trans h2) hwx

/-- The same where `z ≤ x - w`, with another explicit function. -/
theorem function_of_three' (hc : Continuous H) (hF : ∀ p, H (F p) = H p) {x y z w : ℝ}
    (hz : 0 ≤ z) (h1 : z ≤ y) (h2 : y ≤ w) (hwx : w ≤ x) (h : z ≤ x - w) :
    H (x, y, z, w) = H (V1 (x, y, z, w),
      2 * V1 (x, y, z, w) - V2 (x, y, z, w) - V3 (x, y, z, w),
      2 * V1 (x, y, z, w) - V2 (x, y, z, w) - V3 (x, y, z, w),
      V1 (x, y, z, w) - V3 (x, y, z, w)) := by
  rw [V1_value hz h1 h2 hwx, V2_value hz h1 h2 hwx, V3_value hz h1 h2 hwx, max_eq_right h]
  have e1 : 2 * x - (x + w - z) - (x - w) = z := by ring
  have e2 : x - (x - w) = w := by ring
  rw [e1, e2]
  exact no_fourth hc hF hz h1 h2 le_rfl (h1.trans h2) hwx

/-! ### What "no independent fourth" means -/

/-- The region `x ≥ w ≥ y ≥ z ≥ 0`, for a state `(x, y, z, w)` whose newest term is `w`. -/
def Region : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.2.2.1 ∧ p.2.2.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2.2 ∧ p.2.2.2 ≤ p.1}

/-- On the region, every continuous first integral agrees at each point with one of two continuous
functions of `V1, V2, V3`. -/
theorem two_graphs (hc : Continuous H) (hF : ∀ p, H (F p) = H p) :
    ∃ g g' : ℝ × ℝ × ℝ → ℝ, Continuous g ∧ Continuous g' ∧ ∀ p ∈ Region,
      H p = g (V1 p, V2 p, V3 p) ∨ H p = g' (V1 p, V2 p, V3 p) := by
  refine ⟨fun v => H (v.1, v.2.2, v.2.2, v.2.1 - v.1 + v.2.2),
    fun v => H (v.1, 2 * v.1 - v.2.1 - v.2.2, 2 * v.1 - v.2.1 - v.2.2, v.1 - v.2.2),
    hc.comp (by fun_prop), hc.comp (by fun_prop), ?_⟩
  rintro ⟨x, y, z, w⟩ ⟨h1, h2, h3, h4⟩
  rcases le_total (x - w) z with h | h
  · exact Or.inl (function_of_three hc hF h1 h2 h3 h4 h)
  · exact Or.inr (function_of_three' hc hF h1 h2 h3 h4 h)

/-- No independent fourth: for a continuous first integral `H` the values `(V1, V2, V3, H)` on the
region contain no nonempty open subset of `ℝ⁴`. -/
theorem no_independent_fourth (hc : Continuous H) (hF : ∀ p, H (F p) = H p) :
    interior ((fun p => (V1 p, V2 p, V3 p, H p)) '' Region) = ∅ := by
  obtain ⟨g, g', -, -, hg⟩ := two_graphs hc hF
  rw [Set.eq_empty_iff_forall_notMem]
  rintro ⟨a, b, c, d⟩ hd
  have hι : Continuous (fun t : ℝ => (a, b, c, t)) := by fun_prop
  have hn := hι.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hd)
  refine infinite_of_mem_nhds d hn ((Set.toFinite {g (a, b, c), g' (a, b, c)}).subset ?_)
  intro t ht
  obtain ⟨p, hp, e⟩ := interior_subset ht
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4⟩ := e
  have := hg p hp
  rw [e1, e2, e3, e4] at this
  simpa using this

/-- The open set `x > w > y > z > 0`, `z > x - w` is mapped by `(V1, V2, V3) = (x, x + w - z, z)`
exactly onto the open set `a < b`, `b + c < 2 a`, `2 a - b < 2 c`. -/
theorem image_open_piece :
    (fun p => (V1 p, V2 p, V3 p)) '' {p : ℝ × ℝ × ℝ × ℝ | 0 < p.2.2.1 ∧ p.2.2.1 < p.2.1 ∧
      p.2.1 < p.2.2.2 ∧ p.2.2.2 < p.1 ∧ p.1 - p.2.2.2 < p.2.2.1}
    = {v | v.1 < v.2.1 ∧ v.2.1 + v.2.2 < 2 * v.1 ∧ 2 * v.1 - v.2.1 < 2 * v.2.2} := by
  ext ⟨a, b, c⟩
  constructor
  · rintro ⟨⟨x, y, z, w⟩, ⟨h1, h2, h3, h4, h5⟩, e⟩
    simp only at h1 h2 h3 h4 h5
    simp only [V1_value h1.le h2.le h3.le h4.le, V2_value h1.le h2.le h3.le h4.le,
      V3_value h1.le h2.le h3.le h4.le, max_eq_left h5.le, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    refine ⟨?_, ?_, ?_⟩ <;> simp only <;> linarith
  · rintro ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    have k1 : 0 < c := by linarith
    have k2 : c < (c + (b - a + c)) / 2 := by linarith
    have k3 : (c + (b - a + c)) / 2 < b - a + c := by linarith
    have k4 : b - a + c < a := by linarith
    have k5 : a - (b - a + c) < c := by linarith
    refine ⟨(a, (c + (b - a + c)) / 2, c, b - a + c), ⟨k1, k2, k3, k4, k5⟩, ?_⟩
    simp only [V1_value k1.le k2.le k3.le k4.le, V2_value k1.le k2.le k3.le k4.le,
      V3_value k1.le k2.le k3.le k4.le, max_eq_left k5.le, Prod.mk.injEq]
    exact ⟨trivial, by ring, trivial⟩

/-- Ten blocks are not enough: from `(90, 100, 40, 0)` the blocks 1 to 10 have level at most `70`,
and block 11, which is among the first ten blocks of the next state, has level `90`. -/
theorem ten_not_enough : (∀ j < 10, run3 (F^[j] (90, 100, 40, 0)) ≤ 70) ∧
    run3 (F^[10] (90, 100, 40, 0)) = 90 := by
  constructor
  · intro j hj
    interval_cases j <;> norm_num [run3, F, Function.iterate_succ_apply']
  · norm_num [run3, F, Function.iterate_succ_apply']

/-! ### Decreasing starts are periodic (known; it limits what `no_fourth` can say elsewhere) -/

theorem decreasing_periodic {x y z w : ℝ} (h1 : 0 ≤ w) (h2 : w ≤ z) (h3 : z ≤ y) (h4 : y ≤ x) :
    F^[11] (x, y, z, w) = (x, y, z, w) := by
  have i0 : F^[0] (x, y, z, w) = (x, y, z, w) := rfl
  have i1 : F^[1] (x, y, z, w) = (y, z, w, y - x) := by
    rw [Function.iterate_succ_apply', i0]; exact F_step (by step_tac)
  have i2 : F^[2] (x, y, z, w) = (z, w, y - x, z - y) := by
    rw [Function.iterate_succ_apply', i1]; exact F_step (by step_tac)
  have i3 : F^[3] (x, y, z, w) = (w, y - x, z - y, w - z) := by
    rw [Function.iterate_succ_apply', i2]; exact F_step (by step_tac)
  have i4 : F^[4] (x, y, z, w) = (y - x, z - y, w - z, -w) := by
    rw [Function.iterate_succ_apply', i3]; exact F_step (by step_tac)
  have i5 : F^[5] (x, y, z, w) = (z - y, w - z, -w, x - y) := by
    rw [Function.iterate_succ_apply', i4]; exact F_step (by step_tac)
  have i6 : F^[6] (x, y, z, w) = (w - z, -w, x - y, x - z) := by
    rw [Function.iterate_succ_apply', i5]; exact F_step (by step_tac)
  have i7 : F^[7] (x, y, z, w) = (-w, x - y, x - z, x - w) := by
    rw [Function.iterate_succ_apply', i6]; exact F_step (by step_tac)
  have i8 : F^[8] (x, y, z, w) = (x - y, x - z, x - w, x) := by
    rw [Function.iterate_succ_apply', i7]; exact F_step (by step_tac)
  have i9 : F^[9] (x, y, z, w) = (x - z, x - w, x, y) := by
    rw [Function.iterate_succ_apply', i8]; exact F_step (by step_tac)
  have i10 : F^[10] (x, y, z, w) = (x - w, x, y, z) := by
    rw [Function.iterate_succ_apply', i9]; exact F_step (by step_tac)
  have i11 : F^[11] (x, y, z, w) = (x, y, z, w) := by
    rw [Function.iterate_succ_apply', i10]; exact F_step (by step_tac)
  exact i11

end OAMD.MaxFour
