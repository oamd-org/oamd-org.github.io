import Main
open Finset

/-! The statements below are written out from scratch, without the definitions of this study.

`N` is the set of voters, `C` the set of candidates, and `rank v c` is the position of candidate `c` in the
ranking of voter `v` (smaller is better, no ties). `d v c` is the distance from voter `v` to candidate `c`.
The number `med c` is the least `r` such that more than half of the voters are within distance `r` of `c`. -/

/-- Upper bound. For all rankings of at least three candidates there is one lottery `p` that works for every
consistent metric `d` and every candidate `o`. -/
example (C N : Type) [Fintype C] [Fintype N] [Nonempty N] (hm : 3 ≤ Fintype.card C)
    (rank : N → C → ℕ) (hr : ∀ v a b, rank v a = rank v b → a = b) :
    ∃ p : C → ℝ, ((∀ c, 0 ≤ p c) ∧ ∑ c, p c = 1) ∧
      ∀ d : N → C → ℝ,
        ((∀ v c, 0 ≤ d v c) ∧ (∀ v w a b, d v a ≤ d v b + d w b + d w a) ∧
          ∀ v a b, rank v a < rank v b → d v a ≤ d v b) →
        ∀ med : C → ℝ,
          (∀ c, Fintype.card N < 2 * (univ.filter (fun v => d v c ≤ med c)).card ∧
            ∀ r, Fintype.card N < 2 * (univ.filter (fun v => d v c ≤ r)).card → med c ≤ r) →
          ∀ o, ∑ c, p c * med c ≤ (4 - 3 / (Fintype.card C : ℝ)) * med o :=
  OAMD.MedianDistortion.achievable C hm N rank (fun v _ _ h => hr v _ _ h)

/-- One lottery for all costs in the paper: the `t`-th smallest distance for every `t > n/2`, and the total distance. -/
example (C N : Type) [Fintype C] [Fintype N] (hm : 3 ≤ Fintype.card C)
    (rank : N → C → ℕ) (hr : ∀ v a b, rank v a = rank v b → a = b) :
    ∃ p : C → ℝ, ((∀ c, 0 ≤ p c) ∧ ∑ c, p c = 1) ∧
      ∀ d : N → C → ℝ,
        ((∀ v c, 0 ≤ d v c) ∧ (∀ v w a b, d v a ≤ d v b + d w b + d w a) ∧
          ∀ v a b, rank v a < rank v b → d v a ≤ d v b) →
        (∀ t : ℕ, Fintype.card N < 2 * t → ∀ cost : C → ℝ,
          (∀ c, t ≤ (univ.filter (fun v => d v c ≤ cost c)).card ∧
            ∀ r, t ≤ (univ.filter (fun v => d v c ≤ r)).card → cost c ≤ r) →
          ∀ o, ∑ c, p c * cost c ≤ (4 - 3 / (Fintype.card C : ℝ)) * cost o) ∧
        ∀ o, ∑ c, p c * ∑ v, d v c ≤ (4 - 3 / (Fintype.card C : ℝ)) * ∑ v, d v o := by
  obtain ⟨p, h0, h1, h⟩ := OAMD.MedianDistortion.one_lottery hm rank (fun v _ _ e => hr v _ _ e)
  exact ⟨p, ⟨h0, h1⟩, fun d hd => h d hd.1 hd.2.1 hd.2.2⟩

/-- Lower bound for an odd number `2k+1 ≥ 3` of candidates. If the factor `D` works for all rankings, then
`D ≥ 4 - 3/(2k+1)`. -/
example (k : ℕ) (hk : 1 ≤ k) (D : ℝ)
    (h : ∀ (N : Type) [Fintype N] [Nonempty N] (rank : N → Fin (2 * k + 1) → ℕ),
      (∀ v a b, rank v a = rank v b → a = b) →
      ∃ p : Fin (2 * k + 1) → ℝ, ((∀ c, 0 ≤ p c) ∧ ∑ c, p c = 1) ∧
        ∀ d : N → Fin (2 * k + 1) → ℝ,
          ((∀ v c, 0 ≤ d v c) ∧ (∀ v w a b, d v a ≤ d v b + d w b + d w a) ∧
            ∀ v a b, rank v a < rank v b → d v a ≤ d v b) →
          ∀ med : Fin (2 * k + 1) → ℝ,
            (∀ c, Fintype.card N < 2 * (univ.filter (fun v => d v c ≤ med c)).card ∧
              ∀ r, Fintype.card N < 2 * (univ.filter (fun v => d v c ≤ r)).card → med c ≤ r) →
            ∀ o, ∑ c, p c * med c ≤ D * med o) :
    4 - 3 / ((2 * k + 1 : ℕ) : ℝ) ≤ D :=
  (OAMD.MedianDistortion.optimal_odd k hk).2 (fun N _ _ rank hr => h N rank (fun v _ _ e => hr v e))

/-- Lower bound for an even number `2k+2 ≥ 4` of candidates: `D ≥ 4 - 3/(2k+1)`. -/
example (k : ℕ) (hk : 1 ≤ k) (D : ℝ)
    (h : ∀ (N : Type) [Fintype N] [Nonempty N] (rank : N → Option (Fin (2 * k + 1)) → ℕ),
      (∀ v a b, rank v a = rank v b → a = b) →
      ∃ p : Option (Fin (2 * k + 1)) → ℝ, ((∀ c, 0 ≤ p c) ∧ ∑ c, p c = 1) ∧
        ∀ d : N → Option (Fin (2 * k + 1)) → ℝ,
          ((∀ v c, 0 ≤ d v c) ∧ (∀ v w a b, d v a ≤ d v b + d w b + d w a) ∧
            ∀ v a b, rank v a < rank v b → d v a ≤ d v b) →
          ∀ med : Option (Fin (2 * k + 1)) → ℝ,
            (∀ c, Fintype.card N < 2 * (univ.filter (fun v => d v c ≤ med c)).card ∧
              ∀ r, Fintype.card N < 2 * (univ.filter (fun v => d v c ≤ r)).card → med c ≤ r) →
            ∀ o, ∑ c, p c * med c ≤ D * med o) :
    Fintype.card (Option (Fin (2 * k + 1))) = 2 * k + 2 ∧ 4 - 3 / ((2 * k + 1 : ℕ) : ℝ) ≤ D :=
  ⟨by simp, OAMD.MedianDistortion.lower_even k hk (fun N _ _ rank hr => h N rank (fun v _ _ e => hr v e))⟩

/-- Median costs exist for every assignment of distances to a nonempty finite set of voters. -/
example (N C : Type) [Fintype N] [Nonempty N] (d : N → C → ℝ) :
    ∃ med : C → ℝ, ∀ c, Fintype.card N < 2 * (univ.filter (fun v => d v c ≤ med c)).card ∧
      ∀ r, Fintype.card N < 2 * (univ.filter (fun v => d v c ≤ r)).card → med c ≤ r :=
  OAMD.MedianDistortion.exists_medianCost d

/-- Key lemma, written out. `T a b` means "`a` beats `b`". For every probability vector `q` some candidate `a` that
reaches each of its coverers by a path of three arrows has average payoff at least `3/m`. -/
example (C : Type) [Fintype C] [DecidableEq C] (T : C → C → Prop) [DecidableRel T]
    [∀ a b, Decidable (T b a ∧ ∀ z, T a z → T b z)]
    (h1 : ∀ a b, T a b → ¬ T b a) (h2 : ∀ a b, a ≠ b → T a b ∨ T b a) (hm : 3 ≤ Fintype.card C)
    (q : C → ℝ) (hq : ∀ b, 0 ≤ q b) (hq1 : ∑ b, q b = 1) :
    ∃ a, (∀ b, (T b a ∧ ∀ z, T a z → T b z) → ∃ y z, T a z ∧ T z y ∧ T y b) ∧
      3 / (Fintype.card C : ℝ) ≤ ∑ b, q b *
        (if a = b then 3 else if T a b then 1 else if (T b a ∧ ∀ z, T a z → T b z) then -3 else -1 : ℝ) := by
  obtain ⟨a, ha, h⟩ := OAMD.MedianDistortion.exists_reply ⟨h1, h2⟩ hm hq hq1
  refine ⟨a, ha, h.trans (le_of_eq (sum_congr rfl fun b _ => ?_))⟩
  unfold OAMD.MedianDistortion.S OAMD.MedianDistortion.Cov
  congr 1
  split_ifs <;> rfl

