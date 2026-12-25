import Main

/-!
Audit: the headline statements written out with Mathlib notions only.

* `N` is the finite nonempty set of voters, `Fin m` the set of candidates; `rank v a < rank v b` means that
  voter `v` prefers `a` to `b` (`rank v` injective: strict rankings).
* `d` is a metric: nonnegative with the quadrilateral inequality; it is consistent with the rankings.
* `med c` is the `(⌊n/2⌋+1)`-st smallest of the numbers `d v c`: the least `r` with at least `⌊n/2⌋ + 1`
  voters within distance `r`.
* `Rule m D` says: for every election with `m` candidates some lottery `p` has expected median cost at most
  `D` times the median cost of every candidate, for every consistent metric.
-/

open Finset

/-- Some randomized voting rule with `m` candidates has median distortion at most `D`. -/
def Rule (m : ℕ) (D : ℝ) : Prop :=
  ∀ (N : Type) [Fintype N] [Nonempty N] (rank : N → Fin m → ℕ), (∀ v, Function.Injective (rank v)) →
    ∃ p : Fin m → ℝ, (∀ c, 0 ≤ p c) ∧ ∑ c, p c = 1 ∧
      ∀ d : N → Fin m → ℝ, (∀ v c, 0 ≤ d v c) → (∀ v w a b, d v a ≤ d v b + d w b + d w a) →
        (∀ v a b, rank v a < rank v b → d v a ≤ d v b) →
        ∀ med : Fin m → ℝ,
          (∀ c, IsLeast {r : ℝ | Fintype.card N / 2 + 1 ≤ (univ.filter (fun v => d v c ≤ r)).card} (med c)) →
          ∀ o, ∑ c, p c * med c ≤ D * med o

theorem rule_iff (m : ℕ) (D : ℝ) : Rule m D ↔ OAMD.MedianEven.Achievable (Fin m) D := by
  have e : ∀ (N : Type) [Fintype N] (d : N → Fin m → ℝ) (c : Fin m),
      {r : ℝ | Fintype.card N / 2 + 1 ≤ (univ.filter (fun v => d v c ≤ r)).card}
        = {r : ℝ | Fintype.card N < 2 * (univ.filter (fun v => d v c ≤ r)).card} := by
    intro N _ d c; ext r; simp only [Set.mem_ofPred_eq]; omega
  constructor
  · intro h N _ _ rank hr
    obtain ⟨p, h0, h1, h⟩ := h N rank hr
    exact ⟨p, ⟨h0, h1⟩, fun d hd med hmed o => h d hd.1 hd.2.1 hd.2.2 med (fun c => by rw [e]; exact hmed c) o⟩
  · intro h N _ _ rank hr
    obtain ⟨p, ⟨h0, h1⟩, h⟩ := h N rank hr
    exact ⟨p, h0, h1, fun d a b c med hmed o => h d ⟨a, b, c⟩ med (fun c => by rw [← e]; exact hmed c) o⟩

/-- Four candidates: the least median distortion of a randomized voting rule is `29/9`. -/
theorem audit_four : IsLeast {D : ℝ | Rule 4 D} (29 / 9) := by
  simpa only [rule_iff] using OAMD.MedianEven.optimal_four

/-- Six candidates: the least median distortion of a randomized voting rule is `547/157`. -/
theorem audit_six : IsLeast {D : ℝ | Rule 6 D} (547 / 157) := by
  simpa only [rule_iff] using OAMD.MedianEven.optimal_six

/-- Every even number `m ≥ 4` of candidates: no randomized rule is better than
`4 - 3/(m - 1 + 4(2^(m-1)+1)/(5*2^(m-1)+2))`, and some randomized rule is strictly better than `4 - 3/m`. -/
theorem audit_even (m : ℕ) (hm : Even m) (h4 : 4 ≤ m) :
    (∀ D : ℝ, Rule m D → 4 - 3 / ((m : ℝ) - 1 + 4 * (2 ^ (m - 1) + 1) / (5 * 2 ^ (m - 1) + 2)) ≤ D) ∧
      ∃ D : ℝ, D < 4 - 3 / (m : ℝ) ∧ Rule m D := by
  simp only [rule_iff]
  exact OAMD.MedianEven.even_bounds hm h4

/-- For `m ≥ 3` candidates the least median distortion of a randomized rule is `4 - 3/m` exactly when `m` is odd. -/
theorem audit_iff (m : ℕ) (hm : 3 ≤ m) : IsLeast {D : ℝ | Rule m D} (4 - 3 / (m : ℝ)) ↔ Odd m := by
  simpa only [rule_iff] using OAMD.MedianEven.optimal_iff_odd hm

/-- The bound is strictly larger than the known `4 - 3/(m-1)` and strictly below `4 - 3/m`. -/
theorem audit_between (m : ℕ) (hm : Even m) (h4 : 4 ≤ m) :
    4 - 3 / ((m : ℝ) - 1) < 4 - 3 / ((m : ℝ) - 1 + 4 * (2 ^ (m - 1) + 1) / (5 * 2 ^ (m - 1) + 2)) ∧
      4 - 3 / ((m : ℝ) - 1 + 4 * (2 ^ (m - 1) + 1) / (5 * 2 ^ (m - 1) + 2)) < 4 - 3 / (m : ℝ) :=
  OAMD.MedianEven.evenValue_between hm h4

/-- The definition of `Rule` is not vacuous: every assignment of distances has median costs. -/
theorem audit_median (N C : Type) [Fintype N] [Nonempty N] (d : N → C → ℝ) :
    ∃ med : C → ℝ, ∀ c, IsLeast {r : ℝ | Fintype.card N / 2 + 1 ≤ (univ.filter (fun v => d v c ≤ r)).card} (med c) := by
  obtain ⟨med, h⟩ := OAMD.MedianEven.exists_medianCost d
  refine ⟨med, fun c => ?_⟩
  have e : {r : ℝ | Fintype.card N / 2 + 1 ≤ (univ.filter (fun v => d v c ≤ r)).card}
        = {r : ℝ | Fintype.card N < 2 * (univ.filter (fun v => d v c ≤ r)).card} := by
    ext r; simp only [Set.mem_ofPred_eq]; omega
  rw [e]; exact h c

/-- The key lemma of the upper bound, for a tournament `T`: against every probability vector `q` some candidate `a`
that has a path of three arrows to everybody who covers it has expected payoff at least `3/m`. The payoff is `3` for
`a = b`, `1` if `a` beats `b`, `-3` if `b` beats `a` and everybody whom `a` beats, and `-1` otherwise. -/
theorem audit_key (C : Type) [Fintype C] (T : C → C → Prop) (h1 : ∀ a b, a ≠ b → T a b ∨ T b a)
    (h2 : ∀ a b, T a b → ¬ T b a) (hm : 3 ≤ Fintype.card C) (q : C → ℝ) (hq : ∀ b, 0 ≤ q b) (hq1 : ∑ b, q b = 1) :
    ∃ a, (∀ b, T b a → (∀ z, T a z → T b z) → ∃ y z, T a z ∧ T z y ∧ T y b) ∧
      3 / (Fintype.card C : ℝ) ≤ ∑ b, q b * (open Classical in
        if a = b then 3 else if T a b then 1 else if T b a ∧ (∀ z, T a z → T b z) then -3 else -1) := by
  classical
  obtain ⟨a, hr, ha⟩ := OAMD.MedianEven.exists_reply (T := T) ⟨h2, h1⟩ hm hq hq1
  refine ⟨a, fun b hb hz => hr b ⟨hb, hz⟩, ha.trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_))⟩
  unfold OAMD.MedianEven.S OAMD.MedianEven.Cov
  congr

#print axioms audit_four
#print axioms audit_six
#print axioms audit_even
#print axioms audit_iff
#print axioms audit_between
#print axioms audit_median
#print axioms audit_key
