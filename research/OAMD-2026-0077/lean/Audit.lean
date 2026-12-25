import Main
open Finset

/-! The statements below are written out from scratch, without the definitions of this study.

`N` is the set of voters, `C` the set of candidates, and `rank v c` is the position of candidate `c` in the ranking of voter `v`
(smaller is better, no ties). `d v c` is the distance from voter `v` to candidate `c`. The number `med c` is the least `r` such
that more than half of the voters are within distance `r` of `c`. A rule `f` gets the majority relation, "strictly more voters
rank `a` above `b` than `b` above `a`", and nothing else. It returns the probabilities of a lottery. -/

/-- the factor `D` can be guaranteed for the median by a rule that sees only the majority relation -/
def Median (C : Type) [Fintype C] (D : ℝ) : Prop :=
  ∃ f : (C → C → Prop) → C → ℝ, (∀ R, (∀ c, 0 ≤ f R c) ∧ ∑ c, f R c = 1) ∧
    ∀ (N : Type) [Fintype N] [Nonempty N] (rank : N → C → ℕ), (∀ v a b, rank v a = rank v b → a = b) →
      ∀ d : N → C → ℝ,
        ((∀ v c, 0 ≤ d v c) ∧ (∀ v w a b, d v a ≤ d v b + d w b + d w a) ∧ ∀ v a b, rank v a < rank v b → d v a ≤ d v b) →
        ∀ med : C → ℝ,
          (∀ c, Fintype.card N < 2 * (univ.filter (fun v => d v c ≤ med c)).card ∧
            ∀ r, Fintype.card N < 2 * (univ.filter (fun v => d v c ≤ r)).card → med c ≤ r) →
          ∀ o, ∑ c, f (fun a b => (univ.filter (fun v => rank v b < rank v a)).card
            < (univ.filter (fun v => rank v a < rank v b)).card) c * med c ≤ D * med o

/-- the same for the total distance -/
def Total (C : Type) [Fintype C] (D : ℝ) : Prop :=
  ∃ f : (C → C → Prop) → C → ℝ, (∀ R, (∀ c, 0 ≤ f R c) ∧ ∑ c, f R c = 1) ∧
    ∀ (N : Type) [Fintype N] [Nonempty N] (rank : N → C → ℕ), (∀ v a b, rank v a = rank v b → a = b) →
      ∀ d : N → C → ℝ,
        ((∀ v c, 0 ≤ d v c) ∧ (∀ v w a b, d v a ≤ d v b + d w b + d w a) ∧ ∀ v a b, rank v a < rank v b → d v a ≤ d v b) →
        ∀ o, ∑ c, f (fun a b => (univ.filter (fun v => rank v b < rank v a)).card
            < (univ.filter (fun v => rank v a < rank v b)).card) c * ∑ v, d v c ≤ D * ∑ v, d v o

lemma median_eq (C : Type) [Fintype C] (D : ℝ) : Median C D ↔ OAMD.MajorityOnly.MedianAchievable C D :=
  ⟨fun ⟨f, h, H⟩ => ⟨f, h, fun N _ _ rank hr d hd med hmed o => H N rank (fun v _ _ e => hr v e) d hd med hmed o⟩,
    fun ⟨f, h, H⟩ => ⟨f, h, fun N _ _ rank hr d hd med hmed o => H N rank (fun v _ _ e => hr v _ _ e) d hd med hmed o⟩⟩

lemma total_eq (C : Type) [Fintype C] (D : ℝ) : Total C D ↔ OAMD.MajorityOnly.TotalAchievable C D :=
  ⟨fun ⟨f, h, H⟩ => ⟨f, h, fun N _ _ rank hr d hd o => H N rank (fun v _ _ e => hr v e) d hd o⟩,
    fun ⟨f, h, H⟩ => ⟨f, h, fun N _ _ rank hr d hd o => H N rank (fun v _ _ e => hr v _ _ e) d hd o⟩⟩

/-- Theorem 1, first half: the median and the total distance allow the same factors. -/
example (C : Type) [Fintype C] [Nonempty C] (D : ℝ) : Median C D ↔ Total C D := by
  rw [median_eq, total_eq]; exact OAMD.MajorityOnly.median_iff_total C D

/-- Walks as lists of candidates: `path T l a o` means that `a, l` is a directed path that ends in `o`. -/
def path {C : Type} (T : C → C → Prop) : List C → C → C → Prop
  | [], a, o => a = o
  | z :: l, a, o => T a z ∧ path T l z o

lemma path_iff {C : Type} (T : C → C → Prop) (o : C) : ∀ (k : ℕ) (a : C),
    OAMD.MajorityOnly.Walk T k a o ↔ ∃ l : List C, l.length = k ∧ path T l a o
  | 0, a => ⟨fun h => ⟨[], rfl, h⟩, fun ⟨l, h, h'⟩ => by
      rw [List.length_eq_zero_iff] at h; subst h; exact h'⟩
  | k + 1, a => by
      constructor
      · rintro ⟨z, hz, h⟩
        obtain ⟨l, hl, h⟩ := (path_iff T o k z).1 h
        exact ⟨z :: l, by simp [hl], hz, h⟩
      · rintro ⟨_ | ⟨z, l⟩, hl, h⟩
        · simp at hl
        · exact ⟨z, h.1, (path_iff T o k z).2 ⟨l, by simpa using hl, h.2⟩⟩

/-- Theorem 1, second half: the factor `D` can be guaranteed if and only if every tournament `T` has a lottery `p` such that, for
every `o`, there are paths to `o` of lengths `k c` (from every `c` with `p c ≠ 0`) with `∑ p c * (1 + 2 * k c) ≤ D`. -/
example (C : Type) [Fintype C] [Nonempty C] (D : ℝ) :
    Median C D ↔ ∀ T : C → C → Prop, (∀ a b, T a b → ¬ T b a) → (∀ a b, a ≠ b → T a b ∨ T b a) →
      ∃ p : C → ℝ, ((∀ c, 0 ≤ p c) ∧ ∑ c, p c = 1) ∧
        ∀ o, ∃ l : C → List C, (∀ c, p c ≠ 0 → path T (l c) c o) ∧ ∑ c, p c * (1 + 2 * ((l c).length : ℝ)) ≤ D := by
  classical
  rw [median_eq, OAMD.MajorityOnly.median_iff]
  constructor
  · intro H T h1 h2
    obtain ⟨p, hp, h⟩ := H T ⟨h1, h2⟩
    refine ⟨p, hp, fun o => ?_⟩
    have key : ∀ c, ∃ l : List C, p c ≠ 0 → (l.length = OAMD.MajorityOnly.dst T c o ∧ path T l c o) := by
      intro c
      by_cases hc : p c = 0
      · exact ⟨[], fun h => absurd hc h⟩
      · obtain ⟨l, hl⟩ := (path_iff T o _ c).1 (OAMD.MajorityOnly.dst_walk ((h o).1 c hc))
        exact ⟨l, fun _ => hl⟩
    choose l hl using key
    refine ⟨l, fun c hc => (hl c hc).2, le_trans (le_of_eq (sum_congr rfl fun c _ => ?_)) (h o).2⟩
    by_cases hc : p c = 0
    · rw [hc]; simp
    · rw [(hl c hc).1]
  · intro H T hT
    obtain ⟨p, hp, h⟩ := H T hT.asymm hT.total
    refine ⟨p, hp, fun o => ?_⟩
    obtain ⟨l, hl, hs⟩ := h o
    have hw : ∀ c, p c ≠ 0 → OAMD.MajorityOnly.Walk T (l c).length c o := fun c hc =>
      (path_iff T o _ c).2 ⟨l c, rfl, hl c hc⟩
    refine ⟨fun c hc => ⟨_, hw c hc⟩, le_trans (sum_le_sum fun c _ => ?_) hs⟩
    by_cases hc : p c = 0
    · rw [hc]; simp
    · have : (OAMD.MajorityOnly.dst T c o : ℝ) ≤ (l c).length := by exact_mod_cast OAMD.MajorityOnly.dst_le (hw c hc)
      exact mul_le_mul_of_nonneg_left (by linarith) (hp.1 c)

/-- Theorem 2: for `m ≥ 3` candidates `4 - 3/m` can be guaranteed for both costs. -/
example (m : ℕ) (hm : 3 ≤ m) : Median (Fin m) (4 - 3 / (m : ℝ)) ∧ Total (Fin m) (4 - 3 / (m : ℝ)) := by
  have := OAMD.MajorityOnly.achievable (Fin m) (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at this
  rwa [median_eq, total_eq]

/-- Theorem 2: nothing smaller can be guaranteed if and only if `m` is not divisible by four. -/
example (m : ℕ) (hm : 3 ≤ m) :
    ((∀ D : ℝ, Median (Fin m) D → 4 - 3 / (m : ℝ) ≤ D) ↔ ¬ 4 ∣ m) ∧
      ((∀ D : ℝ, Total (Fin m) D → 4 - 3 / (m : ℝ) ≤ D) ↔ ¬ 4 ∣ m) := by
  have h1 := OAMD.MajorityOnly.optimal_iff (Fin m) (by rwa [Fintype.card_fin])
  have h2 := OAMD.MajorityOnly.achievable (Fin m) (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at h1 h2
  constructor
  · rw [← h1.1]
    exact ⟨fun h => ⟨h2.1, fun D hD => h D ((median_eq _ _).2 hD)⟩, fun h D hD => h.2 ((median_eq _ _).1 hD)⟩
  · rw [← h1.2]
    exact ⟨fun h => ⟨h2.2, fun D hD => h D ((total_eq _ _).2 hD)⟩, fun h D hD => h.2 ((total_eq _ _).1 hD)⟩

/-- Theorem 2: for four candidates `29/9` can be guaranteed for both costs, and nothing smaller. -/
example : Median (Fin 4) (29 / 9) ∧ (∀ D : ℝ, Median (Fin 4) D → 29 / 9 ≤ D) ∧
    Total (Fin 4) (29 / 9) ∧ ∀ D : ℝ, Total (Fin 4) D → 29 / 9 ≤ D := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := OAMD.MajorityOnly.optimal_four
  exact ⟨(median_eq _ _).2 h1, fun D hD => h2 ((median_eq _ _).1 hD), (total_eq _ _).2 h3,
    fun D hD => h4 ((total_eq _ _).1 hD)⟩

/-- Median costs exist for every assignment of distances to a nonempty finite set of voters. -/
example (N C : Type) [Fintype N] [Nonempty N] (d : N → C → ℝ) :
    ∃ med : C → ℝ, ∀ c, Fintype.card N < 2 * (univ.filter (fun v => d v c ≤ med c)).card ∧
      ∀ r, Fintype.card N < 2 * (univ.filter (fun v => d v c ≤ r)).card → med c ≤ r :=
  OAMD.MajorityOnly.exists_medianCost d

#print axioms OAMD.MajorityOnly.median_iff
#print axioms OAMD.MajorityOnly.total_iff
#print axioms OAMD.MajorityOnly.optimal_iff
#print axioms OAMD.MajorityOnly.optimal_four
