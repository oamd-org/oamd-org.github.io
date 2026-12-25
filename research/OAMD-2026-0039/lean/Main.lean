import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Randomized median distortion

Voters rank candidates, distances are hidden, and a lottery over the candidates is judged by its expected
median cost. For `m ≥ 3` candidates some lottery is within the factor `4 - 3/m` of every candidate, for
every metric that is consistent with the rankings (`achievable`). For odd `m` this is optimal (`optimal_odd`).
The same lottery has this property for the total distance and for all higher percentiles (`one_lottery`).

Order of the file: covering in tournaments and the payoff `S`; the groups `star`, `pair`, `triple`; the peeling
argument `peel`; the key lemma `exists_reply`; a finite minimax theorem; elections and metrics; the lower bounds.
-/

open Finset

namespace OAMD.MedianDistortion

structure IsTournament {C : Type*} (T : C → C → Prop) : Prop where
  asymm : ∀ a b, T a b → ¬ T b a
  total : ∀ a b, a ≠ b → T a b ∨ T b a

/-- `u` covers `a`: `u` beats `a` and everything that `a` beats. -/
def Cov {C : Type*} (T : C → C → Prop) (u a : C) : Prop := T u a ∧ ∀ z, T a z → T u z

/-- `a` is uncovered. -/
def Unc {C : Type*} (T : C → C → Prop) (a : C) : Prop := ∀ u, ¬ Cov T u a

open Classical in
/-- payoff: `4 -` (cost bound of playing `a` when `b` is optimal). -/
noncomputable def S {C : Type*} (T : C → C → Prop) (a b : C) : ℝ :=
  if a = b then 3 else if T a b then 1 else if Cov T b a then -3 else -1

section comb
variable {C : Type*} {T : C → C → Prop}

lemma IsTournament.irrefl (hT : IsTournament T) (a : C) : ¬ T a a := fun h => hT.asymm a a h h

lemma IsTournament.ne (hT : IsTournament T) {a b : C} (h : T a b) : a ≠ b := by
  rintro rfl; exact hT.irrefl _ h

lemma Cov.trans {u a b : C} (h : Cov T u a) (h' : Cov T a b) : Cov T u b :=
  ⟨h.2 _ h'.1, fun z hz => h.2 _ (h'.2 _ hz)⟩

lemma Cov.irrefl (hT : IsTournament T) (a : C) : ¬ Cov T a a := fun h => hT.irrefl a h.1

lemma exists_unc_cover [Fintype C] (hT : IsTournament T) {a : C} (h : ¬ Unc T a) :
    ∃ u, Unc T u ∧ Cov T u a := by
  classical
  unfold Unc at h
  push Not at h
  obtain ⟨u0, hu0⟩ := h
  obtain ⟨u, hu, hmax⟩ := (univ.filter (fun u => Cov T u a)).exists_max_image
    (fun u => (univ.filter (fun z => T u z)).card) ⟨u0, by simpa using hu0⟩
  have hu : Cov T u a := by simpa using hu
  refine ⟨u, fun w hw => ?_, hu⟩
  have h1 := hmax w (by simpa using hw.trans hu)
  have h2 : (univ.filter (fun z => T u z)).card < (univ.filter (fun z => T w z)).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨u, by simpa using hw.1, by simpa using hT.irrefl u⟩
    · intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      exact hw.2 z hz
  omega

lemma S_self (a : C) : S T a a = 3 := by simp [S]

lemma S_beats (hT : IsTournament T) {a b : C} (h : T a b) : S T a b = 1 := by
  simp [S, h, hT.ne h]

lemma S_ge {a b : C} (h : ¬ Cov T b a) : -1 ≤ S T a b := by
  unfold S; split_ifs <;> norm_num

lemma S_ge3 (a b : C) : -3 ≤ S T a b := by
  unfold S; split_ifs <;> norm_num

lemma S_col (hT : IsTournament T) {u a x : C} (h : Cov T u a) (hxa : x ≠ a) (hxu : x ≠ u) :
    S T x u ≤ S T x a := by
  by_cases h1 : T x u
  · have : T x a := by
      rcases hT.total x a hxa with h2 | h2
      · exact h2
      · exact absurd (h.2 x h2) (hT.asymm _ _ h1)
    rw [S_beats hT h1, S_beats hT this]
  · by_cases h2 : Cov T a x
    · have : S T x u = -3 := by simp [S, hxu, h1, h.trans h2]
      rw [this]; exact S_ge3 _ _
    · refine le_trans ?_ (S_ge h2)
      unfold S; simp only [hxu, h1, ite_false]; split_ifs <;> norm_num

lemma S_anti (hT : IsTournament T) {a b : C} (hab : a ≠ b) (h1 : ¬ Cov T a b) (h2 : ¬ Cov T b a) :
    S T a b + S T b a = 0 := by
  rcases hT.total a b hab with h | h
  · have := hT.asymm _ _ h
    simp [S, hab, hab.symm, h, this, h1]
  · have := hT.asymm _ _ h
    simp [S, hab, hab.symm, h, this, h2]

lemma cross (hT : IsTournament T) {a b x y : C} (hx : x = a ∨ Cov T x a) (hy : y = b ∨ Cov T y b)
    (hxy : x ≠ y) (hbx : b ≠ x) (hay : a ≠ y) (h1 : ¬ Cov T x y) (h2 : ¬ Cov T y x) :
    0 ≤ S T x b + S T y a := by
  have e1 : S T x y ≤ S T x b := by
    rcases hy with rfl | hy
    · exact le_rfl
    · exact S_col hT hy hbx.symm hxy
  have e2 : S T y x ≤ S T y a := by
    rcases hx with rfl | hx
    · exact le_rfl
    · exact S_col hT hx hay.symm hxy.symm
  have := S_anti hT hxy h1 h2
  linarith

/-- admissible target of `b`. -/
def Adm (T : C → C → Prop) (x b : C) : Prop :=
  (x = b ∨ Cov T x b) ∧ (Unc T x ∨ (x = b ∧ ∃ u, Unc T u ∧ Cov T u b ∧ ∀ y, Cov T y b → y = u))


/-- payoff mass of a group -/
def Good (T : C → C → Prop) [DecidableEq C] (q : C → ℝ) (t : ℝ) (W G : Finset C) (τ : C → C) : Prop :=
  G ⊆ W ∧ G.Nonempty ∧ (∀ u ∈ G, ∀ b ∈ W, Cov T u b → b ∈ G) ∧
  (∀ a ∈ G, τ a ∈ G ∧ Adm T (τ a) a ∧ (∀ y ∈ W, y ∉ G → ¬ Cov T y (τ a))) ∧
  ∑ b ∈ G, (6 * t * q b - 3 * t ^ 2) ≤ ∑ a ∈ G, ∑ b ∈ G, q a * q b * S T (τ a) b

lemma star [DecidableEq C] [DecidablePred (Unc T)] [DecidableRel (Cov T)] (hT : IsTournament T)
    {q : C → ℝ} (hq : ∀ b, 0 ≤ q b) (t : ℝ)
    {W : Finset C} {u : C} (hu : Unc T u) (huW : u ∈ W) (hc : (W.filter (Cov T u)).card ≠ 1) :
    Good T q t W (insert u (W.filter (Cov T u))) (fun _ => u) := by
  have hun : u ∉ W.filter (Cov T u) := by
    simp only [mem_filter, not_and]; exact fun _ => Cov.irrefl hT u
  refine ⟨?_, ⟨u, mem_insert_self _ _⟩, ?_, ?_, ?_⟩
  · intro b hb
    rcases mem_insert.1 hb with rfl | hb
    · exact huW
    · exact (mem_filter.1 hb).1
  · intro v hv b hb hvb
    rcases mem_insert.1 hv with rfl | hv
    · exact mem_insert_of_mem (mem_filter.2 ⟨hb, hvb⟩)
    · exact mem_insert_of_mem (mem_filter.2 ⟨hb, (mem_filter.1 hv).2.trans hvb⟩)
  · intro a ha
    refine ⟨mem_insert_self _ _, ⟨?_, Or.inl hu⟩, fun y _ _ => hu y⟩
    rcases mem_insert.1 ha with rfl | ha
    · exact Or.inl rfl
    · exact Or.inr (mem_filter.1 ha).2
  · have h1 : ∀ a ∈ insert u (W.filter (Cov T u)),
        ∑ b ∈ insert u (W.filter (Cov T u)), q a * q b * S T u b
          = q a * (3 * q u + ∑ b ∈ W.filter (Cov T u), q b) := by
      intro a _
      rw [sum_insert hun, S_self, mul_add, mul_sum]
      congr 1
      · ring
      · refine sum_congr rfl fun b hb => ?_
        rw [S_beats hT (mem_filter.1 hb).2.1]; ring
    rw [sum_congr rfl h1, ← sum_mul, sum_insert hun, sum_insert hun, sum_sub_distrib, ← mul_sum,
      sum_const, nsmul_eq_mul]
    have hs : 0 ≤ ∑ b ∈ W.filter (Cov T u), q b := sum_nonneg fun b _ => hq b
    have hqu := hq u
    rcases Nat.lt_or_ge (W.filter (Cov T u)).card 1 with h0 | h0
    · have h0 : W.filter (Cov T u) = ∅ := by
        rw [← card_eq_zero]; omega
      rw [h0]; simp only [sum_empty, card_empty]
      push_cast
      nlinarith [sq_nonneg (q u - t)]
    · have h2 : (2 : ℝ) ≤ ((W.filter (Cov T u)).card : ℝ) := by
        exact_mod_cast (show 2 ≤ _ by omega)
      set s := ∑ b ∈ W.filter (Cov T u), q b
      set c := ((W.filter (Cov T u)).card : ℝ)
      nlinarith [sq_nonneg (q u + s - 3 * t), mul_nonneg hqu hs, mul_nonneg hqu hqu,
        mul_nonneg (sq_nonneg t) (sub_nonneg.2 h2)]

lemma pair [DecidableEq C] (hT : IsTournament T)
    {q : C → ℝ} (hq : ∀ b, 0 ≤ q b) (t : ℝ)
    {W : Finset C} {u a : C} (hu : Unc T u) (huW : u ∈ W) (haW : a ∈ W) (hua : Cov T u a)
    (hC : ∀ b ∈ W, Cov T u b → b = a) (hun : ∀ y, Cov T y a → y = u) :
    ∃ τ, Good T q t W {u, a} τ := by
  have hne : u ≠ a := hT.ne hua.1
  have sub : ({u, a} : Finset C) ⊆ W := by
    intro b hb; simp only [mem_insert, mem_singleton] at hb; rcases hb with rfl | rfl <;> assumption
  have clo : ∀ v ∈ ({u, a} : Finset C), ∀ b ∈ W, Cov T v b → b ∈ ({u, a} : Finset C) := by
    intro v hv b hb hvb
    simp only [mem_insert, mem_singleton] at hv ⊢
    rcases hv with rfl | rfl
    · exact Or.inr (hC b hb hvb)
    · exact Or.inr (hC b hb (hua.trans hvb))
  have e1 : S T u a = 1 := S_beats hT hua.1
  have e2 : S T a u = -3 := by simp [S, hne.symm, hT.asymm _ _ hua.1, hua]
  have hqu := hq u
  have hqa := hq a
  by_cases h : q a ≤ 3 * q u
  · refine ⟨fun _ => u, sub, ⟨u, by simp⟩, clo, ?_, ?_⟩
    · intro b hb
      refine ⟨by simp, ⟨?_, Or.inl hu⟩, fun y _ _ => hu y⟩
      simp only [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr hua
    · simp only [sum_pair hne, S_self, e1]
      nlinarith [sq_nonneg (q u + q a - 2 * t), mul_nonneg hqu hqa, mul_nonneg hqu hqu,
        mul_nonneg (add_nonneg hqu hqa) (sub_nonneg.2 h)]
  · refine ⟨fun b => b, sub, ⟨u, by simp⟩, clo, ?_, ?_⟩
    · intro b hb
      simp only [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact ⟨by simp, ⟨Or.inl rfl, Or.inl hu⟩, fun y _ _ => hu y⟩
      · refine ⟨by simp, ⟨Or.inl rfl, Or.inr ⟨rfl, u, hu, hua, hun⟩⟩, fun y _ hy hyb => hy ?_⟩
        rw [hun y hyb]; simp
    · simp only [sum_pair hne, S_self, e1, e2]
      nlinarith [sq_nonneg (q u + q a - 2 * t),
        mul_nonneg (show 0 ≤ q a - 3 * q u by linarith) (show 0 ≤ 3 * q a - q u by linarith)]

lemma triple [DecidableEq C] (hT : IsTournament T)
    {q : C → ℝ} (hq : ∀ b, 0 ≤ q b) (t : ℝ)
    {W : Finset C} {u y a : C} (hu : Unc T u) (hy : Unc T y) (huW : u ∈ W) (hyW : y ∈ W)
    (haW : a ∈ W) (hua : Cov T u a) (hya : Cov T y a) (huy : T u y)
    (hC : ∀ b ∈ W, Cov T u b → b = a) (hC' : ∀ b ∈ W, Cov T y b → b = a) :
    ∃ τ, Good T q t W {u, y, a} τ := by
  have n1 : u ≠ a := hT.ne hua.1
  have n2 : y ≠ a := hT.ne hya.1
  have n3 : u ≠ y := hT.ne huy
  have e1 : S T u a = 1 := S_beats hT hua.1
  have e2 : S T y a = 1 := S_beats hT hya.1
  have e3 : S T u y = 1 := S_beats hT huy
  have e4 : S T y u = -1 := by simp [S, n3.symm, hT.asymm _ _ huy, hy u]
  have hqu := hq u
  have hqa := hq a
  have hqy := hq y
  refine ⟨fun b => if b = y then y else u, ?_, ⟨u, by simp⟩, ?_, ?_, ?_⟩
  · intro b hb; simp only [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> assumption
  · intro v hv b hb hvb
    simp only [mem_insert, mem_singleton] at hv ⊢
    rcases hv with rfl | rfl | rfl
    · exact Or.inr (Or.inr (hC b hb hvb))
    · exact Or.inr (Or.inr (hC' b hb hvb))
    · exact Or.inr (Or.inr (hC b hb (hua.trans hvb)))
  · intro b hb
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · simp only [n3, ite_false]
      exact ⟨by simp, ⟨Or.inl rfl, Or.inl hu⟩, fun y _ _ => hu y⟩
    · simp only [ite_true]
      exact ⟨by simp, ⟨Or.inl rfl, Or.inl hy⟩, fun z _ _ => hy z⟩
    · simp only [n2.symm, ite_false]
      exact ⟨by simp, ⟨Or.inr hua, Or.inl hu⟩, fun y _ _ => hu y⟩
  · have m1 : u ∉ ({y, a} : Finset C) := by simp [n1, n3]
    simp only [sum_insert m1, sum_pair n2, n3, n2.symm, ite_false, ite_true, S_self, e1, e2, e3, e4]
    nlinarith [sq_nonneg (q u + q y + q a - 3 * t), mul_nonneg hqu hqa, mul_nonneg hqu hqy,
      mul_nonneg hqa hqy, sq_nonneg (q u - q y), sq_nonneg (q u), sq_nonneg (q y)]

lemma exists_group [Fintype C] [DecidableEq C] (hT : IsTournament T)
    {q : C → ℝ} (hq : ∀ b, 0 ≤ q b) (t : ℝ) {W : Finset C} (hne : W.Nonempty)
    (hW : ∀ b ∈ W, ∀ u, Cov T u b → u ∈ W) :
    ∃ G τ, Good T q t W G τ := by
  classical
  obtain ⟨u, huW, hu⟩ : ∃ u ∈ W, Unc T u := by
    obtain ⟨b, hb⟩ := hne
    by_cases hbU : Unc T b
    · exact ⟨b, hb, hbU⟩
    · obtain ⟨u, hu, hub⟩ := exists_unc_cover hT hbU
      exact ⟨u, hW b hb u hub, hu⟩
  by_cases hc : (W.filter (Cov T u)).card = 1
  swap
  · exact ⟨_, _, star hT hq t hu huW hc⟩
  obtain ⟨a, ha⟩ := card_eq_one.1 hc
  have haC : a ∈ W.filter (Cov T u) := by rw [ha]; simp
  obtain ⟨haW, hua⟩ := mem_filter.1 haC
  have hC : ∀ b ∈ W, Cov T u b → b = a := fun b hb hub => by
    have : b ∈ W.filter (Cov T u) := mem_filter.2 ⟨hb, hub⟩
    rw [ha] at this; simpa using this
  by_cases hy : ∃ y, Unc T y ∧ Cov T y a ∧ y ≠ u
  · obtain ⟨y, hyU, hya, hyu⟩ := hy
    have hyW := hW a haW y hya
    by_cases hc' : (W.filter (Cov T y)).card = 1
    swap
    · exact ⟨_, _, star hT hq t hyU hyW hc'⟩
    obtain ⟨a', ha'⟩ := card_eq_one.1 hc'
    have haC' : a ∈ W.filter (Cov T y) := mem_filter.2 ⟨haW, hya⟩
    rw [ha'] at haC'
    have haa : a = a' := by simpa using haC'
    subst haa
    have hC' : ∀ b ∈ W, Cov T y b → b = a := fun b hb hub => by
      have : b ∈ W.filter (Cov T y) := mem_filter.2 ⟨hb, hub⟩
      rw [ha'] at this; simpa using this
    rcases hT.total u y hyu.symm with h | h
    · obtain ⟨τ, hτ⟩ := triple hT hq t hu hyU huW hyW haW hua hya h hC hC'
      exact ⟨_, τ, hτ⟩
    · obtain ⟨τ, hτ⟩ := triple hT hq t hyU hu hyW huW haW hya hua h hC' hC
      exact ⟨_, τ, hτ⟩
  · push Not at hy
    have hun : ∀ y, Cov T y a → y = u := by
      intro y hya
      by_cases hyU : Unc T y
      · exact hy y hyU hya
      · obtain ⟨z, hz, hzy⟩ := exists_unc_cover hT hyU
        have hzu := hy z hz (hzy.trans hya)
        subst hzu
        exact absurd (hC y (hW a haW y hya) hzy) (hT.ne hya.1)
    obtain ⟨τ, hτ⟩ := pair hT hq t hu huW haW hua hC hun
    exact ⟨_, τ, hτ⟩

lemma peel [Fintype C] [DecidableEq C] (hT : IsTournament T)
    {q : C → ℝ} (hq : ∀ b, 0 ≤ q b) (t : ℝ) (n : ℕ) : ∀ W : Finset C, W.card ≤ n →
    (∀ b ∈ W, ∀ u, Cov T u b → u ∈ W) →
    ∃ τ : C → C, (∀ b ∈ W, τ b ∈ W ∧ Adm T (τ b) b) ∧
      ∑ b ∈ W, (6 * t * q b - 3 * t ^ 2) ≤ ∑ a ∈ W, ∑ b ∈ W, q a * q b * S T (τ a) b := by
  classical
  induction n with
  | zero =>
    intro W hc _
    have : W = ∅ := by rw [← card_eq_zero]; omega
    subst this
    exact ⟨id, by simp, by simp⟩
  | succ n ih =>
    intro W hc hW
    rcases W.eq_empty_or_nonempty with rfl | hne
    · exact ⟨id, by simp, by simp⟩
    obtain ⟨G, σ, hGW, hGne, hclo, hG, hsum⟩ := exists_group hT hq t hne hW
    obtain ⟨τ, hτ, hsum'⟩ := ih (W \ G) (by
        have h1 := card_sdiff_add_card_eq_card hGW
        have h2 := hGne.card_pos
        omega) (by
        intro b hb u hub
        obtain ⟨hbW, hbG⟩ := mem_sdiff.1 hb
        exact mem_sdiff.2 ⟨hW b hbW u hub, fun h => hbG (hclo u h b hbW hub)⟩)
    refine ⟨fun b => if b ∈ G then σ b else τ b, ?_, ?_⟩
    · intro b hb
      by_cases hbG : b ∈ G
      · simp only [hbG, ite_true]
        exact ⟨hGW (hG b hbG).1, (hG b hbG).2.1⟩
      · simp only [hbG, ite_false]
        have := hτ b (mem_sdiff.2 ⟨hb, hbG⟩)
        exact ⟨(mem_sdiff.1 this.1).1, this.2⟩
    · have split : ∀ f : C → ℝ, ∑ b ∈ W, f b = ∑ b ∈ G, f b + ∑ b ∈ W \ G, f b := by
        intro f; rw [add_comm]; exact (sum_sdiff hGW).symm
      have e1 : ∑ a ∈ G, ∑ b ∈ W, q a * q b * S T (if a ∈ G then σ a else τ a) b
          = ∑ a ∈ G, ∑ b ∈ G, q a * q b * S T (σ a) b
            + ∑ a ∈ G, ∑ b ∈ W \ G, q a * q b * S T (σ a) b := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun a ha => ?_
        simp only [ha, ite_true]; exact split _
      have e2 : ∑ a ∈ W \ G, ∑ b ∈ W, q a * q b * S T (if a ∈ G then σ a else τ a) b
          = ∑ a ∈ W \ G, ∑ b ∈ G, q a * q b * S T (τ a) b
            + ∑ a ∈ W \ G, ∑ b ∈ W \ G, q a * q b * S T (τ a) b := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun a ha => ?_
        simp only [(mem_sdiff.1 ha).2, ite_false]; exact split _
      have e3 : 0 ≤ ∑ a ∈ G, ∑ b ∈ W \ G, q a * q b * S T (σ a) b
          + ∑ a ∈ W \ G, ∑ b ∈ G, q a * q b * S T (τ a) b := by
        rw [sum_comm (s := W \ G), ← sum_add_distrib]
        refine sum_nonneg fun a ha => ?_
        rw [← sum_add_distrib]
        refine sum_nonneg fun b hb => ?_
        obtain ⟨hbW, hbG⟩ := mem_sdiff.1 hb
        obtain ⟨hσG, hσA, hσc⟩ := hG a ha
        obtain ⟨hτW, hτA⟩ := hτ b hb
        obtain ⟨hτW, hτG⟩ := mem_sdiff.1 hτW
        have hcr : 0 ≤ S T (σ a) b + S T (τ b) a := by
          refine cross hT hσA.1 hτA.1 (fun h => hτG (h ▸ hσG)) (fun h => hbG (h ▸ hσG))
            (fun h => hτG (h ▸ ha)) ?_ (hσc _ hτW hτG)
          intro hcov
          rcases hτA.2 with h | ⟨h, _⟩
          · exact h _ hcov
          · rw [h] at hcov
            exact hbG (hclo _ hσG b hbW hcov)
        have := mul_nonneg (mul_nonneg (hq a) (hq b)) hcr
        nlinarith [this]
      rw [split (fun a => ∑ b ∈ W, q a * q b * S T (if a ∈ G then σ a else τ a) b), e1, e2,
        split (fun b => 6 * t * q b - 3 * t ^ 2)]
      linarith

/-- `a` reaches every candidate that covers it by a path of length three. -/
def Reach (T : C → C → Prop) (a : C) : Prop := ∀ b, Cov T b a → ∃ y z, T a z ∧ T z y ∧ T y b

/-- For every mixed strategy `q` there is a reply `a` with payoff at least `3 / m`. -/
lemma exists_reply [Fintype C] (hT : IsTournament T) (hm : 3 ≤ Fintype.card C)
    {q : C → ℝ} (hq : ∀ b, 0 ≤ q b) (hq1 : ∑ b, q b = 1) :
    ∃ a, Reach T a ∧ 3 / (Fintype.card C : ℝ) ≤ ∑ b, q b * S T a b := by
  classical
  have hm' : (3 : ℝ) ≤ Fintype.card C := by exact_mod_cast hm
  by_cases hw : ∃ w, ∀ b, b ≠ w → T w b
  · obtain ⟨w, hw⟩ := hw
    refine ⟨w, fun b hb => absurd hb.1 (hT.asymm _ _ (hw b (hT.ne hb.1))), ?_⟩
    have h1 : 3 / (Fintype.card C : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hm'
    refine h1.trans ?_
    rw [← hq1]
    refine sum_le_sum fun b _ => ?_
    have : 1 ≤ S T w b := by
      by_cases h : b = w
      · rw [h, S_self]; norm_num
      · rw [S_beats hT (hw b h)]
    nlinarith [hq b]
  · push Not at hw
    obtain ⟨τ, hτ, hsum⟩ := peel hT hq (1 / (Fintype.card C : ℝ)) _ univ le_rfl
      (fun _ _ _ _ => mem_univ _)
    rw [sum_sub_distrib, ← mul_sum, hq1, sum_const, card_univ, nsmul_eq_mul] at hsum
    have e : 6 * (1 / (Fintype.card C : ℝ)) * 1 - (Fintype.card C : ℝ) * (3 * (1 / (Fintype.card C : ℝ)) ^ 2)
        = 3 / (Fintype.card C : ℝ) := by
      have : (Fintype.card C : ℝ) ≠ 0 := by linarith
      field_simp; ring
    rw [e] at hsum
    have : ∃ c, 3 / (Fintype.card C : ℝ) ≤ ∑ b, q b * S T (τ c) b := by
      by_contra hcon
      push Not at hcon
      obtain ⟨c0, -, hc0⟩ : ∃ c ∈ (univ : Finset C), 0 < q c := by
        by_contra h
        push Not at h
        have := sum_nonpos h
        linarith
      have : ∑ a, ∑ b, q a * q b * S T (τ a) b < ∑ a, q a * (3 / (Fintype.card C : ℝ)) := by
        refine sum_lt_sum (fun a _ => ?_) ⟨c0, mem_univ _, ?_⟩
        · simp only [mul_assoc, ← mul_sum]
          exact mul_le_mul_of_nonneg_left (hcon a).le (hq a)
        · simp only [mul_assoc, ← mul_sum]
          exact mul_lt_mul_of_pos_left (hcon c0) hc0
      rw [← sum_mul, hq1, one_mul] at this
      linarith
    obtain ⟨c, hc⟩ := this
    refine ⟨τ c, ?_, hc⟩
    intro b hb
    rcases (hτ c (mem_univ _)).2.2 with h | ⟨h, u, hu, huc, hun⟩
    · exact absurd hb (h b)
    · rw [h] at hb ⊢
      obtain rfl := hun b hb
      obtain ⟨y, hyb, hby⟩ := hw b
      have hyb' : T y b := (hT.total y b hyb).resolve_right hby
      have hyc : y ≠ c := by rintro rfl; exact hT.asymm _ _ hyb' huc.1
      have hcy : ¬ Cov T y c := fun h => hyb (hun y h)
      have : T y c := (hT.total y c hyc).resolve_right fun h => hby (huc.2 y h)
      have : ∃ z, T c z ∧ ¬ T y z := by
        by_contra hcon
        push Not at hcon
        exact hcy ⟨this, hcon⟩
      obtain ⟨z, hcz, hyz⟩ := this
      have hzy : z ≠ y := by rintro rfl; exact hT.asymm _ _ hcz this
      exact ⟨y, z, hcz, (hT.total z y hzy).resolve_right hyz, hyb'⟩

end comb

/-- finite minimax theorem, in the form that is needed -/
lemma minimax {C : Type*} [Fintype C] [Nonempty C] (A : Set C) (M : C → C → ℝ)
    (h : ∀ q : C → ℝ, (∀ b, 0 ≤ q b) → ∑ b, q b = 1 → ∃ a ∈ A, 0 ≤ ∑ b, q b * M a b) :
    ∃ p : C → ℝ, (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 ∧ (∀ a, a ∉ A → p a = 0) ∧
      ∀ b, 0 ≤ ∑ a, p a * M a b := by
  classical
  let P : Set (C → ℝ) := stdSimplex ℝ C ∩ {p | ∀ a, a ∉ A → p a = 0}
  have hPc : IsCompact P := by
    refine (isCompact_stdSimplex ℝ C).inter_right ?_
    have : {p : C → ℝ | ∀ a, a ∉ A → p a = 0} = ⋂ a, ⋂ (_ : a ∉ A), {p : C → ℝ | p a = 0} := by
      ext p; simp
    rw [this]
    exact isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply a) continuous_const
  have hPv : Convex ℝ P := by
    refine (convex_stdSimplex ℝ C).inter ?_
    intro x hx y hy a b _ _ _ c hc
    simp [hx c hc, hy c hc]
  let L : (C → ℝ) →ₗ[ℝ] (C → ℝ) :=
    { toFun := fun p b => ∑ a, p a * M a b
      map_add' := by intro x y; ext b; simp [add_mul, sum_add_distrib]
      map_smul' := by intro r x; ext b; simp [mul_sum, mul_assoc] }
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  let N : Set (C → ℝ) := {x | ∀ b, 0 ≤ x b}
  have hNc : IsClosed N := by
    have : N = ⋂ b, {x : C → ℝ | 0 ≤ x b} := by ext x; simp [N]
    rw [this]
    exact isClosed_iInter fun b => isClosed_le continuous_const (continuous_apply b)
  have hNv : Convex ℝ N := by
    intro x hx y hy a b ha hb _ c
    have := mul_nonneg ha (hx c)
    have := mul_nonneg hb (hy c)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  by_contra hcon
  have hdis : Disjoint (L '' P) N := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨⟨hp0, hp1⟩, hpA⟩, rfl⟩ hN
    exact hcon ⟨p, hp0, hp1, hpA, hN⟩
  obtain ⟨f, u, v, hfu, huv, hfv⟩ := geometric_hahn_banach_compact_closed
    (hPv.linear_image L) (hPc.image hLc) hNv hNc hdis
  have hf : ∀ x : C → ℝ, f x = ∑ b, x b * f (Pi.single b 1) := by
    intro x
    conv_lhs => rw [pi_eq_sum_univ' x]
    rw [map_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [map_smul, smul_eq_mul]
  have hv0 : v < 0 := by simpa using hfv 0 (fun b => le_rfl)
  have hfb : ∀ b, 0 ≤ f (Pi.single b 1) := by
    intro b
    by_contra hneg
    push Not at hneg
    have h1 := hfv ((v / f (Pi.single b 1)) • Pi.single b (1 : ℝ)) (by
      intro c
      have : 0 ≤ v / f (Pi.single b 1) := div_nonneg_of_nonpos hv0.le hneg.le
      by_cases hc : c = b
      · subst hc; simpa using this
      · simp [hc])
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at h1
    exact lt_irrefl _ h1
  have hA : ∀ a ∈ A, ∑ b, M a b * f (Pi.single b 1) < 0 := by
    intro a ha
    have h1 := hfu (L (Pi.single a 1)) ⟨_, ⟨single_mem_stdSimplex ℝ a, by
      intro c hc
      have : c ≠ a := by rintro rfl; exact hc ha
      simp [this]⟩, rfl⟩
    rw [hf] at h1
    have h2 : ∀ b, L (Pi.single a 1) b = M a b := by
      intro b
      change ∑ c, (Pi.single a 1 : C → ℝ) c * M c b = M a b
      rw [sum_eq_single a]
      · simp
      · intro c _ hc; simp [hc]
      · simp
    simp only [h2] at h1
    linarith
  have hs0 : 0 ≤ ∑ b, f (Pi.single b 1) := sum_nonneg fun b _ => hfb b
  rcases hs0.eq_or_lt with hs | hs
  · have hz : ∀ b, f (Pi.single b 1) = 0 := fun b =>
      (sum_eq_zero_iff_of_nonneg (fun b _ => hfb b)).1 hs.symm b (mem_univ b)
    obtain ⟨c⟩ := ‹Nonempty C›
    obtain ⟨a, ha, _⟩ := h (Pi.single c 1) (fun b => (single_mem_stdSimplex ℝ c).1 b)
        (single_mem_stdSimplex ℝ c).2
    have := hA a ha
    simp [hz] at this
  · obtain ⟨a, ha, h1⟩ := h (fun b => f (Pi.single b 1) / ∑ c, f (Pi.single c 1))
      (fun b => div_nonneg (hfb b) hs.le) (by rw [← sum_div, div_self hs.ne'])
    have h2 := hA a ha
    have h3 : ∑ b, f (Pi.single b 1) / (∑ c, f (Pi.single c 1)) * M a b
        = (∑ b, M a b * f (Pi.single b 1)) / ∑ c, f (Pi.single c 1) := by
      rw [sum_div]; exact sum_congr rfl fun b _ => by ring
    rw [h3] at h1
    exact absurd h1 (not_le.2 (div_neg_of_neg_of_pos h2 hs))

section metric
variable {N C : Type*} [Fintype N] [Fintype C]

/-- `T a b` implies that at least half of the voters prefer `a` to `b`. -/
lemma exists_tournament (rank : N → C → ℕ) (hr : ∀ v, Function.Injective (rank v)) :
    ∃ T : C → C → Prop, IsTournament T ∧
      ∀ a b, T a b → Fintype.card N ≤ 2 * (univ.filter (fun v => rank v a < rank v b)).card := by
  classical
  let e := Fintype.equivFin C
  let w : C → C → ℕ := fun a b => (univ.filter (fun v => rank v a < rank v b)).card
  have hw : ∀ a b, a ≠ b → w a b + w b a = Fintype.card N := by
    intro a b hab
    have h1 : univ.filter (fun v => rank v b < rank v a)
        = univ.filter (fun v => ¬ rank v a < rank v b) := by
      ext v
      have : rank v a ≠ rank v b := fun h => hab (hr v h)
      simp only [mem_filter, mem_univ, true_and]; omega
    change (univ.filter _).card + (univ.filter _).card = _
    rw [h1, card_filter_add_card_filter_not, card_univ]
  refine ⟨fun a b => a ≠ b ∧ (w b a < w a b ∨ (w b a = w a b ∧ e a < e b)), ⟨?_, ?_⟩, ?_⟩
  · rintro a b ⟨-, h⟩ ⟨-, h'⟩
    rcases h with h | ⟨h, h2⟩ <;> rcases h' with h' | ⟨h', h2'⟩
    · omega
    · omega
    · omega
    · exact lt_asymm h2 h2'
  · intro a b hab
    have h1 : e a ≠ e b := fun h => hab (e.injective h)
    rcases lt_trichotomy (w a b) (w b a) with h | h | h
    · exact Or.inr ⟨hab.symm, Or.inl h⟩
    · rcases lt_or_gt_of_ne h1 with h2 | h2
      · exact Or.inl ⟨hab, Or.inr ⟨h.symm, h2⟩⟩
      · exact Or.inr ⟨hab.symm, Or.inr ⟨h, h2⟩⟩
    · exact Or.inl ⟨hab, Or.inl h⟩
  · rintro a b ⟨hab, h⟩
    have h1 := hw a b hab
    change _ ≤ 2 * w a b
    rcases h with h | ⟨h, _⟩ <;> omega

omit [Fintype C] in
lemma step {rank : N → C → ℕ} {T : C → C → Prop}
    (hT : ∀ a b, T a b → Fintype.card N ≤ 2 * (univ.filter (fun v => rank v a < rank v b)).card)
    {d : N → C → ℝ} (hd : ∀ v w a b, d v a ≤ d v b + d w b + d w a)
    (hc : ∀ v a b, rank v a < rank v b → d v a ≤ d v b) {o a b : C} {r k : ℝ}
    (ho : Fintype.card N < 2 * (univ.filter (fun v => d v o ≤ r)).card) (hab : T a b)
    (hb : ∀ v, d v o ≤ r → d v b ≤ k * r) : ∀ v, d v o ≤ r → d v a ≤ (k + 2) * r := by
  classical
  obtain ⟨w, hw1, hw2⟩ : ∃ w, d w o ≤ r ∧ rank w a < rank w b := by
    by_contra hcon
    push Not at hcon
    have hdis : Disjoint (univ.filter (fun v => d v o ≤ r))
        (univ.filter (fun v => rank v a < rank v b)) := by
      rw [disjoint_filter]
      intro v _ h1 h2
      exact absurd h2 (not_lt.2 (hcon v h1))
    have h1 := card_le_univ ((univ.filter (fun v => d v o ≤ r)) ∪
      (univ.filter (fun v => rank v a < rank v b)))
    rw [card_union_of_disjoint hdis] at h1
    have h2 := hT a b hab
    omega
  intro v hv
  have h1 := hd v w a o
  have h2 := hc w a b hw2
  have h3 := hb w hw1
  linarith

/-- One more arrow adds at most twice the total distance of `o` (Frank and Lederer). -/
lemma step_sum {rank : N → C → ℕ} {T : C → C → Prop}
    (hT : ∀ a b, T a b → Fintype.card N ≤ 2 * (univ.filter (fun v => rank v a < rank v b)).card)
    {d : N → C → ℝ} (hd0 : ∀ v c, 0 ≤ d v c) (hd : ∀ v w a b, d v a ≤ d v b + d w b + d w a)
    (hc : ∀ v a b, rank v a < rank v b → d v a ≤ d v b) (o : C) {a b : C} (hab : T a b) :
    ∑ v, d v a ≤ ∑ v, d v b + 2 * ∑ v, d v o := by
  classical
  set A := univ.filter (fun v => rank v a < rank v b) with hA
  have hcard := hT a b hab
  rw [← hA] at hcard
  have hsplit : A.card + (univ.filter (fun v => ¬ rank v a < rank v b)).card = Fintype.card N := by
    rw [hA, card_filter_add_card_filter_not, card_univ]
  set B := univ.filter (fun v => ¬ rank v a < rank v b) with hB
  have hsum : ∀ f : N → ℝ, ∑ v, f v = ∑ v ∈ A, f v + ∑ v ∈ B, f v := by
    intro f; rw [hA, hB, sum_filter_add_sum_filter_not]
  have h1 : ∑ v ∈ A, d v a ≤ ∑ v ∈ A, d v b :=
    sum_le_sum fun v hv => hc v a b (mem_filter.1 hv).2
  by_cases hne : A.Nonempty
  · obtain ⟨w, hw, hmin⟩ := A.exists_min_image (fun v => d v o) hne
    have h2 : ∑ v ∈ B, d v a ≤ ∑ v ∈ B, (d v b + 2 * d v o + 2 * d w o) := by
      refine sum_le_sum fun v _ => ?_
      have e1 := hd v w a o
      have e2 := hd w v b o
      have e3 := hc w a b (mem_filter.1 hw).2
      linarith
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h2
    have h3 : (A.card : ℝ) * d w o ≤ ∑ v ∈ A, d v o := by
      have := card_nsmul_le_sum A (fun v => d v o) (d w o) hmin
      rwa [nsmul_eq_mul] at this
    have h4 : (B.card : ℝ) ≤ A.card := by exact_mod_cast (by omega : B.card ≤ A.card)
    have h5 := mul_le_mul_of_nonneg_right h4 (hd0 w o)
    rw [hsum (fun v => d v a), hsum (fun v => d v b), hsum (fun v => d v o)]
    linarith
  · rw [not_nonempty_iff_eq_empty] at hne
    have hB0 : B = ∅ := by
      rw [← card_eq_zero]; rw [hne, card_empty] at hsplit hcard; omega
    rw [hsum (fun v => d v a), hsum (fun v => d v b), hsum (fun v => d v o), hne, hB0]
    simp

/-- **One lottery for all these costs.** For every election with `m ≥ 3` candidates there is one lottery such that,
for every consistent metric, the expected cost is at most `4 - 3/m` times the cost of every candidate, both for the
`t`-th smallest distance with any `t > n/2` and for the total distance. -/
theorem one_lottery (hm : 3 ≤ Fintype.card C)
    (rank : N → C → ℕ) (hr : ∀ v, Function.Injective (rank v)) :
    ∃ p : C → ℝ, (∀ c, 0 ≤ p c) ∧ ∑ c, p c = 1 ∧
      ∀ d : N → C → ℝ, (∀ v c, 0 ≤ d v c) → (∀ v w a b, d v a ≤ d v b + d w b + d w a) →
        (∀ v a b, rank v a < rank v b → d v a ≤ d v b) →
        (∀ t : ℕ, Fintype.card N < 2 * t → ∀ cost : C → ℝ,
          (∀ c, IsLeast {r : ℝ | t ≤ (univ.filter (fun v => d v c ≤ r)).card} (cost c)) →
          ∀ o, ∑ c, p c * cost c ≤ (4 - 3 / (Fintype.card C : ℝ)) * cost o) ∧
        ∀ o, ∑ c, p c * ∑ v, d v c ≤ (4 - 3 / (Fintype.card C : ℝ)) * ∑ v, d v o := by
  classical
  have : Nonempty C := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨T, hT, hTw⟩ := exists_tournament rank hr
  obtain ⟨p, hp0, hp1, hpA, hp⟩ := minimax {a | Reach T a}
    (fun a b => S T a b - 3 / (Fintype.card C : ℝ)) (by
      intro q hq hq1
      obtain ⟨a, ha, h⟩ := exists_reply hT hm hq hq1
      refine ⟨a, ha, ?_⟩
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hq1]
      linarith)
  -- a cost function that grows by at most `2 * f o` along each arrow, up to three arrows from `o`
  have main : ∀ (f : C → ℝ) (o : C), 0 ≤ f o → (∀ a, T a o → f a ≤ 3 * f o) →
      (∀ a b, T a b → T b o → f a ≤ 5 * f o) → (∀ a b c, T a b → T b c → T c o → f a ≤ 7 * f o) →
      ∑ c, p c * f c ≤ (4 - 3 / (Fintype.card C : ℝ)) * f o := by
    intro f o hf0 f1 f2 f3
    have hcost : ∀ a, Reach T a → f a ≤ (4 - S T a o) * f o := by
      intro a ha
      by_cases hao : a = o
      · subst hao; rw [S_self]; linarith
      by_cases h2 : T a o
      · rw [S_beats hT h2]
        have := f1 a h2
        linarith
      by_cases h3 : Cov T o a
      · obtain ⟨y, z, haz, hzy, hyo⟩ := ha o h3
        have e : S T a o = -3 := by simp [S, hao, h2, h3]
        have := f3 a z y haz hzy hyo
        rw [e]; linarith
      · have e : S T a o = -1 := by simp [S, hao, h2, h3]
        have hoa : T o a := (hT.total a o hao).resolve_left h2
        have : ∃ z, T a z ∧ ¬ T o z := by
          by_contra hcon
          push Not at hcon
          exact h3 ⟨hoa, hcon⟩
        obtain ⟨z, haz, hoz⟩ := this
        have hzo : z ≠ o := by rintro rfl; exact h2 haz
        have hzo' : T z o := (hT.total z o hzo).resolve_right hoz
        have := f2 a z haz hzo'
        rw [e]; linarith
    have hsum : ∑ a, p a * f a ≤ ∑ a, p a * ((4 - S T a o) * f o) := by
      refine sum_le_sum fun a _ => ?_
      by_cases ha : Reach T a
      · exact mul_le_mul_of_nonneg_left (hcost a ha) (hp0 a)
      · rw [hpA a ha]; simp
    refine hsum.trans ?_
    have e1 : ∑ a, p a * ((4 - S T a o) * f o) = (4 - ∑ a, p a * S T a o) * f o := by
      have : ∀ a, p a * ((4 - S T a o) * f o) = (4 * p a - p a * S T a o) * f o := by
        intro a; ring
      simp only [this, ← sum_mul, sum_sub_distrib, ← mul_sum, hp1, mul_one]
    rw [e1]
    have h4 := hp o
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp1] at h4
    exact mul_le_mul_of_nonneg_right (by linarith) hf0
  refine ⟨p, hp0, hp1, fun d hd0 hd hc => ⟨fun t ht cost hcost o => ?_, fun o => ?_⟩⟩
  · have ho' := (hcost o).1
    simp only [Set.mem_ofPred_eq] at ho'
    have ho : Fintype.card N < 2 * (univ.filter (fun v => d v o ≤ cost o)).card := by omega
    have hr0 : 0 ≤ cost o := by
      have : (univ.filter (fun v => d v o ≤ cost o)).Nonempty := by
        rw [← card_pos]; omega
      obtain ⟨v, hv⟩ := this
      exact (hd0 v o).trans (mem_filter.1 hv).2
    have key : ∀ a (k : ℝ), (∀ v, d v o ≤ cost o → d v a ≤ k * cost o) → cost a ≤ k * cost o := by
      intro a k h
      refine (hcost a).2 ?_
      simp only [Set.mem_ofPred_eq]
      refine ho'.trans (card_le_card ?_)
      intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      exact h v hv
    have h1 : ∀ v, d v o ≤ cost o → d v o ≤ 1 * cost o := fun v hv => by linarith
    have s1 : ∀ a, T a o → ∀ v, d v o ≤ cost o → d v a ≤ (1 + 2) * cost o :=
      fun a h => step hTw hd hc ho h h1
    have s2 : ∀ a b, T a b → T b o → ∀ v, d v o ≤ cost o → d v a ≤ (1 + 2 + 2) * cost o :=
      fun a b h h' => step hTw hd hc ho h (s1 b h')
    refine main cost o hr0 (fun a h => ?_) (fun a b h h' => ?_) (fun a b c h h' h'' => ?_)
    · have := key a _ (s1 a h); linarith
    · have := key a _ (s2 a b h h'); linarith
    · have := key a _ (step hTw hd hc ho h (s2 b c h' h'')); linarith
  · have hs : ∀ a b, T a b → ∑ v, d v a ≤ ∑ v, d v b + 2 * ∑ v, d v o :=
      fun a b h => step_sum hTw hd0 hd hc o h
    refine main (fun c => ∑ v, d v c) o (sum_nonneg fun v _ => hd0 v o) (fun a h => ?_)
      (fun a b h h' => ?_) (fun a b c h h' h'' => ?_)
    · have := hs a o h; linarith
    · have := hs a b h; have := hs b o h'; linarith
    · have := hs a b h; have := hs b c h'; have := hs c o h''; linarith

/-- **Upper bound.** For every election with `m ≥ 3` candidates there is one lottery whose expected
median cost is at most `4 - 3/m` times the median cost of every candidate, for every consistent metric. -/
theorem median_distortion_le (hm : 3 ≤ Fintype.card C)
    (rank : N → C → ℕ) (hr : ∀ v, Function.Injective (rank v)) :
    ∃ p : C → ℝ, (∀ c, 0 ≤ p c) ∧ ∑ c, p c = 1 ∧
      ∀ d : N → C → ℝ, (∀ v c, 0 ≤ d v c) → (∀ v w a b, d v a ≤ d v b + d w b + d w a) →
        (∀ v a b, rank v a < rank v b → d v a ≤ d v b) →
        ∀ med : C → ℝ,
          (∀ c, IsLeast {r : ℝ | Fintype.card N < 2 * (univ.filter (fun v => d v c ≤ r)).card}
            (med c)) →
          ∀ o, ∑ c, p c * med c ≤ (4 - 3 / (Fintype.card C : ℝ)) * med o := by
  obtain ⟨p, hp0, hp1, hp⟩ := one_lottery hm rank hr
  refine ⟨p, hp0, hp1, fun d hd0 hd hc med hmed o => ?_⟩
  refine (hp d hd0 hd hc).1 (Fintype.card N / 2 + 1) (by omega) med (fun c => ?_) o
  have e : {r : ℝ | Fintype.card N / 2 + 1 ≤ (univ.filter (fun v => d v c ≤ r)).card}
      = {r : ℝ | Fintype.card N < 2 * (univ.filter (fun v => d v c ≤ r)).card} := by
    ext r; simp only [Set.mem_ofPred_eq]; omega
  rw [e]
  exact hmed c

end metric

section lower

/-- position of candidate `c` in the ranking of voter `i` (cyclic preferences) -/
def pos (k : ℕ) (i c : Fin (2 * k + 1)) : ℕ :=
  if i.val ≤ c.val then c.val - i.val else c.val + (2 * k + 1) - i.val

lemma pos_lt (k : ℕ) (i c : Fin (2 * k + 1)) : pos k i c < 2 * k + 1 := by
  have := i.isLt; have := c.isLt; unfold pos; split_ifs <;> omega

lemma pos_self (k : ℕ) (i : Fin (2 * k + 1)) : pos k i i = 0 := by simp [pos]

lemma pos_inj_right (k : ℕ) (i : Fin (2 * k + 1)) : Function.Injective (pos k i) := by
  intro a b h
  have := i.isLt; have := a.isLt; have := b.isLt
  unfold pos at h
  apply Fin.ext
  split_ifs at h <;> omega

lemma pos_inj_left (k : ℕ) (c : Fin (2 * k + 1)) : Function.Injective (fun i => pos k i c) := by
  intro a b h
  have := c.isLt; have := a.isLt; have := b.isLt
  simp only [pos] at h
  apply Fin.ext
  split_ifs at h <;> omega

/-- triangle relation of positions -/
lemma pos_add (k : ℕ) (i o c : Fin (2 * k + 1)) :
    pos k i c = pos k i o + pos k o c ∨ pos k i c + (2 * k + 1) = pos k i o + pos k o c := by
  have := i.isLt; have := o.isLt; have := c.isLt
  unfold pos; split_ifs <;> omega

lemma sum_pos (k : ℕ) (c : Fin (2 * k + 1)) (g : ℕ → ℝ) :
    ∑ i, g (pos k i c) = ∑ s ∈ range (2 * k + 1), g s := by
  let f : Fin (2 * k + 1) → Fin (2 * k + 1) := fun i => ⟨pos k i c, pos_lt k i c⟩
  have hf : Function.Bijective f := by
    rw [← Finite.injective_iff_bijective]
    intro a b h
    exact pos_inj_left k c (by simpa [f] using h)
  rw [← Fin.sum_univ_eq_sum_range]
  exact hf.sum_comp (fun s : Fin (2 * k + 1) => g s.val)

lemma exists_pos (k : ℕ) (c : Fin (2 * k + 1)) {s : ℕ} (hs : s < 2 * k + 1) : ∃ i, pos k i c = s := by
  have := c.isLt
  by_cases h : s ≤ c.val
  · exact ⟨⟨c.val - s, by omega⟩, by unfold pos; simp only; split_ifs <;> omega⟩
  · exact ⟨⟨c.val + (2 * k + 1) - s, by omega⟩, by unfold pos; simp only; split_ifs <;> omega⟩

lemma card_near (k : ℕ) (o : Fin (2 * k + 1)) :
    (univ.filter (fun i => pos k i o ≤ k)).card = k + 1 := by
  have h : ((univ.filter (fun i => pos k i o ≤ k)).card : ℝ) = (k + 1 : ℕ) := by
    rw [card_filter]
    push_cast
    rw [sum_pos k o (fun s => if s ≤ k then (1 : ℝ) else 0),
      show 2 * k + 1 = (k + 1) + k by ring, sum_range_add]
    have h1 : ∀ s ∈ range (k + 1), (if s ≤ k then (1 : ℝ) else 0) = 1 := by
      intro s hs; rw [mem_range] at hs; rw [if_pos (by omega)]
    have h2 : ∀ s ∈ range k, (if k + 1 + s ≤ k then (1 : ℝ) else 0) = 0 := by
      intro s _; rw [if_neg (by omega)]
    rw [sum_congr rfl h1, sum_congr rfl h2]; simp
  exact_mod_cast h

/-- distances when `o` is the good candidate -/
def dist' (k : ℕ) (o i c : Fin (2 * k + 1)) : ℝ :=
  if k < pos k i o then 5 else if pos k i c ≤ pos k i o then 1 else if pos k i o = k then 5 else 3

/-- median costs when `o` is the good candidate -/
def med' (k : ℕ) (o c : Fin (2 * k + 1)) : ℝ :=
  if pos k o c = 0 then 1 else if pos k o c ≤ k then 5 else 3

lemma dist'_ge (k : ℕ) (o i c : Fin (2 * k + 1)) : 1 ≤ dist' k o i c := by
  unfold dist'; split_ifs <;> norm_num

lemma dist'_quad (k : ℕ) (o v w a b : Fin (2 * k + 1)) :
    dist' k o v a ≤ dist' k o v b + dist' k o w b + dist' k o w a := by
  have h1 := pos_add k v o a
  have h2 := pos_add k w o a
  have h3 := pos_lt k v a
  have h4 := pos_lt k w a
  have h5 := pos_lt k o a
  unfold dist'
  split_ifs <;> first | (exfalso; omega) | norm_num

lemma dist'_med (k : ℕ) (hk : 1 ≤ k) (o c : Fin (2 * k + 1)) :
    IsLeast {r : ℝ | Fintype.card (Fin (2 * k + 1)) <
      2 * (univ.filter (fun i => dist' k o i c ≤ r)).card} (med' k o c) := by
  classical
  have hle : ∀ i, pos k i o ≤ k → dist' k o i c ≤ med' k o c := by
    intro i hi
    have h1 := pos_add k i o c
    have h3 := pos_lt k i c
    have h5 := pos_lt k o c
    unfold dist' med'
    split_ifs <;> first | (exfalso; omega) | norm_num
  have hw : ∃ w, pos k w o ≤ k ∧ dist' k o w c = med' k o c := by
    by_cases h : pos k o c ≤ k ∧ pos k o c ≠ 0
    · obtain ⟨w, hw⟩ := exists_pos k o (show k < 2 * k + 1 by omega)
      refine ⟨w, hw.le, ?_⟩
      have h1 := pos_add k w o c
      have h3 := pos_lt k w c
      unfold dist' med'
      rw [if_neg (by omega), if_neg (by omega), if_pos hw, if_neg h.2, if_pos h.1]
    · refine ⟨o, by rw [pos_self]; omega, ?_⟩
      unfold dist' med'
      rw [pos_self]
      split_ifs <;> first | rfl | (exfalso; omega)
  have hmed5 : med' k o c ≤ 5 := by unfold med'; split_ifs <;> norm_num
  constructor
  · simp only [Set.mem_ofPred_eq, Fintype.card_fin]
    have h1 : (univ.filter (fun i => pos k i o ≤ k)).card
        ≤ (univ.filter (fun i => dist' k o i c ≤ med' k o c)).card := by
      apply card_le_card
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact hle i hi
    rw [card_near] at h1
    omega
  · intro r hr
    simp only [Set.mem_ofPred_eq, Fintype.card_fin] at hr
    by_contra hcon
    push Not at hcon
    obtain ⟨w, hw1, hw2⟩ := hw
    have h1 : (univ.filter (fun i => dist' k o i c ≤ r)).card
        ≤ ((univ.filter (fun i => pos k i o ≤ k)).erase w).card := by
      apply card_le_card
      intro i hi
      simp only [mem_filter, mem_univ, true_and, mem_erase] at hi ⊢
      constructor
      · rintro rfl; linarith
      · by_contra h
        have : dist' k o i c = 5 := by unfold dist'; rw [if_pos (by omega)]
        linarith
    rw [card_erase_of_mem (by simpa using hw1), card_near] at h1
    omega

lemma sum_med (k : ℕ) (c : Fin (2 * k + 1)) : ∑ o, med' k o c = 8 * k + 1 := by
  unfold med'
  rw [sum_pos k c (fun s => if s = 0 then (1 : ℝ) else if s ≤ k then 5 else 3),
    show 2 * k + 1 = 1 + (k + k) by ring, sum_range_add, sum_range_add]
  have h1 : ∀ s ∈ range k, (if 1 + s = 0 then (1 : ℝ) else if 1 + s ≤ k then 5 else 3) = 5 := by
    intro s hs; rw [mem_range] at hs; rw [if_neg (by omega), if_pos (by omega)]
  have h2 : ∀ s ∈ range k,
      (if 1 + (k + s) = 0 then (1 : ℝ) else if 1 + (k + s) ≤ k then 5 else 3) = 3 := by
    intro s _; rw [if_neg (by omega), if_neg (by omega)]
  rw [sum_congr rfl h1, sum_congr rfl h2]
  simp
  ring

/-- **Lower bound for odd `m = 2k+1`** (cyclic preferences): every lottery is bad for some metric. -/
theorem median_distortion_ge (k : ℕ) (hk : 1 ≤ k) (p : Fin (2 * k + 1) → ℝ)
    (hp1 : ∑ c, p c = 1) :
    ∃ (d : Fin (2 * k + 1) → Fin (2 * k + 1) → ℝ) (med : Fin (2 * k + 1) → ℝ)
      (o : Fin (2 * k + 1)),
      (∀ v c, 0 ≤ d v c) ∧ (∀ v w a b, d v a ≤ d v b + d w b + d w a) ∧
      (∀ v a b, pos k v a < pos k v b → d v a ≤ d v b) ∧
      (∀ c, IsLeast {r : ℝ | Fintype.card (Fin (2 * k + 1)) <
        2 * (univ.filter (fun v => d v c ≤ r)).card} (med c)) ∧
      0 < med o ∧ (4 - 3 / ((2 * k + 1 : ℕ) : ℝ)) * med o ≤ ∑ c, p c * med c := by
  have hsum : ∑ o, ∑ c, p c * med' k o c = 8 * k + 1 := by
    rw [sum_comm]
    simp only [← mul_sum, sum_med, ← sum_mul, hp1, one_mul]
  have hm : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨o, ho⟩ : ∃ o, 4 - 3 / ((2 * k + 1 : ℕ) : ℝ) ≤ ∑ c, p c * med' k o c := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ o, ∑ c, p c * med' k o c < ∑ _o : Fin (2 * k + 1), (4 - 3 / ((2 * k + 1 : ℕ) : ℝ)) :=
      sum_lt_sum_of_nonempty ⟨0, mem_univ _⟩ (fun o _ => hcon o)
    rw [hsum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub,
      mul_div_cancel₀ _ hm.ne'] at h1
    push_cast at h1
    linarith
  have hmo : med' k o o = 1 := by simp [med', pos_self]
  refine ⟨dist' k o, med' k o, o, fun v c => zero_le_one.trans (dist'_ge k o v c),
    dist'_quad k o, ?_, dist'_med k hk o, by rw [hmo]; norm_num, by rw [hmo, mul_one]; exact ho⟩
  intro v a b hab
  unfold dist'
  split_ifs <;> first | (exfalso; omega) | norm_num

end lower

/-- `p` is a lottery on the candidates. -/
def IsLottery {C : Type*} [Fintype C] (p : C → ℝ) : Prop := (∀ c, 0 ≤ p c) ∧ ∑ c, p c = 1

/-- `d` is a voter-candidate metric that is consistent with the rankings (`rank v c` = position of `c`,
smaller is better). -/
def IsConsistentMetric {N C : Type*} (rank : N → C → ℕ) (d : N → C → ℝ) : Prop :=
  (∀ v c, 0 ≤ d v c) ∧ (∀ v w a b, d v a ≤ d v b + d w b + d w a) ∧
    ∀ v a b, rank v a < rank v b → d v a ≤ d v b

/-- `med c` is the median cost of `c`: the least `r` such that more than half of the voters are within
distance `r` of `c`. -/
def IsMedianCost {N C : Type*} [Fintype N] (d : N → C → ℝ) (med : C → ℝ) : Prop :=
  ∀ c, IsLeast {r : ℝ | Fintype.card N < 2 * (univ.filter (fun v => d v c ≤ r)).card} (med c)

/-- Some randomized voting rule for the candidate set `C` has median distortion at most `D`. -/
def Achievable (C : Type) [Fintype C] (D : ℝ) : Prop :=
  ∀ (N : Type) [Fintype N] [Nonempty N] (rank : N → C → ℕ), (∀ v, Function.Injective (rank v)) →
    ∃ p : C → ℝ, IsLottery p ∧ ∀ d, IsConsistentMetric rank d → ∀ med, IsMedianCost d med →
      ∀ o, ∑ c, p c * med c ≤ D * med o

/-- Median costs exist, so the statements about them are not vacuous. -/
theorem exists_medianCost {N C : Type*} [Fintype N] [Nonempty N] (d : N → C → ℝ) :
    ∃ med, IsMedianCost d med := by
  classical
  have h : ∀ c, ∃ r, IsLeast {r : ℝ | Fintype.card N < 2 * (univ.filter (fun v => d v c ≤ r)).card} r := by
    intro c
    let good := (univ : Finset N).filter
      (fun w => Fintype.card N < 2 * (univ.filter (fun v => d v c ≤ d w c)).card)
    have hne : good.Nonempty := by
      obtain ⟨w, -, hw⟩ := (univ : Finset N).exists_max_image (fun v => d v c) univ_nonempty
      refine ⟨w, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
      rw [filter_true_of_mem (fun v hv => hw v hv), card_univ]
      have := Fintype.card_pos (α := N)
      omega
    obtain ⟨w, hw, hmin⟩ := good.exists_min_image (fun v => d v c) hne
    refine ⟨d w c, (mem_filter.1 hw).2, ?_⟩
    intro r hr
    simp only [Set.mem_ofPred_eq] at hr
    have hne' : (univ.filter (fun v => d v c ≤ r)).Nonempty := by rw [← card_pos]; omega
    obtain ⟨u, hu, hmax⟩ := (univ.filter (fun v => d v c ≤ r)).exists_max_image (fun v => d v c) hne'
    have hur := (mem_filter.1 hu).2
    refine (hmin u (mem_filter.2 ⟨mem_univ _, lt_of_lt_of_le hr (Nat.mul_le_mul_left 2 (card_le_card ?_))⟩)).trans hur
    intro v hv
    exact mem_filter.2 ⟨mem_univ _, hmax v hv⟩
  choose med hmed using h
  exact ⟨med, hmed⟩

/-- **Upper bound**: with `m ≥ 3` candidates, median distortion `4 - 3/m` is achievable. -/
theorem achievable (C : Type) [Fintype C] (hm : 3 ≤ Fintype.card C) :
    Achievable C (4 - 3 / (Fintype.card C : ℝ)) := by
  intro N _ _ rank hr
  obtain ⟨p, hp0, hp1, hp⟩ := median_distortion_le hm rank hr
  exact ⟨p, ⟨hp0, hp1⟩, fun d hd med hmed o => hp d hd.1 hd.2.1 hd.2.2 med hmed o⟩

/-- **Exact value**: for an odd number `m = 2k+1 ≥ 3` of candidates the least achievable median
distortion of a randomized voting rule is `4 - 3/m`. -/
theorem optimal_odd (k : ℕ) (hk : 1 ≤ k) :
    IsLeast {D : ℝ | Achievable (Fin (2 * k + 1)) D} (4 - 3 / ((2 * k + 1 : ℕ) : ℝ)) := by
  constructor
  · have := achievable (Fin (2 * k + 1)) (by rw [Fintype.card_fin]; omega)
    rwa [Fintype.card_fin] at this
  · intro D hD
    obtain ⟨p, ⟨_, hp1⟩, hp⟩ := hD (Fin (2 * k + 1)) (pos k) (pos_inj_right k)
    obtain ⟨d, med, o, h1, h2, h3, h4, h5, h6⟩ := median_distortion_ge k hk p hp1
    exact le_of_mul_le_mul_right (h6.trans (hp d ⟨h1, h2, h3⟩ med h4 o)) h5

/-- A candidate at the same distance `x` from all voters has median cost `x`. -/
lemma isLeast_const {N : Type*} [Fintype N] [Nonempty N] (d : N → ℝ) (x : ℝ) (h : ∀ v, d v = x) :
    IsLeast {r : ℝ | Fintype.card N < 2 * (univ.filter (fun v => d v ≤ r)).card} x := by
  have hpos := Fintype.card_pos (α := N)
  constructor
  · simp only [Set.mem_ofPred_eq]
    rw [filter_true_of_mem (fun v _ => (h v).le), card_univ]
    omega
  · intro r hr
    simp only [Set.mem_ofPred_eq] at hr
    have hne : (univ.filter (fun v => d v ≤ r)).Nonempty := by rw [← card_pos]; omega
    obtain ⟨v, hv⟩ := hne
    rw [← h v]
    exact (mem_filter.1 hv).2

/-- **Even number of candidates**, `m = 2k+2 ≥ 4`: nothing below `4 - 3/(m-1)` is achievable. -/
theorem lower_even (k : ℕ) (hk : 1 ≤ k) {D : ℝ} (hD : Achievable (Option (Fin (2 * k + 1))) D) :
    4 - 3 / ((2 * k + 1 : ℕ) : ℝ) ≤ D := by
  classical
  obtain ⟨p, ⟨hp0, hp1⟩, hp⟩ := hD (Fin (2 * k + 1))
    (fun v c => c.elim (2 * k + 1) (pos k v)) (by
      intro v a b h
      rcases a with _ | a <;> rcases b with _ | b
      · rfl
      · have := pos_lt k v b; simp only [Option.elim] at h; omega
      · have := pos_lt k v a; simp only [Option.elim] at h; omega
      · simp only [Option.elim] at h; rw [pos_inj_right k v h])
  have hle5 : ∀ o v c, dist' k o v c ≤ 5 := by
    intro o v c; unfold dist'; split_ifs <;> norm_num
  have key : ∀ o, p none * 5 + ∑ c, p (some c) * med' k o c ≤ D := by
    intro o
    have h := hp (fun v c => c.elim 5 (dist' k o v)) ⟨?_, ?_, ?_⟩ (fun c => c.elim 5 (med' k o)) ?_ (some o)
    · rw [Fintype.sum_option] at h
      simp only [Option.elim] at h
      rwa [show med' k o o = 1 by simp [med', pos_self], mul_one] at h
    · rintro v (_ | c)
      · simp
      · exact zero_le_one.trans (dist'_ge k o v c)
    · rintro v w (_ | a) (_ | b) <;> simp only [Option.elim]
      · norm_num
      · have := dist'_ge k o v b; have := dist'_ge k o w b; linarith
      · have := hle5 o v a; have := dist'_ge k o w a; linarith
      · exact dist'_quad k o v w a b
    · rintro v (_ | a) (_ | b) hab <;> simp only [Option.elim] at hab ⊢
      · exact le_rfl
      · have := pos_lt k v b; omega
      · exact hle5 o v a
      · unfold dist'
        split_ifs <;> first | (exfalso; omega) | norm_num
    · rintro (_ | c)
      · exact isLeast_const (fun _ : Fin (2 * k + 1) => (5 : ℝ)) 5 (fun _ => rfl)
      · exact dist'_med k hk o c
  have hsum : ∑ o : Fin (2 * k + 1), (p none * 5 + ∑ c, p (some c) * med' k o c) ≤ ∑ _o : Fin (2 * k + 1), D :=
    sum_le_sum fun o _ => key o
  rw [Fintype.sum_option] at hp1
  rw [sum_add_distrib, sum_comm (s := (univ : Finset (Fin (2 * k + 1)))) (t := univ)] at hsum
  simp only [← mul_sum, sum_med, ← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hm : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hs : ∑ c, p (some c) = 1 - p none := by linarith
  rw [hs] at hsum
  have h0 := hp0 none
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hm]
  push_cast at hsum ⊢
  nlinarith [mul_nonneg h0 hk0]

end OAMD.MedianDistortion
