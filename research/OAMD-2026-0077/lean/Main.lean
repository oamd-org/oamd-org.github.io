import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Voting rules that see only the majority relation

Voters rank candidates, distances are hidden. A rule sees only which of two candidates more voters prefer, for every pair,
and returns a lottery. The lottery is judged by its expected median distance or by its expected total distance.

* `median_iff`, `total_iff`, `median_iff_total` : a factor `D` can be guaranteed for the median if and only if it can be
  guaranteed for the total distance, and if and only if every tournament has a lottery whose expected path bound
  `1 + 2 * (length of a shortest path)` is at most `D` against every optimum.
* `achievable` : `4 - 3/m` can be guaranteed for `m ≥ 3` candidates.
* `optimal_iff` : it is the least such factor if and only if `4` does not divide `m`.
* `optimal_four` : for four candidates the least factor is `29/9`.

The file needs Mathlib only. The key lemma (`exists_reply`), the minimax theorem, `step_sum` and `sum_pos` repeat proofs of the
study OAMD-2026-0039. The case of equality in the key lemma (sections `tight`, `dist`, `Special.card_out`), `layer_metric` and
the lotteries `cert4` repeat proofs of OAMD-2026-0065.
-/

open Finset

namespace OAMD.MajorityOnly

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


section upper

/-- `K` is a set of arcs on `{0,…,m-1}`, coded by bits `m*a+b`. -/
def arc (m K a b : ℕ) : Bool := K.testBit (m * a + b)

/-- cost bound: `1 + 2 * (length of a shortest path from c to o)`, `0` if longer than three arcs -/
def cost (m K c o : ℕ) : ℕ :=
  if c == o then 1 else if arc m K c o then 3 else
  if (List.range m).any (fun z => arc m K c z && arc m K z o) then 5 else
  if (List.range m).any (fun z => arc m K c z && (List.range m).any (fun w => arc m K z w && arc m K w o))
  then 7 else 0

/-- the lottery `p` (integer weights) has expected cost at most `num/den` when `o` is optimal -/
def colOK (m num den : ℕ) (p : List ℕ) (K o : ℕ) : Bool :=
  (List.range m).all (fun c => p.getD c 0 == 0 || !(cost m K c o == 0)) &&
  Nat.ble (((List.range m).map (fun c => p.getD c 0 * cost m K c o)).sum * den)
    (num * ((List.range m).map (fun c => p.getD c 0)).sum)

def total (m : ℕ) (p : List ℕ) : ℕ := ((List.range m).map (fun c => p.getD c 0)).sum


variable {m : ℕ}

lemma list_sum_eq (f : ℕ → ℕ) (m : ℕ) : ((List.range m).map f).sum = ∑ c : Fin m, f c := by
  rw [Fin.sum_univ_eq_sum_range]; rfl


end upper

/-- For two different candidates exactly one beats the other. -/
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

end lower

section layers

variable {N C : Type*} [Fintype N] [Fintype C]

/-- distance of voter `v` to `c` in the extreme metric with layers `h` (for voters near the optimum) -/
noncomputable def near (rank : N → C → ℕ) (h : C → ℕ) (v : N) (c : C) : ℕ :=
  (univ.filter (fun c' => rank v c ≤ rank v c')).inf' ⟨c, by simp⟩ (fun c' => 2 * h c' + 1)

omit [Fintype N] in
lemma near_le (rank : N → C → ℕ) (h : C → ℕ) (v : N) {c c' : C} (hc : rank v c ≤ rank v c') :
    near rank h v c ≤ 2 * h c' + 1 :=
  inf'_le (fun c' => 2 * h c' + 1) (by simpa using hc)

omit [Fintype N] in
lemma le_near (rank : N → C → ℕ) (h : C → ℕ) (v : N) {c : C} {x : ℕ}
    (hx : ∀ c', rank v c ≤ rank v c' → x ≤ 2 * h c' + 1) : x ≤ near rank h v c :=
  le_inf' _ _ fun c' hc' => hx c' (by simpa using hc')

/-- **Layer lemma.** If more than half of the voters (a smallest majority `Q`) respect the layers `h` around `o`,
then some consistent metric has median costs `1 + 2 h`. -/
lemma layer_metric (rank : N → C → ℕ) (o : C) (h : C → ℕ) (Q : Finset N)
    (hQ1 : Fintype.card N < 2 * Q.card) (hQ2 : 2 * Q.card ≤ Fintype.card N + 2)
    (h1 : ∀ c, h c = 0 → c = o) (h0 : h o = 0)
    (hfit : ∀ v ∈ Q, ∀ b c, h b + 2 ≤ h c → rank v b < rank v c)
    (hwit : ∀ c, ∃ v ∈ Q, ∀ c', rank v c ≤ rank v c' → h c ≤ h c') :
    ∃ d : N → C → ℝ, IsConsistentMetric rank d ∧ IsMedianCost d (fun c => 2 * h c + 1) := by
  classical
  have up : ∀ v c, near rank h v c ≤ 2 * h c + 1 := fun v c => near_le rank h v le_rfl
  have lo1 : ∀ v c, 1 ≤ near rank h v c := fun v c => le_near rank h v fun c' _ => by omega
  have lo : ∀ v ∈ Q, ∀ c, 2 * h c ≤ near rank h v c + 1 := by
    intro v hv c
    have : 2 * h c - 1 ≤ near rank h v c := le_near rank h v fun c' hc' => by
      by_contra hcon
      have := hfit v hv c' c (by omega)
      omega
    omega
  have hM : ∀ c, 2 * h c + 1 ≤ 2 * ∑ c, h c + 1 := by
    intro c
    have := single_le_sum (f := h) (fun c _ => Nat.zero_le _) (mem_univ c)
    omega
  set M := 2 * ∑ c, h c + 1 with hMdef
  let D : N → C → ℕ := fun v c => if v ∈ Q then near rank h v c else M
  have hD1 : ∀ v c, 1 ≤ D v c := by
    intro v c; simp only [D]; split_ifs
    · exact lo1 v c
    · omega
  have hDM : ∀ v c, D v c ≤ M := by
    intro v c; simp only [D]; split_ifs
    · exact (up v c).trans (hM c)
    · exact le_rfl
  refine ⟨fun v c => (D v c : ℝ), ⟨fun v c => Nat.cast_nonneg _, fun v w a b => ?_, fun v a b hab => ?_⟩,
    fun c => ⟨?_, fun r hr => ?_⟩⟩
  · have key : D v a ≤ D v b + D w b + D w a := by
      have hvb := hD1 v b; have hwb := hD1 w b; have hwa := hD1 w a
      by_cases hw : w ∈ Q
      · by_cases hv : v ∈ Q
        · have e1 := lo w hw a
          have e2 := up v a
          have e3 : D v a = near rank h v a := ite_eq_left hv
          have e4 : D w a = near rank h w a := ite_eq_left hw
          omega
        · have e1 : D v b = M := ite_eq_right hv
          have := hDM v a
          omega
      · have e1 : D w b = M := ite_eq_right hw
        have := hDM v a
        omega
    show (D v a : ℝ) ≤ D v b + D w b + D w a
    exact_mod_cast key
  · have key : D v a ≤ D v b := by
      simp only [D]
      split_ifs
      · exact le_near rank h v fun c' hc' => near_le rank h v (hab.le.trans hc')
      · exact le_rfl
    show (D v a : ℝ) ≤ D v b
    exact_mod_cast key
  · simp only [Set.mem_ofPred_eq]
    refine lt_of_lt_of_le hQ1 (Nat.mul_le_mul_left 2 (card_le_card fun v hv => ?_))
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    have e : D v c ≤ 2 * h c + 1 := by simp only [D, ite_eq_left hv]; exact up v c
    exact_mod_cast e
  · simp only [Set.mem_ofPred_eq] at hr
    by_contra hcon
    push Not at hcon
    obtain ⟨w, hw, hw2⟩ := hwit c
    have hwc : 2 * h c + 1 ≤ D w c := by
      simp only [D, ite_eq_left hw]
      exact le_near rank h w fun c' hc' => by have := hw2 c' hc'; omega
    have hsub : (univ.filter (fun v => (D v c : ℝ) ≤ r)) ⊆ Q.erase w := by
      intro v hv
      have hv := (mem_filter.1 hv).2
      have hlt : D v c < 2 * h c + 1 := by
        have : (D v c : ℝ) < ((2 * h c + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      rw [mem_erase]
      constructor
      · rintro rfl; omega
      · by_contra hvQ
        have e : D v c = M := ite_eq_right hvQ
        have := hM c
        omega
    have := card_le_card hsub
    rw [card_erase_of_mem hw] at this
    omega


end layers

section tight
variable {C : Type*} {T : C → C → Prop}

/-- Structure of a set `W` in which the peeling estimate is an equality: `τ` = head of the group,
`π` = partner in the group (`π b = b` for a group of one candidate). -/
def Tight [DecidableEq C] (T : C → C → Prop) (q : C → ℝ) (t : ℝ) (W : Finset C) (τ π : C → C) : Prop :=
  (∀ b ∈ W, τ b ∈ W ∧ π b ∈ W ∧ π (π b) = b ∧ τ (π b) = τ b ∧ q b + q (π b) = 2 * t ∧
     (∀ c ∈ W, τ c = τ b → c = b ∨ c = π b) ∧ Unc T (τ b) ∧ (τ b = b ∨ Cov T (τ b) b)) ∧
  (∀ b ∈ W, τ b = b → 3 * q b + (if π b = b then 0 else q (π b)) = 3 * t) ∧
  (∀ a ∈ W, ∀ b ∈ W, τ a ≠ τ b → S T (τ a) b + S T (τ b) a = 0)

/-- like `Good`, but the estimate is strict or the group is tight -/
def GoodS (T : C → C → Prop) [DecidableEq C] (q : C → ℝ) (t : ℝ) (W G : Finset C) (τ : C → C) : Prop :=
  Good T q t W G τ ∧
  (∑ b ∈ G, (6 * t * q b - 3 * t ^ 2) < ∑ a ∈ G, ∑ b ∈ G, q a * q b * S T (τ a) b ∨ ∃ π, Tight T q t G τ π)

lemma starS [DecidableEq C] [DecidablePred (Unc T)] [DecidableRel (Cov T)] (hT : IsTournament T)
    {q : C → ℝ} (hq : ∀ b, 0 < q b) {t : ℝ}
    {W : Finset C} {u : C} (hu : Unc T u) (huW : u ∈ W) (hc : (W.filter (Cov T u)).card ≠ 1) :
    GoodS T q t W (insert u (W.filter (Cov T u))) (fun _ => u) := by
  refine ⟨star hT (fun b => (hq b).le) t hu huW hc, ?_⟩
  have hun : u ∉ W.filter (Cov T u) := by
    simp only [mem_filter, not_and]; exact fun _ => Cov.irrefl hT u
  have h1 : ∀ a ∈ insert u (W.filter (Cov T u)),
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
  have hqu := hq u
  rcases Nat.lt_or_ge (W.filter (Cov T u)).card 1 with h0 | h0
  · have h0 : W.filter (Cov T u) = ∅ := by rw [← card_eq_zero]; omega
    rw [h0]; simp only [sum_empty, card_empty]
    by_cases hqt : q u = t
    · right
      refine ⟨fun b => b, ?_, ?_, ?_⟩
      · intro b hb
        have : b = u := by simpa using hb
        subst this
        refine ⟨by simp, by simp, rfl, rfl, by linarith, ?_, hu, Or.inl rfl⟩
        intro c hc _
        exact Or.inl (by simpa using hc)
      · intro b hb _
        have : b = u := by simpa using hb
        subst this
        simp only [ite_true]; linarith
      · intro a _ b _ h; exact absurd rfl h
    · left
      push_cast
      have := sq_pos_of_ne_zero (sub_ne_zero.2 hqt)
      nlinarith
  · left
    have h2 : (2 : ℝ) ≤ ((W.filter (Cov T u)).card : ℝ) := by
      exact_mod_cast (show 2 ≤ _ by omega)
    have hs : 0 < ∑ b ∈ W.filter (Cov T u), q b :=
      Finset.sum_pos (fun b _ => hq b) (card_pos.1 (by omega))
    set s := ∑ b ∈ W.filter (Cov T u), q b
    set c := ((W.filter (Cov T u)).card : ℝ)
    nlinarith [sq_nonneg (q u + s - 3 * t), mul_pos hqu hs, mul_pos hqu hqu,
      mul_nonneg (sq_nonneg t) (sub_nonneg.2 h2)]

lemma pairS [DecidableEq C] (hT : IsTournament T)
    {q : C → ℝ} (hq : ∀ b, 0 < q b) (t : ℝ)
    {W : Finset C} {u a : C} (hu : Unc T u) (huW : u ∈ W) (haW : a ∈ W) (hua : Cov T u a)
    (hC : ∀ b ∈ W, Cov T u b → b = a) (hun : ∀ y, Cov T y a → y = u) :
    ∃ τ, GoodS T q t W {u, a} τ := by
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
  · have hG : Good T q t W {u, a} (fun _ => u) := by
      refine ⟨sub, ⟨u, by simp⟩, clo, ?_, ?_⟩
      · intro b hb
        refine ⟨by simp, ⟨?_, Or.inl hu⟩, fun y _ _ => hu y⟩
        simp only [mem_insert, mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr hua
      · simp only [sum_pair hne, S_self, e1]
        nlinarith [sq_nonneg (q u + q a - 2 * t), mul_nonneg hqu.le hqa.le, mul_nonneg hqu.le hqu.le,
          mul_nonneg (add_nonneg hqu.le hqa.le) (sub_nonneg.2 h)]
    refine ⟨fun _ => u, hG, ?_⟩
    by_cases h2 : q a = 3 * q u ∧ q u + q a = 2 * t
    · right
      obtain ⟨h2, h3⟩ := h2
      refine ⟨fun b => if b = u then a else u, ?_, ?_, ?_⟩
      · intro b hb
        simp only [mem_insert, mem_singleton] at hb
        rcases hb with rfl | rfl
        · refine ⟨by simp, by simp, by simp [hne.symm], rfl, by simp; linarith, ?_, hu, Or.inl rfl⟩
          intro c hc _; simpa using hc
        · refine ⟨by simp, by simp [hne.symm], by simp [hne.symm], rfl, by simp [hne.symm]; linarith, ?_, hu,
            Or.inr hua⟩
          intro c hc _
          simp only [mem_insert, mem_singleton] at hc
          simp only [hne.symm, ite_false]; exact hc.symm
      · intro b hb hbu
        have hbu : u = b := hbu
        subst hbu
        simp only [ite_true, hne.symm, ite_false]; linarith
      · intro a _ b _ h; exact absurd rfl h
    · left
      simp only [sum_pair hne, S_self, e1]
      have key : 0 < 3 * (q u + q a - 2 * t) ^ 2 + (q u + q a) * (3 * q u - q a) := by
        rcases h.lt_or_eq with h3 | h3
        · have := mul_pos (add_pos hqu hqa) (sub_pos.2 h3)
          nlinarith [sq_nonneg (q u + q a - 2 * t)]
        · have h4 : q u + q a - 2 * t ≠ 0 := fun h4 => h2 ⟨h3, by linarith⟩
          have := sq_pos_of_ne_zero h4
          rw [h3]; rw [h3] at this; nlinarith
      nlinarith [key]
  · have hG : Good T q t W {u, a} (fun b => b) := by
      refine ⟨sub, ⟨u, by simp⟩, clo, ?_, ?_⟩
      · intro b hb
        simp only [mem_insert, mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact ⟨by simp, ⟨Or.inl rfl, Or.inl hu⟩, fun y _ _ => hu y⟩
        · refine ⟨by simp, ⟨Or.inl rfl, Or.inr ⟨rfl, u, hu, hua, hun⟩⟩, fun y _ hy hyb => hy ?_⟩
          rw [hun y hyb]; simp
      · simp only [sum_pair hne, S_self, e1, e2]
        nlinarith [sq_nonneg (q u + q a - 2 * t),
          mul_nonneg (show 0 ≤ q a - 3 * q u by linarith) (show 0 ≤ 3 * q a - q u by linarith)]
    refine ⟨fun b => b, hG, Or.inl ?_⟩
    simp only [sum_pair hne, S_self, e1, e2]
    nlinarith [sq_nonneg (q u + q a - 2 * t),
      mul_pos (show 0 < q a - 3 * q u by linarith) (show 0 < 3 * q a - q u by linarith)]

lemma tripleS [DecidableEq C] (hT : IsTournament T)
    {q : C → ℝ} (hq : ∀ b, 0 < q b) (t : ℝ)
    {W : Finset C} {u y a : C} (hu : Unc T u) (hy : Unc T y) (huW : u ∈ W) (hyW : y ∈ W)
    (haW : a ∈ W) (hua : Cov T u a) (hya : Cov T y a) (huy : T u y)
    (hC : ∀ b ∈ W, Cov T u b → b = a) (hC' : ∀ b ∈ W, Cov T y b → b = a) :
    ∃ τ, GoodS T q t W {u, y, a} τ := by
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
  have m1 : u ∉ ({y, a} : Finset C) := by simp [n1, n3]
  have hlt : ∑ b ∈ ({u, y, a} : Finset C), (6 * t * q b - 3 * t ^ 2)
      < ∑ a' ∈ ({u, y, a} : Finset C), ∑ b ∈ ({u, y, a} : Finset C),
        q a' * q b * S T (if a' = y then y else u) b := by
    simp only [sum_insert m1, sum_pair n2, n3, n2.symm, ite_false, ite_true, S_self, e1, e2, e3, e4]
    nlinarith [sq_nonneg (q u + q y + q a - 3 * t), mul_pos hqu hqa, mul_pos hqu hqy,
      mul_pos hqa hqy, sq_nonneg (q u - q y), sq_nonneg (q u), sq_nonneg (q y)]
  refine ⟨fun b => if b = y then y else u, ⟨?_, ⟨u, by simp⟩, ?_, ?_, hlt.le⟩, Or.inl hlt⟩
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

lemma exists_groupS [Fintype C] [DecidableEq C] (hT : IsTournament T)
    {q : C → ℝ} (hq : ∀ b, 0 < q b) (t : ℝ) {W : Finset C} (hne : W.Nonempty)
    (hW : ∀ b ∈ W, ∀ u, Cov T u b → u ∈ W) :
    ∃ G τ, GoodS T q t W G τ := by
  classical
  obtain ⟨u, huW, hu⟩ : ∃ u ∈ W, Unc T u := by
    obtain ⟨b, hb⟩ := hne
    by_cases hbU : Unc T b
    · exact ⟨b, hb, hbU⟩
    · obtain ⟨u, hu, hub⟩ := exists_unc_cover hT hbU
      exact ⟨u, hW b hb u hub, hu⟩
  by_cases hc : (W.filter (Cov T u)).card = 1
  swap
  · exact ⟨_, _, starS hT hq hu huW hc⟩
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
    · exact ⟨_, _, starS hT hq hyU hyW hc'⟩
    obtain ⟨a', ha'⟩ := card_eq_one.1 hc'
    have haC' : a ∈ W.filter (Cov T y) := mem_filter.2 ⟨haW, hya⟩
    rw [ha'] at haC'
    have haa : a = a' := by simpa using haC'
    subst haa
    have hC' : ∀ b ∈ W, Cov T y b → b = a := fun b hb hub => by
      have : b ∈ W.filter (Cov T y) := mem_filter.2 ⟨hb, hub⟩
      rw [ha'] at this; simpa using this
    rcases hT.total u y hyu.symm with h | h
    · obtain ⟨τ, hτ⟩ := tripleS hT hq t hu hyU huW hyW haW hua hya h hC hC'
      exact ⟨_, τ, hτ⟩
    · obtain ⟨τ, hτ⟩ := tripleS hT hq t hyU hu hyW huW haW hya hua h hC' hC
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
    obtain ⟨τ, hτ⟩ := pairS hT hq t hu huW haW hua hC hun
    exact ⟨_, τ, hτ⟩

lemma peelS [Fintype C] [DecidableEq C] (hT : IsTournament T)
    {q : C → ℝ} (hq : ∀ b, 0 < q b) (t : ℝ) (n : ℕ) : ∀ W : Finset C, W.card ≤ n →
    (∀ b ∈ W, ∀ u, Cov T u b → u ∈ W) →
    ∃ τ : C → C, (∀ b ∈ W, τ b ∈ W ∧ Adm T (τ b) b) ∧
      ∑ b ∈ W, (6 * t * q b - 3 * t ^ 2) ≤ ∑ a ∈ W, ∑ b ∈ W, q a * q b * S T (τ a) b ∧
      (∑ b ∈ W, (6 * t * q b - 3 * t ^ 2) < ∑ a ∈ W, ∑ b ∈ W, q a * q b * S T (τ a) b ∨
        ∃ π, Tight T q t W τ π) := by
  classical
  induction n with
  | zero =>
    intro W hc _
    have : W = ∅ := by rw [← card_eq_zero]; omega
    subst this
    exact ⟨id, by simp, by simp, Or.inr ⟨id, by simp [Tight]⟩⟩
  | succ n ih =>
    intro W hc hW
    rcases W.eq_empty_or_nonempty with rfl | hne
    · exact ⟨id, by simp, by simp, Or.inr ⟨id, by simp [Tight]⟩⟩
    obtain ⟨G, σ, ⟨hGW, hGne, hclo, hG, hsum⟩, hS⟩ := exists_groupS hT hq t hne hW
    obtain ⟨τ, hτ, hsum', hS'⟩ := ih (W \ G) (by
        have h1 := card_sdiff_add_card_eq_card hGW
        have h2 := hGne.card_pos
        omega) (by
        intro b hb u hub
        obtain ⟨hbW, hbG⟩ := mem_sdiff.1 hb
        exact mem_sdiff.2 ⟨hW b hbW u hub, fun h => hbG (hclo u h b hbW hub)⟩)
    have hcr : ∀ a ∈ G, ∀ b ∈ W \ G, 0 ≤ S T (σ a) b + S T (τ b) a := by
      intro a ha b hb
      obtain ⟨hbW, hbG⟩ := mem_sdiff.1 hb
      obtain ⟨hσG, hσA, hσc⟩ := hG a ha
      obtain ⟨hτW, hτA⟩ := hτ b hb
      obtain ⟨hτW, hτG⟩ := mem_sdiff.1 hτW
      refine cross hT hσA.1 hτA.1 (fun h => hτG (h ▸ hσG)) (fun h => hbG (h ▸ hσG))
        (fun h => hτG (h ▸ ha)) ?_ (hσc _ hτW hτG)
      intro hcov
      rcases hτA.2 with h | ⟨h, _⟩
      · exact h _ hcov
      · rw [h] at hcov
        exact hbG (hclo _ hσG b hbW hcov)
    have split : ∀ f : C → ℝ, ∑ b ∈ W, f b = ∑ b ∈ G, f b + ∑ b ∈ W \ G, f b := by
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
    have e4 : ∑ a ∈ G, ∑ b ∈ W \ G, q a * q b * S T (σ a) b
        + ∑ a ∈ W \ G, ∑ b ∈ G, q a * q b * S T (τ a) b
        = ∑ a ∈ G, ∑ b ∈ W \ G, q a * q b * (S T (σ a) b + S T (τ b) a) := by
      rw [sum_comm (s := W \ G), ← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun b _ => by ring
    have e3 : 0 ≤ ∑ a ∈ G, ∑ b ∈ W \ G, q a * q b * (S T (σ a) b + S T (τ b) a) :=
      sum_nonneg fun a ha => sum_nonneg fun b hb =>
        mul_nonneg (mul_nonneg (hq a).le (hq b).le) (hcr a ha b hb)
    refine ⟨fun b => if b ∈ G then σ b else τ b, ?_, ?_, ?_⟩
    · intro b hb
      by_cases hbG : b ∈ G
      · simp only [hbG, ite_true]
        exact ⟨hGW (hG b hbG).1, (hG b hbG).2.1⟩
      · simp only [hbG, ite_false]
        have := hτ b (mem_sdiff.2 ⟨hb, hbG⟩)
        exact ⟨(mem_sdiff.1 this.1).1, this.2⟩
    · rw [split (fun a => ∑ b ∈ W, q a * q b * S T (if a ∈ G then σ a else τ a) b), e1, e2,
        split (fun b => 6 * t * q b - 3 * t ^ 2)]
      linarith
    · rw [split (fun a => ∑ b ∈ W, q a * q b * S T (if a ∈ G then σ a else τ a) b), e1, e2,
        split (fun b => 6 * t * q b - 3 * t ^ 2)]
      rcases hS with hS | ⟨π1, a1, a2, a3⟩
      · left; linarith
      rcases hS' with hS' | ⟨π2, b1, b2, b3⟩
      · left; linarith
      by_cases hz : ∀ a ∈ G, ∀ b ∈ W \ G, S T (σ a) b + S T (τ b) a = 0
      swap
      · left
        push Not at hz
        obtain ⟨a, ha, b, hb, hab⟩ := hz
        have : 0 < ∑ a ∈ G, ∑ b ∈ W \ G, q a * q b * (S T (σ a) b + S T (τ b) a) := by
          refine sum_pos' (fun a ha => sum_nonneg fun b hb =>
            mul_nonneg (mul_nonneg (hq a).le (hq b).le) (hcr a ha b hb)) ⟨a, ha, ?_⟩
          exact sum_pos' (fun b hb => mul_nonneg (mul_nonneg (hq a).le (hq b).le) (hcr a ha b hb))
            ⟨b, hb, mul_pos (mul_pos (hq a) (hq b)) (lt_of_le_of_ne (hcr a ha b hb) (Ne.symm hab))⟩
        linarith
      right
      have out : ∀ b ∈ W \ G, b ∉ G := fun b hb => (mem_sdiff.1 hb).2
      refine ⟨fun b => if b ∈ G then π1 b else π2 b, ?_, ?_, ?_⟩
      · intro b hb
        by_cases hbG : b ∈ G
        · obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := a1 b hbG
          simp only [hbG, c2, ite_true]
          refine ⟨hGW c1, hGW c2, c3, c4, c5, ?_, c7, c8⟩
          intro c hc hcb
          by_cases hcG : c ∈ G
          · simp only [hcG, ite_true] at hcb; exact c6 c hcG hcb
          · simp only [hcG, ite_false] at hcb
            have := out _ (b1 c (mem_sdiff.2 ⟨hc, hcG⟩)).1
            rw [hcb] at this; exact absurd c1 this
        · obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := b1 b (mem_sdiff.2 ⟨hb, hbG⟩)
          simp only [hbG, out _ c2, ite_false]
          refine ⟨(mem_sdiff.1 c1).1, (mem_sdiff.1 c2).1, c3, c4, c5, ?_, c7, c8⟩
          intro c hc hcb
          by_cases hcG : c ∈ G
          · simp only [hcG, ite_true] at hcb
            have := (a1 c hcG).1
            rw [hcb] at this; exact absurd this (out _ c1)
          · simp only [hcG, ite_false] at hcb; exact c6 c (mem_sdiff.2 ⟨hc, hcG⟩) hcb
      · intro b hb
        by_cases hbG : b ∈ G
        · simp only [hbG, ite_true]; exact a2 b hbG
        · simp only [hbG, ite_false]; exact b2 b (mem_sdiff.2 ⟨hb, hbG⟩)
      · intro a ha b hb
        by_cases haG : a ∈ G <;> by_cases hbG : b ∈ G <;> simp only [haG, hbG, ite_true, ite_false]
        · exact a3 a haG b hbG
        · exact fun _ => hz a haG b (mem_sdiff.2 ⟨hb, hbG⟩)
        · exact fun _ => by rw [add_comm]; exact hz b hbG a (mem_sdiff.2 ⟨ha, haG⟩)
        · exact b3 a (mem_sdiff.2 ⟨ha, haG⟩) b (mem_sdiff.2 ⟨hb, hbG⟩)

end tight

section dist
variable {C : Type*}

/-- there is a path of `k` arcs from `a` to `b` -/
def Walk (T : C → C → Prop) : ℕ → C → C → Prop
  | 0, a, b => a = b
  | k + 1, a, b => ∃ z, T a z ∧ Walk T k z b

lemma Walk.one {T : C → C → Prop} {a b : C} (h : T a b) : Walk T 1 a b := ⟨b, h, rfl⟩

lemma Walk.two {T : C → C → Prop} {a z b : C} (h : T a z) (h' : T z b) : Walk T 2 a b := ⟨z, h, b, h', rfl⟩

lemma Walk.three {T : C → C → Prop} {a z w b : C} (h : T a z) (h' : T z w) (h'' : T w b) : Walk T 3 a b :=
  ⟨z, h, w, h', b, h'', rfl⟩

lemma Walk.mono {T G : C → C → Prop} (hTG : ∀ a b, T a b → G a b) : ∀ (k : ℕ) (a b : C), Walk T k a b → Walk G k a b
  | 0, _, _, h => h
  | k + 1, _, b, ⟨z, h, h'⟩ => ⟨z, hTG _ _ h, Walk.mono hTG k z b h'⟩

open Classical in
/-- length of a shortest path (`0` if there is none) -/
noncomputable def dst (T : C → C → Prop) (a b : C) : ℕ := if h : ∃ k, Walk T k a b then Nat.find h else 0

lemma dst_le {T : C → C → Prop} {a b : C} {k : ℕ} (h : Walk T k a b) : dst T a b ≤ k := by
  classical
  unfold dst
  rw [dite_eq_left ⟨k, h⟩]
  exact Nat.find_min' _ h

lemma dst_walk {T : C → C → Prop} {a b : C} (h : ∃ k, Walk T k a b) : Walk T (dst T a b) a b := by
  classical
  unfold dst
  rw [dite_eq_left h]
  exact Nat.find_spec h

/-- `4 -` cost bound -/
noncomputable def gain (T : C → C → Prop) (a b : C) : ℝ := 3 - 2 * dst T a b

lemma gain_ge {T : C → C → Prop} {a b : C} {k : ℕ} (h : Walk T k a b) : 3 - 2 * (k : ℝ) ≤ gain T a b := by
  have : (dst T a b : ℝ) ≤ k := by exact_mod_cast dst_le h
  unfold gain; linarith

lemma S_le_gain {Y : Type*} {T : C → C → Prop} (f : Y → C) (hT : IsTournament (fun a b => T (f a) (f b))) {a : Y}
    (ha : Reach (fun a b => T (f a) (f b)) a) (b : Y) : S (fun a b => T (f a) (f b)) a b ≤ gain T (f a) (f b) := by
  by_cases h1 : a = b
  · subst h1; rw [S_self]; exact le_trans (by norm_num) (gain_ge (k := 0) rfl)
  by_cases h2 : T (f a) (f b)
  · rw [S_beats hT h2]; exact le_trans (by norm_num) (gain_ge (Walk.one h2))
  by_cases h3 : Cov (fun a b => T (f a) (f b)) b a
  · obtain ⟨y, z, haz, hzy, hyo⟩ := ha b h3
    have e : S (fun a b => T (f a) (f b)) a b = -3 := by simp [S, h1, h2, h3]
    rw [e]; exact le_trans (by norm_num) (gain_ge (Walk.three haz hzy hyo))
  · have e : S (fun a b => T (f a) (f b)) a b = -1 := by simp [S, h1, h2, h3]
    have hba : T (f b) (f a) := (hT.total a b h1).resolve_left h2
    have : ∃ z, T (f a) (f z) ∧ ¬ T (f b) (f z) := by
      by_contra hcon
      push Not at hcon
      exact h3 ⟨hba, hcon⟩
    obtain ⟨z, haz, hoz⟩ := this
    have hzo : z ≠ b := by rintro rfl; exact h2 haz
    have hzo' : T (f z) (f b) := (hT.total z b hzo).resolve_right hoz
    rw [e]; exact le_trans (by norm_num) (gain_ge (Walk.two haz hzo'))

/-- strict form of the minimax theorem -/
lemma minimax_strict [Fintype C] [Nonempty C] (M : C → C → ℝ)
    (h : ∀ q : C → ℝ, (∀ b, 0 ≤ q b) → ∑ b, q b = 1 → ∃ a, 0 < ∑ b, q b * M a b) :
    ∃ p : C → ℝ, (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 ∧ ∀ b, 0 < ∑ a, p a * M a b := by
  by_contra hcon
  push Not at hcon
  obtain ⟨q, h0, h1, -, h2⟩ := minimax Set.univ (fun b a => - M a b) (by
    intro p hp hp1
    obtain ⟨b, hb⟩ := hcon p hp hp1
    refine ⟨b, trivial, ?_⟩
    simp only [mul_neg, sum_neg_distrib]; linarith)
  obtain ⟨a, ha⟩ := h q h0 h1
  have := h2 a
  simp only [mul_neg, sum_neg_distrib] at this
  linarith

variable {T : C → C → Prop}

/-- some reply has payoff at least `3/m` -/
lemma reply_weak [Fintype C] (hT : IsTournament T) (hm : 3 ≤ Fintype.card C)
    {q : C → ℝ} (hq : ∀ b, 0 ≤ q b) (hq1 : ∑ b, q b = 1) :
    ∃ a, 3 / (Fintype.card C : ℝ) ≤ ∑ b, q b * gain T a b := by
  obtain ⟨a, ha, h⟩ := exists_reply hT hm hq hq1
  exact ⟨a, h.trans (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (S_le_gain id hT ha b) (hq b))⟩

/-- a candidate that beats all others in the support of `q` has payoff at least `1` -/
lemma payoff_one [Fintype C] {q : C → ℝ} (hq : ∀ b, 0 ≤ q b) (hq1 : ∑ b, q b = 1) (w : C)
    (hw : ∀ b, 0 < q b → b ≠ w → T w b) : 1 ≤ ∑ b, q b * gain T w b := by
  rw [← hq1]
  refine sum_le_sum fun b _ => ?_
  rcases (hq b).eq_or_lt with h | h
  · rw [← h]; simp
  · have : 1 ≤ gain T w b := by
      by_cases hb : b = w
      · subst hb; exact le_trans (by norm_num) (gain_ge (k := 0) rfl)
      · exact le_trans (by norm_num) (gain_ge (Walk.one (hw b h hb)))
    nlinarith

/-- an adversary who never uses some candidate is worse than `3/m` -/
lemma reply_zero [Fintype C] (hT : IsTournament T) (hm : 4 ≤ Fintype.card C)
    {q : C → ℝ} (hq : ∀ b, 0 ≤ q b) (hq1 : ∑ b, q b = 1) (hz : ∃ z, q z = 0) :
    ∃ a, 3 / (Fintype.card C : ℝ) < ∑ b, q b * gain T a b := by
  classical
  have hm' : (4 : ℝ) ≤ Fintype.card C := by exact_mod_cast hm
  have h31 : 3 / (Fintype.card C : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  let Y := {b : C // 0 < q b}
  have hsum : ∀ f : C → ℝ, ∑ b, q b * f b = ∑ b : Y, q b * f b := by
    intro f
    rw [← sum_subtype (univ.filter (fun b => 0 < q b)) (by simp) (fun b => q b * f b)]
    refine (sum_filter_of_ne fun b _ hb => ?_).symm
    exact lt_of_le_of_ne (hq b) fun h => hb (by rw [← h, zero_mul])
  have hTY : IsTournament (fun a b : Y => T a b) :=
    ⟨fun a b => hT.asymm _ _, fun a b h => hT.total _ _ fun e => h (Subtype.ext e)⟩
  have hYc : Fintype.card Y < Fintype.card C := by
    obtain ⟨z, hz⟩ := hz
    exact Fintype.card_subtype_lt (x := z) (by rw [hz]; exact lt_irrefl 0)
  by_cases h3 : 3 ≤ Fintype.card Y
  · obtain ⟨a, ha, h⟩ := exists_reply hTY h3 (q := fun b => q b) (fun b => hq b) (by
      have := hsum (fun _ => 1); simp only [mul_one] at this; rw [← this, hq1])
    refine ⟨a, ?_⟩
    rw [hsum]
    refine lt_of_lt_of_le ?_ (h.trans (sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (S_le_gain Subtype.val hTY ha b) (hq b)))
    have h3' : (3 : ℝ) ≤ Fintype.card Y := by exact_mod_cast h3
    exact div_lt_div_of_pos_left (by norm_num) (by linarith) (by exact_mod_cast hYc)
  · obtain ⟨x, hx⟩ : ∃ x, 0 < q x := by
      by_contra h
      push Not at h
      have := sum_nonpos (s := univ) fun b _ => h b
      linarith
    by_cases hw : ∀ b, 0 < q b → b ≠ x → T x b
    · exact ⟨x, lt_of_lt_of_le h31 (payoff_one hq hq1 x hw)⟩
    · push Not at hw
      obtain ⟨y, hy, hyx, hxy⟩ := hw
      refine ⟨y, lt_of_lt_of_le h31 (payoff_one hq hq1 y fun b hb hby => ?_)⟩
      by_cases hbx : b = x
      · subst hbx; exact (hT.total y b hyx).resolve_right hxy
      · exfalso
        apply h3
        have : ({⟨x, hx⟩, ⟨y, hy⟩, ⟨b, hb⟩} : Finset Y).card = 3 := by
          rw [card_eq_three]
          exact ⟨_, _, _, fun e => hyx (Subtype.ext_iff.1 e).symm, fun e => hbx (Subtype.ext_iff.1 e).symm,
            fun e => hby (Subtype.ext_iff.1 e).symm, rfl⟩
        rw [← this]; exact card_le_univ _

open Classical in
/-- `1` if `u` beats `c`, `-1` if `c` beats `u`, `0` if they are in the same group -/
noncomputable def sg (T : C → C → Prop) (τ : C → C) (u c : C) : ℤ :=
  if τ c = τ u then 0 else if T u c then 1 else -1

lemma sg_same {τ : C → C} {u c : C} (h : τ c = τ u) : sg T τ u c = 0 := by simp [sg, h]
lemma sg_out {τ : C → C} {u c : C} (h : τ c ≠ τ u) (h' : T u c) : sg T τ u c = 1 := by simp [sg, h, h']
lemma sg_in {τ : C → C} {u c : C} (h : τ c ≠ τ u) (h' : ¬ T u c) : sg T τ u c = -1 := by simp [sg, h, h']

/-- a tournament made of pairs `{b, π b}` with heads `τ b`, arranged like a regular tournament -/
structure Special [Fintype C] (T : C → C → Prop) (τ π : C → C) : Prop where
  pp : ∀ b, π (π b) = b
  pne : ∀ b, π b ≠ b
  tp : ∀ b, τ (π b) = τ b
  tt : ∀ b, τ (τ b) = τ b
  fib : ∀ b c, τ c = τ b → c = b ∨ c = π b
  cov : ∀ b, τ b ≠ b → Cov T (τ b) b
  mod : ∀ a b, τ a ≠ τ b → (T a b ↔ T (τ a) (τ b))
  bal : ∀ u, ∑ c, sg T τ u c = 0

lemma reach_of_adm (hT : IsTournament T) (hw : ¬ ∃ w, ∀ b, b ≠ w → T w b) {x c : C} (h : Adm T x c) :
    Reach T x := by
  push Not at hw
  intro b hb
  rcases h.2 with h | ⟨h, u, hu, huc, hun⟩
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

/-- sums over candidates that do not change under the partner map -/
lemma pair_sum [Fintype C] {π : C → C} (pp : ∀ b, π (π b) = b) {x : C → ℝ} {t : ℝ}
    (hx : ∀ b, x b + x (π b) = 2 * t) (f : C → ℝ) (hf : ∀ b, f (π b) = f b) :
    ∑ b, x b * f b = t * ∑ b, f b := by
  have h1 : ∑ b, x (π b) * f (π b) = ∑ b, x b * f b :=
    Equiv.sum_comp (⟨π, π, pp, pp⟩ : C ≃ C) (fun b => x b * f b)
  have h2 : ∑ b, x b * f b + ∑ b, x (π b) * f (π b) = 2 * t * ∑ b, f b := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [hf b, ← hx b]; ring
  linarith

lemma special_of_tight [Fintype C] [DecidableEq C] (hT : IsTournament T) (hm : Even (Fintype.card C))
    {q : C → ℝ} {t : ℝ} (ht : 0 < t) {τ π : C → C} (h : Tight T q t univ τ π)
    (hpay : ∀ c, ∑ b, q b * S T (τ c) b = 3 * t) : Special T τ π := by
  obtain ⟨h1, h2, h3⟩ := h
  have pp : ∀ b, π (π b) = b := fun b => (h1 b (mem_univ _)).2.2.1
  have tp : ∀ b, τ (π b) = τ b := fun b => (h1 b (mem_univ _)).2.2.2.1
  have qq : ∀ b, q b + q (π b) = 2 * t := fun b => (h1 b (mem_univ _)).2.2.2.2.1
  have fib : ∀ b c, τ c = τ b → c = b ∨ c = π b := fun b c => (h1 b (mem_univ _)).2.2.2.2.2.1 c (mem_univ _)
  have unc : ∀ b, Unc T (τ b) := fun b => (h1 b (mem_univ _)).2.2.2.2.2.2.1
  have hcov : ∀ b, τ b = b ∨ Cov T (τ b) b := fun b => (h1 b (mem_univ _)).2.2.2.2.2.2.2
  have tt : ∀ b, τ (τ b) = τ b := fun b => (hcov (τ b)).resolve_right (unc b _)
  have cov : ∀ b, τ b ≠ b → Cov T (τ b) b := fun b hb => (hcov b).resolve_left hb
  have row : ∀ a b, τ a ≠ τ b → S T (τ a) b = S T (τ a) (τ b) := by
    intro a b hab
    have e1 := h3 a (mem_univ _) b (mem_univ _) hab
    have e2 := h3 a (mem_univ _) (τ b) (mem_univ _) (by rwa [tt])
    rw [tt] at e2
    linarith
  have neg : ∀ u b, Unc T u → T b u → S T u b = -1 := by
    intro u b hu hb
    simp [S, (hT.ne hb).symm, hT.asymm _ _ hb, hu b]
  have mod1 : ∀ a b, τ a ≠ τ b → T (τ a) (τ b) → T a b := by
    intro a b hab hu
    have e1 : S T (τ b) a = -1 := by rw [row b a hab.symm]; exact neg _ _ (unc b) hu
    have n1 : a ≠ τ b := by
      rintro rfl; exact hab (tt b)
    have n2 : ¬ T (τ b) a := fun h => by rw [S_beats hT h] at e1; norm_num at e1
    have e2 : T a (τ b) := (hT.total a (τ b) n1).resolve_right n2
    by_contra hcon
    have n3 : a ≠ b := fun h => hab (by rw [h])
    have hba := (hT.total a b n3).resolve_left hcon
    by_cases hb : τ b = b
    · rw [hb] at e2; exact hcon e2
    · exact n2 ((cov b hb).2 a hba)
  have mod : ∀ a b, τ a ≠ τ b → (T a b ↔ T (τ a) (τ b)) := by
    intro a b hab
    refine ⟨fun h => ?_, mod1 a b hab⟩
    by_contra hcon
    exact hT.asymm _ _ h (mod1 b a hab.symm ((hT.total _ _ hab).resolve_left hcon))
  -- the part of the payoff of a head outside its group is zero
  have bal0 : ∀ u, τ u = u → ∑ c, sg T τ u c = 0 := by
    intro u hu
    have e1 : ∀ b, q b * S T u b = (if τ b = u then q b * S T u b else 0)
        + q b * (if τ b = u then 0 else S T u b) := by
      intro b; split_ifs <;> ring
    have e2 : ∑ b, (if τ b = u then q b * S T u b else 0) = 3 * t := by
      have e3 := h2 u (mem_univ _) hu
      by_cases hp : π u = u
      · rw [ite_eq_left hp] at e3
        rw [sum_eq_single u, ite_eq_left hu, S_self]
        · linarith
        · intro b _ hb
          refine ite_eq_right fun h => hb ?_
          rcases fib u b (by rw [h, hu]) with h | h
          · exact h
          · rw [h, hp]
        · simp
      · rw [ite_eq_right hp] at e3
        have hs : S T u (π u) = 1 := S_beats hT (by
          have h4 : τ (π u) = u := by rw [tp, hu]
          have := cov (π u) (by rw [h4]; exact Ne.symm hp)
          rw [h4] at this; exact this.1)
        rw [← sum_subset (subset_univ {u, π u}), sum_pair (Ne.symm hp), ite_eq_left hu, tp, ite_eq_left hu, S_self, hs]
        · linarith
        · intro b _ hb
          refine ite_eq_right fun h => hb ?_
          rcases fib u b (by rw [h, hu]) with h | h <;> simp [h]
    have e4 := hpay u
    rw [hu] at e4
    rw [sum_congr rfl fun b _ => e1 b, sum_add_distrib, e2] at e4
    have e5 := pair_sum pp qq (fun b => if τ b = u then 0 else S T u b) (fun b => by
      simp only [tp]
      split_ifs with h
      · rfl
      · have r1 := row u (π b) (by rw [hu, tp]; exact Ne.symm h)
        have r2 := row u b (by rw [hu]; exact Ne.symm h)
        rw [hu, tp] at r1; rw [hu] at r2; rw [r1, r2])
    have e6 : ∑ b, (if τ b = u then 0 else S T u b) = 0 := by
      have : t * ∑ b, (if τ b = u then 0 else S T u b) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left ht.ne'
    have e7 : ((∑ c, sg T τ u c : ℤ) : ℝ) = 0 := by
      rw [← e6, Int.cast_sum]
      refine sum_congr rfl fun b _ => ?_
      by_cases h : τ b = u
      · rw [ite_eq_left h, sg_same (by rw [h, hu])]; norm_num
      · have h' : τ b ≠ τ u := by rwa [hu]
        have hub : u ≠ b := by rintro rfl; exact h hu
        rw [ite_eq_right h]
        by_cases h5 : T u b
        · rw [S_beats hT h5, sg_out h' h5]; norm_num
        · rw [neg u b (hu ▸ unc u) ((hT.total _ _ hub).resolve_left h5), sg_in h' h5]; norm_num
    exact_mod_cast e7
  have bal : ∀ u, ∑ c, sg T τ u c = 0 := by
    intro u
    rw [← bal0 (τ u) (tt u)]
    refine sum_congr rfl fun c _ => ?_
    by_cases h : τ c = τ u
    · rw [sg_same h, sg_same (by rw [tt, h])]
    · have h' : τ c ≠ τ (τ u) := by rwa [tt]
      have e := mod u c (Ne.symm h)
      have e' := mod (τ u) c (Ne.symm h')
      rw [tt] at e'
      by_cases h5 : T u c
      · rw [sg_out h h5, sg_out h' (e'.2 (e.1 h5))]
      · rw [sg_in h h5, sg_in h' (fun h6 => h5 (e.2 (e'.1 h6)))]
  have pne0 : ∀ u, τ u = u → π u ≠ u := by
    intro u hu hp
    have e1 : ∀ c, ∃ k : ℤ, sg T τ u c = 2 * k - 1 + (if c = u then 1 else 0) := by
      intro c
      by_cases h : c = u
      · exact ⟨0, by rw [sg_same (by rw [h]), ite_eq_left h]; norm_num⟩
      · have : τ c ≠ τ u := fun h' => h (by rcases fib u c h' with h' | h'; exacts [h', by rw [h', hp]])
        by_cases h5 : T u c
        · exact ⟨1, by rw [sg_out this h5, ite_eq_right h]; norm_num⟩
        · exact ⟨0, by rw [sg_in this h5, ite_eq_right h]; norm_num⟩
    choose k hk using e1
    have e2 := bal u
    rw [sum_congr rfl fun c _ => hk c, sum_add_distrib, sum_sub_distrib, ← mul_sum] at e2
    simp only [sum_const, card_univ, sum_ite_eq', mem_univ, ite_true, nsmul_eq_mul, mul_one] at e2
    obtain ⟨r, hr⟩ := hm
    rw [hr] at e2
    push_cast at e2
    omega
  refine ⟨pp, fun b hb => ?_, tp, tt, fib, cov, mod, bal⟩
  have : τ b = b := by
    rcases fib b (τ b) (tt b) with h | h
    · exact h
    · rw [h, hb]
  exact pne0 b this hb

/-- against an adversary with full support: a reply better than `3/m`, or the tournament is special -/
lemma reply_full [Fintype C] (hT : IsTournament T) (hm : 4 ≤ Fintype.card C) (he : Even (Fintype.card C))
    {q : C → ℝ} (hq : ∀ b, 0 < q b) (hq1 : ∑ b, q b = 1) :
    (∃ a, 3 / (Fintype.card C : ℝ) < ∑ b, q b * gain T a b) ∨ ∃ τ π, Special T τ π := by
  classical
  have hm' : (4 : ℝ) ≤ Fintype.card C := by exact_mod_cast hm
  have h31 : 3 / (Fintype.card C : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  by_cases hw : ∃ w, ∀ b, b ≠ w → T w b
  · obtain ⟨w, hw⟩ := hw
    exact Or.inl ⟨w, lt_of_lt_of_le h31 (payoff_one (fun b => (hq b).le) hq1 w fun b _ => hw b)⟩
  by_cases hcon : ∃ a, 3 / (Fintype.card C : ℝ) < ∑ b, q b * gain T a b
  · exact Or.inl hcon
  right
  push Not at hcon
  obtain ⟨τ, hτ, hle, hS⟩ := peelS hT hq (1 / (Fintype.card C : ℝ)) _ univ le_rfl (fun _ _ _ _ => mem_univ _)
  have e : ∑ b : C, (6 * (1 / (Fintype.card C : ℝ)) * q b - 3 * (1 / (Fintype.card C : ℝ)) ^ 2)
      = 3 / (Fintype.card C : ℝ) := by
    rw [sum_sub_distrib, ← mul_sum, hq1, sum_const, card_univ, nsmul_eq_mul]
    have : (Fintype.card C : ℝ) ≠ 0 := by linarith
    field_simp; ring
  rw [e] at hle hS
  have pay : ∀ c, ∑ b, q b * S T (τ c) b ≤ 3 / (Fintype.card C : ℝ) := fun c =>
    (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
      (S_le_gain id hT (reach_of_adm hT hw (hτ c (mem_univ _)).2) b) (hq b).le).trans (hcon (τ c))
  have e2 : ∑ a, ∑ b, q a * q b * S T (τ a) b = ∑ a, q a * ∑ b, q b * S T (τ a) b := by
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
  have up : ∑ a, q a * ∑ b, q b * S T (τ a) b ≤ 3 / (Fintype.card C : ℝ) := by
    calc _ ≤ ∑ a, q a * (3 / (Fintype.card C : ℝ)) :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (pay a) (hq a).le
      _ = _ := by rw [← sum_mul, hq1, one_mul]
  rw [e2] at hle hS
  rcases hS with hS | ⟨π, hπ⟩
  · linarith
  refine ⟨τ, π, special_of_tight hT he (by positivity) hπ fun c => ?_⟩
  have z : ∑ a, q a * (3 / (Fintype.card C : ℝ) - ∑ b, q b * S T (τ a) b) = 0 := by
    have : ∑ a, q a * (3 / (Fintype.card C : ℝ) - ∑ b, q b * S T (τ a) b)
        = 3 / (Fintype.card C : ℝ) - ∑ a, q a * ∑ b, q b * S T (τ a) b := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hq1, one_mul]
    rw [this]; linarith
  have z1 := (sum_eq_zero_iff_of_nonneg fun a _ => mul_nonneg (hq a).le (sub_nonneg.2 (pay a))).1 z c (mem_univ _)
  have z2 := (mul_eq_zero.1 z1).resolve_left (hq c).ne'
  rw [show 3 * (1 / (Fintype.card C : ℝ)) = 3 / (Fintype.card C : ℝ) by ring]
  linarith

end dist

section special
variable {C : Type*} [Fintype C] {T : C → C → Prop} {τ π : C → C}

/-- the candidates outside the pair of `u` that `u` beats, and those that beat `u` -/
lemma Special.card_out [DecidableEq C] [DecidableRel T] (h : Special T τ π) (u : C) :
    2 * (univ.filter (fun c => τ c ≠ τ u ∧ T u c)).card + 2 = Fintype.card C := by
  have e : ∀ c, sg T τ u c
      = 2 * (if τ c ≠ τ u ∧ T u c then 1 else 0) - 1 + ((if c = u then 1 else 0) + (if c = π u then 1 else 0)) := by
    intro c
    by_cases h1 : τ c = τ u
    · rw [sg_same h1, ite_eq_right (fun h2 => h2.1 h1)]
      rcases h.fib u c h1 with h2 | h2
      · rw [ite_eq_left h2, ite_eq_right (by rw [h2]; exact (h.pne u).symm)]; norm_num
      · rw [ite_eq_left h2, ite_eq_right (by rw [h2]; exact h.pne u)]; norm_num
    · have n1 : c ≠ u := by rintro rfl; exact h1 rfl
      have n2 : c ≠ π u := by rintro rfl; exact h1 (h.tp u)
      rw [ite_eq_right n1, ite_eq_right n2]
      by_cases h5 : T u c
      · rw [sg_out h1 h5, ite_eq_left ⟨h1, h5⟩]; norm_num
      · rw [sg_in h1 h5, ite_eq_right (fun h2 => h5 h2.2)]; norm_num
  have h1 := h.bal u
  rw [sum_congr rfl fun c _ => e c, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_boole] at h1
  simp only [sum_const, card_univ, sum_ite_eq', mem_univ, ite_true, nsmul_eq_mul, mul_one] at h1
  have : (2 * ((univ.filter (fun c => τ c ≠ τ u ∧ T u c)).card : ℤ) + 2 = Fintype.card C) := by linarith
  exact_mod_cast this


end special

section votes

/-- some voter in `Q` ranks `a` above `b` -/
def Gq {N C : Type*} (rank : N → C → ℕ) (Q : Finset N) (a b : C) : Prop := ∃ w ∈ Q, rank w a < rank w b

variable {N C : Type*} [Fintype N] [Fintype C] {rank : N → C → ℕ}

omit [Fintype N] [Fintype C] in
lemma walk_cost {d : N → C → ℝ} (hd : IsConsistentMetric rank d) {Q : Finset N} {o : C} {r : ℝ}
    (hQ : ∀ v ∈ Q, d v o ≤ r) : ∀ (k : ℕ) (a : C), Walk (Gq rank Q) k a o → ∀ v ∈ Q, d v a ≤ (1 + 2 * (k : ℝ)) * r
  | 0, a, h, v, hv => by
    have h : a = o := h
    subst h; have := hQ v hv; push_cast; linarith
  | k + 1, a, ⟨z, ⟨w, hw, hlt⟩, h⟩, v, hv => by
    have h1 := hd.2.1 v w a o
    have h2 := hd.2.2 w a z hlt
    have h3 := walk_cost hd hQ k z h w hw
    have h4 := hQ v hv
    have h5 := hQ w hw
    push_cast; linarith


omit [Fintype C] in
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

end votes

section rules

/-- the majority relation: strictly more voters rank `a` above `b` than `b` above `a` -/
def SMaj {N C : Type*} [Fintype N] (rank : N → C → ℕ) (a b : C) : Prop :=
  (univ.filter (fun v => rank v b < rank v a)).card < (univ.filter (fun v => rank v a < rank v b)).card

/-- Some rule that sees only the majority relation has median distortion at most `D`. -/
def MedianAchievable (C : Type) [Fintype C] (D : ℝ) : Prop :=
  ∃ f : (C → C → Prop) → C → ℝ, (∀ R, IsLottery (f R)) ∧
    ∀ (N : Type) [Fintype N] [Nonempty N] (rank : N → C → ℕ), (∀ v, Function.Injective (rank v)) →
      ∀ d, IsConsistentMetric rank d → ∀ med, IsMedianCost d med →
        ∀ o, ∑ c, f (SMaj rank) c * med c ≤ D * med o

/-- Some rule that sees only the majority relation has distortion at most `D` for the total distance. -/
def TotalAchievable (C : Type) [Fintype C] (D : ℝ) : Prop :=
  ∃ f : (C → C → Prop) → C → ℝ, (∀ R, IsLottery (f R)) ∧
    ∀ (N : Type) [Fintype N] [Nonempty N] (rank : N → C → ℕ), (∀ v, Function.Injective (rank v)) →
      ∀ d, IsConsistentMetric rank d →
        ∀ o, ∑ c, f (SMaj rank) c * ∑ v, d v c ≤ D * ∑ v, d v o

/-- some lottery has expected path bound at most `D` against every optimum `o` in the tournament `T` -/
def TSol {C : Type*} [Fintype C] (T : C → C → Prop) (D : ℝ) : Prop :=
  ∃ p : C → ℝ, IsLottery p ∧ ∀ o, (∀ c, p c ≠ 0 → ∃ k, Walk T k c o) ∧ ∑ c, p c * (1 + 2 * (dst T c o : ℝ)) ≤ D

end rules

section above
variable {N C : Type*} [Fintype N] [Fintype C] {rank : N → C → ℕ} {T : C → C → Prop}

/-- every arrow of `T` has at least half of the voters behind it -/
def Half (rank : N → C → ℕ) (T : C → C → Prop) : Prop :=
  ∀ a b, T a b → Fintype.card N ≤ 2 * (univ.filter (fun v => rank v a < rank v b)).card

omit [Fintype C] in
lemma Half.meet (h : Half rank T) {Q : Finset N} (hQ : Fintype.card N < 2 * Q.card) :
    ∀ a b, T a b → Gq rank Q a b := by
  classical
  intro a b hab
  by_contra hcon
  have hdis : Disjoint Q (univ.filter (fun v => rank v a < rank v b)) := by
    rw [disjoint_left]
    intro v hv hv2
    exact hcon ⟨v, hv, (mem_filter.1 hv2).2⟩
  have h1 := card_le_univ (Q ∪ univ.filter (fun v => rank v a < rank v b))
  rw [card_union_of_disjoint hdis] at h1
  have := h a b hab
  omega

lemma median_of_tsol {D : ℝ} {p : C → ℝ} (hp : IsLottery p)
    (h : ∀ o, (∀ c, p c ≠ 0 → ∃ k, Walk T k c o) ∧ ∑ c, p c * (1 + 2 * (dst T c o : ℝ)) ≤ D)
    (hT : Half rank T) {d : N → C → ℝ} (hd : IsConsistentMetric rank d) {med : C → ℝ}
    (hmed : IsMedianCost d med) (o : C) : ∑ c, p c * med c ≤ D * med o := by
  classical
  have ho := (hmed o).1
  simp only [Set.mem_ofPred_eq] at ho
  have hr0 : 0 ≤ med o := by
    have : (univ.filter (fun v => d v o ≤ med o)).Nonempty := by
      rw [← card_pos]; omega
    obtain ⟨v, hv⟩ := this
    exact (hd.1 v o).trans (mem_filter.1 hv).2
  have hc : ∀ c, p c * med c ≤ p c * (1 + 2 * (dst T c o : ℝ)) * med o := by
    intro c
    by_cases h0 : p c = 0
    · rw [h0]; simp
    have h3 := walk_cost hd (r := med o) (o := o) (fun v hv => (mem_filter.1 hv).2) _ c
      ((dst_walk ((h o).1 c h0)).mono (hT.meet ho))
    have h4 : med c ≤ (1 + 2 * (dst T c o : ℝ)) * med o := by
      refine (hmed c).2 ?_
      simp only [Set.mem_ofPred_eq]
      refine lt_of_lt_of_le ho (Nat.mul_le_mul_left 2 (card_le_card fun v hv => ?_))
      exact mem_filter.2 ⟨mem_univ _, h3 v hv⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h4 (hp.1 c)
  refine (sum_le_sum fun c _ => hc c).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (h o).2 hr0

omit [Fintype C] in
lemma walk_sum (hT : Half rank T) {d : N → C → ℝ} (hd : IsConsistentMetric rank d) (o : C) :
    ∀ (k : ℕ) (a : C), Walk T k a o → ∑ v, d v a ≤ (1 + 2 * (k : ℝ)) * ∑ v, d v o
  | 0, a, h => by
    have h : a = o := h
    subst h; simp
  | k + 1, a, ⟨z, hz, h⟩ => by
    have h1 := walk_sum hT hd o k z h
    have h2 := step_sum hT hd.1 hd.2.1 hd.2.2 o hz
    push_cast; linarith

lemma total_of_tsol {D : ℝ} {p : C → ℝ} (hp : IsLottery p)
    (h : ∀ o, (∀ c, p c ≠ 0 → ∃ k, Walk T k c o) ∧ ∑ c, p c * (1 + 2 * (dst T c o : ℝ)) ≤ D)
    (hT : Half rank T) {d : N → C → ℝ} (hd : IsConsistentMetric rank d) (o : C) :
    ∑ c, p c * ∑ v, d v c ≤ D * ∑ v, d v o := by
  have hr0 : 0 ≤ ∑ v, d v o := sum_nonneg fun v _ => hd.1 v o
  have hc : ∀ c, p c * ∑ v, d v c ≤ p c * (1 + 2 * (dst T c o : ℝ)) * ∑ v, d v o := by
    intro c
    by_cases h0 : p c = 0
    · rw [h0]; simp
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (walk_sum hT hd o _ c (dst_walk ((h o).1 c h0))) (hp.1 c)
  refine (sum_le_sum fun c _ => hc c).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (h o).2 hr0

/-- a relation with ties broken by a numbering of the candidates -/
noncomputable def brk (R : C → C → Prop) (a b : C) : Prop :=
  a ≠ b ∧ (R a b ∨ (¬ R b a ∧ Fintype.equivFin C a < Fintype.equivFin C b))

omit [Fintype C] in
lemma votes_add (hr : ∀ v, Function.Injective (rank v)) {a b : C} (hab : a ≠ b) :
    (univ.filter (fun v => rank v a < rank v b)).card + (univ.filter (fun v => rank v b < rank v a)).card
      = Fintype.card N := by
  classical
  have h1 : univ.filter (fun v => rank v b < rank v a) = univ.filter (fun v => ¬ rank v a < rank v b) := by
    ext v
    have : rank v a ≠ rank v b := fun h => hab (hr v h)
    simp only [mem_filter, mem_univ, true_and]; omega
  rw [h1, card_filter_add_card_filter_not, card_univ]

lemma brk_tournament (rank : N → C → ℕ) : IsTournament (brk (SMaj rank)) := by
  have asym : ∀ x y, SMaj rank x y → ¬ SMaj rank y x := fun x y h h' => lt_asymm h h'
  constructor
  · rintro a b ⟨-, h⟩ ⟨-, h'⟩
    rcases h with h | ⟨h, h2⟩ <;> rcases h' with h' | ⟨h', h2'⟩
    · exact asym _ _ h h'
    · exact h' h
    · exact h h'
    · exact lt_asymm h2 h2'
  · intro a b hab
    have hne : Fintype.equivFin C a ≠ Fintype.equivFin C b := fun h => hab ((Fintype.equivFin C).injective h)
    unfold brk
    by_cases h1 : SMaj rank a b
    · exact Or.inl ⟨hab, Or.inl h1⟩
    by_cases h2 : SMaj rank b a
    · exact Or.inr ⟨hab.symm, Or.inl h2⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl ⟨hab, Or.inr ⟨h2, h⟩⟩
    · exact Or.inr ⟨hab.symm, Or.inr ⟨h1, h⟩⟩

lemma brk_half (hr : ∀ v, Function.Injective (rank v)) : Half rank (brk (SMaj rank)) := by
  rintro a b ⟨hab, h⟩
  have h1 := votes_add hr hab
  unfold SMaj at h
  rcases h with h | ⟨h, _⟩ <;> omega

end above

section below
variable {C : Type*} [Fintype C]

/-- numbering of the candidates -/
noncomputable def nr (c : C) : ℕ := (Fintype.equivFin C c).val

lemma nr_lt (c : C) : nr c < Fintype.card C := (Fintype.equivFin C c).isLt

lemma nr_inj {a b : C} (h : nr a = nr b) : a = b := (Fintype.equivFin C).injective (Fin.ext h)

/-- comparison of two-digit numbers -/
lemma lex {m x y s t : ℕ} (hs : s < m) (ht : t < m) : x * m + s < y * m + t ↔ x < y ∨ (x = y ∧ s < t) := by
  constructor
  · intro h
    rcases lt_trichotomy x y with h1 | h1 | h1
    · exact Or.inl h1
    · subst h1; exact Or.inr ⟨rfl, by omega⟩
    · have : (y + 1) * m ≤ x * m := Nat.mul_le_mul_right m h1
      rw [add_mul] at this; omega
  · rintro (h | ⟨rfl, h⟩)
    · have : (x + 1) * m ≤ y * m := Nat.mul_le_mul_right m h
      rw [add_mul] at this; omega
    · omega

/-- base ranking: by layers, then by number -/
noncomputable def base (h : C → ℕ) (c : C) : ℕ := h c * Fintype.card C + nr c

lemma base_lt {h : C → ℕ} {a b : C} : base h a < base h b ↔ h a < h b ∨ (h a = h b ∧ nr a < nr b) :=
  lex (nr_lt a) (nr_lt b)

lemma base_inj (h : C → ℕ) : Function.Injective (base h) := by
  intro a b hab
  rcases lt_trichotomy (h a) (h b) with h1 | h1 | h1
  · exact absurd hab (base_lt.2 (Or.inl h1)).ne
  · unfold base at hab; rw [h1] at hab; exact nr_inj (by omega)
  · exact absurd hab (base_lt.2 (Or.inl h1)).ne'

/-- an upper bound for all positions -/
noncomputable def top (h : C → ℕ) : ℕ := ∑ c, base h c + 2

lemma base_top (h : C → ℕ) (c : C) : base h c + 2 ≤ top h := by
  have := single_le_sum (f := base h) (fun c _ => Nat.zero_le _) (mem_univ c)
  unfold top; omega

/-- first position of the layer `min (h a) (h b)` -/
noncomputable def cut (h : C → ℕ) (x : C × C) : ℕ := min (h x.1) (h x.2) * Fintype.card C

lemma cut_lt (h : C → ℕ) (x : C × C) (c : C) : base h c < cut h x ↔ h c < min (h x.1) (h x.2) := by
  have h1 := nr_lt c
  have := lex (x := h c) (y := min (h x.1) (h x.2)) h1 (show 0 < Fintype.card C by omega)
  rw [add_zero] at this
  unfold base cut
  rw [this]; omega

lemma cut_le (h : C → ℕ) (x : C × C) : cut h x ≤ base h x.1 ∧ cut h x ≤ base h x.2 := by
  constructor <;> (rw [← not_lt, cut_lt]; omega)

/-- arrows between equal or neighbouring layers -/
def Near (T : C → C → Prop) (h : C → ℕ) (x : C × C) : Prop := T x.1 x.2 ∧ h x.2 ≤ h x.1 + 1

open Classical in
/-- first voter of the pair for the arrow `x`: base ranking with `x.1, x.2` pulled up to the cut -/
noncomputable def r1 (T : C → C → Prop) (h : C → ℕ) (x : C × C) (c : C) : ℕ :=
  if Near T h x then
    if c = x.1 then cut h x else if c = x.2 then cut h x + 1 else if base h c < cut h x then base h c else base h c + 2
  else base h c

open Classical in
/-- second voter: the reverse of the first, except that `x.1` stays above `x.2` -/
noncomputable def r2 (T : C → C → Prop) (h : C → ℕ) (x : C × C) (c : C) : ℕ :=
  if Near T h x then
    if c = x.1 then top h - (cut h x + 1) else if c = x.2 then top h - cut h x
    else if base h c < cut h x then top h - base h c else top h - (base h c + 2)
  else top h - base h c

variable {T : C → C → Prop} {h : C → ℕ}

lemma r1_inj (hT : IsTournament T) (x : C × C) : Function.Injective (r1 T h x) := by
  classical
  intro a b hab
  have hi := base_inj h
  unfold r1 at hab
  by_cases hn : Near T h x
  · have hne := hT.ne hn.1
    simp only [hn, ite_true] at hab
    by_contra hcon
    have h1 : base h a ≠ base h b := fun e => hcon (hi e)
    split_ifs at hab <;> first | omega | (apply hcon; simp_all)
  · simp only [hn, ite_false] at hab; exact hi hab

lemma r2_inj (hT : IsTournament T) (x : C × C) : Function.Injective (r2 T h x) := by
  classical
  intro a b hab
  have hi := base_inj h
  have ta := base_top h a
  have tb := base_top h b
  have t1 := base_top h x.1
  have c1 := (cut_le h x).1
  unfold r2 at hab
  by_cases hn : Near T h x
  · have hne := hT.ne hn.1
    simp only [hn, ite_true] at hab
    by_contra hcon
    have h1 : base h a ≠ base h b := fun e => hcon (hi e)
    split_ifs at hab <;> first | omega | (apply hcon; simp_all)
  · simp only [hn, ite_false] at hab; exact hi (by omega)

open Classical in
/-- votes of one pair of voters -/
lemma pair_votes (hT : IsTournament T) (x : C × C) {a b : C} (hab : T a b) :
    ((if r1 T h x b < r1 T h x a then 1 else 0) + (if r2 T h x b < r2 T h x a then 1 else 0))
        + (if x = (a, b) then (if Near T h (a, b) then 2 else 0) else 0)
      ≤ (if r1 T h x a < r1 T h x b then 1 else 0) + (if r2 T h x a < r2 T h x b then 1 else 0) := by
  have hne := hT.ne hab
  have h1 : base h a ≠ base h b := fun e => hne (base_inj h e)
  have ta := base_top h a
  have tb := base_top h b
  have t1 := base_top h x.1
  have c1 := (cut_le h x).1
  by_cases hn : Near T h x
  · obtain ⟨u, w⟩ := x
    have huw := hT.ne hn.1
    simp only at huw t1 c1
    simp only [r1, r2, hn, ite_true]
    by_cases e1 : a = u
    · subst e1
      by_cases e2 : b = w
      · subst e2
        simp only [hn, ite_true, hne.symm, ite_false]
        split_ifs <;> omega
      · have e3 : ¬ ((a, w) = (a, b)) := fun e => e2 (Prod.ext_iff.1 e).2.symm
        simp only [e2, e3, hne.symm, ite_true, ite_false]
        split_ifs <;> omega
    · have e3 : ¬ ((u, w) = (a, b)) := fun e => e1 (Prod.ext_iff.1 e).1.symm
      by_cases e4 : a = w
      · subst e4
        have e5 : b ≠ u := by rintro rfl; exact hT.asymm _ _ hab hn.1
        simp only [e1, e3, e5, hne.symm, ite_true, ite_false]
        split_ifs <;> omega
      · simp only [e1, e3, e4, ite_false]
        split_ifs <;> omega
  · have e3 : (if x = (a, b) then (if Near T h (a, b) then 2 else 0) else 0) = 0 := by
      by_cases e : x = (a, b)
      · subst e; simp [hn]
      · simp [e]
    rw [e3]
    simp only [r1, r2, hn, ite_false]
    split_ifs <;> omega

/-- all voters: some voters `B`, and two for every pair of candidates -/
noncomputable def vote {B : Type*} (T : C → C → Prop) (h : C → ℕ) (rB : B → C → ℕ) : B ⊕ ((C × C) ⊕ (C × C)) → C → ℕ
  | .inl v => rB v
  | .inr (.inl x) => r1 T h x
  | .inr (.inr x) => r2 T h x

lemma vote_inj {B : Type*} (hT : IsTournament T) {rB : B → C → ℕ} (hB : ∀ v, Function.Injective (rB v)) :
    ∀ v, Function.Injective (vote T h rB v)
  | .inl v => hB v
  | .inr (.inl x) => r1_inj hT x
  | .inr (.inr x) => r2_inj hT x

lemma vote_card {B : Type*} [Fintype B] (rB : B → C → ℕ) (a b : C) :
    (univ.filter (fun v => vote T h rB v a < vote T h rB v b)).card
      = (univ.filter (fun v => rB v a < rB v b)).card + ((∑ x, if r1 T h x a < r1 T h x b then 1 else 0)
        + ∑ x, if r2 T h x a < r2 T h x b then 1 else 0) := by
  rw [card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, card_filter]; rfl

/-- the majority relation of these voters is `T` -/
lemma vote_maj {B : Type*} [Fintype B] (hT : IsTournament T) (rB : B → C → ℕ)
    (hB : ∀ a b, T a b →
      (h b ≤ h a + 1 → (univ.filter (fun v => rB v b < rB v a)).card ≤ (univ.filter (fun v => rB v a < rB v b)).card + 1) ∧
      (h a + 2 ≤ h b → (univ.filter (fun v => rB v b < rB v a)).card < (univ.filter (fun v => rB v a < rB v b)).card)) :
    SMaj (vote T h rB) = T := by
  classical
  have key : ∀ a b, T a b → SMaj (vote T h rB) a b := by
    intro a b hab
    have hs := sum_le_sum fun x (_ : x ∈ (univ : Finset (C × C))) => pair_votes (h := h) hT x hab
    rw [sum_add_distrib, sum_ite_eq' univ (a, b), ite_eq_left (mem_univ _), sum_add_distrib, sum_add_distrib] at hs
    obtain ⟨h1, h2⟩ := hB a b hab
    unfold SMaj
    rw [vote_card, vote_card]
    by_cases hf : h b ≤ h a + 1
    · have := h1 hf
      rw [ite_eq_left ⟨hab, hf⟩] at hs
      omega
    · have := h2 (by omega)
      omega
  funext a b
  refine propext ⟨fun hab => ?_, key a b⟩
  have hne : a ≠ b := by rintro rfl; exact lt_irrefl _ hab
  exact (hT.total a b hne).resolve_right fun h' => lt_asymm hab (key b a h')

end below

section elections
variable {C : Type} [Fintype C] {T : C → C → Prop} {h : C → ℕ}

lemma vote_med (hT : IsTournament T) (hl : ∀ a b, T a b → h a ≤ h b + 1) {o : C} (h0 : h o = 0)
    (h1 : ∀ c, h c = 0 → c = o) :
    ∃ (N : Type) (_ : Fintype N) (_ : Nonempty N) (rank : N → C → ℕ) (d : N → C → ℝ),
      (∀ v, Function.Injective (rank v)) ∧ SMaj rank = T ∧ IsConsistentMetric rank d ∧
        IsMedianCost d (fun c => 2 * h c + 1) := by
  classical
  have hm : SMaj (vote T h (fun _ : Unit => base h)) = T := by
    refine vote_maj hT _ fun a b hab => ⟨fun _ => ?_, fun hf => ?_⟩
    · have := card_le_univ (univ.filter (fun _ : Unit => base h b < base h a))
      rw [Fintype.card_unit] at this; omega
    · have e1 : base h a < base h b := base_lt.2 (Or.inl (by omega))
      rw [filter_false_of_mem (fun _ _ => by omega), filter_true_of_mem (fun _ _ => e1)]
      simp
  let Q : Finset (Unit ⊕ ((C × C) ⊕ (C × C))) := univ.disjSum (univ.disjSum ∅)
  have hQ : Q.card = 1 + Fintype.card (C × C) := by
    simp only [Q, card_disjSum, card_univ, Fintype.card_unit, card_empty, add_zero]
  have hN : Fintype.card (Unit ⊕ ((C × C) ⊕ (C × C))) = 1 + (Fintype.card (C × C) + Fintype.card (C × C)) := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit]
  obtain ⟨d, hd, hmed⟩ := layer_metric (vote T h (fun _ : Unit => base h)) o h Q (by omega) (by omega) h1 h0 (by
      rintro (v | x | x) hv b c hbc
      · exact base_lt.2 (Or.inl (by omega))
      · change r1 T h x b < r1 T h x c
        have e1 : base h b < base h c := base_lt.2 (Or.inl (by omega))
        unfold r1
        by_cases hn : Near T h x
        · have l1 := hl _ _ hn.1
          have l2 := hn.2
          have c1 := cut_lt h x b
          have c2 := cut_lt h x c
          simp only [hn, ite_true]
          by_cases eb : b = x.1
          · have n1 : c ≠ x.1 := by rintro rfl; rw [eb] at hbc; omega
            have n2 : c ≠ x.2 := by rintro rfl; rw [eb] at hbc; omega
            have n3 : ¬ base h c < cut h x := by rw [c2]; rw [eb] at hbc; omega
            simp only [eb, n1, n2, n3, ite_true, ite_false]; omega
          · by_cases eb2 : b = x.2
            · have n1 : c ≠ x.1 := by rintro rfl; rw [eb2] at hbc; omega
              have n2 : c ≠ x.2 := by rintro rfl; rw [eb2] at hbc; omega
              have n3 : ¬ base h c < cut h x := by rw [c2]; rw [eb2] at hbc; omega
              simp only [eb, n1, n2, n3, ite_false]
              rw [ite_eq_left eb2]; omega
            · by_cases ec : c = x.1
              · have n3 : base h b < cut h x := by rw [c1]; rw [ec] at hbc; omega
                simp only [eb, eb2, ec, n3, ite_true, ite_false]
              · by_cases ec2 : c = x.2
                · have n3 : base h b < cut h x := by rw [c1]; rw [ec2] at hbc; omega
                  simp only [eb, eb2, ec, n3, ite_true, ite_false]
                  rw [ite_eq_left ec2]; omega
                · simp only [eb, eb2, ec, ec2, ite_false]
                  split_ifs <;> omega
        · simp only [hn, ite_false]; exact e1
      · simp [Q] at hv) (by
      intro c
      refine ⟨.inl (), by simp [Q], fun c' hc' => ?_⟩
      change base h c ≤ base h c' at hc'
      by_contra hcon
      exact absurd (base_lt.2 (Or.inl (not_le.1 hcon))) (not_lt.2 hc'))
  exact ⟨_, inferInstance, ⟨.inl ()⟩, vote T h (fun _ : Unit => base h), d,
    vote_inj hT (fun _ => base_inj h), hm, hd, hmed⟩

/-- first big group: layers in the order `0, 2, 1, 4, 3, …`; second: `1, 0, 3, 2, …`, reversed inside a layer -/
noncomputable def big (h : C → ℕ) (K : ℕ) : Fin K ⊕ Fin K → C → ℕ
  | .inl _, c => (if h c = 0 then 0 else if h c % 2 = 0 then h c - 1 else h c + 1) * Fintype.card C + nr c
  | .inr _, c => (if h c % 2 = 0 then h c + 1 else h c - 1) * Fintype.card C + (Fintype.card C - 1 - nr c)

lemma big_one {K : ℕ} (v : Fin K) (a b : C) : big h K (.inl v) a < big h K (.inl v) b ↔
    ((if h a = 0 then 0 else if h a % 2 = 0 then h a - 1 else h a + 1) <
      (if h b = 0 then 0 else if h b % 2 = 0 then h b - 1 else h b + 1)) ∨ (h a = h b ∧ nr a < nr b) := by
  unfold big
  rw [lex (nr_lt a) (nr_lt b)]
  refine or_congr Iff.rfl (and_congr ⟨fun e => ?_, fun e => by rw [e]⟩ Iff.rfl)
  by_cases e1 : h a = 0 <;> by_cases e2 : h b = 0 <;> by_cases e3 : h a % 2 = 0 <;> by_cases e4 : h b % 2 = 0 <;>
    simp only [e1, e2, e3, e4, ite_true, ite_false] at e <;> omega

lemma big_two {K : ℕ} (v : Fin K) (a b : C) : big h K (.inr v) a < big h K (.inr v) b ↔
    ((if h a % 2 = 0 then h a + 1 else h a - 1) < (if h b % 2 = 0 then h b + 1 else h b - 1)) ∨
      (h a = h b ∧ nr b < nr a) := by
  have ha := nr_lt a
  have hb := nr_lt b
  unfold big
  rw [lex (by omega) (by omega)]
  refine or_congr Iff.rfl (and_congr ?_ (by omega))
  split_ifs <;> omega

lemma big_inj (h : C → ℕ) (K : ℕ) : ∀ v, Function.Injective (big h K v) := by
  rintro (v | v) a b hab
  · by_contra hne
    have hn : nr a ≠ nr b := fun e => hne (nr_inj e)
    have h1 := (big_one (h := h) v a b).not.1 (by omega)
    have h2 := (big_one (h := h) v b a).not.1 (by omega)
    push Not at h1 h2
    have : h a = h b := by
      have e1 := h1.1; have e2 := h2.1
      split_ifs at e1 e2 <;> omega
    have := h1.2 this; have := h2.2 (by omega); omega
  · by_contra hne
    have hn : nr a ≠ nr b := fun e => hne (nr_inj e)
    have h1 := (big_two (h := h) v a b).not.1 (by omega)
    have h2 := (big_two (h := h) v b a).not.1 (by omega)
    push Not at h1 h2
    have : h a = h b := by
      have e1 := h1.1; have e2 := h2.1
      split_ifs at e1 e2 <;> omega
    have := h1.2 this; have := h2.2 (by omega); omega

lemma big_card (h : C → ℕ) (K : ℕ) (a b : C) :
    (univ.filter (fun v => big h K v a < big h K v b)).card
      = K * (if ((if h a = 0 then 0 else if h a % 2 = 0 then h a - 1 else h a + 1) <
          (if h b = 0 then 0 else if h b % 2 = 0 then h b - 1 else h b + 1)) ∨ (h a = h b ∧ nr a < nr b) then 1 else 0)
        + K * (if ((if h a % 2 = 0 then h a + 1 else h a - 1) < (if h b % 2 = 0 then h b + 1 else h b - 1)) ∨
      (h a = h b ∧ nr b < nr a) then 1 else 0) := by
  classical
  rw [card_filter, Fintype.sum_sum_type]
  simp only [big_one, big_two, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- distances of Frank and Lederer -/
def fld (h : C → ℕ) (M K : ℕ) : (Fin K ⊕ Fin K) ⊕ ((C × C) ⊕ (C × C)) → C → ℕ
  | .inl (.inl _), c => h c + h c % 2
  | .inl (.inr _), c => h c + 1 - h c % 2
  | .inr _, _ => M

lemma vote_tot (hT : IsTournament T) (hl : ∀ a b, T a b → h a ≤ h b + 1) {K : ℕ} (hK : 1 ≤ K) :
    ∃ (N : Type) (_ : Fintype N) (_ : Nonempty N) (rank : N → C → ℕ) (d : N → C → ℝ),
      (∀ v, Function.Injective (rank v)) ∧ SMaj rank = T ∧ IsConsistentMetric rank d ∧
        ∀ c, ∑ v, d v c = K * (2 * h c + 1) + ((2 * ∑ c, h c + 2) * (2 * Fintype.card (C × C)) : ℕ) := by
  classical
  have hm : SMaj (vote T h (big h K)) = T := by
    refine vote_maj hT _ fun a b hab => ?_
    have hne : nr a ≠ nr b := fun e => hT.ne hab (nr_inj e)
    rw [big_card, big_card]
    constructor
    · intro hf
      have hf2 := hl a b hab
      split_ifs <;> omega
    · intro hf
      split_ifs <;> omega
  set M := 2 * ∑ c, h c + 2 with hM
  have hs : ∀ c, h c ≤ ∑ c, h c := fun c => single_le_sum (f := h) (fun c _ => Nat.zero_le _) (mem_univ c)
  refine ⟨_, inferInstance, ⟨.inl (.inl ⟨0, hK⟩)⟩, vote T h (big h K), fun v c => (fld h M K v c : ℝ),
    vote_inj hT (big_inj h K), hm, ⟨fun v c => Nat.cast_nonneg _, fun v w a b => ?_, fun v a b hab => ?_⟩, fun c => ?_⟩
  · have ha := hs a; have hb := hs b
    have : fld h M K v a ≤ fld h M K v b + fld h M K w b + fld h M K w a := by
      rcases v with (v | v) | v <;> rcases w with (w | w) | w <;> simp only [fld] <;> omega
    beta_reduce
    exact_mod_cast this
  · have : fld h M K v a ≤ fld h M K v b := by
      rcases v with (v | v) | v
      · have := (big_one v a b).1 hab
        simp only [fld]
        rcases this with e | ⟨e, -⟩
        · split_ifs at e <;> omega
        · rw [e]
      · have := (big_two v a b).1 hab
        simp only [fld]
        rcases this with e | ⟨e, -⟩
        · split_ifs at e <;> omega
        · rw [e]
      · exact le_rfl
    beta_reduce
    exact_mod_cast this
  · have : ∑ v, fld h M K v c = K * (2 * h c + 1) + M * (2 * Fintype.card (C × C)) := by
      have e1 : ∑ v : Fin K, fld h M K (.inl (.inl v)) c = K * (h c + h c % 2) := by
        change ∑ _v : Fin K, (h c + h c % 2) = _
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      have e2 : ∑ v : Fin K, fld h M K (.inl (.inr v)) c = K * (h c + 1 - h c % 2) := by
        change ∑ _v : Fin K, (h c + 1 - h c % 2) = _
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      have e3 : ∑ v : (C × C) ⊕ (C × C), fld h M K (.inr v) c = M * (2 * Fintype.card (C × C)) := by
        change ∑ _v : (C × C) ⊕ (C × C), M = _
        rw [sum_const, card_univ, Fintype.card_sum, smul_eq_mul]; ring
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, e1, e2, e3, ← mul_add,
        show h c + h c % 2 + (h c + 1 - h c % 2) = 2 * h c + 1 by omega]
    rw [← Nat.cast_sum, this]; push_cast; ring

end elections

section equivalence
variable {C : Type} [Fintype C]

/-- what both kinds of rules give for every tournament and every system of layers -/
lemma tsol_of_layers {T : C → C → Prop} {D : ℝ} {p : C → ℝ} (hp : IsLottery p)
    (H : ∀ (o : C) (h : C → ℕ), h o = 0 → (∀ c, h c = 0 → c = o) → (∀ a b, T a b → h a ≤ h b + 1) →
      ∑ c, p c * (2 * h c + 1) ≤ D) : TSol T D := by
  classical
  refine ⟨p, hp, fun o => ?_⟩
  -- layers: distance to `o`, and `L` for candidates that do not reach `o`
  let g : ℕ → C → ℕ := fun L c => if ∃ k, Walk T k c o then dst T c o else dst T c o + (L + ∑ c, dst T c o + 1)
  have hle : ∀ c, dst T c o ≤ ∑ c, dst T c o := fun c =>
    single_le_sum (f := fun c => dst T c o) (fun c _ => Nat.zero_le _) (mem_univ c)
  have hun : ∀ c, (¬ ∃ k, Walk T k c o) → dst T c o = 0 := fun c hc => by unfold dst; rw [dite_eq_right hc]
  have hg : ∀ L, ∑ c, p c * (2 * (g L c : ℝ) + 1) ≤ D := by
    intro L
    refine H o (g L) ?_ ?_ ?_
    · have : ∃ k, Walk T k o o := ⟨0, rfl⟩
      simp only [g, ite_eq_left this]
      exact Nat.le_zero.1 (dst_le (k := 0) rfl)
    · intro c hc
      by_cases hr : ∃ k, Walk T k c o
      · simp only [g, ite_eq_left hr] at hc
        have := dst_walk hr
        rw [hc] at this; exact this
      · simp only [g, ite_eq_right hr] at hc; omega
    · intro a b hab
      by_cases hb : ∃ k, Walk T k b o
      · have h1 : Walk T (dst T b o + 1) a o := ⟨b, hab, dst_walk hb⟩
        have ha : ∃ k, Walk T k a o := ⟨_, h1⟩
        simp only [g, ite_eq_left hb, ite_eq_left ha]
        exact dst_le h1
      · have := hle a
        have := hun a
        simp only [g, ite_eq_right hb]
        split_ifs with ha
        · omega
        · have := hun a ha; have := hun b hb; omega
  have hzero : ∀ c, p c ≠ 0 → ∃ k, Walk T k c o := by
    intro c hc
    by_contra hr
    have hpos : 0 < p c := lt_of_le_of_ne (hp.1 c) hc.symm
    obtain ⟨L, hL⟩ := exists_nat_gt (D / p c)
    rw [div_lt_iff₀ hpos] at hL
    have h1 := single_le_sum (f := fun c => p c * (2 * (g L c : ℝ) + 1))
      (fun c _ => mul_nonneg (hp.1 c) (by positivity)) (mem_univ c)
    have h2 : (L : ℝ) ≤ 2 * (g L c : ℝ) + 1 := by
      have : L ≤ 2 * g L c + 1 := by simp only [g, ite_eq_right hr]; omega
      exact_mod_cast this
    have h3 := hg L
    have h4 := mul_le_mul_of_nonneg_left h2 hpos.le
    beta_reduce at h1
    nlinarith
  refine ⟨hzero, le_trans (le_of_eq (sum_congr rfl fun c _ => ?_)) (hg 0)⟩
  by_cases h0 : p c = 0
  · rw [h0]; simp
  · have e : g 0 c = dst T c o := by simp only [g, ite_eq_left (hzero c h0)]
    rw [e]; ring

/-- **Theorem 1 for the median.** -/
theorem median_iff [Nonempty C] {D : ℝ} :
    MedianAchievable C D ↔ ∀ T : C → C → Prop, IsTournament T → TSol T D := by
  classical
  constructor
  · rintro ⟨f, hf, H⟩ T hT
    refine tsol_of_layers (hf T) fun o h h0 h1 hl => ?_
    obtain ⟨N, _, _, rank, d, hr, hm, hd, hmed⟩ := vote_med hT hl h0 h1
    have := H N rank hr d hd _ hmed o
    rw [hm] at this
    simpa [h0] using this
  · intro H
    obtain ⟨c₀⟩ := ‹Nonempty C›
    refine ⟨fun R => if h : IsTournament (brk R) then (H _ h).choose else Pi.single c₀ 1, fun R => ?_, ?_⟩
    · dsimp only
      split_ifs with h
      · exact (H _ h).choose_spec.1
      · refine ⟨fun c => ?_, by simp⟩
        by_cases hc : c = c₀
        · subst hc; simp
        · simp [hc]
    · intro N _ _ rank hr d hd med hmed o
      have hT := brk_tournament rank
      simp only [dite_eq_left hT]
      exact median_of_tsol (H _ hT).choose_spec.1 (H _ hT).choose_spec.2 (brk_half hr) hd hmed o

/-- **Theorem 1 for the total distance.** -/
theorem total_iff [Nonempty C] {D : ℝ} :
    TotalAchievable C D ↔ ∀ T : C → C → Prop, IsTournament T → TSol T D := by
  classical
  constructor
  · rintro ⟨f, hf, H⟩ T hT
    refine tsol_of_layers (hf T) fun o h h0 h1 hl => ?_
    by_contra hcon
    push Not at hcon
    set X := ∑ c, f T c * (2 * (h c : ℝ) + 1) with hX
    set R : ℝ := (((2 * ∑ c, h c + 2) * (2 * Fintype.card (C × C)) : ℕ) : ℝ) with hR
    obtain ⟨K, hK⟩ := exists_nat_gt ((D - 1) * R / (X - D))
    have hpos : 0 < X - D := by linarith
    have hK' : (D - 1) * R / (X - D) < ((K + 1 : ℕ) : ℝ) := hK.trans (by push_cast; linarith)
    rw [div_lt_iff₀ hpos] at hK'
    obtain ⟨N, _, _, rank, d, hr, hm, hd, htot⟩ := vote_tot hT hl (K := K + 1) (by omega)
    have := H N rank hr d hd o
    rw [hm] at this
    simp only [htot, h0] at this
    rw [← hR] at this
    have e : ∑ c, f T c * (((K + 1 : ℕ) : ℝ) * (2 * (h c : ℝ) + 1) + R) = ((K + 1 : ℕ) : ℝ) * X + R := by
      have e1 : ∀ c, f T c * (((K + 1 : ℕ) : ℝ) * (2 * (h c : ℝ) + 1) + R)
          = ((K + 1 : ℕ) : ℝ) * (f T c * (2 * (h c : ℝ) + 1)) + f T c * R := fun c => by ring
      simp only [e1, sum_add_distrib, ← mul_sum, ← sum_mul, (hf T).2, one_mul, hX]
    rw [e] at this
    push_cast at this hK'
    nlinarith
  · intro H
    obtain ⟨c₀⟩ := ‹Nonempty C›
    refine ⟨fun R => if h : IsTournament (brk R) then (H _ h).choose else Pi.single c₀ 1, fun R => ?_, ?_⟩
    · dsimp only
      split_ifs with h
      · exact (H _ h).choose_spec.1
      · refine ⟨fun c => ?_, by simp⟩
        by_cases hc : c = c₀
        · subst hc; simp
        · simp [hc]
    · intro N _ _ rank hr d hd o
      have hT := brk_tournament rank
      simp only [dite_eq_left hT]
      exact total_of_tsol (H _ hT).choose_spec.1 (H _ hT).choose_spec.2 (brk_half hr) hd o

end equivalence

section values
variable {C : Type*} [Fintype C] {T : C → C → Prop}

lemma TSol.mono {D D' : ℝ} (h : TSol T D) (hD : D ≤ D') : TSol T D' := by
  obtain ⟨p, hp, h⟩ := h
  exact ⟨p, hp, fun o => ⟨(h o).1, (h o).2.trans hD⟩⟩

/-- lower bound by averaging over the optimum with weights `w`; `h o c` is at most the distance from `c` to `o` -/
lemma lower_avg (h : C → C → ℕ) (h0 : ∀ o, h o o = 0) (hl : ∀ o a b, T a b → h o a ≤ h o b + 1)
    (w : C → ℝ) (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1) {V : ℝ} (hV : ∀ c, V ≤ ∑ o, w o * (2 * h o c + 1))
    {D : ℝ} (hD : TSol T D) : V ≤ D := by
  obtain ⟨p, hp, H⟩ := hD
  have hwalk : ∀ (o : C) (k : ℕ) (a : C), Walk T k a o → h o a ≤ k := by
    intro o k
    induction k with
    | zero => intro a ha; have ha : a = o := ha; rw [ha, h0]
    | succ k ih => rintro a ⟨z, hz, h⟩; have := hl o a z hz; have := ih z h; omega
  have key : ∀ o, ∑ c, p c * (2 * (h o c : ℝ) + 1) ≤ D := by
    intro o
    refine le_trans (sum_le_sum fun c _ => ?_) (H o).2
    by_cases hc : p c = 0
    · rw [hc]; simp
    · have h1 : (h o c : ℝ) ≤ dst T c o := by exact_mod_cast hwalk o _ c (dst_walk ((H o).1 c hc))
      exact mul_le_mul_of_nonneg_left (by linarith) (hp.1 c)
  calc V = ∑ c, p c * V := by rw [← sum_mul, hp.2, one_mul]
    _ ≤ ∑ c, p c * ∑ o, w o * (2 * (h o c : ℝ) + 1) := sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hV c) (hp.1 c)
    _ = ∑ o, w o * ∑ c, p c * (2 * (h o c : ℝ) + 1) := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun o _ => sum_congr rfl fun c _ => by ring
    _ ≤ ∑ o, w o * D := sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (key o) (hw o)
    _ = D := by rw [← sum_mul, hw1, one_mul]

/-- expected cost and expected payoff -/
lemma cost_gain {p : C → ℝ} (hp1 : ∑ c, p c = 1) (o : C) :
    ∑ c, p c * (1 + 2 * (dst T c o : ℝ)) = 4 - ∑ c, p c * gain T c o := by
  have : ∀ c, p c * (1 + 2 * (dst T c o : ℝ)) = 4 * p c - p c * gain T c o := by
    intro c; unfold gain; ring
  simp only [this, sum_sub_distrib, ← mul_sum, hp1, mul_one]

lemma reach_walk (hT : IsTournament T) {a : C} (ha : Reach T a) (b : C) : ∃ k, Walk T k a b := by
  by_cases h1 : a = b
  · exact ⟨0, h1⟩
  by_cases h2 : T a b
  · exact ⟨1, Walk.one h2⟩
  by_cases h3 : Cov T b a
  · obtain ⟨y, z, haz, hzy, hyo⟩ := ha b h3
    exact ⟨3, Walk.three haz hzy hyo⟩
  · have hba : T b a := (hT.total a b h1).resolve_left h2
    have : ∃ z, T a z ∧ ¬ T b z := by
      by_contra hcon
      push Not at hcon
      exact h3 ⟨hba, hcon⟩
    obtain ⟨z, haz, hoz⟩ := this
    have hzo : z ≠ b := by rintro rfl; exact h2 haz
    exact ⟨2, Walk.two haz ((hT.total z b hzo).resolve_right hoz)⟩

/-- the lottery of the key lemma -/
lemma key_lottery (hT : IsTournament T) (hm : 3 ≤ Fintype.card C) :
    ∃ p : C → ℝ, IsLottery p ∧ (∀ a, p a ≠ 0 → Reach T a) ∧
      ∀ o, 3 / (Fintype.card C : ℝ) ≤ ∑ a, p a * S T a o := by
  have : Nonempty C := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨p, hp0, hp1, hpA, hp⟩ := minimax {a | Reach T a}
    (fun a b => S T a b - 3 / (Fintype.card C : ℝ)) (by
      intro q hq hq1
      obtain ⟨a, ha, h⟩ := exists_reply hT hm hq hq1
      refine ⟨a, ha, ?_⟩
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hq1]
      linarith)
  refine ⟨p, ⟨hp0, hp1⟩, fun a ha => by_contra fun h => ha (hpA a h), fun o => ?_⟩
  have h4 := hp o
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp1] at h4
  linarith

/-- the bound `4 - 3/m` for every tournament -/
theorem tsol_upper (hT : IsTournament T) (hm : 3 ≤ Fintype.card C) : TSol T (4 - 3 / (Fintype.card C : ℝ)) := by
  obtain ⟨p, hp, hr, h⟩ := key_lottery hT hm
  refine ⟨p, hp, fun o => ⟨fun c hc => reach_walk hT (hr c hc) o, ?_⟩⟩
  rw [cost_gain hp.2]
  have : ∑ a, p a * S T a o ≤ ∑ a, p a * gain T a o := by
    refine sum_le_sum fun a _ => ?_
    by_cases ha : p a = 0
    · rw [ha]; simp
    · exact mul_le_mul_of_nonneg_left (S_le_gain id hT (hr a ha) o) (hp.1 a)
  linarith [h o]

/-- a candidate that beats everybody -/
lemma tsol_winner {w : C} (hw : ∀ b, b ≠ w → T w b) : TSol T 3 := by
  classical
  refine ⟨Pi.single w 1, ⟨fun c => ?_, by simp⟩, fun o => ⟨fun c hc => ?_, ?_⟩⟩
  · by_cases h : c = w
    · subst h; simp
    · simp [h]
  · have : c = w := by by_contra h; simp [h] at hc
    subst this
    by_cases h : o = c
    · exact ⟨0, h.symm⟩
    · exact ⟨1, Walk.one (hw o h)⟩
  · rw [sum_eq_single w (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same, one_mul]
    have : dst T w o ≤ 1 := by
      by_cases h : o = w
      · exact (dst_le (k := 0) h.symm).trans (by norm_num)
      · exact dst_le (Walk.one (hw o h))
    have : (dst T w o : ℝ) ≤ 1 := by exact_mod_cast this
    linarith

/-- a tournament that is not strongly connected -/
lemma tsol_top (hT : IsTournament T) (hm : 4 ≤ Fintype.card C) {b₀ a₀ : C} (hab : ¬ ∃ k, Walk T k a₀ b₀) :
    TSol T (4 - 3 / ((Fintype.card C : ℝ) - 1)) := by
  classical
  have hm' : (4 : ℝ) ≤ Fintype.card C := by exact_mod_cast hm
  have h31 : 3 / ((Fintype.card C : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  let X : C → Prop := fun x => ∃ k, Walk T k x b₀
  have hXb : X b₀ := ⟨0, rfl⟩
  have hM : ∀ a b, X a → ¬ X b → T a b := by
    rintro x y ⟨k, hk⟩ hy
    exact (hT.total x y (by rintro rfl; exact hy ⟨k, hk⟩)).resolve_right fun h => hy ⟨k + 1, x, h, hk⟩
  let Y := {b : C // X b}
  have hYc : Fintype.card Y < Fintype.card C := Fintype.card_subtype_lt (x := a₀) hab
  have hTY : IsTournament (fun a b : Y => T a b) :=
    ⟨fun a b => hT.asymm _ _, fun a b h => hT.total _ _ fun e => h (Subtype.ext e)⟩
  by_cases h3 : 3 ≤ Fintype.card Y
  · obtain ⟨p, hp, hr, hS⟩ := key_lottery hTY h3
    have hsum : ∀ f : C → ℝ, ∑ b, (if h : X b then p ⟨b, h⟩ else 0) * f b = ∑ b : Y, p b * f b := by
      intro f
      rw [← sum_filter_add_sum_filter_not univ X, sum_subtype (univ.filter X) (p := X) (by simp),
        sum_eq_zero (s := univ.filter (fun b => ¬ X b)), add_zero]
      · exact sum_congr rfl fun b _ => by rw [dite_eq_left b.2]
      · intro b hb; rw [dite_eq_right (mem_filter.1 hb).2, zero_mul]
    have h1 : ∑ b, (if h : X b then p ⟨b, h⟩ else 0) = 1 := by
      have := hsum (fun _ => 1); simp only [mul_one] at this; rw [this, hp.2]
    have hwalk : ∀ (k : ℕ) (a b : Y), Walk (fun a b : Y => T a b) k a b → Walk T k a b := by
      intro k
      induction k with
      | zero => intro a b h; exact congrArg Subtype.val h
      | succ k ih => rintro a b ⟨z, hz, h⟩; exact ⟨z, hz, ih z b h⟩
    refine ⟨fun b => if h : X b then p ⟨b, h⟩ else 0, ⟨fun b => ?_, h1⟩, fun o => ⟨fun c hc => ?_, ?_⟩⟩
    · dsimp only; split_ifs
      · exact hp.1 _
      · exact le_rfl
    · by_cases hXc : X c
      · simp only [dite_eq_left hXc] at hc
        by_cases ho : X o
        · obtain ⟨k, hk⟩ := reach_walk hTY (hr _ hc) ⟨o, ho⟩
          exact ⟨k, hwalk k _ _ hk⟩
        · exact ⟨1, Walk.one (hM c o hXc ho)⟩
      · simp only [dite_eq_right hXc] at hc; exact absurd rfl hc
    · rw [cost_gain h1, hsum]
      have hYc' : (Fintype.card Y : ℝ) ≤ (Fintype.card C : ℝ) - 1 := by
        have : ((Fintype.card Y + 1 : ℕ) : ℝ) ≤ Fintype.card C := by exact_mod_cast hYc
        push_cast at this; linarith
      have h3' : (3 : ℝ) ≤ Fintype.card Y := by exact_mod_cast h3
      by_cases ho : X o
      · have h5 := hS ⟨o, ho⟩
        have h6 : ∑ a : Y, p a * S (fun a b : Y => T a b) a ⟨o, ho⟩ ≤ ∑ a : Y, p a * gain T a o := by
          refine sum_le_sum fun a _ => ?_
          by_cases ha : p a = 0
          · rw [ha]; simp
          · exact mul_le_mul_of_nonneg_left (S_le_gain (fun y : Y => (y : C)) hTY (hr a ha) ⟨o, ho⟩) (hp.1 a)
        have := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 3 by norm_num) (by linarith) hYc'
        linarith
      · have h6 : ∑ a : Y, p a * 1 ≤ ∑ a : Y, p a * gain T a o := by
          refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hp.1 a)
          exact le_trans (by norm_num) (gain_ge (Walk.one (hM a o a.2 ho)))
        simp only [mul_one, hp.2] at h6
        linarith
  · obtain ⟨w, hw⟩ : ∃ w, ∀ b, b ≠ w → T w b := by
      by_cases hw : ∀ b, X b → b ≠ b₀ → T b₀ b
      · refine ⟨b₀, fun b hb => ?_⟩
        by_cases hXb' : X b
        · exact hw b hXb' hb
        · exact hM b₀ b hXb hXb'
      · push Not at hw
        obtain ⟨y, hy, hyx, hxy⟩ := hw
        refine ⟨y, fun b hby => ?_⟩
        by_cases hXb' : X b
        · by_cases hbx : b = b₀
          · subst hbx; exact (hT.total y b hyx).resolve_right hxy
          · exfalso
            apply h3
            have : ({⟨b₀, hXb⟩, ⟨y, hy⟩, ⟨b, hXb'⟩} : Finset Y).card = 3 := by
              rw [card_eq_three]
              exact ⟨_, _, _, fun e => hyx (Subtype.ext_iff.1 e).symm, fun e => hbx (Subtype.ext_iff.1 e).symm,
                fun e => hby (Subtype.ext_iff.1 e).symm, rfl⟩
            rw [← this]; exact card_le_univ _
        · exact hM y b hy hXb'
    exact (tsol_winner hw).mono (by linarith)

/-- in a special tournament the number of candidates is not divisible by four -/
lemma Special.not_four {τ π : C → C} [DecidableEq C] (h : Special T τ π) (u : C) :
    ¬ 4 ∣ Fintype.card C := by
  classical
  have h1 := h.card_out u
  have h2 : ((univ.filter (fun c => τ c ≠ τ u ∧ T u c)).card : ZMod 2) = 0 := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_involution (fun c _ => π c) (fun c _ => by simp only [Nat.cast_one]; decide)
      (fun c _ _ => h.pne c) (fun c hc => ?_) (fun c _ => h.pp c)
    simp only [mem_filter, mem_univ, true_and] at hc ⊢
    have hne : τ (π c) ≠ τ u := by rw [h.tp]; exact hc.1
    refine ⟨hne, ?_⟩
    rw [h.mod u (π c) hne.symm, h.tp]
    exact (h.mod u c hc.1.symm).1 hc.2
  rw [ZMod.natCast_eq_zero_iff] at h2
  omega

/-- one bound below `4 - 3/m` for a tournament on `m` candidates, `4 ∣ m` -/
lemma tsol_strict (hT : IsTournament T) (hm : 0 < Fintype.card C) (h4 : 4 ∣ Fintype.card C) :
    ∃ D : ℝ, D < 4 - 3 / (Fintype.card C : ℝ) ∧ TSol T D := by
  classical
  have hm4 : 4 ≤ Fintype.card C := Nat.le_of_dvd hm h4
  have he : Even (Fintype.card C) := by obtain ⟨k, hk⟩ := h4; exact ⟨2 * k, by omega⟩
  have hne : Nonempty C := Fintype.card_pos_iff.1 hm
  have hm' : (4 : ℝ) ≤ Fintype.card C := by exact_mod_cast hm4
  by_cases hS : ∀ a b, ∃ k, Walk T k a b
  swap
  · push Not at hS
    obtain ⟨a, b, hab⟩ := hS
    refine ⟨_, ?_, tsol_top hT hm4 (a₀ := a) (b₀ := b) (by push Not; exact hab)⟩
    have := div_lt_div_of_pos_left (show (0 : ℝ) < 3 by norm_num) (show (0 : ℝ) < Fintype.card C - 1 by linarith)
      (show (Fintype.card C : ℝ) - 1 < Fintype.card C by linarith)
    linarith
  obtain ⟨p, hp, hp1, hpg⟩ := minimax_strict (fun a b => gain T a b - 3 / (Fintype.card C : ℝ)) (by
    intro q hq hq1
    have ex : ∀ a, ∑ b, q b * (gain T a b - 3 / (Fintype.card C : ℝ))
        = ∑ b, q b * gain T a b - 3 / (Fintype.card C : ℝ) := by
      intro a; simp only [mul_sub, sum_sub_distrib, ← sum_mul, hq1, one_mul]
    by_cases hzero : ∃ z, q z = 0
    · obtain ⟨a, ha⟩ := reply_zero hT hm4 hq hq1 hzero
      exact ⟨a, by rw [ex]; linarith⟩
    · push Not at hzero
      rcases reply_full hT hm4 he (fun b => lt_of_le_of_ne (hq b) (hzero b).symm) hq1 with ⟨a, ha⟩ | ⟨τ, π, h⟩
      · exact ⟨a, by rw [ex]; linarith⟩
      · exact absurd h4 (h.not_four hne.some))
  have ex : ∀ b, ∑ a, p a * (gain T a b - 3 / (Fintype.card C : ℝ))
      = ∑ a, p a * gain T a b - 3 / (Fintype.card C : ℝ) := by
    intro b; simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp1, one_mul]
  simp only [ex] at hpg
  obtain ⟨b₀, -, hb₀⟩ := (univ : Finset C).exists_min_image (fun b => ∑ a, p a * gain T a b) univ_nonempty
  refine ⟨4 - ∑ a, p a * gain T a b₀, by linarith [hpg b₀], p, ⟨hp, hp1⟩, fun o => ⟨fun c _ => hS c o, ?_⟩⟩
  rw [cost_gain hp1]
  linarith [hb₀ o (mem_univ _)]

/-- one bound below `4 - 3/m` for all tournaments -/
lemma all_strict (hm : 0 < Fintype.card C) (h4 : 4 ∣ Fintype.card C) :
    ∃ D : ℝ, D < 4 - 3 / (Fintype.card C : ℝ) ∧ ∀ T : C → C → Prop, IsTournament T → TSol T D := by
  classical
  have key : ∀ T : C → C → Prop, ∃ D : ℝ, D < 4 - 3 / (Fintype.card C : ℝ) ∧ (IsTournament T → TSol T D) := by
    intro T
    by_cases hT : IsTournament T
    · obtain ⟨D, h1, h2⟩ := tsol_strict hT hm h4
      exact ⟨D, h1, fun _ => h2⟩
    · exact ⟨4 - 3 / (Fintype.card C : ℝ) - 1, by linarith, fun h => absurd h hT⟩
  choose D hD hsol using key
  obtain ⟨T₁, -, hmax⟩ := (univ : Finset (C → C → Prop)).exists_max_image D univ_nonempty
  exact ⟨D T₁, hD T₁, fun T hT => (hsol T hT).mono (hmax T (mem_univ _))⟩

end values

section transport
variable {C C' : Type*} [Fintype C] [Fintype C']

/-- lower bound for candidates that are only counted: `T'` is a tournament on a model `C'` -/
lemma lower_model (e : C ≃ C') {T' : C' → C' → Prop} (hT' : IsTournament T') (h : C' → C' → ℕ)
    (h0 : ∀ o, h o o = 0) (hl : ∀ o a b, T' a b → h o a ≤ h o b + 1)
    (w : C' → ℝ) (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1) {V : ℝ} (hV : ∀ c, V ≤ ∑ o, w o * (2 * h o c + 1))
    {D : ℝ} (hD : ∀ T : C → C → Prop, IsTournament T → TSol T D) : V ≤ D := by
  refine lower_avg (T := fun a b => T' (e a) (e b)) (fun o c => h (e o) (e c)) (fun o => h0 _)
    (fun o a b hab => hl _ _ _ hab) (fun o => w (e o)) (fun o => hw _) ?_ (fun c => ?_)
    (hD _ ⟨fun a b => hT'.asymm _ _, fun a b hab => hT'.total _ _ fun h => hab (e.injective h)⟩)
  · rw [e.sum_comp w]; exact hw1
  · exact (hV (e c)).trans (le_of_eq (e.sum_comp (fun o => w o * (2 * (h o (e c) : ℝ) + 1))).symm)

end transport

section cyclic

lemma pos_anti (k : ℕ) {a b : Fin (2 * k + 1)} (h : a ≠ b) : pos k a b + pos k b a = 2 * k + 1 := by
  have := a.isLt; have := b.isLt
  have hne : a.val ≠ b.val := fun e => h (Fin.ext e)
  unfold pos; split_ifs <;> omega

lemma pos_ne (k : ℕ) {a b : Fin (2 * k + 1)} (h : a ≠ b) : 1 ≤ pos k a b := by
  have := a.isLt; have := b.isLt
  have hne : a.val ≠ b.val := fun e => h (Fin.ext e)
  unfold pos; split_ifs <;> omega

/-- the cyclic tournament: `x` beats the next `k` candidates -/
def cycT (k : ℕ) (x y : Fin (2 * k + 1)) : Prop := 1 ≤ pos k x y ∧ pos k x y ≤ k

lemma cycT.ne {k : ℕ} {x y : Fin (2 * k + 1)} (h : cycT k x y) : x ≠ y := by
  rintro rfl; have := h.1; rw [pos_self] at this; omega

lemma cycT_tournament (k : ℕ) : IsTournament (cycT k) := by
  constructor
  · intro a b h h'
    have := pos_anti k h.ne; have := h.2; have := h'.2; omega
  · intro a b hab
    have := pos_anti k hab; have := pos_ne k hab; have := pos_ne k hab.symm
    unfold cycT; omega

/-- distance to `o` from the candidate `s` places after `o` -/
def cl (k s : ℕ) : ℕ := if s = 0 then 0 else if s ≤ k then 2 else 1

lemma cl_step {k : ℕ} (o : Fin (2 * k + 1)) {a b : Fin (2 * k + 1)} (h : cycT k a b) :
    cl k (pos k o a) ≤ cl k (pos k o b) + 1 := by
  by_cases hb : o = b
  · subst hb
    have := pos_anti k h.ne; have := h.2
    rw [pos_self]; unfold cl; split_ifs <;> omega
  · have := pos_ne k hb
    unfold cl; split_ifs <;> omega

lemma sum_cl (k : ℕ) (x y : ℝ) (G : ℕ → ℝ) (h0 : G 0 = x) (h1 : ∀ s, 1 ≤ s → G s = (2 * cl k s + 1) * y) :
    ∑ s ∈ range (2 * k + 1), G s = x + 8 * k * y := by
  rw [show 2 * k + 1 = 1 + (k + k) by ring, sum_range_add, sum_range_add]
  have e1 : ∀ s ∈ range k, G (1 + s) = 5 * y := by
    intro s hs; rw [mem_range] at hs
    rw [h1 _ (by omega)]; unfold cl
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]; push_cast; ring
  have e2 : ∀ s ∈ range k, G (1 + (k + s)) = 3 * y := by
    intro s _
    rw [h1 _ (by omega)]; unfold cl
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]; push_cast; ring
  rw [sum_congr rfl e1, sum_congr rfl e2]
  simp only [sum_const, card_range, nsmul_eq_mul, range_one, sum_singleton, h0]
  ring

/-- odd number of candidates -/
lemma lower_odd {C : Type*} [Fintype C] {k : ℕ} (hC : Fintype.card C = 2 * k + 1) {D : ℝ}
    (hD : ∀ T : C → C → Prop, IsTournament T → TSol T D) : 4 - 3 / (Fintype.card C : ℝ) ≤ D := by
  have hm : (0 : ℝ) < 2 * k + 1 := by positivity
  refine lower_model (Fintype.equivOfCardEq (by rw [hC, Fintype.card_fin]) : C ≃ Fin (2 * k + 1)) (cycT_tournament k)
    (fun o c => cl k (pos k o c)) (fun o => by simp [pos_self, cl]) (fun o a b h => cl_step o h)
    (fun _ => 1 / (2 * k + 1)) (fun _ => by positivity) ?_ (fun c => ?_) hD
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp
  · rw [sum_pos k c (fun s => 1 / (2 * k + 1) * (2 * (cl k s : ℝ) + 1)),
      sum_cl k (1 / (2 * k + 1)) (1 / (2 * k + 1)) _ (by simp [cl]) (fun s _ => by ring), hC]
    push_cast
    refine le_of_eq ?_
    field_simp; ring

/-- pairs in a cyclic tournament; `(x, true)` beats its partner `(x, false)` -/
def pairT (k : ℕ) (x y : Fin (2 * k + 1) × Bool) : Prop :=
  cycT k x.1 y.1 ∨ (x.1 = y.1 ∧ x.2 = true ∧ y.2 = false)

lemma pairT_tournament (k : ℕ) : IsTournament (pairT k) := by
  constructor
  · rintro ⟨a, s⟩ ⟨b, t⟩ (h | ⟨h, h1, h2⟩) (h' | ⟨h', h1', h2'⟩)
    · exact (cycT_tournament k).asymm _ _ h h'
    · exact h.ne h'.symm
    · exact h'.ne h.symm
    · simp only at h1 h2'; rw [h1] at h2'; exact absurd h2' (by decide)
  · rintro ⟨a, s⟩ ⟨b, t⟩ hab
    by_cases h : a = b
    · subst h
      cases s <;> cases t
      · exact absurd rfl hab
      · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
      · exact Or.inl (Or.inr ⟨rfl, rfl, rfl⟩)
      · exact absurd rfl hab
    · rcases (cycT_tournament k).total a b h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)

/-- distances in `pairT` -/
def pl (k : ℕ) (o c : Fin (2 * k + 1) × Bool) : ℕ :=
  if o.1 = c.1 then (if o.2 = c.2 then 0 else if o.2 = true then 3 else 1) else cl k (pos k o.1 c.1)

lemma pl_step (k : ℕ) (o a b : Fin (2 * k + 1) × Bool) (h : pairT k a b) : pl k o a ≤ pl k o b + 1 := by
  obtain ⟨o, r⟩ := o
  obtain ⟨a, s⟩ := a
  obtain ⟨b, t⟩ := b
  rcases h with h | ⟨h, h1, h2⟩
  · simp only at h
    have hab := h.ne
    by_cases e1 : o = a
    · subst e1
      have : cl k (pos k o b) = 2 := by
        have := h.1; have := h.2; unfold cl; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      simp only [pl, ite_true, hab, ite_false, this]
      split_ifs <;> omega
    · by_cases e2 : o = b
      · subst e2
        have := cl_step o h
        rw [pos_self] at this
        simp only [pl, e1, ite_false, ite_true]
        have e0 : cl k 0 = 0 := by simp [cl]
        omega
      · simp only [pl, e1, e2, ite_false]; exact cl_step o h
  · simp only at h h1 h2
    subst h h1 h2
    simp only [pl]
    cases r <;> split_ifs <;> simp_all

/-- `m ≡ 2 (mod 4)` candidates, `m ≥ 6` (for `k = 0` this is the bound `5/2` for two candidates) -/
lemma lower_pairs {C : Type*} [Fintype C] {k : ℕ} (hC : Fintype.card C = 2 * (2 * k + 1)) {D : ℝ}
    (hD : ∀ T : C → C → Prop, IsTournament T → TSol T D) : 4 - 3 / (Fintype.card C : ℝ) ≤ D := by
  have hm : (0 : ℝ) < 2 * k + 1 := by positivity
  refine lower_model (Fintype.equivOfCardEq (by
      rw [hC, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring) : C ≃ Fin (2 * k + 1) × Bool)
    (pairT_tournament k) (pl k) (fun o => by simp [pl]) (pl_step k)
    (fun o => if o.2 = true then 1 / (4 * (2 * k + 1)) else 3 / (4 * (2 * k + 1)))
    (fun o => by split_ifs <;> positivity) ?_ (fun c => ?_) hD
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast; field_simp; norm_num
  · obtain ⟨y, t⟩ := c
    rw [Fintype.sum_prod_type]
    have e : ∀ x : Fin (2 * k + 1), ∑ s : Bool, (if s = true then 1 / (4 * (2 * (k : ℝ) + 1)) else 3 / (4 * (2 * k + 1)))
        * (2 * (pl k (x, s) (y, t) : ℝ) + 1)
        = (fun s : ℕ => if s = 0 then 5 / 2 * (1 / (2 * (k : ℝ) + 1)) else (2 * (cl k s : ℝ) + 1) * (1 / (2 * k + 1)))
          (pos k x y) := by
      intro x
      simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
      by_cases h : x = y
      · subst h
        rw [pos_self]
        cases t <;> simp [pl] <;> field_simp <;> norm_num
      · have := pos_ne k h
        simp only [pl, h, ite_false]
        rw [ite_eq_right (by omega)]
        field_simp; ring
    simp only at e ⊢
    rw [sum_congr rfl fun x _ => e x,
      sum_pos k y (fun s : ℕ => if s = 0 then 5 / 2 * (1 / (2 * (k : ℝ) + 1)) else (2 * (cl k s : ℝ) + 1) * (1 / (2 * k + 1))),
      sum_cl k (5 / 2 * (1 / (2 * k + 1))) (1 / (2 * k + 1)) _ (by simp) (fun s hs => by rw [ite_eq_right (by omega)]), hC]
    push_cast
    refine le_of_eq ?_
    field_simp; ring

end cyclic

section four

lemma cost_walk {m K : ℕ} {T : Fin m → Fin m → Prop} (hK : ∀ a b : Fin m, arc m K a b = true → T a b) {c o : Fin m}
    (hc : cost m K c o ≠ 0) : ∃ k, Walk T k c o ∧ cost m K c o = 1 + 2 * k := by
  unfold cost at hc ⊢
  split_ifs at hc ⊢ with e1 e2 e3 e4
  · exact ⟨0, Fin.ext (by simpa using e1), rfl⟩
  · exact ⟨1, Walk.one (hK _ _ e2), rfl⟩
  · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true] at e3
    obtain ⟨z, hz, h2, h3⟩ := e3
    exact ⟨2, Walk.two (hK c ⟨z, hz⟩ h2) (hK ⟨z, hz⟩ o h3), rfl⟩
  · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true] at e4
    obtain ⟨z, hz, h2, w, hw, h3, h4⟩ := e4
    exact ⟨3, Walk.three (hK c ⟨z, hz⟩ h2) (hK ⟨z, hz⟩ ⟨w, hw⟩ h3) (hK ⟨w, hw⟩ o h4), rfl⟩
  · exact absurd rfl hc

/-- a lottery with integer weights that passes the check for every column -/
lemma leaf {m K num den : ℕ} {T : Fin m → Fin m → Prop} (hK : ∀ a b : Fin m, arc m K a b = true → T a b)
    (hden : 0 < den) (p : List ℕ) (hp : 0 < total m p) (h : ∀ o : Fin m, colOK m num den p K o = true) :
    TSol T ((num : ℝ) / den) := by
  classical
  have htot : (∑ c : Fin m, (p.getD c 0 : ℝ)) = (total m p : ℝ) := by
    rw [total, list_sum_eq]; push_cast; rfl
  have hp' : (0 : ℝ) < total m p := by exact_mod_cast hp
  have hden' : (0 : ℝ) < den := by exact_mod_cast hden
  refine ⟨fun c => (p.getD c 0 : ℝ) / total m p, ⟨fun c => by positivity, ?_⟩, fun o => ?_⟩
  · rw [← sum_div, htot, div_self hp'.ne']
  have hcol := h o
  simp only [colOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne, Nat.ble_eq] at hcol
  obtain ⟨hz, hs⟩ := hcol
  have hne : ∀ c : Fin m, (p.getD c 0 : ℝ) / total m p ≠ 0 → cost m K c o ≠ 0 := by
    intro c hc
    refine (hz c c.isLt).resolve_left fun h0 => hc ?_
    rw [h0]; simp
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨k, hk, -⟩ := cost_walk hK (hne c hc); exact ⟨k, hk⟩
  · rw [list_sum_eq, list_sum_eq] at hs
    have hs' : (∑ c : Fin m, ((p.getD c 0 * cost m K c o : ℕ) : ℝ)) * den ≤ num * total m p := by
      rw [total, list_sum_eq]; exact_mod_cast hs
    have h1 : ∀ c : Fin m, (p.getD c 0 : ℝ) / total m p * (1 + 2 * (dst T c o : ℝ))
        ≤ ((p.getD c 0 * cost m K c o : ℕ) : ℝ) / total m p := by
      intro c
      by_cases hc : (p.getD c 0 : ℝ) / total m p = 0
      · rw [hc, zero_mul]; positivity
      · obtain ⟨k, hk, e⟩ := cost_walk hK (hne c hc)
        have h2 : (dst T c o : ℝ) ≤ k := by exact_mod_cast dst_le hk
        have h3 : (cost m K c o : ℝ) = 1 + 2 * k := by rw [e]; push_cast; ring
        rw [Nat.cast_mul, h3, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) hp'.le
    refine (sum_le_sum fun c _ => h1 c).trans ?_
    rw [← sum_div, div_le_div_iff₀ hp' hden']
    exact hs'

/-- decision tree over the unknown arcs; `l p` = play the lottery `p` -/
inductive Cert where
  | l (p : List ℕ) : Cert
  | n (i j : ℕ) (x y : Cert) : Cert

def Cert.check (m num den : ℕ) : Cert → ℕ → Bool
  | .l p, K => Nat.blt 0 (total m p) && (List.range m).all (fun o => colOK m num den p K o)
  | .n i j x y, K => Nat.blt i m && Nat.blt j m && !(i == j) &&
      (x.check m num den (K ||| 2 ^ (m * i + j)) && y.check m num den (K ||| 2 ^ (m * j + i)))

lemma arc_add {m K i j a b : ℕ} (hj : j < m) (hb : b < m)
    (h : arc m (K ||| 2 ^ (m * i + j)) a b = true) : arc m K a b = true ∨ (a = i ∧ b = j) := by
  unfold arc at h ⊢
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at h
  rcases h with h | h
  · exact Or.inl h
  · right
    have h : m * i + j = m * a + b := by simpa using h
    have h1 : (m * i + j) % m = (m * a + b) % m := by rw [h]
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hb] at h1
    subst h1
    have h2 : m * i = m * a := by omega
    exact ⟨(Nat.eq_of_mul_eq_mul_left (by omega) h2).symm, rfl⟩

lemma tree_sound {m num den : ℕ} {T : Fin m → Fin m → Prop} (hT : IsTournament T) (hden : 0 < den) :
    ∀ (t : Cert) (K : ℕ), t.check m num den K = true →
      (∀ a b : Fin m, arc m K a b = true → T a b) → TSol T ((num : ℝ) / den) := by
  intro t
  induction t with
  | l p =>
    intro K h hK
    simp only [Cert.check, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.blt_eq] at h
    exact leaf hK hden p h.1 fun o => h.2 o o.isLt
  | n i j x y hx hy =>
    intro K h hK
    simp only [Cert.check, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at h
    obtain ⟨⟨⟨hi, hj⟩, hij⟩, h1, h2⟩ := h
    have hne : (⟨i, hi⟩ : Fin m) ≠ ⟨j, hj⟩ := fun e => hij (Fin.ext_iff.1 e)
    rcases hT.total _ _ hne with h3 | h3
    · refine hx _ h1 fun a b hab => ?_
      rcases arc_add hj b.isLt hab with h4 | ⟨h4, h5⟩
      · exact hK a b h4
      · have ea : a = ⟨i, hi⟩ := Fin.ext h4
        have eb : b = ⟨j, hj⟩ := Fin.ext h5
        rw [ea, eb]; exact h3
    · refine hy _ h2 fun a b hab => ?_
      rcases arc_add hi b.isLt hab with h4 | ⟨h4, h5⟩
      · exact hK a b h4
      · have ea : a = ⟨j, hj⟩ := Fin.ext h4
        have eb : b = ⟨i, hi⟩ := Fin.ext h5
        rw [ea, eb]; exact h3

def cert4 : Cert :=
    .n 0 1 (.n 0 2 (.n 0 3 (.l [1,0,0,0]) (.n 1 2 (.n 1 3 (.n 2 3 (.l [3,3,1,2]) (.l [1,1,0,1])) (.n 2 3 (.l [3,1,2,3]) (.l [0,0,0,1])))
    (.n 1 3 (.n 2 3 (.l [3,1,3,2]) (.l [3,2,1,3])) (.n 2 3 (.l [1,0,1,1]) (.l [0,0,0,1]))))) (.n 0 3 (.n 1 2 (.n 1 3 (.n 2 3 (.l [1,1,1,0]) (.l [3,3,2,1]))
    (.n 2 3 (.l [3,2,3,1]) (.l [3,1,2,3]))) (.n 1 3 (.n 2 3 (.l [0,0,1,0]) (.l [3,1,3,2])) (.n 2 3 (.l [0,0,1,0]) (.l [1,0,1,1]))))
    (.n 1 2 (.n 1 3 (.n 2 3 (.l [2,3,3,1]) (.l [2,3,1,3])) (.n 2 3 (.l [1,2,3,3]) (.l [0,0,0,1]))) (.n 1 3 (.n 2 3 (.l [0,0,1,0]) (.l [1,2,3,3]))
    (.n 2 3 (.l [0,0,1,0]) (.l [0,0,0,1])))))) (.n 0 2 (.n 0 3 (.n 1 2 (.n 1 3 (.l [0,1,0,0]) (.n 2 3 (.l [3,3,1,2]) (.l [1,1,0,1])))
    (.n 1 3 (.n 2 3 (.l [1,1,1,0]) (.l [3,3,2,1])) (.n 2 3 (.l [3,2,3,1]) (.l [3,2,1,3])))) (.n 1 2 (.n 1 3 (.l [0,1,0,0]) (.n 2 3 (.l [1,3,2,3])
    (.l [0,0,0,1]))) (.n 1 3 (.n 2 3 (.l [2,3,3,1]) (.l [1,3,2,3])) (.n 2 3 (.l [2,1,3,3]) (.l [0,0,0,1]))))) (.n 0 3 (.n 1 2 (.n 1 3 (.l [0,1,0,0])
    (.n 2 3 (.l [1,3,3,2]) (.l [2,3,1,3]))) (.n 1 3 (.n 2 3 (.l [0,0,1,0]) (.l [1,3,3,2])) (.n 2 3 (.l [0,0,1,0]) (.l [2,1,3,3]))))
    (.n 1 2 (.n 1 3 (.l [0,1,0,0]) (.n 2 3 (.l [0,1,1,1]) (.l [0,0,0,1]))) (.n 1 3 (.n 2 3 (.l [0,0,1,0]) (.l [0,1,1,1])) (.n 2 3 (.l [0,0,1,0])
    (.l [0,0,0,1]))))))

lemma cert4_ok : cert4.check 4 29 9 0 = true := by decide +kernel

lemma upper_four {T : Fin 4 → Fin 4 → Prop} (hT : IsTournament T) : TSol T (29 / 9) := by
  have := tree_sound (num := 29) (den := 9) hT (by norm_num) cert4 0 cert4_ok (fun a b hab => by simp [arc] at hab)
  exact_mod_cast this

/-- the tournament with the largest value on four candidates -/
def T4 (a b : Fin 4) : Prop := (a, b) ∈ [((0 : Fin 4), (3 : Fin 4)), (1, 0), (2, 0), (2, 1), (3, 1), (3, 2)]

instance : DecidableRel T4 := fun a b => by unfold T4; infer_instance

lemma T4_tournament : IsTournament T4 := ⟨by decide, by decide⟩

/-- distances in `T4` -/
def d4 (o c : Fin 4) : ℕ := ![![0, 1, 1, 2], ![2, 0, 1, 1], ![2, 3, 0, 1], ![1, 2, 2, 0]] o c

lemma lower_four {D : ℝ} (hD : ∀ T : Fin 4 → Fin 4 → Prop, IsTournament T → TSol T D) : 29 / 9 ≤ D := by
  refine lower_model (Equiv.refl _) T4_tournament d4 (by decide) (by decide)
    (![3 / 9, 3 / 9, 1 / 9, 2 / 9]) (fun o => ?_) ?_ (fun c => ?_) hD
  · fin_cases o <;> simp <;> norm_num
  · simp [Fin.sum_univ_four]; norm_num
  · fin_cases c <;> simp [Fin.sum_univ_four, d4] <;> norm_num

end four

section final

/-- **Theorem 1.** The median and the total distance lead to the same condition on tournaments. -/
theorem median_iff_total (C : Type) [Fintype C] [Nonempty C] (D : ℝ) :
    MedianAchievable C D ↔ TotalAchievable C D := median_iff.trans total_iff.symm

/-- `4 - 3/m` is achievable for every `m ≥ 3`. -/
theorem achievable (C : Type) [Fintype C] (hm : 3 ≤ Fintype.card C) :
    MedianAchievable C (4 - 3 / (Fintype.card C : ℝ)) ∧ TotalAchievable C (4 - 3 / (Fintype.card C : ℝ)) := by
  have : Nonempty C := Fintype.card_pos_iff.1 (by omega)
  exact ⟨median_iff.2 fun T hT => tsol_upper hT hm, total_iff.2 fun T hT => tsol_upper hT hm⟩

/-- **Theorem 2.** For `m ≥ 3` candidates `4 - 3/m` is the least achievable value if and only if `4` does not divide `m`. -/
theorem optimal_iff (C : Type) [Fintype C] (hm : 3 ≤ Fintype.card C) :
    (IsLeast {D : ℝ | MedianAchievable C D} (4 - 3 / (Fintype.card C : ℝ)) ↔ ¬ 4 ∣ Fintype.card C) ∧
    (IsLeast {D : ℝ | TotalAchievable C D} (4 - 3 / (Fintype.card C : ℝ)) ↔ ¬ 4 ∣ Fintype.card C) := by
  have : Nonempty C := Fintype.card_pos_iff.1 (by omega)
  have key : (∀ D : ℝ, (∀ T : C → C → Prop, IsTournament T → TSol T D) → 4 - 3 / (Fintype.card C : ℝ) ≤ D)
      ↔ ¬ 4 ∣ Fintype.card C := by
    constructor
    · intro H h4
      obtain ⟨D, hD, h⟩ := all_strict (C := C) (by omega) h4
      exact absurd (H D h) (not_le.2 hD)
    · intro h4 D hD
      rcases Nat.even_or_odd' (Fintype.card C) with ⟨j, hj | hj⟩
      · rcases Nat.even_or_odd' j with ⟨k, hk | hk⟩
        · exact absurd ⟨k, by omega⟩ h4
        · exact lower_pairs (k := k) (by rw [hj, hk]) hD
      · exact lower_odd hj hD
  have hA := achievable C hm
  constructor
  · rw [← key]
    exact ⟨fun h D hD => h.2 (median_iff.2 hD), fun h => ⟨hA.1, fun D hD => h D (median_iff.1 hD)⟩⟩
  · rw [← key]
    exact ⟨fun h D hD => h.2 (total_iff.2 hD), fun h => ⟨hA.2, fun D hD => h D (total_iff.1 hD)⟩⟩

/-- Four candidates: the least achievable value is `29/9`. -/
theorem optimal_four : IsLeast {D : ℝ | MedianAchievable (Fin 4) D} (29 / 9) ∧
    IsLeast {D : ℝ | TotalAchievable (Fin 4) D} (29 / 9) :=
  ⟨⟨median_iff.2 fun _ hT => upper_four hT, fun _ hD => lower_four (median_iff.1 hD)⟩,
    ⟨total_iff.2 fun _ hT => upper_four hT, fun _ hD => lower_four (total_iff.1 hD)⟩⟩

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

end final

end OAMD.MajorityOnly
