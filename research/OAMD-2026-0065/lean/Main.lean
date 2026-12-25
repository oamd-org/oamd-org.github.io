import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Median distortion of randomized voting rules with an even number of candidates

Question from Section 8 of arXiv:2612.20914v1. For `m` candidates let `D(m)` be the least median
distortion of a randomized voting rule (the rule sees the rankings only), and let
`evenValue m = 4 - 3/(m-1 + 4(2^(m-1)+1)/(5*2^(m-1)+2))`.

* `even_bounds`     : for every even `m ≥ 4` no rule is better than `evenValue m`, and some rule is strictly better than `4 - 3/m`.
* `optimal_four`    : `D(4) = 29/9`.
* `optimal_six`     : `D(6) = 547/157`.
* `optimal_iff_odd` : for `m ≥ 3` the value `D(m)` is `4 - 3/m` if and only if `m` is odd.
* `evenValue_between` : `evenValue m` lies strictly between `4 - 3/(m-1)` and `4 - 3/m`.

This file needs Mathlib only. The sections `comb`, `metric`, `lower` and the theorems `achievable`, `optimal_odd`
(`D(m) ≤ 4 - 3/m` for all `m ≥ 3`, with equality for odd `m`) repeat proofs of the study OAMD-2026-0039.
-/

open Finset

namespace OAMD.MedianEven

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

/-- Some lottery has median distortion at most `D` for the election `rank`. -/
def Solvable {N C : Type*} [Fintype N] [Fintype C] (rank : N → C → ℕ) (D : ℝ) : Prop :=
  ∃ p : C → ℝ, IsLottery p ∧ ∀ d, IsConsistentMetric rank d → ∀ med, IsMedianCost d med →
      ∀ o, ∑ c, p c * med c ≤ D * med o

/-- Some randomized voting rule for the candidate set `C` has median distortion at most `D`. -/
def Achievable (C : Type) [Fintype C] (D : ℝ) : Prop :=
  ∀ (N : Type) [Fintype N] [Nonempty N] (rank : N → C → ℕ), (∀ v, Function.Injective (rank v)) →
    Solvable rank D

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

variable {N : Type*} [Fintype N] {m : ℕ}

lemma cost_sound {rank : N → Fin m → ℕ} {d : N → Fin m → ℝ} (hd : IsConsistentMetric rank d)
    {Q : Finset N} {o : Fin m} {r : ℝ} (hQ : ∀ v ∈ Q, d v o ≤ r) {K : ℕ}
    (hK : ∀ a b : Fin m, arc m K a b = true → ∃ w ∈ Q, rank w a < rank w b) (c : Fin m)
    (hc : cost m K c o ≠ 0) : ∀ v ∈ Q, d v c ≤ (cost m K c o : ℝ) * r := by
  have step : ∀ (a b : Fin m) (k : ℝ), arc m K a b = true → (∀ v ∈ Q, d v b ≤ k * r) →
      ∀ v ∈ Q, d v a ≤ (k + 2) * r := by
    intro a b k hab hb v hv
    obtain ⟨w, hw, hlt⟩ := hK a b hab
    have h1 := hd.2.1 v w a o
    have h2 := hd.2.2 w a b hlt
    have h3 := hb w hw
    have h4 := hQ v hv
    have h5 := hQ w hw
    linarith
  have h1 : ∀ v ∈ Q, d v o ≤ 1 * r := fun v hv => by linarith [hQ v hv]
  unfold cost at hc ⊢
  split_ifs at hc ⊢ with e1 e2 e3 e4
  · have : c = o := Fin.ext (by simpa using e1)
    subst this; simpa using h1
  · intro v hv
    have := step c o 1 e2 h1 v hv
    push_cast; linarith
  · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true] at e3
    obtain ⟨z, hz, h2, h3⟩ := e3
    intro v hv
    have := step c ⟨z, hz⟩ _ h2 (step ⟨z, hz⟩ o 1 h3 h1) v hv
    push_cast; linarith
  · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true] at e4
    obtain ⟨z, hz, h2, w, hw, h3, h4⟩ := e4
    intro v hv
    have := step c ⟨z, hz⟩ _ h2 (step ⟨z, hz⟩ ⟨w, hw⟩ _ h3 (step ⟨w, hw⟩ o 1 h4 h1)) v hv
    push_cast; linarith
  · exact absurd rfl hc

lemma list_sum_eq (f : ℕ → ℕ) (m : ℕ) : ((List.range m).map f).sum = ∑ c : Fin m, f c := by
  rw [Fin.sum_univ_eq_sum_range]; rfl

/-- A lottery that passes the check for every column solves the election. -/
lemma leaf {rank : N → Fin m → ℕ} {num den : ℕ} (hden : 0 < den) (p : List ℕ) (hp : 0 < total m p)
    (h : ∀ (o : Fin m) (Q : Finset N), Fintype.card N < 2 * Q.card →
      ∃ K, (∀ a b : Fin m, arc m K a b = true → ∃ w ∈ Q, rank w a < rank w b) ∧
        colOK m num den p K o = true) :
    Solvable rank ((num : ℝ) / den) := by
  classical
  have htot : (∑ c : Fin m, (p.getD c 0 : ℝ)) = (total m p : ℝ) := by
    rw [total, list_sum_eq]; push_cast; rfl
  have hp' : (0 : ℝ) < total m p := by exact_mod_cast hp
  have hden' : (0 : ℝ) < den := by exact_mod_cast hden
  refine ⟨fun c => (p.getD c 0 : ℝ) / total m p, ⟨fun c => by positivity, ?_⟩, ?_⟩
  · rw [← sum_div, htot, div_self hp'.ne']
  intro d hd med hmed o
  have ho := (hmed o).1
  simp only [Set.mem_ofPred_eq] at ho
  have hr0 : 0 ≤ med o := by
    have : (univ.filter (fun v => d v o ≤ med o)).Nonempty := by
      rw [← card_pos]; omega
    obtain ⟨v, hv⟩ := this
    exact (hd.1 v o).trans (mem_filter.1 hv).2
  obtain ⟨K, hK, hcol⟩ := h o _ ho
  simp only [colOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne, Nat.ble_eq] at hcol
  obtain ⟨hz, hs⟩ := hcol
  have hmedc : ∀ c : Fin m, (p.getD c 0 : ℝ) * med c ≤ (p.getD c 0 * cost m K c o : ℕ) * med o := by
    intro c
    rcases hz c c.isLt with h0 | h0
    · rw [h0]; simp
    · have h1 := cost_sound hd (r := med o) (o := o) (fun v hv => (mem_filter.1 hv).2) hK c h0
      have h2 : med c ≤ cost m K c o * med o := by
        refine (hmed c).2 ?_
        simp only [Set.mem_ofPred_eq]
        refine lt_of_lt_of_le ho (Nat.mul_le_mul_left 2 (card_le_card fun v hv => ?_))
        exact mem_filter.2 ⟨mem_univ _, h1 v hv⟩
      push_cast
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  rw [list_sum_eq, list_sum_eq] at hs
  have hs' : (∑ c : Fin m, ((p.getD c 0 * cost m K c o : ℕ) : ℝ)) * den ≤ num * total m p := by
    rw [total, list_sum_eq]; exact_mod_cast hs
  have h3 : ∑ c : Fin m, (p.getD c 0 : ℝ) * med c
      ≤ (∑ c : Fin m, ((p.getD c 0 * cost m K c o : ℕ) : ℝ)) * med o := by
    rw [sum_mul]; exact sum_le_sum fun c _ => hmedc c
  have h4 : ∑ c : Fin m, (p.getD c 0 : ℝ) / total m p * med c
      = (∑ c : Fin m, (p.getD c 0 : ℝ) * med c) / total m p := by
    rw [sum_div]; exact sum_congr rfl fun c _ => by ring
  rw [h4, div_le_iff₀ hp']
  refine h3.trans ?_
  have h5 : (∑ c : Fin m, ((p.getD c 0 * cost m K c o : ℕ) : ℝ)) ≤ num / den * total m p := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden']; exact hs'
  nlinarith [mul_le_mul_of_nonneg_right h5 hr0]

/-- at least half of the voters rank `a` above `b` -/
def Maj {C : Type*} (rank : N → C → ℕ) (a b : C) : Prop :=
  Fintype.card N ≤ 2 * (univ.filter (fun v => rank v a < rank v b)).card

lemma maj_total {C : Type*} (rank : N → C → ℕ) (hr : ∀ v, Function.Injective (rank v)) {a b : C}
    (hab : a ≠ b) : Maj rank a b ∨ Maj rank b a := by
  classical
  have h : (univ.filter (fun v => rank v a < rank v b)).card
      + (univ.filter (fun v => ¬ rank v a < rank v b)).card = Fintype.card N := by
    rw [card_filter_add_card_filter_not, card_univ]
  have h2 : (univ.filter (fun v => ¬ rank v a < rank v b)).card
      ≤ (univ.filter (fun v => rank v b < rank v a)).card := by
    refine card_le_card fun v hv => ?_
    simp only [mem_filter, mem_univ, true_and, not_lt] at hv ⊢
    exact lt_of_le_of_ne hv fun e => hab (hr v e).symm
  unfold Maj; omega

lemma inter {A Q : Finset N} (hA : Fintype.card N ≤ 2 * A.card) (hQ : Fintype.card N < 2 * Q.card) :
    ∃ w ∈ Q, w ∈ A := by
  classical
  by_contra hcon
  push Not at hcon
  have hdis : Disjoint Q A := disjoint_left.2 hcon
  have h1 := card_le_univ (Q ∪ A)
  rw [card_union_of_disjoint hdis] at h1
  omega

lemma Maj.meet {C : Type*} {rank : N → C → ℕ} {a b : C} (h : Maj rank a b) {Q : Finset N}
    (hQ : Fintype.card N < 2 * Q.card) : ∃ w ∈ Q, rank w a < rank w b := by
  obtain ⟨w, hw, hw2⟩ := inter h hQ
  exact ⟨w, hw, (mem_filter.1 hw2).2⟩

/-- decision tree over the unknown majority arcs; `l p` = play the lottery `p`, `e` = special tournament -/
inductive Cert where
  | l (p : List ℕ) : Cert
  | e : Cert
  | n (i j : ℕ) (x y : Cert) : Cert

def Cert.check (m num den E : ℕ) : Cert → ℕ → Bool
  | .l p, K => Nat.blt 0 (total m p) && (List.range m).all (fun o => colOK m num den p K o)
  | .e, K => K == E
  | .n i j x y, K => Nat.blt i m && Nat.blt j m && !(i == j) &&
      (x.check m num den E (K ||| 2 ^ (m * i + j)) && y.check m num den E (K ||| 2 ^ (m * j + i)))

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

lemma tree_sound {rank : N → Fin m → ℕ} (hr : ∀ v, Function.Injective (rank v)) {num den E : ℕ}
    (hden : 0 < den)
    (hE : (∀ a b : Fin m, arc m E a b = true → Maj rank a b) → Solvable rank ((num : ℝ) / den)) :
    ∀ (t : Cert) (K : ℕ), t.check m num den E K = true →
      (∀ a b : Fin m, arc m K a b = true → Maj rank a b) → Solvable rank ((num : ℝ) / den) := by
  intro t
  induction t with
  | l p =>
    intro K h hK
    simp only [Cert.check, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.blt_eq] at h
    exact leaf hden p h.1 fun o Q hQ => ⟨K, fun a b hab => (hK a b hab).meet hQ, h.2 o o.isLt⟩
  | e =>
    intro K h hK
    have : K = E := by simpa [Cert.check] using h
    subst this; exact hE hK
  | n i j x y hx hy =>
    intro K h hK
    simp only [Cert.check, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at h
    obtain ⟨⟨⟨hi, hj⟩, hij⟩, h1, h2⟩ := h
    have hne : (⟨i, hi⟩ : Fin m) ≠ ⟨j, hj⟩ := fun e => hij (Fin.ext_iff.1 e)
    rcases maj_total rank hr hne with h3 | h3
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

/-- Renaming the candidates. -/
lemma Solvable.rename {C C' : Type*} [Fintype C] [Fintype C'] {rank : N → C → ℕ} {D : ℝ} (e : C' ≃ C)
    (h : Solvable (fun v c => rank v (e c)) D) : Solvable rank D := by
  obtain ⟨p, ⟨h0, h1⟩, h⟩ := h
  refine ⟨fun c => p (e.symm c), ⟨fun c => h0 _, by rw [← h1]; exact e.symm.sum_comp p⟩, ?_⟩
  intro d hd med hmed o
  have := h (fun v c => d v (e c)) ⟨fun v c => hd.1 v _, fun v w a b => hd.2.1 v w _ _,
    fun v a b hab => hd.2.2 v _ _ hab⟩ (fun c => med (e c)) (fun c => hmed (e c)) (e.symm o)
  rw [Equiv.apply_symm_apply] at this
  rw [← e.sum_comp]
  simpa using this

end upper

section four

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

lemma cert4_ok : cert4.check 4 29 9 1 0 = true := by decide +kernel

/-- four candidates: `29/9` is achievable -/
theorem achievable_four : Achievable (Fin 4) (29 / 9) := by
  intro N _ _ rank hr
  have := tree_sound (num := 29) (den := 9) (E := 1) hr (by norm_num) (fun h => ?_) cert4 0 cert4_ok
    (fun a b hab => by simp [arc] at hab)
  · exact_mod_cast this
  · have h1 := h 0 0 (by decide)
    have := Fintype.card_pos (α := N)
    simp only [Maj, lt_irrefl, filter_false, card_empty, mul_zero] at h1
    omega

end four

section six

def cert6 : Cert :=
    .n 3 4 (.n 0 4 (.n 0 5 (.l [1,0,0,0,0,0]) (.n 2 4 (.n 1 4 (.n 2 5 (.n 1 5 (.n 3 5 (.n 1 3 (.l [2,2,1,0,0,1]) (.l [2,1,1,1,0,1])) (.l [4,2,1,0,0,2]))
    (.n 3 5 (.l [3,1,2,1,0,2]) (.l [3,1,2,0,1,2]))) (.n 1 5 (.n 3 5 (.l [3,3,0,2,0,1]) (.l [8,3,0,0,1,5])) (.n 3 5 (.l [9,3,1,6,1,7]) (.l [2,0,0,0,1,2]))))
    (.n 2 5 (.n 1 5 (.n 3 5 (.l [7,4,4,3,1,2]) (.l [6,3,3,1,2,3])) (.n 3 5 (.l [14,0,5,2,1,7]) (.l [2,0,1,0,1,1])))
    (.n 1 5 (.n 3 5 (.n 1 3 (.l [6,3,1,2,2,3]) (.l [4,1,1,3,1,3])) (.l [6,1,0,0,2,4])) (.n 3 5 (.l [8,0,1,3,1,5]) (.l [2,0,1,0,1,2])))))
    (.n 1 4 (.n 2 5 (.n 1 5 (.n 3 5 (.l [7,7,1,4,0,2]) (.l [10,4,1,0,1,5])) (.n 3 5 (.l [46,15,16,21,11,28]) (.l [6,1,1,0,2,4])))
    (.n 1 5 (.n 3 5 (.l [3,3,0,2,0,1]) (.l [8,3,0,0,1,5])) (.n 3 5 (.l [3,1,0,2,1,2]) (.l [2,0,0,0,1,2])))) (.n 2 5 (.n 1 5 (.n 3 5 (.l [7,3,1,4,4,2])
    (.l [14,2,1,0,5,7])) (.n 3 5 (.l [4,0,1,1,1,2]) (.l [2,0,1,0,1,1]))) (.n 1 5 (.n 3 5 (.l [3,1,0,2,2,1]) (.l [3,1,0,1,2,2])) (.l [3,0,0,2,1,3]))))))
    (.n 0 5 (.n 2 4 (.n 1 4 (.n 2 5 (.n 1 5 (.n 3 5 (.n 1 3 (.l [2,2,1,0,1,0]) (.l [2,1,1,1,1,0])) (.n 1 3 (.l [2,2,1,0,1,0]) (.l [2,1,1,1,1,0])))
    (.n 3 5 (.l [3,2,2,1,1,0]) (.n 1 3 (.l [2,1,1,0,1,0]) (.l [6,2,3,2,3,1])))) (.n 1 5 (.n 3 5 (.l [7,7,1,4,2,0]) (.n 1 3 (.l [2,2,1,0,1,0])
    (.l [6,3,2,2,3,1]))) (.n 3 5 (.n 1 3 (.l [4,3,1,1,3,1]) (.l [6,2,2,3,3,1])) (.n 1 3 (.l [3,2,1,0,2,1]) (.l [3,1,1,1,2,1]))))) (.l [8,0,3,1,5,0]))
    (.n 1 4 (.n 2 5 (.n 1 5 (.l [3,3,0,2,1,0]) (.n 3 5 (.l [2,1,0,1,1,0]) (.n 1 3 (.l [3,2,0,1,2,1]) (.l [6,2,1,3,4,1])))) (.n 1 5 (.l [3,3,0,2,1,0])
    (.n 3 5 (.l [2,1,0,1,1,0]) (.n 1 3 (.l [3,2,0,1,2,1]) (.l [3,1,0,2,2,1]))))) (.l [2,0,0,1,2,0])))
    (.n 2 4 (.n 1 4 (.n 2 5 (.n 1 5 (.n 3 5 (.n 1 3 (.l [5,6,2,1,3,1]) (.l [5,3,3,3,3,1])) (.n 1 3 (.l [2,3,1,0,2,1]) (.l [6,5,4,3,4,3])))
    (.n 3 5 (.n 1 3 (.l [35,29,33,11,23,26]) (.l [6,3,5,4,4,3])) (.n 1 3 (.l [1,1,1,0,1,1]) (.l [5,4,5,2,4,5]))))
    (.n 1 5 (.n 3 5 (.n 1 3 (.l [4,6,1,1,3,2]) (.l [6,4,3,5,4,3])) (.n 1 3 (.l [1,2,0,0,1,1]) (.l [5,5,2,4,4,5]))) (.n 3 5 (.n 1 3 (.l [29,33,11,23,26,35])
    (.l [5,2,4,5,4,5])) (.n 1 3 (.l [1,2,1,0,2,3]) (.l [1,1,1,1,2,3]))))) (.n 2 5 (.n 1 5 (.n 3 5 (.n 1 3 (.l [5,3,5,2,5,1]) (.l [3,1,3,2,3,1]))
    (.n 1 3 (.l [3,2,3,1,3,1]) (.l [2,1,2,1,2,1]))) (.n 3 5 (.n 1 3 (.e) (.l [5,1,5,3,5,2])) (.l [12,4,13,3,11,7])))
    (.n 1 5 (.n 3 5 (.n 1 3 (.l [5,4,4,3,6,3]) (.l [5,2,4,5,5,4])) (.n 1 3 (.l [3,3,3,1,5,3]) (.l [4,3,4,3,6,5]))) (.n 3 5 (.n 1 3 (.l [33,11,23,26,35,29])
    (.l [1,0,1,1,1,1])) (.l [3,1,5,2,7,9]))))) (.n 1 4 (.n 2 5 (.n 1 5 (.n 3 5 (.n 1 3 (.l [2,3,0,1,2,1]) (.l [3,2,1,3,3,1])) (.n 1 3 (.l [1,2,0,0,1,1])
    (.l [5,5,2,4,5,4]))) (.n 3 5 (.n 1 3 (.l [5,5,2,4,5,4]) (.l [2,1,1,2,2,1])) (.n 1 3 (.l [2,3,1,1,3,3]) (.l [4,3,3,4,6,5]))))
    (.n 1 5 (.n 3 5 (.n 1 3 (.l [2,3,0,1,2,1]) (.l [5,3,1,5,5,2])) (.n 1 3 (.l [1,2,0,0,1,1]) (.l [1,1,0,1,1,1]))) (.n 3 5 (.n 1 3 (.l [1,1,0,1,1,1])
    (.l [3,1,1,3,3,2])) (.n 1 3 (.l [1,2,0,1,2,3]) (.l [1,1,0,2,2,3]))))) (.n 2 5 (.n 1 5 (.n 3 5 (.l [4,2,1,4,6,0]) (.n 1 3 (.l [3,3,1,2,6,2])
    (.l [3,1,2,3,6,2]))) (.n 3 5 (.l [4,1,1,4,6,1]) (.l [2,0,1,1,3,2]))) (.n 1 5 (.n 3 5 (.l [8,4,1,9,11,1]) (.l [3,3,0,5,7,3])) (.n 3 5 (.l [3,0,0,2,3,1])
    (.l [1,0,0,1,2,2])))))))) (.n 0 4 (.n 0 5 (.l [1,0,0,0,0,0]) (.n 2 4 (.n 1 4 (.n 2 5 (.n 1 5 (.n 3 5 (.n 1 3 (.l [2,2,1,0,0,1]) (.l [6,3,3,2,1,2]))
    (.l [4,2,1,0,0,2])) (.n 3 5 (.l [27,0,9,1,3,14]) (.l [3,1,2,0,1,2]))) (.n 1 5 (.n 3 5 (.n 1 3 (.l [2,2,0,0,1,1]) (.l [6,3,1,2,2,3]))
    (.l [4,2,0,0,1,2])) (.n 3 5 (.l [8,0,0,1,3,5]) (.l [2,1,0,0,1,2])))) (.n 2 5 (.n 1 5 (.l [3,1,2,0,2,1]) (.l [2,0,1,0,1,1])) (.n 1 5 (.l [7,1,2,0,7,4])
    (.l [3,0,1,0,3,2])))) (.n 1 4 (.n 2 5 (.n 1 5 (.n 3 5 (.n 1 3 (.l [2,2,0,0,1,1]) (.l [6,3,1,2,3,2])) (.l [4,2,0,0,1,2])) (.n 3 5 (.l [27,0,3,1,9,14])
    (.l [3,1,1,0,2,2]))) (.n 1 5 (.n 3 5 (.n 1 3 (.l [2,2,0,0,1,1]) (.l [2,1,0,1,1,1])) (.l [4,2,0,0,1,2])) (.n 3 5 (.l [3,1,0,1,2,2])
    (.l [2,1,0,0,1,2])))) (.l [2,0,0,0,2,1])))) (.n 0 5 (.n 2 4 (.n 1 4 (.l [8,3,1,0,5,0]) (.l [2,0,1,0,2,0])) (.n 1 4 (.l [3,1,0,0,2,0])
    (.l [0,0,0,0,1,0]))) (.n 2 4 (.n 1 4 (.n 2 5 (.n 1 5 (.n 3 5 (.n 1 3 (.l [2,3,1,0,2,1]) (.l [3,3,2,1,3,1])) (.n 1 3 (.l [2,3,1,0,2,1])
    (.l [5,5,3,1,5,2]))) (.n 3 5 (.n 1 3 (.l [1,1,1,0,1,1]) (.l [5,4,5,2,5,4])) (.l [1,1,1,0,1,1]))) (.n 1 5 (.n 3 5 (.n 1 3 (.l [1,2,0,0,1,1])
    (.l [2,2,1,1,2,1])) (.l [7,5,1,0,5,3])) (.n 3 5 (.n 1 3 (.l [3,5,2,1,5,5]) (.l [4,4,3,3,6,5])) (.l [1,2,1,0,2,3])))) (.n 2 5 (.l [2,1,2,0,3,1])
    (.n 1 5 (.l [1,1,2,0,4,1]) (.l [1,0,2,0,4,2])))) (.n 1 4 (.n 2 5 (.n 1 5 (.n 3 5 (.n 1 3 (.l [1,2,0,0,2,1]) (.l [1,1,0,1,2,0])) (.l [3,2,0,0,3,1]))
    (.n 3 5 (.n 1 3 (.l [1,1,0,0,2,1]) (.l [3,3,1,2,6,2])) (.l [1,1,0,0,2,1]))) (.n 1 5 (.n 3 5 (.n 1 3 (.l [1,2,0,0,2,1]) (.l [1,1,0,1,2,0]))
    (.l [3,2,0,0,3,1])) (.n 3 5 (.l [3,5,0,3,7,3]) (.l [1,1,0,0,2,2])))) (.l [0,0,0,0,1,0])))))

/-- arcs 01, 02, 03, 12, 23, 45 -/
def K6 : ℕ := 2 ^ 1 ||| 2 ^ 2 ||| 2 ^ 3 ||| 2 ^ 8 ||| 2 ^ 15 ||| 2 ^ 29

lemma cert6_ok : cert6.check 6 547 157 3821241102 K6 = true := by decide +kernel

/-- The special tournament `K = 3821241102`: candidates `u_x = 2x`, `a_x = 2x+1` (`x` mod 3), `u_x` beats
`a_x`, and both of them beat `u_(x+1)`, `a_(x+1)`. `viol o` lists the pairs `(c,b)` such that no voter near
`o` may prefer `c` to `b` if all costs are to be extreme when `o` is optimal. -/
def viol (o : ℕ) : List (ℕ × ℕ) :=
  if o % 2 == 0 then [(o + 1, o), ((o + 2) % 6, o), ((o + 3) % 6, o), (o + 1, (o + 4) % 6), (o + 1, (o + 5) % 6)]
  else [((o + 1) % 6, o), ((o + 2) % 6, o)]

/-- lottery to play when the extreme metric of `o` is not available -/
def pexc (o : ℕ) : List ℕ := [[42, 21, 51, 17, 48, 16], [19, 4, 21, 7, 18, 6], [48, 16, 42, 21, 51, 17],
  [18, 6, 19, 4, 21, 7], [51, 17, 48, 16, 42, 21], [21, 7, 18, 6, 19, 4]].getD o []

lemma pexc_ok : ∀ o < 6, 0 < total 6 (pexc o) ∧
    (∀ o' < 6, o' ≠ o → colOK 6 547 157 (pexc o) 3821241102 o' = true) ∧
    (∀ x ∈ viol o, x.2 < 6 ∧ x.1 < 6 ∧
      colOK 6 547 157 (pexc o) (3821241102 ||| 2 ^ (6 * x.1 + x.2)) o = true) := by
  decide +kernel

/-- voter with ranking `r` agrees with the extreme metric of `o` -/
def Fits (r : Fin 6 → ℕ) (o : Fin 6) : Prop :=
  ∀ c b : Fin 6, ((c : ℕ), (b : ℕ)) ∈ viol o → ¬ r c < r b

lemma fits_le (r : Fin 6 → ℕ) (hr : Function.Injective r) [∀ o, Decidable (Fits r o)] :
    ∑ o, (if Fits r o then 1 else 0) ≤ 3 := by
  have h0 : Fits r 0 → r 0 < r 1 ∧ r 0 < r 2 ∧ r 0 < r 3 ∧ r 4 < r 1 ∧ r 5 < r 1 := fun h =>
    ⟨lt_of_le_of_ne (not_lt.1 (h 1 0 (by decide))) (hr.ne (by decide)),
     lt_of_le_of_ne (not_lt.1 (h 2 0 (by decide))) (hr.ne (by decide)),
     lt_of_le_of_ne (not_lt.1 (h 3 0 (by decide))) (hr.ne (by decide)),
     lt_of_le_of_ne (not_lt.1 (h 1 4 (by decide))) (hr.ne (by decide)),
     lt_of_le_of_ne (not_lt.1 (h 1 5 (by decide))) (hr.ne (by decide))⟩
  have h2 : Fits r 2 → r 2 < r 3 ∧ r 2 < r 4 ∧ r 2 < r 5 ∧ r 0 < r 3 ∧ r 1 < r 3 := fun h =>
    ⟨lt_of_le_of_ne (not_lt.1 (h 3 2 (by decide))) (hr.ne (by decide)),
     lt_of_le_of_ne (not_lt.1 (h 4 2 (by decide))) (hr.ne (by decide)),
     lt_of_le_of_ne (not_lt.1 (h 5 2 (by decide))) (hr.ne (by decide)),
     lt_of_le_of_ne (not_lt.1 (h 3 0 (by decide))) (hr.ne (by decide)),
     lt_of_le_of_ne (not_lt.1 (h 3 1 (by decide))) (hr.ne (by decide))⟩
  have h4 : Fits r 4 → r 4 < r 5 ∧ r 4 < r 0 ∧ r 4 < r 1 ∧ r 2 < r 5 ∧ r 3 < r 5 := fun h =>
    ⟨lt_of_le_of_ne (not_lt.1 (h 5 4 (by decide))) (hr.ne (by decide)),
     lt_of_le_of_ne (not_lt.1 (h 0 4 (by decide))) (hr.ne (by decide)),
     lt_of_le_of_ne (not_lt.1 (h 1 4 (by decide))) (hr.ne (by decide)),
     lt_of_le_of_ne (not_lt.1 (h 5 2 (by decide))) (hr.ne (by decide)),
     lt_of_le_of_ne (not_lt.1 (h 5 3 (by decide))) (hr.ne (by decide))⟩
  have h1 : Fits r 1 → r 1 < r 2 ∧ r 1 < r 3 := fun h =>
    ⟨lt_of_le_of_ne (not_lt.1 (h 2 1 (by decide))) (hr.ne (by decide)),
     lt_of_le_of_ne (not_lt.1 (h 3 1 (by decide))) (hr.ne (by decide))⟩
  have h3 : Fits r 3 → r 3 < r 4 ∧ r 3 < r 5 := fun h =>
    ⟨lt_of_le_of_ne (not_lt.1 (h 4 3 (by decide))) (hr.ne (by decide)),
     lt_of_le_of_ne (not_lt.1 (h 5 3 (by decide))) (hr.ne (by decide))⟩
  have h5 : Fits r 5 → r 5 < r 0 ∧ r 5 < r 1 := fun h =>
    ⟨lt_of_le_of_ne (not_lt.1 (h 0 5 (by decide))) (hr.ne (by decide)),
     lt_of_le_of_ne (not_lt.1 (h 1 5 (by decide))) (hr.ne (by decide))⟩
  rw [Fin.sum_univ_six]
  by_cases f0 : Fits r 0 <;> by_cases f1 : Fits r 1 <;> by_cases f2 : Fits r 2 <;>
  by_cases f3 : Fits r 3 <;> by_cases f4 : Fits r 4 <;> by_cases f5 : Fits r 5 <;>
  simp only [f0, f1, f2, f3, f4, f5, ite_true, ite_false] <;> first
    | omega
    | (exfalso
       simp only [f0, f1, f2, f3, f4, f5, true_imp_iff, false_imp_iff] at h0 h1 h2 h3 h4 h5
       omega)

lemma special {N : Type*} [Fintype N] (rank : N → Fin 6 → ℕ) (hr : ∀ v, Function.Injective (rank v))
    (hM : ∀ a b : Fin 6, arc 6 3821241102 a b = true → Maj rank a b) :
    Solvable rank (((547 : ℕ) : ℝ) / (157 : ℕ)) := by
  classical
  -- some extreme metric is not supported by a majority
  obtain ⟨o, ho⟩ : ∃ o : Fin 6, 2 * (univ.filter (fun v => Fits (rank v) o)).card ≤ Fintype.card N := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ o : Fin 6, (univ.filter (fun v => Fits (rank v) o)).card ≤ Fintype.card N * 3 := by
      simp only [card_filter]
      rw [sum_comm]
      refine (sum_le_sum fun v _ => fits_le (rank v) (hr v)).trans ?_
      simp
    rw [Fin.sum_univ_six] at h1
    have := hcon 0; have := hcon 1; have := hcon 2; have := hcon 3; have := hcon 4; have := hcon 5
    omega
  obtain ⟨hp, h1, h2⟩ := pexc_ok o o.isLt
  refine leaf (by norm_num) (pexc o) hp fun o' Q hQ => ?_
  by_cases hoo : (o' : ℕ) = o
  · have : o' = o := Fin.ext hoo
    subst this
    have hA : Fintype.card N ≤ 2 * (univ.filter (fun v => ¬ Fits (rank v) o')).card := by
      have := card_filter_add_card_filter_not (s := (univ : Finset N)) (fun v => Fits (rank v) o')
      rw [card_univ] at this
      omega
    obtain ⟨w, hw, hw2⟩ := inter hA hQ
    have hw2 := (mem_filter.1 hw2).2
    unfold Fits at hw2
    push Not at hw2
    obtain ⟨c, b, hcb, hlt⟩ := hw2
    refine ⟨_, fun x y hxy => ?_, (h2 _ hcb).2.2⟩
    rcases arc_add (h2 _ hcb).1 y.isLt hxy with h4 | ⟨h4, h5⟩
    · exact (hM x y h4).meet hQ
    · have ea : x = c := Fin.ext h4
      have eb : y = b := Fin.ext h5
      rw [ea, eb]; exact ⟨w, hw, hlt⟩
  · exact ⟨_, fun a b hab => (hM a b hab).meet hQ, h1 o' o'.isLt hoo⟩

/-- Every tournament on six vertices has a vertex that beats the three vertices of a path. -/
lemma normal_form (T : Fin 6 → Fin 6 → Prop) (hT : ∀ a b, a ≠ b → T a b ∨ T b a) :
    ∃ e : Fin 6 ≃ Fin 6, T (e 0) (e 1) ∧ T (e 0) (e 2) ∧ T (e 0) (e 3) ∧ T (e 1) (e 2) ∧
      T (e 2) (e 3) ∧ T (e 4) (e 5) := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, 3 ≤ (univ.filter (fun b => b ≠ a ∧ T a b)).card := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ a, (univ.filter (fun b => b ≠ a ∧ T a b)).card ≤ ∑ _a : Fin 6, 2 :=
      sum_le_sum fun a _ => by have := hcon a; omega
    have h2 : ∑ a, (univ.filter (fun b => b ≠ a ∧ T a b)).card
        = ∑ a, (univ.filter (fun b => b ≠ a ∧ T b a)).card := by
      simp only [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      simp only [ne_comm]
    have h3 : ∀ a : Fin 6, 5 ≤ (univ.filter (fun b => b ≠ a ∧ T a b)).card
        + (univ.filter (fun b => b ≠ a ∧ T b a)).card := by
      intro a
      have h4 : (univ.erase a).card = 5 := by rw [card_erase_of_mem (mem_univ _)]; rfl
      rw [← h4]
      refine le_trans (card_le_card ?_) (card_union_le _ _)
      intro b hb
      have hb := (mem_erase.1 hb).1
      simp only [mem_union, mem_filter, mem_univ, true_and]
      rcases hT a b hb.symm with h | h
      · exact Or.inl ⟨hb, h⟩
      · exact Or.inr ⟨hb, h⟩
    have h5 : ∑ _a : Fin 6, 5 ≤ _ := sum_le_sum fun a _ => h3 a
    rw [sum_add_distrib, ← h2] at h5
    simp at h1 h5
    omega
  obtain ⟨S, hS, hS3⟩ := exists_subset_card_eq ha
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 hS3
  have hx := (mem_filter.1 (hS (by simp : x ∈ ({x, y, z} : Finset (Fin 6))))).2
  have hy := (mem_filter.1 (hS (by simp : y ∈ ({x, y, z} : Finset (Fin 6))))).2
  have hz := (mem_filter.1 (hS (by simp : z ∈ ({x, y, z} : Finset (Fin 6))))).2
  have path : ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ (x ≠ a ∧ T a x) ∧ (y ≠ a ∧ T a y) ∧ (z ≠ a ∧ T a z) ∧
      T x y ∧ T y z := by
    rcases hT x y hxy with h1 | h1 <;> rcases hT y z hyz with h2 | h2 <;> rcases hT x z hxz with h3 | h3
    · exact ⟨x, y, z, hxy, hxz, hyz, hx, hy, hz, h1, h2⟩
    · exact ⟨x, y, z, hxy, hxz, hyz, hx, hy, hz, h1, h2⟩
    · exact ⟨x, z, y, hxz, hxy, hyz.symm, hx, hz, hy, h3, h2⟩
    · exact ⟨z, x, y, hxz.symm, hyz.symm, hxy, hz, hx, hy, h3, h1⟩
    · exact ⟨y, x, z, hxy.symm, hyz, hxz, hy, hx, hz, h1, h3⟩
    · exact ⟨y, z, x, hyz, hxy.symm, hxz.symm, hy, hz, hx, h2, h3⟩
    · exact ⟨z, y, x, hyz.symm, hxz.symm, hxy.symm, hz, hy, hx, h2, h1⟩
    · exact ⟨z, y, x, hyz.symm, hxz.symm, hxy.symm, hz, hy, hx, h2, h1⟩
  clear hx hy hz hxy hxz hyz hS hS3 x y z
  obtain ⟨x, y, z, hxy, hxz, hyz, hx, hy, hz, h1, h2⟩ := path
  have hR : (univ \ ({a, x, y, z} : Finset (Fin 6))).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem (by simp [hx.1.symm, hy.1.symm, hz.1.symm]),
      card_insert_of_notMem (by simp [hxy, hxz]), card_insert_of_notMem (by simpa using hyz),
      card_singleton]
  obtain ⟨u, v, huv, hR⟩ := card_eq_two.1 hR
  have key : ∀ u v, u ≠ v → univ \ ({a, x, y, z} : Finset (Fin 6)) = {u, v} → T u v →
      ∃ e : Fin 6 ≃ Fin 6, T (e 0) (e 1) ∧ T (e 0) (e 2) ∧ T (e 0) (e 3) ∧ T (e 1) (e 2) ∧
        T (e 2) (e 3) ∧ T (e 4) (e 5) := by
    intro u v huv hR h3
    have hu : u ∈ univ \ ({a, x, y, z} : Finset (Fin 6)) := by rw [hR]; simp
    have hv : v ∈ univ \ ({a, x, y, z} : Finset (Fin 6)) := by rw [hR]; simp
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hu hv
    have hsurj : Function.Surjective ![a, x, y, z, u, v] := by
      intro w
      by_cases hw : w ∈ ({a, x, y, z} : Finset (Fin 6))
      · simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
      · have : w ∈ univ \ ({a, x, y, z} : Finset (Fin 6)) := mem_sdiff.2 ⟨mem_univ _, hw⟩
        rw [hR] at this
        simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl
        exacts [⟨4, rfl⟩, ⟨5, rfl⟩]
    exact ⟨Equiv.ofBijective _ (Finite.surjective_iff_bijective.1 hsurj), hx.2, hy.2, hz.2, h1, h2, h3⟩
  rcases hT u v huv with h3 | h3
  · exact key u v huv hR h3
  · exact key v u huv.symm (by rw [hR, pair_comm]) h3

/-- six candidates: `547/157` is achievable -/
theorem achievable_six : Achievable (Fin 6) (547 / 157) := by
  intro N _ _ rank hr
  obtain ⟨e, h01, h02, h03, h12, h23, h45⟩ := normal_form (Maj rank) (fun a b hab => maj_total rank hr hab)
  refine Solvable.rename e ?_
  have := tree_sound (rank := fun v c => rank v (e c)) (num := 547) (den := 157) (E := 3821241102)
    (fun v => (hr v).comp e.injective) (by norm_num)
    (special _ (fun v => (hr v).comp e.injective)) cert6 K6 cert6_ok (fun a b hab => ?_)
  · exact_mod_cast this
  · have key : ∀ a b : Fin 6, arc 6 K6 a b = true → (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨
        (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 4 ∧ b = 5) := by decide +kernel
    rcases key a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h01, h02, h03, h12, h23, h45]

end six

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
  refine ⟨p, hp0, hp1, fun d hd0 hd hc med hmed o => ?_⟩
  have ho := (hmed o).1
  simp only [Set.mem_ofPred_eq] at ho
  have hr0 : 0 ≤ med o := by
    have : (univ.filter (fun v => d v o ≤ med o)).Nonempty := by
      rw [← card_pos]; omega
    obtain ⟨v, hv⟩ := this
    exact (hd0 v o).trans (mem_filter.1 hv).2
  have key : ∀ a (k : ℝ), (∀ v, d v o ≤ med o → d v a ≤ k * med o) → med a ≤ k * med o := by
    intro a k h
    refine (hmed a).2 ?_
    simp only [Set.mem_ofPred_eq]
    refine lt_of_lt_of_le ho (Nat.mul_le_mul_left 2 (card_le_card ?_))
    intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    exact h v hv
  have h1 : ∀ v, d v o ≤ med o → d v o ≤ 1 * med o := fun v hv => by linarith
  have hcost : ∀ a, Reach T a → med a ≤ (4 - S T a o) * med o := by
    intro a ha
    by_cases hao : a = o
    · subst hao; rw [S_self]; linarith
    by_cases h2 : T a o
    · rw [S_beats hT h2]
      have := key a _ (step hTw hd hc ho h2 h1)
      linarith
    by_cases h3 : Cov T o a
    · obtain ⟨y, z, haz, hzy, hyo⟩ := ha o h3
      have e : S T a o = -3 := by simp [S, hao, h2, h3]
      have := key a _ (step hTw hd hc ho haz (step hTw hd hc ho hzy (step hTw hd hc ho hyo h1)))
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
      have := key a _ (step hTw hd hc ho haz (step hTw hd hc ho hzo' h1))
      rw [e]; linarith
  have hsum : ∑ a, p a * med a ≤ ∑ a, p a * ((4 - S T a o) * med o) := by
    refine sum_le_sum fun a _ => ?_
    by_cases ha : Reach T a
    · exact mul_le_mul_of_nonneg_left (hcost a ha) (hp0 a)
    · rw [hpA a ha]; simp
  refine hsum.trans ?_
  have e1 : ∑ a, p a * ((4 - S T a o) * med o) = (4 - ∑ a, p a * S T a o) * med o := by
    have : ∀ a, p a * ((4 - S T a o) * med o) = (4 * p a - p a * S T a o) * med o := by
      intro a; ring
    simp only [this, ← sum_mul, sum_sub_distrib, ← mul_sum, hp1, mul_one]
  rw [e1]
  have h4 := hp o
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp1] at h4
  exact mul_le_mul_of_nonneg_right (by linarith) hr0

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

/-- Averaging over the optimum with weights `w`. -/
lemma lower_of_layers (rank : N → C → ℕ) (h : C → C → ℕ) (Q : C → Finset N)
    (hQ1 : ∀ o, Fintype.card N < 2 * (Q o).card) (hQ2 : ∀ o, 2 * (Q o).card ≤ Fintype.card N + 2)
    (h1 : ∀ o c, h o c = 0 → c = o) (h0 : ∀ o, h o o = 0)
    (hfit : ∀ o, ∀ v ∈ Q o, ∀ b c, h o b + 2 ≤ h o c → rank v b < rank v c)
    (hwit : ∀ o c, ∃ v ∈ Q o, ∀ c', rank v c ≤ rank v c' → h o c ≤ h o c')
    (w : C → ℝ) (hw : ∀ o, 0 ≤ w o) (V : ℝ) (hV : ∀ c, ∑ o, w o * (2 * h o c + 1) = V)
    {D : ℝ} (hD : Solvable rank D) : V ≤ D * ∑ o, w o := by
  obtain ⟨p, ⟨_, hp1⟩, hp⟩ := hD
  have key : ∀ o, ∑ c, p c * (2 * h o c + 1) ≤ D := by
    intro o
    obtain ⟨d, hd, hmed⟩ := layer_metric rank o (h o) (Q o) (hQ1 o) (hQ2 o) (h1 o) (h0 o) (hfit o) (hwit o)
    have := hp d hd _ hmed o
    simpa [h0 o] using this
  have e : ∑ o, w o * ∑ c, p c * (2 * h o c + 1) = V := by
    simp only [mul_sum]
    rw [sum_comm]
    have : ∀ c, ∑ o, w o * (p c * (2 * h o c + 1)) = p c * V := by
      intro c; rw [← hV c, mul_sum]; exact sum_congr rfl fun o _ => by ring
    simp only [this, ← sum_mul, hp1, one_mul]
  rw [← e, mul_sum]
  exact sum_le_sum fun o _ => by rw [mul_comm D]; exact mul_le_mul_of_nonneg_left (key o) (hw o)

end layers

section family

/-- position of `c` in the cyclic order `x, x+1, …` of `0, …, 2k` -/
def cyc (k x c : ℕ) : ℕ := if x ≤ c then c - x else c + (2 * k + 1) - x

/-- the `4k+1` voters -/
abbrev Voter (k : ℕ) := Fin (2 * k + 1) ⊕ (Fin k ⊕ Fin k)

/-- the `2k+2` candidates: `some 0, …, some (2k)` and `none`, the shadow of `some 0` -/
abbrev Cand (k : ℕ) := Option (Fin (2 * k + 1))

/-- Voter `x` ranks cyclically from `x` on, with `none` directly after `0` (directly before `0` for `x = 0`);
`k` further voters rank like voter `k+1`; the last `k` voters rank `0, 1, …, 2k, none`. -/
def rk (k : ℕ) : Voter k → Cand k → ℕ
  | .inl x, some c => 2 * cyc k x c + 1
  | .inl x, none => if x.val = 0 then 0 else 2 * cyc k x 0 + 2
  | .inr (.inl _), some c => 2 * cyc k (k + 1) c + 1
  | .inr (.inl _), none => 2 * k + 2
  | .inr (.inr _), some c => 2 * c.val + 1
  | .inr (.inr _), none => 4 * k + 4

/-- layers around the optimum: the median cost of `c` will be `1 + 2 * lay k o c` -/
def lay (k : ℕ) : Cand k → Cand k → ℕ
  | some o, some c => if cyc k o c = 0 then 0 else if cyc k o c ≤ k then 2 else 1
  | some o, none => if o.val = 0 then 3 else if cyc k o 0 ≤ k then 2 else 1
  | none, none => 0
  | none, some c => if c.val = 0 then 1 else if c.val ≤ k then 2 else 1

/-- the voters near the optimum -/
def Nr (k : ℕ) : Cand k → Voter k → Prop
  | some o, .inl x => if o.val = 0 then x.val = k + 1 else cyc k x o ≤ k
  | some o, .inr (.inl _) => o.val = 0 ∨ k + 1 ≤ o.val
  | some o, .inr (.inr _) => o.val ≤ k
  | none, .inl x => cyc k x 0 ≤ k
  | none, .inr (.inl _) => True
  | none, .inr (.inr _) => False

lemma rk_inj (k : ℕ) (v : Voter k) : Function.Injective (rk k v) := by
  intro a b h
  rcases v with x | x | x <;> rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · exfalso; have := x.isLt; have := b.isLt; simp only [rk, cyc] at h; split_ifs at h <;> omega
  · exfalso; have := x.isLt; have := a.isLt; simp only [rk, cyc] at h; split_ifs at h <;> omega
  · have := x.isLt; have := b.isLt; have := a.isLt
    congr 1; apply Fin.ext; simp only [rk, cyc] at h; split_ifs at h <;> omega
  · rfl
  · exfalso; have := x.isLt; have := b.isLt; simp only [rk, cyc] at h; split_ifs at h <;> omega
  · exfalso; have := x.isLt; have := a.isLt; simp only [rk, cyc] at h; split_ifs at h <;> omega
  · have := x.isLt; have := b.isLt; have := a.isLt
    congr 1; apply Fin.ext; simp only [rk, cyc] at h; split_ifs at h <;> omega
  · rfl
  · exfalso; have := b.isLt; simp only [rk] at h; omega
  · exfalso; have := a.isLt; simp only [rk] at h; omega
  · congr 1; apply Fin.ext; simp only [rk] at h; omega

lemma lay_self (k : ℕ) (o : Cand k) : lay k o o = 0 := by
  rcases o with _ | o <;> simp [lay, cyc]

lemma lay_zero (k : ℕ) (o c : Cand k) (h : lay k o c = 0) : c = o := by
  rcases o with _ | o <;> rcases c with _ | c <;> simp only [lay, cyc] at h
  · rfl
  · split_ifs at h
  · split_ifs at h
  · have := o.isLt; have := c.isLt
    have e : c = o := by apply Fin.ext; split_ifs at h <;> omega
    rw [e]

lemma lay_gap (k : ℕ) (o b c : Cand k) (h : lay k o b + 2 ≤ lay k o c) :
    b = o ∨ ∃ o' b' : Fin (2 * k + 1), o = some o' ∧ b = some b' ∧ c = none ∧ o'.val = 0 ∧ k < b'.val := by
  by_cases hb : lay k o b = 0
  · exact Or.inl (lay_zero k o b hb)
  right
  rcases o with _ | o <;> rcases b with _ | b <;> rcases c with _ | c <;> simp only [lay] at h hb
  · omega
  · exact absurd trivial hb
  · omega
  · split_ifs at h <;> omega
  · split_ifs at h <;> omega
  · split_ifs at h <;> omega
  · refine ⟨o, b, rfl, rfl, rfl, ?_⟩
    have := b.isLt; have := o.isLt
    unfold cyc at h hb
    split_ifs at h hb <;> omega
  · split_ifs at h hb <;> omega

lemma fit (k : ℕ) (o : Cand k) (v : Voter k) (hv : Nr k o v) (b c : Cand k)
    (h : lay k o b + 2 ≤ lay k o c) : rk k v b < rk k v c := by
  rcases lay_gap k o b c h with rfl | ⟨o', b', rfl, rfl, rfl, h1, h2⟩
  · rw [lay_self] at h
    rcases b with _ | o <;> rcases c with _ | c
    · simp [lay] at h
    · have := c.isLt
      have hc : 1 ≤ c.val ∧ c.val ≤ k := by simp only [lay] at h; split_ifs at h <;> omega
      rcases v with x | x | x <;> simp only [Nr, rk, cyc] at hv ⊢
      · have := x.isLt
        split_ifs at hv ⊢ <;> omega
      · split_ifs <;> omega
    · have := o.isLt
      have ho : o.val = 0 ∨ k + 1 ≤ o.val := by
        simp only [lay, cyc] at h; split_ifs at h <;> omega
      rcases v with x | x | x <;> simp only [Nr, rk, cyc] at hv ⊢
      · have := x.isLt
        split_ifs at hv ⊢ <;> omega
      · split_ifs <;> omega
      · omega
    · have := o.isLt; have := c.isLt
      have hc : 1 ≤ cyc k o c ∧ cyc k o c ≤ k := by simp only [lay] at h; split_ifs at h <;> omega
      unfold cyc at hc
      rcases v with x | x | x <;> simp only [Nr, rk, cyc] at hv ⊢
      · have := x.isLt
        split_ifs at hv hc ⊢ <;> omega
      · split_ifs at hc ⊢ <;> omega
      · split_ifs at hc <;> omega
  · have := b'.isLt
    rcases v with x | x | x <;> simp only [Nr, rk, cyc] at hv ⊢
    · have := x.isLt
      split_ifs at hv ⊢ <;> omega
    · split_ifs <;> omega
    · omega

lemma wit (k : ℕ) (hk : 1 ≤ k) (o c : Cand k) :
    ∃ v, Nr k o v ∧ ∀ c', rk k v c ≤ rk k v c' → lay k o c ≤ lay k o c' := by
  by_cases h0 : lay k o c = 0
  · -- nothing to check, any near voter will do
    rcases o with _ | o
    · exact ⟨.inr (.inl ⟨0, hk⟩), trivial, fun _ _ => by omega⟩
    · by_cases ho : o.val ≤ k
      · exact ⟨.inr (.inr ⟨0, hk⟩), ho, fun _ _ => by omega⟩
      · exact ⟨.inr (.inl ⟨0, hk⟩), Or.inr (by omega), fun _ _ => by omega⟩
  rcases o with _ | o
  · rcases c with _ | c
    · simp [lay] at h0
    have := c.isLt
    by_cases hc : 1 ≤ c.val ∧ c.val ≤ k
    · refine ⟨.inr (.inl ⟨0, hk⟩), trivial, ?_⟩
      rintro (_ | c') h <;> simp only [rk, lay, cyc] at h ⊢
      · split_ifs at h <;> omega
      · have := c'.isLt; split_ifs at h ⊢ <;> omega
    · refine ⟨.inl ⟨0, by omega⟩, by simp [Nr, cyc], ?_⟩
      rintro (_ | c') h <;> simp only [rk, lay, cyc] at h ⊢
      · split_ifs at h <;> omega
      · have := c'.isLt; split_ifs at h ⊢ <;> omega
  · have := o.isLt
    by_cases ho : o.val = 0
    · by_cases hc : ∃ c' : Fin (2 * k + 1), c = some c' ∧ c'.val ≤ k
      · obtain ⟨c, rfl, hc⟩ := hc
        refine ⟨.inr (.inl ⟨0, hk⟩), Or.inl ho, ?_⟩
        rintro (_ | c') h <;> simp only [rk, lay, cyc, ho] at h h0 ⊢
        · split_ifs at h ⊢ <;> omega
        · have := c'.isLt; split_ifs at h h0 ⊢ <;> omega
      · refine ⟨.inr (.inr ⟨0, hk⟩), by simp only [Nr]; omega, ?_⟩
        rcases c with _ | c
        · rintro (_ | c') h
          · exact le_rfl
          · have := c'.isLt; simp only [rk] at h; omega
        · have hc : k < c.val := by
            by_contra hcon; exact hc ⟨c, rfl, by omega⟩
          have := c.isLt
          rintro (_ | c') h <;> simp only [rk, lay, cyc, ho] at h h0 ⊢
          · split_ifs <;> omega
          · have := c'.isLt; split_ifs at h0 ⊢ <;> omega
    · by_cases h2 : lay k (some o) c = 2
      · by_cases hok : o.val < k
        · refine ⟨.inl ⟨o.val + k + 1, by omega⟩, by simp only [Nr, cyc]; split_ifs <;> omega, ?_⟩
          rw [h2]
          rcases c with _ | c <;> rintro (_ | c') h
          · rw [h2]
          · exfalso; simp only [lay, cyc] at h2; split_ifs at h2 <;> omega
          · exfalso; have := c.isLt; simp only [rk, lay, cyc] at h h2; split_ifs at h h2 <;> omega
          · have := c.isLt; have := c'.isLt
            simp only [rk, lay, cyc] at h h2 ⊢; split_ifs at h h2 ⊢ <;> omega
        · refine ⟨.inl ⟨o.val - k, by omega⟩, by simp only [Nr, cyc]; split_ifs <;> omega, ?_⟩
          rw [h2]
          rcases c with _ | c <;> rintro (_ | c') h
          · rw [h2]
          · have := c'.isLt
            simp only [rk, lay, cyc] at h h2 ⊢; split_ifs at h h2 ⊢ <;> omega
          · have := c.isLt
            simp only [rk, lay, cyc] at h h2 ⊢; split_ifs at h h2 ⊢ <;> omega
          · have := c.isLt; have := c'.isLt
            simp only [rk, lay, cyc] at h h2 ⊢; split_ifs at h h2 ⊢ <;> omega
      · have h1 : lay k (some o) c ≤ 1 := by
          rcases c with _ | c <;> simp only [lay] at h2 h0 ⊢ <;> split_ifs at h2 h0 ⊢ <;> omega
        refine ⟨.inl o, by simp only [Nr, cyc]; split_ifs <;> omega, fun c' h => ?_⟩
        by_contra hcon
        have hc' := lay_zero k (some o) c' (by omega)
        subst hc'
        have e : c = some o := by
          apply rk_inj k (.inl o)
          have : rk k (.inl o) (some o) = 1 := by simp [rk, cyc]
          rw [this] at h ⊢
          have : rk k (.inl o) c ≠ 0 := by
            rcases c with _ | c <;> simp only [rk]
            · split_ifs; omega
            · omega
          omega
        rw [e, lay_self] at h0
        exact h0 rfl

lemma card_window (k o : ℕ) (ho : o < 2 * k + 1) :
    (univ.filter (fun x : Fin (2 * k + 1) => cyc k x o ≤ k)).card = k + 1 := by
  rw [← card_range (k + 1)]
  refine card_nbij (fun x => cyc k x o) ?_ ?_ ?_
  · intro x hx
    have := (mem_filter.1 hx).2
    simp only [coe_range, Set.mem_Iio]; omega
  · intro x _ y _ hxy
    have := x.isLt; have := y.isLt
    simp only [cyc] at hxy
    apply Fin.ext
    split_ifs at hxy <;> omega
  · intro s hs
    have hs : s < k + 1 := by simpa using hs
    by_cases h : s ≤ o
    · have e : cyc k (o - s) o = s := by unfold cyc; split_ifs <;> omega
      exact ⟨⟨o - s, by omega⟩, by simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, e]; omega, e⟩
    · have e : cyc k (o + (2 * k + 1) - s) o = s := by unfold cyc; split_ifs <;> omega
      exact ⟨⟨o + (2 * k + 1) - s, by omega⟩,
        by simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, e]; omega, e⟩

lemma card_Nr (k : ℕ) (hk : 1 ≤ k) (o : Cand k) [DecidablePred (Nr k o)] :
    (univ.filter (Nr k o)).card = 2 * k + 1 := by
  classical
  have split : (univ.filter (Nr k o)).card = (univ.filter (fun x => Nr k o (.inl x))).card +
      ((univ.filter (fun y => Nr k o (.inr (.inl y)))).card +
        (univ.filter (fun y => Nr k o (.inr (.inr y)))).card) := by
    simp only [card_filter, Fintype.sum_sum_type]
  have all : ∀ P : Fin k → Prop, (∀ y, P y) → ∀ [DecidablePred P], (univ.filter P).card = k := by
    intro P hP _
    rw [filter_true_of_mem fun y _ => hP y, card_univ, Fintype.card_fin]
  have no : ∀ P : Fin k → Prop, (∀ y, ¬ P y) → ∀ [DecidablePred P], (univ.filter P).card = 0 := by
    intro P hP _
    rw [filter_false_of_mem fun y _ => hP y, card_empty]
  rw [split]
  rcases o with _ | o
  · have h1 : (univ.filter (fun x => Nr k none (.inl x))).card = k + 1 := by
      rw [← card_window k 0 (by omega)]; exact congrArg _ (filter_congr fun x _ => Iff.rfl)
    rw [h1, all (fun y => Nr k none (.inr (.inl y))) (fun y => trivial),
      no (fun y => Nr k none (.inr (.inr y))) (fun y h => h)]; omega
  · by_cases ho : o.val = 0
    · have h1 : (univ.filter (fun x => Nr k (some o) (.inl x))).card = 1 := by
        rw [card_eq_one]
        refine ⟨⟨k + 1, by omega⟩, ?_⟩
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_singleton, Nr, ho, ite_true, Fin.ext_iff]
      rw [h1, all (fun y => Nr k (some o) (.inr (.inl y))) (fun y => Or.inl ho),
        all (fun y => Nr k (some o) (.inr (.inr y))) (fun y => by simp only [Nr]; omega)]; omega
    · have h1 : (univ.filter (fun x => Nr k (some o) (.inl x))).card = k + 1 := by
        rw [← card_window k o o.isLt]
        exact congrArg _ (filter_congr fun x _ => by simp only [Nr, ho, ite_false])
      by_cases h2 : o.val ≤ k
      · rw [h1, no (fun y => Nr k (some o) (.inr (.inl y))) (fun y h => by simp only [Nr] at h; omega),
          all (fun y => Nr k (some o) (.inr (.inr y))) (fun y => h2)]; omega
      · rw [h1, all (fun y => Nr k (some o) (.inr (.inl y))) (fun y => Or.inr (by omega)),
          no (fun y => Nr k (some o) (.inr (.inr y))) (fun y h => h2 h)]; omega

/-- weights of the optima; `A = 4^k` -/
noncomputable def wt (k : ℕ) : Cand k → ℝ
  | none => 6 * (2 * 4 ^ k + 1)
  | some o => if o.val = 0 then 2 * (2 * 4 ^ k + 1) else
      if o.val ≤ k then 2 * (5 * 4 ^ k + 1) + 3 * 4 ^ o.val else 2 * (5 * 4 ^ k + 1) - 6 * 4 ^ (o.val - (k + 1))

lemma wt_nonneg (k : ℕ) (o : Cand k) : 0 ≤ wt k o := by
  rcases o with _ | o
  · simp only [wt]; positivity
  · simp only [wt]
    split_ifs
    · positivity
    · positivity
    · have h : (4 : ℝ) ^ (o.val - (k + 1)) ≤ 4 ^ k :=
        pow_le_pow_right₀ (by norm_num) (by have := o.isLt; omega)
      have : (0 : ℝ) < 4 ^ k := by positivity
      linarith

lemma geom4 (n : ℕ) : ∑ i ∈ range n, (4 : ℝ) ^ i = (4 ^ n - 1) / 3 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring

/-- sums over the candidates, split into `none`, `0`, `1..k`, `k+1..2k` -/
lemma sum_cand (k : ℕ) (f : Cand k → ℝ) (g : ℕ → ℝ) (hg : ∀ o : Fin (2 * k + 1), f (some o) = g o) :
    ∑ o, f o = f none + g 0 + ∑ i ∈ range k, g (i + 1) + ∑ t ∈ range k, g (k + 1 + t) := by
  rw [Fintype.sum_option]
  simp only [hg]
  have e : ∑ o : Fin (2 * k + 1), g o = ∑ i ∈ range k, g (i + 1) + g 0 + ∑ t ∈ range k, g (k + 1 + t) := by
    rw [Fin.sum_univ_eq_sum_range g (2 * k + 1), show 2 * k + 1 = (k + 1) + k by ring, sum_range_add,
      sum_range_succ']
  rw [e]; ring

lemma sum_affine (n : ℕ) (a b : ℝ) : ∑ i ∈ range n, (a + b * 4 ^ i) = n * a + b * ((4 ^ n - 1) / 3) := by
  rw [sum_add_distrib, ← mul_sum, geom4]; simp

/-- weighted sum of the costs `1 + 2 l`, when `l` is known on the four pieces -/
lemma sum_pieces (k : ℕ) (l : Cand k → ℕ) (an a0 : ℕ) (L1 L2 : ℕ → ℕ) (hn : l none = an)
    (h0 : ∀ o : Fin (2 * k + 1), o.val = 0 → l (some o) = a0)
    (h1 : ∀ o : Fin (2 * k + 1), ∀ i < k, o.val = i + 1 → l (some o) = L1 i)
    (h2 : ∀ o : Fin (2 * k + 1), ∀ t < k, o.val = k + 1 + t → l (some o) = L2 t) :
    ∑ o, wt k o * (2 * l o + 1) = 6 * (2 * 4 ^ k + 1) * (2 * an + 1) + 2 * (2 * 4 ^ k + 1) * (2 * a0 + 1)
      + ∑ i ∈ range k, (2 * (5 * (4 : ℝ) ^ k + 1) + 12 * 4 ^ i) * (2 * (L1 i : ℝ) + 1)
      + ∑ t ∈ range k, (2 * (5 * (4 : ℝ) ^ k + 1) + (-6) * 4 ^ t) * (2 * (L2 t : ℝ) + 1) := by
  rw [sum_cand k _ (fun o => (if o = 0 then 2 * (2 * 4 ^ k + 1) else
      if o ≤ k then 2 * (5 * 4 ^ k + 1) + 3 * 4 ^ o else 2 * (5 * 4 ^ k + 1) - 6 * 4 ^ (o - (k + 1))) *
      (2 * ((if o = 0 then a0 else if o ≤ k then L1 (o - 1) else L2 (o - (k + 1)) : ℕ) : ℝ) + 1))]
  · have e1 : ∀ i ∈ range k, ((if i + 1 = 0 then 2 * (2 * (4 : ℝ) ^ k + 1) else
        if i + 1 ≤ k then 2 * (5 * 4 ^ k + 1) + 3 * 4 ^ (i + 1) else
          2 * (5 * 4 ^ k + 1) - 6 * 4 ^ (i + 1 - (k + 1))) *
        (2 * ((if i + 1 = 0 then a0 else if i + 1 ≤ k then L1 (i + 1 - 1) else L2 (i + 1 - (k + 1)) : ℕ) : ℝ)
          + 1)) = (2 * (5 * 4 ^ k + 1) + 12 * 4 ^ i) * (2 * L1 i + 1) := by
      intro i hi; rw [mem_range] at hi
      rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        pow_succ, Nat.add_sub_cancel]
      ring
    have e2 : ∀ t ∈ range k, ((if k + 1 + t = 0 then 2 * (2 * (4 : ℝ) ^ k + 1) else
        if k + 1 + t ≤ k then 2 * (5 * 4 ^ k + 1) + 3 * 4 ^ (k + 1 + t) else
          2 * (5 * 4 ^ k + 1) - 6 * 4 ^ (k + 1 + t - (k + 1))) *
        (2 * ((if k + 1 + t = 0 then a0 else if k + 1 + t ≤ k then L1 (k + 1 + t - 1) else
          L2 (k + 1 + t - (k + 1)) : ℕ) : ℝ) + 1)) =
        (2 * (5 * 4 ^ k + 1) + (-6) * 4 ^ t) * (2 * L2 t + 1) := by
      intro i hi; rw [mem_range] at hi
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        Nat.add_sub_cancel_left]
      ring
    rw [sum_congr rfl e1, sum_congr rfl e2, hn]
    simp only [wt, ite_true]
  · intro o
    have := o.isLt
    have e : l (some o) = if o.val = 0 then a0 else if o.val ≤ k then L1 (o - 1) else L2 (o - (k + 1)) := by
      split_ifs with c1 c2
      · exact h0 o c1
      · exact h1 o _ (by omega) (by omega)
      · exact h2 o _ (by omega) (by omega)
    rw [e]; rfl

/-- total weight -/
lemma sum_wt (k : ℕ) : ∑ o, wt k o = 2 * ((2 * k + 1) * (5 * 4 ^ k + 1) + 2 * (2 * 4 ^ k + 1)) := by
  have h := sum_pieces k (fun _ => 0) 0 0 (fun _ => 0) (fun _ => 0) rfl (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl)
  simp only [Nat.cast_zero, mul_zero, zero_add, mul_one] at h
  rw [h, sum_affine, sum_affine]
  ring

lemma split3 (j e : ℕ) (f : ℕ → ℝ) : ∑ i ∈ range (j + 1 + e), f i
    = ∑ i ∈ range j, f i + f j + ∑ i ∈ range e, f (j + 1 + i) := by
  rw [sum_range_add, sum_range_succ]

/-- Every candidate has the same weighted cost. -/
lemma equalize (k : ℕ) (c : Cand k) : ∑ o, wt k o * (2 * lay k o c + 1)
    = 4 * (2 * ((2 * k + 1) * (5 * 4 ^ k + 1) + 2 * (2 * 4 ^ k + 1))) - 6 * (5 * 4 ^ k + 1) := by
  have c1 : ∀ i : ℕ, (2 * (5 * (4 : ℝ) ^ k + 1) + 12 * 4 ^ i) * (2 * ((1 : ℕ) : ℝ) + 1)
      = 6 * (5 * (4 : ℝ) ^ k + 1) + 36 * 4 ^ i := by intro i; push_cast; ring
  have c2 : ∀ i : ℕ, (2 * (5 * (4 : ℝ) ^ k + 1) + (-6) * 4 ^ i) * (2 * ((2 : ℕ) : ℝ) + 1)
      = 10 * (5 * (4 : ℝ) ^ k + 1) + (-30) * 4 ^ i := by intro i; push_cast; ring
  rcases c with _ | c
  · rw [sum_pieces k (fun o => lay k o none) 0 3 (fun _ => 1) (fun _ => 2) rfl]
    · rw [sum_congr rfl fun i _ => c1 i, sum_congr rfl fun i _ => c2 i, sum_affine, sum_affine]
      push_cast; ring
    · intro o ho; simp only [lay, ho, ite_true]
    · intro o i hi ho; simp only [lay, cyc]; split_ifs <;> omega
    · intro o i hi ho; simp only [lay, cyc]; split_ifs <;> omega
  · have hc := c.isLt
    by_cases h0 : c.val = 0
    · rw [sum_pieces k (fun o => lay k o (some c)) 1 0 (fun _ => 1) (fun _ => 2) (by simp [lay, h0])]
      · rw [sum_congr rfl fun i _ => c1 i, sum_congr rfl fun i _ => c2 i, sum_affine, sum_affine]
        push_cast; ring
      · intro o ho; simp [lay, cyc, ho, h0]
      · intro o i hi ho; simp only [lay, cyc]; split_ifs <;> omega
      · intro o i hi ho; simp only [lay, cyc]; split_ifs <;> omega
    by_cases h1 : c.val ≤ k
    · obtain ⟨j, hj⟩ : ∃ j, c.val = j + 1 := ⟨c.val - 1, by omega⟩
      obtain ⟨e, he⟩ : ∃ e, k = j + 1 + e := ⟨k - (j + 1), by omega⟩
      rw [sum_pieces k (fun o => lay k o (some c)) 2 2 (fun i => if i < j then 2 else if i = j then 0 else 1)
        (fun t => if t < j then 1 else if t = j then 1 else 2) (by simp only [lay]; split_ifs <;> omega)]
      · have s1 := split3 j e (fun i => (2 * (5 * (4 : ℝ) ^ k + 1) + 12 * 4 ^ i) *
          (2 * ((if i < j then 2 else if i = j then 0 else 1 : ℕ) : ℝ) + 1))
        have s2 := split3 j e (fun t => (2 * (5 * (4 : ℝ) ^ k + 1) + (-6) * 4 ^ t) *
          (2 * ((if t < j then 1 else if t = j then 1 else 2 : ℕ) : ℝ) + 1))
        rw [← he] at s1 s2
        rw [s1, s2]
        have a1 : ∀ i ∈ range j, (2 * (5 * (4 : ℝ) ^ k + 1) + 12 * 4 ^ i) *
            (2 * ((if i < j then 2 else if i = j then 0 else 1 : ℕ) : ℝ) + 1)
            = 10 * (5 * (4 : ℝ) ^ k + 1) + 60 * 4 ^ i := by
          intro i hi; rw [mem_range] at hi; rw [ite_eq_left hi]; push_cast; ring
        have a2 : ∀ i ∈ range e, (2 * (5 * (4 : ℝ) ^ k + 1) + 12 * 4 ^ (j + 1 + i)) *
            (2 * ((if j + 1 + i < j then 2 else if j + 1 + i = j then 0 else 1 : ℕ) : ℝ) + 1)
            = 6 * (5 * (4 : ℝ) ^ k + 1) + 144 * 4 ^ j * 4 ^ i := by
          intro i hi; rw [ite_eq_right (by omega), ite_eq_right (by omega), pow_add, pow_succ]; push_cast; ring
        have b1 : ∀ i ∈ range j, (2 * (5 * (4 : ℝ) ^ k + 1) + (-6) * 4 ^ i) *
            (2 * ((if i < j then 1 else if i = j then 1 else 2 : ℕ) : ℝ) + 1)
            = 6 * (5 * (4 : ℝ) ^ k + 1) + (-18) * 4 ^ i := by
          intro i hi; rw [mem_range] at hi; rw [ite_eq_left hi]; push_cast; ring
        have b2 : ∀ i ∈ range e, (2 * (5 * (4 : ℝ) ^ k + 1) + (-6) * 4 ^ (j + 1 + i)) *
            (2 * ((if j + 1 + i < j then 1 else if j + 1 + i = j then 1 else 2 : ℕ) : ℝ) + 1)
            = 10 * (5 * (4 : ℝ) ^ k + 1) + (-120) * 4 ^ j * 4 ^ i := by
          intro i hi; rw [ite_eq_right (by omega), ite_eq_right (by omega), pow_add, pow_succ]; push_cast; ring
        rw [sum_congr rfl a1, sum_congr rfl a2, sum_congr rfl b1, sum_congr rfl b2]
        simp only [sum_affine, lt_irrefl, ite_false, ite_true]
        have p : (4 : ℝ) ^ k = 4 ^ j * 4 * 4 ^ e := by rw [he, pow_add, pow_succ]
        have q : (k : ℝ) = j + 1 + e := by rw [he]; push_cast; ring
        rw [p, q]; push_cast; ring
      · intro o ho; simp only [lay, cyc]; split_ifs <;> omega
      · intro o i hi ho; simp only [lay, cyc]; split_ifs <;> omega
      · intro o i hi ho; simp only [lay, cyc]; split_ifs <;> omega
    · obtain ⟨j, hj⟩ : ∃ j, c.val = k + 1 + j := ⟨c.val - (k + 1), by omega⟩
      obtain ⟨e, he⟩ : ∃ e, k = j + 1 + e := ⟨k - (j + 1), by omega⟩
      rw [sum_pieces k (fun o => lay k o (some c)) 1 1 (fun i => if i < j then 1 else if i = j then 2 else 2)
        (fun t => if t < j then 2 else if t = j then 0 else 1) (by simp only [lay]; split_ifs <;> omega)]
      · have s1 := split3 j e (fun i => (2 * (5 * (4 : ℝ) ^ k + 1) + 12 * 4 ^ i) *
          (2 * ((if i < j then 1 else if i = j then 2 else 2 : ℕ) : ℝ) + 1))
        have s2 := split3 j e (fun t => (2 * (5 * (4 : ℝ) ^ k + 1) + (-6) * 4 ^ t) *
          (2 * ((if t < j then 2 else if t = j then 0 else 1 : ℕ) : ℝ) + 1))
        rw [← he] at s1 s2
        rw [s1, s2]
        have a1 : ∀ i ∈ range j, (2 * (5 * (4 : ℝ) ^ k + 1) + 12 * 4 ^ i) *
            (2 * ((if i < j then 1 else if i = j then 2 else 2 : ℕ) : ℝ) + 1)
            = 6 * (5 * (4 : ℝ) ^ k + 1) + 36 * 4 ^ i := by
          intro i hi; rw [mem_range] at hi; rw [ite_eq_left hi]; push_cast; ring
        have a2 : ∀ i ∈ range e, (2 * (5 * (4 : ℝ) ^ k + 1) + 12 * 4 ^ (j + 1 + i)) *
            (2 * ((if j + 1 + i < j then 1 else if j + 1 + i = j then 2 else 2 : ℕ) : ℝ) + 1)
            = 10 * (5 * (4 : ℝ) ^ k + 1) + 240 * 4 ^ j * 4 ^ i := by
          intro i hi; rw [ite_eq_right (by omega), ite_eq_right (by omega), pow_add, pow_succ]; push_cast; ring
        have b1 : ∀ i ∈ range j, (2 * (5 * (4 : ℝ) ^ k + 1) + (-6) * 4 ^ i) *
            (2 * ((if i < j then 2 else if i = j then 0 else 1 : ℕ) : ℝ) + 1)
            = 10 * (5 * (4 : ℝ) ^ k + 1) + (-30) * 4 ^ i := by
          intro i hi; rw [mem_range] at hi; rw [ite_eq_left hi]; push_cast; ring
        have b2 : ∀ i ∈ range e, (2 * (5 * (4 : ℝ) ^ k + 1) + (-6) * 4 ^ (j + 1 + i)) *
            (2 * ((if j + 1 + i < j then 2 else if j + 1 + i = j then 0 else 1 : ℕ) : ℝ) + 1)
            = 6 * (5 * (4 : ℝ) ^ k + 1) + (-72) * 4 ^ j * 4 ^ i := by
          intro i hi; rw [ite_eq_right (by omega), ite_eq_right (by omega), pow_add, pow_succ]; push_cast; ring
        rw [sum_congr rfl a1, sum_congr rfl a2, sum_congr rfl b1, sum_congr rfl b2]
        simp only [sum_affine, lt_irrefl, ite_false, ite_true]
        have p : (4 : ℝ) ^ k = 4 ^ j * 4 * 4 ^ e := by rw [he, pow_add, pow_succ]
        have q : (k : ℝ) = j + 1 + e := by rw [he]; push_cast; ring
        rw [p, q]; push_cast; ring
      · intro o ho; simp only [lay, cyc]; split_ifs <;> omega
      · intro o i hi ho; simp only [lay, cyc]; split_ifs <;> omega
      · intro o i hi ho; simp only [lay, cyc]; split_ifs <;> omega

/-- The election `rk k` is bad for every lottery. -/
theorem lower_rk (k : ℕ) (hk : 1 ≤ k) {D : ℝ} (hD : Solvable (rk k) D) :
    4 - 3 * (5 * 4 ^ k + 1) / ((2 * k + 1) * (5 * 4 ^ k + 1) + 2 * (2 * 4 ^ k + 1)) ≤ D := by
  classical
  have hcard : Fintype.card (Voter k) = 4 * k + 1 := by
    simp only [Fintype.card_sum, Fintype.card_fin]; ring
  have h := lower_of_layers (rk k) (lay k) (fun o => univ.filter (Nr k o))
    (fun o => by rw [card_Nr k hk, hcard]; omega) (fun o => by rw [card_Nr k hk, hcard]; omega)
    (lay_zero k) (lay_self k) (fun o v hv b c h => fit k o v (mem_filter.1 hv).2 b c h)
    (fun o c => by
      obtain ⟨v, hv, h⟩ := wit k hk o c
      exact ⟨v, mem_filter.2 ⟨mem_univ _, hv⟩, h⟩)
    (wt k) (wt_nonneg k) _ (equalize k) hD
  rw [sum_wt] at h
  have hpos : (0 : ℝ) < (2 * k + 1) * (5 * 4 ^ k + 1) + 2 * (2 * 4 ^ k + 1) := by positivity
  rw [sub_le_comm, le_div_iff₀ hpos]
  linarith

end family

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

/-- two steps back from `y` to `x` if `x` beats `y` -/
lemma Special.back (hT : IsTournament T) (h : Special T τ π) {x y : C} (hxy : τ y ≠ τ x) (hT' : T x y) :
    ∃ z, τ z ≠ τ y ∧ T y z ∧ τ z ≠ τ x ∧ T z x := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 := h.card_out x
  have h2 := h.card_out y
  have hsub : univ.filter (fun c => τ c ≠ τ y ∧ T y c) ⊂ univ.filter (fun c => τ c ≠ τ x ∧ T x c) := by
    rw [ssubset_iff_of_subset]
    · refine ⟨y, by simp [hxy, hT'], by simp⟩
    · intro z hz
      obtain ⟨hz1, hz2⟩ := (mem_filter.1 hz).2
      have hzx : τ z ≠ τ x := by
        intro e
        have a1 := (h.mod y z hz1.symm).1 hz2
        have a2 := (h.mod x y hxy.symm).1 hT'
        rw [e] at a1
        exact hT.asymm _ _ a1 a2
      have := hcon z hz1 hz2 hzx
      exact mem_filter.2 ⟨mem_univ _, hzx, (hT.total z x fun e => hzx (by rw [e])).resolve_left this⟩
  have := card_lt_card hsub
  omega

lemma Special.exists_out (h : Special T τ π) (hm : 4 ≤ Fintype.card C) (x : C) : ∃ y, τ y ≠ τ x ∧ T x y := by
  classical
  have h1 := h.card_out x
  have : (univ.filter (fun c => τ c ≠ τ x ∧ T x c)).Nonempty := by rw [← card_pos]; omega
  obtain ⟨y, hy⟩ := this
  exact ⟨y, (mem_filter.1 hy).2⟩

/-- the ranking `r` is compatible with the extreme metric of `o` -/
def FitS (T : C → C → Prop) (τ π : C → C) (r : C → ℕ) (o : C) : Prop :=
  (∀ c, τ c ≠ τ o → T o c → r o < r c) ∧
    (τ o = o → r o < r (π o) ∧ ∀ c, τ c ≠ τ o → T c o → r c < r (π o))

lemma Special.fit_both (hT : IsTournament T) (h : Special T τ π) {r : C → ℕ} {x : C} (h1 : FitS T τ π r x)
    (h2 : FitS T τ π r (π x)) {y : C} (hy : τ y ≠ τ x) (hxy : T x y) : ¬ FitS T τ π r y := by
  -- `u` = head of the pair
  have key : ∀ u, τ u = u → FitS T τ π r u → FitS T τ π r (π u) → τ y ≠ τ u → T u y → ¬ FitS T τ π r y := by
    intro u hu f1 f2 hyu huy f3
    obtain ⟨z, hz1, hz2, hz3, hz4⟩ := h.back hT hyu huy
    have a1 := (f1.2 hu).2 z hz3 hz4
    have huy' : T (π u) y := (h.mod _ _ (by rw [h.tp]; exact hyu.symm)).2
      (by rw [h.tp]; exact (h.mod _ _ hyu.symm).1 huy)
    have a2 := f2.1 y (by rw [h.tp]; exact hyu) huy'
    have a3 := f3.1 z hz1 hz2
    omega
  by_cases hx : τ x = x
  · exact key x hx h1 h2 hy hxy
  · have hx' : τ (π x) = π x := by
      rcases h.fib x (τ x) (h.tt x) with e | e
      · exact absurd e hx
      · rw [h.tp, e]
    refine key (π x) hx' h2 (by rwa [h.pp]) (by rwa [h.tp]) ?_
    exact (h.mod _ _ (by rw [h.tp]; exact hy.symm)).2 (by rw [h.tp]; exact (h.mod _ _ hy.symm).1 hxy)

/-- one ranking is compatible with at most half of the extreme metrics -/
lemma Special.fit_card (hT : IsTournament T) (h : Special T τ π) (hm : 4 ≤ Fintype.card C) (r : C → ℕ)
    [DecidablePred (FitS T τ π r)] : 2 * (univ.filter (FitS T τ π r)).card ≤ Fintype.card C := by
  classical
  let e : C → ℤ := fun o => (if FitS T τ π r o then 1 else 0) + (if FitS T τ π r (π o) then 1 else 0)
  have he : ∑ o, e o = 2 * (univ.filter (FitS T τ π r)).card := by
    have h1 : ∑ o, (if FitS T τ π r (π o) then (1 : ℤ) else 0) = ∑ o, (if FitS T τ π r o then (1 : ℤ) else 0) :=
      Equiv.sum_comp (⟨π, π, h.pp, h.pp⟩ : C ≃ C) (fun o => if FitS T τ π r o then (1 : ℤ) else 0)
    simp only [e]
    rw [sum_add_distrib, h1, sum_boole]; ring
  have goal : ∑ o, e o ≤ Fintype.card C := by
    by_cases hx : ∃ x, FitS T τ π r x ∧ FitS T τ π r (π x)
    · obtain ⟨x, hx1, hx2⟩ := hx
      obtain ⟨y, hy, hxy⟩ := h.exists_out hm x
      have hxy' : T x (π y) := (h.mod _ _ (by rw [h.tp]; exact hy.symm)).2
        (by rw [h.tp]; exact (h.mod _ _ hy.symm).1 hxy)
      have f1 := h.fit_both hT hx1 hx2 hy hxy
      have f2 := h.fit_both hT hx1 hx2 (by rw [h.tp]; exact hy) hxy'
      have b : ∀ o, e o ≤ 1 + ((if o = x then 1 else 0) + (if o = π x then 1 else 0))
          - ((if o = y then 1 else 0) + (if o = π y then 1 else 0)) := by
        intro o
        have nyx : ∀ o, (o = y ∨ o = π y) → o ≠ x ∧ o ≠ π x := by
          intro o ho
          have : τ o = τ y := by rcases ho with rfl | rfl; exacts [rfl, h.tp y]
          constructor
          · rintro rfl; exact hy this.symm
          · rintro rfl; exact hy (by rw [← this, h.tp])
        have e0 : ∀ o, ¬ FitS T τ π r o → ¬ FitS T τ π r (π o) → e o = 0 := by
          intro o g1 g2; simp only [e]; rw [ite_eq_right g1, ite_eq_right g2]; rfl
        have e2 : ∀ o, e o ≤ 2 := by
          intro o; simp only [e]; split_ifs <;> norm_num
        by_cases o1 : o = y
        · obtain ⟨n1, n2⟩ := nyx o (Or.inl o1)
          have n3 : o ≠ π y := by rw [o1]; exact (h.pne y).symm
          rw [e0 o (by rw [o1]; exact f1) (by rw [o1]; exact f2), ite_eq_right n1, ite_eq_right n2, ite_eq_left o1,
            ite_eq_right n3]
          norm_num
        by_cases o2 : o = π y
        · obtain ⟨n1, n2⟩ := nyx o (Or.inr o2)
          rw [e0 o (by rw [o2]; exact f2) (by rw [o2, h.pp]; exact f1), ite_eq_right n1, ite_eq_right n2,
            ite_eq_right o1, ite_eq_left o2]
          norm_num
        rw [ite_eq_right o1, ite_eq_right o2]
        have e2o := e2 o
        by_cases o3 : o = x
        · rw [ite_eq_left o3, ite_eq_right (by rw [o3]; exact (h.pne x).symm)]; linarith
        by_cases o4 : o = π x
        · rw [ite_eq_right o3, ite_eq_left o4]; linarith
        rw [ite_eq_right o3, ite_eq_right o4]
        have g : ¬ (FitS T τ π r o ∧ FitS T τ π r (π o)) := by
          intro g
          have hox : τ o ≠ τ x := by
            intro e; rcases h.fib x o e with h' | h'; exacts [o3 h', o4 h']
          rcases hT.total o x (fun e => hox (by rw [e])) with h' | h'
          · exact h.fit_both hT g.1 g.2 hox.symm h' hx1
          · exact h.fit_both hT hx1 hx2 hox h' g.1
        simp only [e]
        split_ifs with a b
        · exact absurd ⟨a, b⟩ g
        all_goals norm_num
      refine (sum_le_sum fun o _ => b o).trans ?_
      simp [sum_add_distrib, sum_sub_distrib]
    · push Not at hx
      have b : ∀ o, e o ≤ 1 := by
        intro o
        simp only [e]
        split_ifs with a b
        · exact absurd b (hx o a)
        · norm_num
        · norm_num
        · norm_num
      refine (sum_le_sum fun o _ => b o).trans ?_
      simp
  rw [he] at goal
  exact_mod_cast goal

/-- the equalizing lottery: heads `3/(2m)`, partners `1/(2m)` -/
lemma Special.equalizer (hT : IsTournament T) (h : Special T τ π) (hm : 4 ≤ Fintype.card C) :
    ∃ p : C → ℝ, (∀ a, 1 / (Fintype.card C : ℝ) / 2 ≤ p a) ∧ ∑ a, p a = 1 ∧
      ∀ o, 3 / (Fintype.card C : ℝ) ≤ ∑ a, p a * gain T a o := by
  classical
  have hm' : (4 : ℝ) ≤ Fintype.card C := by exact_mod_cast hm
  set t := 1 / (Fintype.card C : ℝ) with ht
  have ht0 : 0 < t := by positivity
  have headπ : ∀ b, τ b = b ↔ τ (π b) ≠ π b := by
    intro b
    rw [h.tp]
    constructor
    · intro h1 h2; exact h.pne b (by rw [← h2, h1])
    · intro h1
      rcases h.fib b (τ b) (h.tt b) with e | e
      · exact e
      · exact absurd e h1
  let p : C → ℝ := fun b => if τ b = b then 3 * t / 2 else t / 2
  have pp : ∀ b, p b + p (π b) = 2 * t := by
    intro b
    simp only [p]
    by_cases hb : τ b = b
    · rw [ite_eq_left hb, ite_eq_right ((headπ b).1 hb)]; ring
    · have : τ (π b) = π b := by by_contra h'; exact hb ((headπ b).2 h')
      rw [ite_eq_right hb, ite_eq_left this]; ring
  refine ⟨p, fun a => ?_, ?_, fun o => ?_⟩
  · simp only [p]; split_ifs <;> linarith
  · have := pair_sum h.pp pp (fun _ => (1 : ℝ)) (fun _ => rfl)
    simp only [mul_one, sum_const, card_univ, nsmul_eq_mul] at this
    rw [this, ht]; field_simp
  · -- lower bounds for the gains
    let f : C → ℝ := fun a => (sg T τ o a : ℝ)
    have hf : ∀ a, f (π a) = f a := by
      intro a
      simp only [f]
      by_cases e : τ a = τ o
      · rw [sg_same e, sg_same (by rw [h.tp, e])]
      · have e' : τ (π a) ≠ τ o := by rwa [h.tp]
        have : T o (π a) ↔ T o a := by
          rw [h.mod o (π a) (Ne.symm e'), h.tp, ← h.mod o a (Ne.symm e)]
        by_cases h5 : T o a
        · rw [sg_out e h5, sg_out e' (this.2 h5)]
        · rw [sg_in e h5, sg_in e' (fun h6 => h5 (this.1 h6))]
    have hsum0 : ∑ a, p a * f a = 0 := by
      rw [pair_sum h.pp pp f hf]
      have := h.bal o
      have e : ((∑ c, sg T τ o c : ℤ) : ℝ) = ∑ a, f a := Int.cast_sum _ _
      rw [← e, this]; simp
    have g1 : ∀ a, τ a ≠ τ o → - f a ≤ gain T a o := by
      intro a ha
      simp only [f]
      by_cases h1 : T o a
      · rw [sg_out ha h1]
        obtain ⟨z, -, hz, -, hz'⟩ := h.back hT ha h1
        exact le_trans (by norm_num) (gain_ge (Walk.two hz hz'))
      · rw [sg_in ha h1]
        have : T a o := (hT.total o a (fun e => ha (by rw [e]))).resolve_left h1
        exact le_trans (by norm_num) (gain_ge (Walk.one this))
    have g0 : 3 ≤ gain T o o := le_trans (by norm_num) (gain_ge (k := 0) rfl)
    have hπo : (if τ o = o then -3 else 1 : ℝ) ≤ gain T (π o) o := by
      by_cases ho : τ o = o
      · rw [ite_eq_left ho]
        obtain ⟨y, hy, hoy⟩ := h.exists_out hm o
        obtain ⟨z, -, hz, -, hz'⟩ := h.back hT hy hoy
        have : T (π o) y := (h.mod _ _ (by rw [h.tp]; exact hy.symm)).2
          (by rw [h.tp]; exact (h.mod _ _ hy.symm).1 hoy)
        exact le_trans (by norm_num) (gain_ge (Walk.three this hz hz'))
      · rw [ite_eq_right ho]
        have e : τ o = π o := (h.fib o (τ o) (h.tt o)).resolve_left ho
        have := (h.cov o ho).1
        rw [e] at this
        exact le_trans (by norm_num) (gain_ge (Walk.one this))
    have lower : ∀ a, p a * (- f a) + (if a = o then p o * 3 else 0)
        + (if a = π o then p (π o) * (if τ o = o then -3 else 1 : ℝ) else 0) ≤ p a * gain T a o := by
      intro a
      have hpa : 0 ≤ p a := by simp only [p]; split_ifs <;> positivity
      by_cases e1 : a = o
      · subst e1
        have : f a = 0 := by simp only [f]; rw [sg_same rfl]; norm_num
        rw [this, ite_eq_left rfl, ite_eq_right (h.pne a).symm]
        nlinarith
      by_cases e2 : a = π o
      · subst e2
        have : f (π o) = 0 := by simp only [f]; rw [sg_same (h.tp o)]; norm_num
        rw [this, ite_eq_right e1, ite_eq_left rfl]
        nlinarith
      · have ha : τ a ≠ τ o := fun e => by rcases h.fib o a e with h' | h'; exacts [e1 h', e2 h']
        rw [ite_eq_right e1, ite_eq_right e2]
        nlinarith [mul_le_mul_of_nonneg_left (g1 a ha) hpa]
    refine le_trans (le_of_eq ?_) (sum_le_sum fun a _ => lower a)
    simp only [mul_neg, sum_add_distrib, sum_neg_distrib, hsum0, sum_ite_eq', mem_univ, ite_true]
    have e3 : 3 / (Fintype.card C : ℝ) = 3 * t := by rw [ht]; ring
    rw [e3]
    by_cases ho : τ o = o
    · have := (headπ o).1 ho
      simp only [p, ho, this, ite_true, ite_false]; ring
    · have : τ (π o) = π o := by by_contra h'; exact ho ((headπ o).2 h')
      simp only [p, ho, this, ite_true, ite_false]; ring

/-- a lottery that is better than `3/m` everywhere, if the worst case `o₀` is improved for one candidate -/
lemma Special.better (hT : IsTournament T) (h : Special T τ π) (hm : 4 ≤ Fintype.card C) (o₀ : C) :
    ∃ (p : C → ℝ) (δ : ℝ), 0 < δ ∧ (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 ∧
      (∀ o, o ≠ o₀ → 3 / (Fintype.card C : ℝ) + δ ≤ ∑ a, p a * gain T a o) ∧
      ∀ c, 3 / (Fintype.card C : ℝ) + δ ≤ ∑ a, p a * gain T a o₀ + 2 * p c := by
  classical
  have : Nonempty C := ⟨o₀⟩
  have hm' : (4 : ℝ) ≤ Fintype.card C := by exact_mod_cast hm
  obtain ⟨p, hp, hp1, hpg⟩ := h.equalizer hT hm
  set t := 1 / (Fintype.card C : ℝ) with ht
  have ht0 : 0 < t := by positivity
  have ht4 : t ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hm'
  have e3 : 3 / (Fintype.card C : ℝ) = 3 * t := by rw [ht]; ring
  rw [e3] at hpg ⊢
  obtain ⟨z, hz, hz1, hzg⟩ := minimax_strict (fun a b => gain T a b - 3 * t + if b = o₀ then 1 else 0) (by
    intro q hq hq1
    have ex : ∀ a, ∑ b, q b * (gain T a b - 3 * t + if b = o₀ then 1 else 0)
        = ∑ b, q b * gain T a b - 3 * t + q o₀ := by
      intro a
      simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, hq1, mul_ite, mul_one, mul_zero,
        sum_ite_eq', mem_univ, ite_true, one_mul]
    by_cases hzero : ∃ z, q z = 0
    · obtain ⟨a, ha⟩ := reply_zero hT hm hq hq1 hzero
      rw [e3] at ha
      exact ⟨a, by rw [ex]; linarith [hq o₀]⟩
    · push Not at hzero
      obtain ⟨a, ha⟩ := reply_weak hT (by omega) hq hq1
      rw [e3] at ha
      exact ⟨a, by rw [ex]; linarith [lt_of_le_of_ne (hq o₀) (hzero o₀).symm]⟩)
  have exz : ∀ b, ∑ a, z a * (gain T a b - 3 * t + if b = o₀ then 1 else 0)
      = ∑ a, z a * gain T a b - 3 * t + if b = o₀ then 1 else 0 := by
    intro b
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, hz1, one_mul]
  simp only [exz] at hzg
  obtain ⟨b₀, -, hb₀⟩ := (univ : Finset C).exists_min_image
    (fun b => ∑ a, z a * gain T a b - 3 * t + if b = o₀ then 1 else 0) univ_nonempty
  set η := ∑ a, z a * gain T a b₀ - 3 * t + if b₀ = o₀ then 1 else 0 with hη
  have hη0 : 0 < η := hzg b₀
  set ε := t / 4 with hε
  have hε0 : 0 < ε := by positivity
  have exp : ∀ o, ∑ a, ((1 - ε) * p a + ε * z a) * gain T a o
      = (1 - ε) * ∑ a, p a * gain T a o + ε * ∑ a, z a * gain T a o := by
    intro o
    rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun a _ => by ring
  have hp0 : ∀ a, 0 ≤ p a := fun a => le_trans (by positivity) (hp a)
  refine ⟨fun a => (1 - ε) * p a + ε * z a, min (ε * η) (t / 2), lt_min (by positivity) (by positivity),
    fun a => ?_, ?_, fun o ho => ?_, fun c => ?_⟩
  · have := hp0 a; have := hz a
    have : 0 ≤ 1 - ε := by linarith
    positivity
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp1, hz1]; ring
  · rw [exp]
    have h1 := hb₀ o (mem_univ _)
    simp only [ho, ite_false, add_zero] at h1
    have h2 := hpg o
    have h3 : (1 - ε) * (3 * t) ≤ (1 - ε) * ∑ a, p a * gain T a o :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    have h4 : ε * (3 * t + η) ≤ ε * ∑ a, z a * gain T a o :=
      mul_le_mul_of_nonneg_left (by linarith) hε0.le
    have := min_le_left (ε * η) (t / 2)
    linarith
  · rw [exp]
    have h1 := hzg o₀
    rw [ite_eq_left rfl] at h1
    have h3 : (1 - ε) * (3 * t) ≤ (1 - ε) * ∑ a, p a * gain T a o₀ :=
      mul_le_mul_of_nonneg_left (hpg o₀) (by linarith)
    have h4 : ε * (3 * t - 1) ≤ ε * ∑ a, z a * gain T a o₀ :=
      mul_le_mul_of_nonneg_left (by linarith) hε0.le
    have h5 : (1 - ε) * (t / 2) ≤ (1 - ε) * p c := mul_le_mul_of_nonneg_left (hp c) (by linarith)
    have h6 : 0 ≤ ε * z c := mul_nonneg hε0.le (hz c)
    have := min_le_right (ε * η) (t / 2)
    have h7 : ε * t ≤ t / 16 := by rw [hε]; nlinarith
    have h8 : ε = t / 4 := hε
    nlinarith

end special

section strict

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

/-- a lottery with good gains against every optimum and every majority near it solves the election -/
lemma solvable_of (p : C → ℝ) (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) {x : ℝ}
    (h : ∀ (o : C) (Q : Finset N), Fintype.card N < 2 * Q.card →
      (∀ a, ∃ k, Walk (Gq rank Q) k a o) ∧ x ≤ ∑ a, p a * gain (Gq rank Q) a o) : Solvable rank (4 - x) := by
  classical
  refine ⟨p, ⟨hp, hp1⟩, fun d hd med hmed o => ?_⟩
  have ho := (hmed o).1
  simp only [Set.mem_ofPred_eq] at ho
  have hr0 : 0 ≤ med o := by
    have : (univ.filter (fun v => d v o ≤ med o)).Nonempty := by
      rw [← card_pos]; omega
    obtain ⟨v, hv⟩ := this
    exact (hd.1 v o).trans (mem_filter.1 hv).2
  obtain ⟨h1, h2⟩ := h o _ ho
  have hc : ∀ a, med a ≤ (4 - gain (Gq rank (univ.filter (fun v => d v o ≤ med o))) a o) * med o := by
    intro a
    have h3 := walk_cost hd (r := med o) (o := o) (fun v hv => (mem_filter.1 hv).2) _ a (dst_walk (h1 a))
    refine (hmed a).2 ?_
    simp only [Set.mem_ofPred_eq]
    refine lt_of_lt_of_le ho (Nat.mul_le_mul_left 2 (card_le_card fun v hv => ?_))
    refine mem_filter.2 ⟨mem_univ _, (h3 v hv).trans (le_of_eq ?_)⟩
    unfold gain; ring
  calc ∑ a, p a * med a
      ≤ ∑ a, (4 * p a - p a * gain (Gq rank (univ.filter (fun v => d v o ≤ med o))) a o) * med o :=
        sum_le_sum fun a _ => by nlinarith [mul_le_mul_of_nonneg_left (hc a) (hp a)]
    _ = (4 - ∑ a, p a * gain (Gq rank (univ.filter (fun v => d v o ≤ med o))) a o) * med o := by
        rw [← sum_mul, sum_sub_distrib, ← mul_sum, hp1, mul_one]
    _ ≤ (4 - x) * med o := mul_le_mul_of_nonneg_right (by linarith) hr0

lemma Solvable.mono {D D' : ℝ} (h : Solvable rank D) (hD : D ≤ D') : Solvable rank D' := by
  classical
  obtain ⟨p, hp, h⟩ := h
  refine ⟨p, hp, fun d hd med hmed o => (h d hd med hmed o).trans (mul_le_mul_of_nonneg_right hD ?_)⟩
  have ho := (hmed o).1
  simp only [Set.mem_ofPred_eq] at ho
  have : (univ.filter (fun v => d v o ≤ med o)).Nonempty := by
    rw [← card_pos]; omega
  obtain ⟨v, hv⟩ := this
  exact (hd.1 v o).trans (mem_filter.1 hv).2

variable {T : C → C → Prop}

omit [Fintype N] [Fintype C] in
lemma gain_mono {Q : Finset N} (hTG : ∀ a b, T a b → Gq rank Q a b) {a b : C} (h : ∃ k, Walk T k a b) :
    gain T a b ≤ gain (Gq rank Q) a b :=
  gain_ge (Walk.mono hTG _ _ _ (dst_walk h))

open Classical in
/-- an election in which the extreme metric of `o₀` is not supported by a majority -/
lemma Special.solve {τ π : C → C} (hT : IsTournament T) (h : Special T τ π) (hm : 4 ≤ Fintype.card C)
    (hS : ∀ a b, ∃ k, Walk T k a b) (hM : ∀ a b, T a b → Maj rank a b) (o₀ : C)
    (ho : Fintype.card N ≤ 2 * (univ.filter (fun v => ¬ FitS T τ π (rank v) o₀)).card)
    (hr : ∀ v, Function.Injective (rank v))
    {p : C → ℝ} {δ : ℝ} (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (h1 : ∀ o, o ≠ o₀ → 3 / (Fintype.card C : ℝ) + δ ≤ ∑ a, p a * gain T a o)
    (h2 : ∀ c, 3 / (Fintype.card C : ℝ) + δ ≤ ∑ a, p a * gain T a o₀ + 2 * p c) :
    Solvable rank (4 - (3 / (Fintype.card C : ℝ) + δ)) := by
  classical
  refine solvable_of p hp hp1 fun o Q hQ => ?_
  have hTG : ∀ a b, T a b → Gq rank Q a b := fun a b hab => (hM a b hab).meet hQ
  refine ⟨fun a => by obtain ⟨k, hk⟩ := hS a o; exact ⟨k, hk.mono hTG⟩, ?_⟩
  have base : ∀ a, p a * gain T a o ≤ p a * gain (Gq rank Q) a o := fun a =>
    mul_le_mul_of_nonneg_left (gain_mono hTG (hS a o)) (hp a)
  by_cases hoo : o = o₀
  swap
  · exact (h1 o hoo).trans (sum_le_sum fun a _ => base a)
  subst hoo
  obtain ⟨w, hw, hw2⟩ := inter ho hQ
  have hw2 := (mem_filter.1 hw2).2
  -- one candidate `c` gains two more
  have key : ∃ c, gain T c o + 2 ≤ gain (Gq rank Q) c o := by
    have gt : ∀ {c : C} {j k : ℕ}, Walk (Gq rank Q) k c o → (∀ i, i < j → ¬ Walk T i c o) → k + 1 ≤ j →
        gain T c o + 2 ≤ gain (Gq rank Q) c o := by
      intro c j k hk hi hj
      refine le_trans ?_ (gain_ge hk)
      have : j ≤ dst T c o := by
        by_contra hcon
        exact hi _ (by omega) (dst_walk (hS c o))
      have : ((k + 1 : ℕ) : ℝ) ≤ dst T c o := by exact_mod_cast hj.trans this
      push_cast at this
      unfold gain; linarith
    have w1 : ∀ {c}, Walk T 1 c o → T c o := by
      rintro c ⟨z, hz, rfl⟩; exact hz
    unfold FitS at hw2
    rw [not_and_or] at hw2
    rcases hw2 with hw2 | hw2
    · push Not at hw2
      obtain ⟨c, hc, hoc, hlt⟩ := hw2
      have hne : c ≠ o := by rintro rfl; exact hc rfl
      have hlt : rank w c < rank w o := lt_of_le_of_ne hlt fun e => hne (hr w e)
      refine ⟨c, gt (j := 2) (k := 1) (Walk.one ⟨w, hw, hlt⟩) ?_ le_rfl⟩
      intro i hi hwalk
      interval_cases i
      · exact hne hwalk
      · exact hT.asymm _ _ hoc (w1 hwalk)
    · rw [Classical.not_imp] at hw2
      obtain ⟨ho1, hw2⟩ := hw2
      have hco : Cov T o (π o) := by
        have := h.cov (π o) (by rw [h.tp, ho1]; exact (h.pne o).symm)
        rwa [h.tp, ho1] at this
      have far : ∀ i, i < 3 → ¬ Walk T i (π o) o := by
        intro i hi hwalk
        interval_cases i
        · exact h.pne o hwalk
        · exact hT.asymm _ _ hco.1 (w1 hwalk)
        · obtain ⟨z, hz, hz'⟩ := hwalk
          exact hT.asymm _ _ (hco.2 z hz) (w1 hz')
      refine ⟨π o, ?_⟩
      by_cases hlt : rank w o < rank w (π o)
      · have : ¬ ∀ c, τ c ≠ τ o → T c o → rank w c < rank w (π o) := fun h' => hw2 ⟨hlt, h'⟩
        push Not at this
        obtain ⟨c, hc, hco', hle⟩ := this
        have hne : c ≠ π o := by rintro rfl; exact hc (h.tp o)
        have hlt' : rank w (π o) < rank w c := lt_of_le_of_ne hle fun e => hne (hr w e).symm
        exact gt (j := 3) (k := 2) (Walk.two ⟨w, hw, hlt'⟩ (hTG _ _ hco')) far le_rfl
      · have hlt' : rank w (π o) < rank w o := lt_of_le_of_ne (not_lt.1 hlt) fun e => h.pne o (hr w e)
        exact gt (j := 3) (k := 1) (Walk.one ⟨w, hw, hlt'⟩) far (by norm_num)
  obtain ⟨c, hc⟩ := key
  refine (h2 c).trans ?_
  have e : ∑ a, p a * gain T a o + 2 * p c = ∑ a, (p a * gain T a o + if a = c then 2 * p c else 0) := by
    rw [sum_add_distrib, sum_ite_eq']; simp
  rw [e]
  refine sum_le_sum fun a _ => ?_
  by_cases hac : a = c
  · subst hac
    rw [ite_eq_left rfl]
    nlinarith [mul_le_mul_of_nonneg_left hc (hp a)]
  · rw [ite_eq_right hac, add_zero]; exact base a

/-- a tournament that is not strongly connected: play inside the top part `X` -/
lemma solve_top (hm : 4 ≤ Fintype.card C) (hr : ∀ v, Function.Injective (rank v)) (X : C → Prop)
    (hX : ∃ a, X a) (hX' : ∃ b, ¬ X b) (hM : ∀ a b, X a → ¬ X b → Maj rank a b) :
    Solvable rank (4 - 3 / ((Fintype.card C : ℝ) - 1)) := by
  classical
  have hm' : (4 : ℝ) ≤ Fintype.card C := by exact_mod_cast hm
  have h31 : 3 / ((Fintype.card C : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  let Y := {b : C // X b}
  have hYc : Fintype.card Y < Fintype.card C := by
    obtain ⟨z, hz⟩ := hX'
    exact Fintype.card_subtype_lt hz
  -- costs against optima that lose to `a`
  have cost3 : ∀ {d : N → C → ℝ}, IsConsistentMetric rank d → ∀ {med : C → ℝ}, IsMedianCost d med →
      ∀ {a o}, Maj rank a o → 0 ≤ med o ∧ med a ≤ 3 * med o := by
    intro d hd med hmed a o hao
    have ho := (hmed o).1
    simp only [Set.mem_ofPred_eq] at ho
    constructor
    · have : (univ.filter (fun v => d v o ≤ med o)).Nonempty := by
        rw [← card_pos]; omega
      obtain ⟨v, hv⟩ := this
      exact (hd.1 v o).trans (mem_filter.1 hv).2
    have h3 := walk_cost hd (r := med o) (o := o) (fun v hv => (mem_filter.1 hv).2) 1 a (Walk.one (hao.meet ho))
    refine (hmed a).2 ?_
    simp only [Set.mem_ofPred_eq]
    refine lt_of_lt_of_le ho (Nat.mul_le_mul_left 2 (card_le_card fun v hv => ?_))
    refine mem_filter.2 ⟨mem_univ _, (h3 v hv).trans (le_of_eq ?_)⟩
    push_cast; ring
  by_cases h3 : 3 ≤ Fintype.card Y
  · obtain ⟨p, hp0, hp1, hp⟩ := median_distortion_le h3 (fun v (b : Y) => rank v b)
      (fun v => (hr v).comp Subtype.val_injective)
    have hsum : ∀ f : C → ℝ, ∑ b, (if h : X b then p ⟨b, h⟩ else 0) * f b = ∑ b : Y, p b * f b := by
      intro f
      rw [← sum_filter_add_sum_filter_not univ X, sum_subtype (univ.filter X) (p := X) (by simp),
        sum_eq_zero (s := univ.filter (fun b => ¬ X b)), add_zero]
      · exact sum_congr rfl fun b _ => by rw [dite_eq_left b.2]
      · intro b hb; rw [dite_eq_right (mem_filter.1 hb).2, zero_mul]
    refine ⟨fun b => if h : X b then p ⟨b, h⟩ else 0, ⟨fun b => ?_, ?_⟩, fun d hd med hmed o => ?_⟩
    · dsimp only; split_ifs
      · exact hp0 _
      · exact le_rfl
    · have := hsum (fun _ => 1); simp only [mul_one] at this; rw [this, hp1]
    · rw [hsum]
      have h3' : (3 : ℝ) ≤ Fintype.card Y := by exact_mod_cast h3
      have hYc' : (Fintype.card Y : ℝ) ≤ (Fintype.card C : ℝ) - 1 := by
        have : ((Fintype.card Y + 1 : ℕ) : ℝ) ≤ Fintype.card C := by exact_mod_cast hYc
        push_cast at this; linarith
      by_cases ho : X o
      · have h4 := hp (fun v b => d v b) (fun v c => hd.1 v c) (fun v w a b => hd.2.1 v w a b)
          (fun v a b hab => hd.2.2 v a b hab) (fun b => med b) (fun c => hmed c) ⟨o, ho⟩
        refine h4.trans (mul_le_mul_of_nonneg_right ?_ ?_)
        · have := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 3 by norm_num) (by linarith) hYc'
          linarith
        · have ho := (hmed o).1
          simp only [Set.mem_ofPred_eq] at ho
          have : (univ.filter (fun v => d v o ≤ med o)).Nonempty := by
            rw [← card_pos]; omega
          obtain ⟨v, hv⟩ := this
          exact (hd.1 v o).trans (mem_filter.1 hv).2
      · have h5 : ∑ b : Y, p b * med b ≤ ∑ b : Y, p b * (3 * med o) :=
          sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (cost3 hd hmed (hM b o b.2 ho)).2 (hp0 b)
        rw [← sum_mul, hp1, one_mul] at h5
        obtain ⟨a, ha⟩ := hX
        have h6 := (cost3 hd hmed (hM a o ha ho)).1
        nlinarith
  · -- at most two candidates on top: one of them beats everybody
    obtain ⟨w, hw⟩ : ∃ w, ∀ b, b ≠ w → Maj rank w b := by
      obtain ⟨x, hx⟩ := hX
      by_cases hw : ∀ b, X b → b ≠ x → Maj rank x b
      · refine ⟨x, fun b hb => ?_⟩
        by_cases hXb : X b
        · exact hw b hXb hb
        · exact hM x b hx hXb
      · push Not at hw
        obtain ⟨y, hy, hyx, hxy⟩ := hw
        refine ⟨y, fun b hby => ?_⟩
        by_cases hXb : X b
        · by_cases hbx : b = x
          · subst hbx; exact (maj_total rank hr hyx).resolve_right hxy
          · exfalso
            apply h3
            have : ({⟨x, hx⟩, ⟨y, hy⟩, ⟨b, hXb⟩} : Finset Y).card = 3 := by
              rw [card_eq_three]
              exact ⟨_, _, _, fun e => hyx (Subtype.ext_iff.1 e).symm, fun e => hbx (Subtype.ext_iff.1 e).symm,
                fun e => hby (Subtype.ext_iff.1 e).symm, rfl⟩
            rw [← this]; exact card_le_univ _
        · exact hM y b hy hXb
    refine ⟨Pi.single w 1, ⟨fun c => ?_, ?_⟩, fun d hd med hmed o => ?_⟩
    · by_cases h : c = w
      · subst h; simp
      · simp [h]
    · simp
    · rw [sum_eq_single w (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same, one_mul]
      by_cases how : o = w
      · subst how
        have : ∃ b, b ≠ o := by
          by_contra hcon
          push Not at hcon
          have := Fintype.card_le_one_iff.2 fun a b => (hcon a).trans (hcon b).symm
          omega
        have ho := (hmed o).1
        simp only [Set.mem_ofPred_eq] at ho
        have : (univ.filter (fun v => d v o ≤ med o)).Nonempty := by
          rw [← card_pos]; omega
        obtain ⟨v, hv⟩ := this
        have h0 := (hd.1 v o).trans (mem_filter.1 hv).2
        nlinarith
      · obtain ⟨h6, h7⟩ := cost3 hd hmed (hw o how)
        nlinarith

/-- one bound below `4 - 3/m` for all elections with a given majority tournament -/
lemma per_tournament (hT : IsTournament T) (hm : 4 ≤ Fintype.card C) (he : Even (Fintype.card C)) :
    ∃ D : ℝ, D < 4 - 3 / (Fintype.card C : ℝ) ∧ ∀ (N : Type) [Fintype N] (rank : N → C → ℕ),
      (∀ v, Function.Injective (rank v)) → (∀ a b, T a b → Maj rank a b) → Solvable rank D := by
  classical
  have hne : Nonempty C := Fintype.card_pos_iff.1 (by omega)
  have hm' : (4 : ℝ) ≤ Fintype.card C := by exact_mod_cast hm
  by_cases hS : ∀ a b, ∃ k, Walk T k a b
  swap
  · refine ⟨4 - 3 / ((Fintype.card C : ℝ) - 1), ?_, ?_⟩
    · have := div_lt_div_of_pos_left (show (0 : ℝ) < 3 by norm_num) (show (0 : ℝ) < Fintype.card C - 1 by linarith)
        (show (Fintype.card C : ℝ) - 1 < Fintype.card C by linarith)
      linarith
    · intro N _ rank hr hM
      push Not at hS
      obtain ⟨a, b, hab⟩ := hS
      refine solve_top hm hr (fun x => ∃ k, Walk T k x b) ⟨b, 0, rfl⟩ ⟨a, by push Not; exact hab⟩ ?_
      rintro x y ⟨k, hk⟩ hy
      refine hM x y ((hT.total x y (by rintro rfl; exact hy ⟨k, hk⟩)).resolve_right fun h => hy ⟨k + 1, x, h, hk⟩)
  by_cases hsp : ∃ τ π, Special T τ π
  · obtain ⟨τ, π, h⟩ := hsp
    choose p δ hδ hp hp1 h1 h2 using fun o₀ => h.better hT hm o₀
    obtain ⟨o₁, -, hmin⟩ := (univ : Finset C).exists_min_image δ univ_nonempty
    refine ⟨4 - (3 / (Fintype.card C : ℝ) + δ o₁), by linarith [hδ o₁], ?_⟩
    intro N _ rank hr hM
    obtain ⟨o₀, ho₀⟩ : ∃ o₀, Fintype.card N ≤ 2 * (univ.filter (fun v => ¬ FitS T τ π (rank v) o₀)).card := by
      by_contra hcon
      push Not at hcon
      have a1 : ∀ o, Fintype.card N + 1 ≤ 2 * (univ.filter (fun v => FitS T τ π (rank v) o)).card := by
        intro o
        have := card_filter_add_card_filter_not (s := (univ : Finset N)) (fun v => FitS T τ π (rank v) o)
        rw [card_univ] at this
        have := hcon o
        omega
      have a2 : ∑ o : C, (Fintype.card N + 1) ≤ ∑ o : C, 2 * (univ.filter (fun v => FitS T τ π (rank v) o)).card :=
        sum_le_sum fun o _ => a1 o
      have a3 : ∑ o : C, 2 * (univ.filter (fun v => FitS T τ π (rank v) o)).card
          = ∑ v : N, 2 * (univ.filter (fun o => FitS T τ π (rank v) o)).card := by
        simp only [card_filter, ← mul_sum]
        rw [sum_comm]
      have a4 : ∑ v : N, 2 * (univ.filter (fun o => FitS T τ π (rank v) o)).card ≤ ∑ _v : N, Fintype.card C :=
        sum_le_sum fun v _ => h.fit_card hT hm (rank v)
      rw [a3] at a2
      have a5 := a2.trans a4
      simp only [sum_const, card_univ, smul_eq_mul] at a5
      nlinarith
    refine (h.solve hT hm hS hM o₀ ho₀ hr (hp o₀) (hp1 o₀) (h1 o₀) (h2 o₀)).mono ?_
    linarith [hmin o₀ (mem_univ _)]
  · obtain ⟨p, hp, hp1, hpg⟩ := minimax_strict (fun a b => gain T a b - 3 / (Fintype.card C : ℝ)) (by
      intro q hq hq1
      have ex : ∀ a, ∑ b, q b * (gain T a b - 3 / (Fintype.card C : ℝ))
          = ∑ b, q b * gain T a b - 3 / (Fintype.card C : ℝ) := by
        intro a; simp only [mul_sub, sum_sub_distrib, ← sum_mul, hq1, one_mul]
      by_cases hzero : ∃ z, q z = 0
      · obtain ⟨a, ha⟩ := reply_zero hT hm hq hq1 hzero
        exact ⟨a, by rw [ex]; linarith⟩
      · push Not at hzero
        rcases reply_full hT hm he (fun b => lt_of_le_of_ne (hq b) (hzero b).symm) hq1 with ⟨a, ha⟩ | h
        · exact ⟨a, by rw [ex]; linarith⟩
        · exact absurd h hsp)
    have ex : ∀ b, ∑ a, p a * (gain T a b - 3 / (Fintype.card C : ℝ))
        = ∑ a, p a * gain T a b - 3 / (Fintype.card C : ℝ) := by
      intro b; simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp1, one_mul]
    simp only [ex] at hpg
    obtain ⟨b₀, -, hb₀⟩ := (univ : Finset C).exists_min_image (fun b => ∑ a, p a * gain T a b) univ_nonempty
    refine ⟨4 - ∑ a, p a * gain T a b₀, by linarith [hpg b₀], ?_⟩
    intro N _ rank hr hM
    refine solvable_of p hp hp1 fun o Q hQ => ?_
    have hTG : ∀ a b, T a b → Gq rank Q a b := fun a b hab => (hM a b hab).meet hQ
    refine ⟨fun a => by obtain ⟨k, hk⟩ := hS a o; exact ⟨k, hk.mono hTG⟩, ?_⟩
    exact (hb₀ o (mem_univ _)).trans
      (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (gain_mono hTG (hS a o)) (hp a))

/-- **For an even number `m ≥ 4` of candidates some rule has median distortion strictly below `4 - 3/m`.** -/
theorem strict_upper (C : Type) [Fintype C] (hm : 4 ≤ Fintype.card C) (he : Even (Fintype.card C)) :
    ∃ D : ℝ, D < 4 - 3 / (Fintype.card C : ℝ) ∧ Achievable C D := by
  classical
  have key : ∀ T : C → C → Prop, ∃ D : ℝ, D < 4 - 3 / (Fintype.card C : ℝ) ∧ (IsTournament T →
      ∀ (N : Type) [Fintype N] (rank : N → C → ℕ), (∀ v, Function.Injective (rank v)) →
        (∀ a b, T a b → Maj rank a b) → Solvable rank D) := by
    intro T
    by_cases hT : IsTournament T
    · obtain ⟨D, h1, h2⟩ := per_tournament hT hm he
      exact ⟨D, h1, fun _ => h2⟩
    · exact ⟨4 - 3 / (Fintype.card C : ℝ) - 1, by linarith, fun h => absurd h hT⟩
  choose D hD hsol using key
  obtain ⟨T₁, -, hmax⟩ := (univ : Finset (C → C → Prop)).exists_max_image D univ_nonempty
  refine ⟨D T₁, hD T₁, fun N _ _ rank hr => ?_⟩
  obtain ⟨T, hT, hTw⟩ := exists_tournament rank hr
  exact (hsol T hT N rank hr hTw).mono (hmax T (mem_univ _))

end strict

section final

/-- The value for an even number `m` of candidates (exact for `m = 4` and `m = 6`):
`4 - 3/(m - 1 + 4(2^(m-1)+1)/(5*2^(m-1)+2))`. -/
noncomputable def evenValue (m : ℕ) : ℝ :=
  4 - 3 / ((m : ℝ) - 1 + 4 * (2 ^ (m - 1) + 1) / (5 * 2 ^ (m - 1) + 2))

lemma evenValue_eq (k : ℕ) : evenValue (2 * k + 2)
    = 4 - 3 * (5 * 4 ^ k + 1) / ((2 * k + 1) * (5 * 4 ^ k + 1) + 2 * (2 * 4 ^ k + 1)) := by
  have h : (2 : ℝ) ^ (2 * k + 2 - 1) = 2 * 4 ^ k := by
    rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega, pow_succ, pow_mul]; norm_num; ring
  have hp : (0 : ℝ) < 4 ^ k := by positivity
  unfold evenValue
  rw [h]
  have e : ((2 * k + 2 : ℕ) : ℝ) - 1 + 4 * (2 * 4 ^ k + 1) / (5 * (2 * 4 ^ k) + 2)
      = ((2 * k + 1) * (5 * 4 ^ k + 1) + 2 * (2 * 4 ^ k + 1)) / (5 * 4 ^ k + 1) := by
    push_cast; field_simp; ring
  rw [e, div_div_eq_mul_div]

/-- **Lower bound for every even number of candidates.** -/
theorem lower_even {m : ℕ} (hm : Even m) (h4 : 4 ≤ m) {D : ℝ} (hD : Achievable (Fin m) D) :
    evenValue m ≤ D := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 2 := by
    obtain ⟨r, hr⟩ := hm; exact ⟨r - 1, by omega⟩
  rw [evenValue_eq]
  refine lower_rk k (by omega) ?_
  have e : Fin (2 * k + 2) ≃ Cand k := finSuccEquiv (2 * k + 1)
  exact Solvable.rename e (hD (Voter k) (fun v c => rk k v (e c)) fun v => (rk_inj k v).comp e.injective)

/-- The value lies strictly between `4 - 3/(m-1)` and `4 - 3/m`. -/
theorem evenValue_between {m : ℕ} (hm : Even m) (h4 : 4 ≤ m) :
    4 - 3 / ((m : ℝ) - 1) < evenValue m ∧ evenValue m < 4 - 3 / (m : ℝ) := by
  have h : (3 : ℝ) < 2 ^ (m - 1) := by
    calc (3 : ℝ) < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (m - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast h4
  have h1 : 0 < 4 * ((2 : ℝ) ^ (m - 1) + 1) / (5 * 2 ^ (m - 1) + 2) := by positivity
  have h2 : 4 * ((2 : ℝ) ^ (m - 1) + 1) / (5 * 2 ^ (m - 1) + 2) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  unfold evenValue
  constructor
  · have := div_lt_div_of_pos_left (show (0 : ℝ) < 3 by norm_num) (show (0 : ℝ) < m - 1 by linarith)
      (show (m : ℝ) - 1 < m - 1 + 4 * (2 ^ (m - 1) + 1) / (5 * 2 ^ (m - 1) + 2) by linarith)
    linarith
  · have := div_lt_div_of_pos_left (show (0 : ℝ) < 3 by norm_num)
      (show (0 : ℝ) < m - 1 + 4 * (2 ^ (m - 1) + 1) / (5 * 2 ^ (m - 1) + 2) by linarith)
      (show (m : ℝ) - 1 + 4 * (2 ^ (m - 1) + 1) / (5 * 2 ^ (m - 1) + 2) < m by linarith)
    linarith

/-- **Four candidates**: the least achievable median distortion of a randomized rule is `29/9`. -/
theorem optimal_four : IsLeast {D : ℝ | Achievable (Fin 4) D} (29 / 9) := by
  refine ⟨achievable_four, fun D hD => ?_⟩
  have := lower_even (by decide) le_rfl hD
  unfold evenValue at this
  norm_num at this
  exact this

/-- **Six candidates**: the least achievable median distortion of a randomized rule is `547/157`. -/
theorem optimal_six : IsLeast {D : ℝ | Achievable (Fin 6) D} (547 / 157) := by
  refine ⟨achievable_six, fun D hD => ?_⟩
  have := lower_even (by decide) (by norm_num) hD
  unfold evenValue at this
  norm_num at this
  exact this

/-- **Every even number `m ≥ 4` of candidates**: no rule has median distortion below `evenValue m`, and some rule
has median distortion strictly below `4 - 3/m`. -/
theorem even_bounds {m : ℕ} (hm : Even m) (h4 : 4 ≤ m) :
    (∀ D : ℝ, Achievable (Fin m) D → evenValue m ≤ D) ∧ ∃ D : ℝ, D < 4 - 3 / (m : ℝ) ∧ Achievable (Fin m) D := by
  refine ⟨fun D hD => lower_even hm h4 hD, ?_⟩
  obtain ⟨D, h1, h2⟩ := strict_upper (Fin m) (by simpa using h4) (by simpa using hm)
  exact ⟨D, by simpa using h1, h2⟩

/-- **The value `4 - 3/m` is optimal exactly when `m` is odd.** -/
theorem optimal_iff_odd {m : ℕ} (hm : 3 ≤ m) :
    IsLeast {D : ℝ | Achievable (Fin m) D} (4 - 3 / (m : ℝ)) ↔ Odd m := by
  constructor
  · intro h
    by_contra hodd
    have he : Even m := Nat.not_odd_iff_even.1 hodd
    have h4 : 4 ≤ m := by
      obtain ⟨r, hr⟩ := he; omega
    obtain ⟨D, h1, h2⟩ := strict_upper (Fin m) (by simpa using h4) (by simpa using he)
    rw [Fintype.card_fin] at h1
    exact absurd (h.2 h2) (not_le.2 h1)
  · rintro ⟨k, rfl⟩
    exact optimal_odd k (by omega)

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
end OAMD.MedianEven
