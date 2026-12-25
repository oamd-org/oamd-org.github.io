import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Transversals of Latin squares of even order modulo four

Conjectures 15 and 44 of D. Best and I. M. Wanless, *Parity of transversals of Latin squares*, arXiv:1912.11230
(Conjectures 2.13 and 4.13 in Algebraic Combinatorics 3 (2020) 539-557), are true.

* `main`: the counts `N`, `E (n-1)`, `E (n-2)`, `E n` and `Esgn` in terms of the parity of `t i j`, for every even order.
* `conjecture_15`, `conjecture_44_zero`, `conjecture_44_two`: the statements of the paper.

Both conjectures were first proved in Lean in https://github.com/burgerge/latin-square-transversal-parity (13 December 2026).
This file is a separate, later proof and uses no code from there.

AI-generated; not reviewed by a person.
-/

open Finset

set_option linter.unusedSectionVars false

namespace OAMD.LatinParity

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Sums over all subsets -/

theorem half {M : Type*} [AddCommMonoid M] (y : α) (p : Finset α → Prop) [DecidablePred p]
    (hp : ∀ S, p Sᶜ ↔ p S) (g : Finset α → M) :
    ∑ S with p S, g S = ∑ S with (p S ∧ y ∉ S), (g S + g Sᶜ) := by
  rw [sum_add_distrib, ← sum_filter_add_sum_filter_not (univ.filter p) (fun S => y ∉ S) g,
    filter_filter, filter_filter]
  congr 1
  refine sum_nbij' (fun S => Sᶜ) (fun S => Sᶜ) ?_ ?_ ?_ ?_ ?_ <;> simp [hp]

theorem half_univ {M : Type*} [AddCommMonoid M] (y : α) (g : Finset α → M) :
    ∑ S, g S = ∑ S with y ∉ S, (g S + g Sᶜ) := by
  simpa using half y (fun _ => True) (by simp) g

theorem pw_step {M : Type*} [AddCommMonoid M] (φ : ℕ → M) {a : α} {X : Finset α} (ha : a ∉ X) :
    ∑ T ∈ (insert a X).powerset, φ T.card = ∑ T ∈ X.powerset, (φ T.card + φ (T.card + 1)) := by
  rw [sum_powerset_insert ha, sum_add_distrib]
  congr 1
  exact sum_congr rfl fun T hT => by
    rw [card_insert_of_notMem fun h => ha (mem_powerset.1 hT h)]

theorem pw_neg (X : Finset α) :
    ∑ T ∈ X.powerset, (-1 : ℤ) ^ T.card = if X.card = 0 then 1 else 0 := by
  simp only [Finset.sum_powerset_neg_one_pow_card, card_eq_zero]

theorem pw_one (X : Finset α) :
    ∑ _T ∈ X.powerset, (1 : ZMod 2) = if X.card = 0 then 1 else 0 := by
  rcases h : X.card with _ | k <;> simp [card_powerset, CharTwo.two_eq_zero, h]

theorem ev_succ {M : Type*} (k : ℕ) (a b : M) :
    (if Even (k + 1) then a else b) = if Even k then b else a := by
  by_cases h : Even k <;> simp [Nat.even_add_one, h]

theorem pw_aux (X : Finset α) :
    (∑ T ∈ X.powerset, (if Even T.card then (1 : ZMod 4) else 0) =
      if X.card = 0 then 1 else if X.card = 1 then 1 else if X.card = 2 then 2 else 0) ∧
    (∑ T ∈ X.powerset, (if Even T.card then (0 : ZMod 4) else 1) =
      if X.card = 0 then 0 else if X.card = 1 then 1 else if X.card = 2 then 2 else 0) := by
  induction X using Finset.induction_on with
  | empty => constructor <;> rfl
  | insert a X ha ih =>
    rw [pw_step (fun k => if Even k then (1 : ZMod 4) else 0) ha,
      pw_step (fun k => if Even k then (0 : ZMod 4) else 1) ha, card_insert_of_notMem ha,
      sum_add_distrib, sum_add_distrib]
    simp only [ev_succ]
    rw [ih.1, ih.2]
    rcases X.card with _ | _ | _ | k
    · decide
    · decide
    · decide
    · simp

theorem pw_choose (X : Finset α) :
    (∑ T ∈ X.powerset, ((T.card.choose 2 : ℕ) : ZMod 2) = if X.card = 2 then 1 else 0) ∧
    (∑ T ∈ X.powerset, ((T.card : ℕ) : ZMod 2) = if X.card = 1 then 1 else 0) := by
  induction X using Finset.induction_on with
  | empty => constructor <;> rfl
  | insert a X ha ih =>
    have h0 := pw_one X
    have h1 : ∀ k : ℕ, (((k + 1).choose 2 : ℕ) : ZMod 2) = (k : ZMod 2) + ((k.choose 2 : ℕ) : ZMod 2) := by
      intro k; rw [Nat.choose_succ_succ' k 1]; simp
    rw [pw_step (fun k => ((k.choose 2 : ℕ) : ZMod 2)) ha, pw_step (fun k => (k : ZMod 2)) ha,
      card_insert_of_notMem ha]
    simp only [h1, Nat.cast_add, Nat.cast_one, sum_add_distrib]
    rw [ih.1, ih.2, h0]
    rcases X.card with _ | _ | _ | k
    · decide
    · decide
    · decide
    · simp

/-- Reindex a sum over supersets of `I` by complements. -/
theorem sup_sum {M : Type*} [AddCommMonoid M] (I : Finset α) (g : Finset α → M) :
    ∑ S, (if I ⊆ S then g S else 0) = ∑ T ∈ Iᶜ.powerset, g Tᶜ := by
  rw [← sum_filter]
  refine sum_nbij' (fun S => Sᶜ) (fun S => Sᶜ) ?_ ?_ ?_ ?_ ?_
  · intro S; simp
  · intro T hT; simp only [mem_filter, mem_univ, true_and]
    exact subset_compl_comm.1 (mem_powerset.1 hT)
  all_goals simp

end OAMD.LatinParity
namespace OAMD.LatinParity

/-! ### Determinants of matrices with constant line sums -/

section Det

variable {α : Type*} [Fintype α] [DecidableEq α] {R : Type*} [CommRing R]

/-- `M` with row `i` and column `j` replaced by unit vectors. -/
def mC (M : Matrix α α R) (i j : α) : Matrix α α R := fun p q =>
  if p = i then (if q = j then 1 else 0) else if q = j then 0 else M p q

/-- `M` with row `i` and column `j` replaced by ones, except for a zero at `(i, j)`. -/
def mF (M : Matrix α α R) (i j : α) : Matrix α α R := fun p q =>
  if p = i then (if q = j then 0 else 1) else if q = j then 1 else M p q

/-- `M` with row `i` and column `j` replaced by ones. -/
def mG (M : Matrix α α R) (i j : α) : Matrix α α R := fun p q =>
  if p = i then 1 else if q = j then 1 else M p q

theorem det_col_const {A B : Matrix α α R} (c : α → R) (k : α) (hk : c k = 0)
    (h : ∀ p q, A p q = B p q + c q * B p k) : A.det = B.det := by
  rw [← Matrix.det_transpose A, ← Matrix.det_transpose B]
  exact Matrix.det_eq_of_forall_row_eq_smul_add_const c k hk fun p q => h q p

theorem prod_sgn (j : α) :
    ∏ q : α, (if q = j then (1 : R) else -1) = (-1) ^ (Fintype.card α - 1) := by
  rw [prod_ite]
  simp [filter_ne', card_erase_of_mem, Finset.card_univ]

theorem prod_sgn' (i : α) : ∏ q : α, (if q = i then (-1 : R) else 1) = -1 := by
  simp [prod_ite_eq']

theorem det_G (M : Matrix α α R) (i j : α) : (mG M i j).det = (mC M i j).det + (mF M i j).det := by
  have h1 : (mC M i j).det = ((mG M i j).updateCol j (Pi.single i 1)).det := by
    symm
    refine det_col_const (fun q => if q = j then 0 else 1) j
      (by simp) fun p q => ?_
    by_cases hp : p = i <;> by_cases hq : q = j <;> simp [mC, mG, Matrix.updateCol_apply, hp, hq]
  have h2 : (mF M i j) = ((mG M i j).updateCol j (fun p => 1 - Pi.single (M := fun _ => R) i 1 p)) := by
    ext p q
    by_cases hp : p = i <;> by_cases hq : q = j <;> simp [mF, mG, Matrix.updateCol_apply, hp, hq]
  rw [h1, h2, ← Matrix.det_updateCol_add]
  congr 1
  ext p q
  by_cases hp : p = i <;> by_cases hq : q = j <;> simp [mG, Matrix.updateCol_apply, hp, hq]

theorem det_lines (M : Matrix α α R) (i j : α) (k : R) (hr : ∀ p, ∑ q, M p q = k)
    (hc : ∀ q, ∑ p, M p q = k) :
    M.det = k * (Fintype.card α * (mC M i j).det + k * (mF M i j).det) := by
  set M1 := M.updateRow i 1 with hM1
  have e1 : M.det = k * M1.det := by
    have := Matrix.det_updateRow_sum M i (fun _ => (1 : R))
    rw [one_smul] at this
    rw [← this, hM1, ← Matrix.det_updateRow_smul]
    congr 2
    ext q
    simp only [one_smul, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← hc q]
    exact Finset.sum_apply q univ fun x => M x
  have e2 : M1.det = Fintype.card α * (mC M i j).det + k * (mF M i j).det := by
    have := Matrix.det_updateCol_sum M1 j (fun _ => (1 : R))
    rw [one_smul] at this
    have h1 : (mC M i j).det = (M1.updateCol j (Pi.single i 1)).det := by
      symm
      refine det_col_const (fun q => if q = j then 0 else 1) j
        (by simp) fun p q => ?_
      by_cases hp : p = i <;> by_cases hq : q = j <;>
        simp [mC, hM1, Matrix.updateCol_apply, Matrix.updateRow_apply, hp, hq]
    have h2 : (mF M i j) = (M1.updateCol j (fun p => 1 - Pi.single (M := fun _ => R) i 1 p)) := by
      ext p q
      by_cases hp : p = i <;> by_cases hq : q = j <;>
        simp [mF, hM1, Matrix.updateCol_apply, Matrix.updateRow_apply, hp, hq]
    rw [← this, h1, h2, ← Matrix.det_updateCol_smul, ← Matrix.det_updateCol_smul,
      ← Matrix.det_updateCol_add]
    congr 2
    ext p
    by_cases hp : p = i
    · subst hp; simp [hM1]
    · simp [hM1, Matrix.updateRow_apply, hp, hr p]
  rw [e1, e2]

theorem det_F_compl (hn : Even (Fintype.card α)) (M : Matrix α α R) (i j : α) :
    (mF (fun p q => 1 - M p q) i j).det = (mF M i j).det := by
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.2 ⟨i⟩
  have := det_col_const
    (A := mF (fun p q => 1 - M p q) i j)
    (B := Matrix.of fun p q => (if p = i then (-1 : R) else 1) *
      (Matrix.of fun p q => (if q = j then (1 : R) else -1) * mF M i j p q) p q)
    (fun q => if q = j then 0 else 1) j (by simp) (fun p q => by
      by_cases hp : p = i <;> by_cases hq : q = j <;> simp [mF, hp, hq] <;> ring)
  rw [this, Matrix.det_mul_column, Matrix.det_mul_row, prod_sgn', prod_sgn, ← mul_assoc,
    ← pow_succ', Nat.sub_add_cancel hpos, hn.neg_one_pow, one_mul]

theorem det_C_compl (hn : Even (Fintype.card α)) (M : Matrix α α R) (i j : α) :
    (mC (fun p q => 1 - M p q) i j).det = -((mC M i j).det + (mF M i j).det) := by
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.2 ⟨i⟩
  set B : Matrix α α R := fun p q => if p = i then (if q = j then 1 else 0) else
    if q = j then 1 else 1 - M p q with hB
  have h1 : B.det = (mC (fun p q => 1 - M p q) i j).det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_const (fun p => if p = i then 0 else 1) i (by simp)
      (fun p q => by by_cases hp : p = i <;> by_cases hq : q = j <;> simp [mC, hB, hp, hq])
  have h2 := det_col_const
    (A := mG M i j)
    (B := Matrix.of fun p q => (if q = j then (1 : R) else -1) * B p q)
    (fun q => if q = j then 0 else 1) j (by simp) (fun p q => by
      by_cases hp : p = i <;> by_cases hq : q = j <;> simp [mG, hB, hp, hq])
  rw [Matrix.det_mul_row, prod_sgn, h1, det_G] at h2
  have h3 : ((-1 : R) ^ (Fintype.card α - 1)) = -1 :=
    (Nat.Even.sub_odd hpos hn odd_one).neg_one_pow
  rw [h3] at h2
  linear_combination h2

end Det

end OAMD.LatinParity
namespace OAMD.LatinParity

/-! ### Latin squares with their two division tables -/

/-- A Latin square on `α` (rows, columns and symbols are all indexed by `α`) together with the maps
that recover the row from (symbol, column) and the column from (row, symbol). -/
structure Lat (α : Type*) where
  s : α → α → α
  r : α → α → α
  c : α → α → α
  sr : ∀ j k, s (r k j) j = k
  rs : ∀ i j, r (s i j) j = i
  sc : ∀ i k, s i (c i k) = k
  cs : ∀ i j, c i (s i j) = j

variable {α : Type*} [Fintype α] [DecidableEq α]

namespace Lat

/-- Exchange the roles of rows and symbols. -/
def sw (L : Lat α) : Lat α where
  s := L.r
  r := L.s
  c := fun k i => L.c i k
  sr := fun j k => L.rs k j
  rs := fun i j => L.sr j i
  sc := fun k i => by have := L.rs i (L.c i k); rwa [L.sc] at this
  cs := fun k j => by have := L.cs (L.r k j) j; rwa [L.sr] at this

/-- Exchange the roles of rows and columns. -/
def tr (L : Lat α) : Lat α where
  s := fun j i => L.s i j
  r := fun k i => L.c i k
  c := fun j k => L.r k j
  sr := fun i k => L.sc i k
  rs := fun j i => L.cs i j
  sc := fun j k => L.sr j k
  cs := fun j i => L.rs i j

def rowE (L : Lat α) (i : α) : α ≃ α := ⟨L.s i, L.c i, L.cs i, L.sc i⟩
def colE (L : Lat α) (j : α) : α ≃ α := ⟨fun i => L.s i j, fun k => L.r k j, fun i => L.rs i j, L.sr j⟩

/-- Symbols on the cells `(f j, j)`. -/
def im (L : Lat α) (f : α → α) : Finset α := univ.image fun j => L.s (f j) j

/-- The zero-one matrix of the cells with symbol in `S`. -/
def A (R : Type*) [CommRing R] (L : Lat α) (S : Finset α) : Matrix α α R :=
  fun i j => if L.s i j ∈ S then 1 else 0

def Hs (L : Lat α) (y : α) : ℕ := (univ.filter fun σ : Equiv.Perm α => L.im σ = {y}ᶜ).card
def Em (L : Lat α) (m : ℕ) : ℕ := (univ.filter fun σ : Equiv.Perm α => (L.im σ).card = m).card
open scoped Classical in
noncomputable def T (L : Lat α) (i j : α) : ℕ :=
  (univ.filter fun σ : Equiv.Perm α => σ j = i ∧ Set.InjOn (fun q => L.s (σ q) q) {j}ᶜ).card
def Epm (L : Lat α) : ℤ := ∑ σ ∈ univ.filter (fun σ : Equiv.Perm α => L.im σ = univ), ((Equiv.Perm.sign σ : ℤˣ) : ℤ)

variable {R : Type*} [CommRing R]

theorem A_row (L : Lat α) (S : Finset α) (i : α) : ∑ j, L.A R S i j = S.card := by
  have h : ∑ j, L.A R S i j = ∑ k, if k ∈ S then (1 : R) else 0 :=
    (L.rowE i).sum_comp (fun k => if k ∈ S then (1 : R) else 0)
  rw [h]; simp

theorem A_col (L : Lat α) (S : Finset α) (j : α) : ∑ i, L.A R S i j = S.card := by
  have h : ∑ i, L.A R S i j = ∑ k, if k ∈ S then (1 : R) else 0 :=
    (L.colE j).sum_comp (fun k => if k ∈ S then (1 : R) else 0)
  rw [h]; simp

theorem A_compl (L : Lat α) (S : Finset α) : L.A R Sᶜ = fun p q => 1 - L.A R S p q := by
  ext p q; by_cases h : L.s p q ∈ S <;> simp [A, h]

theorem det_A (L : Lat α) (S : Finset α) : (L.A R S).det =
    ∑ σ : Equiv.Perm α, (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : R) * if L.im σ ⊆ S then 1 else 0 := by
  rw [Matrix.det_apply']
  refine sum_congr rfl fun σ _ => ?_
  congr 1
  simp only [A, prod_boole]
  have hi : (∀ i ∈ univ, L.s (σ i) i ∈ S) ↔ L.im σ ⊆ S := by simp [im, image_subset_iff]
  split_ifs with h1 h2 h2
  exacts [rfl, absurd (hi.1 h1) h2, absurd (hi.2 h2) h1, rfl]

theorem weight (L : Lat α) (w : Finset α → R) : ∑ S, w S * (L.A R S).det =
    ∑ σ : Equiv.Perm α, (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : R) *
      ∑ S, if L.im σ ⊆ S then w S else 0 := by
  simp only [det_A, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun S _ => ?_
  split_ifs <;> ring

theorem sgn_two (σ : Equiv.Perm α) : (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ZMod 2) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> decide

theorem det_mC (L : Lat α) (S : Finset α) (i j : α) : (mC (L.A R S) i j).det =
    ∑ σ ∈ univ.filter (fun σ : Equiv.Perm α => σ j = i), (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : R) *
      if (({j}ᶜ : Finset α).image fun q => L.s (σ q) q) ⊆ S then 1 else 0 := by
  rw [Matrix.det_apply', sum_filter]
  refine sum_congr rfl fun σ _ => ?_
  by_cases h : σ j = i
  · rw [ite_eq_left h]
    congr 1
    rw [← mul_prod_erase univ _ (mem_univ j)]
    have h1 : mC (L.A R S) i j (σ j) j = 1 := by simp [mC, h]
    have h2 : ∀ q ∈ univ.erase j, mC (L.A R S) i j (σ q) q = if L.s (σ q) q ∈ S then 1 else 0 := by
      intro q hq
      have hq' := ne_of_mem_erase hq
      have : σ q ≠ i := fun h' => hq' (σ.injective (h'.trans h.symm))
      simp [mC, A, this, hq']
    rw [h1, one_mul, prod_congr rfl h2, prod_boole]
    have hi : (∀ q ∈ univ.erase j, L.s (σ q) q ∈ S) ↔
        (({j}ᶜ : Finset α).image fun q => L.s (σ q) q) ⊆ S := by simp [image_subset_iff]
    split_ifs with h1 h2 h2
    exacts [rfl, absurd (hi.1 h1) h2, absurd (hi.2 h2) h1, rfl]
  · rw [ite_eq_right h, prod_eq_zero (mem_univ j), mul_zero]
    simp [mC, h]

end Lat

theorem icc_two (I J : Finset α) :
    ∑ S, (if I ⊆ S then (if S ⊆ J then (1 : ZMod 2) else 0) else 0) = if I = J then 1 else 0 := by
  simp only [← ite_and, ← sum_filter]
  by_cases h : I ⊆ J
  · have : ∑ S with I ⊆ S ∧ S ⊆ J, (1 : ZMod 2) = ∑ _T ∈ (J \ I).powerset, (1 : ZMod 2) := by
      refine sum_nbij' (fun S => S \ I) (fun U => U ∪ I) ?_ ?_ ?_ ?_ ?_
      · intro S hS
        simp only [mem_filter, mem_univ, true_and] at hS
        exact mem_powerset.2 (sdiff_subset_sdiff hS.2 Subset.rfl)
      · intro U hU
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨subset_union_right, union_subset ((mem_powerset.1 hU).trans sdiff_subset) h⟩
      · intro S hS
        simp only [mem_filter, mem_univ, true_and] at hS
        exact sdiff_union_of_subset hS.1
      · intro U hU
        have hd : Disjoint U I := disjoint_of_subset_left (mem_powerset.1 hU) sdiff_disjoint
        exact union_sdiff_cancel_right hd
      · intro _ _; rfl
    rw [this, pw_one]
    refine if_congr ?_ rfl rfl
    rw [card_eq_zero, sdiff_eq_empty_iff_subset]
    exact ⟨fun h' => h.antisymm h', fun e => e ▸ Subset.rfl⟩
  · have h1 : I ≠ J := fun e => h (e ▸ Subset.rfl)
    rw [ite_eq_right h1]
    refine sum_eq_zero fun S hS => ?_
    simp only [mem_filter, mem_univ, true_and] at hS
    exact absurd (hS.1.trans hS.2) h

namespace Lat

theorem Hs_eq (L : Lat α) (y : α) :
    (L.Hs y : ZMod 2) = ∑ S with y ∉ S, (L.A (ZMod 2) S).det := by
  have h := L.weight (R := ZMod 2) (fun S => if S ⊆ {y}ᶜ then 1 else 0)
  simp only [icc_two, sgn_two, one_mul] at h
  rw [Hs, card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [← h, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  have : S ⊆ {y}ᶜ ↔ y ∉ S := by rw [subset_compl_comm, singleton_subset_iff, mem_compl]
  by_cases hy : y ∈ S <;> simp [this, hy]

theorem card_two (hn : Even (Fintype.card α)) (S : Finset α) : ((Sᶜ.card : ℕ) : ZMod 2) = S.card := by
  rw [card_compl, Nat.cast_sub (card_le_univ S), (ZMod.natCast_eq_zero_iff_even).2 hn]
  simp

theorem n_two (hn : Even (Fintype.card α)) : (Fintype.card α : ZMod 2) = 0 :=
  (ZMod.natCast_eq_zero_iff_even).2 hn

theorem det_two (hn : Even (Fintype.card α)) (L : Lat α) (S : Finset α) (i j : α) :
    (L.A (ZMod 2) S).det = S.card * (mF (L.A (ZMod 2) S) i j).det := by
  rw [det_lines _ i j _ (L.A_row S) (L.A_col S), n_two hn, zero_mul, zero_add, ← mul_assoc]
  congr 1
  generalize (S.card : ZMod 2) = x
  revert x; decide

theorem Hs_F (hn : Even (Fintype.card α)) (L : Lat α) (y i j : α) :
    (L.Hs y : ZMod 2) = ∑ S with y ∉ S, (S.card : ZMod 2) * (mF (L.A (ZMod 2) S) i j).det := by
  rw [Hs_eq]; exact sum_congr rfl fun S _ => L.det_two hn S i j

theorem T_eq (hn : Even (Fintype.card α)) (L : Lat α) (i j y : α) :
    (L.T i j : ZMod 2) = L.Hs y := by
  have h1 : (L.T i j : ZMod 2) = ∑ S, (S.card : ZMod 2) * (mC (L.A (ZMod 2) S) i j).det := by
    simp only [det_mC, sgn_two, one_mul, mul_sum]
    rw [sum_comm, T, ← filter_filter, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun σ _ => ?_
    simp only [mul_ite, mul_one, mul_zero]
    set I := ({j}ᶜ : Finset α).image fun q => L.s (σ q) q with hI
    rw [sup_sum I (fun S => (S.card : ZMod 2)), sum_congr rfl (fun T _ => card_two hn T),
      (pw_choose Iᶜ).2]
    have hc : ({j}ᶜ : Finset α).card = Fintype.card α - 1 := by rw [card_compl, card_singleton]
    have hle : I.card ≤ Fintype.card α - 1 := hc ▸ card_image_le
    have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.2 ⟨j⟩
    have hiff : (Set.InjOn (fun q => L.s (σ q) q) {j}ᶜ) ↔ Iᶜ.card = 1 := by
      have : (({j}ᶜ : Finset α) : Set α) = {j}ᶜ := by simp
      rw [← this, ← card_image_iff, ← hI, hc, card_compl]
      omega
    simp only [hiff]
    split_ifs <;> simp
  rw [h1, half_univ y, L.Hs_F hn y i j]
  refine sum_congr rfl fun S _ => ?_
  rw [card_two hn, ← mul_add, A_compl, det_C_compl hn]
  congr 1
  generalize (mC (L.A (ZMod 2) S) i j).det = a
  generalize (mF (L.A (ZMod 2) S) i j).det = b
  revert a b; decide

end Lat

end OAMD.LatinParity
namespace OAMD.LatinParity

namespace Lat

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### The signed count modulo four and `E (n-2)` modulo two -/

theorem compl_card (S : Finset α) : Sᶜ.card + S.card = Fintype.card α := by
  rw [card_compl]; exact Nat.sub_add_cancel (card_le_univ S)

theorem neg_pow_compl (hn : Even (Fintype.card α)) (S : Finset α) :
    (-1 : ℤ) ^ Sᶜ.card = (-1) ^ S.card := by
  have h := compl_card S
  rw [← h] at hn
  rcases Nat.even_or_odd S.card with h1 | h1
  · rw [h1.neg_one_pow, ((Nat.even_add.1 hn).2 h1).neg_one_pow]
  · rw [h1.neg_one_pow, (Nat.not_even_iff_odd.1 fun h2 =>
      Nat.not_even_iff_odd.2 h1 ((Nat.even_add.1 hn).1 h2)).neg_one_pow]

theorem pair_four (m k k' : ℕ) (h : k' + k = m + m) (C F : ℤ) :
    (4 : ℤ) ∣ ((-1) ^ k * (k * (((m + m : ℕ) : ℤ) * C + k * F)) +
      (-1) ^ k * (k' * (((m + m : ℕ) : ℤ) * (-(C + F)) + k' * F))) - (((m + m : ℕ) : ℤ) + 2) * (k * F) := by
  have hk' : (k' : ℤ) = m + m - k := by have : ((k' + k : ℕ) : ℤ) = ((m + m : ℕ) : ℤ) := by rw [h]
                                        push_cast at this; linarith
  rw [hk']
  rcases Nat.even_or_odd k with h1 | h1
  · rw [h1.neg_one_pow]
    obtain ⟨a, rfl⟩ := h1
    refine ⟨2 * m * a * C - m ^ 2 * C + 2 * a ^ 2 * F - 2 * m * a * F - a * F, ?_⟩
    push_cast; ring
  · rw [h1.neg_one_pow]
    obtain ⟨a, rfl⟩ := h1
    refine ⟨m ^ 2 * C - m * (2 * a + 1) * C - (2 * a + 1) * (a + 1) * F, ?_⟩
    push_cast; ring

theorem cast_F (L : Lat α) (S : Finset α) (i j : α) :
    (((mF (L.A ℤ S) i j).det : ℤ) : ZMod 2) = (mF (L.A (ZMod 2) S) i j).det := by
  have := (Int.castRingHom (ZMod 2)).map_det (mF (L.A ℤ S) i j)
  rw [Int.coe_castRingHom] at this
  rw [this]
  congr 1
  ext p q
  by_cases hp : p = i <;> by_cases hq : q = j <;> by_cases h : L.s p q ∈ S <;>
    simp [mF, A, hp, hq, h]

/-- The signed number of transversals modulo four. -/
theorem Epm_mod (hn : Even (Fintype.card α)) (L : Lat α) (y : α) :
    (4 : ℤ) ∣ L.Epm - ((Fintype.card α : ℤ) + 2) * L.Hs y := by
  have h1 : L.Epm = ∑ S : Finset α, (-1 : ℤ) ^ S.card * (L.A ℤ S).det := by
    rw [weight, Epm, sum_filter]
    refine sum_congr rfl fun σ _ => ?_
    rw [sup_sum (L.im σ) (fun S => (-1 : ℤ) ^ S.card),
      sum_congr rfl (fun T _ => neg_pow_compl hn T), pw_neg]
    have : L.im σ = univ ↔ (L.im σ)ᶜ.card = 0 := by rw [card_eq_zero, compl_eq_empty_iff]
    simp only [this]
    split_ifs <;> simp
  set Q : ℤ := ∑ S with y ∉ S, (S.card : ℤ) * (mF (L.A ℤ S) y y).det with hQ
  have h2 : (4 : ℤ) ∣ L.Epm - ((Fintype.card α : ℤ) + 2) * Q := by
    rw [h1, half_univ y, hQ, mul_sum, ← sum_sub_distrib]
    refine dvd_sum fun S _ => ?_
    rw [neg_pow_compl hn, det_lines _ y y _ (L.A_row S) (L.A_col S),
      det_lines _ y y _ (L.A_row Sᶜ) (L.A_col Sᶜ), A_compl, det_C_compl hn, det_F_compl hn]
    obtain ⟨m, hm⟩ := hn
    have := pair_four m S.card Sᶜ.card (by rw [compl_card, hm]) (mC (L.A ℤ S) y y).det (mF (L.A ℤ S) y y).det
    rw [← hm] at this
    exact this
  have h3 : (2 : ℤ) ∣ Q - L.Hs y := by
    have : ((Q - L.Hs y : ℤ) : ZMod 2) = 0 := by
      rw [Int.cast_sub, hQ, Int.cast_sum, Int.cast_natCast, L.Hs_F hn y y y, sub_eq_zero]
      refine sum_congr rfl fun S _ => ?_
      rw [Int.cast_mul, cast_F, Int.cast_natCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 this
  obtain ⟨m, hm⟩ := hn
  obtain ⟨a, ha⟩ := h2
  obtain ⟨b, hb⟩ := h3
  rw [hm] at ha ⊢
  push_cast at ha ⊢
  exact ⟨a + (m + 1) * b, by linear_combination ha + (2 * (m : ℤ) + 2) * hb⟩

theorem choose_pair (m k k' : ℕ) (h : k' + k = m + m) :
    (k : ZMod 2) * ((k'.choose 2 : ℕ) + (k.choose 2 : ℕ)) = (m + 1) * k := by
  rcases Nat.even_or_odd k with h1 | h1
  · rw [(ZMod.natCast_eq_zero_iff_even).2 h1]; ring
  · obtain ⟨a, rfl⟩ := h1
    obtain ⟨b, rfl⟩ : ∃ b, k' = 2 * b + 1 := ⟨m - a - 1, by omega⟩
    have hm : m = a + b + 1 := by omega
    have hc : ∀ a : ℕ, (((2 * a + 1).choose 2 : ℕ) : ZMod 2) = a := by
      intro a
      have : (2 * a + 1).choose 2 = a * (2 * a + 1) := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel]
        exact Nat.div_eq_of_eq_mul_left two_pos (by ring)
      rw [this]; push_cast
      linear_combination (a : ZMod 2) ^ 2 * (CharTwo.two_eq_zero (R := ZMod 2))
    rw [hc, hc, hm]; push_cast
    linear_combination (-(2 * (a : ZMod 2) + 1)) * (CharTwo.two_eq_zero (R := ZMod 2))

/-- Diagonals with `n - 2` symbols, modulo two. -/
theorem E_two (m : ℕ) (hm : Fintype.card α = m + m) (L : Lat α) (y : α) :
    (L.Em (Fintype.card α - 2) : ZMod 2) = (m + 1) * L.Hs y := by
  have hn : Even (Fintype.card α) := ⟨m, hm⟩
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.2 ⟨y⟩
  have h1 : (L.Em (Fintype.card α - 2) : ZMod 2) =
      ∑ S : Finset α, ((Sᶜ.card.choose 2 : ℕ) : ZMod 2) * (L.A (ZMod 2) S).det := by
    rw [weight, Em, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [sgn_two, one_mul, sup_sum (L.im σ) (fun S => ((Sᶜ.card.choose 2 : ℕ) : ZMod 2))]
    simp only [compl_compl]
    rw [(pw_choose (L.im σ)ᶜ).1]
    have := compl_card (L.im σ)
    have : (L.im σ).card = Fintype.card α - 2 ↔ (L.im σ)ᶜ.card = 2 := by omega
    simp only [this]
    split_ifs <;> simp
  rw [h1, half_univ y, L.Hs_F hn y y y, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [compl_compl, det_two hn L S y y, det_two hn L Sᶜ y y, card_two hn, A_compl, det_F_compl hn]
  have := choose_pair m S.card Sᶜ.card (by rw [compl_card, hm])
  linear_combination (mF (L.A (ZMod 2) S) y y).det * this

end Lat

end OAMD.LatinParity
namespace OAMD.LatinParity

namespace Lat

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Rows and symbols on the same footing -/

/-- Number of cells in column `j` with row in `R` and symbol in `S`. -/
def N (L : Lat α) (R S : Finset α) (j : α) : ℕ := (R.filter fun i => L.s i j ∈ S).card

theorem N_sw (L : Lat α) (R S : Finset α) (j : α) : L.sw.N S R j = L.N R S j := by
  refine card_nbij' (fun k => L.r k j) (fun i => L.s i j) ?_ ?_ ?_ ?_
  · intro k hk
    have h := mem_filter.1 hk
    refine mem_filter.2 ⟨h.2, ?_⟩
    rw [L.sr]; exact h.1
  · intro k hk
    have h := mem_filter.1 hk
    refine mem_filter.2 ⟨h.2, ?_⟩
    change L.r (L.s k j) j ∈ R
    rw [L.rs]; exact h.1
  · intro k _; exact L.sr j k
  · intro k _; exact L.rs k j

theorem card_col (L : Lat α) (S : Finset α) (j : α) : (univ.filter fun i => L.s i j ∈ S).card = S.card := by
  refine card_nbij' (fun i => L.s i j) (fun k => L.r k j) ?_ ?_ ?_ ?_
  · intro i hi; simpa using hi
  · intro k hk; simpa [L.sr] using hk
  · intro k _; exact L.rs k j
  · intro k _; exact L.sr j k

theorem N_compl_left (L : Lat α) (R S : Finset α) (j : α) : L.N Rᶜ S j + L.N R S j = S.card := by
  rw [N, N, ← card_union_of_disjoint (disjoint_filter_filter (disjoint_compl_left)),
    ← filter_union, union_comm, union_compl, card_col]

theorem N_compl_right (L : Lat α) (R S : Finset α) (j : α) : L.N R Sᶜ j + L.N R S j = R.card := by
  rw [← L.N_sw, ← L.N_sw R S, N_compl_left]

theorem N_sum (L : Lat α) (R S : Finset α) : ∑ j, L.N R S j = R.card * S.card := by
  simp only [N, card_filter]
  rw [sum_comm, card_eq_sum_ones, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have h : ∑ j, (if L.s i j ∈ S then 1 else 0) = ∑ k, if k ∈ S then 1 else 0 :=
    (L.rowE i).sum_comp (fun k => if k ∈ S then 1 else 0)
  rw [one_mul, h]
  simp

/-- `1` if every column contains an odd number of cells of `R × S`, otherwise `0`. -/
def p (L : Lat α) (R S : Finset α) : ℤ := if ∀ j, Odd (L.N R S j) then 1 else 0

theorem p_sw (L : Lat α) (R S : Finset α) : L.sw.p S R = L.p R S := by
  simp only [p, N_sw]

theorem p_compl_left (L : Lat α) (R S : Finset α) (h : Even S.card) : L.p Rᶜ S = L.p R S := by
  have : ∀ j, Odd (L.N Rᶜ S j) ↔ Odd (L.N R S j) := fun j => by
    have h1 := L.N_compl_left R S j
    rw [← h1] at h
    rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, Nat.even_add.1 h]
  simp only [p, this]

theorem p_compl_right (L : Lat α) (R S : Finset α) (h : Even R.card) : L.p R Sᶜ = L.p R S := by
  have := L.sw.p_compl_left S R h
  rwa [p_sw, p_sw] at this

theorem even_sum_odd (hn : Even (Fintype.card α)) (f : α → ℕ) (hf : ∀ j, Odd (f j)) :
    Even (∑ j, f j) := by
  rw [← ZMod.natCast_eq_zero_iff_even, Nat.cast_sum,
    sum_congr rfl fun j _ => (ZMod.natCast_eq_one_iff_odd).2 (hf j)]
  simp [n_two hn]

theorem p_odd (hn : Even (Fintype.card α)) (L : Lat α) (R S : Finset α) (hR : Odd R.card)
    (hS : Odd S.card) : L.p R S = 0 := by
  rw [p, ite_eq_right]
  intro h
  have := even_sum_odd hn _ h
  rw [N_sum] at this
  exact Nat.not_even_iff_odd.2 (hR.mul hS) this

/-- Inclusion-exclusion over the rows. -/
theorem per_incl (hn : Even (Fintype.card α)) (L : Lat α) (S : Finset α) :
    ((univ.filter fun σ : Equiv.Perm α => L.im σ ⊆ S).card : ℤ) =
      ∑ R : Finset α, (-1 : ℤ) ^ R.card * ∏ j, (L.N R S j : ℤ) := by
  have h1 : ∀ R : Finset α, ∏ j, (L.N R S j : ℤ) =
      ∑ f : α → α, if univ.image f ⊆ R then (if L.im f ⊆ S then (1 : ℤ) else 0) else 0 := by
    intro R
    have : ∀ j, (L.N R S j : ℤ) = ∑ i ∈ R, if L.s i j ∈ S then (1 : ℤ) else 0 := by
      intro j; rw [N, card_filter]; push_cast; rfl
    simp only [this]
    rw [prod_univ_sum, ← sum_filter]
    refine sum_congr ?_ fun f _ => ?_
    · ext f; simp [image_subset_iff]
    · rw [prod_boole]
      have hi : (∀ i ∈ univ, L.s (f i) i ∈ S) ↔ L.im f ⊆ S := by simp [im, image_subset_iff]
      split_ifs with h1 h2 h2
      exacts [rfl, absurd (hi.1 h1) h2, absurd (hi.2 h2) h1, rfl]
  simp only [h1, mul_sum]
  rw [sum_comm]
  have h2 : ∀ f : α → α, ∑ R : Finset α, (-1 : ℤ) ^ R.card *
      (if univ.image f ⊆ R then (if L.im f ⊆ S then (1 : ℤ) else 0) else 0) =
      if Function.Bijective f then (if L.im f ⊆ S then (1 : ℤ) else 0) else 0 := by
    intro f
    have e : ∀ R : Finset α, (-1 : ℤ) ^ R.card *
      (if univ.image f ⊆ R then (if L.im f ⊆ S then (1 : ℤ) else 0) else 0) =
      (if univ.image f ⊆ R then (-1 : ℤ) ^ R.card else 0) * (if L.im f ⊆ S then (1 : ℤ) else 0) := by
      intro R; split_ifs <;> ring
    simp only [e]
    rw [← sum_mul, sup_sum (univ.image f) (fun S => (-1 : ℤ) ^ S.card),
      sum_congr rfl (fun T _ => neg_pow_compl hn T), pw_neg]
    have : (univ.image f)ᶜ.card = 0 ↔ Function.Bijective f := by
      rw [card_eq_zero, compl_eq_empty_iff, ← Finite.surjective_iff_bijective, eq_univ_iff_forall]
      simp [Function.Surjective]
    simp only [this]
    split_ifs <;> simp
  simp only [h2]
  rw [← sum_filter, ← sum_filter, filter_filter, card_eq_sum_ones, Nat.cast_sum]
  refine sum_bij (fun σ _ => ⇑σ) ?_ ?_ ?_ ?_
  · intro σ hσ; simp only [mem_filter, mem_univ, true_and] at hσ ⊢; exact ⟨σ.bijective, hσ⟩
  · intro σ _ τ _ h; exact DFunLike.coe_injective h
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf
    exact ⟨Equiv.ofBijective f hf.1, by simpa using hf.2, rfl⟩
  · intro _ _; simp

theorem prod_two (L : Lat α) (R S : Finset α) :
    ((∏ j, (L.N R S j : ℤ) : ℤ) : ZMod 2) = (L.p R S : ZMod 2) := by
  rw [p]
  split_ifs with h
  · rw [Int.cast_prod, prod_congr rfl fun j _ => by
      rw [Int.cast_natCast, (ZMod.natCast_eq_one_iff_odd).2 (h j)]]
    simp
  · push Not at h
    obtain ⟨j, hj⟩ := h
    rw [Int.cast_prod, prod_eq_zero (mem_univ j)]
    · simp
    · rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff_even]; exact hj

theorem Hs_p (hn : Even (Fintype.card α)) (L : Lat α) (y : α) :
    (L.Hs y : ZMod 2) = ((∑ S with y ∉ S, ∑ R, L.p R S : ℤ) : ZMod 2) := by
  rw [Hs_eq, Int.cast_sum]
  refine sum_congr rfl fun S _ => ?_
  have h1 : (L.A (ZMod 2) S).det = (((univ.filter fun σ : Equiv.Perm α => L.im σ ⊆ S).card : ℤ) : ZMod 2) := by
    rw [det_A, card_filter]; simp [sgn_two]
  rw [h1, per_incl hn, Int.cast_sum, Int.cast_sum]
  refine sum_congr rfl fun R _ => ?_
  rw [Int.cast_mul, prod_two]
  rcases neg_one_pow_eq_or ℤ R.card with h | h <;> rw [h] <;> simp

end Lat

end OAMD.LatinParity
namespace OAMD.LatinParity

namespace Lat

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Character sums: exchanging rows and symbols -/

theorem even_compl (hn : Even (Fintype.card α)) (S : Finset α) : Even Sᶜ.card ↔ Even S.card := by
  have h := compl_card S
  rw [← h] at hn
  exact Nat.even_add.1 hn

theorem odd_compl (hn : Even (Fintype.card α)) (S : Finset α) : Odd Sᶜ.card ↔ Odd S.card := by
  rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, even_compl hn]

theorem half_even (hn : Even (Fintype.card α)) (y : α) (g : Finset α → ℤ)
    (hg : ∀ S, Even S.card → g Sᶜ = g S) :
    ∑ S with Even S.card, g S = 2 * ∑ S with (Even S.card ∧ y ∉ S), g S := by
  rw [half y (fun S => Even S.card) (even_compl hn), mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [hg S (mem_filter.1 hS).2.1]; ring

theorem half_odd (hn : Even (Fintype.card α)) (y : α) (g : Finset α → ℤ)
    (hg : ∀ S, Odd S.card → g Sᶜ = g S) :
    ∑ S with Odd S.card, g S = 2 * ∑ S with (Odd S.card ∧ y ∉ S), g S := by
  rw [half y (fun S => Odd S.card) (odd_compl hn), mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [hg S (mem_filter.1 hS).2.1]; ring

theorem split_parity (g : Finset α → ℤ) :
    ∑ S, g S = ∑ S with Even S.card, g S + ∑ S with Odd S.card, g S := by
  rw [← sum_filter_add_sum_filter_not univ (fun S : Finset α => Even S.card) g]
  simp only [Nat.not_even_iff_odd]

/-- Sum over `R` odd and `S` even. -/
def a (L : Lat α) : ℤ := ∑ R with Odd R.card, ∑ S with Even S.card, L.p R S

theorem odd_part (hn : Even (Fintype.card α)) (L : Lat α) (i : α) (R : Finset α) :
    (2 : ℤ) ∣ ∑ S with Odd S.card, L.p R S := by
  rcases Nat.even_or_odd R.card with h | h
  · rw [half_odd hn i _ fun S _ => L.p_compl_right R S h]; exact dvd_mul_right _ _
  · rw [sum_eq_zero fun S hS => L.p_odd hn R S h (mem_filter.1 hS).2]; exact dvd_zero _

theorem two_x (hn : Even (Fintype.card α)) (L : Lat α) (i : α) :
    (4 : ℤ) ∣ 2 * ∑ R with i ∉ R, ∑ S, L.p R S - L.a := by
  have h1 : L.a = 2 * ∑ R with (Odd R.card ∧ i ∉ R), ∑ S with Even S.card, L.p R S :=
    half_odd hn i _ fun R _ => sum_congr rfl fun S hS => L.p_compl_left R S (mem_filter.1 hS).2
  have h2 : ∑ R with i ∉ R, ∑ S, L.p R S =
      ∑ R with (Even R.card ∧ i ∉ R), ∑ S, L.p R S +
      ∑ R with (Odd R.card ∧ i ∉ R), ∑ S with Even S.card, L.p R S := by
    rw [← sum_filter_add_sum_filter_not (univ.filter fun R : Finset α => i ∉ R)
      (fun S : Finset α => Even S.card), filter_filter, filter_filter]
    congr 1
    · refine sum_congr ?_ fun _ _ => rfl
      ext R; simp [and_comm]
    · refine sum_congr ?_ fun R hR => ?_
      · ext R; simp [and_comm]
      · rw [split_parity, sum_eq_zero (s := univ.filter fun S : Finset α => Odd S.card), add_zero]
        intro S hS
        exact L.p_odd hn R S (mem_filter.1 hR).2.1 (mem_filter.1 hS).2
  have h3 : (2 : ℤ) ∣ ∑ R with (Even R.card ∧ i ∉ R), ∑ S, L.p R S := by
    refine dvd_sum fun R hR => ?_
    rw [split_parity]
    refine dvd_add ?_ (L.odd_part hn i R)
    rw [half_even hn i _ fun S _ => L.p_compl_right R S (mem_filter.1 hR).2.1]
    exact dvd_mul_right _ _
  obtain ⟨c, hc⟩ := h3
  exact ⟨c, by rw [h1, h2, hc]; ring⟩

def eps (L : Lat α) (R C S : Finset α) : ℤ := ∏ j ∈ C, (-1 : ℤ) ^ L.N R S j

theorem eps_sw (L : Lat α) (R C S : Finset α) : L.sw.eps S C R = L.eps R C S := by
  simp only [eps, N_sw]

theorem eps_row (L : Lat α) (R C S : Finset α) : L.eps R C S = ∏ i ∈ R, (-1 : ℤ) ^ L.tr.N C S i := by
  have h : ∀ (M : Lat α) (R : Finset α) (j : α),
      (-1 : ℤ) ^ M.N R S j = ∏ i ∈ R, if M.s i j ∈ S then (-1 : ℤ) else 1 := by
    intro M R j; rw [prod_ite]; simp [N]
  simp only [eps, h]
  rw [prod_comm]
  rfl

theorem sum_char (g : α → ℕ) :
    ∑ R : Finset α, ∏ i ∈ R, (-1 : ℤ) ^ g i =
      2 ^ Fintype.card α * if ∀ i, Even (g i) then 1 else 0 := by
  have h := (prod_one_add (f := fun i => (-1 : ℤ) ^ g i) (univ : Finset α)).symm
  rw [powerset_univ] at h
  rw [h]
  split_ifs with h1
  · rw [prod_congr rfl fun i _ => by rw [(h1 i).neg_one_pow]]
    norm_num [prod_const, Finset.card_univ]
  · push Not at h1
    obtain ⟨i, hi⟩ := h1
    rw [mul_zero, prod_eq_zero (mem_univ i)]
    rw [(Nat.not_even_iff_odd.1 (by simpa using hi)).neg_one_pow]; norm_num

theorem sum_char' (g : α → ℕ) :
    ∑ C : Finset α, (-1 : ℤ) ^ C.card * ∏ i ∈ C, (-1 : ℤ) ^ g i =
      2 ^ Fintype.card α * if ∀ i, Odd (g i) then 1 else 0 := by
  have h := sum_char (fun i => g i + 1)
  simp only [Nat.even_add_one, Nat.not_even_iff_odd] at h
  rw [← h]
  refine sum_congr rfl fun C _ => ?_
  simp only [pow_succ, prod_mul_distrib, prod_const]
  ring

theorem vanish (hn : Even (Fintype.card α)) (L : Lat α) (y : α) (R C : Finset α) (hR : Odd R.card)
    (hC : Odd C.card) : ∑ S with Even S.card, L.eps R C S = 0 := by
  rw [half y (fun S => Even S.card) (even_compl hn)]
  refine sum_eq_zero fun S _ => ?_
  have h : ∀ j, (-1 : ℤ) ^ L.N R Sᶜ j = -1 * (-1) ^ L.N R S j := by
    intro j
    have h1 := L.N_compl_right R S j
    rw [← h1] at hR
    rcases Nat.even_or_odd (L.N R S j) with h2 | h2
    · rw [h2.neg_one_pow, (Nat.odd_add.1 hR |>.2 h2).neg_one_pow]; rfl
    · have : Even (L.N R Sᶜ j) := by
        rw [← Nat.not_odd_iff_even]; intro h3
        exact Nat.not_even_iff_odd.2 h2 (Nat.odd_add.1 hR |>.1 h3)
      rw [h2.neg_one_pow, this.neg_one_pow]; rfl
  simp only [eps, h, prod_mul_distrib, prod_const, hC.neg_one_pow]
  ring

def w (L : Lat α) : ℤ :=
  ∑ R with Even R.card, ∑ C with Even C.card, ∑ S with Even S.card, L.eps R C S
def v (L : Lat α) : ℤ :=
  ∑ R with Odd R.card, ∑ C with Even C.card, ∑ S with Even S.card, L.eps R C S

theorem w_sw (L : Lat α) : L.sw.w = L.w := by
  simp only [w, eps_sw]
  rw [sum_comm]
  rw [sum_congr rfl fun C _ => sum_comm]
  rw [sum_comm]

theorem a_v (hn : Even (Fintype.card α)) (L : Lat α) (y : α) : 2 ^ Fintype.card α * L.a = L.v := by
  rw [a, v, mul_sum]
  refine sum_congr rfl fun R hR => ?_
  have hR := (mem_filter.1 hR).2
  have h1 : ∀ S, 2 ^ Fintype.card α * L.p R S =
      ∑ C with Even C.card, L.eps R C S - ∑ C with Odd C.card, L.eps R C S := by
    intro S
    rw [p, ← sum_char', split_parity, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · exact sum_congr rfl fun C hC => by rw [(mem_filter.1 hC).2.neg_one_pow, one_mul]; rfl
    · exact sum_congr rfl fun C hC => by rw [(mem_filter.1 hC).2.neg_one_pow, neg_one_mul]; rfl
  simp only [mul_sum, h1, sum_sub_distrib]
  rw [sum_comm, sum_comm (s := univ.filter fun S : Finset α => Even S.card)
    (t := univ.filter fun S : Finset α => Odd S.card),
    sum_eq_zero (s := univ.filter fun S : Finset α => Odd S.card), sub_zero]
  exact fun C hC => L.vanish hn y R C hR (mem_filter.1 hC).2

theorem w_v (hn : Even (Fintype.card α)) (L : Lat α) (y : α) :
    2 ^ Fintype.card α * 4 ∣ L.w + L.v := by
  have h1 : L.w + L.v = ∑ C with Even C.card, ∑ S with Even S.card, ∑ R, L.eps R C S := by
    rw [w, v, ← split_parity fun R => ∑ C with Even C.card, ∑ S with Even S.card, L.eps R C S,
      sum_comm]
    exact sum_congr rfl fun C _ => sum_comm
  set q : Finset α → Finset α → ℤ := fun C S => if ∀ i, Even (L.tr.N C S i) then 1 else 0 with hq
  have h2 : ∀ C S, ∑ R, L.eps R C S = 2 ^ Fintype.card α * q C S := by
    intro C S; simp only [eps_row, sum_char, hq]
  have q1 : ∀ C S, Even S.card → q Cᶜ S = q C S := by
    intro C S hS
    have : ∀ j, Even (L.tr.N Cᶜ S j) ↔ Even (L.tr.N C S j) := fun j => by
      have h1 := L.tr.N_compl_left C S j
      rw [← h1] at hS
      exact Nat.even_add.1 hS
    simp only [hq, this]
  have q2 : ∀ C S, Even C.card → q C Sᶜ = q C S := by
    intro C S hS
    have : ∀ j, Even (L.tr.N C Sᶜ j) ↔ Even (L.tr.N C S j) := fun j => by
      have h1 := L.tr.N_compl_right C S j
      rw [← h1] at hS
      exact Nat.even_add.1 hS
    simp only [hq, this]
  simp only [h1, h2, ← mul_sum]
  refine mul_dvd_mul_left _ ?_
  rw [half_even hn y _ fun C _ => sum_congr rfl fun S hS => q1 C S (mem_filter.1 hS).2]
  rw [sum_congr rfl fun C hC => half_even hn y _ fun S _ => q2 C S (mem_filter.1 hC).2.1, ← mul_sum,
    ← mul_assoc]
  exact dvd_mul_right _ _

theorem a_sw (hn : Even (Fintype.card α)) (L : Lat α) (y : α) : (4 : ℤ) ∣ L.a - L.sw.a := by
  have h : (2 : ℤ) ^ Fintype.card α * 4 ∣ 2 ^ Fintype.card α * (L.a - L.sw.a) := by
    have := dvd_sub (L.w_v hn y) (L.sw.w_v hn y)
    rw [w_sw] at this
    rw [mul_sub, a_v hn L y, a_v hn L.sw y]
    convert this using 1; ring
  exact (mul_dvd_mul_iff_left (by positivity)).1 h

theorem Hs_x (hn : Even (Fintype.card α)) (L : Lat α) (i : α) :
    (L.sw.Hs i : ZMod 2) = ((∑ R with i ∉ R, ∑ S, L.p R S : ℤ) : ZMod 2) := by
  rw [Hs_p hn]; simp only [p_sw]

/-- Exchanging rows and symbols does not change the parity of `Hs`. -/
theorem Hs_sw (hn : Even (Fintype.card α)) (L : Lat α) (i y : α) :
    (L.sw.Hs i : ZMod 2) = L.Hs y := by
  have h1 := L.two_x hn i
  have h2 := L.sw.two_x hn y
  have h3 := L.a_sw hn y
  rw [L.Hs_x hn i, show L.Hs y = L.sw.sw.Hs y from rfl, L.sw.Hs_x hn y, ← sub_eq_zero, ← Int.cast_sub]
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 ?_
  push_cast
  omega

end Lat

end OAMD.LatinParity
namespace OAMD.LatinParity

namespace Lat

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Diagonals with `n - 1` symbols modulo four -/

theorem even_mul_four {x y z : ℕ} (hx : Even x) (hy : Even y) : ((x * (y * z) : ℕ) : ZMod 4) = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a * b * z, by ring⟩

theorem prod_zero_four (f : α → ℕ) {i j : α} (hij : j ≠ i) (hi : Even (f i)) (hj : Even (f j)) :
    ∏ k, (f k : ZMod 4) = 0 := by
  rw [← mul_prod_erase univ _ (mem_univ i),
    ← mul_prod_erase (univ.erase i) _ (mem_erase.2 ⟨hij, mem_univ j⟩)]
  have := even_mul_four (z := ∏ x ∈ (univ.erase i).erase j, f x) hi hj
  push_cast at this
  exact this

theorem bracket (hn : Even (Fintype.card α)) (L : Lat α) (R S : Finset α) (hS : Even S.card) :
    ∏ j, (L.N R S j : ZMod 4) + ∏ j, (L.N Rᶜ S j : ZMod 4) = 2 * (L.p R S : ZMod 4) := by
  have hpar : ∀ j, Even (L.N Rᶜ S j) ↔ Even (L.N R S j) := fun j => by
    have h1 := L.N_compl_left R S j
    rw [← h1] at hS
    exact Nat.even_add.1 hS
  by_cases h : ∀ j, Odd (L.N R S j)
  · have hodd : Odd (∏ j, L.N R S j) := prod_induction _ Odd (fun _ _ => Odd.mul) odd_one fun j _ => h j
    have h2 : ∏ j, (L.N Rᶜ S j : ZMod 4) = ∏ j, (L.N R S j : ZMod 4) := by
      have hk : (S.card : ZMod 4) = 0 ∨ (S.card : ZMod 4) = 2 := by
        obtain ⟨m, hm⟩ := hS
        rw [hm]; push_cast
        generalize (m : ZMod 4) = x
        revert x; decide
      have hc : ∀ j, (L.N Rᶜ S j : ZMod 4) = S.card - L.N R S j := fun j => by
        rw [← L.N_compl_left R S j]; push_cast; ring
      rcases hk with hk | hk
      · simp only [hc, hk, zero_sub]
        rw [prod_congr rfl fun j _ => neg_eq_neg_one_mul (L.N R S j : ZMod 4), prod_mul_distrib,
          prod_const, Finset.card_univ, hn.neg_one_pow, one_mul]
      · refine prod_congr rfl fun j _ => ?_
        rw [hc, hk]
        obtain ⟨m, hm⟩ := h j
        rw [hm]; push_cast
        generalize (m : ZMod 4) = x
        revert x; decide
    rw [h2, p, ite_eq_left h]
    have h3 : ∏ j, (L.N R S j : ZMod 4) = ((∏ j, L.N R S j : ℕ) : ZMod 4) := by push_cast; rfl
    rw [h3]
    obtain ⟨m, hm⟩ := hodd
    rw [hm]; push_cast
    generalize (m : ZMod 4) = x
    revert x; decide
  · rw [p, ite_eq_right h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    have hi : Even (L.N R S i) := by simpa using hi
    obtain ⟨j, hj, hj2⟩ : ∃ j, j ≠ i ∧ Even (L.N R S j) := by
      by_contra hc
      push Not at hc
      have h1 : ((∑ j, L.N R S j : ℕ) : ZMod 2) = 0 := by
        rw [N_sum, ZMod.natCast_eq_zero_iff_even]; exact hS.mul_left _
      rw [← add_sum_erase univ _ (mem_univ i), Nat.cast_add, (ZMod.natCast_eq_zero_iff_even).2 hi,
        zero_add, Nat.cast_sum, sum_congr rfl fun j hj => (ZMod.natCast_eq_one_iff_odd).2
          (by simpa using hc j (ne_of_mem_erase hj)), sum_const, card_erase_of_mem (mem_univ i),
        Finset.card_univ, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff_even] at h1
      have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.2 ⟨i⟩
      exact Nat.not_even_iff_odd.2 (Nat.Even.sub_odd hpos hn odd_one) h1
    rw [prod_zero_four _ hj hi hj2, prod_zero_four _ hj ((hpar i).2 hi) ((hpar j).2 hj2)]
    simp

theorem neg_pow_two_mul (k : ℕ) (x : ℤ) : ((-1 : ZMod 4)) ^ k * (2 * (x : ZMod 4)) = 2 * x := by
  rcases neg_one_pow_eq_or (ZMod 4) k with h | h <;> rw [h]
  · ring
  · generalize (x : ZMod 4) = y
    revert y; decide

theorem parity_sum (P : ℕ → Prop) [DecidablePred P] (hP : ∀ S : Finset α, P Sᶜ.card ↔ P S.card)
    (L : Lat α) :
    ∑ S : Finset α with P S.card, ((univ.filter fun σ : Equiv.Perm α => L.im σ ⊆ S).card : ZMod 4) =
      ∑ σ : Equiv.Perm α, ∑ T ∈ (L.im σ)ᶜ.powerset, if P T.card then (1 : ZMod 4) else 0 := by
  simp only [card_filter, Nat.cast_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  have e1 : ∑ S : Finset α with P S.card, ((if L.im σ ⊆ S then 1 else 0 : ℕ) : ZMod 4) =
      ∑ S, if L.im σ ⊆ S then (if P S.card then (1 : ZMod 4) else 0) else 0 := by
    rw [sum_filter]
    refine sum_congr rfl fun S _ => ?_
    split_ifs <;> simp
  rw [e1, sup_sum (L.im σ) (fun S => if P S.card then (1 : ZMod 4) else 0)]
  simp only [hP]

theorem card_iff (hn : Even (Fintype.card α)) (i : α) (L : Lat α) (f : α → α) :
    ((L.im f).card = Fintype.card α ↔ (L.im f)ᶜ.card = 0) ∧
    ((L.im f).card = Fintype.card α - 1 ↔ (L.im f)ᶜ.card = 1) ∧
    ((L.im f).card = Fintype.card α - 2 ↔ (L.im f)ᶜ.card = 2) := by
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.2 ⟨i⟩
  have h := compl_card (L.im f)
  obtain ⟨m, hm⟩ := hn
  omega

theorem E_even (hn : Even (Fintype.card α)) (L : Lat α) (i : α) :
    (L.Em (Fintype.card α) + L.Em (Fintype.card α - 1) + 2 * L.Em (Fintype.card α - 2) : ZMod 4) =
      ∑ S with Even S.card, ((univ.filter fun σ : Equiv.Perm α => L.im σ ⊆ S).card : ZMod 4) := by
  rw [parity_sum Even (even_compl hn)]
  simp only [Em, card_filter, Nat.cast_sum, mul_sum]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  obtain ⟨a1, a2, a3⟩ := L.card_iff hn i σ
  rw [(pw_aux (L.im σ)ᶜ).1]
  simp only [a1, a2, a3]
  rcases (L.im σ)ᶜ.card with _ | _ | _ | k <;> simp

theorem E_odd (hn : Even (Fintype.card α)) (L : Lat α) (i : α) :
    (L.Em (Fintype.card α - 1) + 2 * L.Em (Fintype.card α - 2) : ZMod 4) =
      ∑ S with Odd S.card, ((univ.filter fun σ : Equiv.Perm α => L.im σ ⊆ S).card : ZMod 4) := by
  rw [parity_sum Odd (odd_compl hn)]
  simp only [Em, card_filter, Nat.cast_sum, mul_sum]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  obtain ⟨a1, a2, a3⟩ := L.card_iff hn i σ
  have : ∀ k : ℕ, (if Odd k then (1 : ZMod 4) else 0) = if Even k then 0 else 1 := by
    intro k; by_cases h : Even k <;> simp [h, ← Nat.not_even_iff_odd]
  simp only [this]
  rw [(pw_aux (L.im σ)ᶜ).2]
  simp only [a2, a3]
  rcases (L.im σ)ᶜ.card with _ | _ | _ | k <;> simp

theorem E_sum (hn : Even (Fintype.card α)) (L : Lat α) (i : α) :
    (L.Em (Fintype.card α) + L.Em (Fintype.card α - 1) + 2 * L.Em (Fintype.card α - 2) : ZMod 4) =
      2 * L.sw.Hs i := by
  have h2 : ∀ S : Finset α, Even S.card → ((univ.filter fun σ : Equiv.Perm α => L.im σ ⊆ S).card : ZMod 4) =
      2 * ((∑ R with i ∉ R, L.p R S : ℤ) : ZMod 4) := by
    intro S hS
    have := congrArg (Int.cast : ℤ → ZMod 4) (L.per_incl hn S)
    rw [Int.cast_natCast] at this
    rw [this, half_univ i]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun R _ => ?_
    have h3 : (-1 : ZMod 4) ^ Rᶜ.card = (-1) ^ R.card := by
      have := congrArg (Int.cast : ℤ → ZMod 4) (neg_pow_compl hn R)
      push_cast at this; exact this
    rw [h3, ← mul_add, bracket hn L R S hS, neg_pow_two_mul]
  rw [L.E_even hn i, sum_congr rfl fun S hS => h2 S (mem_filter.1 hS).2, ← mul_sum, ← Int.cast_sum]
  have h4 : (2 : ℤ) ∣ (∑ R with i ∉ R, ∑ S, L.p R S) - L.sw.Hs i := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
    rw [Int.cast_sub, ← L.Hs_x hn i, Int.cast_natCast, sub_self]
  have h5 : (2 : ℤ) ∣ (∑ R with i ∉ R, ∑ S, L.p R S) -
      ∑ S with Even S.card, ∑ R with i ∉ R, L.p R S := by
    rw [sum_comm (s := univ.filter fun S : Finset α => Even S.card), ← sum_sub_distrib]
    refine dvd_sum fun R _ => ?_
    rw [split_parity, add_sub_cancel_left]
    exact L.odd_part hn i R
  have h6 : (4 : ℤ) ∣ 2 * (∑ S with Even S.card, ∑ R with i ∉ R, L.p R S) - 2 * L.sw.Hs i := by omega
  have h7 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 h6
  push_cast at h7 ⊢
  exact sub_eq_zero.1 h7

/-! ### Transversals and the three permutations -/

/-- The set of transversals. -/
def Tr (L : Lat α) : Finset (Equiv.Perm α) := univ.filter fun σ => L.im σ = univ

theorem mem_Tr (L : Lat α) (σ : Equiv.Perm α) :
    σ ∈ L.Tr ↔ Function.Bijective fun j => L.s (σ j) j := by
  rw [Tr, mem_filter, ← Finite.surjective_iff_bijective, im, eq_univ_iff_forall]
  simp [Function.Surjective]

/-- For a transversal, the permutation taking columns to symbols. -/
noncomputable def G (L : Lat α) (σ : Equiv.Perm α) : Equiv.Perm α :=
  if h : Function.Bijective fun j => L.s (σ j) j then Equiv.ofBijective _ h else 1

theorem G_apply (L : Lat α) {σ : Equiv.Perm α} (h : σ ∈ L.Tr) (j : α) : L.G σ j = L.s (σ j) j := by
  rw [G, dif_pos ((L.mem_Tr σ).1 h)]; rfl

theorem G_mem (L : Lat α) {σ : Equiv.Perm α} (h : σ ∈ L.Tr) : L.G σ ∈ L.sw.Tr := by
  rw [mem_Tr]
  have : (fun j => L.sw.s (L.G σ j) j) = σ := by
    funext j; rw [L.G_apply h]; exact L.rs (σ j) j
  rw [this]; exact σ.bijective

theorem G_G (L : Lat α) {σ : Equiv.Perm α} (h : σ ∈ L.Tr) : L.sw.G (L.G σ) = σ := by
  ext j; rw [L.sw.G_apply (L.G_mem h), L.G_apply h]; exact L.rs (σ j) j

theorem sum_sw {M : Type*} [AddCommMonoid M] (L : Lat α) (F : Equiv.Perm α → M) :
    ∑ σ ∈ L.sw.Tr, F σ = ∑ σ ∈ L.Tr, F (L.G σ) :=
  sum_nbij' (fun σ => L.sw.G σ) (fun σ => L.G σ) (fun _ h => L.sw.G_mem h) (fun _ h => L.G_mem h)
    (fun _ h => L.sw.G_G h) (fun _ h => L.G_G h) (fun _ h => by rw [show L.G (L.sw.G _) = _ from L.sw.G_G h])

theorem inv_mem (L : Lat α) {σ : Equiv.Perm α} (h : σ ∈ L.Tr) : σ⁻¹ ∈ L.tr.Tr := by
  rw [mem_Tr] at h ⊢
  have : (fun j => L.tr.s (σ⁻¹ j) j) = (fun j => L.s (σ j) j) ∘ ⇑(σ⁻¹) := by
    funext j; simp [tr]
  rw [this]; exact h.comp σ⁻¹.bijective

theorem sum_tr {M : Type*} [AddCommMonoid M] (L : Lat α) (F : Equiv.Perm α → M) :
    ∑ σ ∈ L.tr.Tr, F σ = ∑ σ ∈ L.Tr, F σ⁻¹ :=
  sum_nbij' (fun σ => σ⁻¹) (fun σ => σ⁻¹) (fun _ h => L.tr.inv_mem h) (fun _ h => L.inv_mem h)
    (fun _ _ => inv_inv _) (fun _ _ => inv_inv _) (fun _ _ => by rw [inv_inv])

theorem G_tr (L : Lat α) {σ : Equiv.Perm α} (h : σ ∈ L.Tr) : L.tr.G σ⁻¹ = L.G σ * σ⁻¹ := by
  ext j
  rw [L.tr.G_apply (L.inv_mem h), Equiv.Perm.mul_apply, L.G_apply h]
  simp [tr]

theorem card_im_univ (L : Lat α) (f : α → α) : (L.im f).card = Fintype.card α ↔ L.im f = univ :=
  card_eq_iff_eq_univ _

/-- Equation (10) of Best and Wanless modulo four. -/
theorem four_types (L : Lat α) :
    (4 : ℤ) ∣ L.Em (Fintype.card α) + L.Epm + L.sw.Epm + L.tr.sw.Epm := by
  have h1 : (L.Em (Fintype.card α) : ℤ) = ∑ _σ ∈ L.Tr, 1 := by
    rw [Em, Tr]; simp only [card_im_univ]; simp
  have h2 : L.sw.Epm = ∑ σ ∈ L.Tr, ((Equiv.Perm.sign (L.G σ) : ℤˣ) : ℤ) :=
    L.sum_sw fun σ => ((Equiv.Perm.sign σ : ℤˣ) : ℤ)
  have h3 : L.tr.sw.Epm = ∑ σ ∈ L.Tr, ((Equiv.Perm.sign (L.tr.G σ⁻¹) : ℤˣ) : ℤ) := by
    rw [← L.sum_tr fun σ => ((Equiv.Perm.sign (L.tr.G σ) : ℤˣ) : ℤ)]
    exact L.tr.sum_sw fun σ => ((Equiv.Perm.sign σ : ℤˣ) : ℤ)
  rw [h1, h2, h3, show L.Epm = ∑ σ ∈ L.Tr, ((Equiv.Perm.sign σ : ℤˣ) : ℤ) from rfl,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine dvd_sum fun σ hσ => ?_
  rw [L.G_tr hσ, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign (L.G σ)) with h' | h' <;> rw [h, h'] <;> decide

theorem im_tr (L : Lat α) (σ : Equiv.Perm α) : L.tr.im ⇑σ⁻¹ = L.im σ := by
  ext k
  simp only [im, mem_image, mem_univ, true_and, tr]
  constructor
  · rintro ⟨j, h⟩; exact ⟨σ⁻¹ j, by simpa using h⟩
  · rintro ⟨j, h⟩; exact ⟨σ j, by simpa using h⟩

theorem Hs_tr (L : Lat α) (y : α) : L.tr.Hs y = L.Hs y := by
  refine card_nbij' (fun σ => σ⁻¹) (fun σ => σ⁻¹) ?_ ?_ (fun _ _ => inv_inv _) (fun _ _ => inv_inv _)
  · intro σ h
    have h := (mem_filter.1 h).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [← L.im_tr, inv_inv]; exact h
  · intro σ h
    have h := (mem_filter.1 h).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [L.im_tr]; exact h

/-- Transversals modulo four. -/
theorem E_top (hn : Even (Fintype.card α)) (L : Lat α) (y : α) :
    (4 : ℤ) ∣ L.Em (Fintype.card α) - ((Fintype.card α : ℤ) + 2) * L.Hs y := by
  have h0 := L.four_types
  have h1 := L.Epm_mod hn y
  have h2 := L.sw.Epm_mod hn y
  have h3 := L.tr.sw.Epm_mod hn y
  have e2 : (2 : ℤ) ∣ L.sw.Hs y - L.Hs y := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
    push_cast; rw [L.Hs_sw hn y y, sub_self]
  have e3 : (2 : ℤ) ∣ L.tr.sw.Hs y - L.Hs y := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
    push_cast; rw [L.tr.Hs_sw hn y y, L.Hs_tr, sub_self]
  obtain ⟨m, hm⟩ := hn
  obtain ⟨a0, h0⟩ := h0
  obtain ⟨a1, h1⟩ := h1
  obtain ⟨a2, h2⟩ := h2
  obtain ⟨a3, h3⟩ := h3
  obtain ⟨b2, e2⟩ := e2
  obtain ⟨b3, e3⟩ := e3
  rw [hm] at *
  push_cast at *
  refine ⟨a0 - a1 - a2 - a3 - (m + 1) * (b2 + b3) - 2 * (m + 1) * L.Hs y, ?_⟩
  linear_combination h0 - h1 - h2 - h3 - (2 * (m : ℤ) + 2) * (e2 + e3)

end Lat

end OAMD.LatinParity
namespace OAMD.LatinParity

namespace Lat

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Diagonals whose repeated symbol meets a given row -/

theorem inj_off {q : α → α} (hq : (univ.image q).card = Fintype.card α - 1) {a b : α} (hab : a ≠ b)
    (h : q a = q b) : Set.InjOn q {a}ᶜ := by
  have h1 : ({a}ᶜ : Finset α).image q = univ.image q := by
    refine (image_subset_image (subset_univ _)).antisymm fun k hk => ?_
    obtain ⟨j, -, rfl⟩ := mem_image.1 hk
    by_cases hj : j = a
    · subst hj; exact mem_image.2 ⟨b, by simpa using hab.symm, h.symm⟩
    · exact mem_image.2 ⟨j, by simpa using hj, rfl⟩
  have h2 : (({a}ᶜ : Finset α) : Set α) = {a}ᶜ := by simp
  rw [← h2, ← card_image_iff, h1, hq, card_compl, card_singleton]

open scoped Classical in
theorem two_off {q : α → α} (hpos : 0 < Fintype.card α)
    (hq : (univ.image q).card = Fintype.card α - 1) :
    (univ.filter fun a => Set.InjOn q {a}ᶜ).card = 2 := by
  have h1 : ¬ Function.Injective q := by
    intro h; rw [card_image_of_injective _ h, Finset.card_univ] at hq; omega
  rw [Function.not_injective_iff] at h1
  obtain ⟨a, b, h, hab⟩ := h1
  have : (univ.filter fun a => Set.InjOn q {a}ᶜ) = {a, b} := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro hc
      by_contra h'
      push Not at h'
      exact hab (hc (by simpa using fun e => h'.1 e.symm) (by simpa using fun e => h'.2 e.symm) h)
    · rintro (rfl | rfl)
      · exact inj_off hq hab h
      · exact inj_off hq hab.symm h.symm
  rw [this, card_pair hab]

/-- Diagonals with `n - 1` symbols in which the symbol in row `i` is repeated. -/
def Nr (L : Lat α) (i : α) : ℕ := (univ.filter fun σ : Equiv.Perm α =>
  (L.im σ).card = Fintype.card α - 1 ∧ ∃ j j', j ≠ j' ∧ σ j = i ∧ L.s (σ j) j = L.s (σ j') j').card

/-- Rows used by a map from columns to symbols. -/
def ro (L : Lat α) (π : Equiv.Perm α) (j : α) : α := L.r (π j) j

theorem upd (L : Lat α) (π : Equiv.Perm α) (i j0 : α) (h : L.sw.im π = {i}ᶜ)
    (hi : Set.InjOn (L.ro π) {j0}ᶜ) :
    Function.Bijective (Function.update (L.ro π) j0 i) ∧
      L.im (Function.update (L.ro π) j0 i) = {π j0}ᶜ ∧ L.s i j0 ≠ π j0 := by
  have hne : ∀ j, L.ro π j ≠ i := by
    intro j e
    have : L.ro π j ∈ L.sw.im π := mem_image.2 ⟨j, mem_univ _, rfl⟩
    rw [h, e] at this; simp at this
  have hz : L.s i j0 ≠ π j0 := fun e => hne j0 (by rw [ro, ← e, L.rs])
  refine ⟨Finite.injective_iff_bijective.1 ?_, ?_, hz⟩
  · intro x y hxy
    by_cases hx : x = j0 <;> by_cases hy : y = j0
    · rw [hx, hy]
    · subst hx; rw [Function.update_self, Function.update_of_ne hy] at hxy; exact absurd hxy.symm (hne y)
    · subst hy; rw [Function.update_self, Function.update_of_ne hx] at hxy; exact absurd hxy (hne x)
    · rw [Function.update_of_ne hx, Function.update_of_ne hy] at hxy; exact hi hx hy hxy
  · have hs : ∀ j, j ≠ j0 → L.s (Function.update (L.ro π) j0 i j) j = π j := by
      intro j hj; rw [Function.update_of_ne hj, ro, L.sr]
    ext k
    simp only [im, mem_image, mem_univ, true_and, mem_compl, mem_singleton]
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hj : j = j0
      · subst hj; rwa [Function.update_self]
      · rw [hs j hj]; exact fun e => hj (π.injective e)
    · intro hk
      refine ⟨π⁻¹ k, ?_⟩
      have : π⁻¹ k ≠ j0 := fun e => hk (by rw [← e]; simp)
      rw [hs _ this]; simp

open scoped Classical in
theorem Nr_eq (L : Lat α) (i : α) : L.Nr i = 2 * L.sw.Hs i := by
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.2 ⟨i⟩
  set D : Finset (Equiv.Perm α × α) := univ.filter fun x =>
    L.sw.im x.1 = {i}ᶜ ∧ Set.InjOn (L.ro x.1) {x.2}ᶜ with hD
  have h1 : D.card = 2 * L.sw.Hs i := by
    rw [hD, card_filter, Fintype.sum_prod_type, Hs, card_filter, mul_sum]
    refine sum_congr rfl fun π _ => ?_
    by_cases h : L.sw.im π = {i}ᶜ
    · simp only [h, true_and, if_true, mul_one]
      rw [← card_filter]
      refine two_off hpos ?_
      rw [show univ.image (L.ro π) = L.sw.im π from rfl, h, card_compl, card_singleton]
    · simp [h]
  rw [← h1, Nr]
  symm
  refine card_bij (fun x hx => Equiv.ofBijective _
    (L.upd x.1 i x.2 (mem_filter.1 hx).2.1 (mem_filter.1 hx).2.2).1) ?_ ?_ ?_
  · rintro ⟨π, j0⟩ hx
    obtain ⟨hb, him, hz⟩ := L.upd π i j0 (mem_filter.1 hx).2.1 (mem_filter.1 hx).2.2
    refine mem_filter.2 ⟨mem_univ _, ?_, j0, π⁻¹ (L.s i j0), ?_, ?_, ?_⟩
    · rw [Equiv.coe_ofBijective, him, card_compl, card_singleton]
    · intro e; exact hz (by have := congrArg π e; simpa using this.symm)
    · simp
    · have : π⁻¹ (L.s i j0) ≠ j0 := fun e => hz (by
        have := congrArg π e; simpa using this)
      simp only [Equiv.ofBijective_apply]
      rw [Function.update_self, Function.update_of_ne this, ro, L.sr]; simp
  · rintro ⟨π, j0⟩ hx ⟨π', j0'⟩ hx' he
    obtain ⟨hb, him, hz⟩ := L.upd π i j0 (mem_filter.1 hx).2.1 (mem_filter.1 hx).2.2
    obtain ⟨hb', him', hz'⟩ := L.upd π' i j0' (mem_filter.1 hx').2.1 (mem_filter.1 hx').2.2
    have he : Function.update (L.ro π) j0 i = Function.update (L.ro π') j0' i :=
      congrArg (fun σ : Equiv.Perm α => ⇑σ) he
    have hj : j0 = j0' := hb.1 (by rw [Function.update_self, he, Function.update_self])
    subst hj
    rw [he, him'] at him
    have h0 : π j0 = π' j0 := (singleton_injective (compl_injective him)).symm
    have : π = π' := by
      ext j
      by_cases hj : j = j0
      · rw [hj, h0]
      · have := congrFun he j
        rw [Function.update_of_ne hj, Function.update_of_ne hj] at this
        have := congrArg (fun k => L.s k j) this
        simpa [ro, L.sr] using this
    rw [this]
  · intro g hg
    obtain ⟨-, hc, j0, j1, hne, hgi, hdup⟩ := mem_filter.1 hg
    have hy : (L.im g)ᶜ.card = 1 := by rw [card_compl, hc]; omega
    obtain ⟨y, hy⟩ := card_eq_one.1 hy
    have hy' : ∀ j, L.s (g j) j ≠ y := by
      intro j e
      have : y ∈ (L.im g)ᶜ := by rw [hy]; simp
      exact (mem_compl.1 this) (mem_image.2 ⟨j, mem_univ _, e⟩)
    have hoff : Set.InjOn (fun j => L.s (g j) j) {j0}ᶜ := inj_off hc hne hdup
    have hinj : Function.Injective (Function.update (fun j => L.s (g j) j) j0 y) := by
      intro x z hxz
      by_cases hx : x = j0 <;> by_cases hz : z = j0
      · rw [hx, hz]
      · subst hx; rw [Function.update_self, Function.update_of_ne hz] at hxz; exact absurd hxz.symm (hy' z)
      · subst hz; rw [Function.update_self, Function.update_of_ne hx] at hxz; exact absurd hxz (hy' x)
      · rw [Function.update_of_ne hx, Function.update_of_ne hz] at hxz; exact hoff hx hz hxz
    set π : Equiv.Perm α := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj) with hπ
    have p0 : π j0 = y := by simp [hπ]
    have p1 : ∀ j, j ≠ j0 → L.ro π j = g j := by
      intro j hj; rw [ro, hπ, Equiv.ofBijective_apply, Function.update_of_ne hj, L.rs]
    have p2 : L.ro π j0 ≠ i := by
      intro e
      have := L.sr j0 (π j0)
      rw [show L.r (π j0) j0 = i from e, p0, ← hgi] at this
      exact hy' j0 this
    have hmem : (π, j0) ∈ D := by
      refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
      · ext k
        rw [mem_compl, mem_singleton]
        constructor
        · intro hk
          obtain ⟨j, -, hj⟩ := mem_image.1 hk
          have hj : L.ro π j = k := hj
          by_cases h : j = j0
          · subst h; rw [← hj]; exact p2
          · rw [← hj, p1 j h, ← hgi]; exact fun e => h (g.injective e)
        · intro hk
          have : g⁻¹ k ≠ j0 := fun e => hk (by rw [← hgi, ← e]; simp)
          exact mem_image.2 ⟨g⁻¹ k, mem_univ _, by
            change L.ro π (g⁻¹ k) = k
            rw [p1 _ this]; simp⟩
      · intro x hx z hz hxz
        have hxz : L.ro π x = L.ro π z := hxz
        rw [p1 x hx, p1 z hz] at hxz; exact g.injective hxz
    refine ⟨(π, j0), hmem, ?_⟩
    ext j
    simp only [Equiv.ofBijective_apply]
    by_cases hj : j = j0
    · subst hj; rw [Function.update_self, hgi]
    · rw [Function.update_of_ne hj, p1 j hj]

end Lat

end OAMD.LatinParity
namespace OAMD.LatinParity

/-! ### The statements for a Latin square given as a table -/

/-- Every symbol occurs exactly once in every row and in every column. -/
def IsLatin {n : ℕ} (L : Fin n → Fin n → Fin n) : Prop :=
  (∀ i, Function.Injective (L i)) ∧ ∀ j, Function.Injective fun i => L i j

/-- The symbols on the diagonal `{(i, σ i)}`. -/
def symbols {n : ℕ} (L : Fin n → Fin n → Fin n) (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  univ.image fun i => L i (σ i)

/-- `E L m`: the number of diagonals with exactly `m` distinct symbols. -/
def E {n : ℕ} (L : Fin n → Fin n → Fin n) (m : ℕ) : ℕ :=
  (univ.filter fun σ : Equiv.Perm (Fin n) => (symbols L σ).card = m).card

open scoped Classical in
/-- `t L i j`: the number of transversals of the array without row `i` and column `j`, written as
the permutations with `σ i = j` whose symbols outside row `i` are distinct. -/
noncomputable def t {n : ℕ} (L : Fin n → Fin n → Fin n) (i j : Fin n) : ℕ :=
  (univ.filter fun σ : Equiv.Perm (Fin n) =>
    σ i = j ∧ Set.InjOn (fun k => L k (σ k)) {i}ᶜ).card

/-- `N L r`: the number of diagonals with exactly `n - 1` symbols on which the symbol in row `r`
occurs in a second row. -/
def N {n : ℕ} (L : Fin n → Fin n → Fin n) (r : Fin n) : ℕ :=
  (univ.filter fun σ : Equiv.Perm (Fin n) =>
    (symbols L σ).card = n - 1 ∧ ∃ r', r' ≠ r ∧ L r' (σ r') = L r (σ r)).card

/-- `Rs L k`: the sum of the permanents of all zero-one matrices `[L i j ∈ S]` with `|S| = k`. -/
def Rs {n : ℕ} (L : Fin n → Fin n → Fin n) (k : ℕ) : ℕ :=
  ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
    ∑ σ : Equiv.Perm (Fin n), ∏ i, if L i (σ i) ∈ S then 1 else 0

/-- Even transversals minus odd transversals. -/
def Esgn {n : ℕ} (L : Fin n → Fin n → Fin n) : ℤ :=
  ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) => (symbols L σ).card = n),
    ((Equiv.Perm.sign σ : ℤˣ) : ℤ)

/-- Transversals whose row-to-column permutation has sign `a` and whose row-to-symbol permutation
has sign `b`. The four choices are the four types of transversals. -/
def W {n : ℕ} (L : Fin n → Fin n → Fin n) (a b : ℤˣ) : ℕ :=
  (univ.filter fun x : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
    (∀ i, x.2 i = L i (x.1 i)) ∧ Equiv.Perm.sign x.1 = a ∧ Equiv.Perm.sign x.2 = b).card

/-- The division tables of a Latin square. -/
noncomputable def toLat {n : ℕ} (L : Fin n → Fin n → Fin n) (h : IsLatin L) : Lat (Fin n) where
  s := L
  r := fun k j => (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (h.2 j))).symm k
  c := fun i k => (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (h.1 i))).symm k
  sr := fun j k => (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (h.2 j))).apply_symm_apply k
  rs := fun i j => (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (h.2 j))).symm_apply_apply i
  sc := fun i k => (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (h.1 i))).apply_symm_apply k
  cs := fun i j => (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (h.1 i))).symm_apply_apply j

section

variable {n : ℕ} (L : Fin n → Fin n → Fin n) (h : IsLatin L)

theorem symbols_eq (σ : Equiv.Perm (Fin n)) : symbols L σ = (toLat L h).tr.im σ := rfl

theorem E_eq (m : ℕ) : E L m = (toLat L h).tr.Em m := rfl

theorem t_eq (i j : Fin n) : t L i j = (toLat L h).tr.T j i := rfl

theorem Esgn_eq : Esgn L = (toLat L h).tr.Epm := by
  rw [Esgn, Lat.Epm]
  refine sum_congr (filter_congr fun σ _ => ?_) fun _ _ => rfl
  rw [symbols_eq L h, ← Lat.card_im_univ, Fintype.card_fin]

theorem N_eq (r : Fin n) : N L r = (toLat L h).Nr r := by
  refine card_nbij' (fun σ => σ⁻¹) (fun σ => σ⁻¹) ?_ ?_ (fun _ _ => inv_inv _) (fun _ _ => inv_inv _)
  · intro σ hσ
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hσ ⊢
    obtain ⟨h1, r', hr, h2⟩ := hσ
    refine ⟨?_, σ r, σ r', fun e => hr (σ.injective e).symm, by simp, ?_⟩
    · rw [Fintype.card_fin, ← h1, symbols_eq L h, ← Lat.im_tr, inv_inv]
    · simpa [toLat] using h2.symm
  · intro σ hσ
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hσ ⊢
    obtain ⟨h1, j, j', hj, h2, h3⟩ := hσ
    refine ⟨?_, σ j', fun e => hj (σ.injective (h2.trans e.symm)), ?_⟩
    · rw [symbols_eq L h, Lat.im_tr, h1, Fintype.card_fin]
    · rw [← h2]; simpa [toLat] using h3.symm

theorem Rs_eq (k : ℕ) : (Rs L k : ZMod 4) = ∑ S : Finset (Fin n) with S.card = k,
    ((univ.filter fun σ : Equiv.Perm (Fin n) => (toLat L h).tr.im σ ⊆ S).card : ZMod 4) := by
  rw [Rs, Nat.cast_sum]
  refine sum_congr (by ext S; simp [mem_powersetCard]) fun S _ => ?_
  rw [card_filter]
  refine congrArg _ (sum_congr rfl fun σ _ => ?_)
  rw [prod_boole]
  have hi : (∀ i ∈ univ, L i (σ i) ∈ S) ↔ (toLat L h).tr.im σ ⊆ S := by
    simp [Lat.im, image_subset_iff, Lat.tr, toLat]
  split_ifs with h1 h2 h2
  exacts [rfl, absurd (hi.1 h1) h2, absurd (hi.2 h2) h1, rfl]

theorem Rs_sum (P : ℕ → Prop) [DecidablePred P] :
    ((∑ k ∈ range (n + 1) with P k, Rs L k : ℕ) : ZMod 4) = ∑ S : Finset (Fin n) with P S.card,
      ((univ.filter fun σ : Equiv.Perm (Fin n) => (toLat L h).tr.im σ ⊆ S).card : ZMod 4) := by
  rw [Nat.cast_sum]
  simp only [Rs_eq L h]
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun S : Finset (Fin n) => P S.card)
    (t := (range (n + 1)).filter P) (g := fun S => S.card)]
  · refine sum_congr rfl fun k hk => sum_congr ?_ fun _ _ => rfl
    ext S
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun e => ⟨e ▸ (mem_filter.1 hk).2, e⟩, fun e => e.2⟩
  · intro S hS
    refine mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le ?_), (mem_filter.1 hS).2⟩
    simpa using card_le_univ S

end

/-- **Main theorem.** Let `L` be a Latin square of even order `n = 2m`. All `t L i j` have the same
parity, and that parity determines the listed counts. -/
theorem main {m n : ℕ} (hm : n = 2 * m) (L : Fin n → Fin n → Fin n) (h : IsLatin L) (i j : Fin n) :
    (∀ i' j', t L i' j' ≡ t L i j [MOD 2]) ∧
    (∀ r, N L r ≡ 2 * t L i j [MOD 4]) ∧
    E L (n - 1) ≡ 2 * t L i j [MOD 4] ∧
    E L (n - 2) ≡ (m + 1) * t L i j [MOD 2] ∧
    E L n ≡ (n + 2) * t L i j [MOD 4] ∧
    Esgn L ≡ (n + 2) * t L i j [ZMOD 4] := by
  have hc : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hn : Even (Fintype.card (Fin n)) := ⟨m, by rw [hc, hm]; ring⟩
  set M := (toLat L h).tr with hM
  have T1 : ∀ i' j', (2 : ℤ) ∣ t L i' j' - M.Hs i := by
    intro i' j'
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
    push_cast
    rw [t_eq L h, ← hM, M.T_eq hn _ _ i, sub_self]
  have hN : ∀ r, (4 : ℤ) ∣ N L r - 2 * M.Hs i := by
    intro r
    have e : (2 : ℤ) ∣ (toLat L h).sw.Hs r - M.Hs i := by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
      push_cast
      rw [(toLat L h).Hs_sw hn r i, hM, Lat.Hs_tr, sub_self]
    rw [N_eq L h, Lat.Nr_eq]; push_cast; omega
  have hE : (4 : ℤ) ∣ E L n - ((n : ℤ) + 2) * M.Hs i := by
    have := M.E_top hn i; rwa [hc] at this
  have hS : (4 : ℤ) ∣ Esgn L - ((n : ℤ) + 2) * M.Hs i := by
    have := M.Epm_mod hn i; rwa [hc, hM, ← Esgn_eq L h] at this
  have hE2 : (2 : ℤ) ∣ E L (n - 2) - ((m : ℤ) + 1) * M.Hs i := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
    have := M.E_two m (by rw [hc, hm]; ring) i
    rw [hc] at this
    push_cast
    rw [E_eq L h, ← hM, this, sub_self]
  have hE1 : (4 : ℤ) ∣ E L n + E L (n - 1) + 2 * E L (n - 2) - 2 * M.sw.Hs i := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 ?_
    have := M.E_sum hn i
    rw [hc] at this
    push_cast
    rw [E_eq L h, E_eq L h, E_eq L h, ← hM, this, sub_self]
  have hsw : (2 : ℤ) ∣ M.sw.Hs i - M.Hs i := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
    push_cast; rw [M.Hs_sw hn i i, sub_self]
  have h0 := T1 i j
  have hm' : (n : ℤ) = 2 * m := by exact_mod_cast hm
  rw [hm'] at hE hS
  obtain ⟨b, h0⟩ := h0
  obtain ⟨c, hE⟩ := hE
  obtain ⟨d, hS⟩ := hS
  obtain ⟨e, hE2⟩ := hE2
  obtain ⟨f, hE1⟩ := hE1
  obtain ⟨g, hsw⟩ := hsw
  refine ⟨fun i' j' => ?_, fun r => ?_, ?_, ?_, ?_, ?_⟩
  · have := T1 i' j'
    exact (Int.natCast_modEq_iff).1 (Int.modEq_iff_dvd.2 (by omega))
  · have := hN r
    refine (Int.natCast_modEq_iff).1 (Int.modEq_iff_dvd.2 ?_)
    push_cast; omega
  · refine (Int.natCast_modEq_iff).1 (Int.modEq_iff_dvd.2 ?_)
    push_cast
    exact ⟨b + (m : ℤ) * M.Hs i + M.Hs i + c + e - f - g - 0, by
      linear_combination 2 * h0 + hE + 2 * hE2 - hE1 - 2 * hsw⟩
  · refine (Int.natCast_modEq_iff).1 (Int.modEq_iff_dvd.2 ?_)
    push_cast
    exact ⟨(m + 1) * b - e, by linear_combination ((m : ℤ) + 1) * h0 - hE2⟩
  · refine (Int.natCast_modEq_iff).1 (Int.modEq_iff_dvd.2 ?_)
    push_cast
    rw [hm']
    exact ⟨(m + 1) * b - c, by linear_combination (2 * (m : ℤ) + 2) * h0 - hE⟩
  · refine Int.modEq_iff_dvd.2 ?_
    rw [hm']
    exact ⟨(m + 1) * b - d, by linear_combination (2 * (m : ℤ) + 2) * h0 - hS⟩

end OAMD.LatinParity
namespace OAMD.LatinParity

theorem Lat.E_add {α : Type*} [Fintype α] [DecidableEq α] (hn : Even (Fintype.card α)) (L : Lat α)
    (y : α) : (4 : ℤ) ∣ L.Em (Fintype.card α) + L.Epm ∧ (4 : ℤ) ∣ L.Em (Fintype.card α) + L.sw.Epm ∧
      (4 : ℤ) ∣ L.Em (Fintype.card α) + L.tr.sw.Epm := by
  have h0 := L.E_top hn y
  have e2 : (2 : ℤ) ∣ L.sw.Hs y - L.Hs y := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
    push_cast; rw [L.Hs_sw hn y y, sub_self]
  have e3 : (2 : ℤ) ∣ L.tr.sw.Hs y - L.Hs y := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
    push_cast; rw [L.tr.Hs_sw hn y y, L.Hs_tr, sub_self]
  have key : ∀ (X : ℤ) (k : ℕ), (4 : ℤ) ∣ X - ((Fintype.card α : ℤ) + 2) * k →
      (2 : ℤ) ∣ k - L.Hs y → (4 : ℤ) ∣ L.Em (Fintype.card α) + X := by
    intro X k h1 h2
    obtain ⟨m, hm⟩ := hn
    obtain ⟨a, h0⟩ := h0
    obtain ⟨b, h1⟩ := h1
    obtain ⟨c, h2⟩ := h2
    rw [hm] at h0 h1 ⊢
    push_cast at h0 h1 ⊢
    exact ⟨a + b + (m + 1) * (c + L.Hs y), by linear_combination h0 + h1 + (2 * (m : ℤ) + 2) * h2⟩
  exact ⟨key _ _ (L.Epm_mod hn y) (by simp), key _ _ (L.sw.Epm_mod hn y) e2,
    key _ _ (L.tr.sw.Epm_mod hn y) e3⟩

theorem W_eq {n : ℕ} (L : Fin n → Fin n → Fin n) (h : IsLatin L) (a b : ℤˣ) :
    W L a b = ((toLat L h).tr.Tr.filter fun σ => Equiv.Perm.sign σ = a ∧
      Equiv.Perm.sign ((toLat L h).tr.G σ) = b).card := by
  have key : ∀ x : Equiv.Perm (Fin n) × Equiv.Perm (Fin n), (∀ i, x.2 i = L i (x.1 i)) →
      x.1 ∈ (toLat L h).tr.Tr ∧ (toLat L h).tr.G x.1 = x.2 := by
    intro x hx
    have h1 : x.1 ∈ (toLat L h).tr.Tr := by
      rw [Lat.mem_Tr, show (fun j => (toLat L h).tr.s (x.1 j) j) = x.2 from (funext hx).symm]
      exact x.2.bijective
    refine ⟨h1, ?_⟩
    ext i
    rw [Lat.G_apply _ h1, hx i]; rfl
  refine card_nbij' (fun x => x.1) (fun σ => (σ, (toLat L h).tr.G σ)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hx ⊢
    obtain ⟨h1, h2, h3⟩ := hx
    exact ⟨(key x h1).1, h2, by rw [(key x h1).2]; exact h3⟩
  · intro σ hσ
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hσ ⊢
    exact ⟨fun i => Lat.G_apply _ hσ.1 i, hσ.2⟩
  · intro x hx
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hx
    exact Prod.ext rfl (key x hx.1).2
  · intro _ _; rfl

/-- **Conjecture 15** of Best and Wanless, proved here for every even order. -/
theorem conjecture_15 {n : ℕ} (hpos : 0 < n) (hn : Even n) (L : Fin n → Fin n → Fin n) (h : IsLatin L) :
    (E L n : ℤ) ≡ Esgn L [ZMOD 4] ∧ ∀ a b a' b', W L a b ≡ W L a' b' [MOD 2] := by
  obtain ⟨m, hm⟩ := hn
  have hm2 : n = 2 * m := by omega
  let y : Fin n := ⟨0, hpos⟩
  have hc : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hn : Even (Fintype.card (Fin n)) := ⟨m, by rw [hc, hm]⟩
  obtain ⟨-, -, -, -, h5, h6⟩ := main hm2 L h y y
  refine ⟨?_, ?_⟩
  · have := (Int.natCast_modEq_iff).2 h5
    push_cast at this
    exact this.trans h6.symm
  · set M := (toLat L h).tr with hM
    obtain ⟨e1, e2, e3⟩ := M.E_add hn y
    have s0 : (M.Em (Fintype.card (Fin n)) : ℤ) = ∑ _σ ∈ M.Tr, 1 := by
      rw [Lat.Em, Lat.Tr]; simp only [Lat.card_im_univ]; simp
    have s1 : M.Epm = ∑ σ ∈ M.Tr, ((Equiv.Perm.sign σ : ℤˣ) : ℤ) := rfl
    have s2 : M.sw.Epm = ∑ σ ∈ M.Tr, ((Equiv.Perm.sign (M.G σ) : ℤˣ) : ℤ) :=
      M.sum_sw fun σ => ((Equiv.Perm.sign σ : ℤˣ) : ℤ)
    have s3 : M.tr.sw.Epm = ∑ σ ∈ M.Tr,
        ((Equiv.Perm.sign (M.G σ) : ℤˣ) : ℤ) * ((Equiv.Perm.sign σ : ℤˣ) : ℤ) := by
      have := (M.tr.sum_sw fun σ => ((Equiv.Perm.sign σ : ℤˣ) : ℤ)).trans
        (M.sum_tr fun σ => ((Equiv.Perm.sign (M.tr.G σ) : ℤˣ) : ℤ))
      refine this.trans (sum_congr rfl fun σ hσ => ?_)
      rw [M.G_tr hσ, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv]; push_cast; rfl
    have w : ∀ a b : ℤˣ, (W L a b : ℤ) = ∑ σ ∈ M.Tr, if Equiv.Perm.sign σ = a ∧
        Equiv.Perm.sign (M.G σ) = b then 1 else 0 := by
      intro a b; rw [W_eq L h, card_filter]; push_cast; rfl
    have d1 : (M.Em (Fintype.card (Fin n)) : ℤ) + M.Epm = 2 * (W L 1 1 + W L 1 (-1)) := by
      rw [s0, s1, w, w, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun σ _ => ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with u | u <;>
        rcases Int.units_eq_one_or (Equiv.Perm.sign (M.G σ)) with v | v <;> rw [u, v] <;> decide
    have d2 : (M.Em (Fintype.card (Fin n)) : ℤ) + M.sw.Epm = 2 * (W L 1 1 + W L (-1) 1) := by
      rw [s0, s2, w, w, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun σ _ => ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with u | u <;>
        rcases Int.units_eq_one_or (Equiv.Perm.sign (M.G σ)) with v | v <;> rw [u, v] <;> decide
    have d3 : (M.Em (Fintype.card (Fin n)) : ℤ) + M.tr.sw.Epm = 2 * (W L 1 1 + W L (-1) (-1)) := by
      rw [s0, s3, w, w, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun σ _ => ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with u | u <;>
        rcases Int.units_eq_one_or (Equiv.Perm.sign (M.G σ)) with v | v <;> rw [u, v] <;> decide
    rw [d1] at e1
    rw [d2] at e2
    rw [d3] at e3
    have all : ∀ a b : ℤˣ, W L a b ≡ W L 1 1 [MOD 2] := by
      intro a b
      rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
        unfold Nat.ModEq <;> omega
    exact fun a b a' b' => (all a b).trans (all a' b').symm

/-- **Conjecture 44** of Best and Wanless for orders divisible by four, including (17). -/
theorem conjecture_44_zero {n : ℕ} (hpos : 0 < n) (hn : 4 ∣ n) (L : Fin n → Fin n → Fin n)
    (h : IsLatin L) (i j r : Fin n) :
    E L n ≡ E L (n - 1) [MOD 4] ∧ E L (n - 1) ≡ 2 * E L (n - 2) [MOD 4] ∧
    2 * E L (n - 2) ≡ 2 * t L i j [MOD 4] ∧ 2 * t L i j ≡ N L r [MOD 4] ∧
    ∑ k ∈ Icc 1 n with Odd k, Rs L k ≡ 0 [MOD 4] ∧
    ∑ k ∈ Icc 1 n with Even k, Rs L k ≡ E L n [MOD 4] := by
  obtain ⟨q, hq⟩ := hn
  obtain ⟨-, h2, h3, h4, h5, -⟩ := main (m := 2 * q) (by omega) L h i j
  have h2 := h2 r
  have x4 : ∃ c, (2 * q + 1) * t L i j = 2 * c + t L i j := ⟨q * t L i j, by ring⟩
  have x5 : ∃ c, (n + 2) * t L i j = 4 * c + 2 * t L i j := ⟨q * t L i j, by
    rw [show n + 2 = 4 * q + 2 by omega]; ring⟩
  obtain ⟨c, x4⟩ := x4
  obtain ⟨d, x5⟩ := x5
  rw [x4] at h4
  rw [x5] at h5
  have hc : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hn : Even (Fintype.card (Fin n)) := ⟨2 * q, by rw [hc, hq]; ring⟩
  have r0 : Rs L 0 = 0 := by
    rw [Rs, powersetCard_zero, sum_singleton]
    exact sum_eq_zero fun σ _ => prod_eq_zero (mem_univ i) (by simp)
  have hrange : ∀ (P : ℕ → Prop) [DecidablePred P],
      ∑ k ∈ Icc 1 n with P k, Rs L k = ∑ k ∈ range (n + 1) with P k, Rs L k := by
    intro P _
    refine sum_subset (fun k hk => ?_) fun k hk hk' => ?_
    · have := mem_filter.1 hk
      have h1 := mem_Icc.1 this.1
      exact mem_filter.2 ⟨mem_range.2 (by omega), this.2⟩
    · have := mem_filter.1 hk
      have h1 := mem_range.1 this.1
      have : k = 0 := by
        by_contra h0
        exact hk' (mem_filter.2 ⟨mem_Icc.2 (by omega), this.2⟩)
      rw [this, r0]
  have o : ∑ k ∈ Icc 1 n with Odd k, Rs L k ≡ E L (n - 1) + 2 * E L (n - 2) [MOD 4] := by
    refine (ZMod.natCast_eq_natCast_iff _ _ 4).1 ?_
    have := (toLat L h).tr.E_odd hn i
    rw [hc] at this
    rw [hrange, Rs_sum L h Odd, ← this]; push_cast; rfl
  have e : ∑ k ∈ Icc 1 n with Even k, Rs L k ≡ E L n + E L (n - 1) + 2 * E L (n - 2) [MOD 4] := by
    refine (ZMod.natCast_eq_natCast_iff _ _ 4).1 ?_
    have := (toLat L h).tr.E_even hn i
    rw [hc] at this
    rw [hrange, Rs_sum L h Even, ← this]; push_cast; rfl
  unfold Nat.ModEq at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **Conjecture 44** of Best and Wanless for orders congruent to two modulo four. -/
theorem conjecture_44_two {n : ℕ} (hn : n % 4 = 2) (L : Fin n → Fin n → Fin n) (h : IsLatin L)
    (i j r : Fin n) : E L (n - 1) ≡ 2 * t L i j [MOD 4] ∧ 2 * t L i j ≡ N L r [MOD 4] := by
  obtain ⟨-, h2, h3, -⟩ := main (m := n / 2) (by omega) L h i j
  exact ⟨h3, (h2 r).symm⟩

end OAMD.LatinParity
