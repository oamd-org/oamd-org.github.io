import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

open Finset
open scoped symmDiff

set_option linter.unusedSectionVars false

/-!
Uniform families with few odd intersections (a question of J. O'Neill, arXiv:2109.09925).
`five_le_op`: more than `n` sets of size `1 mod 4` on `n` points have at least five odd pairs.
`three_odd_pairs_large`: for `k = 3 mod 4`, some `n + 1` sets of size `k` have only three.
`uniform_iff`: hence five are forced for every `n` exactly when `k = 1 mod 4`.
-/

namespace OAMD.Oddtown

/-- Gaussian integers, by hand. -/
@[ext] structure GI where
  re : ℤ
  im : ℤ

namespace GI
instance : Zero GI := ⟨⟨0,0⟩⟩
instance : One GI := ⟨⟨1,0⟩⟩
instance : Add GI := ⟨fun a b => ⟨a.re+b.re, a.im+b.im⟩⟩
instance : Neg GI := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Mul GI := ⟨fun a b => ⟨a.re*b.re-a.im*b.im, a.re*b.im+a.im*b.re⟩⟩
@[simp] theorem zero_re : (0:GI).re = 0 := rfl
@[simp] theorem zero_im : (0:GI).im = 0 := rfl
@[simp] theorem one_re : (1:GI).re = 1 := rfl
@[simp] theorem one_im : (1:GI).im = 0 := rfl
@[simp] theorem add_re (a b : GI) : (a+b).re = a.re+b.re := rfl
@[simp] theorem add_im (a b : GI) : (a+b).im = a.im+b.im := rfl
@[simp] theorem neg_re (a : GI) : (-a).re = -a.re := rfl
@[simp] theorem neg_im (a : GI) : (-a).im = -a.im := rfl
@[simp] theorem mul_re (a b : GI) : (a*b).re = a.re*b.re-a.im*b.im := rfl
@[simp] theorem mul_im (a b : GI) : (a*b).im = a.re*b.im+a.im*b.re := rfl
instance : CommRing GI where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  neg_add_cancel a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
/-- the imaginary unit -/
def I : GI := ⟨0,1⟩
@[simp] theorem I_re : I.re = 0 := rfl
@[simp] theorem I_im : I.im = 1 := rfl
theorem I_sq : I*I = -1 := by ext <;> simp
/-- imaginary part as an additive map -/
def imHom : GI →+ ℤ where
  toFun := GI.im
  map_zero' := rfl
  map_add' _ _ := rfl
end GI
open GI

variable {α : Type*} [DecidableEq α]

theorem card_symm (y w : Finset α) : (y ∆ w).card + 2*(y∩w).card = y.card + w.card := by
  have h1 : (y ∆ w).card = (y \ w).card + (w \ y).card := by
    rw [Finset.symmDiff_def]
    exact card_union_of_disjoint (disjoint_left.2 fun a ha hb => by
      simp only [mem_sdiff] at ha hb; exact ha.2 hb.1)
  have h2 := card_sdiff_add_card_inter y w
  have h3 := card_sdiff_add_card_inter w y
  rw [inter_comm w y] at h3
  omega

theorem inter_symm (u y w : Finset α) :
    (u ∩ (y ∆ w)).card + 2*((u∩y)∩(u∩w)).card = (u∩y).card + (u∩w).card := by
  have h : u ∩ (y ∆ w) = (u∩y) ∆ (u∩w) := inf_symmDiff_distrib_left ..
  rw [h]; exact card_symm _ _

theorem pow_symm {R : Type*} [CommRing R] (u y w : Finset α) :
    (-1:R)^(u ∩ (y ∆ w)).card = (-1)^(u∩y).card * (-1)^(u∩w).card := by
  have h := inter_symm u y w
  rw [← pow_add, ← h, pow_add, pow_mul]; simp

/-- sizes `1 mod 4`, pairwise even intersections -/
def Orth (W : Finset (Finset α)) : Prop :=
  (∀ w ∈ W, w.card % 4 = 1) ∧ ∀ v ∈ W, ∀ w ∈ W, v ≠ w → (v∩w).card % 2 = 0

theorem Orth.sub {W V : Finset (Finset α)} (h : Orth W) (s : V ⊆ W) : Orth V :=
  ⟨fun w hw => h.1 w (s hw), fun v hv w hw => h.2 v (s hv) w (s hw)⟩

theorem Orth.insert {W : Finset (Finset α)} (h : Orth W) {f : Finset α} (hf : f.card % 4 = 1)
    (hp : ∀ w ∈ W, (f∩w).card % 2 = 0) : Orth (insert f W) := by
  refine ⟨fun w hw => ?_, fun v hv w hw ne => ?_⟩
  · rcases mem_insert.1 hw with rfl | hw
    exacts [hf, h.1 w hw]
  · rcases mem_insert.1 hv with hv | hv <;> rcases mem_insert.1 hw with hw | hw
    · exact absurd (hv.trans hw.symm) ne
    · rw [hv]; exact hp w hw
    · rw [hw, inter_comm]; exact hp v hv
    · exact h.2 v hv w hw ne

theorem I_pow_four (n : ℕ) : I^(n+4) = I^n := by
  have : I^4 = 1 := by
    have : I^4 = (I*I)*(I*I) := by ring
    rw [this, I_sq]; ring
  rw [pow_add, this, mul_one]

theorem I_pow_congr {a b : ℕ} (h : a % 4 = b % 4) : I^a = I^b := by
  have key : ∀ n : ℕ, I^n = I^(n%4) := by
    intro n
    conv_lhs => rw [← Nat.mod_add_div n 4]
    generalize n/4 = q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, ← add_assoc, I_pow_four, ih]
  rw [key a, key b, h]

section
variable [Fintype α]

/-- the weight of `u` against `W` -/
def wt (R : Type*) [CommRing R] (W : Finset (Finset α)) (u : Finset α) : R :=
  ∏ w ∈ W, (1 + (-1)^(u∩w).card)

theorem wt_insert (R : Type*) [CommRing R] {W : Finset (Finset α)} {w : Finset α} (h : w ∉ W)
    (u : Finset α) : wt R (insert w W) u = (1 + (-1)^(u∩w).card) * wt R W u := by
  unfold wt; rw [prod_insert h]

theorem prod_sign {R : Type*} [CommRing R] (t y : Finset α) :
    ∏ a ∈ t, (if a ∈ y then (-1:R) else 1) = (-1)^(t∩y).card := by
  rw [Finset.prod_ite_mem, prod_const]

theorem gauss_base (y : Finset α) :
    ∑ u : Finset α, (-I)^u.card * (-1)^(u∩y).card = (1-I)^(Fintype.card α) * I^y.card := by
  have h := Finset.prod_one_add (f := fun a : α => (-I) * (if a ∈ y then (-1:GI) else 1)) univ
  rw [powerset_univ] at h
  have h1 : ∀ u : Finset α, ∏ a ∈ u, ((-I) * (if a ∈ y then (-1:GI) else 1))
      = (-I)^u.card * (-1)^(u∩y).card := fun u => by
    rw [prod_mul_distrib, prod_const, prod_sign]
  simp only [h1] at h
  rw [← h]
  have h2 : ∀ a : α, (1 + (-I) * (if a ∈ y then (-1:GI) else 1))
      = (1-I) * (if a ∈ y then I else 1) := fun a => by
    split_ifs
    · linear_combination I_sq
    · ring
  simp only [h2]
  rw [prod_mul_distrib, prod_const, Finset.prod_ite_mem, prod_const, univ_inter, card_univ]

/-- The Gauss sum identity. -/
theorem gauss (W : Finset (Finset α)) : Orth W → ∀ y : Finset α,
    (∀ w ∈ W, (y∩w).card % 2 = 0) →
    ∑ u : Finset α, (-I)^u.card * (-1)^(u∩y).card * wt GI W u
      = (1-I)^(Fintype.card α) * I^y.card * (1+I)^W.card := by
  induction W using Finset.induction_on with
  | empty => intro _ y _; simp [wt, gauss_base]
  | insert w W hw ih =>
    intro h y hy
    have hW := h.sub (subset_insert w W)
    have e1 := ih hW y (fun v hv => hy v (mem_insert_of_mem hv))
    have e2 := ih hW (y ∆ w) (fun v hv => by
      have a := hy v (mem_insert_of_mem hv)
      have b := h.2 w (mem_insert_self ..) v (mem_insert_of_mem hv) (fun e => hw (e ▸ hv))
      have c := inter_symm v y w
      rw [inter_comm v (y ∆ w), inter_comm v y, inter_comm v w] at c
      omega)
    have e3 : I^(y ∆ w).card = I^y.card * I := by
      rw [← pow_succ]
      refine I_pow_congr ?_
      have a := card_symm y w
      have b := hy w (mem_insert_self ..)
      have c := h.1 w (mem_insert_self ..)
      omega
    rw [e3] at e2
    rw [card_insert_of_notMem hw]
    calc _ = ∑ u : Finset α, ((-I)^u.card * (-1)^(u∩y).card * wt GI W u
          + (-I)^u.card * (-1)^(u∩(y ∆ w)).card * wt GI W u) :=
          sum_congr rfl fun u _ => by rw [wt_insert GI hw, pow_symm]; ring
      _ = _ := by rw [sum_add_distrib, e1, e2]; ring

/-- Counting the vectors orthogonal to `W`. -/
theorem count (W : Finset (Finset α)) : Orth W → ∀ y : Finset α,
    (∀ w ∈ W, (y∩w).card % 2 = 0) →
    ∑ u : Finset α, (-1:ℤ)^(u∩y).card * wt ℤ W u = if y = ∅ then 2^(Fintype.card α) else 0 := by
  induction W using Finset.induction_on with
  | empty =>
    intro _ y _
    split_ifs with h
    · subst h; simp [wt]
    · obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.1 h
      have h := Finset.prod_one_add (f := fun a : α => (if a ∈ y then (-1:ℤ) else 1)) univ
      rw [powerset_univ] at h
      simp only [prod_sign] at h
      simp only [wt, prod_empty, mul_one]
      rw [← h]
      exact prod_eq_zero (mem_univ a) (by simp [ha])
  | insert w W hw ih =>
    intro h y hy
    have hW := h.sub (subset_insert w W)
    have e1 := ih hW y (fun v hv => hy v (mem_insert_of_mem hv))
    have e2 := ih hW (y ∆ w) (fun v hv => by
      have a := hy v (mem_insert_of_mem hv)
      have b := h.2 w (mem_insert_self ..) v (mem_insert_of_mem hv) (fun e => hw (e ▸ hv))
      have c := inter_symm v y w
      rw [inter_comm v (y ∆ w), inter_comm v y, inter_comm v w] at c
      omega)
    have ne : y ∆ w ≠ ∅ := fun e => by
      have a := card_symm y w
      have b := hy w (mem_insert_self ..)
      have c := h.1 w (mem_insert_self ..)
      have d : y = w := symmDiff_eq_bot.1 e
      subst d; rw [inter_self] at b; omega
    rw [ite_eq_right ne] at e2
    calc _ = ∑ u : Finset α, ((-1:ℤ)^(u∩y).card * wt ℤ W u
          + (-1)^(u∩(y ∆ w)).card * wt ℤ W u) :=
          sum_congr rfl fun u _ => by rw [wt_insert ℤ hw, pow_symm]; ring
      _ = _ := by rw [sum_add_distrib, e1, e2, add_zero]

theorem wt_perp (R : Type*) [CommRing R] {W : Finset (Finset α)} {u : Finset α}
    (h : ∀ w ∈ W, (u∩w).card % 2 = 0) : wt R W u = 2^W.card := by
  unfold wt
  rw [prod_congr rfl (g := fun _ => (2:R)), prod_const]
  intro w hw
  rw [Even.neg_one_pow (Nat.even_iff.2 (h w hw))]; norm_num

theorem wt_not (R : Type*) [CommRing R] {W : Finset (Finset α)} {u : Finset α}
    (h : ¬ ∀ w ∈ W, (u∩w).card % 2 = 0) : wt R W u = 0 := by
  push Not at h
  obtain ⟨w, hw, h⟩ := h
  refine prod_eq_zero hw ?_
  rw [Odd.neg_one_pow (Nat.odd_iff.2 (by omega))]; ring

theorem wt_nonneg (W : Finset (Finset α)) (u : Finset α) : 0 ≤ wt ℤ W u := by
  by_cases h : ∀ w ∈ W, (u∩w).card % 2 = 0
  · rw [wt_perp ℤ h]; positivity
  · rw [wt_not ℤ h]

theorem total {W : Finset (Finset α)} (h : Orth W) :
    ∑ u : Finset α, wt ℤ W u = 2^(Fintype.card α) := by
  have := count W h ∅ (by simp)
  simpa using this

theorem card_le {W : Finset (Finset α)} (h : Orth W) : W.card ≤ Fintype.card α := by
  have h1 := single_le_sum (f := wt ℤ W) (fun u _ => wt_nonneg W u) (mem_univ ∅)
  rw [total h, wt_perp ℤ (by simp)] at h1
  by_contra no
  have : (2:ℤ)^(Fintype.card α) < 2^W.card := pow_lt_pow_right₀ (by norm_num) (by omega)
  omega

theorem perp_eq_empty {B : Finset (Finset α)} (h : Orth B) (hc : B.card = Fintype.card α)
    {z : Finset α} (hz : ∀ b ∈ B, (z∩b).card % 2 = 0) : z = ∅ := by
  by_contra ne
  have h1 := sum_le_sum_of_subset_of_nonneg (f := wt ℤ B) (subset_univ {∅, z})
    (fun u _ _ => wt_nonneg B u)
  rw [total h, sum_pair (Ne.symm ne), wt_perp ℤ (by simp), wt_perp ℤ hz, hc] at h1
  have : (0:ℤ) < 2^(Fintype.card α) := by positivity
  omega

theorem im_pow_nonneg {n : ℕ} (h : n % 4 ≠ 1) : 0 ≤ ((-I)^n).im := by
  have e : (-I)^n = (I^n)^3 := by
    have : -I = I^3 := by
      have : I^3 = (I*I)*I := by ring
      rw [this, I_sq]; ring
    rw [this, ← pow_mul, ← pow_mul, mul_comm]
  rw [e, I_pow_congr (b := n%4) (by omega)]
  have : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases n % 4
  · simp
  · exact absurd rfl h
  · simp [pow_succ]
  · simp [pow_succ]

theorem two_pow_mul_im (m : ℕ) (z : GI) : ((2:GI)^m * z).im = 2^m * z.im := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    have : (2:GI)^(m+1) * z = 2^m * (z+z) := by ring
    rw [this, ih, add_im]; ring

/-- An orthogonal family missing one, two or three members can be enlarged. -/
theorem exists_next {W : Finset (Finset α)} (h : Orth W) {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 3)
    (hc : W.card + j = Fintype.card α) :
    ∃ f : Finset α, f.card % 4 = 1 ∧ ∀ w ∈ W, (f∩w).card % 2 = 0 := by
  by_contra no
  push Not at no
  have g := gauss W h ∅ (by simp)
  have e : (1-I)^(Fintype.card α) * I^(∅ : Finset α).card * (1+I)^W.card
      = 2^W.card * (1-I)^j := by
    have : (1-I)*(1+I) = 2 := by linear_combination -I_sq
    rw [← hc, pow_add, ← this, mul_pow]; simp; ring
  rw [e] at g
  have g2 := congrArg GI.im g
  rw [two_pow_mul_im] at g2
  have g3 : (0:ℤ) ≤ (∑ u : Finset α, (-I)^u.card * (-1)^(u∩∅).card * wt GI W u).im := by
    have : (∑ u : Finset α, (-I)^u.card * (-1)^(u∩∅).card * wt GI W u).im
        = ∑ u : Finset α, ((-I)^u.card * (-1)^(u∩∅).card * wt GI W u).im := map_sum imHom _ _
    rw [this]
    refine sum_nonneg fun u _ => ?_
    by_cases p : ∀ w ∈ W, (u∩w).card % 2 = 0
    · have q : u.card % 4 ≠ 1 := fun q => by
        obtain ⟨w, hw, r⟩ := no u q
        exact r (p w hw)
      rw [wt_perp GI p, mul_comm, two_pow_mul_im]
      have := im_pow_nonneg q
      simp only [inter_empty, card_empty, pow_zero, mul_one]
      positivity
    · rw [wt_not GI p, mul_zero]; simp
  rw [g2] at g3
  have g4 : ((1-I)^j).im < 0 := by
    interval_cases j <;> simp [pow_succ, sub_eq_add_neg]
  have : (0:ℤ) < 2^W.card := by positivity
  nlinarith

theorem extend {W : Finset (Finset α)} (h : Orth W) (hc : Fintype.card α ≤ W.card + 3) :
    ∃ B, W ⊆ B ∧ Orth B ∧ B.card = Fintype.card α := by
  obtain ⟨j, hj⟩ : ∃ j, W.card + j = Fintype.card α := ⟨_, Nat.add_sub_cancel' (card_le h)⟩
  have hj3 : j ≤ 3 := by omega
  clear hc
  induction j generalizing W with
  | zero => exact ⟨W, Subset.rfl, h, hj⟩
  | succ j ih =>
    obtain ⟨f, f1, f2⟩ := exists_next h (j := j+1) (by omega) hj3 hj
    have fW : f ∉ W := fun q => by
      have := f2 f q
      rw [inter_self] at this; omega
    obtain ⟨B, b1, b2, b3⟩ := ih (h.insert f1 f2) (by rw [card_insert_of_notMem fW]; omega)
      (by omega)
    exact ⟨B, (subset_insert f W).trans b1, b2, b3⟩

/-- Sums of members of an orthogonal family. -/
theorem comb {B : Finset (Finset α)} (h : Orth B) (T : Finset (Finset α)) : T ⊆ B →
    ∃ x : Finset α, x.card % 4 = T.card % 4 ∧ ∀ b ∈ B, ((x∩b).card % 2 = 1 ↔ b ∈ T) := by
  induction T using Finset.induction_on with
  | empty => intro _; exact ⟨∅, by simp, by simp⟩
  | insert c T hc ih =>
    intro s
    obtain ⟨x, x1, x2⟩ := ih ((subset_insert c T).trans s)
    have cB := s (mem_insert_self c T)
    refine ⟨x ∆ c, ?_, fun b hb => ?_⟩
    · have a := card_symm x c
      have b := (x2 c cB).not.2 hc
      have d := h.1 c cB
      rw [card_insert_of_notMem hc]; omega
    · have a := inter_symm b x c
      rw [inter_comm b (x ∆ c), inter_comm b x, inter_comm b c] at a
      have d := x2 b hb
      rw [mem_insert]
      by_cases e : b = c
      · subst e
        have := h.1 b hb
        rw [inter_self] at a
        have := d.not.2 hc
        simp only [true_or, iff_true]; omega
      · have := h.2 c cB b hb (Ne.symm e)
        simp only [e, false_or]
        rw [← d]; omega

/-- A set of size `1 mod 4` outside a full orthogonal family meets at least five members oddly. -/
theorem heavy {B : Finset (Finset α)} (h : Orth B) (hc : B.card = Fintype.card α)
    {v : Finset α} (hv : v.card % 4 = 1) (nv : v ∉ B) :
    5 ≤ (B.filter fun b => (v∩b).card % 2 = 1).card := by
  set N := B.filter fun b => (v∩b).card % 2 = 1 with hN
  obtain ⟨x, x1, x2⟩ := comb h N (filter_subset ..)
  have e : v = x := by
    refine symmDiff_eq_bot.1 (perp_eq_empty h hc fun b hb => ?_)
    have a := inter_symm b v x
    rw [inter_comm b (v ∆ x), inter_comm b v, inter_comm b x] at a
    have c := x2 b hb
    rw [hN, mem_filter] at c
    by_cases d : (v∩b).card % 2 = 1
    · have := c.2 ⟨hb, d⟩; omega
    · have := c.not.2 (fun q => d q.2); omega
  rw [← e, hv] at x1
  by_contra no
  have one : N.card = 1 := by omega
  obtain ⟨b, hb⟩ := card_eq_one.1 one
  have bN : b ∈ N := by rw [hb]; exact mem_singleton_self b
  have bB := (mem_filter.1 bN).1
  have : v = b := by
    refine symmDiff_eq_bot.1 (perp_eq_empty h hc fun c hc => ?_)
    have a := inter_symm c v b
    rw [inter_comm c (v ∆ b), inter_comm c v, inter_comm c b] at a
    by_cases d : c = b
    · subst d
      have := (mem_filter.1 bN).2
      have := h.1 c hc
      rw [inter_self] at a; omega
    · have := h.2 b bB c hc (Ne.symm d)
      have : c ∉ N := by rw [hb, mem_singleton]; exact d
      have : ¬ (v∩c).card % 2 = 1 := fun q => this (mem_filter.2 ⟨hc, q⟩)
      omega
  exact nv (this ▸ bB)

end

/-! ### Counting pairs -/

/-- the two-element subfamilies `{a, b}` of `F` with `r a b` -/
def pairs {β : Type*} [DecidableEq β] (r : β → β → Prop) [DecidableRel r] (F : Finset β) :
    Finset (Finset β) :=
  (F.powersetCard 2).filter fun P => ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ r a b

/-- `op F`: the number of two-element subfamilies `{A, B}` of `F` with `|A ∩ B|` odd. -/
def op {α : Type*} [DecidableEq α] (F : Finset (Finset α)) : ℕ :=
  (pairs (fun A B : Finset α => Odd (A ∩ B).card) F).card

theorem pair_mem {β : Type*} [DecidableEq β] {r : β → β → Prop} [DecidableRel r] {F : Finset β}
    {a b : β} (ha : a ∈ F) (hb : b ∈ F) (ne : a ≠ b) (h : r a b) : {a, b} ∈ pairs r F := by
  refine mem_filter.2 ⟨mem_powersetCard.2 ⟨?_, card_pair ne⟩,
    a, by simp, b, by simp, ne, h⟩
  intro x hx
  rcases mem_insert.1 hx with rfl | hx
  · exact ha
  · rw [mem_singleton.1 hx]; exact hb

/-- Few related pairs leave a large unrelated subfamily. -/
theorem cover {β : Type*} [DecidableEq β] (r : β → β → Prop) [DecidableRel r] (F : Finset β) :
    ∃ W ⊆ F, F.card ≤ W.card + (pairs r F).card ∧ ∀ a ∈ W, ∀ b ∈ W, a ≠ b → ¬ r a b := by
  classical
  rcases isEmpty_or_nonempty β with e | e
  · exact ⟨F, Subset.rfl, by omega, fun a => (e.false a).elim⟩
  have ch : ∀ P : Finset β, P ∈ pairs r F → ∃ a, a ∈ P := fun P hP => by
    obtain ⟨a, ha, -⟩ := (mem_filter.1 hP).2
    exact ⟨a, ha⟩
  choose! c hc using ch
  refine ⟨F \ (pairs r F).image c, sdiff_subset, ?_, fun a ha b hb ne h => ?_⟩
  · have h1 := card_le_card_sdiff_add_card (s := F) (t := (pairs r F).image c)
    have h2 := card_image_le (s := pairs r F) (f := c)
    omega
  · rw [mem_sdiff] at ha hb
    have p := pair_mem ha.1 hb.1 ne h
    have q := hc _ p
    have q' := mem_image_of_mem c p
    rcases mem_insert.1 q with e | e
    · exact ha.2 (e ▸ q')
    · exact hb.2 (mem_singleton.1 e ▸ q')

/-- **Lower bound.** More than `n` sets of size `1 mod 4` on `n` points have at least five pairs
with odd intersection. -/
theorem five_le_op {α : Type*} [DecidableEq α] [Fintype α] (F : Finset (Finset α))
    (h1 : ∀ A ∈ F, A.card % 4 = 1) (h2 : Fintype.card α < F.card) : 5 ≤ op F := by
  by_contra no
  obtain ⟨W, WF, Wc, Wo⟩ := cover (fun A B : Finset α => Odd (A ∩ B).card) F
  change F.card ≤ W.card + op F at Wc
  have oW : Orth W := ⟨fun w hw => h1 w (WF hw), fun v hv w hw ne =>
    Nat.even_iff.1 (Nat.not_odd_iff_even.1 (Wo v hv w hw ne))⟩
  obtain ⟨B, WB, oB, cB⟩ := extend oW (by omega)
  set H := F \ B with hH
  set L := F ∩ B with hL
  have c1 : H.card + L.card = F.card := card_sdiff_add_card_inter F B
  have c2 : (B \ F).card + L.card = B.card := by
    have := card_sdiff_add_card_inter B F
    rwa [inter_comm B F] at this
  have c3 : W.card ≤ L.card := card_le_card (subset_inter WF WB)
  -- every member outside `B` has many odd partners in `L`
  have deg : ∀ v ∈ H, 6 ≤ (L.filter fun b => (v∩b).card % 2 = 1).card + H.card := by
    intro v hv
    rw [hH, mem_sdiff] at hv
    have a := heavy oB cB (h1 v hv.1) hv.2
    have b : (B.filter fun b => (v∩b).card % 2 = 1) ⊆
        (L.filter fun b => (v∩b).card % 2 = 1) ∪ (B \ F) := by
      intro x hx
      rw [mem_filter] at hx
      by_cases xF : x ∈ F
      · exact mem_union_left _ (mem_filter.2 ⟨mem_inter.2 ⟨xF, hx.1⟩, hx.2⟩)
      · exact mem_union_right _ (mem_sdiff.2 ⟨hx.1, xF⟩)
    have c := (card_le_card b).trans (card_union_le _ _)
    omega
  -- count the pairs
  set S := H.sigma fun v => L.filter fun b => (v∩b).card % 2 = 1 with hS
  have cS : H.card * (6 - H.card) ≤ S.card := by
    rw [hS, card_sigma, ← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun v hv => by have := deg v hv; omega
  have inj : S.card ≤ op F := by
    refine card_le_card_of_injOn (fun p => {p.1, p.2}) (fun p hp => ?_) (fun p hp q hq e => ?_)
    · rw [mem_coe, hS, mem_sigma, mem_filter, hH, hL, mem_sdiff, mem_inter] at hp
      obtain ⟨⟨a, b⟩, ⟨c, d⟩, e⟩ := hp
      exact pair_mem a c (fun q => b (q ▸ d)) (Nat.odd_iff.2 e)
    · rw [mem_coe, hS, mem_sigma, mem_filter, hH, hL, mem_sdiff, mem_inter] at hp hq
      obtain ⟨p1, p2⟩ := p
      obtain ⟨q1, q2⟩ := q
      obtain ⟨⟨a, b⟩, ⟨c, d⟩, -⟩ := hp
      obtain ⟨⟨a', b'⟩, ⟨c', d'⟩, -⟩ := hq
      simp only at a b c d a' b' c' d' e
      have x1 : p1 ∈ ({q1, q2} : Finset (Finset α)) := e ▸ mem_insert_self ..
      have x2 : p2 ∈ ({q1, q2} : Finset (Finset α)) := e ▸ (by simp)
      have y1 : p1 = q1 := by
        rcases mem_insert.1 x1 with y | y
        · exact y
        · exact absurd (mem_singleton.1 y ▸ d') b
      have y2 : p2 = q2 := by
        rcases mem_insert.1 x2 with y | y
        · exact absurd (y ▸ d) b'
        · exact mem_singleton.1 y
      rw [y1, y2]
  have c4 : 1 ≤ H.card := by
    have := card_le oB
    have := card_le_card (inter_subset_right : L ⊆ B)
    omega
  have c5 : H.card ≤ 4 := by omega
  have : 5 ≤ H.card * (6 - H.card) := by
    interval_cases H.card <;> norm_num
  omega

/-! ### The families with three odd pairs -/

theorem mem_pairs {β : Type*} [DecidableEq β] {r : β → β → Prop} [DecidableRel r] {F : Finset β}
    {P : Finset β} : P ∈ pairs r F ↔ ∃ a ∈ F, ∃ b ∈ F, a ≠ b ∧ r a b ∧ P = {a, b} := by
  constructor
  · intro h
    obtain ⟨h1, a, ha, b, hb, ne, h⟩ := mem_filter.1 h
    obtain ⟨s, c⟩ := mem_powersetCard.1 h1
    refine ⟨a, s ha, b, s hb, ne, h, (eq_of_subset_of_card_le ?_ ?_).symm⟩
    · intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact ha
      · rw [mem_singleton.1 hx]; exact hb
    · rw [c, card_pair ne]
  · rintro ⟨a, ha, b, hb, ne, h, rfl⟩
    exact pair_mem ha hb ne h

theorem pairs_congr {β : Type*} [DecidableEq β] {r r' : β → β → Prop} [DecidableRel r]
    [DecidableRel r'] {F F' : Finset β} (s : F' ⊆ F)
    (h : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → r a b → a ∈ F' ∧ b ∈ F')
    (h' : ∀ a ∈ F', ∀ b ∈ F', a ≠ b → (r a b ↔ r' a b)) : pairs r F = pairs r' F' := by
  ext P
  rw [mem_pairs, mem_pairs]
  constructor
  · rintro ⟨a, ha, b, hb, ne, q, e⟩
    obtain ⟨a', b'⟩ := h a ha b hb ne q
    exact ⟨a, a', b, b', ne, (h' a a' b b' ne).1 q, e⟩
  · rintro ⟨a, ha, b, hb, ne, q, e⟩
    exact ⟨a, s ha, b, s hb, ne, (h' a ha b hb ne).2 q, e⟩

theorem card_pairs_image {β γ : Type*} [DecidableEq β] [DecidableEq γ] (r : γ → γ → Prop)
    [DecidableRel r] (f : β → γ) (J : Finset β) (inj : ∀ a ∈ J, ∀ b ∈ J, f a = f b → a = b) :
    (pairs r (J.image f)).card = (pairs (fun a b => r (f a) (f b)) J).card := by
  have e : pairs r (J.image f) = (pairs (fun a b => r (f a) (f b)) J).image (Finset.image f) := by
    ext P
    rw [mem_image, mem_pairs]
    constructor
    · rintro ⟨a, ha, b, hb, ne, h, rfl⟩
      obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
      exact ⟨{x, y}, pair_mem hx hy (fun q => ne (congrArg f q)) h, by simp [image_insert]⟩
    · rintro ⟨Q, hQ, rfl⟩
      obtain ⟨x, hx, y, hy, ne, h, rfl⟩ := mem_pairs.1 hQ
      exact ⟨f x, mem_image_of_mem f hx, f y, mem_image_of_mem f hy,
        fun q => ne (inj x hx y hy q), h, by simp [image_insert]⟩
  rw [e]
  refine card_image_of_injOn fun Q hQ Q' hQ' q => ?_
  have s : Q ⊆ J := (mem_powersetCard.1 (mem_filter.1 hQ).1).1
  have s' : Q' ⊆ J := (mem_powersetCard.1 (mem_filter.1 hQ').1).1
  replace q : Q.image f = Q'.image f := q
  ext x
  constructor
  · intro hx
    have := mem_image_of_mem f hx
    rw [q] at this
    obtain ⟨y, hy, e⟩ := mem_image.1 this
    rw [← inj y (s' hy) x (s hx) e]; exact hy
  · intro hx
    have := mem_image_of_mem f hx
    rw [← q] at this
    obtain ⟨y, hy, e⟩ := mem_image.1 this
    rw [← inj y (s hy) x (s' hx) e]; exact hy

/-- `op` does not depend on the names of the points. -/
theorem op_image {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α → β)
    (he : Function.Injective e) (F : Finset (Finset α)) :
    op (F.image (Finset.image e)) = op F := by
  unfold op
  rw [card_pairs_image _ _ _ (fun a _ b _ h => image_injective he h)]
  congr 1
  refine pairs_congr Subset.rfl (fun a ha b hb _ _ => ⟨ha, hb⟩) (fun a _ b _ _ => ?_)
  rw [← image_inter _ _ he, card_image_of_injective _ he]

/-- the points: four, one, and blocks of `2s+2, 2s+2, 2s+3, 2s+1` -/
abbrev Pt (s : ℕ) := Fin 4 ⊕ Unit ⊕ Fin (2*s+2) ⊕ Fin (2*s+2) ⊕ Fin (2*s+3) ⊕ Fin (2*s+1)

instance ptDec (s : ℕ) : DecidableEq (Pt s) := inferInstance
instance ptsDec (s : ℕ) : DecidableEq (Finset (Pt s)) :=
  @Finset.decidableEq _ (ptDec s)

/-- a set of points given blockwise -/
def mk {s : ℕ} (d : Finset (Fin 4)) (y : Finset Unit) (a : Finset (Fin (2*s+2)))
    (a' : Finset (Fin (2*s+2))) (b : Finset (Fin (2*s+3))) (b' : Finset (Fin (2*s+1))) :
    Finset (Pt s) :=
  d.disjSum (y.disjSum (a.disjSum (a'.disjSum (b.disjSum b'))))

theorem disjSum_inter {β γ : Type*} [DecidableEq β] [DecidableEq γ] (s s' : Finset β)
    (t t' : Finset γ) : s.disjSum t ∩ s'.disjSum t' = (s∩s').disjSum (t∩t') := by
  ext x; rcases x with x | x <;> simp

theorem card_mk {s : ℕ} (d : Finset (Fin 4)) (y : Finset Unit) (a : Finset (Fin (2*s+2)))
    (a' : Finset (Fin (2*s+2))) (b : Finset (Fin (2*s+3))) (b' : Finset (Fin (2*s+1))) :
    (mk d y a a' b b').card = d.card + (y.card + (a.card + (a'.card + (b.card + b'.card)))) := by
  simp only [mk, card_disjSum]

theorem mk_inter {s : ℕ} (d d2 : Finset (Fin 4)) (y y2 : Finset Unit)
    (a a2 : Finset (Fin (2*s+2))) (a' a2' : Finset (Fin (2*s+2))) (b b2 : Finset (Fin (2*s+3)))
    (b' b2' : Finset (Fin (2*s+1))) :
    mk d y a a' b b' ∩ mk d2 y2 a2 a2' b2 b2' =
      mk (d∩d2) (y∩y2) (a∩a2) (a'∩a2') (b∩b2) (b'∩b2') := by
  simp only [mk, disjSum_inter]

/-- names of the sets -/
abbrev Ix (s : ℕ) :=
  Finset (Fin 4) ⊕ Fin (2*s+2) ⊕ Fin (2*s+2) ⊕ Fin (2*s+3) ⊕ Fin (2*s+1)

/-- the sets -/
def st {s : ℕ} : Ix s → Finset (Pt s)
  | .inl p => mk p ∅ univ ∅ univ ∅
  | .inr (.inl a) => mk univ ∅ univ {a}ᶜ ∅ ∅
  | .inr (.inr (.inl a)) => mk ∅ univ {a} univ univ ∅
  | .inr (.inr (.inr (.inl b))) => mk univ ∅ ∅ ∅ {b}ᶜ univ
  | .inr (.inr (.inr (.inr b))) => mk univ univ univ ∅ ∅ {b}ᶜ

/-- the names in use -/
def Js (s : ℕ) : Finset (Ix s) := (powersetCard 2 univ).disjSum univ

theorem compl_card {m : ℕ} (a : Fin m) : ({a}ᶜ : Finset (Fin m)).card + 1 = m := by
  have := card_compl_add_card ({a} : Finset (Fin m))
  simpa using this

theorem compl_inter {m : ℕ} {a b : Fin m} (h : a ≠ b) :
    (({a}ᶜ : Finset (Fin m)) ∩ {b}ᶜ).card + 2 = m := by
  have := card_compl_add_card ({a, b} : Finset (Fin m))
  rw [card_pair h, Fintype.card_fin] at this
  rwa [← compl_union, ← insert_eq]

theorem st_card {s : ℕ} (i : Ix s) (hi : i ∈ Js s) : (st i).card = 4*s+7 := by
  rcases i with p | a | a | b | b
  · have : p.card = 2 := by
      rw [Js, inl_mem_disjSum, mem_powersetCard] at hi; exact hi.2
    simp only [st, card_mk, this, card_empty, card_univ, Fintype.card_fin]; omega
  all_goals
    simp only [st, card_mk, card_empty, card_univ, Fintype.card_fin, Fintype.card_unit,
      card_singleton]
  · have := compl_card a; omega
  · omega
  · have := compl_card b; omega
  · have := compl_card b; omega

/-- All intersections. -/
theorem st_inter {s : ℕ} (i j : Ix s) (hi : i ∈ Js s) (hj : j ∈ Js s) (ne : i ≠ j) :
    (st i ∩ st j).card < 4*s+7 ∧ (Odd (st i ∩ st j).card →
      ∃ p q : Finset (Fin 4), i = .inl p ∧ j = .inl q) := by
  have two : ∀ p : Finset (Fin 4), (.inl p : Ix s) ∈ Js s → p.card = 2 := fun p h => by
    rw [Js, inl_mem_disjSum, mem_powersetCard] at h; exact h.2
  rw [Nat.odd_iff]
  rcases i with p | a | a | b | b <;> rcases j with q | c | c | d | d
  · have hp := two p hi
    have hq := two q hj
    refine ⟨?_, fun _ => ⟨p, q, rfl, rfl⟩⟩
    have : (p∩q).card < 2 := by
      by_contra no
      have h1 : p ∩ q = p := eq_of_subset_of_card_le inter_subset_left (by omega)
      have h2 : p ∩ q = q := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact ne (by rw [← h1, h2])
    simp only [st, mk_inter, card_mk, inter_self, card_empty, card_univ, Fintype.card_fin]
    omega
  all_goals
    simp only [st, mk_inter, card_mk, inter_self, inter_univ, univ_inter, inter_empty, empty_inter,
      card_empty, card_univ, Fintype.card_fin, Fintype.card_unit, card_singleton]
  all_goals try have hp := two _ hi
  all_goals try have hq := two _ hj
  all_goals try have h1 := compl_card a
  all_goals try have h2 := compl_card b
  all_goals try have h3 := compl_card c
  all_goals try have h4 := compl_card d
  case inr.inl.inr.inl =>
    have h5 := compl_inter (show a ≠ c from fun h => ne (by rw [h]))
    exact ⟨by omega, fun h => by omega⟩
  case inr.inr.inl.inr.inr.inl =>
    have h7 : (({a} : Finset (Fin (2*s+2))) ∩ {c}).card = 0 := by
      rw [card_eq_zero, ← disjoint_iff_inter_eq_empty, disjoint_singleton]
      exact fun h => ne (by rw [h])
    exact ⟨by omega, fun h => by omega⟩
  case inr.inr.inr.inl.inr.inr.inr.inl =>
    have h6 := compl_inter (show b ≠ d from fun h => ne (by rw [h]))
    exact ⟨by omega, fun h => by omega⟩
  case inr.inr.inr.inr.inr.inr.inr.inr =>
    have h6 := compl_inter (show b ≠ d from fun h => ne (by rw [h]))
    exact ⟨by omega, fun h => by omega⟩
  all_goals exact ⟨by omega, fun h => by omega⟩

/-- the family -/
def fam (s : ℕ) : Finset (Finset (Pt s)) := (Js s).image st

theorem st_inj {s : ℕ} (i : Ix s) (hi : i ∈ Js s) (j : Ix s) (hj : j ∈ Js s)
    (h : st i = st j) : i = j := by
  by_contra ne
  have a := (st_inter i j hi hj ne).1
  rw [h, inter_self, st_card j hj] at a
  omega

theorem fam_card (s : ℕ) : (fam s).card = Fintype.card (Pt s) + 1 := by
  rw [fam, card_image_of_injOn (fun i hi j hj h => st_inj i hi j hj h), Js, card_disjSum,
    card_powersetCard, card_univ, card_univ]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  have : Nat.choose 4 2 = 6 := rfl
  omega

theorem six : (pairs (fun p q : Finset (Fin 4) => (p∩q).card % 2 = 0)
    (powersetCard 2 univ)).card = 3 := by decide +kernel

theorem op_fam (s : ℕ) : op (fam s) = 3 := by
  unfold op fam
  rw [card_pairs_image _ _ _ st_inj]
  have h1 := pairs_congr (r := fun i j : Ix s => Odd (st i ∩ st j).card)
    (r' := fun i j : Ix s => Odd (st i ∩ st j).card) (F := Js s)
    (F' := (powersetCard 2 univ).image (Sum.inl : Finset (Fin 4) → Ix s))
    (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
      exact inl_mem_disjSum.2 hp)
    (fun i hi j hj ne h => by
      obtain ⟨p, q, rfl, rfl⟩ := (st_inter i j hi hj ne).2 h
      exact ⟨mem_image_of_mem _ (inl_mem_disjSum.1 hi), mem_image_of_mem _ (inl_mem_disjSum.1 hj)⟩)
    (fun _ _ _ _ _ => Iff.rfl)
  rw [h1, card_pairs_image _ _ _ (fun a _ b _ h => Sum.inl_injective h)]
  refine Eq.trans (congrArg card ?_) six
  refine pairs_congr Subset.rfl (fun a ha b hb _ _ => ⟨ha, hb⟩) (fun p _ q _ _ => ?_)
  simp only [st, mk_inter, card_mk, inter_self, card_empty, card_univ, Fintype.card_fin]
  rw [Nat.odd_iff]; omega

/-- The six triples of five points through the last point. -/
def small : Finset (Finset (Fin 5)) := (powersetCard 3 univ).filter fun A => 4 ∈ A

theorem small_spec : (∀ A ∈ small, A.card = 3) ∧ small.card = 6 ∧ op small = 3 := by
  refine ⟨fun A hA => (mem_powersetCard.1 (mem_filter.1 hA).1).2, by decide +kernel, ?_⟩
  unfold op small; decide +kernel

/-- **Upper bound.** For every `k = 3 mod 4` there are `n + 1` sets of size `k` on `n` points with
only three odd intersections. -/
theorem three_odd_pairs (k : ℕ) (hk : k % 4 = 3) :
    ∃ n, ∃ F : Finset (Finset (Fin n)), (∀ A ∈ F, A.card = k) ∧ F.card = n+1 ∧ op F = 3 := by
  by_cases h : k = 3
  · subst h; exact ⟨5, small, small_spec⟩
  obtain ⟨s, rfl⟩ : ∃ s, k = 4*s+7 := ⟨(k-7)/4, by omega⟩
  let e := Fintype.equivFin (Pt s)
  refine ⟨Fintype.card (Pt s), (fam s).image (Finset.image e), fun A hA => ?_, ?_, ?_⟩
  · obtain ⟨B, hB, rfl⟩ := mem_image.1 hA
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hB
    rw [card_image_of_injective _ e.injective, st_card i hi]
  · rw [card_image_of_injective _ (image_injective e.injective), fam_card]
  · rw [op_image _ e.injective, op_fam]

/-- **O'Neill's uniform question.** For odd `k ≥ 3`, five odd intersections are forced for every
`n` exactly when `k = 1 mod 4`. -/
theorem uniform_iff (k : ℕ) (hk : k % 2 = 1) :
    (∀ n, ∀ F : Finset (Finset (Fin n)), (∀ A ∈ F, A.card = k) → n+1 ≤ F.card → 5 ≤ op F)
      ↔ k % 4 = 1 := by
  constructor
  · intro h
    by_contra no
    obtain ⟨n, F, a, b, c⟩ := three_odd_pairs k (by omega)
    have := h n F a b.ge
    omega
  · intro h n F a b
    exact five_le_op F (fun A hA => by rw [a A hA]; exact h) (by rw [Fintype.card_fin]; omega)

/-! ### Infinitely many ground sets -/

/-- `F` together with all `(m-1)`-sets of a new block of `m` points -/
def addBlock {α : Type*} [DecidableEq α] (m : ℕ) (F : Finset (Finset α)) :
    Finset (Finset (α ⊕ Fin m)) :=
  F.image (Finset.image Sum.inl) ∪ univ.image fun i : Fin m => ({i}ᶜ : Finset (Fin m)).image Sum.inr

theorem addBlock_spec {α : Type*} [DecidableEq α] {k : ℕ} (hk : k % 2 = 1) (hk3 : 3 ≤ k)
    (F : Finset (Finset α)) (hF : ∀ A ∈ F, A.card = k) :
    (∀ A ∈ addBlock (k+1) F, A.card = k) ∧ (addBlock (k+1) F).card = F.card + (k+1) ∧
      op (addBlock (k+1) F) = op F := by
  have il : Function.Injective (Finset.image (Sum.inl : α → α ⊕ Fin (k+1))) :=
    image_injective Sum.inl_injective
  have blk : ∀ i : Fin (k+1),
      ((({i}ᶜ : Finset (Fin (k+1))).image Sum.inr : Finset (α ⊕ Fin (k+1)))).card = k := fun i => by
    rw [card_image_of_injective _ Sum.inr_injective]; have := compl_card i; omega
  have cross : ∀ (A : Finset α) (S : Finset (Fin (k+1))),
      (A.image Sum.inl ∩ S.image Sum.inr : Finset (α ⊕ Fin (k+1))).card = 0 := fun A S => by
    rw [card_eq_zero]; ext x; rcases x with x | x <;> simp
  have sizes : ∀ A ∈ addBlock (k+1) F, A.card = k := by
    intro A hA
    rcases mem_union.1 hA with h | h
    · obtain ⟨B, hB, rfl⟩ := mem_image.1 h
      rw [card_image_of_injective _ Sum.inl_injective, hF B hB]
    · obtain ⟨i, -, rfl⟩ := mem_image.1 h
      exact blk i
  refine ⟨sizes, ?_, ?_⟩
  · rw [addBlock, card_union_of_disjoint, card_image_of_injective _ il, card_image_of_injective,
      card_univ, Fintype.card_fin]
    · intro i j h
      have h := image_injective Sum.inr_injective h
      exact singleton_injective (compl_injective h)
    · rw [disjoint_left]
      intro A h1 h2
      obtain ⟨B, hB, rfl⟩ := mem_image.1 h1
      obtain ⟨i, -, e⟩ := mem_image.1 h2
      have a := cross B {i}ᶜ
      rw [e, inter_self, card_image_of_injective _ Sum.inl_injective, hF B hB] at a
      omega
  · unfold op addBlock
    rw [pairs_congr (r := fun A B : Finset (α ⊕ Fin (k+1)) => Odd (A ∩ B).card)
      (r' := fun A B : Finset (α ⊕ Fin (k+1)) => Odd (A ∩ B).card)
      (F' := F.image (Finset.image Sum.inl)) (subset_union_left)
      (fun A hA B hB ne h => ?_) (fun _ _ _ _ _ => Iff.rfl)]
    · exact op_image Sum.inl Sum.inl_injective F
    · rcases mem_union.1 hA with a | a <;> rcases mem_union.1 hB with b | b
      · exact ⟨a, b⟩
      · obtain ⟨A', -, rfl⟩ := mem_image.1 a
        obtain ⟨i, -, rfl⟩ := mem_image.1 b
        rw [cross] at h; exact absurd h (by decide)
      · obtain ⟨B', -, rfl⟩ := mem_image.1 b
        obtain ⟨i, -, rfl⟩ := mem_image.1 a
        rw [inter_comm, cross] at h; exact absurd h (by decide)
      · obtain ⟨i, -, rfl⟩ := mem_image.1 a
        obtain ⟨j, -, rfl⟩ := mem_image.1 b
        have ij : i ≠ j := fun e => ne (by rw [e])
        rw [← image_inter _ _ Sum.inr_injective, card_image_of_injective _ Sum.inr_injective,
          Nat.odd_iff] at h
        have := compl_inter ij
        omega

/-- The same with `n` as large as we like. -/
theorem three_odd_pairs_large (k : ℕ) (hk : k % 4 = 3) (N : ℕ) :
    ∃ n ≥ N, ∃ F : Finset (Finset (Fin n)),
      (∀ A ∈ F, A.card = k) ∧ F.card = n+1 ∧ op F = 3 := by
  induction N with
  | zero =>
    obtain ⟨n, F, h⟩ := three_odd_pairs k hk
    exact ⟨n, Nat.zero_le _, F, h⟩
  | succ N ih =>
    obtain ⟨n, hn, F, a, b, c⟩ := ih
    obtain ⟨a', b', c'⟩ := addBlock_spec (k := k) (by omega) (by omega) F a
    let e := finSumFinEquiv (m := n) (n := k+1)
    refine ⟨n+(k+1), by omega, (addBlock (k+1) F).image (Finset.image e), fun A hA => ?_, ?_, ?_⟩
    · obtain ⟨B, hB, rfl⟩ := mem_image.1 hA
      rw [card_image_of_injective _ e.injective, a' B hB]
    · rw [card_image_of_injective _ (image_injective e.injective), b', b]; omega
    · rw [op_image _ e.injective, c', c]

end OAMD.Oddtown
