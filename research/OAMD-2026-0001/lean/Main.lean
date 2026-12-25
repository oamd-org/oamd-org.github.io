import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OAMD.Gram
noncomputable section
open Finset
variable {n d : ℕ}

def dot (x y : Fin d → ℝ) := ∑ i, x i*y i

theorem expand (x y : Fin d → ℝ) :
    (dot x y)^2 = ∑ i, ∑ j, x i*x j*(y i*y j) := by
  rw [dot,pow_two,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem swap (x : Fin n → Fin d → ℝ) :
    ∑ i, ∑ j, (dot (x i) (x j))^2 =
    ∑ a, ∑ b, (dot (fun i => x i a) (fun i => x i b))^2 := by
  simp_rw [expand]
  have interchange {α β : Type} [Fintype α] [Fintype β] (f : α → α → β → β → ℝ) :
      ∑ i, ∑ j, ∑ a, ∑ b, f i j a b = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
    calc
      _ = ∑ i, ∑ a, ∑ j, ∑ b, f i j a b := sum_congr rfl fun i _ => sum_comm
      _ = ∑ a, ∑ i, ∑ j, ∑ b, f i j a b := sum_comm
      _ = ∑ a, ∑ i, ∑ b, ∑ j, f i j a b :=
        sum_congr rfl fun a _ => sum_congr rfl fun i _ => sum_comm
      _ = _ := sum_congr rfl fun a _ => sum_comm
  rw [interchange (fun i j a b => x i a * x i b * (x j a * x j b))]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem meanBound (f : Fin d → ℝ) :
    (∑ i, f i)^2 ≤ (d:ℝ)*∑ i, (f i)^2 := by
  have hh : 0 ≤ ∑ i, ∑ j, (f i-f j)^2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin,nsmul_eq_mul,← mul_sum,← sum_mul] at hh
  rw [← mul_sum] at hh
  nlinarith only [hh]


theorem welch (x : Fin n → Fin d → ℝ) (hx : ∀ i, dot (x i) (x i) = 1) :
    (n:ℝ)^2 ≤ (d:ℝ)*∑ i, ∑ j, (dot (x i) (x j))^2 := by
  let y := fun a i => x i a
  have tr : ∑ a, dot (y a) (y a) = (n:ℝ) := by
    unfold dot
    rw [sum_comm]
    change ∑ i, dot (x i) (x i) = (n:ℝ)
    simp [hx]
  rw [swap]
  have hh := meanBound (fun a => dot (y a) (y a))
  rw [tr] at hh
  apply hh.trans
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun a _ => single_le_sum (f := fun b => (dot (y a) (y b))^2)
      (fun _ _ => sq_nonneg _) (mem_univ a)) (by positivity)

theorem scale {s t u p : ℝ} (hs : 1/2 ≤ s^2) (ht : 1/2 ≤ t^2)
    (h : u^2 ≤ p) : (u/(s*t))^2 ≤ 4*p := by
  have k : 1/4 ≤ (s*t)^2 := by
    rw [mul_pow]
    nlinarith only [mul_le_mul hs ht (by norm_num) (sq_nonneg _)]
  rw [div_pow,div_le_iff₀ (by linarith only [k] : 0 < (s*t)^2)]
  nlinarith only [h,mul_le_mul_of_nonneg_left k ((sq_nonneg _).trans h)]


theorem gramLoss (hn : 2 ≤ n) (x : Fin n → Fin d → ℝ) (hx : ∀ i, dot (x i) (x i) = 1)
    (p q : Fin n → ℝ) (δ : ℝ) (hp : ∑ i, p i ≤ δ) (hq : ∑ j, q j ≤ δ)
    (cross : ∀ i j, i ≠ j → ∃ u v : ℝ, dot (x i) (x j) = u+v ∧
      u^2 ≤ 8*p i ∧ v^2 ≤ 4*q j) :
    (n:ℝ)*(n-d) ≤ 24*d*(n-1)*δ := by
  have h (i j : Fin n) :
      (dot (x i) (x j))^2 ≤ 16*p i + 8*q j +
      (if i = j then 1-(16*p i + 8*q i) else 0) := by
    by_cases e : i = j
    · subst j
      rw [hx,ite_eq_left rfl]
      linarith
    · obtain ⟨u,v,he,hu,hv⟩ := cross i j e
      rw [he,ite_eq_right e]
      nlinarith only [hu,hv,sq_nonneg (u-v)]
  have row (i : Fin n) : ∑ j, (dot (x i) (x j))^2 ≤
      (n:ℝ)*(16*p i) + 8*(∑ j, q j) + (1-(16*p i + 8*q i)) := by
    refine (sum_le_sum fun j _ => h i j).trans_eq ?_
    rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_sum,sum_ite_eq,ite_eq_left (mem_univ i)]
  have total : ∑ i, ∑ j, (dot (x i) (x j))^2 ≤ (n:ℝ) + 24*(n-1)*δ := by
    apply (sum_le_sum fun i _ => row i).trans
    simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,← mul_sum]
    have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith only [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr h1),
      mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr h1)]
  have w := (welch x hx).trans (mul_le_mul_of_nonneg_left total (Nat.cast_nonneg d))
  nlinarith only [w]


theorem capped (hn : 2 ≤ n) (hd : 0 < d) (δ : ℝ)
    (small : δ < 1/2 → ∃ (x : Fin n → Fin d → ℝ) (s p q : Fin n → ℝ),
      (∀ i, dot (x i) (x i) = 1) ∧ (∀ i, 1/2 ≤ (s i)^2) ∧
      (∑ i, p i) ≤ δ ∧ (∑ j, q j) ≤ δ ∧
      ∀ i j, i ≠ j → ∃ u v : ℝ, dot (x i) (x j) = (u+v)/(s i*s j) ∧
        u^2 ≤ 2*p i ∧ v^2 ≤ q j) :
    min (1/2) ((n:ℝ)*(n-d)/(24*d*(n-1))) ≤ δ := by
  by_cases hδ : δ < 1/2
  · obtain ⟨x,s,p,q,hx,hs,hp,hq,hc⟩ := small hδ
    have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
    apply (min_le_right _ _).trans
    rw [div_le_iff₀' (mul_pos (by positivity) (sub_pos.mpr hn'))]
    apply gramLoss hn x hx p q δ hp hq
    intro i j e
    obtain ⟨u,v,he,hu,hv⟩ := hc i j e
    refine ⟨u/(s i*s j),v/(s i*s j),?_,?_,scale (hs i) (hs j) hv⟩
    · rw [he,add_div]
    · linarith only [scale (hs i) (hs j) hu]
  · exact (min_le_left _ _).trans (le_of_not_gt hδ)


end
end OAMD.Gram
namespace OAMD.Gram
noncomputable section
open Finset
variable {n d : ℕ}

def semipos (b : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) :=
  ∀ x y r t, 0 ≤ r^2*b x x + 2*r*t*b x y + t^2*b y y

theorem diagPos {b : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} (h : semipos b) (x) :
    0 ≤ b x x := by simpa using h x x 1 0

theorem cauchy {b : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} (h : semipos b) (x y) :
    (b x y)^2 ≤ b x x*b y y := by
  rcases (diagPos h y).eq_or_lt with e|p
  · have h' := h x y (2*b x y) (-(b x x+1))
    rw [← e] at h' ⊢
    nlinarith only [h']
  · apply le_of_mul_le_mul_left _ p
    linarith only [h x y (b y y) (-b x y)]

theorem telescope (f : ℕ → ℝ) (k : ℕ) :
    ∑ i : Fin k, (f i.val - f (i.val+1)) = f 0 - f k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    ring

def unitVec (x : Fin d → ℝ) (s : ℝ) := fun i => x i / s
theorem dotUnit (x y : Fin d → ℝ) (s t : ℝ) :
    dot (unitVec x s) (unitVec y t) = dot x y/(s*t) := by
  simp only [dot,unitVec,div_mul_div_comm]
  simp only [div_eq_mul_inv,sum_mul]

variable (a : ℕ → Fin n) (x : ℕ → Fin d → ℝ)
    (B : Fin n → (Fin d → ℝ) → (Fin d → ℝ) → ℝ)

def succMode (i j : Fin n) := j.val ≡ i.val+1 [MOD n]

theorem distinct (step : ∀ t < n, succMode (a t) (a (t+1))) :
    ∀ i j : Fin n, i ≠ j → a (i.val+1) ≠ a (j.val+1) := by
  have ar (k : ℕ) (hk : k ≤ n) : (a k).val ≡ (a 0).val+k [MOD n] := by
    induction k with
    | zero => exact Nat.ModEq.rfl
    | succ k ih =>
      exact (step k hk : (a (k+1)).val ≡ (a k).val+1 [MOD n]).trans
        ((ih (by omega)).add_right 1)
  intro i j ne eq
  have r := ar (i.val+1) i.isLt
  rw [eq] at r
  have e := Nat.ModEq.add_left_cancel' _ (r.symm.trans (ar (j.val+1) j.isLt))
  exact ne (Fin.ext ((Nat.ModEq.add_right_cancel' 1 e).eq_of_lt_of_lt i.isLt j.isLt))


def energy (k : ℕ) := dot (x k) (x k)
def rest (i : Fin n) (u v : Fin d → ℝ) := dot u v - B i u v

theorem trajectory (hn : 2 ≤ n) (hd : 0 < d) (start : energy x 0 = 1)
    (hb : ∀ i, semipos (B i)) (hc : ∀ i, semipos (rest B i))
    (edge : ∀ t ≤ n, ∀ j, ¬ succMode (a t) j →
      2*(energy x (t+1) + B j (x (t+1)) (x (t+1))) ≤
      energy x t + B (a t) (x t) (x t)) :
    min (1/2) ((n:ℝ)*(n-d)/(24*d*(n-1))) ≤ 1 - energy x (n+1) := by
  have upper (i : Fin n) (t : ℕ) : B i (x t) (x t) ≤ energy x t :=
    sub_nonneg.mp (diagPos (hc i) (x t))
  have self (i : Fin n) : ¬ succMode i i := by
    intro e
    have z : i.val + 0 ≡ i.val + 1 [MOD n] := e
    have hh := (Nat.ModEq.add_left_cancel' _ z).eq_of_lt_of_lt (by omega) (by omega)
    omega
  have out (k : ℕ) (h : k ≤ n) :
      2*energy x (k+1) ≤ energy x k + B (a k) (x k) (x k) := by
    linarith only [edge k h (a k) (self _),diagPos (hb (a k)) (x (k+1))]
  have mono (k l : ℕ) (e : k ≤ l) (hl : l ≤ n+1) : energy x l ≤ energy x k := by
    induction l, e using Nat.le_induction with
    | base => exact le_rfl
    | succ l _ ih =>
      have p : l ≤ n := by omega
      exact le_trans (by linarith only [out l p,upper (a l) l]) (ih (by omega))
  have high (k : ℕ) (h : k ≤ n+1) : energy x k ≤ 1 := (mono 0 k (by omega) h).trans_eq start
  apply capped hn hd
  intro loss
  have low (k : ℕ) (h : k ≤ n+1) : 1/2 ≤ energy x k := by
    linarith only [loss,mono k (n+1) h le_rfl]
  have follow (t : ℕ) (ht : t < n) : succMode (a t) (a (t+1)) := by
    by_contra ne
    linarith only [edge t (by omega) (a (t+1)) ne,upper (a t) t,out (t+1) ht,
      high t (by omega),mono (t+2) (n+1) (by omega) le_rfl,loss]
  let s := fun i : Fin n => Real.sqrt (energy x (i.val+1))
  have sq (i : Fin n) : (s i)^2 = energy x (i.val+1) :=
    Real.sq_sqrt (by linarith only [low (i.val+1) (by omega)])
  refine ⟨fun i => unitVec (x (i.val+1)) (s i), s,
    fun i => energy x (i.val+1) - energy x (i.val+1+1),
    fun i => energy x i.val - energy x (i.val+1),?_,?_,?_,?_,?_⟩
  · intro i
    rw [dotUnit,← pow_two,sq]
    exact div_self (by change energy x (i.val+1) ≠ 0; linarith only [low (i.val+1) (by omega)])
  · intro i
    rw [sq]
    exact low _ (by omega)
  · rw [telescope (fun k => energy x (k+1))]
    exact sub_le_sub (high 1 (by omega)) le_rfl
  · rw [telescope (energy x)]
    exact sub_le_sub start.le (mono n (n+1) (by omega) le_rfl)
  intro i j ne
  let k := i.val+1
  let l := j.val+1
  let r := a k
  have miss : ¬ succMode (a j.val) r := by
    intro e
    have h : r.val ≡ (a j.val).val+1 [MOD n] := e
    exact distinct a follow i j ne (Fin.ext ((h.trans
      (Nat.ModEq.symm (follow j.val j.isLt))).eq_of_lt_of_lt r.isLt (a l).isLt))
  refine ⟨rest B r (x k) (x l),B r (x k) (x l),?_,?_,?_⟩
  · rw [dotUnit]
    simp [rest,k,l]
  · apply (cauchy (hc r) _ _).trans
    have h1 : rest B r (x k) (x k) ≤ 2*(energy x k-energy x (k+1)) := by
      change energy x k - B (a k) (x k) (x k) ≤ _
      linarith only [out k i.isLt]
    have h2 : rest B r (x l) (x l) ≤ 1 :=
      (sub_le_self _ (diagPos (hb r) (x l))).trans (high l (by unfold l; omega))
    exact (mul_le_of_le_one_right (diagPos (hc r) (x k)) h2).trans h1
  · apply (cauchy (hb r) _ _).trans
    have h1 : B r (x k) (x k) ≤ 1 := (upper r k).trans (high k (by unfold k; omega))
    apply (mul_le_of_le_one_left (diagPos (hb r) (x l)) h1).trans
    unfold l
    linarith only [edge j.val j.isLt.le r miss,upper (a j.val) j.val]


end
end OAMD.Gram
namespace OAMD.Gram
noncomputable section
open Finset
variable {n d : ℕ}

theorem joint (hn : 2 ≤ n) (y : Fin n → Fin d → ℝ) (hy : ∀ i, dot (y i) (y i) = 1)
    (p q : Fin n → ℝ) (E : ℝ) (he : 0 < E)
    (budget : ∑ i, (p i+2*q i) ≤ 2*(1-E))
    (cross : ∀ i j, i ≠ j → E*(dot (y i) (y j))^2 ≤ 3/2*p i+3*q j) :
    (n:ℝ)*(n-d)*E ≤ 3*d*(n-1)*(1-E) := by
  have h (i j : Fin n) :
      E*(dot (y i) (y j))^2 ≤ 3/2*p i+3*q j +
      (if i = j then E-(3/2*p i+3*q i) else 0) := by
    by_cases e : i = j
    · subst j
      rw [hy,ite_eq_left rfl]
      linarith
    · rw [ite_eq_right e,add_zero]
      exact cross i j e
  have row (i : Fin n) : ∑ j, E*(dot (y i) (y j))^2 ≤
      (n:ℝ)*(3/2*p i) + 3*(∑ j, q j) + (E-(3/2*p i + 3*q i)) := by
    refine (sum_le_sum fun j _ => h i j).trans_eq ?_
    rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_sum,sum_ite_eq,ite_eq_left (mem_univ i)]
  have total : ∑ i, ∑ j, E*(dot (y i) (y j))^2 ≤ (n:ℝ)*E+3*(n-1)*(1-E) := by
    apply (sum_le_sum fun i _ => row i).trans
    simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,← mul_sum] at budget ⊢
    have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith only [mul_le_mul_of_nonneg_left budget (sub_nonneg.mpr h1)]
  simp_rw [← mul_sum] at total
  have w := mul_le_mul_of_nonneg_left (welch y hy) he.le
  nlinarith only [w,mul_le_mul_of_nonneg_left total (Nat.cast_nonneg d)]

theorem weightedPair {E s t p q u v : ℝ} (he : 0 < E) (hs : E ≤ s^2) (ht : E ≤ t^2)
    (hu : u^2 ≤ p*t^2) (hv : v^2 ≤ q*s^2) :
    E*((u+v)/(s*t))^2 ≤ 3/2*p + 3*q := by
  have sp := he.trans_le hs
  have tp := he.trans_le ht
  have hp := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hu) tp
  have hq := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hv) sp
  rw [div_pow,← mul_div_assoc,mul_pow,div_le_iff₀ (mul_pos sp tp)]
  have h : (u+v)^2 ≤ 3/2*(p*t^2)+3*(q*s^2) := by
    nlinarith only [hu,hv,sq_nonneg (u-2*v)]
  apply (mul_le_mul_of_nonneg_left h he.le).trans
  nlinarith only [mul_le_mul_of_nonneg_right hs (mul_nonneg hp tp.le),
    mul_le_mul_of_nonneg_right ht (mul_nonneg hq sp.le)]


variable (a : ℕ → Fin n) (x : ℕ → Fin d → ℝ)
    (B : Fin n → (Fin d → ℝ) → (Fin d → ℝ) → ℝ)

theorem improved (lt : d < n) (hn : 2 ≤ n) (hd : 0 < d) (start : energy x 0 = 1)
    (hb : ∀ i, semipos (B i)) (hc : ∀ i, semipos (rest B i))
    (edge : ∀ t ≤ n, ∀ j, ¬ succMode (a t) j →
      2*(energy x (t+1) + B j (x (t+1)) (x (t+1))) ≤
      energy x t + B (a t) (x t) (x t)) :
    min (1/2) ((n:ℝ)*(n-d)/(3*d*(n-1)+n*(n-d))) ≤ 1 - energy x (n+1) := by
  have upper (i : Fin n) (t : ℕ) : B i (x t) (x t) ≤ energy x t :=
    sub_nonneg.mp (diagPos (hc i) (x t))
  have self (i : Fin n) : ¬ succMode i i := by
    intro e
    have z : i.val + 0 ≡ i.val + 1 [MOD n] := e
    have hh := (Nat.ModEq.add_left_cancel' _ z).eq_of_lt_of_lt (by omega) (by omega)
    omega
  have out (k : ℕ) (h : k ≤ n) :
      2*energy x (k+1) ≤ energy x k + B (a k) (x k) (x k) := by
    linarith only [edge k h (a k) (self _),diagPos (hb (a k)) (x (k+1))]
  have mono (k l : ℕ) (e : k ≤ l) (hl : l ≤ n+1) : energy x l ≤ energy x k := by
    induction l, e using Nat.le_induction with
    | base => exact le_rfl
    | succ l _ ih =>
      have p : l ≤ n := by omega
      exact le_trans (by linarith only [out l p,upper (a l) l]) (ih (by omega))
  have high (k : ℕ) (h : k ≤ n+1) : energy x k ≤ 1 := (mono 0 k (by omega) h).trans_eq start
  by_cases loss : 1-energy x (n+1) < 1/2
  swap
  · exact (min_le_left _ _).trans (le_of_not_gt loss)
  have low (k : ℕ) (h : k ≤ n+1) : 1/2 ≤ energy x k := by
    linarith only [loss,mono k (n+1) h le_rfl]
  have follow (t : ℕ) (ht : t < n) : succMode (a t) (a (t+1)) := by
    by_contra ne
    linarith only [edge t (by omega) (a (t+1)) ne,upper (a t) t,out (t+1) ht,
      high t (by omega),mono (t+2) (n+1) (by omega) le_rfl,loss]
  let s := fun i : Fin n => Real.sqrt (energy x (i.val+1))
  have sq (i : Fin n) : (s i)^2 = energy x (i.val+1) :=
    Real.sq_sqrt (by linarith only [low (i.val+1) (by omega)])
  let y := fun i : Fin n => unitVec (x (i.val+1)) (s i)
  let E := energy x (n+1)
  let H := fun k => rest B (a k) (x k) (x k)
  let p := fun i : Fin n => H (i.val+1)
  let q := fun i : Fin n => energy x i.val-energy x (i.val+1)-H i.val/2
  have hy (i : Fin n) : dot (y i) (y i) = 1 := by
    unfold y
    rw [dotUnit,← pow_two,sq]
    exact div_self (by change energy x (i.val+1) ≠ 0; linarith only [low (i.val+1) (by omega)])
  have he : 0 < E := by unfold E; linarith only [loss]
  have budget : ∑ i, (p i+2*q i) ≤ 2*(1-E) := by
    let f := fun t => 2*energy x t-H t
    have eq (i : Fin n) : p i + 2*q i = f i.val-f (i.val+1) := by unfold p q f; ring
    simp_rw [eq]
    rw [telescope]
    have endb : H n ≤ 2*(energy x n - E) := by
      change energy x n - B (a n) (x n) (x n) ≤ 2*(energy x n-energy x (n+1))
      linarith only [out n le_rfl]
    have h0 : 0 ≤ H 0 := diagPos (hc _) _
    unfold f
    linarith only [h0,start,endb]
  apply (min_le_right _ _).trans
  have lt' : (d:ℝ) < n := by exact_mod_cast lt
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have pos : 0 < 3*(d:ℝ)*(n-1)+n*(n-d) :=
    add_pos (mul_pos (by positivity) (sub_pos.mpr hn')) (mul_pos (by positivity) (sub_pos.mpr lt'))
  rw [div_le_iff₀ pos]
  suffices w : (n:ℝ)*(n-d)*E ≤ 3*d*(n-1)*(1-E) by
    unfold E at w
    nlinarith only [w]
  apply joint hn y hy p q E he budget
  intro i j ne
  let k := i.val+1
  let l := j.val+1
  let r := a k
  have miss : ¬ succMode (a j.val) r := by
    intro e
    have h : r.val ≡ (a j.val).val+1 [MOD n] := e
    exact distinct a follow i j ne (Fin.ext ((h.trans
      (Nat.ModEq.symm (follow j.val j.isLt))).eq_of_lt_of_lt r.isLt (a l).isLt))
  unfold y
  rw [dotUnit]
  change E * (dot (x k) (x l)/(s i*s j))^2 ≤ _
  have split : dot (x k) (x l) = rest B r (x k) (x l) + B r (x k) (x l) := by
    simp [rest]
  rw [split]
  have sl (z : Fin n) : E ≤ (s z)^2 := by rw [sq]; exact mono _ _ (by omega) le_rfl
  apply weightedPair he (sl i) (sl j)
  · apply (cauchy (hc r) _ _).trans
    rw [sq]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (diagPos (hb r) (x l))) (diagPos (hc r) (x k))
  · apply (cauchy (hb r) _ _).trans
    have h2 : B r (x l) (x l) ≤ q j := by
      change B r (x (j.val+1)) (x (j.val+1)) ≤ energy x j.val-energy x (j.val+1) -
        (energy x j.val-B (a j.val) (x j.val) (x j.val))/2
      linarith only [edge j.val j.isLt.le r miss]
    rw [sq,mul_comm (q j)]
    exact mul_le_mul (upper r k) h2 (diagPos (hb r) (x l)) (he.le.trans (mono k _ (by unfold k; omega) le_rfl))


end
end OAMD.Gram
namespace OAMD.Gram
noncomputable section
open Finset
variable {d n : ℕ}

def basisRow (a b : ℝ) (i : Fin d) (k : Fin d) := (if k=i then a else 0)+b

theorem rowSum (a b : ℝ) (i : Fin d) :
    ∑ k, basisRow a b i k = a+d*b := by simp [basisRow,sum_add_distrib]

theorem rowDot (a b : ℝ) (i j : Fin d) :
    dot (basisRow a b i) (basisRow a b j) =
      (if i=j then a^2 else 0)+2*a*b+d*b^2 := by
  have e (k : Fin d) : basisRow a b i k * basisRow a b j k =
      (if k = i then a * basisRow a b j k else 0) + b * basisRow a b j k := by
    by_cases h : k=i <;> simp [basisRow,h,add_mul]
  unfold dot
  simp_rw [e]
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _),← mul_sum,rowSum]
  unfold basisRow
  split <;> ring

theorem simplex (hd : 0 < d) :
    ∃ v : Fin (d+1) → Fin d → ℝ, ∀ i j,
      dot (v i) (v j) = if i=j then 1 else -1/(d:ℝ) := by
  let r := Real.sqrt (1/(d:ℝ))
  let a := Real.sqrt (1+1/(d:ℝ))
  let b := (r-a)/d
  have dp : (0:ℝ) < d := by positivity
  have hr : r^2 = 1/(d:ℝ) := Real.sq_sqrt (by positivity)
  have ha : a^2 = 1+1/(d:ℝ) := Real.sq_sqrt (by positivity)
  have eq : a+d*b = r := by unfold b; field_simp; ring
  have aux : 2*a*b+d*b^2 = -1/(d:ℝ) := by
    apply mul_left_cancel₀ dp.ne'
    rw [mul_div_cancel₀ _ dp.ne']
    nlinarith only [ha,hr,congrArg (fun z : ℝ => z^2) eq]
  let v : Fin (d+1) → Fin d → ℝ := Fin.cases (fun _ => -r) (basisRow a b)
  have h0 (i : Fin d) : dot (v 0) (v i.succ) = -1/(d:ℝ) := by
    change (∑ k, -r*basisRow a b i k) = _
    rw [← mul_sum,rowSum,eq]
    rw [neg_mul,← pow_two,hr,neg_div]
  refine ⟨v,?_⟩
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · rw [ite_eq_left rfl]
    change (∑ _ : Fin d, -r * -r) = 1
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,neg_mul_neg,← pow_two,hr,
      mul_div_cancel₀ _ dp.ne']
  · rename_i j
    rw [h0,ite_eq_right (Ne.symm (Fin.succ_ne_zero j))]
  · rw [show ∀ x y : Fin d → ℝ, dot x y = dot y x from fun x y =>
      sum_congr rfl fun _ _ => mul_comm _ _]
    simp [h0]
  · rename_i i j
    change dot (basisRow a b i) (basisRow a b j) = _
    rw [rowDot,add_assoc,aux]
    by_cases h : i=j
    · simp [h,ha]; ring
    · simp [h]


def scalar (c : ℝ) (v : Fin d → ℝ) := fun i => c*v i
def P (u x : Fin d → ℝ) := dot x x+(dot u x)^2
def step (u v : Fin d → ℝ) (c : ℝ) (x : Fin d → ℝ) := scalar (c*dot u x) v

theorem dotR (x y : Fin d → ℝ) (c : ℝ) : dot x (scalar c y) = c*dot x y := by
  unfold dot scalar
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem projection {u : Fin d → ℝ} (hu : dot u u = 1) (x : Fin d → ℝ) :
    dot x x ≤ P u x ∧ P u x ≤ 2*dot x x := by
  have h : 0 ≤ ∑ i, (x i-dot u x*u i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have eq (i : Fin d) : (x i-dot u x*u i)^2 =
      x i*x i-2*dot u x*(u i*x i)+(dot u x)^2*(u i*u i) := by ring
  simp_rw [eq,sum_add_distrib,sum_sub_distrib,← mul_sum] at h
  change 0 ≤ dot x x-2*dot u x*dot u x+(dot u x)^2*dot u u at h
  rw [hu] at h
  unfold P
  constructor <;> nlinarith only [sq_nonneg (dot u x),h]

theorem rankOne {u v w : Fin d → ℝ} {c m : ℝ}
    (hu : dot u u = 1) (hv : dot v v = 1)
    (hc : c^2*(1+m)=1) (hw : (dot w v)^2 ≤ m) (x : Fin d → ℝ) :
    2 * P w (step u v c x) ≤ P u x ∧
    dot (step u v c x) (step u v c x) ≤ c^2 * dot x x ∧ step u v c u = scalar c v := by
  have proj := (projection hu x).2
  unfold P at proj ⊢
  have hs : dot (step u v c x) (step u v c x) = c^2*(dot u x)^2 := by
    unfold step
    rw [dotR,show dot (scalar (c*dot u x) v) v = dot v (scalar (c*dot u x) v) from
      sum_congr rfl fun _ _ => mul_comm _ _,dotR,hv]
    ring
  rw [hs,step,dotR,mul_pow,mul_pow]
  refine ⟨?_,mul_le_mul_of_nonneg_left (by linarith only [proj]) (sq_nonneg _),?_⟩
  · have h := mul_le_mul_of_nonneg_left hw (mul_nonneg (sq_nonneg c) (sq_nonneg (dot u x)))
    linarith only [h,proj,congrArg (fun a : ℝ => a*(dot u x)^2) hc]
  · simp [step,hu]


theorem frame (hd : 0 < d) :
    ∃ (v : Fin (d+1) → Fin d → ℝ) (c : ℝ), 0 < c ∧
      c^2 = (d:ℝ)^2/(d^2+1) ∧
      (∀ i, dot (v i) (v i) = 1) ∧
      (∀ i x, dot x x ≤ P (v i) x ∧ P (v i) x ≤ 2*dot x x) ∧
      ∀ i k j, j ≠ k → ∀ x,
        2*P (v j) (step (v i) (v k) c x) ≤ P (v i) x ∧
        dot (step (v i) (v k) c x) (step (v i) (v k) c x) ≤ c^2*dot x x ∧
        step (v i) (v k) c (v i) = scalar c (v k) := by
  obtain ⟨v,hv⟩ := simplex hd
  let c := Real.sqrt ((d:ℝ)^2/(d^2+1))
  have hc : c^2 = (d:ℝ)^2/(d^2+1) := Real.sq_sqrt (by positivity)
  have one (i) : dot (v i) (v i) = 1 := by simp [hv]
  refine ⟨v,c,by unfold c; positivity,hc,one,fun i => projection (one i),?_⟩
  intro i k j ne x
  apply rankOne (m := (-1/(d:ℝ))^2) (one i) (one k) _ _ x
  · rw [hc]
    field_simp
  · rw [hv,ite_eq_right ne]


end
end OAMD.Gram
namespace OAMD.Gram
noncomputable section
open Finset
variable {d n : ℕ}
abbrev Vec (d : ℕ) := Fin d → ℝ

def linear (F : Vec d → Vec d) :=
  ∀ (x y : Vec d) (r : ℝ) k, F (fun i => r*x i + y i) k = r * F x k + F y k

def form (b : Vec d → Vec d → ℝ) :=
  (∀ x y, b x y = b y x) ∧
  (∀ x y z r, b (fun i => r*x i + y i) z = r*b x z + b y z)

def feasible (F : Fin n → Vec d → Vec d) (B : Fin n → Vec d → Vec d → ℝ) :=
  (∀ i, linear (F i)) ∧ (∀ i, form (B i)) ∧ (∀ i, semipos (B i)) ∧
  (∀ i, semipos (rest B i)) ∧
  ∀ i j, ¬ succMode i j → ∀ x,
     2*(dot (F i x) (F i x) + B j (F i x) (F i x)) ≤ dot x x + B i x x

def rates (n d : ℕ) : Set ℝ := { r | 0 ≤ r ∧
  ∃ (F : Fin n → Vec d → Vec d) (B : Fin n → Vec d → Vec d → ℝ),
    feasible F B ∧ ∀ k : ℕ, ∃ (a : ℕ → Fin n) (x : ℕ → Vec d),
      energy x 0 = 1 ∧ (∀ t, x (t+1) = F (a t) (x t)) ∧ r^k ≤ energy x k }

def nextMode (i : Fin n) : Fin n := ⟨(i.val+1)%n, Nat.mod_lt _ (by have := i.isLt; omega)⟩

theorem nextMode_ok (i : Fin n) : succMode i (nextMode i) := by
  unfold succMode Nat.ModEq nextMode
  simp

theorem dotMix (u x y : Vec d) (r t : ℝ) :
    dot u (fun i => r*x i+t*y i) = r*dot u x+t*dot u y := by
  unfold dot
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem dotSelf (x y : Vec d) (r t : ℝ) :
    dot (fun i => r*x i+t*y i) (fun i => r*x i+t*y i) =
      r^2*dot x x+2*r*t*dot x y+t^2*dot y y := by
  unfold dot
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

def unitForm (u x y : Vec d) := dot u x * dot u y

theorem unitGood (v : Fin n → Vec d) (hv : ∀ i, dot (v i) (v i) = 1) (i : Fin n) :
    form (unitForm (v i)) ∧ semipos (unitForm (v i)) ∧
    semipos (rest (fun j => unitForm (v j)) i) := by
  refine ⟨⟨fun x y => mul_comm _ _,?_⟩,?_,?_⟩
  · intro x y z r
    have e := dotMix (v i) x y r 1
    simp only [one_mul] at e
    unfold unitForm
    rw [e]
    ring
  · intro x y r t
    unfold unitForm
    nlinarith only [sq_nonneg (r*dot (v i) x + t*dot (v i) y)]
  · intro x y r t
    have h := (projection (hv i) (fun j => r*x j+t*y j)).2
    unfold P at h
    rw [dotSelf,dotMix] at h
    unfold rest unitForm
    nlinarith only [h]

theorem linearStep (u v : Vec d) (c : ℝ) : linear (step u v c) := by
  intro x y r i
  have h := dotMix u x y r 1
  simp only [one_mul] at h
  simp only [step,scalar,h]
  ring


theorem lowerRate (hd : 0 < d) : (d:ℝ)^2/(d^2+1) ∈ rates (d+1) d := by
  obtain ⟨v,c,_,hc,hv,_,hedge⟩ := frame hd
  let F := fun i => step (v i) (v (nextMode i)) c
  let B := fun j => unitForm (v j)
  have good : feasible F B := by
    refine ⟨fun _ => linearStep _ _ _,fun i => (unitGood v hv i).1,
      fun i => (unitGood v hv i).2.1,fun i => (unitGood v hv i).2.2,?_⟩
    intro i j ne x
    have neq : j ≠ nextMode i := by
      rintro rfl
      exact ne (nextMode_ok _)
    have h := (hedge i (nextMode i) j neq x).1
    simp only [P,pow_two] at h
    exact h
  refine ⟨by positivity,F,B,good,?_⟩
  intro k
  let a := fun t : ℕ => (⟨t%(d+1),Nat.mod_lt _ (by omega)⟩ : Fin (d+1))
  have follow (t) : a (t+1) = nextMode (a t) := by
    apply Fin.ext
    exact (Nat.mod_add_mod _ _ _).symm
  let x := fun t : ℕ => scalar (c^t) (v (a t))
  have en (t : ℕ) : energy x t = (c^2)^t := by
    change dot (scalar (c^t) (v (a t))) (scalar (c^t) (v (a t))) = _
    rw [dotR,show dot (scalar (c^t) (v (a t))) (v (a t)) =
       dot (v (a t)) (scalar (c^t) (v (a t))) from sum_congr rfl fun _ _ => mul_comm _ _,
       dotR,hv,mul_one,← pow_two,← pow_mul,← pow_mul,mul_comm t]
  refine ⟨a,x,by rw [en,pow_zero],?_,by rw [en,hc]⟩
  intro t
  change scalar (c^(t+1)) (v (a (t+1))) = step (v (a t)) (v (nextMode (a t))) c
    (scalar (c^t) (v (a t)))
  rw [follow,step,dotR,hv,mul_one,pow_succ']


def fractionLoss (d : ℕ) := ((d:ℝ)+1)/((d+2)*(3*(d:ℝ)^2+(d+1)))

theorem upperRate (hd : 0 < d) {r : ℝ} (hr : r ∈ rates (d+1) d) :
    r ≤ 1-fractionLoss d := by
  obtain ⟨hr,F,B,good,support⟩ := hr
  obtain ⟨a,x,h0,hf,he⟩ := support (d+1+1)
  have q := improved a x B (Nat.lt_succ_self d) (by omega) hd h0 good.2.2.1 good.2.2.2.1
    (by
      intro t _ j h
      unfold energy
      rw [hf]
      exact good.2.2.2.2 (a t) j h (x t))
  have dp : (1:ℝ) ≤ d := by exact_mod_cast hd
  have den : (0:ℝ) < 3*(d:ℝ)^2 + (d+1) := by positivity
  have half : ((d:ℝ)+1)/(3*d^2+(d+1)) ≤ 1/2 := by
    rw [div_le_iff₀ den]
    nlinarith only [dp,sq_nonneg ((d:ℝ)-1)]
  push_cast at q
  rw [add_sub_cancel_right,show (d:ℝ)+1-d = 1 by ring,mul_one,
    show 3*(d:ℝ)*d = 3*d^2 by ring,min_eq_right half] at q
  have bern := one_add_mul_sub_le_pow (show -1 ≤ r by linarith only [hr]) (d+1+1)
  push_cast at bern
  rw [le_sub_comm,fractionLoss,div_le_iff₀ (mul_pos (by positivity) den)]
  have bound : ((d:ℝ)+1)/(3*d^2+(d+1)) ≤ (1-r)*(d+2) := by
    linarith only [q,he,bern]
  rw [div_le_iff₀ den] at bound
  rwa [← mul_assoc]

theorem gap (hd : 0 < d) :
    fractionLoss d ≤ 1-sSup (rates (d+1) d) ∧
    1-sSup (rates (d+1) d) ≤ 1/((d:ℝ)^2+1) := by
  have lo := lowerRate hd
  have upper : ∀ r ∈ rates (d+1) d, r ≤ 1-fractionLoss d := fun _ => upperRate hd
  constructor
  · rw [le_sub_comm]
    exact csSup_le ⟨_,lo⟩ upper
  · have h := le_csSup (show BddAbove (rates (d+1) d) from ⟨_,upper⟩) lo
    have e : 1-((d:ℝ)^2/(d^2+1)) = 1/((d:ℝ)^2+1) := by
      field_simp
      ring
    linarith only [h,e]


end
end OAMD.Gram

namespace OAMD.Gram
noncomputable section
open Finset
variable {d n : ℕ}

theorem dependence (x : Fin n → Fin d → ℝ) (lt : d < n) :
    ∃ g : Fin n → ℝ, ∑ i, g i • x i = 0 ∧ ∃ i, g i ≠ 0 := by
  classical
  apply Fintype.not_linearIndependent_iff.mp
  intro ind
  let b := Pi.basisFun ℝ (Fin d)
  have sp : Set.range x ⊆ (Submodule.span ℝ (Set.range b) : Set (Fin d → ℝ)) := by
    rw [b.span_eq]
    exact fun _ _ => Submodule.mem_top
  obtain ⟨s,hs⟩ := exists_finite_card_le_of_finite_of_linearIndependent_of_span
    (Set.finite_range b) ind.linearIndepOn_id sp
  rw [Set.Finite.toFinset_range, Set.Finite.toFinset_range,
      card_image_of_injective _ ind.injective, card_image_of_injective _ b.injective,
      card_univ,card_univ,Fintype.card_fin,Fintype.card_fin] at hs
  exact lt.not_ge hs

theorem witnessRow (g v : Fin n → ℝ) (z : ∑ j, g j*v j = 0)
    (i : Fin n) (b Q : ℝ) (hb : 0 < b) (diag : v i = b)
    (bound : ∑ j ∈ univ.erase i, (v j)^2 ≤ b*Q) :
    (g i)^2*b ≤ (∑ j ∈ univ.erase i, (g j)^2)*Q := by
  have h := sum_mul_sq_le_sq_mul_sq (univ.erase i) g v
  have hv := sum_erase_add _ (fun j => g j*v j) (mem_univ i)
  rw [z,diag] at hv
  rw [show ∑ j ∈ univ.erase i, g j*v j = -(g i*b) by linarith only [hv], neg_sq] at h
  apply le_of_mul_le_mul_right _ hb
  calc
    _ = (g i*b)^2 := by ring
    _ ≤ _ := h
    _ ≤ _ := mul_le_mul_of_nonneg_left bound (sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by ring

theorem kernelBound (g p q : Fin n → ℝ) (E : ℝ) (hn : 2 ≤ n)
    (nz : ∃ i, g i ≠ 0) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (budget : ∑ i, (p i+2*q i) ≤ 2*(1-E))
    (row : ∀ i, (g i)^2 * (E - p i/2) ≤
      (∑ j ∈ univ.erase i, (g j)^2) * (∑ j ∈ univ.erase i, q j)) :
    1 ≤ (n:ℝ)*(1-E) := by
  let G := ∑ j, (g j)^2
  let Q := ∑ j, q j
  let P := ∑ j, p j
  obtain ⟨k,hk⟩ := nz
  have gm (i : Fin n) : (g i)^2 ≤ G :=
    single_le_sum (f := fun j => (g j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have gp : 0 < G := (sq_pos_of_ne_zero hk).trans_le (gm k)
  have h (i : Fin n) : (g i)^2 * E ≤ G * (p i/2+(Q-q i)) := by
    have gi := sum_erase_add univ (fun j => (g j)^2) (mem_univ i)
    have qi := sum_erase_add univ q (mem_univ i)
    have ge : (∑ j ∈ univ.erase i, (g j)^2) ≤ G := by
      unfold G
      linarith only [gi,sq_nonneg (g i)]
    have qe : (∑ j ∈ univ.erase i, q j) = Q-q i := by unfold Q; linarith only [qi]
    have qr := (row i).trans (mul_le_mul_of_nonneg_right ge
      (sum_nonneg fun j _ => hq j))
    rw [qe] at qr
    nlinarith only [qr,mul_le_mul_of_nonneg_right (gm i) (hp i)]
  have total := sum_le_sum (s := univ) (fun i _ => h i)
  rw [← sum_mul,← mul_sum,sum_add_distrib,show (∑ i, p i/2) = P/2 by simp only [div_eq_mul_inv,← sum_mul,P],sum_sub_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  change G*E ≤ G*(P/2+(n*Q-Q)) at total
  have ub := le_of_mul_le_mul_left total gp
  rw [sum_add_distrib,← mul_sum] at budget
  change P+2*Q ≤ 2*(1-E) at budget
  have ne : (2:ℝ) ≤ n := by exact_mod_cast hn
  have pp : 0 ≤ P := sum_nonneg fun i _ => hp i
  nlinarith only [ub,mul_nonneg (sub_nonneg.mpr ne) pp,
    mul_le_mul_of_nonneg_left budget (show 0 ≤ (n:ℝ)-1 by linarith only [ne])]

end
end OAMD.Gram
namespace OAMD.Gram
noncomputable section
open Finset
variable {n d : ℕ}

theorem evaluateDep (b : Vec d → Vec d → ℝ) (bf : form b) (x : Fin n → Vec d)
    (g : Fin n → ℝ) (sum : ∑ i, g i • x i = 0) (y : Vec d) :
    ∑ i, g i * b (x i) y = 0 := by
  have z : b 0 y = 0 := by
    have e := bf.2 0 0 y 1
    simp at e
    change b 0 y = b 0 y + b 0 y at e
    linarith only [e]
  have h (s : Finset (Fin n)) : b (∑ i ∈ s, g i • x i) y = ∑ i ∈ s, g i * b (x i) y := by
    induction s using Finset.induction_on with
    | empty => simpa using z
    | @insert a s ha ih =>
      rw [sum_insert ha,sum_insert ha,← ih]
      exact bf.2 (x a) _ y (g a)
  rw [← h,sum,z]


variable (a : ℕ → Fin n) (x : ℕ → Fin d → ℝ)
    (B : Fin n → (Fin d → ℝ) → (Fin d → ℝ) → ℝ)

theorem kernelBlock (sym : ∀ i, form (B i)) (lt : d < n) (hn : 2 ≤ n) (start : energy x 0 = 1)
    (hb : ∀ i, semipos (B i)) (hc : ∀ i, semipos (rest B i))
    (edge : ∀ t ≤ n, ∀ j, ¬ succMode (a t) j →
      2*(energy x (t+1) + B j (x (t+1)) (x (t+1))) ≤
      energy x t + B (a t) (x t) (x t)) :
    1 ≤ (n:ℝ)*(1 - energy x (n+1)) := by
  have upper (i : Fin n) (t : ℕ) : B i (x t) (x t) ≤ energy x t :=
    sub_nonneg.mp (diagPos (hc i) (x t))
  have self (i : Fin n) : ¬ succMode i i := by
    intro e
    have z : i.val + 0 ≡ i.val + 1 [MOD n] := e
    have hh := (Nat.ModEq.add_left_cancel' _ z).eq_of_lt_of_lt (by omega) (by omega)
    omega
  have out (k : ℕ) (h : k ≤ n) :
      2*energy x (k+1) ≤ energy x k + B (a k) (x k) (x k) := by
    linarith only [edge k h (a k) (self _),diagPos (hb (a k)) (x (k+1))]
  have mono (k l : ℕ) (e : k ≤ l) (hl : l ≤ n+1) : energy x l ≤ energy x k := by
    induction l, e using Nat.le_induction with
    | base => exact le_rfl
    | succ l _ ih =>
      have p : l ≤ n := by omega
      exact le_trans (by linarith only [out l p,upper (a l) l]) (ih (by omega))
  have high (k : ℕ) (h : k ≤ n+1) : energy x k ≤ 1 := (mono 0 k (by omega) h).trans_eq start
  by_cases loss : 1-energy x (n+1) < 1/2
  swap
  · have nn : (2:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith only [nn,le_of_not_gt loss,mul_nonneg (sub_nonneg.mpr nn) (sub_nonneg.mpr (le_of_not_gt loss))]
  have follow (t : ℕ) (ht : t < n) : succMode (a t) (a (t+1)) := by
    by_contra ne
    linarith only [edge t (by omega) (a (t+1)) ne,upper (a t) t,out (t+1) ht,
      high t (by omega),mono (t+2) (n+1) (by omega) le_rfl,loss]
  let E := energy x (n+1)
  let H := fun k => rest B (a k) (x k) (x k)
  let p := fun i : Fin n => H (i.val+1)
  let q := fun i : Fin n => energy x i.val-energy x (i.val+1)-H i.val/2
  have budget : ∑ i, (p i+2*q i) ≤ 2*(1-E) := by
    let f := fun t => 2*energy x t-H t
    have eq (i : Fin n) : p i + 2*q i = f i.val-f (i.val+1) := by unfold p q f; ring
    simp_rw [eq]
    rw [telescope]
    have endb : H n ≤ 2*(energy x n - E) := by
      change energy x n - B (a n) (x n) (x n) ≤ 2*(energy x n-energy x (n+1))
      linarith only [out n le_rfl]
    have h0 : 0 ≤ H 0 := diagPos (hc _) _
    unfold f
    linarith only [h0,start,endb]
  let X := fun i : Fin n => x (i.val+1)
  obtain ⟨g,gs,gn⟩ := dependence X lt
  have off (i j : Fin n) (ne : i ≠ j) : B (a (i.val+1)) (X j) (X j) ≤ q j := by
    let r := a (i.val+1)
    have miss : ¬ succMode (a j.val) r := by
      intro e
      have h : r.val ≡ (a j.val).val+1 [MOD n] := e
      exact distinct a follow i j ne (Fin.ext ((h.trans
        (Nat.ModEq.symm (follow j.val j.isLt))).eq_of_lt_of_lt r.isLt (a (j.val+1)).isLt))
    change B r (x (j.val+1)) (x (j.val+1)) ≤ energy x j.val-energy x (j.val+1) -
      (energy x j.val-B (a j.val) (x j.val) (x j.val))/2
    linarith only [edge j.val j.isLt.le r miss]
  have qp (j : Fin n) : 0 ≤ q j := by
    change 0 ≤ energy x j.val-energy x (j.val+1) -
      (energy x j.val-B (a j.val) (x j.val) (x j.val))/2
    linarith only [out j.val j.isLt.le]
  apply kernelBound g p q E hn gn (fun i => diagPos (hc _) _) qp budget
  intro i
  let r := a (i.val+1)
  let b := B r (X i) (X i)
  have lo : E - p i/2 ≤ b := by
    change E - (energy x (i.val+1)-b)/2 ≤ b
    have hh : 2*energy x (i.val+2) ≤ energy x (i.val+1)+b := out _ i.isLt
    unfold E
    linarith only [hh,mono (i.val+2) (n+1) (by omega) le_rfl]
  have bp : 0 < b := by
    have hh : 2*energy x (i.val+2) ≤ energy x (i.val+1)+b := out _ i.isLt
    linarith only [hh,high (i.val+1) (by omega),mono (i.val+2) (n+1) (by omega) le_rfl,loss]
  apply (mul_le_mul_of_nonneg_left lo (sq_nonneg (g i))).trans
  apply witnessRow g (fun j => B r (X j) (X i)) (evaluateDep _ (sym r) X g gs (X i)) i b _ bp rfl
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  apply (cauchy (hb r) _ _).trans
  rw [mul_comm (B r (X j) (X j))]
  exact mul_le_mul_of_nonneg_left (off i j (Ne.symm (mem_erase.mp hj).1)) bp.le

end
end OAMD.Gram
namespace OAMD.Gram
noncomputable section
open Finset
variable {d n : ℕ}

theorem uniformLoss (lt : d < n) (hn : 2 ≤ n) {r : ℝ} (hr : r ∈ rates n d) :
    1 / ((n:ℝ)*(n+1)) ≤ 1-r := by
  obtain ⟨hr,F,B,good,support⟩ := hr
  obtain ⟨a,x,h0,hf,he⟩ := support (n+1)
  have q := kernelBlock a x B good.2.1 lt hn h0 good.2.2.1 good.2.2.2.1
    (by
      intro t _ j h
      unfold energy
      rw [hf]
      exact good.2.2.2.2 (a t) j h (x t))
  have bern := one_add_mul_sub_le_pow (show -1 ≤ r by linarith only [hr]) (n+1)
  push_cast at bern
  have nn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)*(n+1))]
  nlinarith only [q,mul_le_mul_of_nonneg_left (bern.trans he) nn.le]

theorem sharpOrder (hd : 0 < d) :
    1 / (((d:ℝ)+1)*(d+2)) ≤ 1-sSup (rates (d+1) d) ∧
    1-sSup (rates (d+1) d) ≤ 1/((d:ℝ)^2+1) := by
  refine ⟨?_,(gap hd).2⟩
  rw [le_sub_comm]
  refine csSup_le ⟨_,lowerRate hd⟩ fun r h => ?_
  have u := uniformLoss (Nat.lt_succ_self d) (by omega) h
  push_cast at u
  rw [show (d:ℝ)+1+1 = d+2 by ring] at u
  exact le_sub_comm.mp u


end
end OAMD.Gram

namespace OAMD.Gram
noncomputable section
open Finset
variable {n : ℕ}

theorem meanStep {a m y : ℝ} (ha : 0 < a) (hm : 0 ≤ m)
    (h : (n:ℝ)*a + y ≤ (n+1)*m) : y*a^n ≤ m^(n+1) := by
  have t := one_add_mul_sub_le_pow (show -1 ≤ m/a by
    exact le_trans (by norm_num : (-1:ℝ) ≤ 0) (div_nonneg hm ha.le)) (n+1)
  push_cast at t
  rw [div_pow,le_div_iff₀ (by positivity : 0 < a^(n+1))] at t
  apply le_trans _ t
  rw [pow_succ, mul_comm (a^n),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  field_simp
  linarith only [h]

theorem finiteMean {ι : Type} (f : ι → ℝ) (pos : ∀ i, 0 < f i)
    (s : Finset ι) (m : ℝ) (hm : 0 ≤ m) (h : ∑ i ∈ s, f i ≤ s.card*m) :
    ∏ i ∈ s, f i ≤ m^s.card := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one] at h
    rw [prod_insert hi,card_insert_of_notMem hi]
    rcases s.eq_empty_or_nonempty with eq | ne
    · subst s
      simpa using h
    have hc : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr ne
    let a := (∑ j ∈ s, f j) / s.card
    have ha : 0 < a := div_pos (sum_pos (fun j _ => pos j) ne) hc
    have e : s.card*a = ∑ j ∈ s, f j := mul_div_cancel₀ _ hc.ne'
    exact (mul_le_mul_of_nonneg_left (ih _ ha.le e.ge) (pos i).le).trans
      (meanStep ha hm (by rw [e,add_comm]; exact h))

end
end OAMD.Gram

namespace OAMD.Gram
theorem tangentRate (d w : ℝ) (hd : 1 ≤ d) (hw : 0 ≤ w) (hu : w ≤ 1) :
    1/(1+w^2) ≤ d^2/(d^2+1) -
      (2*d*(d+1)^2/(d^2+1)^2)*(w/(1+w)-1/(d+1)) := by
  have hd0 : 0 < d := by linarith
  have hd1ne : d + 1 ≠ 0 := by linarith
  have hw0 : 0 < 1 + w := by linarith
  have hw0ne : 1 + w ≠ 0 := ne_of_gt hw0
  have hw2 : 0 < 1 + w^2 := by positivity
  have hw2ne : 1 + w^2 ≠ 0 := ne_of_gt hw2
  have hd2 : 0 < d^2 + 1 := by positivity
  have hd2ne : d^2 + 1 ≠ 0 := ne_of_gt hd2
  have hd2sqne : (d^2 + 1)^2 ≠ 0 := pow_ne_zero 2 hd2ne
  have hden : 0 < (d^2 + 1)^2 * (1 + w^2) * (1 + w) := by
    exact mul_pos (mul_pos (pow_pos hd2 2) hw2) hw0
  have hfac : 0 ≤ (d^2 - 2*d - 1)*w + (d^2 + 2*d - 1) := by
    have hd_sq : 0 ≤ d^2 - 1 := by nlinarith [sq_nonneg (d - 1)]
    have h1 : 0 ≤ (d^2 - 1)*(1 + w) := mul_nonneg hd_sq (by linarith)
    have h2 : 0 ≤ 2*d*(1 - w) := mul_nonneg (by linarith) (by linarith)
    have hrew : (d^2 - 2*d - 1)*w + (d^2 + 2*d - 1) =
        (d^2 - 1)*(1 + w) + 2*d*(1 - w) := by ring
    rw [hrew]
    linarith
  have hnum : 0 ≤ (d*w - 1)^2 *
      ((d^2 - 2*d - 1)*w + (d^2 + 2*d - 1)) :=
    mul_nonneg (sq_nonneg (d*w - 1)) hfac
  have hdiff :
      d^2/(d^2+1) -
        (2*d*(d+1)^2/(d^2+1)^2)*(w/(1+w)-1/(d+1)) -
        1/(1+w^2) =
      ((d*w - 1)^2 * ((d^2 - 2*d - 1)*w + (d^2 + 2*d - 1))) /
        ((d^2 + 1)^2 * (1 + w^2) * (1 + w)) := by
    field_simp [hd1ne, hw0ne, hw2ne, hd2ne, hd2sqne]
    ring
  rw [← sub_nonneg]
  rw [hdiff]
  exact div_nonneg hnum (le_of_lt hden)

end OAMD.Gram
namespace OAMD.Gram
noncomputable section
open Finset
variable {n d : ℕ}

theorem forcedSum (w u : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (nz : ∃ i, 0 < u i) (cross : ∀ i, u i ≤ ∑ j ∈ univ.erase i, u j*w j) :
    1 ≤ ∑ i, w i/(1+w i) := by
  let T := ∑ j, u j*w j
  have row (i : Fin n) : (1+w i)*u i ≤ T := by
    unfold T
    have e := sum_erase_add univ (fun j => u j*w j) (mem_univ i)
    linarith only [e,cross i]
  obtain ⟨i,hi⟩ := nz
  have pos := lt_of_lt_of_le (mul_pos (by linarith [hw i] : 0 < 1+w i) hi) (row i)
  apply le_of_mul_le_mul_left _ pos
  rw [mul_one,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_div_assoc,le_div_iff₀ (by linarith [hw j] : 0 < 1+w j)]
  nlinarith only [mul_le_mul_of_nonneg_right (row j) (hw j)]

theorem sharpProduct (hd : 0 < d) (w f : Fin (d+1) → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ 1)
    (pos : ∀ i, 0 < f i) (le : ∀ i, f i ≤ 1/(1+(w i)^2))
    (h : 1 ≤ ∑ i, w i/(1+w i)) :
    ∏ i, f i ≤ ((d:ℝ)^2/(d^2+1))^(d+1) := by
  have dp : (1:ℝ) ≤ d := by exact_mod_cast hd
  let C := 2*(d:ℝ)*(d+1)^2/(d^2+1)^2
  have cp : 0 ≤ C := by unfold C; positivity
  have total := sum_le_sum (s := univ) fun i _ =>
    (le i).trans (tangentRate d (w i) dp (hw i) (hu i))
  rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,sum_const,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at total
  have hsum : ∑ i, f i ≤ (↑(d+1 : ℕ):ℝ)*(d^2/(d^2+1)) := by
    refine total.trans (sub_le_self _ (mul_nonneg cp ?_))
    rw [sub_nonneg,Nat.cast_add,Nat.cast_one,mul_div_cancel₀ _ (by positivity : (d:ℝ)+1 ≠ 0)]
    exact h
  have hh := finiteMean f pos univ ((d:ℝ)^2/(d^2+1)) (by positivity)
    (by rw [card_univ,Fintype.card_fin]; exact hsum)
  rwa [card_univ,Fintype.card_fin] at hh

end
end OAMD.Gram
namespace OAMD.Gram
noncomputable section
open Finset
variable {d n : ℕ}

theorem crossRow (g b q v : Fin n → ℝ) (i : Fin n)
    (bp : ∀ j, 0 < b j) (qp : ∀ j, 0 ≤ q j)
    (diag : v i = b i) (z : ∑ j, g j*v j = 0)
    (off : ∀ j, i ≠ j → (v j)^2 ≤ q j*b i) :
    |g i| * Real.sqrt (b i) ≤ ∑ j ∈ univ.erase i,
       |g j| * Real.sqrt (b j)*(Real.sqrt (q j)/Real.sqrt (b j)) := by
  have p (j : Fin n) : 0 < Real.sqrt (b j) := Real.sqrt_pos.2 (bp j)
  apply le_of_mul_le_mul_right _ (p i)
  rw [mul_assoc,Real.mul_self_sqrt (bp i).le, sum_mul]
  have zero := sum_erase_add univ (fun j => g j*v j) (mem_univ i)
  rw [z,diag] at zero
  have e : ∑ j ∈ univ.erase i, g j*v j = -(g i*b i) := by linarith only [zero]
  have h := abs_sum_le_sum_abs (fun j => g j*v j) (univ.erase i)
  rw [e,abs_neg,abs_mul,abs_of_pos (bp i)] at h
  refine h.trans (sum_le_sum fun j hj => ?_)
  rw [abs_mul,mul_assoc |g j|,mul_div_cancel₀ _ (p j).ne',mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have v2 := off j (Ne.symm (mem_erase.mp hj).1)
  have eq : (Real.sqrt (q j)*Real.sqrt (b i))^2 = q j*b i := by
    rw [mul_pow,Real.sq_sqrt (qp j),Real.sq_sqrt (bp i).le]
  exact le_of_sq_le_sq (by rw [sq_abs,eq]; exact v2) (by positivity)

theorem stepFraction {s b q : ℝ} (hb : 0 < b) (hs : b ≤ s) (hq : 0 ≤ q) (lt : q ≤ b) :
    ((s+b)/2)/(s+q) ≤ 1/(1+(Real.sqrt q/Real.sqrt b)^2) := by
  rw [div_pow,Real.sq_sqrt hq,Real.sq_sqrt hb.le]
  have sp := hb.trans_le hs
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr lt)]

end
end OAMD.Gram
namespace OAMD.Gram
noncomputable section
open Finset
variable {d n : ℕ}

def optimum (d : ℕ) := (d:ℝ)^2/(d^2+1)

theorem halfPower (hd : 2 ≤ d) : 1/2 ≤ (optimum d)^(d+1) := by
  rcases hd.eq_or_lt with e|gt
  · subst d
    norm_num [optimum]
  have dp : (3:ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
  have p := one_add_mul_sub_le_pow (show -1 ≤ optimum d by unfold optimum; linarith [show 0 ≤ (d:ℝ)^2/(d^2+1) by positivity]) (d+1)
  apply le_trans _ p
  unfold optimum
  push_cast
  field_simp
  nlinarith only [dp,mul_nonneg (show 0 ≤ (d:ℝ)-3 by linarith only [dp]) (show 0 ≤ (d:ℝ)+1 by positivity)]

theorem cancelRatios (f : ℕ → ℝ) (k : ℕ) (hp : ∀ i ≤ k, 0 < f i) :
    (∏ i : Fin k, f (i.val+1)/f i.val)*f 0 = f k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [mul_right_comm,ih (fun i hi => hp i (by omega)),mul_div_cancel₀ _ (hp k (by omega)).ne']


variable (a : ℕ → Fin n) (x : ℕ → Vec d) (B : Fin n → Vec d → Vec d → ℝ)

def price (k : ℕ) := (energy x k + B (a k) (x k) (x k))/2

theorem priceStep (hn : 2 ≤ n) (hb : ∀ i, semipos (B i)) (hc : ∀ i, semipos (rest B i))
    (edge : ∀ t, ∀ j, ¬ succMode (a t) j →
      2*(energy x (t+1) + B j (x (t+1)) (x (t+1))) ≤
      energy x t + B (a t) (x t) (x t)) (k : ℕ) :
    price a x B (k+1) ≤ energy x (k+1) ∧ energy x (k+1) ≤ price a x B k := by
  have self (i : Fin n) : ¬ succMode i i := by
    intro e
    have z : i.val + 0 ≡ i.val + 1 [MOD n] := e
    have hh := (Nat.ModEq.add_left_cancel' _ z).eq_of_lt_of_lt (by omega) (by omega)
    omega
  have ub : 0 ≤ energy x (k+1) - B (a (k+1)) (x (k+1)) (x (k+1)) :=
    diagPos (hc _) _
  unfold price
  constructor
  · linarith only [ub]
  · linarith only [edge k _ (self (a k)),diagPos (hb (a k)) (x (k+1))]


theorem exactBlock (hd : 2 ≤ d) (a : ℕ → Fin (d+1)) (x : ℕ → Vec d)
    (B : Fin (d+1) → Vec d → Vec d → ℝ) (sym : ∀ i, form (B i))
    (hb : ∀ i, semipos (B i)) (hc : ∀ i, semipos (rest B i))
    (edge : ∀ t, ∀ j, ¬ succMode (a t) j →
      2*(energy x (t+1) + B j (x (t+1)) (x (t+1))) ≤
      energy x t + B (a t) (x t) (x t)) :
    price a x B (d+1) ≤ (optimum d)^(d+1)*price a x B 0 := by
  let f := price a x B
  let X := fun i : Fin (d+1) => x (i.val+1)
  let b := fun i : Fin (d+1) => B (a (i.val+1)) (X i) (X i)
  let q := fun i : Fin (d+1) => f i.val-energy x (i.val+1)
  let w := fun i => Real.sqrt (q i)/Real.sqrt (b i)
  have pair := priceStep a x B (by omega) hb hc edge
  have mono (k l : ℕ) (e : k ≤ l) : f l ≤ f k := by
    induction l, e using Nat.le_induction with
    | base => exact le_rfl
    | succ l _ ih => exact (pair l).1.trans ((pair l).2.trans ih)
  have sp (k : ℕ) : 0 ≤ energy x k := by
    unfold energy dot
    exact sum_nonneg fun i _ => mul_self_nonneg _
  have z : 0 ≤ f 0 := (sp 1).trans (pair 0).2
  by_contra! bad
  have high : f 0/2 < f (d+1) := by
    change (optimum d)^(d+1)*f 0 < f (d+1) at bad
    linarith only [bad,mul_le_mul_of_nonneg_right (halfPower hd) z]
  have fp (k : ℕ) (h : k ≤ d+1) : 0 < f k := by
    linarith only [z,high,mono k _ h]
  have follow (t : ℕ) (ht : t < d+1) : succMode (a t) (a (t+1)) := by
    by_contra ne
    have h : 2*f (t+1) ≤ f t := by
      unfold f price
      linarith only [edge t (a (t+1)) ne]
    linarith only [h,high,mono 0 t (by omega),mono (t+1) _ ht]
  have qp (i) : 0 ≤ q i := sub_nonneg.mpr (pair i.val).2
  have bs (i) : b i ≤ energy x (i.val+1) := sub_nonneg.mp (diagPos (hc _) _)
  have eq (i : Fin (d+1)) : f (i.val+1) = (energy x (i.val+1)+b i)/2 := rfl
  have lt (i) : q i < b i := by
    unfold q
    linarith only [eq i,high,mono 0 i.val (by omega),mono (i.val+1) _ i.isLt]
  have bp (i) := (qp i).trans_lt (lt i)
  have wp (i) : 0 ≤ w i := by unfold w; positivity
  have wu (i) : w i ≤ 1 :=
    (div_le_one (Real.sqrt_pos.2 (bp i))).mpr (Real.sqrt_le_sqrt (lt i).le)
  obtain ⟨g,gs,gn⟩ := dependence X (Nat.lt_succ_self d)
  let u := fun i => |g i| * Real.sqrt (b i)
  have nz : ∃ i, 0 < u i := by
    obtain ⟨i,hi⟩ := gn
    exact ⟨i,mul_pos (abs_pos.2 hi) (Real.sqrt_pos.2 (bp i))⟩
  have rows (i) : u i ≤ ∑ j ∈ univ.erase i, u j*w j := by
    let r := a (i.val+1)
    apply crossRow g b q (fun j => B r (X j) (X i)) i bp qp rfl
      (evaluateDep _ (sym r) X g gs (X i))
    intro j ne
    have miss : ¬ succMode (a j.val) r := by
      intro e
      have h : r.val ≡ (a j.val).val+1 [MOD d+1] := e
      exact distinct a follow i j ne (Fin.ext ((h.trans
        (Nat.ModEq.symm (follow j.val j.isLt))).eq_of_lt_of_lt r.isLt (a (j.val+1)).isLt))
    have bound : B r (X j) (X j) ≤ q j := by
      unfold q f price X
      linarith only [edge j.val r miss]
    exact (cauchy (hb r) _ _).trans (mul_le_mul_of_nonneg_right bound (bp i).le)
  let t := fun i : Fin (d+1) => f (i.val+1)/f i.val
  have tp (i) : 0 < t i := div_pos (fp _ i.isLt) (fp _ i.isLt.le)
  have le (i) : t i ≤ 1/(1+(w i)^2) := by
    have e := stepFraction (bp i) (bs i) (qp i) (lt i).le
    rwa [← eq,show energy x (i.val+1)+q i = f i.val by unfold q; ring] at e
  have total := sharpProduct (by omega : 0 < d) w t wp wu tp le (forcedSum w u wp nz rows)
  have res := mul_le_mul_of_nonneg_right total z
  unfold t at res
  rw [cancelRatios f (d+1) fp] at res
  exact (not_lt_of_ge res) bad

end
end OAMD.Gram
namespace OAMD.Gram
noncomputable section
open Finset
variable {d : ℕ}

theorem scalarForm (b : Vec 1 → Vec 1 → ℝ) (h : form b) (x : Vec 1) :
    b x x = dot x x * b (fun _ => 1) (fun _ => 1) := by
  let u : Vec 1 := fun _ => 1
  have scale (y : Vec 1) : b x y = x 0 * b u y := by
    have z := h.2 0 0 y 1
    simp at z
    change b 0 y = b 0 y + b 0 y at z
    have e := h.2 u 0 y (x 0)
    rw [show (fun i => x 0*u i+(0 : Vec 1) i) = x by
          funext i; rw [Subsingleton.elim i 0]; simp [u]] at e
    linarith only [e,z]
  rw [scale, h.1 u x,scale u]
  simp [dot,u,mul_assoc]

theorem scalarCeiling (r : ℝ) (hr : r ∈ rates 2 1) : r ≤ 1/2 := by
  obtain ⟨_,F,B,good,run⟩ := hr
  obtain ⟨a,x,h0,hf,he⟩ := run 1
  let i := a 0
  have ne : ¬ succMode i i := by
    unfold succMode Nat.ModEq
    have := i.isLt
    omega
  have edge := good.2.2.2.2 i i ne (x 0)
  rw [show F i (x 0) = x 1 from (hf 0).symm,scalarForm _ (good.2.1 i) (x 1),
      scalarForm _ (good.2.1 i) (x 0)] at edge
  unfold energy at h0 he
  rw [h0] at edge
  rw [pow_one] at he
  let c := B i (fun _ => 1) (fun _ => 1)
  have cp : 0 < 1+c := by
    have h : 0 ≤ c := diagPos (good.2.2.1 i) _
    linarith
  apply le_of_mul_le_mul_right _ cp
  unfold c
  nlinarith only [edge,mul_le_mul_of_nonneg_right he cp.le]


theorem longBound (hd : 2 ≤ d) (r : ℝ) (hr : r ∈ rates (d+1) d) (m : ℕ) :
    r^(m*(d+1)+1) ≤ (optimum d)^(m*(d+1)) := by
  obtain ⟨_,F,B,good,run⟩ := hr
  obtain ⟨a,x,h0,hf,he⟩ := run (m*(d+1)+1)
  have edge (t : ℕ) (j) (ne : ¬ succMode (a t) j) :
      2*(energy x (t+1) + B j (x (t+1)) (x (t+1))) ≤
      energy x t + B (a t) (x t) (x t) := by
    unfold energy
    rw [hf]
    exact good.2.2.2.2 (a t) j ne (x t)
  have step (k : ℕ) : price a x B (k+(d+1)) ≤ (optimum d)^(d+1)*price a x B k :=
    exactBlock hd (fun t => a (k+t)) (fun t => x (k+t)) B good.2.1
      good.2.2.1 good.2.2.2.1 (fun t => edge (k+t))
  have base : price a x B 0 ≤ 1 := by
    have ub : 0 ≤ energy x 0 - B (a 0) (x 0) (x 0) := diagPos (good.2.2.2.1 _) _
    unfold price
    linarith only [h0,ub]
  have all (k : ℕ) : price a x B (k*(d+1)) ≤ (optimum d)^(k*(d+1)) := by
    induction k with
    | zero => simpa using base
    | succ k ih =>
      rw [Nat.succ_mul,pow_add,mul_comm ((optimum d)^(k*(d+1)))]
      exact (step _).trans (mul_le_mul_of_nonneg_left ih (by unfold optimum; positivity))
  exact he.trans ((priceStep a x B (by omega) good.2.2.1 good.2.2.2.1 edge _).2.trans (all m))

theorem ceiling (hd : 0 < d) (r : ℝ) (hr : r ∈ rates (d+1) d) : r ≤ optimum d := by
  by_cases e : d = 1
  · subst d
    rw [show optimum 1 = 1/2 by norm_num [optimum]]
    exact scalarCeiling r hr
  have dp : 2 ≤ d := by omega
  have p : 0 < optimum d := by unfold optimum; positivity
  by_contra! bad
  have rp := p.trans bad
  let u := r/optimum d
  have up : 1 < u := (one_lt_div p).mpr bad
  obtain ⟨m,hm⟩ := exists_nat_gt (1/((u-1)*r))
  rw [div_lt_iff₀ (mul_pos (sub_pos.mpr up) rp)] at hm
  let k := m*(d+1)
  have large : 1 < (k:ℝ)*((u-1)*r) :=
    hm.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast (show m ≤ k by
      unfold k; rw [Nat.mul_add,Nat.mul_one]; omega)) (mul_pos (sub_pos.mpr up) rp).le)
  have pow : u^k*r ≤ 1 := by
    have b := longBound dp r hr m
    rw [pow_succ] at b
    unfold u
    rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (pow_pos p k),one_mul]
    exact b
  have bern := one_add_mul_sub_le_pow (show -1 ≤ u by linarith) k
  nlinarith only [rp,large,pow,mul_le_mul_of_nonneg_right bern rp.le]

theorem exactRate (hd : 0 < d) :
    sSup (rates (d+1) d) = (d:ℝ)^2/(d^2+1) := by
  have h := lowerRate hd
  exact le_antisymm (csSup_le ⟨_,h⟩ fun r => ceiling hd r)
    (le_csSup (show BddAbove (rates (d+1) d) from ⟨optimum d,fun r => ceiling hd r⟩) h)

end
end OAMD.Gram

namespace OAMD.Gram
theorem twoComponents (a b p q x y : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : a^2 ≤ p*x) (hb : b^2 ≤ q*y) :
    (a+b)^2 ≤ (p+q)*(x+y) := by
  have hpx : 0 ≤ p * x := mul_nonneg hp hx
  have hqy : 0 ≤ q * y := mul_nonneg hq hy
  have hpyqx : 0 ≤ p * y + q * x := by positivity
  have hab : (a * b)^2 ≤ (p * x) * (q * y) := by
    have h := mul_le_mul ha hb (sq_nonneg b) hpx
    nlinarith [h]
  have hsquare : (2 * (a * b))^2 ≤ (p * y + q * x)^2 := by
    have h1 : 4 * (p * x) * (q * y) ≤ (p * y + q * x)^2 := by
      nlinarith [sq_nonneg (p * y - q * x)]
    nlinarith [hab, h1]
  have h2ab : 2 * (a * b) ≤ p * y + q * x := by
    by_cases h : 0 ≤ a * b
    · have hnonneg : 0 ≤ 2 * (a * b) := by linarith
      have hle := sq_le_sq.mp hsquare
      rw [abs_of_nonneg hnonneg, abs_of_nonneg hpyqx] at hle
      exact hle
    · have hneg : a * b < 0 := lt_of_not_ge h
      linarith
  nlinarith [ha, hb, h2ab]
end OAMD.Gram

namespace OAMD.Gram
noncomputable section
open Finset
variable {m d : ℕ}

def ss (v : Fin m → ℝ) := ∑ i, (v i)^2

theorem ssPos (v : Fin m → ℝ) : 0 ≤ ss v :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem leverage (s : Finset (Fin d)) (V : Fin d → Fin m → ℝ) :
    ∃ p : Fin m → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i ≤ (s.card:ℝ) ∧
      ∀ c : Fin d → ℝ, ∀ i, (∑ j ∈ s, c j * V j i)^2 ≤
        p i * ss (fun k => ∑ j ∈ s, c j * V j k) := by
  classical
  induction s using Finset.induction_on generalizing V with
  | empty => exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  | @insert a s ha ih =>
    let v := V a
    let D := ss v
    rcases (ssPos v).eq_or_lt with zero|pos
    · have z (i) : V a i = 0 := by
        have h : (v i)^2 ≤ ss v :=
          single_le_sum (f := fun j => (v j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
        exact sq_eq_zero_iff.mp (le_antisymm (h.trans zero.ge) (sq_nonneg _))
      obtain ⟨p,hp,hs,work⟩ := ih V
      refine ⟨p,hp,?_,?_⟩
      · rw [card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one]
        linarith only [hs]
      · intro c i
        simp only [sum_insert ha,z,mul_zero,zero_add]
        exact work c i
    change 0 < D at pos
    let b := fun j => (∑ k, V j k*v k)/D
    let W := fun j k => V j k - b j*v k
    have ortho (j) : ∑ k, W j k*v k = 0 := by
      simp only [W, sub_mul, sum_sub_distrib,mul_assoc,← mul_sum]
      change (∑ k, V j k*v k) - b j*(∑ k, v k*v k) = 0
      simp_rw [← sq]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ pos.ne').symm
    obtain ⟨p,hp,hs,work⟩ := ih W
    refine ⟨fun k => p k + (v k)^2/D,
      fun k => add_nonneg (hp k) (div_nonneg (sq_nonneg _) pos.le),?_,?_⟩
    · rw [sum_add_distrib, card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one]
      simp only [div_eq_mul_inv,← sum_mul]
      change ∑ i, p i + D / D ≤ (s.card:ℝ) + 1
      rw [div_self pos.ne']
      exact add_le_add_left hs _
    intro c i
    let u := fun k => ∑ j ∈ s, c j*W j k
    let t := c a + ∑ j ∈ s, c j*b j
    have decomp (k) : ∑ j ∈ insert a s, c j*V j k = u k + t*v k := by
      simp only [sum_insert ha,u,W,mul_sub,sum_sub_distrib,t,add_mul,sum_mul,← mul_assoc]
      unfold v
      ring
    have uv : ∑ k, u k*v k = 0 := by
      simp only [u,sum_mul,mul_assoc]
      rw [sum_comm]
      simp only [← mul_sum,ortho,mul_zero,sum_const_zero]
    have dist : ss (fun k => u k + t*v k) = ss u + t^2*D := by
      have ex (k) : (u k + t*v k)^2 = (u k)^2 + 2*t*(u k*v k) + t^2*(v k)^2 := by ring
      simp only [ss,ex,sum_add_distrib,← mul_sum,uv,mul_zero,add_zero]
      rfl
    simp_rw [decomp]
    rw [dist]
    apply twoComponents _ _ _ _ _ _ (hp i) (by positivity) (ssPos u)
      (by positivity) (work c i)
    field_simp
    exact le_of_eq (by ring)

end
end OAMD.Gram

namespace OAMD.Gram
theorem tangentProject (a p c : ℝ) (ha : 1 ≤ a) (hp : 0 ≤ p) (hc : 0 ≤ c) :
    a*p/(1+(a-1)*p) ≤ a*c/(1+(a-1)*c) +
      a*(p-c)/(1+(a-1)*c)^2 := by
  have ha1 : 0 ≤ a - 1 := by linarith
  have ha0 : 0 < a := by linarith
  have hcden : 0 < 1 + (a - 1) * c := by
    have h : 0 ≤ (a - 1) * c := mul_nonneg ha1 hc
    linarith
  have hpden : 0 < 1 + (a - 1) * p := by
    have h : 0 ≤ (a - 1) * p := mul_nonneg ha1 hp
    linarith
  have hnonneg : 0 ≤ a * (a - 1) * (p - c) ^ 2 := by
    exact mul_nonneg (mul_nonneg (le_of_lt ha0) ha1) (sq_nonneg (p - c))
  have hdenpos : 0 < (1 + (a - 1) * c) ^ 2 * (1 + (a - 1) * p) := by
    exact mul_pos (pow_pos hcden 2) hpden
  have hdiff :
      a * c / (1 + (a - 1) * c) +
          a * (p - c) / (1 + (a - 1) * c) ^ 2 -
          a * p / (1 + (a - 1) * p) =
        a * (a - 1) * (p - c) ^ 2 /
          ((1 + (a - 1) * c) ^ 2 * (1 + (a - 1) * p)) := by
    field_simp [hcden.ne', hpden.ne', pow_ne_zero 2 hcden.ne']
    ring
  have hnonnegdiv :
      0 ≤ a * (a - 1) * (p - c) ^ 2 /
          ((1 + (a - 1) * c) ^ 2 * (1 + (a - 1) * p)) := by
    exact div_nonneg hnonneg (le_of_lt hdenpos)
  linarith
end OAMD.Gram
namespace OAMD.Gram
noncomputable section
open Finset
variable {d m : ℕ}

theorem leverageMap (H : (Fin d → ℝ) → Fin m → ℝ)
    (lin : ∀ x y c i, H (fun j => c*x j+y j) i = c*H x i + H y i) :
    ∃ p : Fin m → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i ≤ (d:ℝ) ∧
        ∀ x i, (H x i)^2 ≤ p i * ss (H x) := by
  let e := fun j k : Fin d => if k = j then (1:ℝ) else 0
  obtain ⟨p,hp,total,work⟩ := leverage univ (fun j => H (e j))
  rw [card_univ,Fintype.card_fin] at total
  refine ⟨p,hp,total,?_⟩
  intro x i
  have expand (s : Finset (Fin d)) (k) :
      H (fun r => ∑ j ∈ s, x j * e j r) k = ∑ j ∈ s, x j * H (e j) k := by
    induction s using Finset.induction_on with
    | empty =>
      have z := lin 0 0 1 k
      simp at z
      simp
      change H 0 k = H 0 k + H 0 k at z
      change H 0 k = 0
      linarith only [z]
    | @insert j s hj ih =>
      simp_rw [sum_insert hj]
      rw [lin,ih]
  have h (k) : H x k = ∑ j, x j * H (e j) k := by simpa [e] using expand univ k
  have hh := work x i
  simp only [← h] at hh
  exact hh

theorem ratioProject (a p w t : ℝ) (ha : 1 ≤ a) (hp : 0 ≤ p)
    (h : 1 ≤ p*(1+a*w^2)) (ht : t ≤ 1/(1+w^2)) :
    t ≤ a*p/(1+(a-1)*p) := by
  have h0 : 0 < a := by linarith
  have h1 : 0 ≤ a-1 := by linarith
  apply ht.trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h]

theorem projectedMean (hd : 0 < d) (hm : d < m) (p w t : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i ≤ (d:ℝ))
    (hu : ∀ i, 1 ≤ p i*(1+((m:ℝ)-1)*(w i)^2))
    (ht : ∀ i, 0 < t i) (le : ∀ i, t i ≤ 1/(1+(w i)^2)) :
    ∏ i, t i ≤ ((d:ℝ)*(m-1)/(d*(m-1)+(m-d)))^m := by
  have two : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have gap : (d:ℝ) < m := by exact_mod_cast hm
  let a := (m:ℝ)-1
  let c := (d:ℝ)/m
  have mp : (0:ℝ) < m := by linarith
  have ha : 1 ≤ a := by unfold a; linarith
  have ap : 0 < a := by linarith
  have ap1 : 0 ≤ a-1 := by linarith
  have cp : 0 ≤ c := by unfold c; positivity
  have denom : 0 < 1+(a-1)*c := by positivity
  let r := a*c/(1+(a-1)*c)
  let C := a/(1+(a-1)*c)^2
  have total : ∑ i, t i ≤ ∑ i, (r+C*(p i-c)) := by
    apply sum_le_sum
    intro i _
    have e := (ratioProject a (p i) (w i) (t i) ha (hp i) (hu i) (le i)).trans
      (tangentProject a (p i) c ha (hp i) cp)
    unfold C r
    rwa [div_mul_eq_mul_div]
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at total
  have hsum : ∑ i, t i ≤ m*r := by
    refine total.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (by unfold C; positivity) ?_))
    unfold c
    rw [mul_div_cancel₀ _ mp.ne']
    exact sub_nonpos.mpr hs
  have bound := finiteMean t ht univ r (by unfold r; positivity)
    (by rw [card_univ,Fintype.card_fin]; exact hsum)
  have eq : r = (d:ℝ)*(m-1)/(d*(m-1)+(m-d)) := by
    have pos : 0 < (d:ℝ)*(m-1)+(m-d) := by
      exact add_pos (mul_pos (by positivity) ap) (by linarith)
    unfold r
    rw [div_eq_div_iff denom.ne' pos.ne']
    unfold a c
    field_simp
    ring
  rwa [card_univ,Fintype.card_fin,eq] at bound

end
end OAMD.Gram

namespace OAMD.Gram
noncomputable section
open Finset
variable {d m : ℕ}

theorem pairing (hd : 0 < d) (hm : d < m) (x : Fin m → Fin d → ℝ)
    (H : (Fin d → ℝ) → Fin m → ℝ)
    (lin : ∀ x y c i, H (fun j => c*x j+y j) i = c*H x i + H y i)
    (b q t : Fin m → ℝ) (bp : ∀ i, 0 < b i) (qp : ∀ i, 0 ≤ q i)
    (diag : ∀ i, (H (x i) i)^2 = b i)
    (off : ∀ i j, i ≠ j → (H (x j) i)^2 ≤ q j)
    (tp : ∀ i, 0 < t i)
    (le : ∀ i, t i ≤ 1/(1+(Real.sqrt (q i)/Real.sqrt (b i))^2)) :
    ∏ i, t i ≤ ((d:ℝ)*(m-1)/(d*(m-1)+(m-d)))^m := by
  obtain ⟨p,hp,hs,pj⟩ := leverageMap H lin
  refine projectedMean hd hm p _ t hp hs ?_ tp le
  intro i
  have sum : ss (H (x i)) ≤ b i + ((m:ℝ)-1)*q i := by
    unfold ss
    rw [← sum_erase_add _ _ (mem_univ i),diag,add_comm]
    apply add_le_add_right
    have bound := sum_le_sum (s := univ.erase i) (g := fun _ => q i)
      (fun j hj => off j i (mem_erase.mp hj).1)
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),
        card_univ,Fintype.card_fin,Nat.cast_sub (show 1 ≤ m by omega),Nat.cast_one] at bound
    exact bound
  have h := (pj (x i) i).trans (mul_le_mul_of_nonneg_left sum (hp i))
  rw [diag] at h
  rw [div_pow,Real.sq_sqrt (qp i),Real.sq_sqrt (bp i).le]
  have pos := bp i
  field_simp
  linarith only [h]

end
end OAMD.Gram
namespace OAMD.Gram
noncomputable section
open Finset
variable {d n m : ℕ}

def frameRate (d m : ℕ) : ℝ := (d:ℝ)*(m-1)/(d*(m-1)+(m-d))

theorem goodBlock (hd : 0 < d) (hm : d < m) (mn : m ≤ n) (a : ℕ → Fin n)
    (x : ℕ → Vec d) (B : Fin n → Vec d → Vec d → ℝ) (sym : ∀ i, form (B i))
    (hb : ∀ i, semipos (B i)) (hc : ∀ i, semipos (rest B i))
    (edge : ∀ t, ∀ j, ¬ succMode (a t) j →
      2*(energy x (t+1) + B j (x (t+1)) (x (t+1))) ≤
      energy x t + B (a t) (x t) (x t))
    (good : ∀ t < m, price a x B t < 2*price a x B (t+1)) :
    price a x B m ≤ (frameRate d m)^m*price a x B 0 := by
  let f := price a x B
  let X := fun i : Fin m => x (i.val+1)
  let r := fun i : Fin m => a (i.val+1)
  let b := fun i => B (r i) (X i) (X i)
  let q := fun i : Fin m => f i.val-energy x (i.val+1)
  let H := fun v i => B (r i) v (X i)/Real.sqrt (b i)
  have pair := priceStep a x B (by omega) hb hc edge
  have fp (k : ℕ) (hk : k ≤ m) : 0 < f k := by
    induction k with
    | zero =>
      have h : f 0 < 2*f 1 := good 0 (by omega)
      have h' : f 1 ≤ f 0 := (pair 0).1.trans (pair 0).2
      linarith only [h,h']
    | succ k ih =>
      have h : f k < 2*f (k+1) := good k hk
      linarith only [h,ih (by omega)]
  have follow (t : ℕ) (ht : t < m) : succMode (a t) (a (t+1)) := by
    by_contra ne
    have e := good t ht
    unfold price at e
    linarith only [edge t (a (t+1)) ne,e]
  have ar (k : ℕ) (hk : k ≤ m) : (a k).val ≡ (a 0).val+k [MOD n] := by
    induction k with
    | zero => exact Nat.ModEq.rfl
    | succ k ih =>
      exact (follow k hk : (a (k+1)).val ≡ (a k).val+1 [MOD n]).trans
        ((ih (by omega)).add_right 1)
  have qp (i) : 0 ≤ q i := sub_nonneg.mpr (pair i.val).2
  have bs (i) : b i ≤ energy x (i.val+1) := sub_nonneg.mp (diagPos (hc _) _)
  have eq (i : Fin m) : f (i.val+1) = (energy x (i.val+1)+b i)/2 := rfl
  have lt (i) : q i < b i := by
    have h : f i.val < 2*f (i.val+1) := good _ i.isLt
    unfold q
    linarith only [eq i,h]
  have bp (i) := (qp i).trans_lt (lt i)
  have lin (v u : Vec d) (c : ℝ) (i : Fin m) : H (fun j => c*v j+u j) i = c*H v i + H u i := by
    unfold H
    rw [(sym _).2]
    ring
  have diag (i) : (H (X i) i)^2 = b i := by
    change (b i / Real.sqrt (b i))^2 = b i
    rw [div_pow,Real.sq_sqrt (bp i).le]
    have h := bp i
    field_simp
  have off (i j) (ne : i ≠ j) : (H (X j) i)^2 ≤ q j := by
    have miss : ¬ succMode (a j.val) (r i) := by
      intro e
      have h : (r i).val ≡ (a j.val).val+1 [MOD n] := e
      have rel := h.trans ((ar j.val j.isLt.le).add_right 1)
      rw [Nat.add_assoc] at rel
      have u := Nat.ModEq.add_left_cancel' _ ((ar (i.val+1) i.isLt).symm.trans rel)
      exact ne (Fin.ext ((Nat.ModEq.add_right_cancel' 1 u).eq_of_lt_of_lt
        (i.isLt.trans_le mn) (j.isLt.trans_le mn)))
    have bound : B (r i) (X j) (X j) ≤ q j := by
      unfold q f price X
      linarith only [edge j.val (r i) miss]
    unfold H
    rw [div_pow,Real.sq_sqrt (bp i).le,div_le_iff₀ (bp i)]
    exact (cauchy (hb (r i)) _ _).trans (mul_le_mul_of_nonneg_right bound (bp i).le)
  let t := fun i : Fin m => f (i.val+1)/f i.val
  have tp (i) : 0 < t i := div_pos (fp _ i.isLt) (fp _ i.isLt.le)
  have le (i) : t i ≤ 1/(1+(Real.sqrt (q i)/Real.sqrt (b i))^2) := by
    have e := stepFraction (bp i) (bs i) (qp i) (lt i).le
    rwa [← eq,show energy x (i.val+1)+q i = f i.val by unfold q; ring] at e
  have total := pairing hd hm X H lin b q t bp qp diag off tp le
  have res := mul_le_mul_of_nonneg_right total (fp 0 (by omega)).le
  unfold t at res
  rw [cancelRatios f m fp] at res
  exact res

end
end OAMD.Gram

namespace OAMD.Runs

theorem residual (m d k : ℕ) (hd : 0 < d) (hk : 0 < k) (hm : m = d+k) :
    (((d:ℝ)*(m-1)/(d*(m-1)+k))^m)^(d+1) ≤ (1/2:ℝ)^k := by
  let a := d*(m-1)
  let p := a/k+1
  have br : a ≤ p*k ∧ p*k ≤ a+k := by
    have h := Nat.mod_add_div a k
    have l := Nat.mod_lt a hk
    unfold p
    rw [add_mul,one_mul,mul_comm (a/k)]
    omega
  have budget : p*k ≤ m*(d+1) := by
    apply le_trans br.2
    unfold a
    rw [mul_add,mul_one,mul_comm m d]
    exact Nat.add_le_add (Nat.mul_le_mul_left d (Nat.sub_le _ _)) (by omega)
  have mp : 1 ≤ m := by omega
  have ap : 0 < a := Nat.mul_pos hd (by omega)
  have ar : (a:ℝ) = d*(m-1) := by unfold a; rw [Nat.cast_mul,Nat.cast_sub mp,Nat.cast_one]
  have b : (a:ℝ) ≤ p*k := by exact_mod_cast br.1
  rw [← ar,← pow_mul]
  let u : ℝ := (a+k)/a
  have au : 0 < (a:ℝ) := by positivity
  have up : 1 ≤ u := by unfold u; rw [le_div_iff₀ au]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have two : 2 ≤ u^p := by
    refine le_trans ?_ (one_add_mul_sub_le_pow (show -1 ≤ u by linarith) p)
    unfold u
    field_simp
    linarith
  have total : (2:ℝ)^k ≤ u^(m*(d+1)) := by
    refine le_trans (pow_le_pow_left₀ (by norm_num) two k) ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ up budget
  have h := one_div_le_one_div_of_le (by positivity) total
  unfold u at h
  simpa only [one_div,← inv_pow,inv_div] using h

end OAMD.Runs
namespace OAMD.Gram
noncomputable section
variable {n d : ℕ} {u : ℝ}

def follows (f : ℕ → ℝ) (l m : ℕ) := ∀ j < m, f (l+j) < 2*f (l+j+1)

theorem framePos (hd : 0 < d) (hn : d < n) : 0 < frameRate d n := by
  have g : (d:ℝ) < n := by exact_mod_cast hn
  have ge : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h : (0:ℝ) < n-1 := by linarith
  have h' : (0:ℝ) < n-d := by linarith
  unfold frameRate
  positivity

theorem interrupted {m : ℕ} (hd : 0 < d) (hm : d < m)
    (up : 0 < u) (half : 1/2 ≤ u^(d+1)) :
    (frameRate d m)^m * (1/2) ≤ u^(m+1) := by
  let k := m-d
  have eq : m = d+k := by unfold k; omega
  have base := OAMD.Runs.residual m d k hd (by omega) eq
  have hmk : (m:ℝ)-d = k := by rw [← Nat.cast_sub hm.le]
  have e : (frameRate d m)^m ≤ u^k := by
    apply le_of_pow_le_pow_left₀ (n := d+1) (by omega) (by positivity)
    unfold frameRate
    rw [hmk, pow_right_comm u]
    exact base.trans (pow_le_pow_left₀ (by norm_num) half k)
  have h := mul_le_mul e half (by norm_num) (by positivity)
  rwa [← pow_add,show k+(d+1) = m+1 by omega] at h

theorem wordBound (hd : 0 < d) (hn : d < n) (up : 0 < u) (uu : u ≤ 1)
    (half : 1/2 ≤ u^(d+1)) (rate : frameRate d n ≤ u) (f : ℕ → ℝ)
    (base : f 0 ≤ 1) (pos : ∀ t, 0 ≤ f t) (mono : Antitone f)
    (work : ∀ l m, d < m → m ≤ n → follows f l m →
      f (l+m) ≤ (frameRate d m)^m*f l) (k : ℕ) : f (k+n) ≤ u^k := by
  have partialRun (t : ℕ) : ∃ l m, l+m = t ∧ m < n ∧ follows f l m ∧ f l ≤ u^l := by
    induction t with
    | zero =>
      exact ⟨0,0,rfl,by omega,by simp [follows],by simpa using base⟩
    | succ t ih =>
      obtain ⟨l,m,rfl,short,run,prev⟩ := ih
      by_cases good : f (l+m) < 2*f (l+m+1)
      · have longer : follows f l (m+1) := by
          intro i hi
          rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with e|lt
          · subst i; exact good
          exact run i lt
        rcases (show m+1 ≤ n from short).eq_or_lt with eq|lt
        · refine ⟨l+m+1,0,rfl,by omega,by simp [follows],?_⟩
          rw [show l+m+1 = l+n by omega,pow_add,mul_comm (u^l)]
          apply (work l n hn le_rfl (by rwa [← eq])).trans
          exact mul_le_mul (pow_le_pow_left₀ (framePos hd hn).le rate n) prev
            (pos _) (by positivity)
        exact ⟨l,m+1,rfl,lt,longer,prev⟩
      · refine ⟨l+m+1,0,rfl,by omega,by simp [follows],?_⟩
        have drop : f (l+m+1) ≤ 1/2 * f (l+m) := by linarith only [not_lt.mp good]
        rw [Nat.add_assoc,pow_add,mul_comm (u^l)]
        apply drop.trans
        by_cases hm : d < m
        · have z := work l m hm short.le run
          calc
            _ ≤ 1/2*((frameRate d m)^m*f l) := mul_le_mul_of_nonneg_left z (by norm_num)
            _ = ((frameRate d m)^m*(1/2))*f l := by ring
            _ ≤ _ := mul_le_mul (interrupted hd hm up half) prev (pos _) (by positivity)
        · apply mul_le_mul _ ((mono (Nat.le_add_right l m)).trans prev) (pos _) (by positivity)
          exact half.trans (pow_le_pow_of_le_one up.le uu (by omega))
  obtain ⟨l,m,eq,short,_,prev⟩ := partialRun (k+n)
  exact (mono (show l ≤ k+n by omega)).trans
    (prev.trans (pow_le_pow_of_le_one up.le uu (by omega)))

end
end OAMD.Gram
namespace OAMD.Gram
noncomputable section
open Finset
variable {d n : ℕ} {u r : ℝ}

theorem wordEnergy (hd : 0 < d) (hn : d < n) (up : 0 < u) (uu : u ≤ 1)
    (half : 1/2 ≤ u^(d+1)) (rate : frameRate d n ≤ u) (hr : r ∈ rates n d) (k : ℕ) :
    r^(k+n+1) ≤ u^k := by
  obtain ⟨_,F,B,good,run⟩ := hr
  obtain ⟨a,x,h0,hf,he⟩ := run (k+n+1)
  have edge (t : ℕ) (j) (ne : ¬ succMode (a t) j) :
      2*(energy x (t+1) + B j (x (t+1)) (x (t+1))) ≤
      energy x t + B (a t) (x t) (x t) := by
    unfold energy
    rw [hf]
    exact good.2.2.2.2 (a t) _ ne _
  have pair := priceStep a x B (by omega) good.2.2.1 good.2.2.2.1 edge
  apply he.trans
  apply (pair _).2.trans
  apply wordBound hd hn up uu half rate
  · have ub : 0 ≤ energy x 0 - B (a 0) (x 0) (x 0) := diagPos (good.2.2.2.1 _) _
    unfold price
    linarith only [h0,ub]
  · intro t
    exact le_trans (show 0 ≤ energy x (t+1) by unfold energy dot; exact sum_nonneg fun _ _ => mul_self_nonneg _)
      (pair t).2
  · exact antitone_nat_of_succ_le fun t => (pair t).1.trans (pair t).2
  · intro l m hm mn g
    exact goodBlock hd hm mn (fun t => a (l+t)) (fun t => x (l+t)) B
      good.2.1 good.2.2.1 good.2.2.2.1 (fun t => edge (l+t)) g

theorem frameCeiling (hd : 0 < d) (hn : d < n) (uu : u ≤ 1)
    (half : 1/2 ≤ u^(d+1)) (rate : frameRate d n ≤ u) (hr : r ∈ rates n d) :
    r ≤ u := by
  have up := (framePos hd hn).trans_le rate
  by_contra! bad
  let v := r/u
  have vp : 1 < v := (one_lt_div up).mpr bad
  have rp : 0 < r := up.trans bad
  have pos : 0 < r^(n+1) := by positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (1/((v-1)*r^(n+1)))
  rw [div_lt_iff₀ (mul_pos (sub_pos.mpr vp) pos)] at hk
  have pow : v^k*r^(n+1) ≤ 1 := by
    have b := wordEnergy hd hn up uu half rate hr k
    rw [Nat.add_assoc,pow_add] at b
    unfold v
    rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (pow_pos up k),one_mul]
    exact b
  have bern := one_add_mul_sub_le_pow (show -1 ≤ v by linarith) k
  nlinarith only [pos,hk,pow,mul_le_mul_of_nonneg_right bern pos.le]

theorem tenCeiling (hr : r ∈ rates 10 5) : r ≤ 9/10 :=
  frameCeiling (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num [frameRate]) hr

end
end OAMD.Gram
namespace OAMD.Gram
noncomputable section
open Finset

def left (i : Fin 10) : Fin 5 :=
  if i.val < 4 then 0 else if i.val < 7 then 1 else if i.val < 9 then 2 else 3

def right (i : Fin 10) : Fin 5 :=
  if _h : i.val < 4 then ⟨i.val+1,by omega⟩ else
  if _h : i.val < 7 then ⟨i.val-2,by omega⟩ else
  if _h : i.val < 9 then ⟨i.val-4,by omega⟩ else 4

theorem pairIndex : (∀ i, left i < right i) ∧
    ∀ i j, left i = left j → right i = right j → i = j := by
  constructor
  · intro i; unfold left right; split_ifs <;> simp [Fin.lt_def] <;> omega
  · intro i j; unfold left right
    split_ifs <;> simp [Fin.ext_iff] <;> omega

def point (a b : ℝ) (i : Fin 10) (k : Fin 5) :=
  basisRow a b (left i) k + basisRow a b (right i) k

theorem pointDot (a b : ℝ) (i j : Fin 10) :
    dot (point a b i) (point a b j) =
    dot (basisRow a b (left i)) (basisRow a b (left j)) +
    dot (basisRow a b (left i)) (basisRow a b (right j)) +
    dot (basisRow a b (right i)) (basisRow a b (left j)) +
    dot (basisRow a b (right i)) (basisRow a b (right j)) := by
  simp only [dot,point,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem tenPoints :
    ∃ v : Fin 10 → Vec 5, (∀ i, dot (v i) (v i) = 1) ∧
       ∀ j k, j ≠ k → (dot (v j) (v k))^2 ≤ 1/9 := by
  let a := Real.sqrt (2/3)
  let b := (1-2*a)/10
  have sqA : a^2 = 2/3 := Real.sq_sqrt (by norm_num)
  have eq : 2*a*b + (↑(5:ℕ):ℝ)*b^2 = -1/12 := by
    unfold b
    push_cast
    linarith only [sqA]
  have formula (i j : Fin 5) :
      dot (basisRow a b i) (basisRow a b j) =
        (if i=j then (2:ℝ)/3 else 0) - 1/12 := by
    rw [rowDot,add_assoc,eq,sqA]
    ring
  refine ⟨point a b,?_,?_⟩
  · intro i
    have ne := (pairIndex.1 i).ne
    rw [pointDot]
    norm_num [formula,ne,ne.symm]
  · intro i j h
    have h1 := pairIndex.1 i
    have h2 := pairIndex.1 j
    have h3 := pairIndex.2 i j
    rw [pointDot,formula,formula,formula,formula]
    split_ifs <;> norm_num <;> omega

end
end OAMD.Gram
namespace OAMD.Gram
noncomputable section
open Finset
variable {d n : ℕ}

theorem frameSupport (hn : 0 < n) (v : Fin n → Vec d)
    (hv : ∀ i, dot (v i) (v i) = 1)
    (h r : ℝ) (hp : 0 ≤ r) (eq : r*(1+h)=1)
    (cross : ∀ j k, j ≠ k → (dot (v j) (v k))^2 ≤ h) : r ∈ rates n d := by
  let c := Real.sqrt r
  have hc : c^2 = r := Real.sq_sqrt hp
  have coeff : c^2*(1+h)=1 := by rwa [hc]
  let F := fun i => step (v i) (v (nextMode i)) c
  let B := fun j => unitForm (v j)
  have good : feasible F B := by
    refine ⟨fun _ => linearStep _ _ _,fun i => (unitGood v hv i).1,
      fun i => (unitGood v hv i).2.1,fun i => (unitGood v hv i).2.2,?_⟩
    intro i j ne x
    have neq : j ≠ nextMode i := by
      rintro rfl
      exact ne (nextMode_ok _)
    have h := (rankOne (hv i) (hv (nextMode i)) coeff (cross j (nextMode i) neq) x).1
    simp only [P,pow_two] at h
    exact h
  refine ⟨by rw [← hc]; positivity,F,B,good,?_⟩
  intro k
  let a := fun t : ℕ => (⟨t%(n),Nat.mod_lt _ (by omega)⟩ : Fin (n))
  have follow (t) : a (t+1) = nextMode (a t) := by
    apply Fin.ext
    exact (Nat.mod_add_mod _ _ _).symm
  let x := fun t : ℕ => scalar (c^t) (v (a t))
  have en (t : ℕ) : energy x t = (c^2)^t := by
    change dot (scalar (c^t) (v (a t))) (scalar (c^t) (v (a t))) = _
    rw [dotR,show dot (scalar (c^t) (v (a t))) (v (a t)) =
       dot (v (a t)) (scalar (c^t) (v (a t))) from sum_congr rfl fun _ _ => mul_comm _ _,
       dotR,hv,mul_one,← pow_two,← pow_mul,← pow_mul,mul_comm t]
  refine ⟨a,x,by rw [en,pow_zero],?_,by rw [en,hc]⟩
  intro t
  change scalar (c^(t+1)) (v (a (t+1))) = step (v (a t)) (v (nextMode (a t))) c
    (scalar (c^t) (v (a t)))
  rw [follow,step,dotR,hv,mul_one,pow_succ']

theorem tenAttain : (9/10:ℝ) ∈ rates 10 5 := by
  obtain ⟨v,hv,cross⟩ := tenPoints
  exact frameSupport (by decide) v hv (1/9) _ (by norm_num) (by norm_num) cross

theorem tenExact : sSup (rates 10 5) = 9/10 := by
  exact le_antisymm (csSup_le ⟨_,tenAttain⟩ fun _ => tenCeiling)
    (le_csSup (show BddAbove (rates 10 5) from ⟨9/10,fun _ => tenCeiling⟩) tenAttain)

end
end OAMD.Gram
namespace OAMD.Gram
noncomputable section
variable {d n : ℕ}

theorem frameExact (hd : 0 < d) (hn : d < n)
    (half : 1/2 ≤ (frameRate d n)^(d+1)) (v : Fin n → Vec d)
    (hv : ∀ i, dot (v i) (v i) = 1)
    (cross : ∀ j k, j ≠ k →
      (dot (v j) (v k))^2 ≤ ((n:ℝ)-d)/(d*(n-1))) :
    IsGreatest (rates n d) (frameRate d n) := by
  have ge : (1:ℝ) ≤ d := by exact_mod_cast hd
  have gap : (d:ℝ) < n := by exact_mod_cast hn
  have a : (0:ℝ) < d*(n-1) := mul_pos (by linarith) (by linarith)
  have b : (0:ℝ) < d*(n-1)+(n-d) := by linarith
  have one : frameRate d n ≤ 1 := by
    unfold frameRate
    rw [div_le_one b]
    linarith
  refine ⟨frameSupport (by omega) v hv _ _ (framePos hd hn).le ?_ cross,
    fun r hr => frameCeiling hd hn one half le_rfl hr⟩
  unfold frameRate
  rw [one_add_div a.ne',div_mul_div_cancel₀ b.ne',div_self a.ne']

end
end OAMD.Gram
