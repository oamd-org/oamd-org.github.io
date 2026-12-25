import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Five growth rates for planar switched systems with omitted comparisons

There are `N` modes. Mode `i` has a linear map `F i` of the plane and an energy
`|x|^2 + B i x x`, where `B i` and `|x|^2 - B i x x` are positive semidefinite, so
the energy lies between `|x|^2` and `2|x|^2`. The relation `D i j` says that the
comparison from mode `i` to mode `j` is omitted. All other comparisons ask that the
energy in mode `j` after the map `F i` is at most half of the energy in mode `i` before.

* `OAMD.Omit.supported D` : the squared rates that some admissible family supports.
* `OAMD.Realize.answer D r` : `r` is the value that the theorem predicts for `D`.
* `OAMD.Realize.classification` : this value is the largest supported squared rate.
* `OAMD.Realize.finite` : the bound for a trajectory after finitely many steps.
* `OAMD.Realize.cyclic` : the case in which the omitted comparisons form one cycle.

The namespace `OAMD.Gram` contains general tools, shared with the companion study
OAMD-2026-0001 on omitted comparisons that form a cycle.
-/

namespace OAMD.Gram
noncomputable section
open Finset
variable {n d : ℕ}

def dot (x y : Fin d → ℝ) := ∑ i, x i*y i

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


def unitVec (x : Fin d → ℝ) (s : ℝ) := fun i => x i / s
theorem dotUnit (x y : Fin d → ℝ) (s t : ℝ) :
    dot (unitVec x s) (unitVec y t) = dot x y/(s*t) := by
  simp only [dot,unitVec,div_mul_div_comm]
  simp only [div_eq_mul_inv,sum_mul]

variable (a : ℕ → Fin n) (x : ℕ → Fin d → ℝ)
    (B : Fin n → (Fin d → ℝ) → (Fin d → ℝ) → ℝ)

def energy (k : ℕ) := dot (x k) (x k)
def rest (i : Fin n) (u v : Fin d → ℝ) := dot u v - B i u v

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
noncomputable section
open Finset
variable {d n : ℕ}

variable (a : ℕ → Fin n) (x : ℕ → Vec d) (B : Fin n → Vec d → Vec d → ℝ)

def price (k : ℕ) := (energy x k + B (a k) (x k) (x k))/2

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

/-- Bound for the product of the ratios from the ranks of the values `H (x j) i`. -/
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
namespace OAMD.Dependence
open Finset

theorem expand {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (s : Finset (Fin n)) :
    1 + ∑ j ∈ s, x j ≤ ∏ j ∈ s, (1 + x j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have hp : 0 ≤ ∑ j ∈ s, x j := sum_nonneg fun j _ => hx j
    nlinarith only [mul_nonneg (hx a) hp,
      mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 + x a by linarith [hx a])]

theorem coordinate {n : ℕ} (M : Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (hx : ∀ j, 0 ≤ x j) (hm : ∀ i j, 0 ≤ M i j)
    (hd : ∀ i, M i i = 1) (hu : ∀ i j, i ≠ j → M i j ≤ x j)
    (c : Fin n → ℝ) (hc : ∀ i, ∑ j, M i j * c j = 0) (i : Fin n) :
    max (c i) 0 ≤ ∑ j, x j * max (-c j) 0 := by
  have nn : ∀ j, 0 ≤ x j * max (-c j) 0 :=
    fun j => mul_nonneg (hx j) (le_max_right _ _)
  by_cases h : 0 < c i
  · rw [max_eq_left h.le]
    have hsum : c i ≤ ∑ j, (M i j * c j + x j * max (-c j) 0) := by
      have one : c i = M i i * c i + x i * max (-c i) 0 := by
        rw [hd, max_eq_right (by linarith : -c i ≤ 0)]
        simp
      apply one.le.trans
      refine single_le_sum (f := fun j => M i j * c j + x j * max (-c j) 0)
        ?_ (mem_univ i)
      intro j _
      by_cases e : i = j
      · subst j
        exact h.le.trans one.le
      have a := mul_le_mul_of_nonneg_left (le_max_left (-c j) 0) (hm i j)
      have b := mul_le_mul_of_nonneg_right (hu i j e) (le_max_right (-c j) 0)
      linarith only [a,b]
    rwa [sum_add_distrib, hc, zero_add] at hsum
  · rw [max_eq_right (not_lt.mp h)]
    exact sum_nonneg fun j _ => nn j

/-- A singular nonnegative matrix with unit diagonal and off-diagonal entries at most `x j`
in column `j` satisfies `4 ≤ ∏ (1 + x j)`. -/
theorem bound {n : ℕ} (M : Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (hx : ∀ j, 0 ≤ x j) (hm : ∀ i j, 0 ≤ M i j)
    (hd : ∀ i, M i i = 1) (hu : ∀ i j, i ≠ j → M i j ≤ x j)
    (hs : ∃ c : Fin n → ℝ, (∃ j, c j ≠ 0) ∧ ∀ i, ∑ j, M i j * c j = 0) :
    4 ≤ ∏ j, (1 + x j) := by
  obtain ⟨c, ⟨k, hk⟩, hc⟩ := hs
  let P := univ.filter fun j => 0 < c j
  let N := univ.filter fun j => ¬ 0 < c j
  let A := ∑ j ∈ P, x j
  let B := ∑ j ∈ N, x j
  let u := ∑ j, x j * max (c j) 0
  let v := ∑ j, x j * max (-c j) 0
  have ap : 0 ≤ A := sum_nonneg fun j _ => hx j
  have bp : 0 ≤ B := sum_nonneg fun j _ => hx j
  have up : 0 ≤ u := sum_nonneg fun j _ => mul_nonneg (hx j) (le_max_right _ _)
  have vp : 0 ≤ v := sum_nonneg fun j _ => mul_nonneg (hx j) (le_max_right _ _)
  have p : ∀ i, max (c i) 0 ≤ v := coordinate M x hx hm hd hu c hc
  have q : ∀ i, max (-c i) 0 ≤ u := by
    have hn : ∀ i, ∑ j, M i j * (-c j) = 0 := by
      intro i
      simp only [mul_neg, sum_neg_distrib, hc, neg_zero]
    simpa only [neg_neg] using coordinate M x hx hm hd hu (fun j => -c j) hn
  have uv : u ≤ A * v := by
    unfold A P u
    rw [sum_mul, sum_filter]
    apply sum_le_sum
    intro i _
    split
    · exact mul_le_mul_of_nonneg_left (p i) (hx i)
    · rename_i h
      simp [max_eq_right (not_lt.mp h)]
  have vu : v ≤ B * u := by
    unfold B N v
    rw [sum_mul, sum_filter]
    apply sum_le_sum
    intro i _
    split
    · exact mul_le_mul_of_nonneg_left (q i) (hx i)
    · rename_i h
      simp [max_eq_right (show -c i ≤ 0 by linarith [not_not.mp h])]
  have pos : 0 < u := by
    by_contra! h
    have eq : u = 0 := le_antisymm h up
    rw [eq, mul_zero] at vu
    apply hk
    linarith only [(le_max_left (c k) 0).trans (p k),
      (le_max_left (-c k) 0).trans (q k), h, vu]
  have ab : 1 ≤ A * B := by
    apply le_of_mul_le_mul_right _ pos
    rw [one_mul, mul_assoc]
    exact uv.trans (mul_le_mul_of_nonneg_left vu ap)
  have s : 2 ≤ A+B := by
    by_contra! h
    nlinarith only [sq_nonneg (A-B), ab, mul_pos (show 0 < 2-(A+B) by linarith) (show 0 < 2+(A+B) by linarith)]
  have t : 4 ≤ (1+A)*(1+B) := by nlinarith only [s,ab]
  have e : (∏ j ∈ P, (1+x j)) * (∏ j ∈ N, (1+x j)) = ∏ j, (1+x j) :=
    prod_filter_mul_prod_filter_not univ (fun j => 0 < c j) _
  rw [← e]
  exact t.trans (mul_le_mul (expand x hx P) (expand x hx N)
    (by linarith) ((show 0 ≤ 1+A by linarith).trans (expand x hx P)))

end OAMD.Dependence



namespace OAMD.Asymmetry

set_option maxHeartbeats 6000000 in
/-- The polynomial inequality for the return step, by a certificate with positive terms. -/
theorem scalar (x t : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1/3) (ht : 0 ≤ t) :
    0 ≤ 81 * (1 + x^2)^2 * (2 * (1 + x + t) * (1 + x)^2 + (1 - x^2 - 4*t^2/7)^2)
      - 100 * (1 - t^2/2) * (2 * (1 + x + t) + 4*x^2) * (1 + x)^2 := by
  have h : 0 ≤ 1 - 3*x := by linarith only [hu]
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 36578304)
  calc
    0 ≤
    (3*x)^0 * (1-3*x)^8 *
      (24576048 * (8 - 5*t)^2 + 347493888*t + 1486238544*t^2 + 228614400*t*(4*t - 1)^2 + 967458816*t^4) +
    (3*x)^1 * (1-3*x)^7 *
      (174890016 * (8 - 5*t)^2 + 1944746496*t + 1459376352*t^2 + 31701196800*t^3 + 7739670528*t^4) +
    (3*x)^2 * (1-3*x)^6 *
      (524035008 * (8 - 6*t)^2 + 6063869952*t + 16003733760*t^2 + 119895552000*t^3 + 27303837696*t^4) +
    (3*x)^3 * (1-3*x)^5 *
      (850614912 * (8 - 7*t)^2 + 5822724096*t + 60963622272*t^2 + 258486681600*t^3 + 55467638784*t^4) +
    (3*x)^4 * (1-3*x)^4 *
      (797412672 * (8 - 9*t)^2 + 7140897792*t + 110811766464*t^2 + 347493888000*t^3 + 70958923776*t^4) +
    (3*x)^5 * (1-3*x)^3 *
      (421214976 * (8 - 12*t)^2 + 3554869248*t + 123005804544*t^2 + 298316390400*t^3 + 58525286400*t^4) +
    (3*x)^6 * (1-3*x)^2 *
      (109734912 * (8 - 18*t)^2 + 910393344*t + 81278152704*t^2 + 159725260800*t^3 + 30385373184*t^4) +
    (3*x)^7 * (1-3*x)^1 *
      (9031680 * (8 - 36*t)^2 + 29933568000*t^2 + 48771072000*t^3 + 9077391360*t^4) +
    (3*x)^8 * (1-3*x)^0 *
      (6399590400*t^2 + 6502809600*t^3 + 1194393600*t^4) := by positivity
    _ = _ := by ring

end OAMD.Asymmetry

namespace OAMD.Direction
noncomputable section

abbrev V := Fin 2 → ℝ
def ip (v w : V) := ∑ i, v i * w i
def pair (c d : ℝ) (v w : V) : V := fun i => c*v i + d*w i
def psd (B : V → V → ℝ) :=
  ∀ x y r t, 0 ≤ r^2*B x x + 2*r*t*B x y + t^2*B y y

structure Form where
  B : V → V → ℝ
  sym : ∀ u v, B u v = B v u
  lin : ∀ u v w c, B (fun i => c*u i + v i) w = c * B u w + B v w
  pos : psd B
  sub : psd (fun u v => ip u v - B u v)

theorem diag {B : V → V → ℝ} (h : psd B) (v : V) : 0 ≤ B v v := by
  simpa using h v v 1 0

theorem cs {B : V → V → ℝ} (h : psd B) (v w : V) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : B v v ≤ a^2) (hw : B w w ≤ b^2) :
    |B v w| ≤ a*b := by
  have q (r t : ℝ) : 0 ≤ r^2*a^2 + 2*r*t*B v w + t^2*b^2 := by
    linarith only [h v w r t, mul_le_mul_of_nonneg_left hv (sq_nonneg r),
      mul_le_mul_of_nonneg_left hw (sq_nonneg t)]
  have d : (B v w)^2 ≤ (a*b)^2 := by
    by_cases az : a = 0
    · subst a
      have z := q (-(b^2+1)*B v w) ((B v w)^2)
      by_contra! bad
      have s : 0 < (B v w)^2 := by nlinarith only [bad]
      nlinarith only [z, sq_nonneg (b * B v w ^ 2), sq_pos_of_pos s]
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero az)
    nlinarith only [q (B v w) (-a^2)]
  exact le_of_sq_le_sq (by rw [sq_abs]; exact d) (mul_nonneg ha hb)

theorem expand (F : Form) (u v w : V) (c d : ℝ) :
    F.B (pair c d u v) w = c*F.B u w + d*F.B v w := by
  have z : F.B (fun _ => 0) w = 0 := by
    have s := F.lin u (fun _ => 0) w 1
    simp only [one_mul, add_zero] at s
    linarith
  have h := F.lin v (fun _ => 0) w d
  simp only [add_zero,z] at h
  exact (F.lin u (fun i => d*v i) w c).trans (by rw [h])

theorem seminorm (F : Form) (u v : V) (c d a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : F.B u u ≤ a^2) (hv : F.B v v ≤ b^2) :
    F.B (pair c d u v) (pair c d u v) ≤ (|c| * a + |d| * b)^2 := by
  rw [expand, F.sym u, F.sym v, expand, expand, F.sym v u]
  have p : c*d*F.B u v ≤ |c| * |d| * (a*b) := by
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (cs F.pos u v a b ha hb hu hv) (by positivity)
  have h1 := mul_le_mul_of_nonneg_left hu (sq_nonneg c)
  have h2 := mul_le_mul_of_nonneg_left hv (sq_nonneg d)
  have ta := sq_abs c
  have tb := sq_abs d
  rw [add_sq, mul_pow, mul_pow, ta, tb]
  linarith only [h1,h2,p]

theorem coeff (F : Form) (u v y : V) (c d a m x : ℝ)
    (hy : y = pair c d u v) (hm : 0 ≤ m) (hx : 0 ≤ x)
    (hu : F.B u u = a^2) (hv : F.B v v ≤ x^2) (hmv : F.B y y ≤ m^2) :
    a*|c| ≤ m+x*|d| := by
  have eq : pair 1 (-d) y v = pair c 0 u v := by
    subst y
    funext i
    simp [pair]
  have p := seminorm F y v 1 (-d) m x hm hx hmv hv
  rw [eq, expand, F.sym u, expand, hu, abs_one, abs_neg] at p
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_abs]
  nlinarith only [p]


theorem angle (F : Form) (u v : V) (x t : ℝ)
    (hu : ip u u = 1) (hv : ip v v = 1)
    (hx : 0 ≤ x) (ht : 0 ≤ t) (he : F.B v v ≤ x^2)
    (ha : 1 - F.B u u ≤ t^2) : |ip u v| ≤ x + t := by
  have c := cs F.pos u v 1 x (by norm_num) hx (by
    have := diag F.sub u
    change 0 ≤ ip u u - F.B u u at this
    linarith) he
  have d := cs F.sub u v t 1 ht (by norm_num) (by
    rwa [hu]) (by
    linarith [diag F.pos v])
  change |ip u v - F.B u v| ≤ t * 1 at d
  rw [abs_le] at c d ⊢
  constructor <;> linarith

theorem span (u v y : V) (hu : ip u u = 1) (hv : ip v v = 1)
    (h : |ip u v| < 1) : ∃ c d, y = pair c d u v := by
  have q : (u 0*v 1-u 1*v 0)^2 = 1 - (ip u v)^2 := by
    calc
      _ = ip u u * ip v v - (ip u v)^2 := by simp only [ip,Fin.sum_univ_two]; ring
      _ = _ := by rw [hu,hv,one_mul]
  have nz : u 0*v 1-u 1*v 0 ≠ 0 := by
    intro z
    rw [z] at q
    nlinarith only [q, sq_abs (ip u v), abs_nonneg (ip u v),h]
  refine ⟨(y 0*v 1-y 1*v 0)/(u 0*v 1-u 1*v 0),
    (u 0*y 1-u 1*y 0)/(u 0*v 1-u 1*v 0), ?_⟩
  funext i
  fin_cases i <;> simp only [pair,Fin.zero_eta,Fin.mk_one,div_mul_eq_mul_div,← add_div] <;>
    apply (eq_div_iff nz).2 <;> ring

theorem eliminate (a b u v c d m H : ℝ)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (hv : 0 ≤ v) (hc : 0 ≤ c) (hm : 0 ≤ m)
    (h1 : a*c ≤ m+v*d) (h2 : b*d ≤ m+u*c) (h : H ≤ a*b-u*v) :
    H*c ≤ m*(1+v) := by
  linarith only [mul_le_mul_of_nonneg_right h hc, mul_le_mul_of_nonneg_left h1 hb,
    mul_le_mul_of_nonneg_left h2 hv,mul_le_mul_of_nonneg_left hb1 hm]

theorem variance (u v x t p : ℝ) (hx : 0 ≤ x) (he : 2*x = u+v)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 ≤ p)
    (h1 : p ≤ u+t) (h2 : p ≤ v+t) :
    (1+v)^2+(1+u)^2+2*p*(1+v)*(1+u) ≤ 2*(1+x+t)*(1+x)^2 := by
  let d := (u-v)/2
  have eu : u = x+d := by unfold d; linarith
  have ev : v = x-d := by unfold d; linarith
  have h : |d| ≤ x+t-p := by rw [abs_le]; constructor <;> linarith
  have g : |d| ≤ (1+x)^2 := by rw [abs_le]; constructor <;> nlinarith
  have k := mul_le_mul_of_nonneg_left g (abs_nonneg d)
  rw [← sq,sq_abs] at k
  rw [eu,ev]
  linarith only [k,mul_le_mul_of_nonneg_right h (sq_nonneg (1+x)),
    mul_nonneg hp (sq_nonneg d)]

theorem weighted (u v y : V) (c d p m H x z : ℝ)
    (hy : y = pair c d u v) (h1 : ip u u = 1) (h2 : ip v v = 1) (h3 : ip y y = 1)
    (hp : p = |ip u v|) (hH : 0 ≤ H)
    (hc : H*|c| ≤ m*(1+z)) (hd : H*|d| ≤ m*(1+x)) :
    H^2 ≤ m^2*((1+z)^2+(1+x)^2+2*p*(1+z)*(1+x)) := by
  have e : ip y y = c^2 * ip u u + d^2 * ip v v + 2*c*d*ip u v := by
    rw [hy]; simp only [ip,Fin.sum_univ_two,pair]; ring
  rw [h1,h2,h3] at e
  have a : c*d*ip u v ≤ |c| * |d| * p := by
    simpa only [hp,abs_mul] using le_abs_self (c*d*ip u v)
  have f : 1 ≤ |c|^2+|d|^2+2*|c| * |d| * p := by
    rw [sq_abs,sq_abs]
    linarith
  have c0 : 0 ≤ H*|c| := by positivity
  have d0 : 0 ≤ H*|d| := by positivity
  have p0 : 0 ≤ p := hp.symm ▸ abs_nonneg _
  linarith only [mul_le_mul_of_nonneg_left f (sq_nonneg H),
    mul_self_le_mul_self c0 hc,mul_self_le_mul_self d0 hd,
    mul_le_mul_of_nonneg_right (mul_le_mul hc hd d0 (c0.trans hc)) p0]


theorem ratio (P K Y w r z : ℝ) (hK : 0 < K) (hP : 0 ≤ P) (hw : 0 ≤ w)
    (hr : r ≤ 1) (hrw : r*(1+w) ≤ 1+z) (hk : K ≤ P*w) (hz : z*K ≤ Y*w) :
    r*(P+K) ≤ P+Y := by
  by_cases e : K ≤ Y
  · linarith only [e,mul_le_mul_of_nonneg_right hr (show 0 ≤ P+K by positivity)]
  have h : r*(1+w)*K ≤ K+Y*w := by
    linarith only [hz,mul_le_mul_of_nonneg_right hrw hK.le]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (1+w)*K by positivity)
  linarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge e)) (sub_nonneg.mpr hk),
    mul_le_mul_of_nonneg_right h (show 0 ≤ P+K by positivity)]

theorem combine (x t H s R m b : ℝ)
    (hx : 0 ≤ x) (hu : x ≤ 1/3) (ht : 0 ≤ t)
    (hH : H = 1-x^2-4*t^2/7) (hp : 0 < H)
    (hs : 0 ≤ s) (hf : s*(1+x^2)^2 ≤ 1-t^2/2)
    (hr : 2*R ≤ 1) (hrm : 2*R*(1+m^2) ≤ 1+b^2)
    (hm : H^2 ≤ 2*(1+x+t)*(1+x)^2*m^2)
    (hb : H*b ≤ 2*x*(1+x)*m) (hb0 : 0 ≤ b) :
    s*R ≤ 81/200 := by
  let P := 2*(1+x+t)*(1+x)^2
  let Y := 4*x^2*(1+x)^2
  have p0 : 0 < P := by unfold P; positivity
  have h : b^2*H^2 ≤ Y*m^2 := by
    unfold Y
    linarith only [mul_self_le_mul_self (mul_nonneg hp.le hb0) hb]
  have g := ratio P (H^2) Y (m^2) (2*R) (b^2) (by positivity) p0.le (sq_nonneg m)
    hr hrm hm h
  have f : 100*(1-t^2/2)*(P+Y) ≤ 81*(1+x^2)^2*(P+H^2) := by
    unfold P Y
    rw [hH]
    linarith only [OAMD.Asymmetry.scalar x t hx hu ht]
  have y0 : 0 ≤ Y := by unfold Y; positivity
  apply le_of_mul_le_mul_right _ (show 0 < (1+x^2)^2*(P+H^2) by positivity)
  linarith only [f,mul_le_mul_of_nonneg_right g (show 0 ≤ s*(1+x^2)^2 by positivity),
    mul_le_mul_of_nonneg_right hf (show 0 ≤ P+Y by positivity)]


theorem forward (x z w a b s t : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (he : 2*x = z+w) (ha : a^2 ≤ 1) (hb : b^2 ≤ 1)
    (hs : 81/100 < s) (ht : 0 ≤ t) (ht2 : t^2 = 1-(a*b)^2)
    (eq : s*(1+z^2)*(1+w^2) = (1+a^2)*(1+b^2)/4) :
    s*(1+x^2)^2 ≤ 1-t^2/2 ∧ x ≤ 1/3 ∧ t ≤ 5/8 ∧ 0 < 1-x^2-4*t^2/7 := by
  have l : (1+x^2)^2 ≤ (1+z^2)*(1+w^2) := by
    have wx : w = 2*x-z := by linarith
    rw [wx]
    linarith only [mul_nonneg (show 0 ≤ 1-x^2 by nlinarith) (sq_nonneg (z-x)),
      sq_nonneg ((z-x)^2)]
  have h : s*(1+x^2)^2 ≤ 1-t^2/2 := by
    linarith only [eq,ht2,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),
      mul_le_mul_of_nonneg_left l (show 0 ≤ s by linarith)]
  have g := (mul_lt_mul_of_pos_right hs (show 0 < (1+x^2)^2 by positivity)).trans_le h
  have u : x ≤ 1/3 := by
    have : (1+x^2)^2 ≤ (10/9:ℝ)^2 := by linarith [sq_nonneg t]
    have : 1+x^2 ≤ (10/9:ℝ) := le_of_sq_le_sq this (by norm_num)
    nlinarith
  have k : t^2 < 19/50 := by linarith only [g,sq_nonneg x,sq_nonneg (x^2)]
  exact ⟨h,u,by nlinarith,by nlinarith⟩

theorem det (x z w a b t : ℝ) (he : 2*x = z+w) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (ht1 : t ≤ 5/8) (ht2 : t^2 = 1-(a*b)^2) :
    1-x^2-4*t^2/7 ≤ a*b - z*w := by
  have h : 3/4 ≤ a*b := by nlinarith only [ht,ht1,ht2,mul_nonneg ha hb]
  have k : a*b ≤ 1 := by nlinarith only [ht2,sq_nonneg t]
  have l : z*w ≤ x^2 := by
    rw [show w = 2*x-z by linarith]
    nlinarith [sq_nonneg (z-x)]
  linarith only [ht2,l,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]

theorem geometry (F G J : Form) (u v y : V) (x z w a b t m q H : ℝ)
    (hu : ip u u = 1) (hv : ip v v = 1) (hy : ip y y = 1)
    (hx : 0 ≤ x) (hx1 : x ≤ 1/3) (he : 2*x = z+w)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha1 : a^2 ≤ 1) (hb1 : b^2 ≤ 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 5/8) (ht2 : t^2 = 1-(a*b)^2)
    (hH : H = 1-x^2-4*t^2/7) (hp : 0 < H)
    (hm : 0 ≤ m) (hF : F.B u u = a^2) (hG : G.B v v = b^2)
    (hf : F.B v v ≤ w^2) (hg : G.B u u ≤ z^2)
    (hf' : F.B y y ≤ m^2) (hg' : G.B y y ≤ m^2)
    (hj : J.B u u ≤ z^2) (hj' : J.B v v ≤ w^2) (hQ : J.B y y = q^2) :
    H^2 ≤ 2*(1+x+t)*(1+x)^2*m^2 ∧ H*q ≤ 2*x*(1+x)*m := by
  have aw := angle F u v w t hu hv hw ht hf (by
    rw [hF,ht2]; linarith only [mul_le_mul_of_nonneg_left hb1 (sq_nonneg a)])
  have az := angle G v u z t hv hu hz ht hg (by
    rw [hG,ht2]; linarith only [mul_le_mul_of_nonneg_left ha1 (sq_nonneg b)])
  rw [show ip v u = ip u v by simp only [ip,Fin.sum_univ_two]; ring] at az
  obtain ⟨c,d,h⟩ := span u v y hu hv (by linarith)
  have h' : y = pair d c v u := by rw [h]; funext i; simp [pair,add_comm]
  have f := coeff F u v y c d a m w h hm hw hF hf hf'
  have g := coeff G v u y d c b m z h' hm hz hG hg hg'
  have l : H ≤ a*b-z*w := hH.trans_le (det x z w a b t he ha hb ht ht1 ht2)
  have hc := eliminate a b z w |c| |d| m H hb (by nlinarith) hw (abs_nonneg c) hm f g l
  have hd := eliminate b a w z |d| |c| m H ha (by nlinarith) hz (abs_nonneg d) hm g f
    (by linarith only [l])
  constructor
  · have e := weighted u v y c d |ip u v| m H z w h hu hv hy rfl hp.le hc hd
    have k := variance z w x t |ip u v| hx he hz hw (abs_nonneg _) az aw
    linarith only [e,mul_le_mul_of_nonneg_left k (sq_nonneg m)]
  · have k := seminorm J u v c d z w hz hw hj hj'
    rw [← h,hQ] at k
    have j := le_of_sq_le_sq k (by positivity)
    have e : z*w ≤ x^2 := by
      rw [show w = 2*x-z by linarith]
      nlinarith [sq_nonneg (z-x)]
    linarith only [mul_le_mul_of_nonneg_left j hp.le,mul_le_mul_of_nonneg_right hc hz,
      mul_le_mul_of_nonneg_right hd hw,congrArg (fun r => r*m) he,
      mul_le_mul_of_nonneg_right e hm]


theorem upper (F : Form) (u : V) (hu : ip u u = 1) : F.B u u ≤ 1 := by
  have h := diag F.sub u
  change 0 ≤ ip u u - F.B u u at h
  linarith

set_option maxHeartbeats 1200000 in
theorem triangle (F G J : Form) (u v y : V) (e f : ℝ)
    (hu : ip u u = 1) (hv : ip v v = 1) (hy : ip y y = 1)
    (he : e ≤ 1) (hf : f ≤ 1)
    (hj : J.B u u ≤ e) (hg : G.B u u ≤ e)
    (hj' : J.B v v ≤ f) (hh : F.B v v ≤ f) :
    ((1+F.B u u)/(2*(1+e))) * ((1+G.B v v)/(2*(1+f))) *
      ((1+J.B y y)/(2*(1+max (J.B y y) (max (F.B y y) (G.B y y))))) ≤ 81/200 := by
  have ep := (diag J.pos u).trans hj
  have fp := (diag J.pos v).trans hj'
  have up := diag F.pos u
  have vp := diag G.pos v
  have yp := diag J.pos y
  let s := ((1+F.B u u)/(2*(1+e))) * ((1+G.B v v)/(2*(1+f)))
  let M := max (F.B y y) (G.B y y)
  let R := (1+J.B y y)/(2*(1+max (J.B y y) M))
  change s*R ≤ 81/200
  have mp : 0 ≤ M := (diag F.pos y).trans (le_max_left _ _)
  have xp : 0 ≤ max (J.B y y) M := yp.trans (le_max_left _ _)
  have sp : 0 ≤ s := by unfold s; positivity
  have rp : 0 ≤ R := by unfold R; positivity
  have rt : 2*R*(1+max (J.B y y) M) = 1+J.B y y := by
    unfold R; field_simp
  have r1 : 2*R ≤ 1 := by
    by_contra! bad
    linarith only [rt,bad, le_max_left (J.B y y) M,
      mul_le_mul_of_nonneg_right bad.le xp]
  by_cases hs : s ≤ 81/100
  · linarith only [hs,mul_le_mul_of_nonneg_left r1 sp]
  let a := Real.sqrt (F.B u u)
  let b := Real.sqrt (G.B v v)
  let m := Real.sqrt M
  let q := Real.sqrt (J.B y y)
  let z := Real.sqrt e
  let w := Real.sqrt f
  let x := (z+w)/2
  let t := Real.sqrt (1-(a*b)^2)
  have aa : a^2 = F.B u u := Real.sq_sqrt up
  have bb : b^2 = G.B v v := Real.sq_sqrt vp
  have mm : m^2 = M := Real.sq_sqrt mp
  have qq : q^2 = J.B y y := Real.sq_sqrt yp
  have zz : z^2 = e := Real.sq_sqrt ep
  have ww : w^2 = f := Real.sq_sqrt fp
  have ha := aa.trans_le (upper F u hu)
  have hb := bb.trans_le (upper G v hv)
  have tt : t^2 = 1-(a*b)^2 := by
    apply Real.sq_sqrt
    linarith only [ha,mul_le_mul_of_nonneg_left hb (sq_nonneg a)]
  have tp : 0 ≤ t := Real.sqrt_nonneg _
  have zp : 0 ≤ z := Real.sqrt_nonneg _
  have wp : 0 ≤ w := Real.sqrt_nonneg _
  have x0 : 0 ≤ x := by unfold x; positivity
  have xe : 2*x = z+w := by unfold x; ring
  have xu : x ≤ 1 := by nlinarith only [xe,he,hf,zz,ww,sq_nonneg (z-1),sq_nonneg (w-1)]
  obtain ⟨sf,x1,t1,hp⟩ := forward x z w a b s t x0 xu xe ha hb (lt_of_not_ge hs) tp tt (by
    rw [aa,bb,zz,ww]; unfold s; field_simp; norm_num)
  obtain ⟨mh,qh⟩ := geometry F G J u v y x z w a b t m q _ hu hv hy x0 x1 xe zp wp
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ha hb tp t1 tt rfl hp (Real.sqrt_nonneg _)
    aa.symm bb.symm (ww.symm ▸ hh) (zz.symm ▸ hg)
    (mm.symm ▸ le_max_left _ _) (mm.symm ▸ le_max_right _ _)
    (zz.symm ▸ hj) (ww.symm ▸ hj') qq.symm
  apply combine x t _ s R m q x0 x1 tp rfl hp sp sf r1 _ mh qh (Real.sqrt_nonneg _)
  rw [mm,qq]
  linarith only [rt,mul_le_mul_of_nonneg_left (le_max_right (J.B y y) M) rp]

end
end OAMD.Direction

namespace OAMD.Opt
noncomputable section
open OAMD.Gram Finset
abbrev V := Fin 2 → ℝ
abbrev I := Fin 4
abbrev Forms := I → OAMD.Direction.Form

def basis0 : V := fun i => if i = 0 then 1 else 0
def basis1 : V := fun i => if i = 1 then 1 else 0

theorem plane (F : OAMD.Direction.Form) (x : V) :
    F.B x x = (x 0)^2 * F.B basis0 basis0 +
      2 * (x 0*x 1) * F.B basis0 basis1 + (x 1)^2 * F.B basis1 basis1 := by
  have ex : OAMD.Direction.pair (x 0) (x 1) basis0 basis1 = x := by
    funext i
    fin_cases i <;> simp [OAMD.Direction.pair,basis0,basis1]
  have e := OAMD.Direction.expand F basis0 basis1 x (x 0) (x 1)
  rw [ex,F.sym basis0 x,F.sym basis1 x] at e
  have t (v : V) := OAMD.Direction.expand F basis0 basis1 v (x 0) (x 1)
  have a := t basis0
  have b := t basis1
  rw [ex,F.sym basis1 basis0] at a
  rw [ex] at b
  rw [e,a,b]
  ring

theorem singular (F : Forms) (x : I → V) (b : I → ℝ) :
    ∃ c : I → ℝ, (∃ j, c j ≠ 0) ∧
      ∀ i : I, ∑ j, ((F i).B (x j) (x j)/b j)*c j = 0 := by
  let v : I → Fin 3 → ℝ := fun j k =>
    if k = 0 then (x j 0)^2/b j else if k = 1 then (x j 0*x j 1)/b j else (x j 1)^2/b j
  obtain ⟨c,hc,hn⟩ := dependence v (by decide)
  refine ⟨c,hn,?_⟩
  intro i
  have h (k : Fin 3) : ∑ j, c j * v j k = 0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using
      congrFun hc k
  calc
    _ = (∑ j, c j * v j 0) * (F i).B basis0 basis0 +
          (∑ j, c j * v j 1) * (2*(F i).B basis0 basis1) +
          (∑ j, c j * v j 2) * (F i).B basis1 basis1 := by
      rw [sum_mul,sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [plane]
      norm_num [v,div_eq_mul_inv]
      ring
    _ = 0 := by rw [h,h,h]; ring

theorem four (F : Forms) (x : I → V) (s q t : I → ℝ)
    (hs : ∀ i, (F i).B (x i) (x i) ≤ s i)
    (hq : ∀ i, 0 ≤ q i)
    (hl : ∀ i, q i < (F i).B (x i) (x i))
    (hoff : ∀ i j, i ≠ j → (F i).B (x j) (x j) ≤ q j)
    (he : ∀ i, t i = ((s i + (F i).B (x i) (x i))/2)/(s i+q i)) :
    ∏ i, t i ≤ 1/4 := by
  let b := fun i => (F i).B (x i) (x i)
  have bp (i) : 0 < b i := (hq i).trans_lt (hl i)
  have sp (i) : 0 < s i := (bp i).trans_le (hs i)
  have h := OAMD.Dependence.bound (fun i j => (F i).B (x j) (x j)/b j)
    (fun j => q j/b j) (fun j => div_nonneg (hq j) (bp j).le)
    (fun i j => div_nonneg (OAMD.Direction.diag (F i).pos _) (bp j).le)
    (fun i => div_self (bp i).ne')
    (fun i j ne => div_le_div_of_nonneg_right (hoff i j ne) (bp j).le)
    (singular F x b)
  have r (i) : t i ≤ 1/(1+q i/b i) := by
    have e := stepFraction (bp i) (hs i) (hq i) (hl i).le
    rw [div_pow,Real.sq_sqrt (hq i),Real.sq_sqrt (bp i).le] at e
    rw [he]
    exact e
  have nn (i) : 0 ≤ t i := by
    rw [he]
    change 0 ≤ ((s i+b i)/2)/(s i+q i)
    have := bp i
    have := sp i
    have := hq i
    positivity
  have m := Finset.prod_le_prod₀ (s := univ) (fun i _ => nn i) (fun i _ => r i)
  rw [prod_div_distrib,prod_const_one] at m
  exact m.trans (one_div_le_one_div_of_le (by norm_num) h)



end
end OAMD.Opt

namespace OAMD.Omit
noncomputable section
open OAMD.Gram OAMD.Opt Finset
variable {N : ℕ}
structure System (N : ℕ) where
  formAt : Fin N → OAMD.Direction.Form
  miss : Fin N → Fin N → Prop
  single : ∀ i j k, miss i j → miss i k → j = k
  no1 : ∀ i, ¬miss i i
  no2 : ∀ i j, miss i j → ¬miss j i

/-- One step of a walk: a weight `r` and a unit vector that satisfies every comparison
that is not omitted. -/
structure Edge (F : System N) (i j : (Fin N)) (r : ℝ) : Prop where
  pos : 0 ≤ r
  data : ∃ v : V, dot v v = 1 ∧ ∀ k, ¬F.miss i k →
    2*r*(1+(F.formAt k).B v v) ≤ 1+(F.formAt j).B v v

variable {F : System N} {i j k l : (Fin N)} {a b c d w : ℝ}

theorem half (e : Edge F i j a) (h : ¬F.miss i j) : a ≤ 1/2 := by
  obtain ⟨v,_,g⟩ := e.data
  have p := OAMD.Direction.diag (F.formAt j).pos v
  apply le_of_mul_le_mul_right _ (show 0 < 1+(F.formAt j).B v v by positivity)
  linarith only [g j h]

theorem follows (e : Edge F i j a) (h : 1/2 < a) : F.miss i j := by
  by_contra hn
  exact h.not_ge (half e hn)

theorem unitCap (e : Edge F i j a) : a ≤ 1 := by
  obtain ⟨v,h,g⟩ := e.data
  have ne := F.no1 i
  linarith only [g i ne,OAMD.Direction.upper (F.formAt j) v h,
    mul_nonneg e.pos (OAMD.Direction.diag (F.formAt i).pos v)]

def Fast (F : System N) (j : (Fin N)) (a : ℝ) :=
  1/2 < a ∧ ∃ v : V, dot v v = 1 ∧ ∀ k, k ≠ j →
    2*a*(1+(F.formAt k).B v v) ≤ 1+(F.formAt j).B v v

theorem fast (e : Edge F i j a) (h : 1/2 < a) : Fast F j a := by
  obtain ⟨v,hv,g⟩ := e.data
  exact ⟨h,v,hv,fun k ne => g k fun h' => ne (F.single _ _ _ h' (follows e h))⟩

/-- For good steps with distinct destinations the product of three weights is at most `(4/5)^3`
and the product of four weights is at most `1/4`. -/
theorem productBound {m : ℕ} (hm : m = 3 ∨ m = 4)
    (F : System N) (j : Fin m → (Fin N)) (inj : Function.Injective j)
    (r : Fin m → ℝ) (h : ∀ i, Fast F (j i) (r i)) :
    ∏ i, r i ≤ if m = 3 then (4/5:ℝ)^3 else 1/4 := by
  let x := fun i => Classical.choose (h i).2
  have hx (i) : dot (x i) (x i) = 1 := (Classical.choose_spec (h i).2).1
  let G := fun i => F.formAt (j i)
  let b := fun i => (G i).B (x i) (x i)
  let q := fun i => (1+b i)/(2*r i)-1
  have rp (i) : 0 < r i := by linarith only [(h i).1]
  have off (i k) (ne : i ≠ k) : (G i).B (x k) (x k) ≤ q k := by
    have g := (Classical.choose_spec (h k).2).2 (j i) (inj.ne ne)
    unfold q
    rw [le_sub_iff_add_le,le_div_iff₀ (by have := rp k; positivity)]
    change 2*r k*(1+(G i).B (x k) (x k)) ≤ 1+b k at g
    linarith only [g]
  have qp (i) : 0 ≤ q i := by
    obtain ⟨k,ne⟩ : ∃ k : Fin m, k ≠ i := by
      by_cases hi : i.val = 0
      · exact ⟨⟨1,by omega⟩,by intro e; simp [← e] at hi⟩
      exact ⟨⟨0,by omega⟩,by intro e; simp [← e] at hi⟩
    exact (OAMD.Direction.diag (G k).pos _).trans (off k i ne)
  have bs (i) : b i ≤ 1 := OAMD.Direction.upper (G i) _ (hx i)
  have eq (i) : r i = ((1+b i)/2)/(1+q i) := by
    rw [eq_div_iff (by have := qp i; positivity)]
    unfold q
    have := rp i
    field_simp
    ring
  have lt (i) : q i < b i := by
    have g := (h i).1
    rw [eq,lt_div_iff₀ (by have := qp i; positivity)] at g
    linarith
  have bp (i) := (qp i).trans_lt (lt i)
  rcases hm with rfl|rfl
  · let H := fun v i => (G i).B v (x i) / Real.sqrt (b i)
    have lin (u v : V) (c : ℝ) (i) :
        H (fun k => c*u k + v k) i = c*H u i + H v i := by
      unfold H
      rw [(G i).lin]
      ring
    have diag (i) : H (x i) i ^ 2 = b i := by
      change (b i / Real.sqrt (b i))^2 = b i
      rw [div_pow,Real.sq_sqrt (bp i).le]
      have := bp i
      field_simp
    have o (i k) (ne : i ≠ k) : H (x k) i ^ 2 ≤ q k := by
      unfold H
      rw [div_pow,Real.sq_sqrt (bp i).le,div_le_iff₀ (bp i)]
      exact (cauchy (G i).pos _ _).trans (mul_le_mul_of_nonneg_right (off i k ne) (bp i).le)
    have le (i) : r i ≤ 1/(1+(Real.sqrt (q i)/Real.sqrt (b i))^2) :=
      (eq i).trans_le (stepFraction (bp i) (bs i) (qp i) (lt i).le)
    have z := pairing (by decide) (by decide) x H lin b q r bp qp diag o rp le
    norm_num at z ⊢
    exact z
  · exact OAMD.Opt.four G x (fun _ => 1) q r bs qp lt off eq



def shortFree (F : System N) :=
  ∀ i j k, F.miss i j → F.miss j k → ¬F.miss k i

theorem unique3 (free : shortFree F) (h : F.miss i j) (g : F.miss j k) :
    i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ ¬F.miss k i ∧ ¬F.miss k j ∧ ¬F.miss k k := by
  refine ⟨?_,?_,?_,free _ _ _ h g,F.no2 _ _ g,F.no1 _⟩
  · exact fun e => F.no1 j (e ▸ h)
  · exact fun e => F.no1 k (e ▸ g)
  · exact fun e => F.no2 i j h (e ▸ g)

theorem two (e : Edge F i j a) (f : Edge F j i b) : a*b ≤ 1/2 := by
  by_cases h : 1/2 < a
  · have k : ¬F.miss j i := F.no2 _ _ (follows e h)
    linarith only [half f k,mul_le_mul_of_nonneg_right (unitCap e) f.pos]
  linarith only [le_of_not_gt h,mul_le_mul_of_nonneg_left (unitCap f) e.pos]

/-- Two good steps followed by a return step that tests all three modes: at most `81/200`. -/
theorem wedge (free : shortFree F) (e : Edge F i j a) (f : Edge F j k b) (g : Edge F k i c)
    (ha : 1/2 < a) (hb : 1/2 < b) : a*b*c ≤ 81/200 := by
  obtain ⟨ij,jk,ki,ni,nj,nk⟩ := unique3 free (follows e ha) (follows f hb)
  obtain ⟨u,hu,eu⟩ := (fast e ha).2
  obtain ⟨v,hv,ev⟩ := (fast f hb).2
  obtain ⟨y,hy,ey⟩ := g.data
  let z := max ((F.formAt i).B u u) ((F.formAt k).B u u)
  let w := max ((F.formAt i).B v v) ((F.formAt j).B v v)
  let m := max ((F.formAt i).B y y) (max ((F.formAt j).B y y) ((F.formAt k).B y y))
  have p : 0 ≤ z := (OAMD.Direction.diag (F.formAt i).pos u).trans (le_max_left _ _)
  have q : 0 ≤ w := (OAMD.Direction.diag (F.formAt i).pos v).trans (le_max_left _ _)
  have r : 0 ≤ m := (OAMD.Direction.diag (F.formAt i).pos y).trans (le_max_left _ _)
  have xa : a ≤ (1+(F.formAt j).B u u)/(2*(1+z)) := by
    rw [le_div_iff₀ (by positivity),← mul_assoc,mul_comm a]
    unfold z
    rcases max_choice ((F.formAt i).B u u) ((F.formAt k).B u u) with h|h <;> rw [h]
    · exact eu i ij
    · exact eu k jk.symm
  have xb : b ≤ (1+(F.formAt k).B v v)/(2*(1+w)) := by
    rw [le_div_iff₀ (by positivity),← mul_assoc,mul_comm b]
    unfold w
    rcases max_choice ((F.formAt i).B v v) ((F.formAt j).B v v) with h|h <;> rw [h]
    · exact ev i ki.symm
    · exact ev j jk
  have xc : c ≤ (1+(F.formAt i).B y y)/(2*(1+m)) := by
    rw [le_div_iff₀ (by positivity),← mul_assoc,mul_comm c]
    unfold m
    rcases max_choice ((F.formAt i).B y y) (max ((F.formAt j).B y y) ((F.formAt k).B y y)) with h|h <;> rw [h]
    · exact ey i ni
    rcases max_choice ((F.formAt j).B y y) ((F.formAt k).B y y) with h|h <;> rw [h]
    · exact ey j nj
    · exact ey k nk
  exact (mul_le_mul (mul_le_mul xa xb f.pos (e.pos.trans xa)) xc g.pos
    (mul_nonneg (e.pos.trans xa) (f.pos.trans xb))).trans
      (OAMD.Direction.triangle (F.formAt j) (F.formAt k) (F.formAt i) u v y z w hu hv hy
        (max_le (OAMD.Direction.upper _ _ hu) (OAMD.Direction.upper _ _ hu))
        (max_le (OAMD.Direction.upper _ _ hv) (OAMD.Direction.upper _ _ hv))
        (le_max_left _ _) (le_max_right _ _) (le_max_left _ _) (le_max_right _ _))

theorem three (free : shortFree F) (e : Edge F i j a) (f : Edge F j k b) (g : Edge F k i c) :
    a*b*c ≤ 81/200 := by
  have low {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
      (h : x ≤ 1/2) (q : y ≤ 1/2) (r : z ≤ 1) : x*y*z ≤ 81/200 := by
    have t := mul_le_mul h q hy (by norm_num)
    linarith only [t,mul_le_mul_of_nonneg_left r (mul_nonneg hx hy)]
  rcases le_or_gt a (1/2) with A|A <;> rcases le_or_gt b (1/2) with B|B
  · exact low e.pos f.pos A B (unitCap g)
  · rcases le_or_gt c (1/2) with C|C
    · linarith only [low e.pos g.pos A C (unitCap f)]
    · linarith only [wedge free f g e B C]
  · rcases le_or_gt c (1/2) with C|C
    · linarith only [low f.pos g.pos B C (unitCap e)]
    · linarith only [wedge free g e f C A]
  · exact wedge free e f g A B


theorem triple {x y z : (Fin N)} (e : Edge F x j a) (f : Edge F y k b) (g : Edge F z l c)
    (jk : j ≠ k) (kl : k ≠ l) (lj : l ≠ j) :
    a*b*c ≤ (4/5:ℝ)^3 := by
  by_cases A : a ≤ 1/2
  · linarith only [A,mul_le_mul_of_nonneg_left (unitCap f) e.pos,
      mul_le_mul_of_nonneg_left (unitCap g) (mul_nonneg e.pos f.pos)]
  by_cases B : b ≤ 1/2
  · linarith only [B,mul_le_mul_of_nonneg_right (unitCap e) f.pos,
      mul_le_mul_of_nonneg_left (unitCap g) (mul_nonneg e.pos f.pos)]
  by_cases C : c ≤ 1/2
  · have h := mul_le_mul (unitCap e) (unitCap f) f.pos (by norm_num)
    linarith only [C,mul_le_mul_of_nonneg_right h g.pos]
  let J : Fin 3 → (Fin N) := fun n => if n = 0 then j else if n = 1 then k else l
  let r : Fin 3 → ℝ := fun n => if n = 0 then a else if n = 1 then b else c
  have inj : Function.Injective J := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [J,jk,kl,lj,Ne.symm jk,Ne.symm kl,Ne.symm lj]
  have h (n) : Fast F (J n) (r n) := by
    fin_cases n <;> norm_num [J,r]
    · exact fast e (lt_of_not_ge A)
    · exact fast f (lt_of_not_ge B)
    · exact fast g (lt_of_not_ge C)
  have z := productBound (Or.inl rfl) F J inj r h
  simpa [Fin.prod_univ_succ,r,mul_assoc] using z


set_option maxHeartbeats 800000 in
theorem block {o : (Fin N)} (e : Edge F i j a) (f : Edge F j k b) (g : Edge F k l c)
    (h : Edge F l o d) (jk : j ≠ k) (jl : j ≠ l) (jo : j ≠ o)
    (kl : k ≠ l) (ko : k ≠ o) (lo : l ≠ o) : a*b*c*d ≤ 32/125 := by
  by_cases A : a ≤ 1/2
  · linarith only [mul_le_mul (triple f g h kl lo ko.symm) A e.pos (by norm_num)]
  by_cases B : b ≤ 1/2
  · linarith only [mul_le_mul (triple e g h jl lo jo.symm) B f.pos (by norm_num)]
  by_cases C : c ≤ 1/2
  · linarith only [mul_le_mul (triple e f h jk ko jo.symm) C g.pos (by norm_num)]
  by_cases D : d ≤ 1/2
  · linarith only [mul_le_mul (triple e f g jk kl jl.symm) D h.pos (by norm_num)]
  let J : Fin 4 → (Fin N) := fun n => if n = 0 then j else if n = 1 then k else if n = 2 then l else o
  let r : Fin 4 → ℝ := fun n => if n = 0 then a else if n = 1 then b else if n = 2 then c else d
  have inj : Function.Injective J := by
    intro u v
    fin_cases u <;> fin_cases v <;>
      simp [J,jk,jl,jo,kl,ko,lo,Ne.symm jk,Ne.symm jl,Ne.symm jo,Ne.symm kl,Ne.symm ko,Ne.symm lo]
  have hh (n) : Fast F (J n) (r n) := by
    fin_cases n <;> norm_num [J,r]
    · exact fast e (lt_of_not_ge A)
    · exact fast f (lt_of_not_ge B)
    · exact fast g (lt_of_not_ge C)
    · exact fast h (lt_of_not_ge D)
  have z := productBound (Or.inr rfl) F J inj r hh
  simp [Fin.prod_univ_succ,r] at z
  linarith only [z]

inductive Walk (F : System N) : ℕ → (Fin N) → ℝ → Prop
| nil (i : (Fin N)) : Walk F 0 i 1
| cons {n : ℕ} {i j : (Fin N)} {a z : ℝ} : Edge F i j a → Walk F n j z → Walk F (n+1) i (a*z)

theorem walkRange {n z} (p : Walk F n i z) : 0 ≤ z ∧ z ≤ 1 := by
  induction p with
  | nil => norm_num
  | cons e _ ih =>
    exact ⟨mul_nonneg e.pos ih.1,(mul_le_mul (unitCap e) ih.2 ih.1 zero_le_one).trans_eq
      (one_mul _)⟩

theorem splice {n m : ℕ} {x y z : ℝ} (wp : 0 ≤ w) (p : Walk F n i x)
    (h : x*w^3 ≤ w^n) (e : y ≤ w^m) (eq : z = y*x) : z*w^3 ≤ w^(n+m) := by
  rw [eq,mul_assoc,pow_add,mul_comm (w^n)]
  exact mul_le_mul e h (by
    have := (walkRange p).1
    positivity) (by positivity)



theorem consecutive (e : Edge F i j a) (f : Edge F j k b) (g : Edge F k l c) :
    a*b*c ≤ (4/5:ℝ)^3 := by
  by_cases B : b ≤ 1/2
  · linarith only [B,mul_le_mul_of_nonneg_right (unitCap e) f.pos,
      mul_le_mul_of_nonneg_left (unitCap g) (mul_nonneg e.pos f.pos)]
  by_cases C : c ≤ 1/2
  · have h := mul_le_mul (unitCap e) (unitCap f) f.pos (by norm_num)
    linarith only [C,mul_le_mul_of_nonneg_right h g.pos]
  have u := follows f (lt_of_not_ge B)
  have v := follows g (lt_of_not_ge C)
  exact triple e f g (fun eq => F.no1 k (eq ▸ u)) (fun eq => F.no1 l (eq ▸ v))
    (fun eq => F.no2 j k u (eq ▸ v))

def tripleCap (F : System N) (w : ℝ) := ∀ {i j k a b c},
  Edge F i j a → Edge F j k b → Edge F k i c → a*b*c ≤ w^3

set_option maxHeartbeats 1800000 in
theorem priceWalk {n : ℕ} {z : ℝ} (low : 73/100 ≤ w) (wu : w ≤ 1)
    (cap : tripleCap F w) (p : Walk F n i z) : z*w^3 ≤ w^n := by
  have wp : 0 ≤ w := by linarith
  have m1 : 1/2 ≤ w^1 := by rw [pow_one]; linarith
  have m2 : 1/2 ≤ w^2 := by nlinarith
  have m4 : 32/125 ≤ w^4 := by
    exact le_trans (by norm_num : (32:ℝ)/125 ≤ (73/100:ℝ)^4) (pow_le_pow_left₀ (by norm_num) low 4)
  induction n using Nat.strong_induction_on generalizing i z with
  | ind n ih =>
    by_cases short : n ≤ 3
    · have hh := mul_le_mul_of_nonneg_right (walkRange p).2 (pow_nonneg wp 3)
      rw [one_mul] at hh
      exact hh.trans (pow_le_pow_of_le_one wp wu short)
    obtain ⟨s,rfl⟩ : ∃ s, n = s+4 := ⟨n-4,by omega⟩
    cases p with
    | @cons _ _ j a _ e p =>
      cases p with
      | @cons _ _ k b _ f p =>
        cases p with
        | @cons _ _ l c _ g p =>
          cases p with
          | @cons _ _ o d t h rest =>
            have go {u v : ℕ} {j : (Fin N)} {x y : ℝ} (q : Walk F u j x)
                (lt : u < s+4) (len : s+4 = u+v) (bound : y ≤ w^v)
                (eq : a*(b*(c*(d*t))) = y*x) : a*(b*(c*(d*t)))*w^3 ≤ w^(s+4) :=
              (splice wp q (ih u lt q) bound eq).trans_eq (congrArg (w^·) len.symm)
            by_cases jk : j = k
            · subst k
              exact go (.cons e (.cons g (.cons h rest))) (by omega) rfl
                ((half f (F.no1 _)).trans m1) (by ring)
            by_cases jl : j = l
            · subst l
              exact go (.cons e (.cons h rest)) (by omega) rfl ((two f g).trans m2) (by ring)
            by_cases jo : j = o
            · subst o
              exact go (.cons e rest) (by omega) rfl (cap f g h) (by ring)
            by_cases kl : k = l
            · subst l
              exact go (.cons e (.cons f (.cons h rest))) (by omega) rfl
                ((half g (F.no1 _)).trans m1) (by ring)
            by_cases ko : k = o
            · subst o
              exact go (.cons e (.cons f rest)) (by omega) rfl ((two g h).trans m2) (by ring)
            by_cases lo : l = o
            · subst o
              exact go (.cons e (.cons f (.cons g rest))) (by omega) rfl
                ((half h (F.no1 _)).trans m1) (by ring)
            exact go rest (by omega) rfl ((block e f g h jk jl jo kl ko lo).trans m4) (by ring)

theorem normalize (G : OAMD.Direction.Form) (x : V) (s : ℝ) :
    G.B (unitVec x s) (unitVec x s) = G.B x x / s^2 := by
  have l (v : V) : G.B (unitVec x s) v = (1/s)*G.B x v := by
    have h := OAMD.Direction.expand G x x v (1/s) 0
    rw [show OAMD.Direction.pair (1/s) 0 x x = unitVec x s by
      funext i
      simp [OAMD.Direction.pair,unitVec,div_eq_mul_inv,mul_comm]] at h
    simpa using h
  rw [l,G.sym x,l]
  ring

theorem makeEdge (F : System N) (i j : (Fin N)) (x : V) (p : ℝ) (hp : 0 < p)
    (hx : 0 < dot x x)
    (h : ∀ k, ¬F.miss i k → dot x x + (F.formAt k).B x x ≤ p) :
    Edge F i j (((dot x x + (F.formAt j).B x x)/2)/p) := by
  let s := Real.sqrt (dot x x)
  have u : dot (unitVec x s) (unitVec x s) = 1 := by
    rw [dotUnit,show s*s = dot x x from Real.mul_self_sqrt hx.le,div_self hx.ne']
  have b := OAMD.Direction.diag (F.formAt j).pos x
  refine ⟨by positivity,unitVec x s,u,?_⟩
  intro k ne
  rw [normalize,normalize,show s^2 = dot x x from Real.sq_sqrt hx.le]
  field_simp
  exact h k ne

theorem chain (F : System N) (a : ℕ → (Fin N)) (p : ℕ → ℝ) (k : ℕ)
    (hp : ∀ t ≤ k, 0 < p t)
    (h : ∀ t < k, Edge F (a t) (a (t+1)) (p (t+1)/p t)) :
    Walk F k (a 0) (p k / p 0) := by
  induction k generalizing p a with
  | zero =>
    rw [div_self (hp 0 le_rfl).ne']
    exact .nil _
  | succ k ih =>
    have r := ih (fun i => a (i+1)) (fun i => p (i+1))
      (fun t ht => hp (t+1) (by omega)) (fun t ht => h (t+1) (by omega))
    have m : p (k+1)/p 0 = (p 1/p 0)*(p (k+1)/p 1) := by
      have := hp 1 (by omega)
      have := hp 0 (by omega)
      field_simp
    rw [m]
    exact .cons (h 0 (by omega)) r


variable (D : Fin N → Fin N → Prop)
  (single : ∀ i j k, D i j → D i k → j = k)
  (no1 : ∀ i, ¬D i i)
  (no2 : ∀ i j, D i j → ¬D j i)
  (no3 : ∀ i j k, D i j → D j k → ¬D k i)

/-- The squared rates supported by some admissible family for the omission relation `D`. -/
def supported : Set ℝ := { r | 0 ≤ r ∧
  ∃ (F : Fin N → V → V) (B : Fin N → V → V → ℝ),
    ((∀ i, linear (F i)) ∧ (∀ i, form (B i)) ∧ (∀ i, semipos (B i)) ∧
    (∀ i, semipos (rest B i)) ∧
    ∀ i j, ¬ D i j → ∀ x,
     2*(dot (F i x) (F i x) + B j (F i x) (F i x)) ≤ dot x x + B i x x) ∧
    ∀ k : ℕ, ∃ (a : ℕ → Fin N) (x : ℕ → V),
      energy x 0 = 1 ∧ (∀ t, x (t+1) = F (a t) (x t)) ∧ r^k ≤ energy x k }


theorem shortWalk {n : ℕ} {z : ℝ} (wp : 0 < w) (wu : w ≤ 1)
    (small : (∀ i j k, F.miss i j → ¬F.miss j k) ∧ w^2 = 1/2 ∨
             (∀ i j, ¬F.miss i j) ∧ w = 1/2)
    (p : Walk F n i z) : z*w^3 ≤ w^n := by
  induction n using Nat.strong_induction_on generalizing i z with
  | ind n ih =>
    by_cases short : n ≤ 1
    · have hh := mul_le_mul_of_nonneg_right (walkRange p).2 (pow_nonneg wp.le 3)
      rw [one_mul] at hh
      exact hh.trans (pow_le_pow_of_le_one wp.le wu (by omega))
    obtain ⟨s,rfl⟩ : ∃ s, n = s+2 := ⟨n-2,by omega⟩
    cases p with
    | @cons _ _ j a _ e p =>
      cases p with
      | @cons _ _ k b t f rest =>
        have bound : a*b ≤ w^2 := by
          rcases small with ⟨no,eq⟩|⟨no,eq⟩
          · rw [eq]
            by_cases h : 1/2 < a
            · linarith only [half f (no _ _ _ (follows e h)),
                mul_le_mul_of_nonneg_right (unitCap e) f.pos]
            linarith only [le_of_not_gt h,mul_le_mul_of_nonneg_left (unitCap f) e.pos]
          · rw [eq,sq]
            exact mul_le_mul (half e (no _ _)) (half f (no _ _)) f.pos (by norm_num)
        exact splice wp.le rest (ih s (by omega) rest) bound (by ring)

def rule (D : Fin N → Fin N → Prop) (w : ℝ) :=
  w = 4/5 ∨ ((∀ i j k, D i j → D j k → ¬D k i) ∧ w^3 = 81/200 ∧ 73/100 ≤ w) ∨
    ((∀ i j k, D i j → ¬D j k) ∧ w^2 = 1/2 ∨ (∀ i j, ¬D i j) ∧ w = 1/2)

theorem fromRule (wp : 0 < w) (wu : w ≤ 1) (why : rule F.miss w)
    {n z} (p : Walk F n i z) : z*w^3 ≤ w^n := by
  rcases why with eq|⟨free,cube,low⟩|small
  · subst w
    exact priceWalk (by norm_num) wu (fun e f g => consecutive e f g) p
  · exact priceWalk low wu (fun e f g => (three free e f g).trans_eq cube.symm) p
  · exact shortWalk wp wu small p

include single no1 no2
/-- Finite-time bound for the last four cases, along an arbitrary trajectory. -/
theorem pathBound (wp : 0 < w) (wu : w ≤ 1) (why : rule D w)
    (B : Fin N → V → V → ℝ) (sym : ∀ i, form (B i))
    (hb : ∀ i, semipos (B i)) (hc : ∀ i, semipos (rest B i))
    (a : ℕ → Fin N) (x : ℕ → V) (init : energy x 0 = 1)
    (edge : ∀ t j, ¬D (a t) j →
      2*(energy x (t+1)+B j (x (t+1)) (x (t+1))) ≤ energy x t+B (a t) (x t) (x t))
    (k : ℕ) : energy x (k+1)*w^3 ≤ w^k := by
  let p := price a x B
  let F : System N := ⟨fun i => ⟨B i,(sym i).1,(sym i).2,hb i,hc i⟩,D,single,no1,no2⟩
  have step (t : ℕ) : p (t+1) ≤ energy x (t+1) ∧ energy x (t+1) ≤ p t := by
    have ub : 0 ≤ energy x (t+1) - B (a (t+1)) (x (t+1)) (x (t+1)) := diagPos (hc _) _
    unfold p price
    constructor
    · linarith only [ub]
    · linarith only [edge t _ (no1 (a t)),diagPos (hb (a t)) (x (t+1))]
  have mono : Antitone p := antitone_nat_of_succ_le fun t => (step t).1.trans (step t).2
  have pk : energy x (k+1) ≤ p k := (step k).2
  by_cases l : 0 < p k
  · have hp (t : ℕ) (h : t ≤ k) := l.trans_le (mono h)
    have walk : Walk F k (a 0) (p k / p 0) := by
      apply chain F a p k hp
      intro t ht
      have et : 0 < energy x (t+1) := (hp _ ht).trans_le (step t).1
      apply makeEdge F (a t) (a (t+1)) (x (t+1)) (p t) (hp t ht.le) et
      intro j ne
      change energy x (t+1)+B j (x (t+1)) (x (t+1)) ≤ price a x B t
      unfold price
      linarith only [edge t j ne]
    have h := fromRule wp wu why walk
    rw [div_mul_eq_mul_div,div_le_iff₀ (hp 0 (by omega))] at h
    have p0 : p 0 ≤ 1 := by
      have ub : 0 ≤ energy x 0 - B (a 0) (x 0) (x 0) := diagPos (hc _) _
      unfold p price
      linarith only [init,ub]
    exact (mul_le_mul_of_nonneg_right pk (by positivity)).trans
      (h.trans (mul_le_of_le_one_right (by positivity) p0))
  exact (mul_nonpos_of_nonpos_of_nonneg (pk.trans (le_of_not_gt l))
    (by positivity)).trans (by positivity)

theorem ceiling (wp : 0 < w) (wu : w ≤ 1) (why : rule D w)
    (r : ℝ) (hr : r ∈ supported D) : r ≤ w := by
  by_contra! bad
  have rp := wp.trans bad
  let v := r/w
  have vp : 1 < v := (one_lt_div wp).mpr bad
  let C := r*w^3
  have cp : 0 < C := by unfold C; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (1/((v-1)*C))
  rw [div_lt_iff₀ (mul_pos (sub_pos.mpr vp) cp)] at hk
  obtain ⟨_,M,B,good,run⟩ := hr
  obtain ⟨a,x,h0,hf,he⟩ := run (k+1)
  have edge (t : ℕ) (j) (ne : ¬D (a t) j) :
      2*(energy x (t+1)+B j (x (t+1)) (x (t+1))) ≤ energy x t+B (a t) (x t) (x t) := by
    unfold energy
    rw [hf]
    exact good.2.2.2.2 _ _ ne _
  have est := pathBound D single no1 no2 wp wu why B good.2.1 good.2.2.1 good.2.2.2.1 a x h0 edge k
  have pow : v^k*C ≤ 1 := by
    unfold v C
    rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (pow_pos wp k),one_mul,← mul_assoc,← pow_succ]
    exact (mul_le_mul_of_nonneg_right he (by positivity)).trans est
  have bern := one_add_mul_sub_le_pow (show -1 ≤ v by linarith) k
  nlinarith only [cp,hk,pow,mul_le_mul_of_nonneg_right bern cp.le]


include no3
theorem uniform (hw : 0 ≤ w) (cube : w^3 = 81/200) :
    ∀ r ∈ supported D, r ≤ w := by
  have low : 73/100 ≤ w := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) hw
    rw [cube]
    norm_num
  have wu : w ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by norm_num)
    rw [cube]
    norm_num
  exact ceiling D single no1 no2 (by linarith) wu (Or.inr (Or.inl ⟨no3,cube,low⟩))

end
end OAMD.Omit

namespace OAMD.PathExample
noncomputable section
abbrev V := Fin 2 → ℝ
abbrev I := Fin 4

def ip (x y : V) := ∑ j, x j*y j
def psd (b : V → V → ℝ) :=
  ∀ x y r t, 0 ≤ r^2*b x x + 2*r*t*b x y + t^2*b y y

def u := Real.sqrt (1/3)
def w := Real.sqrt (2/3)
def v (i : I) : V := fun j =>
  if i = 1 then (if j = 0 then u else w)
  else if i = 2 then (if j = 0 then u else -w)
  else if j = 0 then 1 else 0
def c (i : I) : ℝ := if i = 0 then 1/3 else if i = 3 then 0 else 1
def g (i : I) : ℝ :=
  if i = 0 then 3/5 else if i = 1 then 9/10 else if i = 2 then 3/4 else 0
def nxt (i : I) : I := if i = 0 then 1 else if i = 1 then 2 else 0
def B (i : I) (x y : V) := c i * ip (v i) x * ip (v i) y
def F (i : I) (x : V) : V := fun k => Real.sqrt (g i) * ip (v i) x * v (nxt i) k

theorem unit (i : I) : ip (v i) (v i) = 1 := by
  have h : u*u = 1/3 := Real.mul_self_sqrt (by norm_num)
  have l : w*w = 2/3 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;> norm_num [ip,Fin.sum_univ_two,v,h,l]

theorem weights (i : I) : 0 ≤ c i ∧ c i ≤ 1 ∧ 0 ≤ g i := by
  fin_cases i <;> norm_num [c,g]

theorem table (i j : I) (h : ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2))) :
    2*g i*(1+c j*(ip (v j) (v (nxt i)))^2) ≤ 1+c i := by
  have h1 : u*u = 1/3 := Real.mul_self_sqrt (by norm_num)
  have h2 : w*w = 2/3 := Real.mul_self_sqrt (by norm_num)
  have h3 : u^2 = 1/3 := by rw [sq,h1]
  fin_cases i <;> fin_cases j <;> norm_num at h <;>
    norm_num [g,c,nxt,v,ip,Fin.sum_univ_two,h1,h2,h3]

theorem project (x : V) (i : I) : ip (v i) x ^ 2 ≤ ip x x := by
  have t : ip x x - ip (v i) x ^ 2 = (v i 0*x 1-v i 1*x 0)^2 := by
    nth_rw 1 [← one_mul (ip x x), ← unit i]
    simp only [ip,Fin.sum_univ_two]
    ring
  exact sub_nonneg.mp (t.symm ▸ sq_nonneg _ : 0 ≤ ip x x - ip (v i) x ^ 2)

theorem semidefinite (i : I) :
    psd (B i) ∧ psd (fun x y => ip x y - B i x y) := by
  have q (x y : V) (r t : ℝ) :
      r^2*B i x x + 2*r*t*B i x y + t^2*B i y y =
        c i * ip (v i) (fun j => r*x j+t*y j)^2 := by
    simp only [B,ip,Fin.sum_univ_two]
    ring
  constructor
  · intro x y r t
    rw [q]
    exact mul_nonneg (weights i).1 (sq_nonneg _)
  · intro x y r t
    let z : V := fun j => r*x j+t*y j
    have e : ip z z = r^2*ip x x + 2*r*t*ip x y + t^2*ip y y := by
      simp only [ip,z,Fin.sum_univ_two]
      ring
    have f : c i * ip (v i) z^2 ≤ ip z z :=
      (mul_le_of_le_one_left (sq_nonneg _) (weights i).2.1).trans (project z i)
    rw [e] at f
    change c i * ip (v i) (fun j => r*x j+t*y j)^2 ≤ _ at f
    rw [← q] at f
    linarith only [f]

theorem mix (x y : V) (a : ℝ) :
    ip x (fun k => a*y k) = a*ip x y := by
  simp only [ip,Fin.sum_univ_two]
  ring

theorem scale (x : V) (a : ℝ) :
    ip (fun k => a*x k) (fun k => a*x k) = a^2*ip x x := by
  simp only [ip,Fin.sum_univ_two]
  ring

theorem comparison (i j : I) (h : ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2))) (x : V) :
    2*(ip (F i x) (F i x) + B j (F i x) (F i x)) ≤ ip x x+B i x x := by
  have p := mul_le_mul_of_nonneg_right (table i j h) (sq_nonneg (ip (v i) x))
  have e : (Real.sqrt (g i)*ip (v i) x)^2 = g i * (ip (v i) x)^2 := by
    rw [mul_pow,Real.sq_sqrt (weights i).2.2]
  unfold B F
  rw [scale, unit, mix]
  rw [show c j * (Real.sqrt (g i) * ip (v i) x * ip (v j) (v (nxt i))) *
       (Real.sqrt (g i) * ip (v i) x * ip (v j) (v (nxt i))) =
       c j * (Real.sqrt (g i) * ip (v i) x)^2 * ip (v j) (v (nxt i))^2 by ring, e]
  nlinarith only [p, project x i]

def mode (t : ℕ) : I := if t%3 = 0 then 1 else if t%3 = 1 then 2 else 0

theorem cycle (t : ℕ) : mode (t+1) = nxt (mode t) ∧
    g (mode (t+2))*g (mode (t+1))*g (mode t) = 81/200 := by
  rcases show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega with h|h|h
  · have a : (t+1)%3=1 := by omega
    have b : (t+2)%3=2 := by omega
    norm_num [mode,nxt,g,h,a,b]
  · have a : (t+1)%3=2 := by omega
    have b : (t+2)%3=0 := by omega
    norm_num [mode,nxt,g,h,a,b]
  · have a : (t+1)%3=0 := by omega
    have b : (t+2)%3=1 := by omega
    norm_num [mode,nxt,g,h,a,b]

def amp : ℕ → ℝ
  | 0 => 1
  | t+1 => Real.sqrt (g (mode t))*amp t
def state (t : ℕ) : V := fun k => amp t * v (mode t) k

theorem step (t : ℕ) : state (t+1) = F (mode t) (state t) := by
  funext k
  unfold F state
  rw [mix,unit,mul_one,amp,(cycle t).1]

theorem energy (t : ℕ) : ip (state t) (state t) = amp t ^ 2 := by
  unfold state
  rw [scale,unit,mul_one]

theorem growth (t : ℕ) : amp (t+1)^2 = g (mode t)*amp t^2 := by
  rw [amp,mul_pow,Real.sq_sqrt (weights _).2.2]

theorem horizon (r : ℝ) (hp : 0 ≤ r) (hu : r ≤ 3/4) (hr : r^3 = 81/200) :
    ∀ k : ℕ, r^k ≤ amp k^2
  | 0 => by norm_num [amp]
  | 1 => by rw [growth 0]; norm_num [mode,g,amp]; linarith
  | 2 => by
    rw [growth 1, growth 0]
    have q := pow_le_pow_left₀ hp hu 2
    norm_num [mode,g,amp]
    linarith
  | k+3 => by
    rw [pow_add,hr,growth (k+2),growth (k+1),growth k]
    have h := mul_le_mul_of_nonneg_left (horizon r hp hu hr k) (by norm_num : (0:ℝ) ≤ 81/200)
    rw [← mul_assoc, ← mul_assoc, (cycle k).2]
    linarith


variable {N : ℕ}

def label (a b c i : Fin N) : I :=
  if i = a then 0 else if i = b then 1 else if i = c then 2 else 3

theorem lift (D : Fin N → Fin N → Prop) (a b c : Fin N)
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (hab : D a b) (hbc : D b c) (i j : Fin N) (test : ¬ D i j) :
    ¬ ((label a b c i = 0 ∧ label a b c j = 1) ∨
       (label a b c i = 1 ∧ label a b c j = 2)) := by
  have z (k : Fin N) : (label a b c k = 0 → k = a) ∧
      (label a b c k = 1 → k = b) ∧ (label a b c k = 2 → k = c) := by
    by_cases x : k = a
    · simp [label,x]
    by_cases y : k = b
    · simp [label,y,ab.symm]
    by_cases q : k = c
    · simp [label,q,ca,bc.symm]
    simp [label,x,y,q]
  rintro (⟨x,y⟩|⟨x,y⟩)
  · exact test (by rw [(z i).1 x,(z j).2.1 y]; exact hab)
  · exact test (by rw [(z i).2.1 x,(z j).2.2 y]; exact hbc)

/-- Two composable omissions, no closed walk of length at most three: the value `(81/200)^(1/3)`. -/
theorem exactPath (D : Fin N → Fin N → Prop)
    (single : ∀ i j k, D i j → D i k → j = k)
    (no1 : ∀ i, ¬D i i) (no2 : ∀ i j, D i j → ¬D j i)
    (no3 : ∀ i j k, D i j → D j k → ¬D k i)
    (path : ∃ i j k, D i j ∧ D j k) :
    ∃ r ∈ OAMD.Omit.supported D, r^3 = 81/200 ∧
      ∀ s ∈ OAMD.Omit.supported D, s ≤ r := by
  obtain ⟨a,b,d,hab,hbd⟩ := path
  have ab : a ≠ b := fun e => no1 b (e ▸ hab)
  have bd : b ≠ d := fun e => no1 d (e ▸ hbd)
  have da : d ≠ a := fun e => no2 a b hab (e ▸ hbd)
  let L := label a b d
  let word (t : ℕ) := if t%3 = 0 then b else if t%3 = 1 then d else a
  have code (t : ℕ) : L (word t) = mode t := by
    by_cases x : t%3 = 0
    · simp [L,word,x,label,mode,ab.symm]
    by_cases y : t%3 = 1
    · simp [L,word,y,label,mode,da,bd.symm]
    simp [L,word,x,y,label,mode]
  obtain ⟨r,h,eq⟩ := intermediate_value_Icc (f := fun x : ℝ => x^3)
    (by norm_num : (0:ℝ) ≤ 3/4) (continuous_id.pow 3).continuousOn
    (show (81/200:ℝ) ∈ Set.Icc ((0:ℝ)^3) ((3/4:ℝ)^3) by constructor <;> norm_num)
  change r^3 = 81/200 at eq
  refine ⟨r,⟨h.1,fun i => F (L i),fun i => B (L i),⟨?_,?_,
    fun i => (semidefinite (L i)).1,fun i => (semidefinite (L i)).2,
    fun i j ht => comparison (L i) (L j) (lift D a b d ab bd da hab hbd i j ht)⟩,?_⟩,
    eq,OAMD.Omit.uniform D single no1 no2 no3 h.1 eq⟩
  · intro i x y s k
    simp only [F,ip,Fin.sum_univ_two]
    ring
  · intro i
    constructor
    · intro x y
      unfold B
      ring
    · intro x y z s
      simp only [B,ip,Fin.sum_univ_two]
      ring
  · intro k
    refine ⟨word,state,?_,?_,?_⟩
    · exact (energy 0).trans (by rw [amp,one_pow])
    · intro t
      change state (t+1) = F (L (word t)) (state t)
      rw [code,step]
    · exact (horizon r h.1 h.2 eq k).trans_eq (energy k).symm

end
end OAMD.PathExample

namespace OAMD.Realize
noncomputable section
open OAMD.Gram OAMD.Omit
abbrev V := Fin 2 → ℝ
variable {N : ℕ}

/-- No admissible family supports a squared rate above one. -/
theorem capOne (D : Fin N → Fin N → Prop) (hn : 2 ≤ N)
    (single : ∀ i j k, D i j → D i k → j = k) (r : ℝ) (hr : r ∈ supported D) :
    r ≤ 1 := by
  obtain ⟨_,M,B,good,run⟩ := hr
  obtain ⟨a,x,h0,hf,he⟩ := run 1
  let u : Fin N := ⟨0,by omega⟩
  let v : Fin N := ⟨1,by omega⟩
  obtain ⟨j,test⟩ : ∃ j, ¬D (a 0) j := by
    by_cases z : D (a 0) u
    · refine ⟨v,fun h => ?_⟩
      have p := congrArg Fin.val (single _ _ _ z h)
      exact Nat.zero_ne_one p
    exact ⟨u,z⟩
  have cmp := good.2.2.2.2 _ _ test (x 0)
  rw [← hf] at cmp
  have top : 0 ≤ dot (x 0) (x 0) - B (a 0) (x 0) (x 0) :=
    diagPos (good.2.2.2.1 _) _
  unfold energy at h0 he
  rw [pow_one] at he
  linarith only [top,cmp,he,h0,diagPos (good.2.2.1 j) (x 1)]

theorem project (u x : V) (hu : dot u u ≤ 1) : dot u x ^ 2 ≤ dot x x := by
  have e : dot u u * dot x x - dot u x^2 = (u 0*x 1-u 1*x 0)^2 := by
    simp only [dot,Fin.sum_univ_two]
    ring
  have nn : 0 ≤ dot x x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  linarith only [e,sq_nonneg (u 0*x 1-u 1*x 0),mul_le_mul_of_nonneg_right hu nn]

def amp (g : Fin N → ℝ) (a : ℕ → Fin N) : ℕ → ℝ
  | 0 => 1
  | k+1 => Real.sqrt (g (a k)) * amp g a k

theorem powers (g : Fin N → ℝ) (a : ℕ → Fin N) (r : ℝ)
    (pos : ∀ i, 0 ≤ g i) (first : r ≤ g (a 0))
    (two : ∀ k, r^2 ≤ g (a (k+1))*g (a k)) (k : ℕ) :
    r^k ≤ amp g a k ^ 2 := by
  have step (i : ℕ) : amp g a (i+1)^2 = g (a i)*amp g a i^2 := by
    rw [amp,mul_pow,Real.sq_sqrt (pos _)]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => norm_num [amp]
    | 1 => simpa [step,amp,Real.sq_sqrt (pos _)] using first
    | k+2 =>
      rw [step,step,← mul_assoc,pow_add,mul_comm (r^k)]
      exact (mul_le_mul_of_nonneg_left (ih k (by omega)) (sq_nonneg r)).trans
        (mul_le_mul_of_nonneg_right (two k) (sq_nonneg _))

/-- Rank-one families from unit directions. -/
theorem build (D : Fin N → Fin N → Prop) (r : ℝ) (hr : 0 ≤ r)
    (v y : Fin N → V) (g : Fin N → ℝ) (a : ℕ → Fin N)
    (hv : ∀ i, dot (v i) (v i) ≤ 1) (hy : ∀ i, dot (y i) (y i) ≤ 1)
    (pos : ∀ i, 0 ≤ g i)
    (table : ∀ i j, ¬D i j → g i * (1 + dot (v j) (y i)^2) ≤ 1)
    (active : ∀ t, dot (v (a t)) (v (a t)) = 1)
    (next : ∀ t, y (a t) = v (a (t+1)))
    (first : r ≤ g (a 0)) (two : ∀ k, r^2 ≤ g (a (k+1))*g (a k)) :
    r ∈ supported D := by
  let B (i : Fin N) (x z : V) := dot (v i) x * dot (v i) z
  let F (i : Fin N) (x : V) : V := fun j => Real.sqrt (g i)*dot (v i) x*y i j
  let x (t : ℕ) : V := fun j => amp g a t*v (a t) j
  have lin (u z : V) (s : ℝ) : dot u (fun j => s*z j) = s * dot u z :=
    OAMD.PathExample.mix u z s
  have sqr (u : V) (s : ℝ) : dot (fun j => s*u j) (fun j => s*u j) = s^2*dot u u :=
    OAMD.PathExample.scale u s
  have energyEq (t) : energy x t = amp g a t ^ 2 := by
    unfold energy x
    rw [sqr,active,mul_one]
  refine ⟨hr,F,B,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro i u z s j
    simp only [F,dot,Fin.sum_univ_two]
    ring
  · intro i
    constructor
    · intro u z
      exact mul_comm _ _
    · intro u z w s
      simp only [B,dot,Fin.sum_univ_two]
      ring
  · intro i u z s t
    have h := sq_nonneg (s*dot (v i) u + t*dot (v i) z)
    unfold B
    linarith only [h]
  · intro i u z s t
    have h := project (v i) (fun j => s*u j+t*z j) (hv i)
    simp only [rest,B,dot,Fin.sum_univ_two] at h ⊢
    linarith only [h]
  · intro i j test u
    have e : (Real.sqrt (g i)*dot (v i) u)^2 = g i * dot (v i) u^2 := by
      rw [mul_pow,Real.sq_sqrt (pos _)]
    unfold B F
    rw [sqr,lin,← sq,mul_pow _ (dot (v j) (y i)),e]
    have bound := mul_le_mul_of_nonneg_left (hy i) (pos i)
    have t : g i * dot (y i) (y i) + g i * dot (v j) (y i)^2 ≤ 1 := by
      linarith only [bound,table i j test]
    linarith only [mul_le_mul_of_nonneg_right t (sq_nonneg (dot (v i) u)),project (v i) u (hv i)]
  · intro k
    refine ⟨a,x,?_,?_,(powers g a r pos first two k).trans_eq (energyEq k).symm⟩
    · rw [energyEq,amp,one_pow]
    · intro t
      funext j
      unfold x F
      rw [lin,active,mul_one,amp,next]

end
end OAMD.Realize

namespace OAMD.Realize
noncomputable section
open OAMD.Gram OAMD.Omit
variable {N : ℕ}

def X : V := fun i => if i = 0 then 1 else 0
def Y : V := fun i => if i = 0 then 0 else 1
def Z : V := fun _ => 0

theorem oneLabel (D : Fin N → Fin N → Prop) (a : Fin N) (r : ℝ)
    (hp : 0 ≤ r) (hu : r ≤ 1) (self : ¬D a a → r ≤ 1/2) :
    r ∈ supported D := by
  let v := fun i => if i = a then X else Z
  let g := fun i => if i = a then r else 0
  have small (i) : dot (v i) (v i) ≤ 1 := by
    by_cases h : i = a <;> norm_num [v,X,Z,dot,h,Fin.sum_univ_two]
  apply build D r hp v v g (fun _ => a) small small
  · intro i
    unfold g
    split <;> simp [hp]
  · intro i j ne
    by_cases h : i = a
    · subst i
      by_cases k : j = a
      · subst j
        norm_num [g,v,X,dot,Fin.sum_univ_two]
        linarith only [self ne]
      simpa [g,v,k,X,Z,dot,Fin.sum_univ_two] using hu
    simp [g,h]
  · intro t
    norm_num [v,X,dot,Fin.sum_univ_two]
  · intro t
    rfl
  · simp [g]
  · intro t
    simp [g,sq]

theorem pair (D : Fin N → Fin N → Prop) (a b : Fin N) (ab : a ≠ b)
    (arc : D a b) (r : ℝ) (hp : 0 ≤ r) (hu : r ≤ 1)
    (back : ¬D b a → r^2 ≤ 1/2) :
    r ∈ supported D := by
  let v (i) := if i = a then X else if i = b then Y else Z
  let y (i) := if i = a then Y else if i = b then X else Z
  let g (i) := if i = a then (1:ℝ) else if i = b then r^2 else 0
  let word (t : ℕ) := if t%2 = 0 then a else b
  apply build D r hp v y g word
  · intro i
    unfold v
    split_ifs <;> norm_num [X,Y,Z,dot,Fin.sum_univ_two]
  · intro i
    unfold y
    split_ifs <;> norm_num [X,Y,Z,dot,Fin.sum_univ_two]
  · intro i
    unfold g
    split_ifs <;> positivity
  · have cap : r^2 ≤ 1 := by nlinarith
    intro i j ne
    by_cases h : i = a
    · subst i
      have k : j ≠ b := fun e => ne (e.symm ▸ arc)
      by_cases l : j = a <;> norm_num [g,v,y,X,Y,Z,k,l,dot,Fin.sum_univ_two]
    by_cases h' : i = b
    · subst i
      by_cases k : j = a
      · subst j
        norm_num [g,v,y,h,X,dot,Fin.sum_univ_two]
        linarith only [back ne]
      by_cases l : j = b <;>
        simpa [g,v,y,h,k,l,X,Y,Z,dot,Fin.sum_univ_two] using cap
    simp [g,h,h']
  · intro t
    by_cases h : t%2 = 0 <;> norm_num [word,v,h,ab.symm,X,Y,dot,Fin.sum_univ_two]
  · intro t
    by_cases h : t%2 = 0
    · have k : (t+1)%2 ≠ 0 := by omega
      simp [word,h,k,v,y,ab.symm]
    have k : (t+1)%2 = 0 := by omega
    simp [word,h,k,v,y,ab.symm]
  · simpa [word,g] using hu
  · intro t
    by_cases h : t%2 = 0
    · have k : (t+1)%2 ≠ 0 := by omega
      simp [word,h,k,g,ab.symm]
    have k : (t+1)%2 = 0 := by omega
    simp [word,h,k,g,ab.symm]

end
end OAMD.Realize

namespace OAMD.Realize
noncomputable section
open OAMD.Gram OAMD.Omit
variable {N : ℕ}

def P : V := fun i => if i = 0 then -1/2 else Real.sqrt 3 / 2
def Q : V := fun i => if i = 0 then -1/2 else -Real.sqrt 3 / 2

theorem tri (D : Fin N → Fin N → Prop) (a b c : Fin N)
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (e : D a b) (f : D b c) (h : D c a) :
    (4/5:ℝ) ∈ supported D := by
  let v (i) := if i = a then X else if i = b then P else if i = c then Q else Z
  let y (i) := if i = a then P else if i = b then Q else if i = c then X else Z
  let g (i) := if i = a ∨ i = b ∨ i = c then (4/5:ℝ) else 0
  let word (t : ℕ) := if t%3 = 0 then a else if t%3 = 1 then b else c
  have rt : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have rp : (Real.sqrt 3)^2 = 3 := by rw [sq,rt]
  have px : dot P P = 1 := by
    norm_num [dot,P,Fin.sum_univ_two]
    linarith only [rp]
  have qx : dot Q Q = 1 := by
    norm_num [dot,Q,Fin.sum_univ_two]
    linarith only [rp]
  have pq : dot P Q = -1/2 := by
    norm_num [dot,P,Q,Fin.sum_univ_two]
    linarith only [rp]
  have qp : dot Q P = -1/2 := by
    norm_num [dot,P,Q,Fin.sum_univ_two]
    linarith only [rp]
  have xx : dot X X = 1 := by norm_num [X,dot,Fin.sum_univ_two]
  have zz : dot Z Z = 0 := by norm_num [Z,dot,Fin.sum_univ_two]
  have gw (t) : g (word t) = 4/5 := by
    unfold word
    split_ifs <;> simp [g]
  apply build D (4/5) (by norm_num) v y g word
  · intro i
    unfold v
    split_ifs <;> norm_num [xx,px,qx,zz]
  · intro i
    unfold y
    split_ifs <;> norm_num [xx,px,qx,zz]
  · intro i
    unfold g
    split <;> norm_num
  · intro i j ne
    by_cases A : i = a
    · subst i
      have k : j ≠ b := fun t => ne (t.symm ▸ e)
      simp only [g,y,v,k,ite_true,ite_false,true_or]
      split_ifs <;> norm_num [qp] <;> norm_num [dot,Fin.sum_univ_two,X,Z,P]
    by_cases B : i = b
    · subst i
      have k : j ≠ c := fun t => ne (t.symm ▸ f)
      simp only [g,y,v,k,A,ite_true,ite_false,true_or,false_or]
      split_ifs <;> norm_num [pq] <;> norm_num [dot,Fin.sum_univ_two,X,Z,Q]
    by_cases C : i = c
    · subst i
      have k : j ≠ a := fun t => ne (t.symm ▸ h)
      simp only [g,y,v,k,A,B,ite_true,ite_false,false_or]
      split_ifs <;> norm_num [dot,Fin.sum_univ_two,X,Z,P,Q]
    simp [g,A,B,C]
  · intro t
    unfold word
    split_ifs <;> simp [v,ab.symm,ca,bc.symm,xx,px,qx]
  · intro t
    rcases show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega with r|r|r
    · have s : (t+1)%3=1 := by omega
      simp [word,r,s,v,y,ab.symm]
    · have s : (t+1)%3=2 := by omega
      simp [word,r,s,v,y,ab.symm,ca,bc.symm]
    · have s : (t+1)%3=0 := by omega
      simp [word,r,s,v,y,ca,bc.symm]
  · exact (gw 0).ge
  · intro t
    rw [gw,gw,sq]

end
end OAMD.Realize

namespace OAMD.Realize
noncomputable section
open OAMD.Omit
variable {N : ℕ}

/-- The predicted value, by cases on the omission relation. -/
def answer (D : Fin N → Fin N → Prop) (r : ℝ) : Prop := by
  classical
  exact if ∃ i j, D i j ∧ D j i then r = 1
    else if ∃ i j k, D i j ∧ D j k ∧ D k i then r = 4/5
    else if ∃ i j k, D i j ∧ D j k then r^3 = 81/200
    else if ∃ i j, D i j then r^2 = 1/2
    else r = 1/2

/-- Main theorem: the predicted value is supported and is the largest supported squared rate. -/
theorem classification (hn : 2 ≤ N) (D : Fin N → Fin N → Prop)
    (single : ∀ i j k, D i j → D i k → j = k) :
    ∃ r ∈ supported D, answer D r ∧ ∀ s ∈ supported D, s ≤ r := by
  classical
  by_cases two : ∃ i j, D i j ∧ D j i
  · have ans : answer D 1 := by simp [answer,two]
    obtain ⟨i,j,h,k⟩ := two
    refine ⟨1,?_,ans,capOne D hn single⟩
    by_cases eq : i = j
    · subst j
      exact oneLabel D i 1 (by norm_num) le_rfl (fun g => (g h).elim)
    exact pair D i j eq h 1 (by norm_num) le_rfl (fun g => (g k).elim)
  have no1 (i) : ¬ D i i := fun h => two ⟨i,i,h,h⟩
  have no2 (i j) (e : D i j) : ¬ D j i := fun h => two ⟨i,j,e,h⟩
  by_cases three : ∃ i j k, D i j ∧ D j k ∧ D k i
  · have ans : answer D (4/5) := by unfold answer; rw [ite_eq_right two,ite_eq_left three]
    obtain ⟨i,j,k,e,f,g⟩ := three
    have neq {i j} (e : D i j) : i ≠ j := fun u => no1 j (u ▸ e)
    exact ⟨4/5,tri D i j k (neq e) (neq f) (neq g) e f g,ans,
      ceiling D single no1 no2 (by norm_num) (by norm_num) (Or.inl rfl)⟩
  have no3 (i j k) (e : D i j) (f : D j k) : ¬D k i :=
    fun g => three ⟨i,j,k,e,f,g⟩
  by_cases path : ∃ i j k, D i j ∧ D j k
  · obtain ⟨r,s,c,u⟩ := OAMD.PathExample.exactPath D single no1 no2 no3 path
    exact ⟨r,s,by unfold answer; rw [ite_eq_right two,ite_eq_right three,ite_eq_left path]; exact c,u⟩
  have noP (i j k) (e : D i j) : ¬D j k := fun f => path ⟨i,j,k,e,f⟩
  by_cases arc : ∃ i j, D i j
  · let r := Real.sqrt (1/2)
    have eq : r^2 = 1/2 := Real.sq_sqrt (by norm_num)
    have pos : 0 < r := Real.sqrt_pos.2 (by norm_num)
    have cap : r ≤ 1 := by nlinarith
    have ans : answer D r := by
      unfold answer
      rw [ite_eq_right two,ite_eq_right three,ite_eq_right path,ite_eq_left arc]
      exact eq
    obtain ⟨i,j,e⟩ := arc
    have ij : i ≠ j := fun u => no1 j (u ▸ e)
    exact ⟨r,pair D i j ij e r pos.le cap (fun _ => eq.le),ans,
      ceiling D single no1 no2 pos cap (Or.inr (Or.inr (Or.inl ⟨noP,eq⟩)))⟩
  have no (i j) : ¬D i j := fun e => arc ⟨i,j,e⟩
  exact ⟨1/2,oneLabel D ⟨0,by omega⟩ (1/2) (by norm_num) (by norm_num) (fun _ => le_rfl),
    by unfold answer; rw [ite_eq_right two,ite_eq_right three,ite_eq_right path,ite_eq_right arc],
    ceiling D single no1 no2 (by norm_num) (by norm_num) (Or.inr (Or.inr (Or.inr ⟨no,rfl⟩)))⟩

end
end OAMD.Realize

namespace OAMD.Asymmetry

/-- The same inequality as `scalar` for `t ≤ 5/8`, by the short argument printed in the paper. -/
theorem byHand (x t : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1/3) (ht : 0 ≤ t) (hv : t ≤ 5/8) :
    0 ≤ 81 * (1 + x^2)^2 * (2 * (1 + x + t) * (1 + x)^2 + (1 - x^2 - 4*t^2/7)^2)
      - 100 * (1 - t^2/2) * (2 * (1 + x + t) + 4*x^2) * (1 + x)^2 := by
  have e0 : 0 ≤ 1 - 3*x := by linarith
  let g := 43 - 71*x - 46*x^2 - 138*x^3 - 9*x^4 - 27*x^5
  let l := 2*(1+3*x)*(19+9*x^2)
  have key : 0 ≤ (1-3*x)*(g - l*t) + (7+192*x)*t^2 := by
    rcases le_total x (1/10) with small|large
    · have x2 : x^2 ≤ (1/10)^2 := pow_le_pow_left₀ hx small 2
      have x3 : x^3 ≤ (1/10)^3 := pow_le_pow_left₀ hx small 3
      have x4 : x^4 ≤ (1/10)^4 := pow_le_pow_left₀ hx small 4
      have x5 : x^5 ≤ (1/10)^5 := pow_le_pow_left₀ hx small 5
      have hg : 35 ≤ g := by unfold g; linarith
      have hl : l ≤ 2*(13/10)*(191/10) := by
        unfold l
        exact mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
      have hlt : l*t ≤ 2*(13/10)*(191/10)*(5/8) := mul_le_mul hl hv ht (by norm_num)
      have : 0 ≤ g - l*t := by linarith
      positivity
    · have hg : 43 - 307/3*x ≤ g := by
        have h : g - (43 - 307/3*x) = x*(1-3*x)*(94/3 + 48*x + 6*x^2 + 9*x^3) := by
          unfold g; ring
        have : 0 ≤ x*(1-3*x)*(94/3 + 48*x + 6*x^2 + 9*x^3) := by positivity
        linarith
      have hl : l^2 ≤ (40*(1+3*x))^2 := by
        apply pow_le_pow_left₀ (by unfold l; positivity)
        unfold l
        nlinarith
      have cube : (1-3*x)*(1+3*x)^2 ≤ 32/27 := by
        have : 32/27 - (1-3*x)*(1+3*x)^2 = (3*x-1/3)^2*(3*x+5/3) := by ring
        have : 0 ≤ (3*x-1/3)^2*(3*x+5/3) := by positivity
        linarith
      have low : 2524 ≤ 4*(43-307/3*x)*(7+192*x) := by nlinarith
      have disc : (1-3*x)*l^2 ≤ 4*g*(7+192*x) := by
        have a := mul_le_mul_of_nonneg_left hl e0
        have b := mul_le_mul_of_nonneg_right hg (show 0 ≤ 4*(7+192*x) by positivity)
        linarith
      have sq := sq_nonneg (2*(7+192*x)*t - (1-3*x)*l)
      have m := mul_nonneg e0 (sub_nonneg.mpr disc)
      apply nonneg_of_mul_nonneg_right _ (show 0 < 4*(7+192*x) by positivity)
      linarith
  have rest : 0 ≤ t^2*(3/7+94*x+115/7*x^2+308*x^3+2048/7*x^4+648/7*x^6)
      + 100*(1+x)^2*t^3 + 1296/49*(1+x^2)^2*t^4 := by positivity
  have h := mul_nonneg (sq_nonneg (1+x)) key
  have eq : 81 * (1 + x^2)^2 * (2 * (1 + x + t) * (1 + x)^2 + (1 - x^2 - 4*t^2/7)^2)
      - 100 * (1 - t^2/2) * (2 * (1 + x + t) + 4*x^2) * (1 + x)^2 =
      (1+x)^2*((1-3*x)*(g - l*t) + (7+192*x)*t^2) +
      (t^2*(3/7+94*x+115/7*x^2+308*x^3+2048/7*x^4+648/7*x^6)
      + 100*(1+x)^2*t^3 + 1296/49*(1+x^2)^2*t^4) := by
    unfold g l; ring
  rw [eq]
  exact add_nonneg h rest

end OAMD.Asymmetry

namespace OAMD.Realize
noncomputable section
open OAMD.Gram OAMD.Omit
variable {N : ℕ}

/-- With at least two modes, every mode keeps at least one comparison. -/
theorem tested (hn : 2 ≤ N) (D : Fin N → Fin N → Prop)
    (single : ∀ i j k, D i j → D i k → j = k) (i : Fin N) : ∃ j, ¬D i j := by
  by_cases z : D i ⟨0, by omega⟩
  · exact ⟨⟨1, by omega⟩, fun h =>
      Nat.zero_ne_one (congrArg Fin.val (single _ _ _ z h))⟩
  · exact ⟨_, z⟩

/-- Finite-time bound in all five cases: `|x (k+1)|^2 * r^3 ≤ r^k` for the predicted value `r`,
along every trajectory from a unit vector, whatever the number of modes. -/
theorem finite (hn : 2 ≤ N) (D : Fin N → Fin N → Prop)
    (single : ∀ i j k, D i j → D i k → j = k) (r : ℝ) (hr : 0 ≤ r) (ans : answer D r)
    (B : Fin N → V → V → ℝ) (sym : ∀ i, form (B i))
    (hb : ∀ i, semipos (B i)) (hc : ∀ i, semipos (rest B i))
    (a : ℕ → Fin N) (x : ℕ → V) (init : energy x 0 = 1)
    (edge : ∀ t j, ¬D (a t) j →
      2*(energy x (t+1)+B j (x (t+1)) (x (t+1))) ≤ energy x t+B (a t) (x t) (x t))
    (k : ℕ) : energy x (k+1)*r^3 ≤ r^k := by
  classical
  unfold answer at ans
  by_cases two : ∃ i j, D i j ∧ D j i
  · rw [ite_eq_left two] at ans
    subst ans
    have mono (t : ℕ) : energy x (t+1) ≤ energy x t := by
      obtain ⟨j,hj⟩ := tested hn D single (a t)
      have h1 := diagPos (hb j) (x (t+1))
      have h2 : 0 ≤ energy x t - B (a t) (x t) (x t) := diagPos (hc (a t)) (x t)
      linarith [edge t j hj]
    simpa using (antitone_nat_of_succ_le mono (Nat.zero_le (k+1))).trans init.le
  rw [ite_eq_right two] at ans
  have no1 (i) : ¬ D i i := fun h => two ⟨i,i,h,h⟩
  have no2 (i j) (e : D i j) : ¬ D j i := fun h => two ⟨i,j,e,h⟩
  have go (wp : 0 < r) (wu : r ≤ 1) (why : rule D r) : energy x (k+1)*r^3 ≤ r^k :=
    pathBound D single no1 no2 wp wu why B sym hb hc a x init edge k
  by_cases three : ∃ i j k, D i j ∧ D j k ∧ D k i
  · rw [ite_eq_left three] at ans
    exact go (by rw [ans]; norm_num) (by rw [ans]; norm_num) (Or.inl ans)
  rw [ite_eq_right three] at ans
  by_cases path : ∃ i j k, D i j ∧ D j k
  · rw [ite_eq_left path] at ans
    have low : 73/100 ≤ r := by
      apply le_of_pow_le_pow_left₀ (n := 3) (by decide) hr
      rw [ans]; norm_num
    have up : r ≤ 1 := by
      apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by norm_num)
      rw [ans]; norm_num
    exact go (by linarith) up
      (Or.inr (Or.inl ⟨fun i j k e f g => three ⟨i,j,k,e,f,g⟩,ans,low⟩))
  rw [ite_eq_right path] at ans
  by_cases arc : ∃ i j, D i j
  · rw [ite_eq_left arc] at ans
    have up : r ≤ 1 := by nlinarith
    have pos : 0 < r := lt_of_le_of_ne hr (by rintro rfl; norm_num at ans)
    exact go pos up (Or.inr (Or.inr (Or.inl ⟨fun i j k e f => path ⟨i,j,k,e,f⟩,ans⟩)))
  rw [ite_eq_right arc] at ans
  exact go (by rw [ans]; norm_num) (by rw [ans]; norm_num)
    (Or.inr (Or.inr (Or.inr ⟨fun i j e => arc ⟨i,j,e⟩,ans⟩)))

/-- The omitted comparisons are exactly those from each mode to the next one in a cycle of
all `N` modes. -/
theorem cyclic (hn : 2 ≤ N) :
    ∃ r ∈ supported (fun i j : Fin N => j.val = (i.val+1) % N),
      (if N = 2 then r = 1 else if N = 3 then r = 4/5 else r^3 = 81/200) ∧
      ∀ s ∈ supported (fun i j : Fin N => j.val = (i.val+1) % N), s ≤ r := by
  classical
  obtain ⟨r,hr,ans,top⟩ := classification hn (fun i j : Fin N => j.val = (i.val+1) % N)
    (fun i j k h g => Fin.ext (h.trans g.symm))
  refine ⟨r,hr,?_,top⟩
  have next (i j : Fin N) (h : j.val = (i.val+1) % N) :
      j.val = i.val+1 ∨ (i.val+1 = N ∧ j.val = 0) := by
    rcases Nat.lt_or_ge (i.val+1) N with l|l
    · left; rwa [Nat.mod_eq_of_lt l] at h
    · have e : i.val+1 = N := le_antisymm i.isLt l
      right; exact ⟨e, by rw [h,e,Nat.mod_self]⟩
  unfold answer at ans
  by_cases n2 : N = 2
  · subst n2
    rw [ite_eq_left ⟨0,1,rfl,rfl⟩] at ans
    simpa using ans
  rw [ite_eq_right (by
    rintro ⟨i,j,h,g⟩
    have := next i j h
    have := next j i g
    have := i.isLt
    have := j.isLt
    omega)] at ans
  rw [ite_eq_right n2]
  by_cases n3 : N = 3
  · subst n3
    rw [ite_eq_left ⟨0,1,2,rfl,rfl,rfl⟩] at ans
    simpa using ans
  rw [ite_eq_right (by
    rintro ⟨i,j,k,h,g,f⟩
    have := next i j h
    have := next j k g
    have := next k i f
    have := i.isLt
    have := j.isLt
    have := k.isLt
    omega), ite_eq_left ⟨⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,
      (Nat.mod_eq_of_lt (by omega)).symm,(Nat.mod_eq_of_lt (by omega)).symm⟩] at ans
  rw [ite_eq_right n3]
  exact ans

end
end OAMD.Realize
