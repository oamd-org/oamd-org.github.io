import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Order.Compact

namespace OAMD.Quartic

variable {n : ℕ} (x : Fin n → ℝ)

def p (k : ℕ) := ∑ i, x i ^ k

-- This definition uses the power sum form of 24 h₄.
def H := p x 1 ^ 4 + 6 * p x 1 ^ 2 * p x 2 + 3 * p x 2 ^ 2 +
    8 * p x 1 * p x 3 + 6 * p x 4

noncomputable def D := ∑ i, (x i ^ 2 - p x 2 / n)^2
noncomputable def R := ∑ i, (x i ^ 2 + p x 1 * x i - p x 2 / n)^2

theorem certificate (hn : 0 < n) :
    H x - (3 + 6/(n:ℝ)) * p x 2 ^ 2 - 2 * (D x + p x 1 ^ 2 * p x 2) =
      4 * R x + 8/(n:ℝ) * p x 1 ^ 2 * p x 2 + p x 1 ^ 4 := by
  have hD : D x = p x 4 - (2 * (p x 2 / n)) * p x 2 + n * (p x 2 / n)^2 := by
    unfold D
    have ha (i : Fin n) : (x i ^ 2 - p x 2 / n)^2 =
        x i ^ 4 - (2 * (p x 2 / n)) * x i ^ 2 + (p x 2 / n)^2 := by ring
    simp_rw [ha]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  have hR : R x = D x + (2*p x 1)*p x 3 - (2*p x 1*(p x 2/n))*p x 1
      + p x 1 ^ 2 * p x 2 := by
    unfold R
    have ha (i : Fin n) : (x i ^ 2 + p x 1 * x i - p x 2 / n)^2 =
        (x i ^ 2 - p x 2 / n)^2 + (2*p x 1)*x i^3 - (2*p x 1*(p x 2/n))*x i^1
          + p x 1 ^ 2 * x i^2 := by ring
    simp_rw [ha]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rfl
  rw [hR, hD]
  unfold H
  have hne : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem bound (hn : 0 < n) :
    2 * (D x + p x 1 ^ 2 * p x 2) ≤ H x - (3 + 6/(n:ℝ)) * p x 2 ^ 2 := by
  apply sub_nonneg.mp
  rw [certificate x hn]
  have hr : 0 ≤ R x := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hp : 0 ≤ p x 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  positivity

#print axioms certificate
#print axioms bound
end OAMD.Quartic

namespace OAMD.Quartic
variable {n : ℕ} (x : Fin n → ℝ)

theorem equality (hn : 0 < n) :
    H x - (3 + 6/(n:ℝ)) * p x 2 ^ 2 = 2 * (D x + p x 1 ^ 2 * p x 2) ↔
      p x 1 = 0 ∧ ∀ i, x i ^ 2 = p x 2 / n := by
  rw [← sub_eq_zero, certificate x hn]
  constructor
  · intro he
    have hr : 0 ≤ R x := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hp : 0 ≤ p x 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hsum : 0 ≤ 4 * R x + 8/(n:ℝ) * p x 1 ^ 2 * p x 2 := by positivity
    have hz : p x 1 ^ 4 = 0 := by
      apply le_antisymm _ (by positivity)
      linarith only [he,hsum]
    have hs := eq_zero_of_pow_eq_zero hz
    have hR : R x = 0 := by
      rw [hs] at he
      linarith only [he]
    unfold R at hR
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hR
    refine ⟨hs, fun i => ?_⟩
    have hi := hterm i (Finset.mem_univ _)
    rw [hs, zero_mul, add_zero] at hi
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hi)
  · rintro ⟨hs,hx⟩
    have hR : R x = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hs,hx]
      ring
    rw [hs,hR]
    ring

def witness (t : ℕ) : Fin (t+2+t) → ℝ :=
  Fin.addCases (fun _ : Fin (t+2) => (t:ℝ)+1) (fun _ : Fin t => -((t:ℝ)+3))

theorem moment (t k : ℕ) : p (witness t) k =
    ((t:ℝ)+2)*(t+1)^k + t*(-((t:ℝ)+3))^k := by
  unfold p
  rw [Fin.sum_univ_add]
  simp [witness]

theorem residualSum (t : ℕ) :
    (↑(t+2+t) : ℝ) * R (witness t) = 16 := by
  have hs : p (witness t) 1 = 2 := by rw [moment]; ring
  have hu := moment t 2
  unfold R
  rw [hs,hu,Fin.sum_univ_add]
  simp [witness]
  field_simp
  ring

#print axioms equality
#print axioms residualSum
end OAMD.Quartic

namespace OAMD.Quartic

-- Truncated coefficients of product (1 - x_i z)^(-1), degrees 1 to 4.
-- When inserting b, each degree j picks up b times the NEW degree j-1.
def coeff : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ × ℝ × ℝ
  | 0, _ => (0,0,0,0)
  | n+1, x =>
    let a := coeff n (fun i => x i.succ)
    let b := x 0
    let c1 := a.1 + b
    let c2 := a.2.1 + b*c1
    let c3 := a.2.2.1 + b*c2
    (c1,c2,c3,a.2.2.2 + b*c3)

def h4 {n : ℕ} (x : Fin n → ℝ) := (coeff n x).2.2.2

theorem newton (n : ℕ) (x : Fin n → ℝ) :
    (coeff n x).1 = p x 1 ∧
    2*(coeff n x).2.1 = p x 1 ^ 2 + p x 2 ∧
    6*(coeff n x).2.2.1 = p x 1 ^ 3 + 3 * p x 1 * p x 2 + 2 * p x 3 ∧
    24*(coeff n x).2.2.2 = H x := by
  induction n with
  | zero => simp [coeff, H, p]
  | succ n ih =>
    let y : Fin n → ℝ := fun i => x i.succ
    have hp (k : ℕ) : p x k = x 0 ^ k + p y k := by
      unfold p
      rw [Fin.sum_univ_succ]
    obtain ⟨h1,h2,h3,h4'⟩ := ih y
    unfold H at h4' ⊢
    simp only [coeff, hp]
    refine ⟨?_,?_,?_,?_⟩
    · linear_combination h1
    · linear_combination h2 + 2*x 0*h1
    · linear_combination h3 + 3*x 0*h2 + 6*x 0^2*h1
    · linear_combination h4' + 4*x 0*h3 + 12*x 0^2*h2 + 24*x 0^3*h1

theorem stability {n : ℕ} (x : Fin n → ℝ) (hn : 0 < n) :
    2 * (D x + p x 1^2 * p x 2) ≤ 24*h4 x - (3+6/(n:ℝ))*p x 2^2 := by
  unfold h4
  rw [(newton n x).2.2.2]
  exact bound x hn

theorem optimal (c : ℝ) (hc : 2 < c) :
    ∃ (n : ℕ) (x : Fin n → ℝ), 0 < n ∧ Even n ∧
      24*h4 x - (3+6/(n:ℝ))*p x 2^2 < c * (D x + p x 1^2 * p x 2) := by
  have hc' : 0 < c-2 := sub_pos.mpr hc
  obtain ⟨t,ht⟩ := exists_nat_gt (28/(c-2))
  let n := t+2+t
  let x := witness t
  have hn : 0 < n := by unfold n; omega
  have hnr : (0:ℝ) < n := by positivity
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hlarge : 28 < (n:ℝ)*(c-2) := by
    apply (div_lt_iff₀ hc').mp
    exact ht.trans_le (by exact_mod_cast (show t ≤ n by unfold n; omega))
  have hs : p x 1 = 2 := by unfold x; rw [moment]; ring
  have hu : (n:ℝ) ≤ p x 2 := by
    unfold x n
    rw [moment]
    push_cast
    have ht2 : 0 ≤ (t:ℝ)^2 := by positivity
    have ht3 : 0 ≤ (t:ℝ)^3 := by positivity
    linarith [Nat.cast_nonneg (α := ℝ) t]
  have hR : (n:ℝ)*R x = 16 := residualSum t
  have hD : 0 ≤ D x := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have he := certificate x hn
  have hgap : (n:ℝ) * (H x - (3+6/(n:ℝ))*p x 2^2 - 2*(D x+p x 1^2*p x 2))
      ≤ 112*p x 2 := by
    rw [he, hs, mul_add, mul_add, ← mul_assoc _ (4:ℝ), mul_right_comm _ (4:ℝ), hR]
    have cancel : (n:ℝ) * (8 / (n:ℝ) * 2^2 * p x 2) = 32*p x 2 := by field_simp; ring
    rw [cancel]
    linarith only [hu,hn1]
  refine ⟨n,x,hn,⟨t+1, by unfold n; omega⟩,?_⟩
  unfold h4
  rw [(newton n x).2.2.2]
  have hu' := mul_lt_mul_of_pos_right hlarge (show 0 < p x 2 by linarith)
  have hd' := mul_nonneg (mul_pos hnr hc').le hD
  rw [hs] at hgap ⊢
  apply lt_of_mul_lt_mul_left _ hnr.le
  linarith only [hgap,hu',hd']

#print axioms newton
#print axioms stability
#print axioms optimal
end OAMD.Quartic

namespace OAMD.Quartic
theorem stabilityEquality {n : ℕ} (x : Fin n → ℝ) (hn : 0 < n) :
    24*h4 x - (3+6/(n:ℝ))*p x 2^2 = 2*(D x + p x 1^2 * p x 2) ↔
    p x 1 = 0 ∧ ∀ i, x i^2 = p x 2 / n := by
  unfold h4
  rw [(newton n x).2.2.2]
  exact equality x hn

#print axioms stabilityEquality
end OAMD.Quartic

namespace OAMD.Quartic
variable {n : ℕ}

def ordered2 (x : Fin n → ℝ) :=
  ∑ i, ∑ j, if i ≤ j then x i * x j else 0

def ordered3 (x : Fin n → ℝ) :=
  ∑ i, ∑ j, ∑ k, if i ≤ j ∧ j ≤ k then x i * (x j * x k) else 0

def ordered4 (x : Fin n → ℝ) :=
  ∑ i, ∑ j, ∑ k, ∑ l, if i ≤ j ∧ j ≤ k ∧ k ≤ l then
    x i * (x j * (x k * x l)) else 0

theorem indexed (n : ℕ) (x : Fin n → ℝ) :
    (coeff n x).1 = ∑ i, x i ∧
    (coeff n x).2.1 = ordered2 x ∧
    (coeff n x).2.2.1 = ordered3 x ∧ h4 x = ordered4 x := by
  induction n with
  | zero => simp [h4, coeff, ordered2, ordered3, ordered4]
  | succ n ih =>
    obtain ⟨h1,h2,h3,h4'⟩ := ih (fun i => x i.succ)
    unfold h4 at h4' ⊢
    simp only [coeff,h1,h2,h3,h4']
    simp [ordered2,ordered3,ordered4,Fin.sum_univ_succ,Finset.sum_add_distrib,
      Finset.mul_sum,mul_add,mul_ite]
    exact ⟨by ring, by ring, by ring, by ring⟩

#print axioms indexed
end OAMD.Quartic

namespace OAMD.Quartic
variable {n : ℕ} (x : Fin n → ℝ)

def balanced : Prop :=
  ∃ a : ℝ, 0 < a ∧ (∀ i, x i = a ∨ x i = -a) ∧
    (Finset.univ.filter fun i => x i = a).card =
      (Finset.univ.filter fun i => x i = -a).card

private theorem counts (a : ℝ) (ha : 0 < a) (hx : ∀ i, x i = a ∨ x i = -a) :
    p x 1 = 0 ↔
    (Finset.univ.filter fun i => x i = a).card =
      (Finset.univ.filter fun i => x i = -a).card := by
  have hne : a ≠ -a := by linarith
  have hi (i : Fin n) : x i^1 =
      (if x i = a then a else 0) - (if x i = -a then a else 0) := by
    rcases hx i with h|h
    · simp [h,hne]
    · simp [h,Ne.symm hne]
  unfold p
  simp_rw [hi]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,sub_eq_zero,
    mul_left_inj' ha.ne']
  exact Nat.cast_inj

theorem orderedEquality (hn : 0 < n) :
    24*ordered4 x - (3+6/(n:ℝ))*p x 2^2 = 2*(D x + p x 1^2 * p x 2) ↔
    (∀ i, x i = 0) ∨ balanced x := by
  rw [← (indexed n x).2.2.2,stabilityEquality x hn]
  constructor
  · rintro ⟨hs,hx⟩
    by_cases h : ∀ i, x i = 0
    · exact Or.inl h
    push Not at h
    obtain ⟨j,hj⟩ := h
    have ha := abs_pos.mpr hj
    have hval (i : Fin n) : x i = |x j| ∨ x i = -|x j| := by
      apply sq_eq_sq_iff_eq_or_eq_neg.mp
      rw [sq_abs,hx i,hx j]
    exact Or.inr ⟨_,ha,hval,(counts x _ ha hval).mp hs⟩
  · rintro (h|⟨a,ha,hx,hc⟩)
    · simp [p,h]
    have hs (i : Fin n) : x i^2 = a^2 := by
      rcases hx i with h|h <;> simp [h]
    refine ⟨(counts x _ ha hx).mpr hc, fun i => ?_⟩
    unfold p
    simp_rw [hs]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hn' : (n:ℝ) ≠ 0 := by positivity
    field_simp

theorem indexedBound (hn : 0 < n) :
    2*(D x+p x 1^2*p x 2) ≤ 24*ordered4 x - (3+6/(n:ℝ))*p x 2^2 := by
  rw [← (indexed n x).2.2.2]
  exact stability x hn

theorem indexedOptimal (c : ℝ) (hc : 2 < c) :
    ∃ (k : ℕ) (y : Fin k → ℝ), 0 < k ∧ Even k ∧
      24*ordered4 y - (3+6/(k:ℝ))*p y 2^2 < c * (D y + p y 1^2 * p y 2) := by
  obtain ⟨k,y,hk,he,h⟩ := optimal c hc
  rw [(indexed k y).2.2.2] at h
  exact ⟨k,y,hk,he,h⟩

#print axioms orderedEquality
#print axioms indexedBound
#print axioms indexedOptimal
end OAMD.Quartic
-- The inequality with two weights, for all n at once.
namespace OAMD.Quartic

def region (a b : ℝ) : Prop := 0 < 6-a ∧ 0 < 6-b ∧ 16 ≤ (6-a)*(6-b)

def works {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) : Prop :=
  a * D x + b * (p x 1 ^ 2 * p x 2) ≤
    24 * ordered4 x - (3 + 6/(n:ℝ)) * p x 2 ^ 2

theorem sufficient {a b : ℝ} (hab : region a b) {n : ℕ} (hn : 0 < n)
    (x : Fin n → ℝ) : works a b x := by
  have hx (i : Fin n) : 0 ≤
      (2-a)*(x i^2 - p x 2/n)^2 +
      (2-b)*p x 1^2 * x i^2 +
      4*(x i^2+p x 1*x i-p x 2/n)^2 := by
    apply nonneg_of_mul_nonneg_right _ hab.1
    have h₁ := sq_nonneg ((6-a)*(x i^2 - p x 2/n) + 4*p x 1*x i)
    have h₂ := mul_nonneg (sub_nonneg.mpr hab.2.2) (sq_nonneg (p x 1*x i))
    linarith only [h₁,h₂]
  have h := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hx i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum] at h
  change 0 ≤ (2-a)*D x + (2-b)*p x 1^2*p x 2 + 4*R x at h
  unfold works
  rw [← (indexed n x).2.2.2]
  unfold h4
  rw [(newton n x).2.2.2]
  have hu : 0 ≤ p x 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hrest : 0 ≤ 8/(n:ℝ)*p x 1^2*p x 2 + p x 1^4 := by positivity
  linarith only [certificate x hn, h, hrest]

def pair (t : ℝ) (q : ℕ) : Fin (q+2+q) → ℝ :=
  Fin.addCases (fun _ : Fin (q+2) => (q:ℝ)+t) (fun _ : Fin q => -((q:ℝ)+t+2))

private theorem powers (t : ℝ) (q k : ℕ) : p (pair t q) k =
    ((q:ℝ)+2)*(q+t)^k + q*(-((q:ℝ)+t+2))^k := by
  unfold p
  rw [Fin.sum_univ_add]
  simp [pair]

theorem pairGap (t a b : ℝ) (q : ℕ) :
    let x := pair t q
    let n : ℝ := ↑(q+2+q)
    n * (24 * ordered4 x - (3+6/n)*p x 2^2 -
        (a*D x + b*(p x 1^2*p x 2))) =
      4*n*p x 2*((6-a)-8*t+(6-b)*t^2) +
      (-4*(6-a)*(2*t)^2+16*(2*t)^3) + 8*(2*t)^2*p x 2 + n*(2*t)^4 := by
  dsimp only
  rw [← (indexed _ _).2.2.2]
  unfold h4
  rw [(newton _ _).2.2.2]
  have hd : (↑(q+2+q):ℝ)*D (pair t q) =
      4*(↑(q+2+q):ℝ)*p (pair t q) 2-4*(2*t)^2 := by
    unfold D
    rw [powers, Fin.sum_univ_add]
    simp [pair]
    field_simp
    ring
  rw [mul_sub, mul_add, mul_left_comm _ a, hd]
  unfold H
  simp only [powers]
  push_cast
  field_simp
  ring

#print axioms sufficient
#print axioms pairGap
end OAMD.Quartic

namespace OAMD.Quartic

theorem testQuadratic {a b : ℝ}
    (h : ∀ n : ℕ, 0 < n → Even n → ∀ x : Fin n → ℝ, works a b x)
    (t : ℝ) : 0 ≤ (6-a)-8*t+(6-b)*t^2 := by
  by_contra! hp
  let z := -((6-a)-8*t+(6-b)*t^2)
  have hz : 0 < z := neg_pos.mpr hp
  let K := -4*(6-a)*(2*t)^2+16*(2*t)^3
  let B := |K| + 8*(2*t)^2 + (2*t)^4
  obtain ⟨q,hq⟩ := exists_nat_gt (max (1-t) (B/(4*z)))
  let n := q+2+q
  let x := pair t q
  have hn : 0 < n := by unfold n; omega
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hbig : B < (n:ℝ)*(4*z) := by
    apply (div_lt_iff₀ (show 0 < 4*z by positivity)).mp
    exact ((le_max_right _ _).trans_lt hq).trans_le
      (by exact_mod_cast (show q ≤ n by unfold n; omega))
  have hl : 1-t < (q:ℝ) := (le_max_left _ _).trans_lt hq
  have hu : (n:ℝ) ≤ p x 2 := by
    unfold n x
    rw [powers]
    push_cast
    have hl₁ : 1 ≤ ((q:ℝ)+t)^2 := by nlinarith
    have hl₂ : 1 ≤ (-((q:ℝ)+t+2))^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left hl₁ (show (0:ℝ) ≤ q+2 by positivity),
      mul_le_mul_of_nonneg_left hl₂ (Nat.cast_nonneg (α := ℝ) q)]
  have hu1 := hn1.trans hu
  have hw := h n hn ⟨q+1,by unfold n; omega⟩ x
  unfold works at hw
  have hgap := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hw)
  have he := pairGap t a b q
  change (n:ℝ)*_ = 4*(n:ℝ)*p x 2*((6-a)-8*t+(6-b)*t^2) +
      K + 8*(2*t)^2*p x 2 + (n:ℝ)*(2*t)^4 at he
  have hK : K ≤ |K| * p x 2 := (le_abs_self K).trans
    (le_mul_of_one_le_right (abs_nonneg K) hu1)
  have hr := mul_le_mul_of_nonneg_right hu (show 0 ≤ (2*t)^4 by positivity)
  have ht := mul_lt_mul_of_pos_right hbig (show 0 < p x 2 by linarith)
  unfold B z at ht
  rw [he] at hgap
  linarith only [ht,hgap,hK,hr]

theorem necessary {a b : ℝ}
    (h : ∀ n : ℕ, 0 < n → Even n → ∀ x : Fin n → ℝ, works a b x) : region a b := by
  have hb : 0 < 6-b := by
    by_contra! hneg
    have ht := testQuadratic h ((7-a)/8)
    linarith only [ht,mul_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg ((7-a)/8))]
  have hs : 16 ≤ (6-a)*(6-b) := by
    have ht := testQuadratic h (4/(6-b))
    field_simp at ht
    linarith only [ht]
  have ha : 0 < 6-a := by
    by_contra! hneg
    linarith only [mul_nonpos_of_nonpos_of_nonneg hneg hb.le,hs]
  exact ⟨ha,hb,hs⟩

theorem allWeights (a b : ℝ) :
    (∀ n : ℕ, 0 < n → ∀ x : Fin n → ℝ, works a b x) ↔ region a b := by
  exact ⟨fun h => necessary (fun n hn _ => h n hn),fun h _ hn => sufficient h hn⟩

theorem evenWeights (a b : ℝ) :
    (∀ n : ℕ, 0 < n → Even n → ∀ x : Fin n → ℝ, works a b x) ↔ region a b := by
  exact ⟨necessary,fun h _ hn _ => sufficient h hn⟩

#print axioms testQuadratic
#print axioms necessary
#print axioms allWeights
#print axioms evenWeights
end OAMD.Quartic
-- A centered variant, distinct from the statement above.
namespace OAMD.Quartic
noncomputable section

variable {n : ℕ}

def B (x : Fin n → ℝ) := p x 1 ^ 2 * ∑ i, (x i - p x 1/n)^2
def centered (x : Fin n → ℝ) :=
  24*ordered4 x - (3+6/(n:ℝ))*p x 2^2 -
    8/(n:ℝ)*p x 1^2*p x 2 - (1+6/(n:ℝ))*p x 1^4

def gap (a b : ℝ) (x : Fin n → ℝ) := centered x - (a*D x + b*B x)

theorem centerPower (x : Fin n → ℝ) (hn : 0 < n) (k : ℕ) :
    ∑ i, (x i ^ k - p x k/n)^2 = p x (k*2) - (p x k)^2/n := by
  have hi (i : Fin n) : (x i^k - p x k/n)^2 =
      x i^(k*2) - (2*(p x k/n))*(x i^k) + (p x k/n)^2 := by rw [pow_mul]; ring
  simp_rw [hi]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change p x (k*2) - 2*(p x k/n)*p x k + _ = _
  field_simp
  ring

theorem centeredGap (x : Fin n → ℝ) (hn : 0 < n) (a b : ℝ) :
    gap a b x = (6-a)*(p x 4 - p x 2^2/n) +
      8*p x 1*(p x 3-p x 1*p x 2/n) + (6-b)*p x 1^2*(p x 2-p x 1^2/n) := by
  unfold gap centered B D
  have h := centerPower x hn 1
  simp only [pow_one,one_mul] at h
  rw [h,centerPower x hn 2,← (indexed _ _).2.2.2]
  unfold h4
  rw [(newton _ _).2.2.2]
  unfold H
  ring

theorem covariance (x : Fin n → ℝ) (hn : 0 < n) :
    ∑ i, (x i^2-p x 2/n)*(x i-p x 1/n) = p x 3-p x 1*p x 2/n := by
  have hi (i : Fin n) : (x i^2-p x 2/n)*(x i-p x 1/n) =
      x i^3-(p x 1/n)*x i^2-(p x 2/n)*x i^1+(p x 2/n)*(p x 1/n) := by ring
  simp_rw [hi]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  change p x 3 - (p x 1/n)*p x 2 - (p x 2/n)*p x 1 + _ = _
  field_simp
  ring

theorem centeredSufficient {a b : ℝ} (hab : region a b) (hn : 0 < n)
    (x : Fin n → ℝ) : 0 ≤ gap a b x := by
  have h (d y : ℝ) : 0 ≤ (6-a)*d^2 + 8*p x 1*(d*y) + (6-b)*p x 1^2*y^2 := by
    apply nonneg_of_mul_nonneg_right _ hab.1
    linarith only [sq_nonneg ((6-a)*d+4*p x 1*y),
      mul_nonneg (sub_nonneg.mpr hab.2.2) (sq_nonneg (p x 1*y))]
  have hs := Finset.sum_nonneg (s := Finset.univ) (fun i _ =>
    h (x i^2-p x 2/n) (x i-p x 1/n))
  have h₁ := centerPower x hn 1
  simp only [pow_one,one_mul] at h₁
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.mul_sum, covariance x hn, centerPower x hn 2,h₁] at hs
  rw [centeredGap x hn]
  exact hs

-- The two values have unweighted sum m−1 and total sum −(m−1)t.
def exceptional (m : ℕ) (t : ℝ) : Fin (m+1) → ℝ :=
  Fin.cons ((m:ℝ)+t) (fun _ => -1-t)

private theorem exceptionPower (m k : ℕ) (t : ℝ) :
    p (exceptional m t) k = ((m:ℝ)+t)^k + m*(-1-t)^k := by
  unfold p
  rw [Fin.sum_univ_succ]
  simp [exceptional]

theorem exceptionGap (m : ℕ) (a b t : ℝ) :
    ((m:ℝ)+1) * gap a b (exceptional m t) =
      m*((m:ℝ)+1+2*t)^2*((m:ℝ)-1)^2*((6-a)-8*t+(6-b)*t^2) := by
  rw [centeredGap _ (by omega)]
  simp only [exceptionPower, Nat.cast_succ]
  field_simp
  ring

theorem exceptionTest {m : ℕ} (hm : 2 ≤ m) (a b : ℝ) :
    (∀ t : ℝ, 0 ≤ t → 0 ≤ gap a b (exceptional m t)) ↔ region a b := by
  refine ⟨fun h => ?_, fun hab t _ => centeredSufficient hab (by omega) _⟩
  have hm' : 1 < (m:ℝ) := by exact_mod_cast hm
  have hq (t : ℝ) (ht : 0 ≤ t) : 0 ≤ (6-a)-8*t+(6-b)*t^2 := by
    have hgap := mul_nonneg (show 0 ≤ (m:ℝ)+1 by positivity) (h t ht)
    rw [exceptionGap] at hgap
    have hz : 0 < (m:ℝ)-1 := sub_pos.mpr hm'
    exact nonneg_of_mul_nonneg_right hgap (by positivity)
  have ha₀ : 0 ≤ 6-a := by linarith only [hq 0 le_rfl]
  have hb : 0 < 6-b := by
    by_contra! hneg
    have ht := hq ((7-a)/8) (by linarith)
    linarith only [ht,mul_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg ((7-a)/8))]
  have hs : 16 ≤ (6-a)*(6-b) := by
    have ht := hq (4/(6-b)) (by positivity)
    field_simp at ht
    linarith only [ht]
  have ha : 0 < 6-a := by
    by_contra! hneg
    linarith only [mul_nonpos_of_nonpos_of_nonneg hneg hb.le,hs]
  exact ⟨ha,hb,hs⟩

theorem fixedDimension (hn : 3 ≤ n) (a b : ℝ) :
    (∀ x : Fin n → ℝ, a*D x + b*B x ≤ centered x) ↔ region a b := by
  cases n with
  | zero => omega
  | succ m =>
    refine ⟨fun h => (exceptionTest (m:=m) (by omega) a b).mp ?_,
      fun hab x => sub_nonneg.mp (centeredSufficient hab (by omega) x)⟩
    intro t _
    exact sub_nonneg.mpr (h _)

theorem oneEntry (a b : ℝ) (x : Fin 1 → ℝ) : gap a b x = 0 := by
  rw [centeredGap _ (by decide)]
  simp [p]
  ring

theorem twoEntryGap (a b : ℝ) (x : Fin 2 → ℝ) :
    gap a b x = (20-a-b)*(x 0+x 1)^2*(x 0-x 1)^2/2 := by
  rw [centeredGap _ (by decide)]
  simp [p,Fin.sum_univ_succ]
  ring

theorem twoEntries (a b : ℝ) :
    (∀ x : Fin 2 → ℝ, 0 ≤ gap a b x) ↔ a+b ≤ 20 := by
  constructor
  · intro h
    have u := h ![1,0]
    rw [twoEntryGap] at u
    simp at u
    linarith
  · intro h x
    rw [twoEntryGap]
    have u : 0 ≤ 20-a-b := by linarith
    positivity

theorem strengthened {a b : ℝ} (hab : region a b) (hn : 0 < n) (x : Fin n → ℝ) :
    a*D x + b*(p x 1^2*p x 2) + 8/(n:ℝ)*p x 1^2*p x 2 +
      (1+(6-b)/(n:ℝ))*p x 1^4 ≤ 24*ordered4 x - (3+6/(n:ℝ))*p x 2^2 := by
  have h := centeredSufficient hab hn x
  have h₁ := centerPower x hn 1
  simp only [pow_one,one_mul] at h₁
  unfold gap centered B at h
  rw [h₁] at h
  field_simp at h ⊢
  linarith only [h]

#print axioms centerPower
#print axioms centeredGap
#print axioms covariance
#print axioms centeredSufficient
#print axioms exceptionGap
#print axioms exceptionTest
#print axioms fixedDimension
#print axioms oneEntry
#print axioms twoEntryGap
#print axioms twoEntries
#print axioms strengthened
end
end OAMD.Quartic

namespace OAMD.Quartic

theorem boundaryWitness {m : ℕ} (hm : 2 ≤ m) {a b : ℝ}
    (hb : 0 < 6-b) (he : (6-a)*(6-b) = 16) :
    let x := exceptional m (4/(6-b))
    gap a b x = 0 ∧ 0 < D x ∧ 0 < B x := by
  let t := 4/(6-b)
  have ht : 0 < t := by unfold t; positivity
  have hm' : 1 < (m:ℝ) := by exact_mod_cast hm
  have hm1 : 0 < (m:ℝ)-1 := sub_pos.mpr hm'
  have hz : (6-a)-8*t+(6-b)*t^2 = 0 := by
    unfold t
    field_simp
    linarith only [he]
  let x := exceptional m t
  have g0 : gap a b x = 0 := by
    have h := exceptionGap m a b t
    rw [hz,mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (by positivity)
  have bad (u v : ℝ) (h : (6-u)-8*t+(6-v)*t^2 < 0) : gap u v x < 0 := by
    apply neg_of_mul_neg_right _ (show 0 ≤ (m:ℝ)+1 by positivity)
    unfold x
    rw [exceptionGap]
    exact mul_neg_of_pos_of_neg (by positivity) h
  have hd := bad (a+1) b (by linarith only [hz])
  have hc := bad a (b+1) (by linarith only [hz,sq_pos_of_pos ht])
  change gap a b x = 0 ∧ 0 < D x ∧ 0 < B x
  refine ⟨g0,?_⟩
  unfold gap at g0 hd hc
  constructor <;> linarith only [g0,hd,hc]

#print axioms boundaryWitness
end OAMD.Quartic

namespace OAMD.Quartic
noncomputable section
variable {n : ℕ}

private theorem replacePower (x : Fin n → ℝ) (i : Fin n) (a : ℝ) (k : ℕ) :
    p (Function.update x i a) k = p x k + a^k - x i^k := by
  unfold p
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j => x j^k) (Finset.mem_univ i)]
  have h : (∑ j ∈ Finset.univ.erase i, Function.update x i a j ^ k) =
        ∑ j ∈ Finset.univ.erase i, x j ^ k := by
    exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [h,Function.update_self]
  ring

def swapThree (x : Fin n → ℝ) (i j k : Fin n) (a b c : ℝ) :=
  Function.update (Function.update (Function.update x i a) j b) k c

theorem triplePower (x : Fin n → ℝ) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (a b c : ℝ) (l : ℕ) :
    p (swapThree x i j k a b c) l = p x l +
      (a^l+b^l+c^l-(x i^l+x j^l+x k^l)) := by
  unfold swapThree
  rw [replacePower,replacePower,replacePower,Function.update_of_ne hjk.symm,
      Function.update_of_ne hik.symm,Function.update_of_ne hij.symm]
  ring

-- A strict third-moment increase and decrease at fixed first two moments.
theorem endpoints (a b c : ℝ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ m t : ℝ, m=(a+b+c)/3 ∧ 6*t^2=(a-m)^2+(b-m)^2+(c-m)^2 ∧
    (m-2*t)^3 + 2*(m+t)^3 < a^3+b^3+c^3 ∧
    a^3+b^3+c^3 < (m+2*t)^3 + 2*(m-t)^3 := by
  let m := (a+b+c)/3
  let e := (a-m)^2+(b-m)^2+(c-m)^2
  let f := (a-m)^3+(b-m)^3+(c-m)^3
  let t := Real.sqrt (e/6)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have he : 6*t^2 = e := by
    unfold t
    rw [Real.sq_sqrt (by unfold e; positivity)]
    ring
  have hd : e^3 - 6*f^2 = 2*((a-b)*(a-c)*(b-c))^2 := by
    unfold e f m
    ring
  have hp := sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab)
    (sub_ne_zero.mpr hac)) (sub_ne_zero.mpr hbc))
  rw [← he] at hd
  have h : f^2 < (6*t^3)^2 := by linarith only [hd,hp]
  have hl : -6*t^3 < f := by
    by_contra! hs
    have hu : f ≤ 0 := hs.trans (by nlinarith [show 0 ≤ t^3 by positivity])
    nlinarith only [h,mul_nonneg_of_nonpos_of_nonpos (show f+6*t^3 ≤ 0 by linarith) hu,
      mul_nonneg (show 0 ≤ 6*t^3 by positivity) (show 0 ≤ -f-6*t^3 by linarith)]
  have hr : f < 6*t^3 := by
    by_contra! hs
    nlinarith only [h,mul_self_le_mul_self (by positivity) hs]
  have hc : a^3+b^3+c^3 = f + 3*m*e + 3*m^3 := by unfold f e m; ring
  rw [← he] at hc
  refine ⟨m,t,rfl,he,?_,?_⟩ <;> linarith only [hl,hr,hc]

def momentSet (x : Fin n → ℝ) :=
  {y : Fin n → ℝ | p y 1 = p x 1 ∧ p y 2 = p x 2}

private theorem contP (j : ℕ) : Continuous (fun x : Fin n → ℝ => p x j) := by
  unfold p
  fun_prop

theorem compactMoments (x : Fin n → ℝ) : IsCompact (momentSet x) := by
  have hc : IsClosed (momentSet x) :=
    (isClosed_eq (contP 1) continuous_const).inter (isClosed_eq (contP 2) continuous_const)
  apply IsCompact.of_isClosed_subset
    (isCompact_Icc (a:=fun _ : Fin n => -(p x 2+1)) (b:=fun _ => p x 2+1)) hc
  intro y hy
  have hi (i : Fin n) : y i ^ 2 ≤ p x 2 := by
    rw [← hy.2]
    exact Finset.single_le_sum (f:=fun j => y j^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  constructor <;> intro i <;> dsimp <;> nlinarith [hi i]

#print axioms triplePower
#print axioms endpoints
#print axioms compactMoments
end
end OAMD.Quartic

namespace OAMD.Quartic
noncomputable section
variable {n : ℕ}

-- A common first and second power sum makes the fourth-power
-- difference four thirds of the triple sum times the third difference.
private theorem fourthTriple (a b c : ℝ) :
    6*(a^4+b^4+c^4) =
      8*(a+b+c)*(a^3+b^3+c^3) + (a+b+c)^4 -
      6*(a+b+c)^2*(a^2+b^2+c^2) + 3*(a^2+b^2+c^2)^2 := by ring

def target (A B : ℝ) (x : Fin n → ℝ) := A*p x 4 + B*p x 3

private theorem vary (x : Fin n → ℝ) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (A B a b c : ℝ) (hs : a+b+c = x i+x j+x k)
    (hu : a^2+b^2+c^2 = x i^2+x j^2+x k^2) :
    ∃ y ∈ momentSet x, p y 3 - p x 3 = a^3+b^3+c^3-(x i^3+x j^3+x k^3) ∧
      target A B y - target A B x =
        (4/3*A*(x i+x j+x k)+B)*(p y 3-p x 3) := by
  refine ⟨swapThree x i j k a b c,?_,?_,?_⟩
  · constructor
    · rw [triplePower x hij hik hjk]
      simp only [pow_one,hs,sub_self,add_zero]
    · rw [triplePower x hij hik hjk,hu,sub_self,add_zero]
  · rw [triplePower x hij hik hjk]
    ring
  · have hf := fourthTriple a b c
    rw [hs,hu] at hf
    have he : 6*(a^4+b^4+c^4 - (x i^4+x j^4+x k^4)) =
        8*(x i+x j+x k)*(a^3+b^3+c^3 - (x i^3+x j^3+x k^3)) := by
      linarith only [hf, fourthTriple (x i) (x j) (x k)]
    unfold target
    rw [triplePower x hij hik hjk,triplePower x hij hik hjk]
    linarith only [congrArg (fun z => A*z) he]

private theorem improve (x : Fin n → ℝ) {i j k : Fin n}
    (hij : x i ≠ x j) (hik : x i ≠ x k) (hjk : x j ≠ x k) (A B : ℝ) :
    ∃ y ∈ momentSet x, target A B y < target A B x ∨
      (target A B y = target A B x ∧ p x 3 < p y 3) := by
  obtain ⟨m,t,hm,ht,hl,hr⟩ := endpoints _ _ _ hij hik hjk
  have h := vary x (ne_of_apply_ne x hij) (ne_of_apply_ne x hik) (ne_of_apply_ne x hjk) A B
  let L := 4/3*A*(x i+x j+x k)+B
  have ht' : 3*m^2+6*t^2 = x i^2+x j^2+x k^2 := by
    linarith only [ht,congrArg (fun z => m*z) hm]
  rcases lt_trichotomy L 0 with hn|hz|hp
  · obtain ⟨y,hy,he,hv⟩ := h (m+2*t) (m-t) (m-t) (by linarith) (by linarith)
    refine ⟨y,hy,Or.inl (sub_neg.mp ?_)⟩
    rw [hv]
    exact mul_neg_of_neg_of_pos hn (by linarith)
  · obtain ⟨y,hy,he,hv⟩ := h (m+2*t) (m-t) (m-t) (by linarith) (by linarith)
    unfold L at hz
    rw [hz,zero_mul] at hv
    exact ⟨y,hy,Or.inr ⟨sub_eq_zero.mp hv,by linarith⟩⟩
  · obtain ⟨y,hy,he,hv⟩ := h (m-2*t) (m+t) (m+t) (by linarith) (by linarith)
    refine ⟨y,hy,Or.inl (sub_neg.mp ?_)⟩
    rw [hv]
    exact mul_neg_of_pos_of_neg hp (by linarith)

theorem twoValueMin (x : Fin n → ℝ) (A B : ℝ) :
    ∃ y ∈ momentSet x, target A B y ≤ target A B x ∧
       ∀ i j k, y i = y j ∨ y i = y k ∨ y j = y k := by
  have ht : Continuous (target (n:=n) A B) :=
    (continuous_const.mul (contP 4)).add (continuous_const.mul (contP 3))
  have hx : x ∈ momentSet x := ⟨rfl,rfl⟩
  obtain ⟨z,hz,hmin⟩ := (compactMoments x).exists_isMinOn ⟨x,hx⟩ ht.continuousOn
  have hc := (compactMoments x).inter_right
    (isClosed_eq ht (continuous_const (y:=target A B z)))
  obtain ⟨y,⟨hy,he⟩,hmax⟩ := hc.exists_isMaxOn ⟨z,hz,rfl⟩ (contP 3).continuousOn
  change target A B y = target A B z at he
  refine ⟨y,hy,he.trans_le (hmin hx),?_⟩
  intro i j k
  by_contra! h
  obtain ⟨w,hw,himp⟩ := improve y h.1 h.2.1 h.2.2 A B
  have hw' : w ∈ momentSet x := ⟨hw.1.trans hy.1,hw.2.trans hy.2⟩
  rcases himp with hlt|⟨hf,hlt⟩
  · exact (not_lt_of_ge (he.trans_le (hmin hw'))) hlt
  · exact (not_lt_of_ge (hmax (show w ∈ _ from ⟨hw',hf.trans he⟩))) hlt

#print axioms twoValueMin
end
end OAMD.Quartic
-- Exact weights for a fixed n.
namespace OAMD.Quartic
noncomputable section

def B0 (N β : ℝ) := β+8/N
def base (N β : ℝ) := 1+B0 N β/N
def gain (N α β t : ℝ) := (t+2/N)^2*(8*t-α*t^2-B0 N β)
def arg (N α β : ℝ) :=
  (6-α/N+Real.sqrt ((6-α/N)^2-2*α*β))/(2*α)
def passes (N K α β : ℝ) : Prop :=
  0 < α ∧ (16/α ≤ B0 N β ∨
    base N β ≥ K*((α*arg N α β-4)*(arg N α β+2/N)^3))

theorem critical {N α β : ℝ} (hn : 0 < N) (ha : 0 < α)
    (hl : B0 N β < 16/α) :
    0 < (6-α/N)^2-2*α*β ∧ 4 < α*arg N α β ∧
    2*α*(arg N α β)^2+(2*α/N-12)*arg N α β+β=0 := by
  let Δ := (6-α/N)^2-2*α*β
  have he : (2+α/N)^2 < Δ := by
    unfold Δ
    unfold B0 at hl
    have h := (lt_div_iff₀ ha).mp hl
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h]
  have hd : 0 < Δ := (sq_nonneg _).trans_lt he
  have hs : (Real.sqrt Δ)^2 = Δ := Real.sq_sqrt hd.le
  have ht : 2+α/N < Real.sqrt Δ := by
    by_contra! h
    linarith only [he,hs,mul_self_le_mul_self (Real.sqrt_nonneg Δ) h]
  refine ⟨hd,?_,?_⟩
  · change 4 < α*((6-α/N+Real.sqrt Δ)/(2*α))
    field_simp
    field_simp at ht
    linarith only [ht]
  · change 2*α*((6-α/N+Real.sqrt Δ)/(2*α))^2+
      (2*α/N-12)*((6-α/N+Real.sqrt Δ)/(2*α))+β=0
    unfold Δ at hs ⊢
    field_simp at hs ⊢
    linarith only [hs]

theorem maxGain {N α β t : ℝ} (hn : 0 < N) (ha : 0 < α)
    (ht : 4 < α*t) (stat : 2*α*t^2+(2*α/N-12)*t+β=0) :
    gain N α β t = (α*t-4)*(t+2/N)^3 ∧
      ∀ z : ℝ, gain N α β z ≤ gain N α β t := by
  have hp : 0 < t := pos_of_mul_pos_right (by linarith : 0 < α*t) ha.le
  have he : 8*t-α*t^2-B0 N β = (α*t-4)*(t+2/N) := by
    unfold B0
    simp only [div_eq_mul_inv] at stat ⊢
    linarith only [stat]
  have val : gain N α β t = (α*t-4)*(t+2/N)^3 := by
    unfold gain
    rw [he]
    ring
  refine ⟨val,?_⟩
  have bound (z : ℝ) (hz : 0 ≤ z) : gain N α β z ≤ gain N α β t := by
    have eq : gain N α β t - gain N α β z = (z-t)^2 *
        (α*(z+2/N)^2+(α*t-4)*(2*(z+2/N)+(t+2/N))) := by
      rw [val]
      unfold gain
      rw [show B0 N β = 8*t-α*t^2-(α*t-4)*(t+2/N) by linarith only [he]]
      ring
    apply sub_nonneg.mp
    rw [eq]
    have h : 0 < α*t-4 := sub_pos.mpr ht
    positivity
  intro z
  rcases le_total 0 z with hz|hz
  · exact bound z hz
  rcases le_total (8*z-α*z^2-B0 N β) 0 with h|h
  · apply le_trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h)
    rw [val]
    exact mul_nonneg (sub_nonneg.mpr ht.le) (by positivity)
  apply le_trans _ (bound (-z) (by linarith))
  unfold gain
  apply mul_le_mul _ _ h (sq_nonneg _)
  · nlinarith only [mul_nonpos_of_nonpos_of_nonneg hz (show 0 ≤ 2/N by positivity)]
  · nlinarith

#print axioms critical
#print axioms maxGain
end
end OAMD.Quartic

namespace OAMD.Quartic
noncomputable section
variable {N K α β : ℝ}

theorem checkAll (hn : 0 < N) (hk : 0 < K) :
    (∀ z, K*gain N α β z ≤ base N β) ↔ passes N K α β := by
  constructor
  · intro hall
    have ha : 0 < α := by
      by_contra! hneg
      let z := 1+|B0 N β|+|base N β|/K
      have hz : 1 ≤ z := by
        unfold z
        exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (abs_nonneg _)) (by positivity)
      have hw : 1 ≤ (z+2/N)^2 := one_le_pow₀ (le_add_of_le_of_nonneg hz (by positivity))
      have hb : base N β/K < 8*z-α*z^2-B0 N β := by
        have he := div_le_div_of_nonneg_right (le_abs_self (base N β)) hk.le
        have hf := mul_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg z)
        linarith only [hf,he,le_abs_self (B0 N β),hz,
          show z=1+|B0 N β|+|base N β|/K by rfl]
      have hp : 0 ≤ 8*z-α*z^2-B0 N β := by
        have hs : B0 N β ≤ z := by
          unfold z
          linarith only [le_abs_self (B0 N β),show 0 ≤ |base N β|/K by positivity]
        linarith only [hs,hz,mul_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg z)]
      have hg : base N β/K < gain N α β z := hb.trans_le (le_mul_of_one_le_left hp hw)
      exact (not_lt_of_ge (hall z)) ((div_lt_iff₀' hk).mp hg)
    refine ⟨ha,?_⟩
    rcases le_or_gt (16/α) (B0 N β) with h|h
    · exact Or.inl h
    obtain ⟨_,ht,hs⟩ := critical hn ha h
    exact Or.inr (by rw [← (maxGain hn ha ht hs).1]; exact hall _)
  · rintro ⟨ha,hr⟩ z
    rcases le_or_gt (16/α) (B0 N β) with h|h
    · have hu : 0 ≤ B0 N β := le_trans (by positivity) h
      have hv : 8*z-α*z^2-B0 N β ≤ 0 := by
        apply nonpos_of_mul_nonpos_right _ ha
        linarith only [sq_nonneg (α*z-4),(div_le_iff₀ ha).mp h]
      have hb : 0 ≤ base N β := by unfold base; positivity
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos hk.le
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hv)) hb
    obtain ⟨_,ht,hs⟩ := critical hn ha h
    obtain ⟨he,hm⟩ := maxGain hn ha ht hs
    apply le_trans (mul_le_mul_of_nonneg_left (hm z) hk.le)
    rw [he]
    exact hr.resolve_left (not_le_of_gt h)

theorem balancedSafe (hn : 0 < N) (hk : 0 < K) (hk' : N^2 ≤ 32*K/N)
    (hp : passes N K α β) :
    0 < B0 N β + 16/N + 4*α/N^2 := by
  have h := (checkAll hn hk).mpr hp 0
  by_contra! hneg
  have ha := hp.1
  have hb : 16/N ≤ -B0 N β := by
    linarith only [hneg,show 0 ≤ 4*α/N^2 by positivity]
  have hc : base N β < 1 := by
    unfold base
    have hu : B0 N β < 0 := by linarith only [hb,show 0 < 16/N by positivity]
    linarith only [div_neg_of_neg_of_pos hu hn]
  have h₁ : 1 ≤ K*((0+2/N)^2*(16/N)) := by
    field_simp at hk' ⊢
    linarith
  have h₂ : 1 ≤ K*gain N α β 0 := by
    apply le_trans h₁
    unfold gain
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by simpa using hb) (sq_nonneg _)) hk.le
  exact (not_lt_of_ge (h₂.trans h)) hc

#print axioms checkAll
#print axioms balancedSafe
end
end OAMD.Quartic

namespace OAMD.Quartic
noncomputable section
variable {n : ℕ}

def loss (a b : ℝ) (x : Fin n → ℝ) :=
  24 * ordered4 x - (3+6/(n:ℝ))*p x 2^2 - (a*D x + b*(p x 1^2*p x 2))

theorem lossPower (x : Fin n → ℝ) (hn : 0 < n) (a b : ℝ) :
    loss a b x = p x 1^4 + (6-b)*p x 1^2*p x 2 +
     ((6-a)*p x 4 + 8*p x 1*p x 3) - (6-a)*p x 2^2/n := by
  unfold loss
  rw [← (indexed _ _).2.2.2]
  unfold h4
  rw [(newton _ _).2.2.2]
  unfold D H
  rw [centerPower x hn 2]
  norm_num
  ring

def levels (x : Fin n → ℝ) (k l : ℕ) (r z : ℝ) :=
  ∀ i : ℕ, p x i = k*r^i + l*z^i

theorem counted (x : Fin n → ℝ) (hn : 0 < n)
    (ht : ∀ i j k, x i = x j ∨ x i = x k ∨ x j = x k) :
    ∃ k l r z, k+l=n ∧ levels x k l r z := by
  classical
  obtain ⟨r,z,h⟩ : ∃ r z : ℝ, ∀ i, x i = r ∨ x i = z := by
    by_cases he : ∃ i j, x i ≠ x j
    · obtain ⟨i,j,hij⟩ := he
      exact ⟨x i,x j,fun k => ((ht i j k).resolve_left hij).imp Eq.symm Eq.symm⟩
    push Not at he
    exact ⟨x ⟨0,hn⟩,0,fun i => Or.inl (he i _)⟩
  let S := Finset.univ.filter (fun i => x i = r)
  have hs : S.card ≤ n := by simpa using Finset.card_le_univ S
  refine ⟨S.card,n-S.card,r,z,by omega,?_⟩
  intro i
  have hx (j : Fin n) : x j^i = (if x j = r then r^i-z^i else 0)+z^i := by
    split
    · rename_i hh; rw [hh]; ring
    · rename_i hh; rw [(h j).resolve_left hh,zero_add]
  unfold p
  simp_rw [hx]
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
      nsmul_eq_mul,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.cast_sub hs]
  unfold S
  ring

def sample (k l : ℕ) (r z : ℝ) : Fin (k+l) → ℝ :=
  Fin.addCases (fun _ : Fin k => r) (fun _ : Fin l => z)

theorem sampleLevels (k l : ℕ) (r z : ℝ) : levels (sample k l r z) k l r z := by
  intro i
  unfold p
  rw [Fin.sum_univ_add]
  simp [sample]

def formula (N k l α β r z : ℝ) :=
  let s := k*r+l*z
  base N β*s^4 + (k*l/N*(r-z)^2)*(α*(r+z)^2+8*s*(r+z)+B0 N β*s^2)

set_option maxHeartbeats 800000 in
theorem lossLevels (x : Fin n → ℝ) (hn : 0 < n) (a b : ℝ)
    {k l : ℕ} {r z : ℝ} (hs : k+l=n) (hx : levels x k l r z) :
    loss a b x = formula n k l (6-a) (6-b) r z := by
  rw [lossPower x hn, hx 1,hx 2,hx 3,hx 4]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold formula base B0
  dsimp only
  field_simp
  rw [← hs,Nat.cast_add]
  ring

end
end OAMD.Quartic

namespace OAMD.Quartic
noncomputable section
variable {N k l s α β t r z : ℝ}

def mult (N k l : ℝ) := N*k*l/(k-l)^2

theorem collapse (hn : 0 < N) (hs : k*r+l*z=s) (hN : k+l=N)
    (hd : k ≠ l) (ht : r+z= -t*s) :
    formula N k l α β r z = s^4*(base N β - mult N k l * gain N α β t) := by
  have he : (k-l)*(r-z) = N*(t+2/N)*s := by
    have hi : N*(t+2/N) = N*t+2 := by field_simp
    rw [hi]
    linear_combination 2*hs - N*ht - (r+z)*hN
  have hq : k*l/N*(r-z)^2 = mult N k l*(t+2/N)^2*s^2 := by
    have hne := sub_ne_zero.mpr hd
    unfold mult
    field_simp
    field_simp at he
    linear_combination k*l * congrArg (fun v : ℝ => v^2) he
  unfold formula
  dsimp only
  rw [hs,hq,ht]
  unfold gain
  ring

theorem multRange {u v i j : ℕ} (hu : 0 < u)
    (hv : v=u+1 ∨ v=u+2) (hn : i+j=u+v) (hd : i ≠ j) :
    mult (↑(u+v) : ℝ) i j ≤ mult (↑(u+v) : ℝ) u v := by
  have h₁ : (i:ℝ)+j=u+v := by exact_mod_cast hn
  have h₂ : (v:ℝ)+i ≤ u+j ∨ (v:ℝ)+j ≤ u+i := by
    exact_mod_cast (show v+i ≤ u+j ∨ v+j ≤ u+i by omega)
  have h₃ : (u:ℝ) < v := by exact_mod_cast (show u < v by omega)
  have h₄ : ((u:ℝ)-v)^2 ≤ ((i:ℝ)-j)^2 := by
    rcases h₂ with h|h
    · nlinarith only [h₃,h]
    · nlinarith only [h₃,h]
  have h₅ : (i:ℝ)*j ≤ (u:ℝ)*v := by
    nlinarith only [h₄,congrArg (fun x : ℝ => x^2) h₁]
  unfold mult
  rw [mul_assoc,mul_assoc _ (u:ℝ)]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h₅ (by positivity))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr h₃.ne)) h₄

theorem multSize {u v : ℕ} (hu : 0 < u) (hv : v=u+1 ∨ v=u+2) :
    let N : ℝ := ↑(u+v)
    0 < mult N u v ∧ N^2 ≤ 32*mult N u v/N := by
  have hh : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hv' : 0 < v := by omega
  have he : (u:ℝ) ≠ v := by exact_mod_cast (show u ≠ v by omega)
  dsimp only
  unfold mult
  have hd := sub_ne_zero.mpr he
  refine ⟨by positivity,?_⟩
  field_simp
  rcases hv with rfl|rfl <;> push_cast <;> ring_nf <;> nlinarith [sq_nonneg ((u:ℝ)-1)]

#print axioms collapse
#print axioms multRange
#print axioms multSize
end
end OAMD.Quartic

namespace OAMD.Quartic
noncomputable section
variable {u v : ℕ} {a b : ℝ}

theorem necessity (hu : 0 < u) (hv : v=u+1 ∨ v=u+2)
    (hall : ∀ r z, works a b (sample u v r z)) :
    passes ↑(u+v) (mult ↑(u+v) u v) (6-a) (6-b) := by
  have hn : 0 < u+v := by omega
  have hn' : (0:ℝ) < ↑(u+v) := by positivity
  have hd : (u:ℝ) ≠ v := by exact_mod_cast (show u ≠ v by omega)
  apply (checkAll hn' (multSize hu hv).1).mp
  intro t
  let r := (1+(v:ℝ)*t)/((u:ℝ)-v)
  let z := -t-r
  have hs : (u:ℝ)*r+v*z=1 := by
    have hr : r*((u:ℝ)-v) = 1+(v:ℝ)*t := div_mul_cancel₀ _ (sub_ne_zero.mpr hd)
    unfold z
    linarith only [hr]
  have h : 0 ≤ loss a b (sample u v r z) := sub_nonneg.mpr (hall r z)
  rw [lossLevels _ hn a b rfl (sampleLevels u v r z),
      collapse hn' hs (Nat.cast_add u v).symm hd (show r+z= -t*1 by unfold z; ring),
      one_pow,one_mul] at h
  exact sub_nonneg.mp h

theorem allSplits (hu : 0 < u) (hv : v=u+1 ∨ v=u+2)
    (hp : passes ↑(u+v) (mult ↑(u+v) u v) (6-a) (6-b))
    {i j : ℕ} (hij : i+j=u+v) (r z : ℝ) :
    0 ≤ formula ↑(u+v) i j (6-a) (6-b) r z := by
  let N : ℝ := ↑(u+v)
  let K := mult N u v
  have hn : 0 < N := by unfold N; positivity
  obtain ⟨hk,hk'⟩ := multSize hu hv
  have h := (checkAll hn hk).mpr hp
  have hb : 0 ≤ base N (6-b) := by
    have h0 := h (-(2/N))
    simpa [gain] using h0
  let s := (i:ℝ)*r+j*z
  have hs : (i:ℝ)*r+j*z=s := rfl
  have hN : (i:ℝ)+j=N := by unfold N; rw [← hij,Nat.cast_add]
  have ha := hp.1
  have hq : 0 ≤ (i:ℝ)*j/N*(r-z)^2 := by positivity
  change 0 ≤ formula N i j _ _ r z
  by_cases hzero : s=0
  · unfold formula
    dsimp only
    rw [hs,hzero]
    simpa using mul_nonneg hq (mul_nonneg ha.le (sq_nonneg (r+z)))
  by_cases he : i=j
  · have hvz : r+z=2*s/N := by
      apply (eq_div_iff hn.ne').mpr
      rw [← hN,← hs,he]
      ring
    have hc := balancedSafe hn hk hk' hp
    unfold formula
    dsimp only
    rw [hs,hvz]
    apply add_nonneg (mul_nonneg hb (by positivity))
    apply mul_nonneg hq
    convert mul_nonneg (sq_nonneg s) hc.le using 1
    ring
  let t := -(r+z)/s
  have ht : r+z= -t*s := by unfold t; field_simp
  rw [collapse hn hs hN (by exact_mod_cast he) ht]
  apply mul_nonneg (by positivity)
  apply sub_nonneg.mpr
  rcases le_total 0 (gain N (6-a) (6-b) t) with hg|hg
  · exact le_trans (mul_le_mul_of_nonneg_right (multRange hu hv hij he) hg) (h t)
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by unfold mult; positivity) hg) hb

end
end OAMD.Quartic

namespace OAMD.Quartic
noncomputable section

theorem fixedOriginal {u v : ℕ} (hu : 0 < u) (hv : v=u+1 ∨ v=u+2) (a b : ℝ) :
    ((∀ x : Fin (u+v) → ℝ, works a b x) ↔ (∀ r z, works a b (sample u v r z))) ∧
    ((∀ r z, works a b (sample u v r z)) ↔
      passes ↑(u+v) (mult ↑(u+v) u v) (6-a) (6-b)) := by
  have hn : 0 < u+v := by omega
  have suff : passes ↑(u+v) (mult ↑(u+v) u v) (6-a) (6-b) →
      ∀ x : Fin (u+v) → ℝ, works a b x := by
    intro hp x
    obtain ⟨y,hy,hmin,ht⟩ := twoValueMin x (6-a) (8*p x 1)
    obtain ⟨i,j,r,z,hij,hlev⟩ := counted y hn ht
    have h : 0 ≤ loss a b y := by
      rw [lossLevels y hn _ _ hij hlev]
      exact allSplits hu hv hp hij r z
    apply sub_nonneg.mp
    change 0 ≤ loss a b x
    apply le_trans h
    rw [lossPower _ hn,lossPower _ hn,hy.1,hy.2]
    unfold target at hmin
    linarith only [hmin]
  exact ⟨⟨fun h r z => h _,fun h => suff (necessity hu hv h)⟩,
    ⟨necessity hu hv,fun h r z => suff h _⟩⟩

theorem originalCriterion (n : ℕ) (hn : 3 ≤ n) (a b : ℝ) :
    let u := (n-1)/2
    let v := n-u
    (∀ x : Fin n → ℝ, works a b x) ↔ passes n (mult n u v) (6-a) (6-b) := by
  let u := (n-1)/2
  let v := n-u
  have he : u+v=n := by unfold v u; omega
  obtain ⟨h₁,h₂⟩ := fixedOriginal (u:=u) (v:=v) (by unfold u; omega)
    (by unfold v u; omega) a b
  have h := h₁.trans h₂
  rw [he] at h
  exact h

theorem multiplicity {u v : ℝ} (hne : u ≠ v) :
    mult (u+v) u v = (u+v)*((u+v)^2-(v-u)^2)/(4*(v-u)^2) := by
  unfold mult
  rw [show (v-u)^2=(u-v)^2 by ring]
  have h := sub_ne_zero.mpr hne
  field_simp
  ring

#print axioms lossPower
#print axioms counted
#print axioms sampleLevels
#print axioms lossLevels
#print axioms necessity
#print axioms allSplits
#print axioms fixedOriginal
#print axioms originalCriterion
#print axioms multiplicity
end
end OAMD.Quartic
-- Construction of sharp weights.
namespace OAMD.Quartic
noncomputable section

def denom (N K t : ℝ) := 2*t*(t+1/N)/N + K*t*(t+2/N)^3
def alpha (N K t : ℝ) := 4/t+(1+4*t/N)/denom N K t
def beta (N α t : ℝ) := 12*t-2*α*t/N-2*α*t^2

theorem frontier {N K t : ℝ} (hn : 0 < N) (hk : 0 < K) (ht : 0 < t) :
    let α := alpha N K t
    let β := beta N α t
    passes N K α β ∧ base N β = K*gain N α β t := by
  let α := alpha N K t
  let β := beta N α t
  have hd : 0 < denom N K t := by unfold denom; positivity
  have ha : 0 < α := by unfold α alpha; positivity
  have hat : 4 < α*t := by
    unfold α alpha
    rw [add_mul,div_mul_cancel₀ _ ht.ne']
    exact lt_add_of_pos_right _ (by positivity)
  have hs : 2*α*t^2+(2*α/N-12)*t+β=0 := by
    unfold β beta
    ring
  obtain ⟨he,hm⟩ := maxGain hn ha hat hs
  have h : base N β = K*gain N α β t := by
    rw [he]
    have heq : (α-4/t)*denom N K t = 1+4*t/N := by
      unfold α alpha
      rw [add_sub_cancel_left,div_mul_cancel₀ _ hd.ne']
    have hfactor : 4/t*denom N K t = 8*(t+1/N)/N + 4*K*(t+2/N)^3 := by
      unfold denom
      field_simp
      ring
    rw [sub_mul,hfactor] at heq
    unfold denom at heq
    unfold base B0 β beta
    linear_combination -heq
  exact ⟨(checkAll hn hk).mp (fun z => (mul_le_mul_of_nonneg_left (hm z) hk.le).trans_eq h.symm),h⟩

theorem positiveDefects {u v : ℕ} (hu : 0 < u) (hv : v=u+1 ∨ v=u+2)
    {r z t : ℝ} (ht : 0 < t) (hs : (u:ℝ)*r+v*z=1) (he : r+z= -t) :
    0 < D (sample u v r z) ∧ 0 < p (sample u v r z) 1^2*p (sample u v r z) 2 := by
  have hv' : 0 < v := by omega
  have hn : 0 < u+v := by omega
  have hn' : (0:ℝ) < ↑(u+v) := by positivity
  have hr : r ≠ z := by
    intro h
    rw [h] at he hs
    have hz : z < 0 := by linarith only [ht,he]
    linarith only [hs,mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hu) hz,
      mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hv') hz]
  have h1 : 0 < (r^2-z^2)^2 := by
    rw [sq_sub_sq]
    exact sq_pos_of_ne_zero (mul_ne_zero (by rw [he]; exact neg_ne_zero.mpr ht.ne')
      (sub_ne_zero.mpr hr))
  have hx := sampleLevels u v r z
  unfold D
  rw [centerPower _ hn 2,hx (2*2),hx 2,hx 1]
  norm_num
  rw [hs]
  constructor
  · have hid : (u:ℝ)*r^4+v*z^4-((u:ℝ)*r^2+v*z^2)^2/(u+v) =
        (u:ℝ)*v/(u+v)*(r^2-z^2)^2 := by
      field_simp
      ring
    apply sub_pos.mp
    rw [hid]
    exact mul_pos (by positivity) h1
  · have h : r ≠ 0 ∨ z ≠ 0 := by by_contra! hab; exact hr (hab.1.trans hab.2.symm)
    rcases h with h|h <;> positivity

#print axioms frontier
#print axioms positiveDefects
end
end OAMD.Quartic

namespace OAMD.Quartic
noncomputable section

theorem tightWeights {u v : ℕ} (hu : 0 < u) (hv : v=u+1 ∨ v=u+2)
    {t : ℝ} (ht : 0 < t) :
    let N : ℝ := ↑(u+v)
    let a := 6-alpha N (mult N u v) t
    let b := 6-beta N (6-a) t
    let r := (1+(v:ℝ)*t)/((u:ℝ)-v)
    let x := sample u v r (-t-r)
    (∀ y : Fin (u+v) → ℝ, works a b y) ∧
      loss a b x = 0 ∧ 0 < D x ∧ 0 < p x 1^2*p x 2 := by
  let N : ℝ := ↑(u+v)
  let a := 6-alpha N (mult N u v) t
  let b := 6-beta N (6-a) t
  let r := (1+(v:ℝ)*t)/((u:ℝ)-v)
  let z := -t-r
  have hn : 0 < u+v := by omega
  have hn' : 0 < N := by unfold N; positivity
  have hd : (u:ℝ) ≠ v := by exact_mod_cast (show u ≠ v by omega)
  have hs : (u:ℝ)*r+v*z=1 := by
    have hr : r*((u:ℝ)-v) = 1+(v:ℝ)*t := div_mul_cancel₀ _ (sub_ne_zero.mpr hd)
    unfold z
    linarith only [hr]
  have hz : r+z= -t := by unfold z; ring
  have hf : passes N (mult N u v) (6-a) (6-b) ∧
      base N (6-b) = mult N u v * gain N (6-a) (6-b) t := by
    unfold b a
    simp only [sub_sub_cancel]
    exact frontier hn' (multSize hu hv).1 ht
  obtain ⟨h₁,h₂⟩ := fixedOriginal hu hv a b
  refine ⟨h₁.mpr (h₂.mpr hf.1),?_,positiveDefects hu hv ht hs hz⟩
  change loss a b (sample u v r z) = 0
  rw [lossLevels _ hn a b rfl (sampleLevels u v r z),
      collapse hn' hs (Nat.cast_add u v).symm hd (show r+z= -t*1 by rw [hz,mul_one]),
      hf.2,sub_self,mul_zero]

theorem four :
    (∀ y : Fin 4 → ℝ, works (78/43) (192/43) y) ∧
    loss (78/43) (192/43) (sample 1 3 (-2) 1) = 0 ∧
    ¬ region (78/43) (192/43) := by
  have hh := tightWeights (u:=1) (v:=3) (by decide) (by decide) (t:=1) (by norm_num)
  norm_num [alpha,beta,denom,mult] at hh
  exact ⟨hh.1, hh.2.1, by norm_num [region]⟩

#print axioms tightWeights
#print axioms four
end
end OAMD.Quartic

namespace OAMD.Quartic
theorem five :
    loss (78/43) (192/43) (sample 2 3 (-4) 3) = -1647/43 := by
  rw [lossLevels _ (by decide) _ _ rfl (sampleLevels _ _ _ _)]
  norm_num [formula,base,B0]

#print axioms five
end OAMD.Quartic
