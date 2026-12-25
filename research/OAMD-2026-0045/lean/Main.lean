import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-!
# The trust-region step plus line search at the analytic centre: the sharp worst case

Question: T. Zhang, Y. Xia, "Sharp Dikin Ellipsoid Bounds at the Analytic Center of Convex Quadratic
Inequalities", arXiv:2612.34341v1, Section 5 (last sentence).

* `guarantee_of_le`   : lower bound, every number `m ≥ 2` of constraints, every dimension.
* `le_of_guarantee`   : a planar system showing that the bound is attained.
* `sharp_guarantee`   : the exact constant `min_{0 ≤ w ≤ 1} φ m w` for `2 ≤ m ≤ 15`.
* `two_constraints`   : for `m = 2` the constant lies in `[0.30099, 0.301)`. This value was found first by
  Zhonghan Wang (preprint of 23 December 2026).
* `barrier_second_deriv` : `hess` is the second derivative of the logarithmic barrier.
-/

namespace OAMD.DikinLine

open Finset

/-- Two members of a sum of nonnegative terms. -/
lemma two_le_sum {m : ℕ} (f : Fin m → ℝ) (hf : ∀ k, 0 ≤ f k) {i j : Fin m} (h : i ≠ j) :
    f i + f j ≤ ∑ k, f k := by
  rw [← Finset.sum_pair h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hf k)

lemma one_le_sum {m : ℕ} (f : Fin m → ℝ) (hf : ∀ k, 0 ≤ f k) (i : Fin m) :
    f i ≤ ∑ k, f k :=
  Finset.single_le_sum (fun k _ => hf k) (Finset.mem_univ i)

/-- Along a line through the analytic centre one of two prescribed points is feasible. -/
lemma line_lemma {m : ℕ} (hm : 2 ≤ m) (ξ β : Fin m → ℝ) (hβ : ∀ i, 0 ≤ β i)
    (hξ : ∑ i, ξ i = 0) {ρ p b δ : ℝ} (hN : ∑ i, (β i + ξ i ^ 2) = ρ) (hb : 0 < b)
    (hδ : 0 ≤ δ) (hpb : p - b = ((m : ℝ) - 1) * δ) (hδb : δ ≤ b)
    (hρ : ρ = p ^ 2 + b ^ 2 + ((m : ℝ) - 1) * δ ^ 2) :
    (∀ i, 2 * ξ i * p + β i ≤ 2 * p ^ 2) ∨ (∀ i, -(2 * ξ i * b) + β i ≤ 2 * b ^ 2) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hcon
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < p := by nlinarith
  rw [Finset.sum_add_distrib] at hN
  have hs : ∑ k, (ξ k + δ) ^ 2 = ∑ k, ξ k ^ 2 + m * δ ^ 2 := by
    have : ∀ k, (ξ k + δ) ^ 2 = ξ k ^ 2 + (2 * δ) * ξ k + δ ^ 2 := fun k => by ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hξ]
    simp
  by_cases hij : i = j
  · subst hij
    have h1 := one_le_sum β hβ i
    have h2 := one_le_sum (fun k => (ξ k + δ) ^ 2) (fun k => sq_nonneg _) i
    beta_reduce at h2
    have e1 : 0 < (m * δ + b) * (2 * ξ i * p + β i - 2 * p ^ 2) := by
      apply mul_pos <;> nlinarith
    have e2 : 0 ≤ (b - δ) * (-(2 * ξ i * b) + β i - 2 * b ^ 2) :=
      mul_nonneg (by linarith) (by linarith)
    have e3 : 0 ≤ (p + b) * (ξ i - (p - b)) ^ 2 := by positivity
    have e4 : (p + b) * (β i + ((ξ i + δ) ^ 2 - m * δ ^ 2)) ≤ (p + b) * ρ :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hp' : p = b + ((m : ℝ) - 1) * δ := by linarith
    subst hp'
    subst hρ
    nlinarith
  · have h1 := two_le_sum β hβ hij
    have h2 := two_le_sum (fun k => (ξ k + δ) ^ 2) (fun k => sq_nonneg _) hij
    beta_reduce at h2
    have e2 : 0 ≤ (b - δ) * (-(2 * ξ j * b) + β j - 2 * b ^ 2) :=
      mul_nonneg (by linarith) (by linarith)
    have e5 : 0 ≤ δ * β j := mul_nonneg hδ (hβ j)
    have e3 : 0 ≤ (ξ i + δ - p) ^ 2 := sq_nonneg _
    have e4 : 0 ≤ (ξ j + δ - (δ - b)) ^ 2 := sq_nonneg _
    have key : β i + β j + (ξ i + δ) ^ 2 + (ξ j + δ) ^ 2 - m * δ ^ 2 ≤ ρ := by linarith
    have hp' : p = b + ((m : ℝ) - 1) * δ := by linarith
    have hb1 : b * (β i + β j + (ξ i + δ) ^ 2 + (ξ j + δ) ^ 2 - m * δ ^ 2) ≤ b * ρ :=
      mul_le_mul_of_nonneg_left key hb.le
    have hb2 : 0 < b * (2 * ξ i * p + β i - 2 * p ^ 2) := mul_pos hb (by linarith)
    have hb3 : 0 ≤ b * (ξ i + δ - p) ^ 2 := by positivity
    have hb4 : 0 ≤ b * (ξ j + δ - (δ - b)) ^ 2 := by positivity
    subst hp'
    subst hρ
    nlinarith

/-- Quadratic that is nonnegative near zero. -/
lemma quad_near {g s ε : ℝ} (hε : 0 < ε) (h : ∀ t, 0 < t → t ≤ ε → 0 ≤ t * g + t ^ 2 * s) :
    0 ≤ g := by
  by_contra hg
  push Not at hg
  have hs : 0 < |s| + 1 := by positivity
  set t := min ε (-g / (2 * (|s| + 1))) with ht
  have ht0 : 0 < t := lt_min hε (div_pos (by linarith) (by positivity))
  have h1 := h t ht0 (min_le_left _ _)
  have h2 : t * (2 * (|s| + 1)) ≤ -g := by
    have := min_le_right ε (-g / (2 * (|s| + 1)))
    rw [← ht] at this
    rwa [le_div_iff₀ (by positivity)] at this
  have h3 : 0 ≤ g + t * s := by
    have : 0 ≤ t * (g + t * s) := by nlinarith
    exact nonneg_of_mul_nonneg_right this ht0
  have h4 : t * s ≤ t * |s| := mul_le_mul_of_nonneg_left (le_abs_self s) ht0.le
  nlinarith

section TRS
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Optimality conditions for a minimiser of a quadratic function over a semidefinite ball. -/
lemma trs (Hb Sf : LinearMap.BilinForm ℝ V) (G : V →ₗ[ℝ] ℝ)
    (hsym : ∀ x y, Hb x y = Hb y x) (hSs : ∀ x y, Sf x y = Sf y x) (hpos : ∀ x, 0 ≤ Hb x x)
    {ρ : ℝ} (hρ : 0 < ρ) (u : V) (hu : Hb u u ≤ ρ)
    (hmin : ∀ d, Hb (u + d) (u + d) ≤ ρ → 0 ≤ G d + Sf d d / 2) :
    ∃ l : ℝ, 0 ≤ l ∧ l * (ρ - Hb u u) = 0 ∧
      ∀ d, 0 ≤ G d + Sf d d / 2 + l / 2 * (Hb (u + d) (u + d) - Hb u u) := by
  have hexp : ∀ d (t : ℝ), Hb (u + t • d) (u + t • d)
      = Hb u u + 2 * t * Hb u d + t ^ 2 * Hb d d := by
    intro d t
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [hsym d u]; ring
  have hq : ∀ d (t : ℝ), G (t • d) + Sf (t • d) (t • d) / 2
      = t * G d + t ^ 2 * (Sf d d / 2) := by
    intro d t
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  rcases hu.lt_or_eq with hlt | heq
  · -- interior
    have hsmall : ∀ d, ∃ ε : ℝ, 0 < ε ∧ ∀ t, 0 < t → t ≤ ε →
        0 ≤ t * G d + t ^ 2 * (Sf d d / 2) := by
      intro d
      set K := 2 * |Hb u d| + Hb d d + 1 with hK
      have hK0 : 0 < K := by have := hpos d; positivity
      refine ⟨min 1 ((ρ - Hb u u) / K), lt_min one_pos (div_pos (by linarith) hK0), ?_⟩
      intro t ht hte
      rw [← hq]
      apply hmin
      rw [hexp]
      have h1 : t ≤ 1 := hte.trans (min_le_left _ _)
      have h2 : t * K ≤ ρ - Hb u u := by
        have := hte.trans (min_le_right _ _)
        rwa [le_div_iff₀ hK0] at this
      have h3 : t * Hb u d ≤ t * |Hb u d| := mul_le_mul_of_nonneg_left (le_abs_self _) ht.le
      have h4 : t ^ 2 * Hb d d ≤ t * Hb d d := by
        apply mul_le_mul_of_nonneg_right _ (hpos d); nlinarith
      nlinarith
    have hG : ∀ d, 0 ≤ G d := fun d => by
      obtain ⟨ε, h0, h⟩ := hsmall d
      exact quad_near h0 h
    have hG0 : ∀ d, G d = 0 := fun d => by
      have h1 := hG d
      have h2 := hG (-d)
      rw [map_neg] at h2; linarith
    refine ⟨0, le_rfl, by ring, fun d => ?_⟩
    obtain ⟨ε, h0, h⟩ := hsmall d
    have h1 := h ε h0 le_rfl
    rw [hG0] at h1 ⊢
    have : 0 ≤ Sf d d / 2 := by
      have h2 : 0 < ε ^ 2 := by positivity
      by_contra hc
      push Not at hc
      nlinarith
    linarith
  · -- boundary
    have hdesc : ∀ d, Hb u d < 0 → 0 ≤ G d := by
      intro d hd
      have hK : 0 < Hb d d + 1 := by linarith [hpos d]
      apply quad_near (s := Sf d d / 2) (ε := -Hb u d / (Hb d d + 1)) (div_pos (by linarith) hK)
      intro t ht hte
      rw [← hq]
      apply hmin
      rw [hexp, heq]
      rw [le_div_iff₀ hK] at hte
      nlinarith
    set l := -G u / ρ with hl
    have hl0 : 0 ≤ l := by
      have := hdesc (-u) (by rw [map_neg, heq]; linarith)
      rw [map_neg] at this
      exact div_nonneg this hρ.le
    have hGu : G u = -l * ρ := by rw [hl]; field_simp
    have hperp : ∀ e, Hb u e = 0 → 0 ≤ G e := by
      intro e he
      apply quad_near (g := G e) (s := -G u * 1 + 0) (ε := 1) one_pos
      intro t ht _
      have := hdesc (e - t • u) (by
        rw [map_sub, map_smul, he, heq, smul_eq_mul]; nlinarith)
      rw [map_sub, map_smul, smul_eq_mul] at this
      nlinarith
    have hGlin : ∀ d, G d = -l * Hb u d := by
      intro d
      have he : Hb u (d - (Hb u d / ρ) • u) = 0 := by
        rw [map_sub, map_smul, heq, smul_eq_mul]; field_simp; ring
      have h1 := hperp _ he
      have h2 := hperp (-(d - (Hb u d / ρ) • u)) (by rw [map_neg, he, neg_zero])
      rw [map_neg] at h2
      have h3 : G (d - (Hb u d / ρ) • u) = 0 := by linarith
      rw [map_sub, map_smul, smul_eq_mul, hGu] at h3
      have : Hb u d / ρ * (-l * ρ) = -l * Hb u d := by field_simp
      linarith
    have hP1 : ∀ d, Hb u d ≠ 0 → 0 ≤ Sf d d + l * Hb d d := by
      intro d hd
      have hdd : 0 < Hb d d := by
        rcases (hpos d).lt_or_eq with h | h
        · exact h
        · exfalso
          have h1 := hpos (u + (-(ρ + 1) / (2 * Hb u d)) • d)
          rw [hexp, heq, ← h] at h1
          have : 2 * (-(ρ + 1) / (2 * Hb u d)) * Hb u d = -(ρ + 1) := by field_simp
          rw [this] at h1; linarith
      set s := -2 * Hb u d / Hb d d with hs
      have hs0 : s ≠ 0 := by
        rw [hs]; exact div_ne_zero (mul_ne_zero (by norm_num) hd) hdd.ne'
      have hsd : s * Hb d d = -2 * Hb u d := by rw [hs]; field_simp
      have hsd2 : s ^ 2 * Hb d d = -2 * s * Hb u d := by
        have : s ^ 2 * Hb d d = s * (s * Hb d d) := by ring
        rw [this, hsd]; ring
      have h1 := hmin (s • d) (by rw [hexp, heq]; linarith)
      rw [hq, hGlin] at h1
      have h2 : 0 ≤ s ^ 2 * (Sf d d + l * Hb d d) := by
        have : s ^ 2 * (Sf d d + l * Hb d d) = s ^ 2 * Sf d d + l * (s ^ 2 * Hb d d) := by ring
        rw [this, hsd2]; linarith
      have h3 : 0 < s ^ 2 := by positivity
      exact nonneg_of_mul_nonneg_right h2 h3
    have hP : ∀ d, 0 ≤ Sf d d + l * Hb d d := by
      intro d
      by_cases hd : Hb u d = 0
      · have hall : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ t * (Sf d d + l * Hb d d)
            + t ^ 2 * (2 * Sf d u + t * (Sf u u + l * ρ)) := by
          intro t ht _
          have h1 := hP1 (d + t • u) (by
            rw [map_add, map_smul, hd, heq, smul_eq_mul]; positivity)
          simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
            smul_eq_mul] at h1
          rw [hsym d u, hd, heq, hSs u d] at h1
          nlinarith
        by_contra hc
        push Not at hc
        set c := Sf d d + l * Hb d d
        set K := |2 * Sf d u| + |Sf u u + l * ρ|
        have hK : 0 ≤ K := by positivity
        have : 0 ≤ c := by
          apply quad_near (s := K) (ε := 1) one_pos
          intro t ht ht1
          have h1 := hall t ht ht1
          have h2 : 2 * Sf d u + t * (Sf u u + l * ρ) ≤ K := by
            have a1 := le_abs_self (2 * Sf d u)
            have a2 := le_abs_self (Sf u u + l * ρ)
            have a3 := abs_nonneg (Sf u u + l * ρ)
            have a4 : t * (Sf u u + l * ρ) ≤ t * |Sf u u + l * ρ| :=
              mul_le_mul_of_nonneg_left a2 ht.le
            have a5 : t * |Sf u u + l * ρ| ≤ 1 * |Sf u u + l * ρ| :=
              mul_le_mul_of_nonneg_right ht1 a3
            simp only [K]; linarith
          have h3 : t ^ 2 * (2 * Sf d u + t * (Sf u u + l * ρ)) ≤ t ^ 2 * K :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          linarith
        linarith
      · exact hP1 d hd
    refine ⟨l, hl0, by rw [heq]; ring, fun d => ?_⟩
    have h1 := hexp d 1
    rw [one_smul] at h1
    rw [h1, hGlin]
    have := hP d
    nlinarith

end TRS

/-- A system of `m` convex quadratic inequalities `slack i x ≥ 0` in `ℝⁿ`. -/
structure QSystem (m n : ℕ) where
  Q : Fin m → LinearMap.BilinForm ℝ (Fin n → ℝ)
  c : Fin m → ((Fin n → ℝ) →ₗ[ℝ] ℝ)
  d : Fin m → ℝ
  symm : ∀ i x y, Q i x y = Q i y x
  nonneg : ∀ i x, 0 ≤ Q i x x

namespace QSystem
variable {m n : ℕ} (S : QSystem m n)

/-- `g_i(x) = d_i - c_iᵀ x - ½ xᵀ Q_i x`. -/
noncomputable def slack (i : Fin m) (x : Fin n → ℝ) : ℝ := S.d i - S.c i x - S.Q i x x / 2

/-- The feasible set. -/
def F : Set (Fin n → ℝ) := {x | ∀ i, 0 ≤ S.slack i x}

/-- The logarithmic barrier. -/
noncomputable def barrier (x : Fin n → ℝ) : ℝ := ∑ i, -Real.log (S.slack i x)

/-- `xc` minimises the barrier over the strictly feasible points. -/
def IsAnalyticCenter (xc : Fin n → ℝ) : Prop :=
  (∀ i, 0 < S.slack i xc) ∧ ∀ y, (∀ i, 0 < S.slack i y) → S.barrier xc ≤ S.barrier y

/-- The Hessian form of the barrier at `xc`. -/
noncomputable def hess (xc y : Fin n → ℝ) : ℝ :=
  ∑ i, (S.Q i y y / S.slack i xc + ((S.c i y + S.Q i xc y) / S.slack i xc) ^ 2)

end QSystem

/-- A quadratic objective, not assumed convex. -/
structure Quad (n : ℕ) where
  A : LinearMap.BilinForm ℝ (Fin n → ℝ)
  b : (Fin n → ℝ) →ₗ[ℝ] ℝ
  k : ℝ
  symm : ∀ x y, A x y = A y x

noncomputable def Quad.val {n : ℕ} (q : Quad n) (x : Fin n → ℝ) : ℝ := q.A x x / 2 + q.b x + q.k

/-- A run of the method of Zhang and Xia: a minimiser `xh` over the inner ellipsoid at the analytic
centre `xc`, then a minimiser `xout` of `q` on the feasible part of the line through `xc` and `xh`. -/
structure IsRun {m n : ℕ} (S : QSystem m n) (q : Quad n) (xc xh xout : Fin n → ℝ) : Prop where
  bdd : Bornology.IsBounded S.F
  center : S.IsAnalyticCenter xc
  ball : S.hess xc (xh - xc) ≤ ((m : ℝ) + 1) / m
  trs : ∀ x, S.hess xc (x - xc) ≤ ((m : ℝ) + 1) / m → q.val xh ≤ q.val x
  out_mem : xout ∈ S.F
  out_line : ∃ t : ℝ, xout = xc + t • (xh - xc)
  out_min : ∀ t : ℝ, xc + t • (xh - xc) ∈ S.F → q.val xout ≤ q.val (xc + t • (xh - xc))

/-- Range quality at least `α` for every run with `m` constraints, in every dimension. -/
def Guarantee (m : ℕ) (α : ℝ) : Prop :=
  ∀ (n : ℕ) (S : QSystem m n) (q : Quad n) (xc xh xout xmin xmax : Fin n → ℝ),
    IsRun S q xc xh xout → xmin ∈ S.F → (∀ x ∈ S.F, q.val xmin ≤ q.val x) →
    xmax ∈ S.F → (∀ x ∈ S.F, q.val x ≤ q.val xmax) →
    q.val xout - q.val xmin ≤ (1 - α) * (q.val xmax - q.val xmin)

noncomputable def X (m : ℕ) (w : ℝ) : ℝ := 1 + √(1 + 4 * ((m : ℝ) + 1) / (m - 1) * w ^ 2)

noncomputable def φ (m : ℕ) (w : ℝ) : ℝ :=
  (m * X m w + (m + 1) * w ^ 2) / ((m + 1) * (1 + w) * (m ^ 2 + w))

section Normalised
variable {m n : ℕ} (S : QSystem m n) (xc : Fin n → ℝ)

noncomputable def al (i : Fin m) : (Fin n → ℝ) →ₗ[ℝ] ℝ := (S.slack i xc)⁻¹ • (S.c i + S.Q i xc)

noncomputable def Hb : LinearMap.BilinForm ℝ (Fin n → ℝ) :=
  ∑ i, ((S.slack i xc)⁻¹ • S.Q i + (al S xc i).smulRight (al S xc i))

lemma al_apply (i : Fin m) (y) : al S xc i y = (S.c i y + S.Q i xc y) / S.slack i xc := by
  simp [al]; ring

lemma Hb_apply (x y) : Hb S xc x y =
    ∑ i, (S.Q i x y / S.slack i xc + al S xc i x * al S xc i y) := by
  simp only [Hb, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma hess_eq (y) : S.hess xc y = Hb S xc y y := by
  rw [Hb_apply, QSystem.hess]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [al_apply]; ring

lemma Hb_symm (x y) : Hb S xc x y = Hb S xc y x := by
  rw [Hb_apply, Hb_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [S.symm]; ring

variable {S xc}

lemma slack_add (h : ∀ i, 0 < S.slack i xc) (i : Fin m) (y) :
    S.slack i (xc + y) = S.slack i xc * (1 - al S xc i y - S.Q i y y / S.slack i xc / 2) := by
  have h0 := (h i).ne'
  rw [al_apply]
  have : S.slack i xc * (1 - (S.c i y + S.Q i xc y) / S.slack i xc - S.Q i y y / S.slack i xc / 2)
      = S.slack i xc - (S.c i y + S.Q i xc y) - S.Q i y y / 2 := by field_simp
  rw [this]
  simp only [QSystem.slack, map_add, LinearMap.add_apply]
  rw [S.symm i y xc]; ring

lemma mem_F (h : ∀ i, 0 < S.slack i xc) (y) :
    xc + y ∈ S.F ↔ ∀ i, al S xc i y + S.Q i y y / S.slack i xc / 2 ≤ 1 := by
  refine forall_congr' fun i => ?_
  rw [slack_add h, mul_nonneg_iff_of_pos_left (h i)]
  constructor <;> intro h <;> linarith

/-- Stationarity of the barrier at its minimiser. -/
lemma sum_al (hc : S.IsAnalyticCenter xc) (y) : ∑ i, al S xc i y = 0 := by
  obtain ⟨h, hmin⟩ := hc
  have hd : ∀ i, HasDerivAt (fun t : ℝ => S.slack i (xc + t • y))
      (-(S.slack i xc * al S xc i y)) 0 := by
    intro i
    have he : (fun t : ℝ => S.slack i (xc + t • y)) = fun t =>
        S.slack i xc * (1 - t * al S xc i y - t ^ 2 * (S.Q i y y / S.slack i xc / 2)) := by
      funext t
      rw [slack_add h]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
    rw [he]
    have h1 : HasDerivAt (fun t : ℝ => t * al S xc i y) (1 * al S xc i y) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul_const _
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * (S.Q i y y / S.slack i xc / 2))
        (((2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1) * (S.Q i y y / S.slack i xc / 2)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const _
    have h3 := ((h1.const_sub 1).sub h2).const_mul (S.slack i xc)
    convert h3 using 1
    simp
  have h0 : ∀ i, S.slack i (xc + (0 : ℝ) • y) = S.slack i xc := fun i => by simp
  have hb : HasDerivAt (fun t : ℝ => S.barrier (xc + t • y))
      (∑ i, -((-(S.slack i xc * al S xc i y)) / S.slack i xc)) 0 := by
    unfold QSystem.barrier
    apply HasDerivAt.fun_sum
    intro i _
    have := ((hd i).log (by rw [h0]; exact (h i).ne')).neg
    rwa [h0] at this
  have hloc : IsLocalMin (fun t : ℝ => S.barrier (xc + t • y)) 0 := by
    have hev : ∀ᶠ t in nhds (0 : ℝ), ∀ i, 0 < S.slack i (xc + t • y) := by
      rw [Filter.eventually_all]
      intro i
      exact (hd i).continuousAt.eventually (lt_mem_nhds (by
        show 0 < S.slack i (xc + (0 : ℝ) • y)
        rw [h0]; exact h i))
    filter_upwards [hev] with t ht
    simpa using hmin _ ht
  have := hloc.hasDerivAt_eq_zero hb
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := (h i).ne'
  field_simp

/-- Outer ellipsoid. -/
lemma outer (hc : S.IsAnalyticCenter xc) (y) (hy : xc + y ∈ S.F) :
    Hb S xc y y ≤ (m : ℝ) ^ 2 + m := by
  have hs := sum_al hc y
  rw [mem_F hc.1] at hy
  have hB : ∀ i, 0 ≤ S.Q i y y / S.slack i xc := fun i => div_nonneg (S.nonneg i y) (hc.1 i).le
  have hw : ∀ i, 0 ≤ 1 - al S xc i y := fun i => by linarith [hy i, hB i]
  have h1 : ∑ i, (1 - al S xc i y) = m := by
    rw [Finset.sum_sub_distrib, hs]; simp
  have h2 : ∑ i, (1 - al S xc i y) ^ 2 ≤ (∑ i, (1 - al S xc i y)) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => hw i)
  rw [h1] at h2
  rw [Hb_apply]
  calc ∑ i, (S.Q i y y / S.slack i xc + al S xc i y * al S xc i y)
      ≤ ∑ i, (1 + (1 - al S xc i y) ^ 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        nlinarith [hy i]
    _ ≤ (m : ℝ) ^ 2 + m := by
        rw [Finset.sum_add_distrib]; simp; linarith

/-- Inner ellipsoid. -/
lemma inner (hm : 2 ≤ m) (hc : S.IsAnalyticCenter xc) (y) (hy : Hb S xc y y ≤ ((m : ℝ) + 1) / m) :
    xc + y ∈ S.F := by
  have hs := sum_al hc y
  rw [mem_F hc.1]
  intro i
  have hB : ∀ i, 0 ≤ S.Q i y y / S.slack i xc := fun i => div_nonneg (S.nonneg i y) (hc.1 i).le
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [Hb_apply, Finset.sum_add_distrib] at hy
  have h1 := one_le_sum _ hB i
  -- shift by `δ = 1/m`
  have h2 := one_le_sum (fun k => (al S xc k y + 1 / m) ^ 2) (fun k => sq_nonneg _) i
  have h3 : ∑ k, (al S xc k y + 1 / m) ^ 2 = ∑ k, al S xc k y * al S xc k y + 1 / m := by
    have : ∀ k, (al S xc k y + 1 / m) ^ 2
        = al S xc k y * al S xc k y + (2 / m) * al S xc k y + 1 / m ^ 2 := fun k => by ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
    simp; field_simp
  rw [h3] at h2
  have h4 : ((m : ℝ) + 1) / m = 1 + 1 / m := by field_simp
  rw [h4] at hy
  nlinarith [sq_nonneg (al S xc i y + 1 / m - 1)]

end Normalised

lemma X_facts {m : ℕ} (hm : 2 ≤ m) (w : ℝ) :
    2 ≤ X m w ∧ X m w ^ 2 = 2 * X m w + 4 * ((m : ℝ) + 1) / (m - 1) * w ^ 2 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hK : 0 ≤ 4 * ((m : ℝ) + 1) / (m - 1) * w ^ 2 := by
    apply mul_nonneg _ (sq_nonneg _)
    apply div_nonneg <;> linarith
  have h1 : √(1 + 4 * ((m : ℝ) + 1) / (m - 1) * w ^ 2) ^ 2 = 1 + 4 * ((m : ℝ) + 1) / (m - 1) * w ^ 2 :=
    Real.sq_sqrt (by linarith)
  have h2 : 1 ≤ √(1 + 4 * ((m : ℝ) + 1) / (m - 1) * w ^ 2) := by
    rw [Real.one_le_sqrt]; linarith
  constructor
  · unfold X; linarith
  · unfold X; nlinarith

/-- The half-width `M` of the search segment, measured from the point `-w`. -/
noncomputable def Mw (m : ℕ) (w : ℝ) : ℝ := √((m : ℝ) / (m + 1) * X m w + w ^ 2)

lemma Mw_facts {m : ℕ} (hm : 2 ≤ m) {w : ℝ} (_hw : 0 ≤ w) :
    w < Mw m w ∧ Mw m w ^ 2 = (m : ℝ) / (m + 1) * X m w + w ^ 2 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨hX, -⟩ := X_facts hm w
  have h0 : 0 < (m : ℝ) / (m + 1) * X m w := by positivity
  constructor
  · unfold Mw
    apply Real.lt_sqrt_of_sq_lt; linarith
  · unfold Mw
    exact Real.sq_sqrt (by positivity)

lemma phi_eq {m : ℕ} (hm : 2 ≤ m) {w : ℝ} (hw : 0 ≤ w) :
    φ m w = Mw m w ^ 2 / ((1 + w) * ((m : ℝ) ^ 2 + w)) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [(Mw_facts hm hw).2, φ]
  field_simp

/-- Algebraic core of `pb_facts`. -/
lemma pb_alg {m w M x p b δ : ℝ} (hm' : 2 ≤ m) (hw : 0 ≤ w) (hw2 : 2 * w ≤ m - 1) (hX : 2 ≤ x)
    (hX2 : x ^ 2 = 2 * x + 4 * (m + 1) / (m - 1) * w ^ 2) (hM : w < M)
    (hM2 : M ^ 2 = m / (m + 1) * x + w ^ 2) (hp : p * (M - w) = 1) (hb : b * (M + w) = 1)
    (hδ : δ * (m * (m - 1) * x) = 2 * w * (m + 1)) :
    0 < b ∧ 0 ≤ δ ∧ p - b = (m - 1) * δ ∧ δ ≤ b ∧
      (m + 1) / m = p ^ 2 + b ^ 2 + (m - 1) * δ ^ 2 := by
  have hm1 : 0 < m - 1 := by linarith
  have hm0 : 0 < m := by linarith
  have hx0 : 0 < x := by linarith
  have hMw : 0 < M - w := by linarith
  have hMw' : 0 < M + w := by linarith
  have hb0 : 0 < b := by
    by_contra hc
    push Not at hc
    have := mul_nonneg (neg_nonneg.mpr hc) hMw'.le
    linarith
  have hprod : (m + 1) * ((M - w) * (M + w)) = m * x := by
    have : (M - w) * (M + w) = m / (m + 1) * x := by linear_combination hM2
    rw [this]; field_simp
  have hpb1 : p * b * (m * x) = m + 1 := by
    rw [← hprod]; linear_combination (m + 1) * b * (M + w) * hp + (m + 1) * hb
  have hpb2 : p - b = 2 * w * (p * b) := by
    linear_combination b * hp - p * hb
  have hmx : 0 < m * x := by positivity
  have hpbd : p - b = (m - 1) * δ := by
    have h1 : (p - b) * (m * x) = (m - 1) * δ * (m * x) := by
      rw [hpb2]; linear_combination 2 * w * hpb1 - hδ
    exact mul_right_cancel₀ hmx.ne' h1
  have hδ0 : 0 ≤ δ := by
    by_contra hc
    push Not at hc
    have h1 : 0 < (-δ) * (m * (m - 1) * x) := by
      apply mul_pos (by linarith); positivity
    have h2 : 0 ≤ 2 * w * (m + 1) := by positivity
    linarith
  have hX3 : (m - 1) * x ^ 2 = 2 * (m - 1) * x + 4 * (m + 1) * w ^ 2 := by
    rw [hX2]; field_simp
  refine ⟨hb0, hδ0, hpbd, ?_, ?_⟩
  · have hxm : x ≤ m + 1 := by
      by_contra hc
      push Not at hc
      have h2 : (2 * w) ^ 2 ≤ (m - 1) ^ 2 := pow_le_pow_left₀ (by linarith) hw2 2
      have h3 : (m - 1) * (m + 1) < (x - 2) * x := by
        apply mul_lt_mul'' <;> linarith
      have h4 := mul_lt_mul_of_pos_left h3 hm1
      have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ m + 1 by linarith)
      nlinarith
    have h5 : 4 * (m + 1) * w ^ 2 ≤ (m - 1) ^ 2 * x := by
      have : (m - 1) * x * (x - 2) ≤ (m - 1) * x * (m - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    have hsq : ((m + 1) * w) ^ 2 ≤ ((m - 1) * M) ^ 2 := by
      have h6 : (m + 1) * M ^ 2 = m * x + (m + 1) * w ^ 2 := by
        rw [hM2]; field_simp
      have h7 := mul_le_mul_of_nonneg_left h5 hm0.le
      have h8 : (m + 1) * ((m + 1) * w) ^ 2 ≤ (m + 1) * ((m - 1) * M) ^ 2 := by
        have e1 : (m + 1) * ((m - 1) * M) ^ 2 = (m - 1) ^ 2 * ((m + 1) * M ^ 2) := by ring
        rw [e1, h6]
        nlinarith
      exact le_of_mul_le_mul_left h8 (by linarith)
    have hkey : (m + 1) * w ≤ (m - 1) * M :=
      le_of_sq_le_sq hsq (mul_nonneg hm1.le (by linarith))
    have hle : p ≤ m * b := by
      have h1 : 0 ≤ p * b * ((m - 1) * M - (m + 1) * w) := by
        have : 0 ≤ p * b := by
          by_contra hc
          push Not at hc
          have := mul_pos (neg_pos.mpr hc) hmx
          linarith
        exact mul_nonneg this (by linarith)
      have h2 : p * b * ((m - 1) * M - (m + 1) * w) = m * b - p := by
        linear_combination m * b * hp - p * hb
      linarith
    have : (m - 1) * δ ≤ (m - 1) * b := by rw [← hpbd]; linarith
    exact le_of_mul_le_mul_left this hm1
  · have h1 : p ^ 2 + b ^ 2 + (m - 1) * δ ^ 2 = 2 * (p * b) + m * (m - 1) * δ ^ 2 := by
      linear_combination (p - b + (m - 1) * δ) * hpbd
    rw [h1, div_eq_iff hm0.ne']
    have h2 : (m + 1) * ((m - 1) * x ^ 2)
        = (2 * (p * b) + m * (m - 1) * δ ^ 2) * m * ((m - 1) * x ^ 2) := by
      have e : (2 * (p * b) + m * (m - 1) * δ ^ 2) * m * ((m - 1) * x ^ 2)
          = 2 * (m - 1) * x * (p * b * (m * x)) + (δ * (m * (m - 1) * x)) ^ 2 := by ring
      rw [e, hpb1, hδ]
      linear_combination (m + 1) * hX3
    exact mul_right_cancel₀ (by positivity) h2

/-- The numbers `p = 1/(M-w)`, `b = 1/(M+w)`, `δ = (p-b)/(m-1)` satisfy the hypotheses of
`line_lemma`. -/
lemma pb_facts {m : ℕ} (hm : 2 ≤ m) {w : ℝ} (hw : 0 ≤ w) (hw2 : 2 * w ≤ (m : ℝ) - 1) :
    let p := 1 / (Mw m w - w); let b := 1 / (Mw m w + w)
    let δ := 2 * w * (m + 1) / (m * (m - 1) * X m w)
    0 < b ∧ 0 ≤ δ ∧ p - b = ((m : ℝ) - 1) * δ ∧ δ ≤ b ∧
      ((m : ℝ) + 1) / m = p ^ 2 + b ^ 2 + ((m : ℝ) - 1) * δ ^ 2 := by
  intro p b δ
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < m - 1 := by linarith
  obtain ⟨hX, hX2⟩ := X_facts hm w
  obtain ⟨hM, hM2⟩ := Mw_facts hm hw
  refine pb_alg hm' hw hw2 hX hX2 hM hM2 ?_ ?_ ?_
  · exact one_div_mul_cancel (by linarith)
  · exact one_div_mul_cancel (by linarith)
  · apply div_mul_cancel₀
    have : 0 < (m : ℝ) * (m - 1) * X m w := by
      apply mul_pos (mul_pos (by linarith) hm1); linarith
    exact this.ne'

section Lower
variable {m n : ℕ} {S : QSystem m n} {xc : Fin n → ℝ}

lemma line_feasible (hm : 2 ≤ m) (hc : S.IsAnalyticCenter xc) (u : Fin n → ℝ)
    (hu : Hb S xc u u = ((m : ℝ) + 1) / m) {w : ℝ} (hw : 0 ≤ w) (hw2 : 2 * w ≤ (m : ℝ) - 1) :
    xc + (Mw m w - w) • u ∈ S.F ∨ xc + (-(Mw m w + w)) • u ∈ S.F := by
  obtain ⟨hb0, hδ0, hpb, hδb, hρ⟩ := pb_facts hm hw hw2
  obtain ⟨hM, -⟩ := Mw_facts hm hw
  have hB : ∀ i, 0 ≤ S.Q i u u / S.slack i xc := fun i => div_nonneg (S.nonneg i u) (hc.1 i).le
  have h := line_lemma hm (fun i => al S xc i u) (fun i => S.Q i u u / S.slack i xc) hB
    (sum_al hc u) (by rw [← hu, Hb_apply]; exact Finset.sum_congr rfl fun i _ => by ring)
    hb0 hδ0 hpb hδb hρ
  have h1 : 0 < Mw m w - w := by linarith
  have h2 : 0 < Mw m w + w := by linarith
  refine h.imp (fun h => ?_) (fun h => ?_)
  · rw [mem_F hc.1]
    intro i
    have := h i
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    have h3 := mul_le_mul_of_nonneg_left this (show 0 ≤ (Mw m w - w) ^ 2 / 2 by positivity)
    have e1 : (Mw m w - w) ^ 2 / 2 * (2 * al S xc i u * (1 / (Mw m w - w)) + S.Q i u u / S.slack i xc)
        = (Mw m w - w) * al S xc i u
          + (Mw m w - w) * ((Mw m w - w) * S.Q i u u) / S.slack i xc / 2 := by
      have := (hc.1 i).ne'
      field_simp
    have e2 : (Mw m w - w) ^ 2 / 2 * (2 * (1 / (Mw m w - w)) ^ 2) = 1 := by field_simp
    rw [e1, e2] at h3
    exact h3
  · rw [mem_F hc.1]
    intro i
    have := h i
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    have h3 := mul_le_mul_of_nonneg_left this (show 0 ≤ (Mw m w + w) ^ 2 / 2 by positivity)
    have e1 : (Mw m w + w) ^ 2 / 2 * (-(2 * al S xc i u * (1 / (Mw m w + w))) + S.Q i u u / S.slack i xc)
        = -(Mw m w + w) * al S xc i u
          + -(Mw m w + w) * (-(Mw m w + w) * S.Q i u u) / S.slack i xc / 2 := by
      have := (hc.1 i).ne'
      field_simp
    have e2 : (Mw m w + w) ^ 2 / 2 * (2 * (1 / (Mw m w + w)) ^ 2) = 1 := by field_simp
    rw [e1, e2] at h3
    exact h3

/-- The scalar heart of the lower bound. `f s = -Λ (s²-1) + P (s-1)²` is the objective on the search
line relative to the trust-region point. -/
lemma scalar_lower (hm : 2 ≤ m) {α : ℝ} (hα : 0 ≤ α)
    (hαφ : ∀ w, 0 ≤ w → w ≤ 1 → α ≤ φ m w) {Λ P qo qn qx : ℝ} (hΛ : 0 ≤ Λ) (hP : 0 ≤ P)
    (hn : -(Λ * ((m : ℝ) ^ 2 - 1)) ≤ qn) (feas : ℝ → Prop)
    (hf1 : ∀ s, s ^ 2 ≤ 1 → feas s)
    (hf2 : 0 < Λ → ∀ w, 0 ≤ w → 2 * w ≤ (m : ℝ) - 1 → feas (Mw m w - w) ∨ feas (-(Mw m w + w)))
    (ho : ∀ s, feas s → qo ≤ -Λ * (s ^ 2 - 1) + P * (s - 1) ^ 2)
    (hx : ∀ s, feas s → -Λ * (s ^ 2 - 1) + P * (s - 1) ^ 2 ≤ qx) :
    qo ≤ (1 - α) * qx + α * qn := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hα0 : α * (m * (m + 1)) ≤ 2 := by
    have h := hαφ 0 le_rfl zero_le_one
    have e : φ m 0 = 2 / (m * (m + 1)) := by
      simp only [φ, X]
      norm_num
      field_simp
    rwa [e, le_div_iff₀ (by positivity)] at h
  have hα1 : α * 6 ≤ 2 := by nlinarith
  have hαm : α * ((m : ℝ) ^ 2 + 1) ≤ 2 := by nlinarith
  have hx0 := hx 1 (hf1 1 (by norm_num))
  have ho0 := ho 1 (hf1 1 (by norm_num))
  norm_num at hx0 ho0
  have hn' := mul_le_mul_of_nonneg_left hn hα
  rcases hΛ.eq_or_lt with h0 | hpos
  · rw [← h0] at hn'
    have : 0 ≤ (1 - α) * qx := mul_nonneg (by linarith) hx0
    nlinarith
  by_cases hz : Λ ≤ 2 * P
  · -- `z ≥ 1/2`
    have h1 := hx (-1) (hf1 _ (by norm_num))
    norm_num at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - α by linarith)
    have h3 : α * (Λ * ((m : ℝ) ^ 2 - 1)) ≤ (1 - α) * (P * 4) := by
      have a1 : Λ * (α * ((m : ℝ) ^ 2 - 1)) ≤ Λ * (2 * (1 - α)) :=
        mul_le_mul_of_nonneg_left (by linarith) hpos.le
      have a2 : (1 - α) * (2 * Λ) ≤ (1 - α) * (P * 4) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    linarith
  · push Not at hz
    have hd : 0 < Λ - P := by linarith
    set w := P / (Λ - P) with hw
    have hw0 : 0 ≤ w := div_nonneg hP hd.le
    have hw1 : w < 1 := by rw [hw, div_lt_one hd]; linarith
    have hPw : P * (1 + w) = Λ * w := by rw [hw]; field_simp; ring
    have hLP : (Λ - P) * (1 + w) = Λ := by rw [hw]; field_simp; ring
    have hfw : ∀ s, (-Λ * (s ^ 2 - 1) + P * (s - 1) ^ 2) * (1 + w)
        = Λ * ((1 + w) ^ 2 - (s + w) ^ 2) := by
      intro s
      have : (-Λ * (s ^ 2 - 1) + P * (s - 1) ^ 2) * (1 + w)
        = -Λ * (s ^ 2 - 1) * (1 + w) + (P * (1 + w)) * (s - 1) ^ 2 := by ring
      rw [this, hPw]; ring
    have h1w : 0 < 1 + w := by linarith
    have hxw := mul_le_mul_of_nonneg_right (hx (-w) (hf1 _ (by nlinarith))) h1w.le
    rw [hfw] at hxw
    have hxw' := mul_le_mul_of_nonneg_left hxw (show 0 ≤ 1 - α by linarith)
    -- it suffices to find a feasible `s` with a large `(s+w)²`
    suffices hs : ∃ s, feas s ∧ α * ((1 + w) * ((m : ℝ) ^ 2 + w)) ≤ (s + w) ^ 2 by
      obtain ⟨s, hs1, hs2⟩ := hs
      have hos := mul_le_mul_of_nonneg_right (ho s hs1) h1w.le
      rw [hfw] at hos
      have h5 := mul_le_mul_of_nonneg_left hs2 hpos.le
      have h6 : qo * (1 + w) ≤ ((1 - α) * qx + α * qn) * (1 + w) := by
        have := mul_le_mul_of_nonneg_right hn' h1w.le
        nlinarith
      exact le_of_mul_le_mul_right h6 h1w
    by_cases hw2 : 2 * w ≤ (m : ℝ) - 1
    · have hφ := hαφ w hw0 hw1.le
      rw [phi_eq hm hw0, le_div_iff₀ (by positivity)] at hφ
      rcases hf2 hpos w hw0 hw2 with h | h
      · exact ⟨_, h, by rw [sub_add_cancel]; exact hφ⟩
      · refine ⟨_, h, ?_⟩
        have : (-(Mw m w + w) + w) ^ 2 = Mw m w ^ 2 := by ring
        rw [this]; exact hφ
    · push Not at hw2
      refine ⟨1, hf1 1 (by norm_num), ?_⟩
      have h7 : α * ((m : ℝ) ^ 2 + w) ≤ 1 + w := by
        have hm3 : (m : ℝ) < 3 := by linarith
        have hm3' : m < 3 := by exact_mod_cast hm3
        have : m = 2 := by omega
        subst this
        push_cast at *
        nlinarith
      have := mul_le_mul_of_nonneg_left h7 h1w.le
      nlinarith

end Lower

/-- **Lower bound** for every number of constraints and every dimension. -/
theorem guarantee_of_le {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 0 ≤ α)
    (hαφ : ∀ w, 0 ≤ w → w ≤ 1 → α ≤ φ m w) : Guarantee m α := by
  intro n S q xc xh xo xn xx run hnF hn hxF hx
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hc := run.center
  set ρ : ℝ := ((m : ℝ) + 1) / m with hρ
  have hρ0 : 0 < ρ := by positivity
  set u := xh - xc with hu
  have hxh : xh = xc + u := by rw [hu]; abel
  set G : (Fin n → ℝ) →ₗ[ℝ] ℝ := q.A xh + q.b with hG
  have hval : ∀ d, q.val (xh + d) = q.val xh + (G d + q.A d d / 2) := by
    intro d
    simp only [Quad.val, hG, map_add, LinearMap.add_apply]
    rw [q.symm d xh]; ring
  have hball := run.ball
  rw [hess_eq] at hball
  have hpos : ∀ y, 0 ≤ Hb S xc y y := fun y => by
    rw [Hb_apply]
    exact Finset.sum_nonneg fun i _ => add_nonneg
      (div_nonneg (S.nonneg i y) (hc.1 i).le) (mul_self_nonneg _)
  obtain ⟨l, hl0, hcomp, hopt⟩ := trs (Hb S xc) q.A G (Hb_symm S xc) q.symm hpos hρ0 u hball (by
    intro d hd
    have h1 := run.trs (xh + d) (by
      rw [hess_eq]
      have : xh + d - xc = u + d := by rw [hu]; abel
      rw [this]; exact hd)
    rw [hval] at h1; linarith)
  have hlu : l * Hb S xc u u = l * ρ := by linarith
  -- along the line
  have hline : ∀ t : ℝ, 0 ≤ t * (G u + l * ρ) + t ^ 2 * ((q.A u u + l * ρ) / 2) := by
    intro t
    have h1 := hopt (t • u)
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
    have e : l * (Hb S xc u u + t * Hb S xc u u + (t * Hb S xc u u + t * (t * Hb S xc u u))
        - Hb S xc u u) = (2 * t + t ^ 2) * (l * Hb S xc u u) := by ring
    rw [hlu] at e
    linarith
  have hG0 : G u + l * ρ = 0 := by
    have h1 : 0 ≤ G u + l * ρ := quad_near one_pos (fun t _ _ => hline t)
    have h2 : 0 ≤ -(G u + l * ρ) := quad_near one_pos (s := (q.A u u + l * ρ) / 2) (fun t _ _ => by
      have := hline (-t); nlinarith)
    linarith
  have hP : 0 ≤ (q.A u u + l * ρ) / 2 := by
    have := hline 1; rw [hG0] at this; linarith
  have hqs : ∀ s : ℝ, q.val (xc + s • u) = q.val xh +
      (-(l * ρ / 2) * (s ^ 2 - 1) + (q.A u u + l * ρ) / 2 * (s - 1) ^ 2) := by
    intro s
    have : xc + s • u = xh + (s - 1) • u := by rw [hxh, sub_smul, one_smul]; abel
    rw [this, hval]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    have : G u = -(l * ρ) := by linarith
    rw [this]; ring
  have key := scalar_lower (m := m) hm hα hαφ (Λ := l * ρ / 2) (P := (q.A u u + l * ρ) / 2)
    (qo := q.val xo - q.val xh) (qn := q.val xn - q.val xh) (qx := q.val xx - q.val xh)
    (by positivity) hP
    (by
      have h1 := hopt (xn - xh)
      have e1 : u + (xn - xh) = xn - xc := by rw [hu]; abel
      have e2 : xh + (xn - xh) = xn := by abel
      have h2 := hval (xn - xh)
      rw [e2] at h2
      have h3 := outer hc (xn - xc) (by rwa [add_sub_cancel])
      rw [e1] at h1
      have h4 : l * Hb S xc (xn - xc) (xn - xc) ≤ l * ((m : ℝ) ^ 2 + m) :=
        mul_le_mul_of_nonneg_left h3 hl0
      have h5 : (m : ℝ) ^ 2 + m = m ^ 2 * ρ := by rw [hρ]; field_simp
      rw [h5] at h4
      nlinarith)
    (fun s => xc + s • u ∈ S.F)
    (by
      intro s hs
      apply inner hm hc
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      have : s ^ 2 * Hb S xc u u ≤ 1 * Hb S xc u u := mul_le_mul_of_nonneg_right hs (hpos u)
      nlinarith)
    (by
      intro hΛ w hw hw2
      have hlne : l ≠ 0 := by
        intro h; rw [h] at hΛ; norm_num at hΛ
      have : Hb S xc u u = ρ := mul_left_cancel₀ hlne hlu
      exact line_feasible hm hc u this hw hw2)
    (by
      intro s hs
      have := run.out_min s hs
      rw [← hu, hqs] at this; linarith)
    (by
      intro s hs
      have := hx _ hs
      rw [hqs] at this; linarith)
  linarith

noncomputable def bil (a b c : ℝ) : LinearMap.BilinForm ℝ (Fin 2 → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => a * (x 0 * y 0) + b * (x 0 * y 1 + x 1 * y 0) + c * (x 1 * y 1))
    (fun x x' y => by simp only [Pi.add_apply]; ring)
    (fun r x y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y y' => by simp only [Pi.add_apply]; ring)
    (fun r x y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

lemma bil_apply (a b c : ℝ) (x y) :
    bil a b c x y = a * (x 0 * y 0) + b * (x 0 * y 1 + x 1 * y 0) + c * (x 1 * y 1) := rfl

noncomputable def lin (a b : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  a • LinearMap.proj 0 + b • LinearMap.proj 1

lemma lin_apply (a b : ℝ) (x) : lin a b x = a * x 0 + b * x 1 := by simp [lin]

/-- Entries of the one nonzero constraint matrix. -/
noncomputable def be (k : ℕ) (δ : ℝ) : ℝ := ((k : ℝ) + 2) / (k + 1) - (k + 1) * k * δ ^ 2
noncomputable def ka (k : ℕ) (δ : ℝ) : ℝ := ((k : ℝ) + 1) * k * δ * (1 + δ)

lemma form_nonneg {β κ N τ σ : ℝ} (hβ : 0 < β) (h : (β + κ) ^ 2 ≤ 2 * N * β) :
    0 ≤ β * (τ * τ) + κ * (τ * σ + σ * τ) + (2 * N - β - 2 * κ) * (σ * σ) := by
  have h1 : 0 ≤ (β * τ + κ * σ) ^ 2 + (2 * N * β - (β + κ) ^ 2) * σ ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
  have h2 : (β * τ + κ * σ) ^ 2 + (2 * N * β - (β + κ) ^ 2) * σ ^ 2
      = β * (β * (τ * τ) + κ * (τ * σ + σ * τ) + (2 * N - β - 2 * κ) * (σ * σ)) := by ring
  rw [h2] at h1
  exact nonneg_of_mul_nonneg_right h1 hβ

/-- The extremal system: one curved constraint and `k` equal affine constraints in the plane. -/
noncomputable def exS (k : ℕ) (δ : ℝ) (hβ : 0 < be k δ)
    (h : (be k δ + ka k δ) ^ 2 ≤ 2 * ((k : ℝ) + 1) * be k δ) : QSystem (k + 1) 2 where
  Q i := if i = 0 then bil (be k δ) (ka k δ) (2 * ((k : ℝ) + 1) - be k δ - 2 * ka k δ) else 0
  c i := if i = 0 then lin (k * δ) (-(k * (1 + δ))) else lin (-δ) (1 + δ)
  d _ := 1
  symm i x y := by
    split_ifs
    · rw [bil_apply, bil_apply]; ring
    · rfl
  nonneg i x := by
    split_ifs
    · rw [bil_apply]; exact form_nonneg hβ h
    · simp

/-- The extremal objective. -/
noncomputable def exq (k : ℕ) (w : ℝ) : Quad 2 where
  A := bil (-2) 0 (-2 * (1 + w) * (((k : ℝ) + 1) ^ 2 - 1))
  b := lin (-2 * w) 0
  k := w
  symm x y := by rw [bil_apply, bil_apply]; ring

lemma exq_val (k : ℕ) (w : ℝ) (x) : (exq k w).val x =
    w * (x 0 - 1) ^ 2 - (1 + w) * (x 0 ^ 2 + (((k : ℝ) + 1) ^ 2 - 1) * x 1 ^ 2) := by
  simp only [Quad.val, exq, bil_apply, lin_apply]; ring

section
variable {k : ℕ} {δ : ℝ} (hβ : 0 < be k δ)
    (h : (be k δ + ka k δ) ^ 2 ≤ 2 * ((k : ℝ) + 1) * be k δ)

lemma ex_slack0 (x) : (exS k δ hβ h).slack 0 x = 1 - (k * δ * x 0 - k * (1 + δ) * x 1)
    - (be k δ * x 0 ^ 2 + 2 * ka k δ * (x 0 * x 1)
      + (2 * ((k : ℝ) + 1) - be k δ - 2 * ka k δ) * x 1 ^ 2) / 2 := by
  simp only [QSystem.slack, exS, ite_true, bil_apply, lin_apply]; ring

lemma ex_slack1 (i : Fin k) (x) : (exS k δ hβ h).slack i.succ x
    = 1 - (-δ * x 0 + (1 + δ) * x 1) := by
  simp [QSystem.slack, exS, Fin.succ_ne_zero, lin_apply]

lemma ex_slack_zero (i) : (exS k δ hβ h).slack i 0 = 1 := by
  simp [QSystem.slack, exS]

lemma ex_center : (exS k δ hβ h).IsAnalyticCenter 0 := by
  refine ⟨fun i => by rw [ex_slack_zero]; exact one_pos, fun y hy => ?_⟩
  have h0 : (exS k δ hβ h).barrier 0 = 0 := by
    simp [QSystem.barrier, ex_slack_zero]
  rw [h0]
  have h1 : ∑ i, (1 - (exS k δ hβ h).slack i y) ≤ (exS k δ hβ h).barrier y := by
    refine Finset.sum_le_sum fun i _ => ?_
    linarith [Real.log_le_sub_one_of_pos (hy i)]
  refine le_trans ?_ h1
  rw [Fin.sum_univ_succ, ex_slack0]
  simp only [ex_slack1]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have := form_nonneg (τ := y 0) (σ := y 1) hβ h
  nlinarith

lemma ex_hess (y) : (exS k δ hβ h).hess 0 y
    = ((k : ℝ) + 2) / (k + 1) * (y 0 ^ 2 + (((k : ℝ) + 1) ^ 2 - 1) * y 1 ^ 2) := by
  have h1 : (0 : ℝ) < k + 1 := by positivity
  simp only [QSystem.hess, ex_slack_zero, map_zero, LinearMap.zero_apply, add_zero, div_one]
  rw [Fin.sum_univ_succ]
  simp only [exS, ite_true, Fin.succ_ne_zero, ite_false, bil_apply, lin_apply,
    LinearMap.zero_apply, zero_add]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [be, ka]
  field_simp
  ring

end

set_option maxHeartbeats 800000 in
/-- **Sharpness**: no guarantee can exceed `φ (k+1) w` when the extremal system exists. -/
theorem le_of_guarantee {k : ℕ} (hk : 1 ≤ k) {w : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hw2 : 2 * w ≤ k) {δ : ℝ} (hδ : δ = 2 * w * (k + 2) / ((k + 1) * k * X (k + 1) w))
    (hβ : 0 < be k δ) (h : (be k δ + ka k δ) ^ 2 ≤ 2 * ((k : ℝ) + 1) * be k δ)
    {α : ℝ} (hα : Guarantee (k + 1) α) : α ≤ φ (k + 1) w := by
  have hm : 2 ≤ k + 1 := by omega
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hb0, hδ0, hpb, hδb, hρ⟩ := pb_facts hm hw (by push_cast; linarith)
  obtain ⟨hM, hM2⟩ := Mw_facts hm hw
  have hδe : 2 * w * (((k + 1 : ℕ) : ℝ) + 1) / (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) * X (k + 1) w)
      = δ := by
    rw [hδ]; push_cast
    rw [show (k : ℝ) + 1 + 1 = k + 2 by ring, show (k : ℝ) + 1 - 1 = k by ring]
  rw [hδe] at hδ0 hpb hδb hρ
  rw [phi_eq hm hw]
  set M := Mw (k + 1) w
  have hMw : 0 < M - w := by linarith
  have hMw' : 0 < M + w := by linarith
  set p := 1 / (M - w) with hp
  set b := 1 / (M + w) with hb
  push_cast at hpb hρ ⊢
  rw [show (k : ℝ) + 1 - 1 = k by ring] at hpb hρ
  rw [show (k : ℝ) + 1 + 1 = k + 2 by ring] at hρ
  have hbe : be k δ = 2 * (p * b) := by
    have : p = b + k * δ := by linarith
    simp only [be]; rw [hρ, this]; ring
  have hpT : p * (M - w) = 1 := by rw [hp]; field_simp
  have hbT : b * (M + w) = 1 := by rw [hb]; field_simp
  have hp0 : 0 < p := by rw [hp]; positivity
  -- slack of the curved constraint on the search line
  have hs0 : ∀ t : ℝ, (exS k δ hβ h).slack 0 (![t, 0]) = (1 - p * t) * (1 + b * t) := by
    intro t
    rw [ex_slack0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hbe]
    have : (k : ℝ) * δ = p - b := hpb.symm
    rw [this]; ring
  have hc := ex_center hβ h
  have houter : ∀ x ∈ (exS k δ hβ h).F,
      x 0 ^ 2 + (((k : ℝ) + 1) ^ 2 - 1) * x 1 ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := by
    intro x hx
    have h1 := outer hc x (by rwa [zero_add])
    rw [← hess_eq, ex_hess] at h1
    push_cast at h1
    have h2 : ((k : ℝ) + 1) ^ 2 + (k + 1) = (k + 2) / (k + 1) * (k + 1) ^ 2 := by field_simp; ring
    rw [h2] at h1
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hinner : ∀ x : Fin 2 → ℝ, x 0 ^ 2 + (((k : ℝ) + 1) ^ 2 - 1) * x 1 ^ 2 ≤ 1 →
      x ∈ (exS k δ hβ h).F := by
    intro x hx
    have := inner hm hc x (by
      rw [← hess_eq, ex_hess]
      push_cast
      rw [show (k : ℝ) + 1 + 1 = k + 2 by ring]
      calc _ ≤ ((k : ℝ) + 2) / (k + 1) * 1 := mul_le_mul_of_nonneg_left hx (by positivity)
        _ = _ := by ring)
    rwa [zero_add] at this
  have hline : ∀ t : ℝ, (0 : Fin 2 → ℝ) + t • (![1, 0] - 0) = ![t, 0] := by
    intro t; ext i; fin_cases i <;> simp
  have hout : ∀ t : ℝ, (exq k w).val ![t, 0] = w ^ 2 + w - (t + w) ^ 2 := by
    intro t; rw [exq_val]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hmemF : ∀ x : Fin 2 → ℝ, x ∈ (exS k δ hβ h).F ↔
      0 ≤ (exS k δ hβ h).slack 0 x ∧ ∀ i : Fin k, 0 ≤ 1 - (-δ * x 0 + (1 + δ) * x 1) := by
    intro x
    show (∀ i, _) ↔ _
    rw [Fin.forall_fin_succ]
    simp only [ex_slack1]
  have hkk : (0 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 - 1 := by nlinarith
  have hrun : IsRun (exS k δ hβ h) (exq k w) 0 ![1, 0] ![M - w, 0] := by
    refine ⟨?_, hc, ?_, ?_, ?_, ⟨M - w, (hline _).symm⟩, ?_⟩
    · refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := (k : ℝ) + 1)).subset ?_
      intro x hx
      have h1 := houter x hx
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
      have h3 : (3 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 - 1 := by nlinarith
      intro i
      rw [Real.norm_eq_abs]
      apply abs_le_of_sq_le_sq _ (by positivity)
      fin_cases i
      · simp only [Fin.zero_eta]
        nlinarith [mul_nonneg hkk (sq_nonneg (x 1))]
      · simp only [Fin.mk_one]
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    · rw [ex_hess]
      simp
      apply le_of_eq; ring
    · intro x hx
      rw [ex_hess] at hx
      push_cast at hx
      rw [show (k : ℝ) + 1 + 1 = (k + 2) by ring] at hx
      have h1 : x 0 ^ 2 + (((k : ℝ) + 1) ^ 2 - 1) * x 1 ^ 2 ≤ 1 := by
        have : ((k : ℝ) + 2) / (k + 1) * (x 0 ^ 2 + (((k : ℝ) + 1) ^ 2 - 1) * x 1 ^ 2)
            ≤ (k + 2) / (k + 1) * 1 := by simpa using hx
        exact le_of_mul_le_mul_left this (by positivity)
      rw [hout, exq_val]
      have h2 : (1 + w) * (x 0 ^ 2 + (((k : ℝ) + 1) ^ 2 - 1) * x 1 ^ 2) ≤ (1 + w) * 1 :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      have h3 : 0 ≤ w * (x 0 - 1) ^ 2 := by positivity
      nlinarith
    · rw [hmemF, hs0]
      constructor
      · rw [hpT]; simp
      · intro _
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith [mul_nonneg hδ0 hMw.le]
    · intro t ht
      rw [hline] at ht ⊢
      rw [hmemF, hs0] at ht
      have h1 := ht.1
      rw [hout, hout]
      have e : (1 - p * t) * (1 + b * t) = p * b * ((M - w - t) * (M + w + t)) := by
        have e1 : 1 - p * t = p * (M - w - t) := by linear_combination -hpT
        have e2 : 1 + b * t = b * (M + w + t) := by linear_combination -hbT
        rw [e1, e2]; ring
      rw [e] at h1
      have h3 : 0 ≤ (M - w - t) * (M + w + t) :=
        nonneg_of_mul_nonneg_right h1 (mul_pos hp0 hb0)
      have h4 : (M - w - t) * (M + w + t) = M ^ 2 - (t + w) ^ 2 := by ring
      have h5 : (M - w + w) ^ 2 = M ^ 2 := by ring
      rw [h5]; linarith
  have hminF : (![1, 1] : Fin 2 → ℝ) ∈ (exS k δ hβ h).F := by
    rw [hmemF, ex_slack0]
    constructor
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; apply le_of_eq; ring
    · intro _; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; apply le_of_eq; ring
  have hmin : ∀ x ∈ (exS k δ hβ h).F, (exq k w).val ![1, 1] ≤ (exq k w).val x := by
    intro x hx
    have h1 := houter x hx
    rw [exq_val, exq_val]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + w by linarith)
    have h3 : 0 ≤ w * (x 0 - 1) ^ 2 := by positivity
    nlinarith
  have hmaxF : (![-w, 0] : Fin 2 → ℝ) ∈ (exS k δ hβ h).F := by
    apply hinner
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  have hmax : ∀ x ∈ (exS k δ hβ h).F, (exq k w).val x ≤ (exq k w).val ![-w, 0] := by
    intro x _
    rw [hout, exq_val]
    have h1 : 0 ≤ (1 + w) * ((((k : ℝ) + 1) ^ 2 - 1) * x 1 ^ 2) := by positivity
    nlinarith [sq_nonneg (x 0 + w)]
  have hfin := hα 2 _ _ _ _ _ _ _ hrun hminF hmin hmaxF hmax
  rw [hout, hout, exq_val] at hfin
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hfin
  rw [le_div_iff₀ (by positivity)]
  nlinarith

lemma sqrt_lower {K a0 a1 w : ℝ} (hK : 0 < K) (h : a0 ^ 2 + a1 ^ 2 / K ≤ 1) :
    a0 + a1 * w ≤ √(1 + K * w ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  have h1 : (a0 + a1 * w) ^ 2 ≤ (a0 ^ 2 + a1 ^ 2 / K) * (1 + K * w ^ 2) := by
    have : (a0 ^ 2 + a1 ^ 2 / K) * (1 + K * w ^ 2) - (a0 + a1 * w) ^ 2
        = (K * a0 * w - a1) ^ 2 / K := by field_simp; ring
    have h2 : 0 ≤ (K * a0 * w - a1) ^ 2 / K := by positivity
    linarith
  have h3 : 0 ≤ 1 + K * w ^ 2 := by positivity
  nlinarith

lemma X_eq (k : ℕ) (w : ℝ) : X (k + 1) w = 1 + √(1 + 4 * ((k : ℝ) + 2) / k * w ^ 2) := by
  unfold X; push_cast
  rw [show (k : ℝ) + 1 + 1 = k + 2 by ring, show (k : ℝ) + 1 - 1 = k by ring]

lemma phi_eq' (k : ℕ) (w : ℝ) : φ (k + 1) w = (((k : ℝ) + 1) * X (k + 1) w + (k + 2) * w ^ 2) /
    ((k + 2) * (1 + w) * ((k + 1) ^ 2 + w)) := by
  unfold φ; push_cast
  rw [show (k : ℝ) + 1 + 1 = k + 2 by ring]

/-- A finite certificate that every minimiser of `φ (k+1)` admits the extremal system. -/
lemma table {k : ℕ} (hk : 1 ≤ k) {a0 a1 W w0 s0 c D : ℝ} (hs0 : 0 ≤ s0)
    (hw0 : 0 ≤ w0) (hc : c ≤ 1) (hD : 0 ≤ D)
    (c1 : a0 ^ 2 + a1 ^ 2 / (4 * ((k : ℝ) + 2) / k) ≤ 1)
    (c2 : 1 + 4 * ((k : ℝ) + 2) / k * w0 ^ 2 ≤ s0 ^ 2)
    (c3 : ((k : ℝ) + 1) * (1 + s0) + (k + 2) * w0 ^ 2 ≤ c * ((k + 2) * (1 + w0) * ((k + 1) ^ 2 + w0)))
    (c4 : 0 < ((k : ℝ) + 2) * (1 - c) * W ^ 2 + ((k + 1) * a1 - c * (k + 2) * ((k + 1) ^ 2 + 1)) * W
      + ((k + 1) * (1 + a0) - c * (k + 2) * (k + 1) ^ 2))
    (c5 : 0 < 2 * ((k : ℝ) + 2) * (1 - c) * W + ((k + 1) * a1 - c * (k + 2) * ((k + 1) ^ 2 + 1)))
    (c6 : 2 * W * ((k : ℝ) + 2) ≤ D * ((k + 1) * k) * (1 + a0 + a1 * W))
    (c7 : D * (((k : ℝ) + 1) * k) * a1 ≤ 2 * (k + 2))
    (c8 : (((k : ℝ) + 2) / (k + 1) + (k + 1) * k * D) ^ 2 ≤ 2 * (k + 1) * be k D)
    (c9 : 0 < be k D) (c10 : 2 * W ≤ k)
    {w : ℝ} (hw : 0 ≤ w) (hmin : φ (k + 1) w ≤ φ (k + 1) w0) :
    2 * w ≤ k ∧ 0 < be k (2 * w * (k + 2) / ((k + 1) * k * X (k + 1) w)) ∧
      (be k (2 * w * (k + 2) / ((k + 1) * k * X (k + 1) w))
        + ka k (2 * w * (k + 2) / ((k + 1) * k * X (k + 1) w))) ^ 2
      ≤ 2 * ((k : ℝ) + 1) * be k (2 * w * (k + 2) / ((k + 1) * k * X (k + 1) w)) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK : 0 < 4 * ((k : ℝ) + 2) / k := by positivity
  have hX : 1 + (a0 + a1 * w) ≤ X (k + 1) w := by
    rw [X_eq]; linarith [sqrt_lower (w := w) hK c1]
  have hX1 : 1 ≤ X (k + 1) w := by rw [X_eq]; linarith [Real.sqrt_nonneg (1 + 4 * ((k : ℝ) + 2) / k * w ^ 2)]
  have hX0 : X (k + 1) w0 ≤ 1 + s0 := by
    rw [X_eq]; linarith [Real.sqrt_le_iff.mpr ⟨hs0, c2⟩]
  have hφ0 : φ (k + 1) w0 ≤ c := by
    rw [phi_eq', div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hX0 (show (0 : ℝ) ≤ k + 1 by positivity)
    linarith
  have h1 := hmin.trans hφ0
  rw [phi_eq', div_le_iff₀ (by positivity)] at h1
  have h2 := mul_le_mul_of_nonneg_left hX (show (0 : ℝ) ≤ k + 1 by positivity)
  have hwW : w ≤ W := by
    by_contra hcon
    push Not at hcon
    have h3 : 0 ≤ (k + 2) * (1 - c) * (w - W) ^ 2 :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg _)
    have h4 := mul_pos (show 0 < w - W by linarith) c5
    nlinarith
  set δ := 2 * w * (k + 2) / ((k + 1) * k * X (k + 1) w) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδD : δ ≤ D := by
    rw [hδ, div_le_iff₀ (by positivity)]
    have h5 := mul_le_mul_of_nonneg_left hX (show 0 ≤ D * (((k : ℝ) + 1) * k) by positivity)
    have h6 : 0 ≤ (W - w) * (2 * ((k : ℝ) + 2) - D * ((k + 1) * k) * a1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hbe : be k D ≤ be k δ := by
    unfold be
    have : δ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hδ0 hδD 2
    have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ (k + 1) * k by positivity)
    linarith
  have hsum : ∀ e, be k e + ka k e = ((k : ℝ) + 2) / (k + 1) + (k + 1) * k * e := by
    intro e; unfold be ka; ring
  refine ⟨by linarith, by linarith, ?_⟩
  rw [hsum]
  have h7 : ((k : ℝ) + 1) * k * δ ≤ (k + 1) * k * D := mul_le_mul_of_nonneg_left hδD (by positivity)
  calc (((k : ℝ) + 2) / (k + 1) + (k + 1) * k * δ) ^ 2
      ≤ (((k : ℝ) + 2) / (k + 1) + (k + 1) * k * D) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
    _ ≤ 2 * (k + 1) * be k D := c8
    _ ≤ 2 * (k + 1) * be k δ := mul_le_mul_of_nonneg_left hbe (by positivity)

/-- The condition of `le_of_guarantee` at a minimiser. -/
def Good (k : ℕ) (w : ℝ) : Prop :=
    2 * w ≤ k ∧ 0 < be k (2 * w * (k + 2) / ((k + 1) * k * X (k + 1) w)) ∧
      (be k (2 * w * (k + 2) / ((k + 1) * k * X (k + 1) w))
        + ka k (2 * w * (k + 2) / ((k + 1) * k * X (k + 1) w))) ^ 2
      ≤ 2 * ((k : ℝ) + 1) * be k (2 * w * (k + 2) / ((k + 1) * k * X (k + 1) w))

lemma good_1 {w : ℝ} (hw : 0 ≤ w) (h : ∀ v, 0 ≤ v → v ≤ 1 → φ (1 + 1) w ≤ φ (1 + 1) v) :
    Good 1 w := by
  refine table (k := 1) (a0 := 4209417/5000000) (a1 := 18694351/10000000) (W := 119/500) (w0 := 46261/250000)
    (s0 := 593905587/500000000) (c := 6019936359/20000000000) (D := 624451/2000000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hw (h _ (by norm_num) (by norm_num))
  all_goals (first | (unfold be; norm_num) | norm_num)

lemma good_2 {w : ℝ} (hw : 0 ≤ w) (h : ∀ v, 0 ≤ v → v ≤ 1 → φ (2 + 1) w ≤ φ (2 + 1) v) :
    Good 2 w := by
  refine table (k := 2) (a0 := 8490157/10000000) (a1 := 1494449/1000000) (W := 297/1000) (w0 := 110013/500000)
    (s0 := 294458351/250000000) (c := 14950978901/100000000000) (D := 215887/1250000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hw (h _ (by norm_num) (by norm_num))
  all_goals (first | (unfold be; norm_num) | norm_num)

lemma good_3 {w : ℝ} (hw : 0 ≤ w) (h : ∀ v, 0 ≤ v → v ≤ 1 → φ (3 + 1) w ≤ φ (3 + 1) v) :
    Good 3 w := by
  refine table (k := 3) (a0 := 1702619/2000000) (a1 := 13546761/10000000) (W := 63/200) (w0 := 59673/250000)
    (s0 := 1174659869/1000000000) (c := 71458123/800000000) (D := 1152311/10000000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hw (h _ (by norm_num) (by norm_num))
  all_goals (first | (unfold be; norm_num) | norm_num)

lemma good_4 {w : ℝ} (hw : 0 ≤ w) (h : ∀ v, 0 ≤ v → v ≤ 1 → φ (4 + 1) w ≤ φ (4 + 1) v) :
    Good 4 w := by
  refine table (k := 4) (a0 := 8515731/10000000) (a1 := 12841101/10000000) (W := 321/1000) (w0 := 251321/1000000)
    (s0 := 293574253/250000000) (c := 5934254079/100000000000) (D := 850793/10000000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hw (h _ (by norm_num) (by norm_num))
  all_goals (first | (unfold be; norm_num) | norm_num)

lemma good_5 {w : ℝ} (hw : 0 ≤ w) (h : ∀ v, 0 ≤ v → v ≤ 1 → φ (5 + 1) w ≤ φ (5 + 1) v) :
    Good 5 w := by
  refine table (k := 5) (a0 := 1702303/2000000) (a1 := 6210937/5000000) (W := 161/500) (w0 := 26061/100000)
    (s0 := 587439019/500000000) (c := 4226817193/100000000000) (D := 133503/2000000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hw (h _ (by norm_num) (by norm_num))
  all_goals (first | (unfold be; norm_num) | norm_num)

lemma good_6 {w : ℝ} (hw : 0 ≤ w) (h : ∀ v, 0 ≤ v → v ≤ 1 → φ (6 + 1) w ≤ φ (6 + 1) v) :
    Good 6 w := by
  refine table (k := 6) (a0 := 4252583/5000000) (a1 := 9717/8000) (W := 8/25) (w0 := 267769/1000000)
    (s0 := 235151123/200000000) (c := 3162794827/100000000000) (D := 544413/10000000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hw (h _ (by norm_num) (by norm_num))
  all_goals (first | (unfold be; norm_num) | norm_num)

lemma good_7 {w : ℝ} (hw : 0 ≤ w) (h : ∀ v, 0 ≤ v → v ≤ 1 → φ (7 + 1) w ≤ φ (7 + 1) v) :
    Good 7 w := by
  refine table (k := 7) (a0 := 4249209/5000000) (a1 := 11952093/10000000) (W := 317/1000) (w0 := 34183/125000)
    (s0 := 1176688583/1000000000) (c := 491049057/20000000000) (D := 457181/10000000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hw (h _ (by norm_num) (by norm_num))
  all_goals (first | (unfold be; norm_num) | norm_num)

lemma good_8 {w : ℝ} (hw : 0 ≤ w) (h : ∀ v, 0 ≤ v → v ≤ 1 → φ (8 + 1) w ≤ φ (8 + 1) v) :
    Good 8 w := by
  refine table (k := 8) (a0 := 8491919/10000000) (a1 := 2952081/2500000) (W := 157/500) (w0 := 278107/1000000)
    (s0 := 1177589707/1000000000) (c := 9805221/500000000) (D := 196449/5000000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hw (h _ (by norm_num) (by norm_num))
  all_goals (first | (unfold be; norm_num) | norm_num)

lemma good_9 {w : ℝ} (hw : 0 ≤ w) (h : ∀ v, 0 ≤ v → v ≤ 1 → φ (9 + 1) w ≤ φ (9 + 1) v) :
    Good 9 w := by
  refine table (k := 9) (a0 := 1697179/2000000) (a1 := 467911/400000) (W := 31/100) (w0 := 56393/200000)
    (s0 := 1178425857/1000000000) (c := 801152747/50000000000) (D := 342697/10000000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hw (h _ (by norm_num) (by norm_num))
  all_goals (first | (unfold be; norm_num) | norm_num)

lemma good_10 {w : ℝ} (hw : 0 ≤ w) (h : ∀ v, 0 ≤ v → v ≤ 1 → φ (10 + 1) w ≤ φ (10 + 1) v) :
    Good 10 w := by
  refine table (k := 10) (a0 := 8480401/10000000) (a1 := 2902557/2500000) (W := 307/1000) (w0 := 142611/500000)
    (s0 := 235837879/200000000) (c := 1333694337/100000000000) (D := 60769/2000000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hw (h _ (by norm_num) (by norm_num))
  all_goals (first | (unfold be; norm_num) | norm_num)

lemma good_11 {w : ℝ} (hw : 0 ≤ w) (h : ∀ v, 0 ≤ v → v ≤ 1 → φ (11 + 1) w ≤ φ (11 + 1) v) :
    Good 11 w := by
  refine table (k := 11) (a0 := 4237711/5000000) (a1 := 288481/250000) (W := 3043/10000) (w0 := 36001/125000)
    (s0 := 294970411/250000000) (c := 1127368021/100000000000) (D := 272609/10000000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hw (h _ (by norm_num) (by norm_num))
  all_goals (first | (unfold be; norm_num) | norm_num)

lemma good_12 {w : ℝ} (hw : 0 ≤ w) (h : ∀ v, 0 ≤ v → v ≤ 1 → φ (12 + 1) w ≤ φ (12 + 1) v) :
    Good 12 w := by
  refine table (k := 12) (a0 := 8470919/10000000) (a1 := 11480553/10000000) (W := 15063/50000) (w0 := 290419/1000000)
    (s0 := 590254517/500000000) (c := 965460187/100000000000) (D := 246573/10000000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hw (h _ (by norm_num) (by norm_num))
  all_goals (first | (unfold be; norm_num) | norm_num)

lemma good_13 {w : ℝ} (hw : 0 ≤ w) (h : ∀ v, 0 ≤ v → v ≤ 1 → φ (13 + 1) w ≤ φ (13 + 1) v) :
    Good 13 w := by
  refine table (k := 13) (a0 := 4233421/5000000) (a1 := 714453/625000) (W := 3729/12500) (w0 := 11701/40000)
    (s0 := 1181076841/1000000000) (c := 418039799/50000000000) (D := 112387/5000000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hw (h _ (by norm_num) (by norm_num))
  all_goals (first | (unfold be; norm_num) | norm_num)

lemma good_14 {w : ℝ} (hw : 0 ≤ w) (h : ∀ v, 0 ≤ v → v ≤ 1 → φ (14 + 1) w ≤ φ (14 + 1) v) :
    Good 14 w := by
  refine table (k := 14) (a0 := 1057893/1250000) (a1 := 2277851/2000000) (W := 1847/6250) (w0 := 147191/500000)
    (s0 := 1181593621/1000000000) (c := 731063291/100000000000) (D := 103147/5000000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hw (h _ (by norm_num) (by norm_num))
  all_goals (first | (unfold be; norm_num) | norm_num)

lemma good_all {k : ℕ} (hk : 1 ≤ k) (hk2 : k ≤ 14) {w : ℝ} (hw : 0 ≤ w)
    (h : ∀ v, 0 ≤ v → v ≤ 1 → φ (k + 1) w ≤ φ (k + 1) v) : Good k w := by
  interval_cases k
  · exact good_1 hw h
  · exact good_2 hw h
  · exact good_3 hw h
  · exact good_4 hw h
  · exact good_5 hw h
  · exact good_6 hw h
  · exact good_7 hw h
  · exact good_8 hw h
  · exact good_9 hw h
  · exact good_10 hw h
  · exact good_11 hw h
  · exact good_12 hw h
  · exact good_13 hw h
  · exact good_14 hw h

lemma phi_continuous {m : ℕ} (hm : 2 ≤ m) : ContinuousOn (φ m) (Set.Icc 0 1) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : Continuous fun w : ℝ => √(1 + 4 * ((m : ℝ) + 1) / (m - 1) * w ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul (continuous_pow 2)))
  have hN : Continuous fun w : ℝ =>
      (m : ℝ) * (1 + √(1 + 4 * ((m : ℝ) + 1) / (m - 1) * w ^ 2)) + ((m : ℝ) + 1) * w ^ 2 :=
    (continuous_const.mul (continuous_const.add hs)).add (continuous_const.mul (continuous_pow 2))
  have hD : Continuous fun w : ℝ => ((m : ℝ) + 1) * (1 + w) * ((m : ℝ) ^ 2 + w) :=
    (continuous_const.mul (continuous_const.add continuous_id)).mul
      (continuous_const.add continuous_id)
  refine hN.continuousOn.div hD.continuousOn ?_
  intro w hw
  have := hw.1
  positivity

lemma exists_min {m : ℕ} (hm : 2 ≤ m) :
    ∃ w, 0 ≤ w ∧ w ≤ 1 ∧ ∀ v, 0 ≤ v → v ≤ 1 → φ m w ≤ φ m v := by
  obtain ⟨w, hw, h⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
    (phi_continuous hm)
  exact ⟨w, hw.1, hw.2, fun v h0 h1 => h ⟨h0, h1⟩⟩

lemma phi_nonneg {m : ℕ} (hm : 2 ≤ m) {w : ℝ} (hw : 0 ≤ w) : 0 ≤ φ m w := by
  rw [phi_eq hm hw]; positivity

/-- **Main theorem.** For `2 ≤ m ≤ 15` the sharp worst-case range quality of the inner
trust-region step followed by the line search is `min_{0 ≤ w ≤ 1} φ m w`. -/
theorem sharp_guarantee {m : ℕ} (hm : 2 ≤ m) (hm2 : m ≤ 15) :
    ∃ w, 0 ≤ w ∧ w ≤ 1 ∧ (∀ v, 0 ≤ v → v ≤ 1 → φ m w ≤ φ m v) ∧
      IsGreatest {α | Guarantee m α} (φ m w) := by
  obtain ⟨w, h0, h1, h⟩ := exists_min hm
  refine ⟨w, h0, h1, h, guarantee_of_le hm (phi_nonneg hm h0) h, ?_⟩
  intro α hα
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨g1, g2, g3⟩ := good_all (by omega) (by omega) h0 h
  exact le_of_guarantee (by omega) h0 h1 g1 rfl g2 g3 hα

/-- For two constraints `0.30099` is a valid guarantee and `0.301` is not. -/
theorem two_constraints : Guarantee 2 (30099 / 100000) ∧ ¬ Guarantee 2 (301 / 1000) := by
  constructor
  · apply guarantee_of_le le_rfl (by norm_num)
    intro w h0 _
    have hX : 1 + (84188 / 100000 + 186943 / 100000 * w) ≤ X (1 + 1) w := by
      rw [X_eq]
      have := sqrt_lower (K := 4 * (((1 : ℕ) : ℝ) + 2) / ((1 : ℕ) : ℝ)) (a0 := 84188 / 100000)
        (a1 := 186943 / 100000) (w := w) (by norm_num) (by norm_num)
      linarith
    show (30099 / 100000 : ℝ) ≤ φ (1 + 1) w
    rw [phi_eq', le_div_iff₀ (by positivity)]
    push_cast
    nlinarith [sq_nonneg (w - 185 / 1000)]
  · intro hcon
    obtain ⟨w, h0, h1, h, hg⟩ := sharp_guarantee (m := 2) le_rfl (by norm_num)
    have h2 := (hg.2 hcon).trans (h (185 / 1000) (by norm_num) (by norm_num))
    have hX0 : X (1 + 1) (185 / 1000) ≤ 1 + 118775 / 100000 := by
      rw [X_eq]
      have : √(1 + 4 * (((1 : ℕ) : ℝ) + 2) / ((1 : ℕ) : ℝ) * (185 / 1000) ^ 2) ≤ 118775 / 100000 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      linarith
    have h3 : φ (1 + 1) (185 / 1000) < 301 / 1000 := by
      rw [phi_eq', div_lt_iff₀ (by positivity)]
      push_cast
      nlinarith
    have : φ 2 (185 / 1000) < 301 / 1000 := h3
    linarith

/-- `hess` is the second derivative of the logarithmic barrier along lines. -/
theorem barrier_second_deriv {m n : ℕ} {S : QSystem m n} {xc : Fin n → ℝ}
    (h : ∀ i, 0 < S.slack i xc) (y : Fin n → ℝ) :
    deriv (deriv fun t : ℝ => S.barrier (xc + t • y)) 0 = S.hess xc y := by
  set a : Fin m → ℝ := fun i => al S xc i y with ha
  set B : Fin m → ℝ := fun i => S.Q i y y / S.slack i xc with hB
  have hs : ∀ i (t : ℝ), S.slack i (xc + t • y)
      = S.slack i xc * (1 - t * a i - t ^ 2 * (B i / 2)) := by
    intro i t
    rw [slack_add h]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ha, hB]; ring
  have hd : ∀ i (t : ℝ), HasDerivAt (fun t : ℝ => S.slack i (xc + t • y))
      (-(S.slack i xc * (a i + t * B i))) t := by
    intro i t
    have he : (fun t : ℝ => S.slack i (xc + t • y)) = fun t =>
        S.slack i xc * (1 - t * a i - t ^ 2 * (B i / 2)) := funext (hs i)
    rw [he]
    have h1 : HasDerivAt (fun t : ℝ => t * a i) (1 * a i) t := (hasDerivAt_id t).mul_const _
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * (B i / 2))
        (((2 : ℕ) * t ^ (2 - 1) * 1) * (B i / 2)) t := ((hasDerivAt_id t).pow 2).mul_const _
    have h3 := ((h1.const_sub 1).sub h2).const_mul (S.slack i xc)
    convert h3 using 1
    norm_num; ring
  have h0 : ∀ i, S.slack i (xc + (0 : ℝ) • y) = S.slack i xc := fun i => by simp
  have hev : ∀ᶠ t in nhds (0 : ℝ), ∀ i, 0 < S.slack i (xc + t • y) := by
    rw [Filter.eventually_all]
    intro i
    exact (hd i 0).continuousAt.eventually (lt_mem_nhds (by
      show 0 < S.slack i (xc + (0 : ℝ) • y)
      rw [h0]; exact h i))
  have h1 : (deriv fun t : ℝ => S.barrier (xc + t • y)) =ᶠ[nhds 0]
      fun t => ∑ i, S.slack i xc * (a i + t * B i) / S.slack i (xc + t • y) := by
    filter_upwards [hev] with t ht
    apply HasDerivAt.deriv
    unfold QSystem.barrier
    apply HasDerivAt.fun_sum
    intro i _
    have := ((hd i t).log (ht i).ne').neg
    rwa [neg_div, neg_neg] at this
  rw [h1.deriv_eq]
  apply HasDerivAt.deriv
  have h2 : S.hess xc y = ∑ i, (S.slack i xc * (1 * B i) * S.slack i (xc + (0 : ℝ) • y)
      - S.slack i xc * (a i + 0 * B i) * (-(S.slack i xc * (a i + 0 * B i))))
        / S.slack i (xc + (0 : ℝ) • y) ^ 2 := by
    unfold QSystem.hess
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h0, ← al_apply]
    have := (h i).ne'
    show B i + a i ^ 2 = _
    field_simp
    ring
  rw [h2]
  apply HasDerivAt.fun_sum
  intro i _
  have h3 : HasDerivAt (fun t : ℝ => S.slack i xc * (a i + t * B i)) (S.slack i xc * (1 * B i)) 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const (B i)).const_add (a i)).const_mul _
  exact h3.div (hd i 0) (by rw [h0]; exact (h i).ne')

end OAMD.DikinLine
