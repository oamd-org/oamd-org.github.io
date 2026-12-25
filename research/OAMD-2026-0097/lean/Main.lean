import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Trust-region step plus line search at the analytic centre of a polytope

The method of T. Zhang and Y. Xia (arXiv:2612.34341v1) for `m` linear inequalities, with the larger
ellipsoid `yᵀHy ≤ m/(m-1)`. Throughout `m = k + 1`.

* `lower_bound`  : the guarantee `min_{0 ≤ w ≤ 1} φ k w`, the one known for `k` convex quadratic inequalities.
* `upper_bound`  : systems in the plane that bound every valid guarantee from above, for `m ≥ 4`.
* `limit_exact`  : `m² · (best guarantee) → κ = min_{w ≥ 0} (1 + √(1+4w²) + w²)/(1+w)`.
* `four_inequalities` : for `m = 4`, `0.1495` is a valid guarantee and `0.1564` is not.
* `barrier_second_deriv` : `hess` is the second derivative of the logarithmic barrier.

The scalar lemmas up to `scalar_lower`, and `trs`, are taken from the study OAMD-2026-0045.
-/

namespace OAMD.PolytopeLine

open Finset Matrix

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

noncomputable def X (m : ℕ) (w : ℝ) : ℝ := 1 + √(1 + 4 * ((m : ℝ) + 1) / (m - 1) * w ^ 2)

noncomputable def φ (m : ℕ) (w : ℝ) : ℝ :=
  (m * X m w + (m + 1) * w ^ 2) / ((m + 1) * (1 + w) * (m ^ 2 + w))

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
`line_lemma` (there with `k` for `m`). -/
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

/-- The scalar heart of the lower bound. `f s = -Λ (s²-1) + P (s-1)²` is the objective on the search
line relative to the trust-region point. -/
lemma scalar_lower {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 0 ≤ α)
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

/-- A system of `m` linear inequalities `c_i ⬝ x ≤ d_i` in `ℝⁿ`. -/
structure LinSystem (m n : ℕ) where
  c : Fin m → Fin n → ℝ
  d : Fin m → ℝ

namespace LinSystem
variable {m n : ℕ} (S : LinSystem m n)

/-- `g_i(x) = d_i - c_i ⬝ x`. -/
def slack (i : Fin m) (x : Fin n → ℝ) : ℝ := S.d i - S.c i ⬝ᵥ x

/-- The polyhedron. -/
def F : Set (Fin n → ℝ) := {x | ∀ i, 0 ≤ S.slack i x}

/-- The logarithmic barrier. -/
noncomputable def barrier (x : Fin n → ℝ) : ℝ := -∑ i, Real.log (S.slack i x)

/-- `xc` minimises the barrier over the strictly feasible points. -/
def IsAnalyticCenter (xc : Fin n → ℝ) : Prop :=
  (∀ i, 0 < S.slack i xc) ∧ ∀ y, (∀ i, 0 < S.slack i y) → S.barrier xc ≤ S.barrier y

/-- The Hessian form of the barrier at `xc`. -/
noncomputable def hess (xc y : Fin n → ℝ) : ℝ := ∑ i, (S.c i ⬝ᵥ y / S.slack i xc) ^ 2

end LinSystem

/-- A quadratic objective `½ xᵀAx + b ⬝ x + r`, not assumed convex. -/
structure Quad (n : ℕ) where
  A : Matrix (Fin n) (Fin n) ℝ
  b : Fin n → ℝ
  r : ℝ
  symm : Aᵀ = A

noncomputable def Quad.val {n : ℕ} (q : Quad n) (x : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ (q.A *ᵥ x) / 2 + q.b ⬝ᵥ x + q.r

/-- A run of the method: a minimiser `xh` over the ellipsoid `yᵀHy ≤ m/(m-1)` at the analytic
centre `xc`, then a minimiser `xo` of `q` on the feasible part of the line through `xc` and `xh`. -/
structure IsRun {m n : ℕ} (S : LinSystem m n) (q : Quad n) (xc xh xo : Fin n → ℝ) : Prop where
  bdd : Bornology.IsBounded S.F
  center : S.IsAnalyticCenter xc
  ball : S.hess xc (xh - xc) ≤ (m : ℝ) / (m - 1)
  trs : ∀ x, S.hess xc (x - xc) ≤ (m : ℝ) / (m - 1) → q.val xh ≤ q.val x
  out_mem : xo ∈ S.F
  out_line : ∃ t : ℝ, xo = xc + t • (xh - xc)
  out_min : ∀ t : ℝ, xc + t • (xh - xc) ∈ S.F → q.val xo ≤ q.val (xc + t • (xh - xc))

/-- Range quality at least `α` for every run with `m` linear inequalities, in every dimension. -/
def Guarantee (m : ℕ) (α : ℝ) : Prop :=
  ∀ (n : ℕ) (S : LinSystem m n) (q : Quad n) (xc xh xo xn xx : Fin n → ℝ),
    IsRun S q xc xh xo → xn ∈ S.F → (∀ x ∈ S.F, q.val xn ≤ q.val x) →
    xx ∈ S.F → (∀ x ∈ S.F, q.val x ≤ q.val xx) →
    q.val xo - q.val xn ≤ (1 - α) * (q.val xx - q.val xn)

section Normalised
variable {m n : ℕ} (S : LinSystem m n) (xc : Fin n → ℝ)

/-- `x ↦ c ⬝ᵥ x` as a linear map. -/
def dotL (c : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := c ⬝ᵥ x
  map_add' x y := dotProduct_add c x y
  map_smul' r x := by simp [dotProduct_smul]

lemma dotL_apply (c x : Fin n → ℝ) : dotL c x = c ⬝ᵥ x := rfl

/-- The normalised gradients. -/
noncomputable def al (i : Fin m) : (Fin n → ℝ) →ₗ[ℝ] ℝ := (S.slack i xc)⁻¹ • dotL (S.c i)

noncomputable def Hb : LinearMap.BilinForm ℝ (Fin n → ℝ) :=
  ∑ i, (al S xc i).smulRight (al S xc i)

lemma al_apply (i : Fin m) (y) : al S xc i y = S.c i ⬝ᵥ y / S.slack i xc := by
  simp only [al, LinearMap.smul_apply, dotL_apply, smul_eq_mul]; ring

lemma Hb_apply (x y) : Hb S xc x y = ∑ i, al S xc i x * al S xc i y := by
  simp only [Hb, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul]

lemma hess_eq (y) : S.hess xc y = Hb S xc y y := by
  rw [Hb_apply, LinSystem.hess]
  exact Finset.sum_congr rfl fun i _ => by rw [al_apply]; ring

lemma Hb_symm (x y) : Hb S xc x y = Hb S xc y x := by
  rw [Hb_apply, Hb_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

variable {S xc}

lemma slack_add (h : ∀ i, 0 < S.slack i xc) (i : Fin m) (y) :
    S.slack i (xc + y) = S.slack i xc * (1 - al S xc i y) := by
  have h0 := (h i).ne'
  rw [al_apply, mul_sub, mul_div_cancel₀ _ h0]
  simp only [LinSystem.slack, dotProduct_add]; ring

lemma mem_F (h : ∀ i, 0 < S.slack i xc) (y) :
    xc + y ∈ S.F ↔ ∀ i, al S xc i y ≤ 1 := by
  refine forall_congr' fun i => ?_
  rw [slack_add h, mul_nonneg_iff_of_pos_left (h i)]
  exact sub_nonneg

lemma slack_line (h : ∀ i, 0 < S.slack i xc) (y) (i : Fin m) (t : ℝ) :
    HasDerivAt (fun t : ℝ => S.slack i (xc + t • y)) (-(S.slack i xc * al S xc i y)) t := by
  have he : (fun t : ℝ => S.slack i (xc + t • y)) = fun t =>
      S.slack i xc * (1 - t * al S xc i y) := by
    funext t
    rw [slack_add h, map_smul, smul_eq_mul]
  rw [he]
  have h1 : HasDerivAt (fun t : ℝ => t * al S xc i y) (1 * al S xc i y) t :=
    (hasDerivAt_id t).mul_const _
  have h3 := (h1.const_sub 1).const_mul (S.slack i xc)
  convert h3 using 1
  ring

lemma near_pos (h : ∀ i, 0 < S.slack i xc) (y) :
    ∀ᶠ t in nhds (0 : ℝ), ∀ i, 0 < S.slack i (xc + t • y) := by
  rw [Filter.eventually_all]
  intro i
  exact (slack_line h y i 0).continuousAt.eventually (lt_mem_nhds (by
    show 0 < S.slack i (xc + (0 : ℝ) • y)
    rw [zero_smul, add_zero]; exact h i))

/-- Stationarity of the barrier at its minimiser. -/
lemma sum_al (hc : S.IsAnalyticCenter xc) (y) : ∑ i, al S xc i y = 0 := by
  obtain ⟨h, hmin⟩ := hc
  have h0 : ∀ i, S.slack i (xc + (0 : ℝ) • y) = S.slack i xc := fun i => by simp
  have hb : HasDerivAt (fun t : ℝ => S.barrier (xc + t • y))
      (-∑ i, (-(S.slack i xc * al S xc i y)) / S.slack i xc) 0 := by
    unfold LinSystem.barrier
    apply HasDerivAt.fun_neg
    apply HasDerivAt.fun_sum
    intro i _
    have := (slack_line h y i 0).log (by rw [h0]; exact (h i).ne')
    rwa [h0] at this
  have hloc : IsLocalMin (fun t : ℝ => S.barrier (xc + t • y)) 0 := by
    filter_upwards [near_pos h y] with t ht
    simpa using hmin _ ht
  have := hloc.hasDerivAt_eq_zero hb
  rw [← this, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := (h i).ne'
  field_simp

/-- `hess` is the second derivative of the logarithmic barrier along lines. -/
theorem barrier_second_deriv (h : ∀ i, 0 < S.slack i xc) (y : Fin n → ℝ) :
    deriv (deriv fun t : ℝ => S.barrier (xc + t • y)) 0 = S.hess xc y := by
  have h0 : ∀ i, S.slack i (xc + (0 : ℝ) • y) = S.slack i xc := fun i => by simp
  have h1 : (deriv fun t : ℝ => S.barrier (xc + t • y)) =ᶠ[nhds 0]
      fun t => ∑ i, S.slack i xc * al S xc i y / S.slack i (xc + t • y) := by
    filter_upwards [near_pos h y] with t ht
    apply HasDerivAt.deriv
    have : ∑ i, S.slack i xc * al S xc i y / S.slack i (xc + t • y)
        = -∑ i, (-(S.slack i xc * al S xc i y)) / S.slack i (xc + t • y) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    unfold LinSystem.barrier
    apply HasDerivAt.fun_neg
    apply HasDerivAt.fun_sum
    intro i _
    exact (slack_line h y i t).log (ht i).ne'
  rw [h1.deriv_eq]
  apply HasDerivAt.deriv
  have h2 : S.hess xc y = ∑ i, (0 * S.slack i (xc + (0 : ℝ) • y)
      - S.slack i xc * al S xc i y * (-(S.slack i xc * al S xc i y)))
        / S.slack i (xc + (0 : ℝ) • y) ^ 2 := by
    unfold LinSystem.hess
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h0, ← al_apply]
    have := (h i).ne'
    field_simp
    ring
  rw [h2]
  apply HasDerivAt.fun_sum
  intro i _
  exact (hasDerivAt_const (0 : ℝ) (S.slack i xc * al S xc i y)).div (slack_line h y i 0)
    (by rw [h0]; exact (h i).ne')

end Normalised

section Lower
variable {k n : ℕ} {S : LinSystem (k + 1) n} {xc : Fin n → ℝ}

/-- Outer ellipsoid. -/
lemma outer (hc : S.IsAnalyticCenter xc) (y) (hy : xc + y ∈ S.F) :
    Hb S xc y y ≤ (k : ℝ) ^ 2 + k := by
  have hs := sum_al hc y
  rw [mem_F hc.1] at hy
  have h1 : ∑ i, (1 - al S xc i y) = (k : ℝ) + 1 := by
    rw [Finset.sum_sub_distrib, hs]; simp
  have h2 : ∑ i, (1 - al S xc i y) ^ 2 ≤ (∑ i, (1 - al S xc i y)) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => sub_nonneg.2 (hy i))
  have h3 : ∑ i, (1 - al S xc i y) ^ 2 = (k : ℝ) + 1 + ∑ i, al S xc i y * al S xc i y := by
    have : ∀ i, (1 - al S xc i y) ^ 2 = 1 - 2 * al S xc i y + al S xc i y * al S xc i y :=
      fun i => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
    simp
  rw [h1, h3] at h2
  rw [Hb_apply]; nlinarith

/-- `k` numbers with a given sum have a sum of squares at least `sum²/k`. -/
lemma sq_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) {N : ℝ} (hN : (s.card : ℝ) = N) :
    (∑ i ∈ s, f i) ^ 2 ≤ N * ∑ i ∈ s, f i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s f (fun _ => 1)
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, hN] at h
  linarith

/-- Inner ellipsoid. -/
lemma inner (hk : 2 ≤ k) (hc : S.IsAnalyticCenter xc) (y)
    (hy : Hb S xc y y ≤ ((k : ℝ) + 1) / k) : xc + y ∈ S.F := by
  have hs := sum_al hc y
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rw [mem_F hc.1]
  intro i
  rw [Hb_apply] at hy
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hs hy
  have h := sq_sum_le (Finset.univ.erase i) (fun j => al S xc j y) (N := k)
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ i)]; simp)
  simp only [pow_two (al S xc _ y)] at h
  set T := ∑ j ∈ Finset.univ.erase i, al S xc j y * al S xc j y
  have hT : ∑ j ∈ Finset.univ.erase i, al S xc j y = -al S xc i y := by linarith
  rw [hT] at h
  rw [le_div_iff₀ (by linarith)] at hy
  by_contra hcon
  push Not at hcon
  have h1 : 1 < al S xc i y * al S xc i y := by nlinarith
  have h2 : 0 < ((k : ℝ) + 1) * (al S xc i y * al S xc i y - 1) := mul_pos (by linarith) (by linarith)
  nlinarith

/-- **The line lemma for linear inequalities.** `k + 1` numbers with sum zero and sum of squares
`p² + b² + (k-1)δ²`: either all are at most `p`, or all are at least `-b`. -/
lemma line_lemma (hk : 2 ≤ k) (ξ : Fin (k + 1) → ℝ) (hξ : ∑ i, ξ i = 0) {p b δ : ℝ}
    (hb : 0 < b) (hδ : 0 ≤ δ) (hpb : p - b = ((k : ℝ) - 1) * δ) (hδb : δ ≤ b)
    (hN : ∑ i, ξ i * ξ i = p ^ 2 + b ^ 2 + ((k : ℝ) - 1) * δ ^ 2) :
    (∀ i, ξ i ≤ p) ∨ (∀ i, -b ≤ ξ i) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hcon
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < p := by nlinarith
  have hij : i ≠ j := by rintro rfl; linarith
  have hji : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hji] at hξ hN
  have hcard : (((Finset.univ.erase i).erase j).card : ℝ) = (k : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hji, Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    push_cast [Nat.cast_sub (show 1 ≤ k by omega)]; ring
  have h := sq_sum_le ((Finset.univ.erase i).erase j) ξ hcard
  simp only [pow_two (ξ _)] at h
  set T := ∑ l ∈ (Finset.univ.erase i).erase j, ξ l * ξ l
  set s := ∑ l ∈ (Finset.univ.erase i).erase j, ξ l
  obtain ⟨x, hx⟩ : ∃ x, x = ξ i - p := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = -b - ξ j := ⟨_, rfl⟩
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have e1 : ξ i = p + x := by linarith
  have e2 : ξ j = -b - y := by linarith
  have e3 : s = -(((k : ℝ) - 1) * δ + (x - y)) := by linarith
  have e4 : T = ((k : ℝ) - 1) * δ ^ 2 - 2 * p * x - x ^ 2 - 2 * b * y - y ^ 2 := by
    rw [e1, e2] at hN; linarith
  rw [e3, e4] at h
  have hk1 : 0 < (k : ℝ) - 1 := by linarith
  have h5 : 0 < ((k : ℝ) - 1) * (2 * x * (p + δ) + 2 * y * (b - δ) + x ^ 2 + y ^ 2) := by
    apply mul_pos hk1
    have a1 : 0 < x * (p + δ) := mul_pos hx0 (by linarith)
    have a2 : 0 ≤ y * (b - δ) := mul_nonneg hy0.le (by linarith)
    nlinarith [sq_nonneg x, sq_nonneg y]
  nlinarith [sq_nonneg (x - y)]

lemma line_feasible (hk : 2 ≤ k) (hc : S.IsAnalyticCenter xc) (u : Fin n → ℝ)
    (hu : Hb S xc u u = ((k : ℝ) + 1) / k) {w : ℝ} (hw : 0 ≤ w) (hw2 : 2 * w ≤ (k : ℝ) - 1) :
    xc + (Mw k w - w) • u ∈ S.F ∨ xc + (-(Mw k w + w)) • u ∈ S.F := by
  obtain ⟨hb0, hδ0, hpb, hδb, hρ⟩ := pb_facts hk hw hw2
  obtain ⟨hM, -⟩ := Mw_facts hk hw
  have h := line_lemma hk (fun i => al S xc i u) (sum_al hc u) hb0 hδ0 hpb hδb
    (by rw [← hρ, ← hu, Hb_apply])
  have h1 : 0 < Mw k w - w := by linarith
  have h2 : 0 < Mw k w + w := by linarith
  refine h.imp (fun h => ?_) (fun h => ?_)
  · rw [mem_F hc.1]
    intro i
    have := h i
    rw [le_div_iff₀ h1] at this
    rw [map_smul, smul_eq_mul]; linarith
  · rw [mem_F hc.1]
    intro i
    have h3 := mul_le_mul_of_nonneg_right (h i) h2.le
    have h4 : -(1 / (Mw k w + w)) * (Mw k w + w) = -1 := by field_simp
    rw [h4] at h3
    rw [map_smul, smul_eq_mul]; linarith

end Lower

/-- The radius in the definition of a run, for `m = k + 1`. -/
lemma radius_eq (k : ℕ) : ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) - 1) = ((k : ℝ) + 1) / k := by
  push_cast; rw [add_sub_cancel_right]

/-- **Lower bound.** `k + 1` linear inequalities have at least the guarantee `min φ k` of `k` convex
quadratic ones, in every dimension. -/
theorem lower_bound {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα : 0 ≤ α)
    (hαφ : ∀ w, 0 ≤ w → w ≤ 1 → α ≤ φ k w) : Guarantee (k + 1) α := by
  intro n S q xc xh xo xn xx run hnF hn hxF hx
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hc := run.center
  have hball := run.ball
  have htrs := run.trs
  rw [radius_eq] at hball htrs
  set ρ : ℝ := ((k : ℝ) + 1) / k with hρ
  have hρ0 : 0 < ρ := by positivity
  set u := xh - xc with hu
  have hxh : xh = xc + u := by rw [hu]; abel
  set A : LinearMap.BilinForm ℝ (Fin n → ℝ) := Matrix.toLinearMap₂' ℝ q.A with hA
  have hAa : ∀ x y, A x y = x ⬝ᵥ (q.A *ᵥ y) := fun x y => Matrix.toLinearMap₂'_apply' _ _ _
  have hAs : ∀ x y, A x y = A y x := by
    intro x y
    rw [hAa, hAa, dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, q.symm]
  set G : (Fin n → ℝ) →ₗ[ℝ] ℝ := A xh + dotL q.b with hG
  have hqv : ∀ x, q.val x = A x x / 2 + dotL q.b x + q.r := fun x => by
    rw [Quad.val, hAa, dotL_apply]
  have hval : ∀ d, q.val (xh + d) = q.val xh + (G d + A d d / 2) := by
    intro d
    simp only [hqv, hG, map_add, LinearMap.add_apply]
    rw [hAs d xh]; ring
  rw [hess_eq] at hball
  have hpos : ∀ y, 0 ≤ Hb S xc y y := fun y => by
    rw [Hb_apply]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  obtain ⟨l, hl0, hcomp, hopt⟩ := trs (Hb S xc) A G (Hb_symm S xc) hAs hpos hρ0 u hball (by
    intro d hd
    have h1 := htrs (xh + d) (by
      rw [hess_eq]
      have : xh + d - xc = u + d := by rw [hu]; abel
      rw [this]; exact hd)
    rw [hval] at h1; linarith)
  have hlu : l * Hb S xc u u = l * ρ := by linarith
  have hline : ∀ t : ℝ, 0 ≤ t * (G u + l * ρ) + t ^ 2 * ((A u u + l * ρ) / 2) := by
    intro t
    have h1 := hopt (t • u)
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
    have e : l * (Hb S xc u u + t * Hb S xc u u + (t * Hb S xc u u + t * (t * Hb S xc u u))
        - Hb S xc u u) = (2 * t + t ^ 2) * (l * Hb S xc u u) := by ring
    rw [hlu] at e
    linarith
  have hG0 : G u + l * ρ = 0 := by
    have h1 : 0 ≤ G u + l * ρ := quad_near one_pos (fun t _ _ => hline t)
    have h2 : 0 ≤ -(G u + l * ρ) := quad_near one_pos (s := (A u u + l * ρ) / 2) (fun t _ _ => by
      have := hline (-t); nlinarith)
    linarith
  have hP : 0 ≤ (A u u + l * ρ) / 2 := by
    have := hline 1; rw [hG0] at this; linarith
  have hqs : ∀ s : ℝ, q.val (xc + s • u) = q.val xh +
      (-(l * ρ / 2) * (s ^ 2 - 1) + (A u u + l * ρ) / 2 * (s - 1) ^ 2) := by
    intro s
    have : xc + s • u = xh + (s - 1) • u := by rw [hxh, sub_smul, one_smul]; abel
    rw [this, hval]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    have : G u = -(l * ρ) := by linarith
    rw [this]; ring
  have key := scalar_lower (m := k) hk hα hαφ (Λ := l * ρ / 2) (P := (A u u + l * ρ) / 2)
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
      have h4 : l * Hb S xc (xn - xc) (xn - xc) ≤ l * ((k : ℝ) ^ 2 + k) :=
        mul_le_mul_of_nonneg_left h3 hl0
      have h5 : (k : ℝ) ^ 2 + k = k ^ 2 * ρ := by rw [hρ]; field_simp
      rw [h5] at h4
      nlinarith)
    (fun s => xc + s • u ∈ S.F)
    (by
      intro s hs
      apply inner hk hc
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      have : s ^ 2 * Hb S xc u u ≤ 1 * Hb S xc u u := mul_le_mul_of_nonneg_right hs (hpos u)
      nlinarith)
    (by
      intro hΛ w hw hw2
      have hlne : l ≠ 0 := by
        intro h; rw [h] at hΛ; norm_num at hΛ
      have : Hb S xc u u = ρ := mul_left_cancel₀ hlne hlu
      exact line_feasible hk hc u this hw hw2)
    (by
      intro s hs
      have := run.out_min s hs
      rw [← hu, hqs] at this; linarith)
    (by
      intro s hs
      have := hx _ hs
      rw [hqs] at this; linarith)
  linarith

/-! ### The systems for the upper bound -/

/-- `j + 3` linear inequalities in the plane. With `e = 1/K`, `K = j + 2`, the point `(1,1)` lies on all lines but the first,
so the feasible region is a triangle. -/
def exS (j : ℕ) (K e p b x : ℝ) : LinSystem (j + 3) 2 where
  c := Fin.cons ![-e, -(K - e)] (Fin.cons ![p, 1 - p] (Fin.cons ![-b, 1 + b] fun _ => ![x, 1 - x]))
  d _ := 1

/-- The objective `w (t-1)² - (1+w) (t² + (K²-1) s²)`. -/
def exq (K w : ℝ) : Quad 2 where
  A := !![-2, 0; 0, -2 * (1 + w) * (K ^ 2 - 1)]
  b := ![-2 * w, 0]
  r := w
  symm := by ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma exq_val (K w : ℝ) (x) : (exq K w).val x =
    w * (x 0 - 1) ^ 2 - (1 + w) * (x 0 ^ 2 + (K ^ 2 - 1) * x 1 ^ 2) := by
  simp [Quad.val, exq, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring_nf

section Upper
variable {j : ℕ} {K e p b x : ℝ}

lemma ex_slack_zero (i) : (exS j K e p b x).slack i 0 = 1 := by simp [LinSystem.slack, exS]

lemma ex_forall (P : ℝ → Prop) (y) : (∀ i, P ((exS j K e p b x).c i ⬝ᵥ y)) ↔
    P (-e * y 0 - (K - e) * y 1) ∧ P (p * y 0 + (1 - p) * y 1) ∧ P (-b * y 0 + (1 + b) * y 1) ∧
      ∀ _ : Fin j, P (x * y 0 + (1 - x) * y 1) := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
  simp only [exS, Fin.cons_zero, Fin.cons_succ, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [show -e * y 0 + -(K - e) * y 1 = -e * y 0 - (K - e) * y 1 by ring]

lemma ex_sum (f : ℝ → ℝ) (y) : ∑ i, f ((exS j K e p b x).c i ⬝ᵥ y) =
    f (-e * y 0 - (K - e) * y 1) + (f (p * y 0 + (1 - p) * y 1) + (f (-b * y 0 + (1 + b) * y 1) +
      j * f (x * y 0 + (1 - x) * y 1))) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [exS, Fin.cons_zero, Fin.cons_succ, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show -e * y 0 + -(K - e) * y 1 = -e * y 0 - (K - e) * y 1 by ring]

lemma ex_center (hK : (j : ℝ) = K - 2) (hs : -e + p - b + j * x = 0) :
    (exS j K e p b x).IsAnalyticCenter 0 := by
  refine ⟨fun i => by rw [ex_slack_zero]; exact one_pos, fun y hy => ?_⟩
  have h0 : (exS j K e p b x).barrier 0 = 0 := by simp [LinSystem.barrier, ex_slack_zero]
  rw [h0, LinSystem.barrier, ← Finset.sum_neg_distrib]
  have h1 : ∑ i, (exS j K e p b x).c i ⬝ᵥ y ≤ ∑ i, -Real.log ((exS j K e p b x).slack i y) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h2 := Real.log_le_sub_one_of_pos (hy i)
    have h3 : (exS j K e p b x).slack i y = 1 - (exS j K e p b x).c i ⬝ᵥ y := rfl
    rw [h3] at h2 ⊢; linarith
  refine le_trans (le_of_eq ?_) h1
  have := ex_sum (j := j) (K := K) (e := e) (p := p) (b := b) (x := x) (fun r => r) y
  beta_reduce at this
  rw [this]
  linear_combination (y 1 - y 0) * hs - y 1 * hK

lemma ex_hess (hK : (j : ℝ) = K - 2) (he : K * e = 1) (hs : -e + p - b + j * x = 0)
    (hq : e ^ 2 + p ^ 2 + b ^ 2 + j * x ^ 2 = 1 + e) (y) :
    (exS j K e p b x).hess 0 y = (1 + e) * (y 0 ^ 2 + (K ^ 2 - 1) * y 1 ^ 2) := by
  simp only [LinSystem.hess, ex_slack_zero, div_one]
  rw [ex_sum (fun r => r ^ 2) y]
  linear_combination (y 0 ^ 2 - 2 * y 0 * y 1 + y 1 ^ 2) * hq + (2 * y 0 * y 1 - 2 * y 1 ^ 2) * hs
    + (2 * y 0 * y 1 - K * y 1 ^ 2 - 2 * y 1 ^ 2) * he + y 1 ^ 2 * hK

set_option maxHeartbeats 1000000 in
/-- **Upper bound, raw form.** -/
theorem upper_core (hj : 1 ≤ j) (hK : (j : ℝ) = K - 2) (he : K * e = 1)
    (hs : -e + p - b + j * x = 0) (hq : e ^ 2 + p ^ 2 + b ^ 2 + j * x ^ 2 = 1 + e) (hxp : x ≤ p)
    {w M : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1) (hM : w < M) (hp : p * (M - w) = 1) (hb : b * (M + w) = 1)
    {α : ℝ} (hα : Guarantee (j + 3) α) : α ≤ M ^ 2 / ((1 + w) * (K ^ 2 + w)) := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hK3 : 3 ≤ K := by linarith
  have he0 : 0 < e := by
    by_contra h
    push Not at h
    nlinarith
  have hKe : e = 1 / K := by field_simp; linarith
  have hMw : 0 < M - w := by linarith
  have hMw' : 0 < M + w := by linarith
  have hp0 : 0 < p := by
    by_contra h
    push Not at h
    nlinarith
  have hb0 : 0 < b := by
    by_contra h
    push Not at h
    nlinarith
  have hc := ex_center hK hs
  have hrad : ((j + 3 : ℕ) : ℝ) / (((j + 3 : ℕ) : ℝ) - 1) = 1 + e := by
    push_cast; rw [hK, hKe, show K - 2 + 3 = K + 1 by ring, add_sub_cancel_right]
    have : K ≠ 0 := by linarith
    field_simp
  have hcast : (((j + 2 : ℕ) : ℝ)) = K := by push_cast; linarith
  have hh := ex_hess hK he hs hq
  have he1 : 0 < 1 + e := by linarith
  have houter : ∀ y ∈ (exS j K e p b x).F, y 0 ^ 2 + (K ^ 2 - 1) * y 1 ^ 2 ≤ K ^ 2 := by
    intro y hy
    have h1 := outer (k := j + 2) hc y (by rwa [zero_add])
    rw [← hess_eq, hh, hcast] at h1
    have h2 : K ^ 2 + K = (1 + e) * K ^ 2 := by linear_combination -K * he
    rw [h2] at h1
    exact le_of_mul_le_mul_left h1 he1
  have hinner : ∀ y : Fin 2 → ℝ, y 0 ^ 2 + (K ^ 2 - 1) * y 1 ^ 2 ≤ 1 → y ∈ (exS j K e p b x).F := by
    intro y hy
    have := inner (k := j + 2) (by omega) hc y (by
      rw [← hess_eq, hh, hcast]
      have h2 : (K + 1) / K = (1 + e) * 1 := by rw [hKe]; field_simp
      rw [h2]
      exact mul_le_mul_of_nonneg_left hy he1.le)
    rwa [zero_add] at this
  have hmemF : ∀ y : Fin 2 → ℝ, y ∈ (exS j K e p b x).F ↔
      0 ≤ 1 - (-e * y 0 - (K - e) * y 1) ∧ 0 ≤ 1 - (p * y 0 + (1 - p) * y 1) ∧
      0 ≤ 1 - (-b * y 0 + (1 + b) * y 1) ∧ ∀ _ : Fin j, 0 ≤ 1 - (x * y 0 + (1 - x) * y 1) :=
    fun y => ex_forall (fun r => 0 ≤ 1 - r) y
  have hline : ∀ t : ℝ, (0 : Fin 2 → ℝ) + t • (![1, 0] - 0) = ![t, 0] := by
    intro t; ext i; fin_cases i <;> simp
  have hout : ∀ t : ℝ, (exq K w).val ![t, 0] = w ^ 2 + w - (t + w) ^ 2 := by
    intro t; rw [exq_val]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hkk : (0 : ℝ) ≤ K ^ 2 - 1 := by nlinarith
  have hrun : IsRun (exS j K e p b x) (exq K w) 0 ![1, 0] ![M - w, 0] := by
    refine ⟨?_, hc, ?_, ?_, ?_, ⟨M - w, (hline _).symm⟩, ?_⟩
    · refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := K)).subset ?_
      intro y hy
      have h1 := houter y hy
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by linarith)]
      have h3 : (3 : ℝ) ≤ K ^ 2 - 1 := by nlinarith
      intro i
      rw [Real.norm_eq_abs]
      apply abs_le_of_sq_le_sq _ (by linarith)
      fin_cases i
      · simp only [Fin.zero_eta]
        nlinarith [mul_nonneg hkk (sq_nonneg (y 1))]
      · simp only [Fin.mk_one]
        nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    · rw [hrad, hh]
      simp
    · intro y hy
      rw [hrad, sub_zero, hh] at hy
      have h1 : y 0 ^ 2 + (K ^ 2 - 1) * y 1 ^ 2 ≤ 1 :=
        le_of_mul_le_mul_left (by rwa [mul_one]) he1
      rw [hout, exq_val]
      have h2 : (1 + w) * (y 0 ^ 2 + (K ^ 2 - 1) * y 1 ^ 2) ≤ (1 + w) * 1 :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      have h3 : 0 ≤ w * (y 0 - 1) ^ 2 := by positivity
      nlinarith
    · rw [hmemF]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨?_, ?_, ?_, fun _ => ?_⟩
      · nlinarith [mul_pos he0 hMw]
      · linarith
      · nlinarith [mul_pos hb0 hMw]
      · nlinarith [mul_le_mul_of_nonneg_right hxp hMw.le]
    · intro t ht
      rw [hline] at ht ⊢
      rw [hmemF] at ht
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ht
      obtain ⟨-, h1, h2, -⟩ := ht
      have h1' : t ≤ M - w := by
        by_contra hcon
        push Not at hcon
        nlinarith [mul_lt_mul_of_pos_left hcon hp0]
      have h2' : -(M + w) ≤ t := by
        by_contra hcon
        push Not at hcon
        nlinarith [mul_lt_mul_of_pos_left hcon hb0]
      rw [hout, hout]
      nlinarith [mul_nonneg (sub_nonneg.2 h1') (show 0 ≤ t + (M + w) by linarith)]
  have hminF : (![1, 1] : Fin 2 → ℝ) ∈ (exS j K e p b x).F := by
    rw [hmemF]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨?_, ?_, ?_, fun _ => ?_⟩ <;> nlinarith
  have hmin : ∀ y ∈ (exS j K e p b x).F, (exq K w).val ![1, 1] ≤ (exq K w).val y := by
    intro y hy
    have h1 := houter y hy
    rw [exq_val, exq_val]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + w by linarith)
    have h3 : 0 ≤ w * (y 0 - 1) ^ 2 := by positivity
    nlinarith
  have hmaxF : (![-w, 0] : Fin 2 → ℝ) ∈ (exS j K e p b x).F := by
    apply hinner
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  have hmax : ∀ y ∈ (exS j K e p b x).F, (exq K w).val y ≤ (exq K w).val ![-w, 0] := by
    intro y _
    rw [hout, exq_val]
    have h3 : 0 ≤ (1 + w) * ((K ^ 2 - 1) * y 1 ^ 2) := by positivity
    nlinarith [sq_nonneg (y 0 + w)]
  have h := hα 2 _ _ _ _ _ _ _ hrun hminF hmin hmaxF hmax
  rw [hout, hout, exq_val] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **Upper bound.** For `k = j + 2`, `m = j + 3 ≥ 4` and a parameter `z ≥ 1/k`. -/
theorem upper_bound (hj : 1 ≤ j) (hK : (j : ℝ) = K - 2) {z c w : ℝ} (hz : 1 / K ≤ z) (hc : 0 < c)
    (hc2 : 2 * c = 1 + 1 / K - 1 / K ^ 2 - z ^ 2 - (z - 1 / K) ^ 2 / (K - 2))
    (hw : w = z / (2 * c)) (hw1 : w ≤ 1) {α : ℝ} (hα : Guarantee (j + 3) α) :
    α ≤ (1 / c + w ^ 2) / ((1 + w) * (K ^ 2 + w)) := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hK3 : 3 ≤ K := by linarith
  have hz0 : 0 < z := lt_of_lt_of_le (by positivity) hz
  have hw0 : 0 < w := by rw [hw]; positivity
  have hM2 : √(1 / c + w ^ 2) ^ 2 = 1 / c + w ^ 2 := Real.sq_sqrt (by positivity)
  have hMw : w < √(1 / c + w ^ 2) := Real.lt_sqrt_of_sq_lt (by linarith [one_div_pos.2 hc])
  set M := √(1 / c + w ^ 2)
  have h1 : 0 < M - w := by linarith
  have h2 : 0 < M + w := by linarith
  have hprod : (M - w) * (M + w) = 1 / c := by linear_combination hM2
  have hpb : 1 / (M - w) * (1 / (M + w)) = c := by
    rw [one_div_mul_one_div, hprod, one_div_one_div]
  have hpmb : 1 / (M - w) - 1 / (M + w) = z := by
    have : 1 / (M - w) - 1 / (M + w) = 2 * w * (1 / (M - w) * (1 / (M + w))) := by field_simp; ring
    rw [this, hpb, hw]; field_simp
  rw [← hM2]
  have hj0 : (j : ℝ) ≠ 0 := by linarith
  refine upper_core (e := 1 / K) (p := 1 / (M - w)) (b := 1 / (M + w)) (x := -(z - 1 / K) / j)
    hj hK (by field_simp) ?_ ?_ ?_ hw0.le hw1 hMw (by field_simp) (by field_simp) hα
  · rw [mul_div_cancel₀ _ hj0]; linarith
  · have e1 : (j : ℝ) * (-(z - 1 / K) / j) ^ 2 = (z - 1 / K) ^ 2 / (K - 2) := by
      rw [← hK]; field_simp
    rw [e1]
    linear_combination (1 / (M - w) - 1 / (M + w) + z) * hpmb + 2 * hpb + hc2
  · have a1 : -(z - 1 / K) / j ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have a2 : 0 < 1 / (M - w) := by positivity
    linarith

end Upper

/-! ### The limit -/

/-- The limit function `(1 + √(1 + 4w²) + w²)/(1 + w)`. -/
noncomputable def hlim (w : ℝ) : ℝ := (1 + √(1 + 4 * w ^ 2) + w ^ 2) / (1 + w)

lemma hlim_ge {w : ℝ} (hw : 1 ≤ w) : 2 ≤ hlim w := by
  have h1 : 2 * w ≤ √(1 + 4 * w ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [hlim, le_div_iff₀ (by linarith)]
  nlinarith

lemma hlim_lt : hlim (32376 / 100000) < 17346 / 10000 := by
  have h1 : √(1 + 4 * (32376 / 100000 : ℝ) ^ 2) ≤ 119134 / 100000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [hlim, div_lt_iff₀ (by norm_num)]
  nlinarith

lemma hlim_gt {w : ℝ} (hw : 0 ≤ w) : 17345 / 10000 < hlim w := by
  have h1 : 83939 / 100000 + 108704 / 100000 * w ≤ √(1 + 4 * w ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (w - 32376 / 100000), hw]
  rw [hlim, lt_div_iff₀ (by linarith)]
  nlinarith [sq_nonneg (w - 32376 / 100000)]

lemma hlim_continuousOn : ContinuousOn hlim (Set.Icc 0 1) := by
  have hs : Continuous fun w : ℝ => √(1 + 4 * w ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul (continuous_pow 2)))
  refine ((continuous_const.add hs).add (continuous_pow 2)).continuousOn.div
    (continuous_const.add continuous_id).continuousOn ?_
  intro w hw
  have := hw.1
  show (1 : ℝ) + w ≠ 0
  positivity

/-- `hlim` has a smallest value on `[0, ∞)`, taken at a point of `(0, 1)`. -/
lemma hlim_min : ∃ w, 0 < w ∧ w < 1 ∧ ∀ v, 0 ≤ v → hlim w ≤ hlim v := by
  obtain ⟨w, hw, h⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
    hlim_continuousOn
  have h0 : hlim w ≤ hlim (32376 / 100000) := h (by constructor <;> norm_num)
  have h1 := h0.trans_lt hlim_lt
  have hw1 : w < 1 := by
    by_contra hc
    push Not at hc
    linarith [hlim_ge hc]
  have hw0 : 0 < w := by
    rcases hw.1.lt_or_eq with h2 | h2
    · exact h2
    · rw [← h2] at h1
      norm_num [hlim] at h1
  refine ⟨w, hw0, hw1, fun v hv => ?_⟩
  rcases le_total v 1 with h2 | h2
  · exact h ⟨hv, h2⟩
  · linarith [hlim_ge h2]

/-- An explicit lower bound: `κ k / ((k+1)(k²+1))`. -/
theorem lower_explicit {k : ℕ} (hk : 2 ≤ k) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : ∀ w, 0 ≤ w → κ ≤ hlim w) :
    Guarantee (k + 1) (k * κ / ((k + 1) * (k ^ 2 + 1))) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  refine lower_bound hk (by positivity) fun w hw hw1 => ?_
  have h1 := hκ w hw
  rw [hlim, le_div_iff₀ (by linarith)] at h1
  have h2 : √(1 + 4 * w ^ 2) ≤ √(1 + 4 * ((k : ℝ) + 1) / (k - 1) * w ^ 2) := by
    apply Real.sqrt_le_sqrt
    have : 4 ≤ 4 * ((k : ℝ) + 1) / (k - 1) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg w)]
  rw [φ, X, div_le_div_iff₀ (by positivity) (by positivity)]
  set s := √(1 + 4 * ((k : ℝ) + 1) / (k - 1) * w ^ 2)
  have h3 : κ * (1 + w) ≤ 1 + s + w ^ 2 := by linarith
  have h4 : (k : ℝ) * (κ * (1 + w)) ≤ k * (1 + s) + (k + 1) * w ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ k by linarith), sq_nonneg w]
  have h5 : (k : ℝ) ^ 2 + w ≤ k ^ 2 + 1 := by linarith
  have h6 : (0 : ℝ) ≤ k * (κ * (1 + w)) := by positivity
  calc (k : ℝ) * κ * ((k + 1) * (1 + w) * (k ^ 2 + w))
      = (k + 1) * (k * (κ * (1 + w)) * (k ^ 2 + w)) := by ring
    _ ≤ (k + 1) * ((k * (1 + s) + (k + 1) * w ^ 2) * (k ^ 2 + 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact mul_le_mul h4 h5 (by positivity) (h6.trans h4)
    _ = _ := by ring

/-- `2 p b` as a function of `e = 1/k`. -/
noncomputable def cc (z e : ℝ) : ℝ := (1 + e - e ^ 2 - z ^ 2 - (z - e) ^ 2 * e / (1 - 2 * e)) / 2

/-- `(k+1)²` times the upper bound, as a function of `e = 1/k`. -/
noncomputable def UU (z e : ℝ) : ℝ :=
  (1 + e) ^ 2 * (1 / cc z e + (z / (2 * cc z e)) ^ 2)
    / ((1 + z / (2 * cc z e)) * (1 + e ^ 2 * (z / (2 * cc z e))))

lemma cc_cont (z : ℝ) : ContinuousAt (cc z) 0 := by
  unfold cc
  have h1 : ContinuousAt (fun e : ℝ => (z - e) ^ 2 * e / (1 - 2 * e)) 0 := by
    have a1 : ContinuousAt (fun e : ℝ => (z - e) ^ 2 * e) 0 := by fun_prop
    have a2 : ContinuousAt (fun e : ℝ => 1 - 2 * e) 0 := by fun_prop
    exact a1.div a2 (by norm_num)
  exact ((show ContinuousAt (fun e : ℝ => 1 + e - e ^ 2 - z ^ 2) 0 by fun_prop).sub h1).div_const 2

/-- **The limit.** `m²` times the best guarantee for `m` linear inequalities tends to the minimum of
`hlim`. -/
theorem limit_exact : ∃ κ, IsLeast (hlim '' Set.Ici 0) κ ∧ 17345 / 10000 < κ ∧ κ < 17346 / 10000 ∧
    Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ 2 * sSup {α | Guarantee m α}) Filter.atTop (nhds κ) := by
  obtain ⟨v, hv0, hv1, hv⟩ := hlim_min
  have hκ1 : 17345 / 10000 < hlim v := hlim_gt hv0.le
  refine ⟨hlim v, ⟨⟨v, hv0.le, rfl⟩, ?_⟩, hκ1, (hv _ (by norm_num)).trans_lt hlim_lt, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩; exact hv u hu
  -- the parameter `z`
  set s := √(1 + 4 * v ^ 2) with hs
  have hs2 : s ^ 2 = 1 + 4 * v ^ 2 := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set z := 2 * v / (1 + s) with hz
  have hz0 : 0 < z := by positivity
  have hc0 : cc z 0 = 1 / (1 + s) := by
    simp only [cc, hz]; field_simp; nlinarith
  have hw0 : z / (2 * cc z 0) = v := by rw [hc0, hz]; field_simp
  have hU0 : UU z 0 = hlim v := by
    simp only [UU]; rw [hw0, hc0, hlim, ← hs]; simp
  have hcpos : 0 < cc z 0 := by rw [hc0]; positivity
  have hwc : ContinuousAt (fun e => z / (2 * cc z e)) 0 :=
    continuousAt_const.div (continuousAt_const.mul (cc_cont z)) (mul_pos two_pos hcpos).ne'
  have hUc : ContinuousAt (UU z) 0 := by
    have a1 : ContinuousAt (fun e : ℝ => 1 / cc z e) 0 := continuousAt_const.div (cc_cont z) hcpos.ne'
    have a2 : ContinuousAt (fun e : ℝ => (1 + e) ^ 2 * (1 / cc z e + (z / (2 * cc z e)) ^ 2)) 0 :=
      (show ContinuousAt (fun e : ℝ => (1 + e) ^ 2) 0 by fun_prop).mul (a1.add (hwc.pow 2))
    have a3 : ContinuousAt (fun e : ℝ => (1 + z / (2 * cc z e)) * (1 + e ^ 2 * (z / (2 * cc z e)))) 0 :=
      (continuousAt_const.add hwc).mul
        (continuousAt_const.add ((show ContinuousAt (fun e : ℝ => e ^ 2) 0 by fun_prop).mul hwc))
    refine a2.div a3 ?_
    rw [hw0]
    positivity
  -- `e = 1/(j+2)`
  have he : Filter.Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 2)) Filter.atTop (nhds 0) := by
    have := (Filter.tendsto_add_atTop_iff_nat 2).2 (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine this.congr fun j => ?_
    push_cast; rfl
  have hUt := (hUc.tendsto.comp he)
  rw [hU0] at hUt
  have hLc : ContinuousAt (fun e : ℝ => (1 + e) / (1 + e ^ 2) * hlim v) 0 :=
    ((show ContinuousAt (fun e : ℝ => 1 + e) 0 by fun_prop).div
      (show ContinuousAt (fun e : ℝ => 1 + e ^ 2) 0 by fun_prop) (by norm_num)).mul continuousAt_const
  have hLt := (hLc.tendsto.comp he)
  have hL0 : (1 + (0 : ℝ)) / (1 + 0 ^ 2) * hlim v = hlim v := by norm_num
  rw [hL0] at hLt
  rw [← Filter.tendsto_add_atTop_iff_nat 3]
  -- every valid guarantee is at most the upper bound, for large `j`
  have hev : ∀ᶠ j : ℕ in Filter.atTop, ∀ α, Guarantee (j + 3) α →
      ((j + 3 : ℕ) : ℝ) ^ 2 * α ≤ UU z (1 / ((j : ℝ) + 2)) := by
    have h1 := he.eventually ((cc_cont z).eventually (lt_mem_nhds hcpos))
    have h2 := he.eventually (hwc.eventually (gt_mem_nhds (show z / (2 * cc z 0) < 1 by
      rw [hw0]; exact hv1)))
    have h3 := he.eventually (gt_mem_nhds hz0)
    filter_upwards [h1, h2, h3, Filter.eventually_ge_atTop 1] with j h1 h2 h3 hj α hα
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    set K : ℝ := (j : ℝ) + 2 with hK
    have hK0 : 0 < K := by linarith
    have hjK : (j : ℝ) = K - 2 := by linarith
    have hK2 : K - 2 ≠ 0 := by linarith
    set c := cc z (1 / K) with hc
    have hcK : 2 * c = 1 + 1 / K - 1 / K ^ 2 - z ^ 2 - (z - 1 / K) ^ 2 / (K - 2) := by
      rw [hc, cc]
      have e1 : (z - 1 / K) ^ 2 * (1 / K) / (1 - 2 * (1 / K)) = (z - 1 / K) ^ 2 / (K - 2) := by
        have : 1 - 2 * (1 / K) = (K - 2) / K := by field_simp
        rw [this]; field_simp
      rw [e1]; ring_nf
    have h4 := upper_bound hj hjK h3.le h1 hcK rfl h2.le hα
    set w := z / (2 * c)
    have hw : 0 < w := by positivity
    have h5 : UU z (1 / K) = (K + 1) ^ 2 * ((1 / c + w ^ 2) / ((1 + w) * (K ^ 2 + w))) := by
      show (1 + 1 / K) ^ 2 * (1 / c + w ^ 2) / ((1 + w) * (1 + (1 / K) ^ 2 * w)) = _
      field_simp
    rw [h5]
    have h6 : ((j + 3 : ℕ) : ℝ) = K + 1 := by push_cast; linarith
    rw [h6]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  have hlow : ∀ j : ℕ, Guarantee (j + 3)
      (((j : ℝ) + 2) * hlim v / (((j : ℝ) + 2 + 1) * (((j : ℝ) + 2) ^ 2 + 1))) := by
    intro j
    have := lower_explicit (k := j + 2) (by omega) (show 0 ≤ hlim v by linarith) hv
    push_cast at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLt hUt ?_ ?_
  · filter_upwards [hev] with j hj
    have hb : BddAbove {α | Guarantee (j + 3) α} :=
      ⟨UU z (1 / ((j : ℝ) + 2)) / ((j + 3 : ℕ) : ℝ) ^ 2, fun α hα => by
        rw [le_div_iff₀ (by positivity)]; linarith [hj α hα]⟩
    have h1 := mul_le_mul_of_nonneg_left (le_csSup hb (hlow j))
      (show (0 : ℝ) ≤ ((j + 3 : ℕ) : ℝ) ^ 2 by positivity)
    refine le_trans (le_of_eq ?_) h1
    simp only [Function.comp]
    rw [show ((j + 3 : ℕ) : ℝ) = (j : ℝ) + 2 + 1 by push_cast; linarith]
    have hK : 0 < (j : ℝ) + 2 := by positivity
    generalize (j : ℝ) + 2 = K at hK
    field_simp
  · filter_upwards [hev] with j hj
    have hne : {α | Guarantee (j + 3) α}.Nonempty := ⟨_, hlow j⟩
    have h0 : (0 : ℝ) < ((j + 3 : ℕ) : ℝ) ^ 2 := by positivity
    have : sSup {α | Guarantee (j + 3) α} ≤ UU z (1 / ((j : ℝ) + 2)) / ((j + 3 : ℕ) : ℝ) ^ 2 :=
      csSup_le hne fun α hα => by rw [le_div_iff₀ h0]; linarith [hj α hα]
    rw [le_div_iff₀ h0] at this
    simp only [Function.comp]; linarith

/-! ### The minimum exists, and an example -/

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

/-- Four linear inequalities: `0.1495` is a valid guarantee and `0.1564` is not. -/
theorem four_inequalities : Guarantee 4 (1495 / 10000) ∧ ¬ Guarantee 4 (1564 / 10000) := by
  constructor
  · refine lower_bound (k := 3) (by norm_num) (by norm_num) fun w hw _ => ?_
    have h1 : 84904 / 100000 + 14943 / 10000 * w ≤
        √(1 + 4 * (((3 : ℕ) : ℝ) + 1) / ((3 : ℕ) - 1) * w ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      push_cast
      nlinarith [sq_nonneg (w - 22 / 100)]
    rw [φ, X, le_div_iff₀ (by positivity)]
    push_cast at h1 ⊢
    nlinarith [sq_nonneg (w - 22 / 100)]
  · intro hcon
    have h := upper_bound (j := 1) (K := 3) (z := 34 / 100) (c := 12449 / 22500) (w := 3825 / 12449)
      le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcon
    norm_num at h

end OAMD.PolytopeLine
