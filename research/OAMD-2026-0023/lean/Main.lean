import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Complex Metric Set Filter Topology

/-!
# The Schwarzian norm of alpha-convex functions

arXiv:2606.21574v2 conjectures that for `α = 1/n` the largest Schwarzian norm in the class `M_α` is
`2 (3 - 1/n) (1 - 1/n)`.  We show that this fails for every `n ≥ 1`.

* `simple_mem`, `simple_schwarzian`, `simple_norm`: the function `z / √(1 - z²)` for `n = 2`.
* `exceeds`: for every `n ≥ 1` a function in the class exceeds the conjectured value.
* `conjecture_false`: the conjectured value is not the least upper bound.

General witness, with `n = m + 1`: `f = z q^(1/n) / D`, `D = 1 - 2 g z + z²`,
`q = n D^n ∫₀¹ t^(n-1) D(tz)^(-n) dt`.  Then `z f'/f = 1/q`, and the quantity in the definition
of the class equals `(1 - z²)/D`.
-/

namespace OAMD.SchwarzianNorm
noncomputable section

/-- `f` is analytic in the unit disc, normalised, `f(z) f'(z)/z ≠ 0`, and
`Re {(1-α) z f'/f + α (1 + z f''/f')} > 0`.  At `z = 0` the quantity in the source is the limit `1`,
so the last condition is only asked for `z ≠ 0`. -/
def IsAlphaConvex (α : ℝ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
  (∀ z ∈ ball (0:ℂ) 1, z ≠ 0 → f z ≠ 0) ∧ (∀ z ∈ ball (0:ℂ) 1, deriv f z ≠ 0) ∧
  ∀ z ∈ ball (0:ℂ) 1, z ≠ 0 →
    0 < ((1 - (α:ℂ)) * (z * deriv f z / f z)
      + (α:ℂ) * (1 + z * deriv (deriv f) z / deriv f z)).re

/-- The Schwarzian derivative `(f''/f')' - (f''/f')²/2`. -/
def schwarzian (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (fun w => deriv (deriv f) w / deriv f w) z - (1 / 2) * (deriv (deriv f) z / deriv f z) ^ 2

theorem ball_nhds {z : ℂ} (hz : ‖z‖ < 1) : ∀ᶠ w in 𝓝 z, ‖w‖ < 1 := by
  filter_upwards [isOpen_ball.mem_nhds (show z ∈ ball (0:ℂ) 1 by simpa using hz)] with w hw
  simpa using hw

/-! ### The case n = 2 by hand: `z / √(1 - z²)` -/

/-- `z / √(1 - z²)`, with the principal square root. -/
def simple (z : ℂ) : ℂ := z / (1 - z ^ 2) ^ (1 / 2 : ℂ)

theorem w_re_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < (1 - z ^ 2).re := by
  have h1 : ‖z ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg z]
  have h2 := (abs_le.mp (Complex.abs_re_le_norm (z ^ 2))).2
  rw [Complex.sub_re, Complex.one_re]; linarith

theorem w_ne {z : ℂ} (hz : ‖z‖ < 1) : (1 - z ^ 2) ≠ 0 := by
  intro h; have := w_re_pos hz; rw [h] at this; simp at this

theorem root_ne {z : ℂ} (hz : ‖z‖ < 1) : (1 - z ^ 2) ^ (1 / 2 : ℂ) ≠ 0 := by
  rw [Complex.cpow_ne_zero_iff]; exact Or.inl (w_ne hz)

theorem w_hasDerivAt (z : ℂ) : HasDerivAt (fun w : ℂ => 1 - w ^ 2) (-(2 * z)) z := by
  have h : HasDerivAt (fun w : ℂ => 1 - w ^ 2) (-(((2:ℕ):ℂ) * z ^ (2 - 1) * 1)) z :=
    ((hasDerivAt_id' z).pow 2).const_sub 1
  exact h.congr_deriv (by norm_num)

theorem root_hasDerivAt {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (fun w : ℂ => (1 - w ^ 2) ^ (1 / 2 : ℂ))
      (-(z * (1 - z ^ 2) ^ (1 / 2 : ℂ) / (1 - z ^ 2))) z := by
  have h := (w_hasDerivAt z).cpow_const (c := (1 / 2 : ℂ)) (Or.inl (w_re_pos hz))
  rw [Complex.cpow_sub _ _ (w_ne hz), Complex.cpow_one] at h
  exact h.congr_deriv (by ring)

theorem simple_hasDerivAt {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt simple (1 / ((1 - z ^ 2) * (1 - z ^ 2) ^ (1 / 2 : ℂ))) z := by
  have hW := w_ne hz
  have hP := root_ne hz
  have h : HasDerivAt simple _ z := (hasDerivAt_id' z).div (root_hasDerivAt hz) hP
  refine h.congr_deriv ?_
  generalize (1 - z ^ 2) ^ (1 / 2 : ℂ) = P at *
  rw [div_eq_div_iff (pow_ne_zero 2 hP) (mul_ne_zero hW hP)]
  field_simp
  ring

theorem simple_pre {z : ℂ} (hz : ‖z‖ < 1) :
    deriv (deriv simple) z / deriv simple z = 3 * z / (1 - z ^ 2) := by
  have hW := w_ne hz
  have hP := root_ne hz
  have he : deriv simple =ᶠ[𝓝 z] fun w => 1 / ((1 - w ^ 2) * (1 - w ^ 2) ^ (1 / 2 : ℂ)) := by
    filter_upwards [ball_nhds hz] with w hw using (simple_hasDerivAt hw).deriv
  have h2 := (hasDerivAt_const z (1:ℂ)).div ((w_hasDerivAt z).mul (root_hasDerivAt hz))
    (mul_ne_zero hW hP)
  have h3 : deriv (fun w : ℂ => 1 / ((1 - w ^ 2) * (1 - w ^ 2) ^ (1 / 2 : ℂ))) z = _ := h2.deriv
  rw [he.deriv_eq, h3, (simple_hasDerivAt hz).deriv]
  simp only [Pi.mul_apply]
  generalize (1 - z ^ 2) ^ (1 / 2 : ℂ) = P at *
  field_simp
  ring

/-- `z / √(1 - z²)` is `1/2`-convex. -/
theorem simple_mem : IsAlphaConvex (1 / 2) simple := by
  refine ⟨fun z hz => (simple_hasDerivAt (by simpa using hz)).differentiableAt.differentiableWithinAt,
    by simp [simple], ?_, ?_, ?_, ?_⟩
  · rw [(simple_hasDerivAt (z := 0) (by simp)).deriv]; simp
  · intro z hz h0
    exact div_ne_zero h0 (root_ne (by simpa using hz))
  · intro z hz
    have hz' : ‖z‖ < 1 := by simpa using hz
    rw [(simple_hasDerivAt hz').deriv]
    exact one_div_ne_zero (mul_ne_zero (w_ne hz') (root_ne hz'))
  · intro z hz h0
    have hz' : ‖z‖ < 1 := by simpa using hz
    have hW := w_ne hz'
    have hP := root_ne hz'
    have e1 : z * deriv simple z / simple z = 1 / (1 - z ^ 2) := by
      rw [(simple_hasDerivAt hz').deriv, simple]; field_simp
    have e2 : z * deriv (deriv simple) z / deriv simple z = z * (3 * z / (1 - z ^ 2)) := by
      rw [← simple_pre hz']; ring
    have e3 : (1 - ((1 / 2 : ℝ) : ℂ)) * (1 / (1 - z ^ 2))
        + ((1 / 2 : ℝ) : ℂ) * (1 + z * (3 * z / (1 - z ^ 2))) = (1 + z ^ 2) / (1 - z ^ 2) := by
      push_cast; field_simp; ring
    rw [e1, e2, e3]
    have hs : z.re ^ 2 + z.im ^ 2 < 1 := by
      have h := Complex.sq_norm z
      rw [Complex.normSq_apply] at h
      nlinarith [norm_nonneg z]
    have h1 : ((1 + z ^ 2) * (starRingEnd ℂ) (1 - z ^ 2)).re
        = (1 - (z.re ^ 2 + z.im ^ 2)) * (1 + (z.re ^ 2 + z.im ^ 2)) := by
      simp [pow_two]; ring
    have h2 : (1 + z ^ 2) / (1 - z ^ 2) = ((1 + z ^ 2) * (starRingEnd ℂ) (1 - z ^ 2)) *
        (((Complex.normSq (1 - z ^ 2))⁻¹ : ℝ) : ℂ) := by
      rw [div_eq_mul_inv, Complex.inv_def]; push_cast; ring
    rw [h2, Complex.re_mul_ofReal, h1]
    have := inv_pos.mpr (Complex.normSq_pos.mpr hW)
    have h4 : 0 < 1 - (z.re ^ 2 + z.im ^ 2) := by linarith
    positivity

theorem simple_schwarzian {z : ℂ} (hz : ‖z‖ < 1) :
    schwarzian simple z = (3 - 3 / 2 * z ^ 2) / (1 - z ^ 2) ^ 2 := by
  have hW := w_ne hz
  have he : (fun w => deriv (deriv simple) w / deriv simple w) =ᶠ[𝓝 z]
      fun w => 3 * w / (1 - w ^ 2) := by
    filter_upwards [ball_nhds hz] with w hw using simple_pre hw
  have h : HasDerivAt (fun w : ℂ => 3 * w / (1 - w ^ 2)) _ z :=
    ((hasDerivAt_id' z).const_mul 3).div (w_hasDerivAt z) hW
  unfold schwarzian
  rw [he.deriv_eq, h.deriv, simple_pre hz]
  field_simp
  ring

/-- The Schwarzian norm of `z / √(1 - z²)` is exactly `3`, attained at the origin.
The conjectured supremum over the whole class is `5/2`. -/
theorem simple_norm : IsGreatest
    {x : ℝ | ∃ z ∈ ball (0:ℂ) 1, x = ‖schwarzian simple z‖ * (1 - ‖z‖ ^ 2) ^ 2} 3 := by
  refine ⟨⟨0, by simp, by rw [simple_schwarzian (by simp)]; norm_num⟩, ?_⟩
  rintro x ⟨z, hz, rfl⟩
  have hz' : ‖z‖ < 1 := by simpa using hz
  rw [simple_schwarzian hz', norm_div, norm_pow]
  have hWp : 0 < ‖1 - z ^ 2‖ := norm_pos_iff.mpr (w_ne hz')
  have h1 : 1 - ‖z‖ ^ 2 ≤ ‖1 - z ^ 2‖ := by
    have := norm_sub_norm_le (1:ℂ) (z ^ 2)
    rwa [norm_one, norm_pow] at this
  have h2 : ‖3 - 3 / 2 * z ^ 2‖ ≤ 3 / 2 + 3 / 2 * ‖1 - z ^ 2‖ := by
    have e : 3 - 3 / 2 * z ^ 2 = 3 / 2 + 3 / 2 * (1 - z ^ 2) := by ring
    have n : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by norm_num
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, n]
  have h0 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h3 : 1 - ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  generalize ‖1 - z ^ 2‖ = W at *
  generalize 1 - ‖z‖ ^ 2 = e at *
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h4 : e ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h5 : W * e ^ 2 ≤ W ^ 2 := by nlinarith [mul_le_mul h1 h3 h0 hWp.le]
  nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg e)]

/-! ### The general case -/

/-- First-order boundary argument: `z q' = n (1 - J q)`, `Re J > 0`, `q 0 = 1` force `Re q > 0`. -/
theorem re_pos_of_ode (n : ℝ) (hn : 0 < n) (q J : ℂ → ℂ)
    (hq : DifferentiableOn ℂ q (ball 0 1)) (h0 : q 0 = 1)
    (hJ : ∀ z ∈ ball (0:ℂ) 1, 0 < (J z).re)
    (hode : ∀ z ∈ ball (0:ℂ) 1, z * deriv q z = n * (1 - J z * q z)) :
    ∀ z ∈ ball (0:ℂ) 1, 0 < (q z).re := by
  by_contra hcon
  push Not at hcon
  obtain ⟨z1, hz1, hz1q⟩ := hcon
  have hz1' : ‖z1‖ < 1 := by simpa using hz1
  have hsub : closedBall (0:ℂ) ‖z1‖ ⊆ ball 0 1 := closedBall_subset_ball hz1'
  have hcont : ContinuousOn (fun z => (q z).re) (closedBall (0:ℂ) ‖z1‖) :=
    Complex.continuous_re.comp_continuousOn (hq.continuousOn.mono hsub)
  have hK : IsCompact (closedBall (0:ℂ) ‖z1‖ ∩ (fun z => (q z).re) ⁻¹' Iic 0) :=
    (isCompact_closedBall (0:ℂ) ‖z1‖).of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic) inter_subset_left
  obtain ⟨z0, ⟨hz0b, hz0q⟩, hmin⟩ := hK.exists_isMinOn ⟨z1, by simp, hz1q⟩
    (continuous_norm.continuousOn (s := closedBall (0:ℂ) ‖z1‖ ∩ (fun z => (q z).re) ⁻¹' Iic 0))
  have hz0 : z0 ∈ ball (0:ℂ) 1 := hsub hz0b
  have hz0n : ‖z0‖ < 1 := by simpa using hz0
  have hz0q' : (q z0).re ≤ 0 := hz0q
  have hne : z0 ≠ 0 := by
    rintro rfl
    rw [h0] at hz0q'; norm_num at hz0q'
  have hpos : ∀ z : ℂ, ‖z‖ < ‖z0‖ → 0 < (q z).re := by
    intro z hz
    by_contra h
    have : ‖z0‖ ≤ ‖z‖ := hmin ⟨by
      simp only [mem_closedBall, dist_zero_right] at hz0b ⊢; linarith, not_lt.mp h⟩
    linarith
  have hd : HasDerivAt q (deriv q z0) z0 :=
    (hq.differentiableAt (isOpen_ball.mem_nhds hz0)).hasDerivAt
  -- nonneg on the closed ball
  have hnonneg : ∀ z : ℂ, ‖z‖ ≤ ‖z0‖ → 0 ≤ (q z).re := by
    intro z hz
    have hzb : z ∈ ball (0:ℂ) 1 := by simpa using lt_of_le_of_lt hz hz0n
    have hc : ContinuousAt (fun t : ℝ => (q ((t:ℂ) * z)).re) 1 := by
      have h1 : ContinuousAt q (((1:ℝ):ℂ) * z) := by
        simpa using (hq.differentiableAt (isOpen_ball.mem_nhds hzb)).continuousAt
      exact Complex.continuous_re.continuousAt.comp
        (ContinuousAt.comp (f := fun t : ℝ => (t:ℂ) * z) h1 (by fun_prop))
    have ht : Tendsto (fun t : ℝ => (q ((t:ℂ) * z)).re) (𝓝[<] 1) (𝓝 (q z).re) := by
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
      simpa using this
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht
    refine (hpos _ ?_).le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    have : 0 < ‖z0‖ := norm_pos_iff.mpr hne
    nlinarith [norm_nonneg z, ht.2, ht.1]
  have hq0 : (q z0).re = 0 := le_antisymm hz0q' (hnonneg z0 le_rfl)
  -- angular derivative
  have hang : (z0 * deriv q z0 * I).re = 0 := by
    have h1 : HasDerivAt (fun t : ℂ => q (z0 * exp (t * I))) (deriv q z0 * (z0 * I)) ((0:ℝ):ℂ) := by
      have h2 : HasDerivAt (fun t : ℂ => z0 * exp (t * I)) (z0 * I) ((0:ℝ):ℂ) := by
        have h3 := (((hasDerivAt_id ((0:ℝ):ℂ)).mul_const I).cexp).const_mul z0
        exact h3.congr_deriv (by simp)
      have h4 : HasDerivAt q (deriv q z0) (z0 * exp (((0:ℝ):ℂ) * I)) := by simpa using hd
      exact HasDerivAt.comp (h := fun t : ℂ => z0 * exp (t * I)) ((0:ℝ):ℂ) h4 h2
    have h5 := h1.real_of_complex
    have hm : IsLocalMin (fun t : ℝ => (q (z0 * exp ((t:ℂ) * I))).re) 0 := by
      refine Filter.Eventually.of_forall fun t => ?_
      have : (q (z0 * exp (((0:ℝ):ℂ) * I))).re = 0 := by simpa using hq0
      simp only [this]
      apply hnonneg
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have := hm.hasDerivAt_eq_zero h5
    rw [← this]; ring_nf
  -- radial derivative
  have hrad : (z0 * deriv q z0).re ≤ 0 := by
    have h1 : HasDerivAt (fun t : ℂ => q (z0 * t)) (deriv q z0 * z0) ((1:ℝ):ℂ) := by
      have h2 : HasDerivAt (fun t : ℂ => z0 * t) z0 ((1:ℝ):ℂ) := by
        simpa using (hasDerivAt_id ((1:ℝ):ℂ)).const_mul z0
      have h4 : HasDerivAt q (deriv q z0) (z0 * ((1:ℝ):ℂ)) := by simpa using hd
      exact HasDerivAt.comp (h := fun t : ℂ => z0 * t) ((1:ℝ):ℂ) h4 h2
    have h5 := h1.real_of_complex
    have h6 : Tendsto (slope (fun t : ℝ => (q (z0 * (t:ℂ))).re) 1) (𝓝[<] 1)
        (𝓝 (deriv q z0 * z0).re) :=
      h5.tendsto_slope.mono_left (nhdsWithin_mono _ (fun x hx => ne_of_lt hx))
    have h7 : (deriv q z0 * z0).re ≤ 0 := by
      refine le_of_tendsto h6 ?_
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht
      rw [slope_def_field]
      have h8 : (q (z0 * ((1:ℝ):ℂ))).re = 0 := by simpa using hq0
      rw [h8, sub_zero]
      refine div_nonpos_of_nonneg_of_nonpos (hnonneg _ ?_) (by linarith [ht.2])
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      nlinarith [norm_nonneg z0, ht.2]
    rwa [mul_comm] at h7
  have him : (z0 * deriv q z0).im = 0 := by
    have : (z0 * deriv q z0 * I).re = -(z0 * deriv q z0).im := by simp
    linarith
  have hJ0 := hJ z0 hz0
  have ho := hode z0 hz0
  have hre := congrArg Complex.re ho
  have him2 := congrArg Complex.im ho
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re (J z0), Complex.mul_im (J z0), hq0, him] at hre him2
  -- J.im * q.im ≤ -1 , J.re * q.im = 0
  have e2 : (J z0).re * (q z0).im = 0 := by
    have : n * ((J z0).re * (q z0).im) = 0 := by linear_combination him2
    exact (mul_eq_zero.mp this).resolve_left hn.ne'
  have e3 : (q z0).im = 0 := (mul_eq_zero.mp e2).resolve_left hJ0.ne'
  rw [e3] at hre
  have : (z0 * deriv q z0).re = n := by rw [hre]; ring
  linarith


def D (g : ℝ) (z : ℂ) : ℂ := 1 - 2 * (g:ℂ) * z + z ^ 2
def E (g : ℝ) (m : ℕ) (z : ℂ) : ℂ := (D g z ^ (m + 1))⁻¹
def E' (g : ℝ) (m : ℕ) (z : ℂ) : ℂ :=
  -(((m:ℂ) + 1) * D g z ^ m * (2 * z - 2 * (g:ℂ))) / (D g z ^ (m + 1)) ^ 2
def H (g : ℝ) (m : ℕ) (z : ℂ) : ℂ :=
  ∫ t in (0:ℝ)..1, ((m:ℂ) + 1) * (t:ℂ) ^ m * E g m ((t:ℂ) * z)
def q (g : ℝ) (m : ℕ) (z : ℂ) : ℂ := H g m z * D g z ^ (m + 1)
def J (g : ℝ) (z : ℂ) : ℂ := (1 - z ^ 2) / D g z

theorem core_pos {g : ℝ} (hg : |g| ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) :
    0 < ((1 - z ^ 2) * (starRingEnd ℂ) (D g z)).re := by
  have hs : z.re ^ 2 + z.im ^ 2 < 1 := by
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg z]
  have h1 : ((1 - z ^ 2) * (starRingEnd ℂ) (D g z)).re
      = (1 - (z.re ^ 2 + z.im ^ 2)) * (1 + (z.re ^ 2 + z.im ^ 2) - 2 * g * z.re) := by
    simp [D, pow_two]; ring
  rw [h1]
  obtain ⟨ha, hb⟩ := abs_le.mp hg
  refine mul_pos (by linarith) ?_
  have hx : z.re ^ 2 < 1 := by nlinarith [sq_nonneg z.im]
  have hx1 : z.re < 1 := by nlinarith
  have hx2 : -1 < z.re := by nlinarith
  rcases le_total 0 z.re with h | h
  · nlinarith [mul_nonneg h (sub_nonneg.mpr hb), sq_nonneg z.im, mul_pos (sub_pos.mpr hx1) (sub_pos.mpr hx1)]
  · nlinarith [mul_nonneg (neg_nonneg.mpr h) (by linarith : 0 ≤ g + 1), sq_nonneg z.im,
      mul_pos (by linarith : 0 < z.re + 1) (by linarith : 0 < z.re + 1)]

theorem D_ne {g : ℝ} (hg : |g| ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) : D g z ≠ 0 := by
  intro h
  have := core_pos hg hz
  rw [h] at this; simp at this

theorem J_re_pos {g : ℝ} (hg : |g| ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) : 0 < (J g z).re := by
  have h := core_pos hg hz
  have hn : 0 < Complex.normSq (D g z) := Complex.normSq_pos.mpr (D_ne hg hz)
  have : J g z = ((1 - z ^ 2) * (starRingEnd ℂ) (D g z)) * (((Complex.normSq (D g z))⁻¹ : ℝ) : ℂ) := by
    rw [J, div_eq_mul_inv, Complex.inv_def]; push_cast; ring
  rw [this, Complex.re_mul_ofReal]
  exact mul_pos h (inv_pos.mpr hn)

theorem D_hasDerivAt (g : ℝ) (z : ℂ) : HasDerivAt (D g) (2 * z - 2 * (g:ℂ)) z := by
  have h : HasDerivAt (fun w : ℂ => 1 - 2 * (g:ℂ) * w + w ^ 2)
      (-(2 * (g:ℂ) * 1) + ((2:ℕ):ℂ) * z ^ (2 - 1) * 1) z :=
    (((hasDerivAt_id' z).const_mul (2 * (g:ℂ))).const_sub 1).add ((hasDerivAt_id' z).pow 2)
  exact h.congr_deriv (by norm_num; ring)

theorem E_hasDerivAt {g : ℝ} (hg : |g| ≤ 1) (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (E g m) (E' g m z) z := by
  have h : HasDerivAt (E g m) (-(((m + 1 : ℕ) : ℂ) * D g z ^ (m + 1 - 1) * (2 * z - 2 * (g:ℂ))) /
      (D g z ^ (m + 1)) ^ 2) z :=
    ((D_hasDerivAt g z).pow (m + 1)).inv (pow_ne_zero _ (D_ne hg hz))
  exact h.congr_deriv (by simp only [E', Nat.add_sub_cancel]; push_cast; ring)

theorem D_cont (g : ℝ) : Continuous (D g) := by unfold D; fun_prop

theorem E_cont {g : ℝ} (hg : |g| ≤ 1) (m : ℕ) : ContinuousOn (E g m) (ball 0 1) := by
  intro z hz
  exact (E_hasDerivAt hg m (by simpa using hz)).continuousAt.continuousWithinAt

theorem E'_cont {g : ℝ} (hg : |g| ≤ 1) (m : ℕ) : ContinuousOn (E' g m) (ball 0 1) := by
  have hD : ContinuousOn (fun z => D g z) (ball 0 1) := (D_cont g).continuousOn
  have hl : ContinuousOn (fun z : ℂ => 2 * z - 2 * (g:ℂ)) (ball 0 1) := by fun_prop
  exact ((((continuousOn_const (c := (m:ℂ) + 1)).mul (hD.pow m)).mul hl).neg).div
    ((hD.pow (m + 1)).pow 2)
    fun z hz => pow_ne_zero _ (pow_ne_zero _ (D_ne hg (by simpa using hz)))

theorem scale_mem {z : ℂ} {t ρ : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : ‖z‖ ≤ ρ) : ‖(t:ℂ) * z‖ ≤ ρ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
  nlinarith [norm_nonneg z, ht.1, ht.2]

theorem comp_cont {F : ℂ → ℂ} (hF : ContinuousOn F (ball 0 1)) {w : ℂ} (hw : ‖w‖ < 1) :
    ContinuousOn (fun t : ℝ => F ((t:ℂ) * w)) (Icc 0 1) := by
  have h1 : ContinuousOn (fun t : ℝ => (t:ℂ) * w) (Icc 0 1) := by fun_prop
  refine ContinuousOn.comp (g := F) (f := fun t : ℝ => (t:ℂ) * w) hF h1 fun t ht => ?_
  simpa using lt_of_le_of_lt (scale_mem ht le_rfl) hw

theorem mono_cont (m : ℕ) : ContinuousOn (fun t : ℝ => ((m:ℂ) + 1) * (t:ℂ) ^ m) (Icc 0 1) := by
  fun_prop

theorem H_hasDerivAt {g : ℝ} (hg : |g| ≤ 1) (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    IntervalIntegrable (fun t : ℝ => ((m:ℂ) + 1) * (t:ℂ) ^ m * (E' g m ((t:ℂ) * z) * (t:ℂ)))
      MeasureTheory.volume 0 1 ∧
    HasDerivAt (H g m) (∫ t in (0:ℝ)..1, ((m:ℂ) + 1) * (t:ℂ) ^ m * (E' g m ((t:ℂ) * z) * (t:ℂ))) z := by
  obtain ⟨ρ, h1, h2⟩ := exists_between hz
  have hcF : ∀ w : ℂ, ‖w‖ < 1 → ContinuousOn
      (fun t : ℝ => ((m:ℂ) + 1) * (t:ℂ) ^ m * E g m ((t:ℂ) * w)) (uIcc 0 1) := by
    intro w hw
    rw [uIcc_of_le zero_le_one]
    exact (mono_cont m).mul (comp_cont (E_cont hg m) hw)
  have hcF' : ContinuousOn
      (fun t : ℝ => ((m:ℂ) + 1) * (t:ℂ) ^ m * (E' g m ((t:ℂ) * z) * (t:ℂ))) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (mono_cont m).mul ((comp_cont (E'_cont hg m) hz).mul Complex.continuous_ofReal.continuousOn)
  have hsub : closedBall (0:ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball h2
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℂ) ρ).exists_bound_of_continuousOn
    ((E'_cont hg m).mono hsub)
  refine intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (w : ℂ) (t : ℝ) => ((m:ℂ) + 1) * (t:ℂ) ^ m * E g m ((t:ℂ) * w))
    (F' := fun (w : ℂ) (t : ℝ) => ((m:ℂ) + 1) * (t:ℂ) ^ m * (E' g m ((t:ℂ) * w) * (t:ℂ)))
    (s := ball 0 ρ) (bound := fun _ => ((m:ℝ) + 1) * C)
    (isOpen_ball.mem_nhds (by simpa using h1)) ?_ ((hcF z hz).intervalIntegrable) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [isOpen_ball.mem_nhds (show z ∈ ball (0:ℂ) 1 by simpa using hz)] with w hw
    exact ((hcF w (by simpa using hw)).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · exact (hcF'.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · refine Filter.Eventually.of_forall fun t ht w hw => ?_
    rw [uIoc_of_le zero_le_one] at ht
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hb := hC ((t:ℂ) * w) (by
      simpa using scale_mem ht' (show ‖w‖ ≤ ρ by simpa using (mem_ball.mp hw).le))
    have hm : ‖((m:ℂ) + 1)‖ = (m:ℝ) + 1 := by
      have : ((m:ℂ) + 1) = (((m:ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, hm, Complex.norm_real, Real.norm_of_nonneg ht'.1]
    have hp : t ^ m ≤ 1 := pow_le_one₀ ht'.1 ht'.2
    have hC0 : 0 ≤ C := (norm_nonneg _).trans hb
    have e1 : ‖E' g m ((t:ℂ) * w)‖ * t ≤ C := by nlinarith [norm_nonneg (E' g m ((t:ℂ) * w)), ht'.1, ht'.2]
    have e2 : 0 ≤ ‖E' g m ((t:ℂ) * w)‖ * t := mul_nonneg (norm_nonneg _) ht'.1
    calc ((m:ℝ) + 1) * t ^ m * (‖E' g m ((t:ℂ) * w)‖ * t)
        ≤ ((m:ℝ) + 1) * 1 * C := by gcongr
      _ = _ := by ring
  · refine Filter.Eventually.of_forall fun t ht w hw => ?_
    rw [uIoc_of_le zero_le_one] at ht
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hw1 : ‖(t:ℂ) * w‖ < 1 :=
      lt_of_le_of_lt (scale_mem ht' (show ‖w‖ ≤ ρ by simpa using (mem_ball.mp hw).le)) h2
    have hl : HasDerivAt (fun w : ℂ => (t:ℂ) * w) (t:ℂ) w := by
      simpa using (hasDerivAt_id w).const_mul (t:ℂ)
    exact ((E_hasDerivAt hg m hw1).comp w hl).const_mul _

theorem H_ode {g : ℝ} (hg : |g| ≤ 1) (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    z * deriv (H g m) z + ((m:ℂ) + 1) * H g m z = ((m:ℂ) + 1) * E g m z := by
  obtain ⟨hi, hd⟩ := H_hasDerivAt hg m hz
  rw [hd.deriv]
  have hcF : ContinuousOn
      (fun t : ℝ => ((m:ℂ) + 1) * (t:ℂ) ^ m * E g m ((t:ℂ) * z)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (mono_cont m).mul (comp_cont (E_cont hg m) hz)
  have hi2 := hcF.intervalIntegrable (μ := MeasureTheory.volume)
  unfold H
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hi.const_mul _) (hi2.const_mul _)]
  have key : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt
      (fun t : ℝ => ((m:ℂ) + 1) * ((t:ℂ) ^ (m + 1) * E g m ((t:ℂ) * z)))
      (z * (((m:ℂ) + 1) * (t:ℂ) ^ m * (E' g m ((t:ℂ) * z) * (t:ℂ)))
        + ((m:ℂ) + 1) * (((m:ℂ) + 1) * (t:ℂ) ^ m * E g m ((t:ℂ) * z))) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hw1 : ‖(t:ℂ) * z‖ < 1 := lt_of_le_of_lt (scale_mem ht le_rfl) hz
    have hl : HasDerivAt (fun s : ℂ => s * z) z (t:ℂ) := by
      simpa using (hasDerivAt_id (t:ℂ)).mul_const z
    have h0 : HasDerivAt (fun s : ℂ => E g m (s * z)) (E' g m ((t:ℂ) * z) * z) (t:ℂ) :=
      HasDerivAt.comp (h := fun s : ℂ => s * z) (t:ℂ) (E_hasDerivAt hg m hw1) hl
    have h1 : HasDerivAt (fun s : ℂ => ((m:ℂ) + 1) * (s ^ (m + 1) * E g m (s * z)))
        (((m:ℂ) + 1) * ((((m + 1 : ℕ) : ℂ) * (t:ℂ) ^ (m + 1 - 1) * 1) * E g m ((t:ℂ) * z)
          + (t:ℂ) ^ (m + 1) * (E' g m ((t:ℂ) * z) * z))) (t:ℂ) :=
      (((hasDerivAt_id' (t:ℂ)).pow (m + 1)).mul h0).const_mul ((m:ℂ) + 1)
    exact h1.comp_ofReal.congr_deriv (by simp only [Nat.add_sub_cancel]; push_cast; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt key ((hi.const_mul _).add (hi2.const_mul _))]
  simp

theorem H_zero (g : ℝ) (m : ℕ) : H g m 0 = 1 := by
  have key : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t : ℝ => (t:ℂ) ^ (m + 1))
      (((m:ℂ) + 1) * (t:ℂ) ^ m * E g m ((t:ℂ) * 0)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℂ => s ^ (m + 1)) (((m + 1 : ℕ) : ℂ) * (t:ℂ) ^ (m + 1 - 1) * 1)
        (t:ℂ) := (hasDerivAt_id' (t:ℂ)).pow (m + 1)
    exact h1.comp_ofReal.congr_deriv (by simp [E, D])
  have hc : Continuous fun t : ℝ => ((m:ℂ) + 1) * (t:ℂ) ^ m * E g m ((t:ℂ) * 0) := by
    simp only [mul_zero]; fun_prop
  unfold H
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt key (hc.intervalIntegrable 0 1)]
  simp

def a (m : ℕ) : ℂ := 1 / ((m:ℂ) + 1)
def f (g : ℝ) (m : ℕ) (z : ℂ) : ℂ := z * q g m z ^ a m / D g z
def f1 (g : ℝ) (m : ℕ) (z : ℂ) : ℂ := q g m z ^ a m / (q g m z * D g z)

theorem m1_ne (m : ℕ) : (m:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m

theorem a_mul (m : ℕ) : a m * ((m:ℂ) + 1) = 1 := by
  unfold a; field_simp [m1_ne m]

theorem D_eq (g : ℝ) (z : ℂ) : D g z = 1 - 2 * (g:ℂ) * z + z ^ 2 := rfl

theorem q_diffAt {g : ℝ} (hg : |g| ≤ 1) (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (q g m) z :=
  (H_hasDerivAt hg m hz).2.differentiableAt.mul ((D_hasDerivAt g z).differentiableAt.pow _)

theorem q_ode {g : ℝ} (hg : |g| ≤ 1) (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    z * deriv (q g m) z = ((m:ℂ) + 1) * (1 - J g z * q g m z) := by
  have h1 : HasDerivAt (q g m) (deriv (H g m) z * D g z ^ (m + 1)
      + H g m z * (((m:ℂ) + 1) * D g z ^ m * (2 * z - 2 * (g:ℂ)))) z := by
    have := (H_hasDerivAt hg m hz).2.differentiableAt.hasDerivAt.mul ((D_hasDerivAt g z).pow (m + 1))
    exact this.congr_deriv (by simp only [Nat.add_sub_cancel, Pi.pow_apply]; push_cast; ring)
  have hD := D_ne hg hz
  have ho := H_ode hg m hz
  have hE : E g m z * D g z ^ (m + 1) = 1 := inv_mul_cancel₀ (pow_ne_zero _ hD)
  have hJ : J g z * D g z = 1 - z ^ 2 := div_mul_cancel₀ _ hD
  rw [h1.deriv, q]
  linear_combination D g z ^ (m + 1) * ho + ((m:ℂ) + 1) * hE
    + ((m:ℂ) + 1) * H g m z * D g z ^ m * hJ - ((m:ℂ) + 1) * H g m z * D g z ^ m * D_eq g z

theorem q_re_pos {g : ℝ} (hg : |g| ≤ 1) (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) : 0 < (q g m z).re := by
  refine re_pos_of_ode ((m:ℝ) + 1) (by positivity) (q g m) (J g)
    (fun w hw => (q_diffAt hg m (by simpa using hw)).differentiableWithinAt) ?_
    (fun w hw => J_re_pos hg (by simpa using hw)) (fun w hw => ?_) z (by simpa using hz)
  · simp [q, H_zero, D]
  · rw [q_ode hg m (by simpa using hw)]; push_cast; ring

theorem q_ne {g : ℝ} (hg : |g| ≤ 1) (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) : q g m z ≠ 0 := by
  intro h
  have := q_re_pos hg m hz
  rw [h] at this; simp at this

theorem qa_ne {g : ℝ} (hg : |g| ≤ 1) (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) : q g m z ^ a m ≠ 0 := by
  rw [Complex.cpow_ne_zero_iff]; exact Or.inl (q_ne hg m hz)

theorem qa_hasDerivAt {g : ℝ} (hg : |g| ≤ 1) (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (fun w => q g m w ^ a m)
      (a m * (q g m z ^ a m / q g m z) * deriv (q g m) z) z := by
  have h := (q_diffAt hg m hz).hasDerivAt.cpow_const (c := a m) (Or.inl (q_re_pos hg m hz))
  rwa [Complex.cpow_sub _ _ (q_ne hg m hz), Complex.cpow_one] at h

theorem f_hasDerivAt {g : ℝ} (hg : |g| ≤ 1) (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (f g m) (f1 g m z) z := by
  have hD := D_ne hg hz
  have hQ := q_ne hg m hz
  have h := ((hasDerivAt_id z).mul (qa_hasDerivAt hg m hz)).div (D_hasDerivAt g z) hD
  refine h.congr_deriv ?_
  have ho := q_ode hg m hz
  have hJ : J g z * D g z = 1 - z ^ 2 := div_mul_cancel₀ _ hD
  have ha := a_mul m
  have hR : q g m z ^ a m = (q g m z ^ a m / q g m z) * q g m z := (div_mul_cancel₀ _ hQ).symm
  simp only [f1, id, Pi.mul_apply]
  generalize q g m z ^ a m / q g m z = R at *
  rw [hR]
  generalize deriv (q g m) z = Q' at *
  generalize q g m z = Q at *
  have hDe := D_eq g z
  generalize D g z = d at *
  have h1 : a m * (z * Q' * d) = d - (1 - z ^ 2) * Q := by
    linear_combination a m * d * ho + (d - J g z * d * Q) * ha - Q * hJ
  rw [div_eq_div_iff (pow_ne_zero 2 hD) (mul_ne_zero hQ hD)]
  linear_combination Q * d * R * h1 + Q * d * R * Q * hDe

theorem f1_hasDerivAt {g : ℝ} (hg : |g| ≤ 1) (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (f1 g m) (f1 g m z *
      ((a m - 1) * deriv (q g m) z / q g m z - (2 * z - 2 * (g:ℂ)) / D g z)) z := by
  have hD := D_ne hg hz
  have hQ := q_ne hg m hz
  have h := (qa_hasDerivAt hg m hz).div
    ((q_diffAt hg m hz).hasDerivAt.mul (D_hasDerivAt g z)) (mul_ne_zero hQ hD)
  refine h.congr_deriv ?_
  simp only [f1, Pi.mul_apply]
  field_simp
  ring

theorem f1_ne {g : ℝ} (hg : |g| ≤ 1) (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) : f1 g m z ≠ 0 :=
  div_ne_zero (qa_ne hg m hz) (mul_ne_zero (q_ne hg m hz) (D_ne hg hz))

theorem deriv_f {g : ℝ} (hg : |g| ≤ 1) (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    deriv (f g m) z = f1 g m z := (f_hasDerivAt hg m hz).deriv

theorem pre_f {g : ℝ} (hg : |g| ≤ 1) (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    deriv (deriv (f g m)) z / deriv (f g m) z =
      (a m - 1) * deriv (q g m) z / q g m z - (2 * z - 2 * (g:ℂ)) / D g z := by
  have he : deriv (f g m) =ᶠ[𝓝 z] f1 g m := by
    filter_upwards [ball_nhds hz] with w hw using deriv_f hg m hw
  rw [he.deriv_eq, (f1_hasDerivAt hg m hz).deriv, deriv_f hg m hz,
    mul_div_cancel_left₀ _ (f1_ne hg m hz)]

theorem f_mem {g : ℝ} (hg : |g| ≤ 1) (m : ℕ) : IsAlphaConvex (1 / ((m:ℝ) + 1)) (f g m) := by
  refine ⟨fun z hz => (f_hasDerivAt hg m (by simpa using hz)).differentiableAt.differentiableWithinAt,
    by simp [f], ?_, ?_, ?_, ?_⟩
  · rw [deriv_f hg m (by simp)]
    simp [f1, q, H_zero, D]
  · intro z hz h0
    have hz' : ‖z‖ < 1 := by simpa using hz
    exact div_ne_zero (mul_ne_zero h0 (qa_ne hg m hz')) (D_ne hg hz')
  · intro z hz
    have hz' : ‖z‖ < 1 := by simpa using hz
    rw [deriv_f hg m hz']; exact f1_ne hg m hz'
  · intro z hz h0
    have hz' : ‖z‖ < 1 := by simpa using hz
    have hD := D_ne hg hz'
    have hQ := q_ne hg m hz'
    have hP := qa_ne hg m hz'
    have e1 : z * deriv (f g m) z / f g m z = (q g m z)⁻¹ := by
      rw [deriv_f hg m hz', f1, f]; field_simp
    have e2 : z * deriv (deriv (f g m)) z / deriv (f g m) z =
        z * ((a m - 1) * deriv (q g m) z / q g m z - (2 * z - 2 * (g:ℂ)) / D g z) := by
      rw [← pre_f hg m hz']; ring
    have e3 : (((1 / ((m:ℝ) + 1) : ℝ)) : ℂ) = a m := by unfold a; push_cast; ring
    have ho := q_ode hg m hz'
    have ha := a_mul m
    have hJ : J g z * D g z = 1 - z ^ 2 := div_mul_cancel₀ _ hD
    have e4 : (1 - a m) * (q g m z)⁻¹ + a m * (1 + z *
        ((a m - 1) * deriv (q g m) z / q g m z - (2 * z - 2 * (g:ℂ)) / D g z)) = J g z := by
      have h5 : z * (2 * z - 2 * (g:ℂ)) / D g z = 1 - J g z := by
        rw [div_eq_iff hD]; linear_combination hJ - D_eq g z
      have h6 : z * deriv (q g m) z / q g m z = ((m:ℂ) + 1) * ((q g m z)⁻¹ - J g z) := by
        rw [ho]; field_simp
      linear_combination a m * (a m - 1) * h6 - a m * h5
        + (a m - 1) * ((q g m z)⁻¹ - J g z) * ha
    rw [e1, e2, e3, e4]
    exact J_re_pos hg hz'

theorem J_hasDerivAt {g : ℝ} (hg : |g| ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (J g) ((-(2 * z) * D g z - (1 - z ^ 2) * (2 * z - 2 * (g:ℂ))) / D g z ^ 2) z := by
  have h := ((((hasDerivAt_id z).pow 2).const_sub 1).div (D_hasDerivAt g z) (D_ne hg hz))
  refine h.congr_deriv ?_
  simp

theorem S_formula {g : ℝ} (hg : |g| ≤ 1) (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) (h0 : z ≠ 0) :
    2 * z ^ 2 * schwarzian (f g m) z = 1 + 2 * ((m:ℂ) + 1) *
      (2 * (g:ℂ) * (z / D g z) - 4 * (1 - (g:ℂ) ^ 2) * (z / D g z) ^ 2)
      - ((m:ℂ) + 1) ^ 2 * J g z ^ 2 + (((m:ℂ) + 1) ^ 2 - 1) * (q g m z)⁻¹ ^ 2 := by
  have hD := D_ne hg hz
  have hQ := q_ne hg m hz
  have hpre : ∀ w : ℂ, ‖w‖ < 1 → w ≠ 0 → deriv (deriv (f g m)) w / deriv (f g m) w =
      -(m:ℂ) * ((q g m w)⁻¹ - J g w) / w - (2 * w - 2 * (g:ℂ)) / D g w := by
    intro w hw hw0
    rw [pre_f hg m hw]
    have hQw := q_ne hg m hw
    have ho := q_ode hg m hw
    have ha := a_mul m
    have h6 : deriv (q g m) w / q g m w = ((m:ℂ) + 1) * ((q g m w)⁻¹ - J g w) / w := by
      rw [div_eq_div_iff hQw hw0, mul_comm _ w, ho]; field_simp
    rw [mul_div_assoc, h6]
    linear_combination ((q g m w)⁻¹ - J g w) / w * ha
  have he : (fun w => deriv (deriv (f g m)) w / deriv (f g m) w) =ᶠ[𝓝 z]
      fun w => -(m:ℂ) * ((q g m w)⁻¹ - J g w) / w - (2 * w - 2 * (g:ℂ)) / D g w := by
    filter_upwards [ball_nhds hz, isOpen_ne.mem_nhds h0] with w hw hw0 using hpre w hw hw0
  have hd1 := (((((q_diffAt hg m hz).hasDerivAt.inv hQ).sub (J_hasDerivAt hg hz)).const_mul
    (-(m:ℂ))).div (hasDerivAt_id z) h0)
  have hd2 := ((((hasDerivAt_id z).const_mul 2).sub_const (2 * (g:ℂ))).div (D_hasDerivAt g z) hD)
  have hd := (hd1.sub hd2).deriv
  unfold schwarzian
  rw [he.deriv_eq, hpre z hz h0]
  have hd' : deriv (fun w => -(m:ℂ) * ((q g m w)⁻¹ - J g w) / w - (2 * w - 2 * (g:ℂ)) / D g w) z
    = _ := hd
  rw [hd']
  have ho := q_ode hg m hz
  have hQ' : deriv (q g m) z = ((m:ℂ) + 1) * (1 - J g z * q g m z) / z := by
    rw [eq_div_iff h0, mul_comm]; exact ho
  simp only [Pi.sub_apply, Pi.inv_apply, id]
  rw [hQ']
  generalize q g m z = Q at *
  have hDe := D_eq g z
  unfold J
  generalize D g z = d at *
  have hge : 2 * (g:ℂ) = (1 + z ^ 2 - d) / z := by
    rw [eq_div_iff h0]; linear_combination hDe
  have hge2 : (g:ℂ) = (1 + z ^ 2 - d) / (2 * z) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero h0)]; linear_combination hDe
  rw [hge2]
  field_simp
  ring

def d (g s : ℝ) : ℝ := 1 - 2 * g * s + s ^ 2
def Hr (g : ℝ) (m : ℕ) (r : ℝ) : ℝ := ∫ t in (0:ℝ)..1, ((m:ℝ) + 1) * t ^ m * (d g (t * r) ^ (m + 1))⁻¹
def rho (g : ℝ) (m : ℕ) (r : ℝ) : ℝ := Hr g m r * d g r ^ (m + 1)
def u (g s : ℝ) : ℝ := s / d g s
def j (g s : ℝ) : ℝ := (1 - s ^ 2) / d g s
def kap (g : ℝ) (m : ℕ) : ℝ := 2 * ((m:ℝ) + 1) * (1 - g ^ 2) / (2 * (m:ℝ) + 3)
def b (g : ℝ) (m : ℕ) (s : ℝ) : ℝ := (j g s - 1) * (u g s ^ m * (1 + kap g m * u g s))

theorem D_ofReal (g s : ℝ) : D g (s:ℂ) = ((d g s : ℝ) : ℂ) := by simp [D, d]

theorem q_ofReal (g : ℝ) (m : ℕ) (r : ℝ) : q g m (r:ℂ) = ((rho g m r : ℝ) : ℂ) := by
  have h : H g m (r:ℂ) = ((Hr g m r : ℝ) : ℂ) := by
    unfold H Hr
    rw [← intervalIntegral.integral_ofReal]
    congr 1; ext t
    have := D_ofReal g (t * r)
    push_cast at this
    simp only [E, this]; push_cast; rfl
  simp only [q, rho, h, D_ofReal]; push_cast; rfl

theorem d_pos {g s : ℝ} (hg : g ≤ 1) (h0 : 0 ≤ s) (h1 : s < 1) : 0 < d g s := by
  unfold d; nlinarith [mul_nonneg h0 (sub_nonneg.mpr hg), mul_pos (sub_pos.mpr h1) (sub_pos.mpr h1)]

theorem d_hasDerivAt (g s : ℝ) : HasDerivAt (d g) (2 * s - 2 * g) s := by
  have h : HasDerivAt (fun w : ℝ => 1 - 2 * g * w + w ^ 2)
      (-(2 * g * 1) + ((2:ℕ):ℝ) * s ^ (2 - 1) * 1) s :=
    (((hasDerivAt_id' s).const_mul (2 * g)).const_sub 1).add ((hasDerivAt_id' s).pow 2)
  exact h.congr_deriv (by norm_num; ring)

theorem u_hasDerivAt {g s : ℝ} (h : d g s ≠ 0) : HasDerivAt (u g) ((1 - s ^ 2) / d g s ^ 2) s := by
  have h1 : HasDerivAt (u g) ((1 * d g s - s * (2 * s - 2 * g)) / d g s ^ 2) s :=
    (hasDerivAt_id' s).div (d_hasDerivAt g s) h
  exact h1.congr_deriv (by congr 1; unfold d; ring)

theorem j_hasDerivAt {g s : ℝ} (h : d g s ≠ 0) :
    HasDerivAt (j g) ((-(2 * s) * d g s - (1 - s ^ 2) * (2 * s - 2 * g)) / d g s ^ 2) s := by
  have h1 : HasDerivAt (j g) ((-(((2:ℕ):ℝ) * s ^ (2 - 1) * 1) * d g s
      - (1 - s ^ 2) * (2 * s - 2 * g)) / d g s ^ 2) s :=
    (((hasDerivAt_id' s).pow 2).const_sub 1).div (d_hasDerivAt g s) h
  exact h1.congr_deriv (by norm_num)

theorem b_deriv {g s : ℝ} (m : ℕ) (hg : g ≤ 1) (h0 : 0 < s) (h1 : s < 1) (hsg : s ≤ g) :
    ∃ b' : ℝ, HasDerivAt (b g m) b' s ∧ s * b' ≤ 2 * (2 * (m:ℝ) + 1) * u g s ^ (m + 1) := by
  have hd := d_pos hg h0.le h1
  have hu := u_hasDerivAt hd.ne'
  have hj := j_hasDerivAt hd.ne'
  refine ⟨_, (hj.sub_const 1).mul ((hu.pow m).mul ((hu.const_mul (kap g m)).const_add 1)), ?_⟩
  have e1 : s * ((1 - s ^ 2) / d g s ^ 2) = j g s * u g s := by unfold j u; field_simp
  have e2 : s * ((-(2 * s) * d g s - (1 - s ^ 2) * (2 * s - 2 * g)) / d g s ^ 2)
      = 2 * g * u g s - 4 * (1 - g ^ 2) * u g s ^ 2 := by
    unfold u; field_simp; unfold d; ring
  have e3 : j g s ^ 2 = 1 + 4 * g * u g s - 4 * (1 - g ^ 2) * u g s ^ 2 := by
    unfold j u; field_simp; unfold d; ring
  have hj1 : 1 ≤ j g s := by
    unfold j; rw [le_div_iff₀ hd]; unfold d; nlinarith
  have hu0 : 0 ≤ u g s := (div_pos h0 hd).le
  have hs0 : 0 ≤ 1 - g ^ 2 := by nlinarith
  have hk : kap g m * (2 * (m:ℝ) + 3) = 2 * ((m:ℝ) + 1) * (1 - g ^ 2) :=
    div_mul_cancel₀ _ (by positivity)
  have hk0 : 0 ≤ kap g m := div_nonneg (by positivity) (by positivity)
  have e4 : s * ((m:ℝ) * u g s ^ (m - 1) * ((1 - s ^ 2) / d g s ^ 2)) = (m:ℝ) * j g s * u g s ^ m := by
    rcases m with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]
      linear_combination ((k + 1 : ℕ) : ℝ) * u g s ^ k * e1
  simp only [Pi.pow_apply]
  generalize (1 - s ^ 2) / d g s ^ 2 = U' at *
  generalize (-(2 * s) * d g s - (1 - s ^ 2) * (2 * s - 2 * g)) / d g s ^ 2 = J' at *
  generalize u g s = U at *
  generalize j g s = JJ at *
  generalize kap g m = K at *
  have key : s * (J' * (U ^ m * (1 + K * U)) + (JJ - 1) * ((m:ℝ) * U ^ (m - 1) * U' * (1 + K * U)
      + U ^ m * (K * U'))) = U ^ m * ((2 * g * U - 4 * (1 - g ^ 2) * U ^ 2) * (1 + K * U)
      + (JJ ^ 2 - JJ) * ((m:ℝ) + ((m:ℝ) + 1) * (K * U))) := by
    linear_combination U ^ m * (1 + K * U) * e2 + (JJ - 1) * (1 + K * U) * e4
      + (JJ - 1) * U ^ m * K * e1
  rw [key]
  have hKU : 0 ≤ K * U := mul_nonneg hk0 hu0
  have f1 : (JJ ^ 2 - JJ) * ((m:ℝ) + ((m:ℝ) + 1) * (K * U))
      ≤ (4 * g * U - 4 * (1 - g ^ 2) * U ^ 2) * ((m:ℝ) + ((m:ℝ) + 1) * (K * U)) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  have f2 : (2 * g * U - 4 * (1 - g ^ 2) * U ^ 2) * (1 + K * U)
      + (4 * g * U - 4 * (1 - g ^ 2) * U ^ 2) * ((m:ℝ) + ((m:ℝ) + 1) * (K * U))
      = 2 * (2 * (m:ℝ) + 1) * U - 2 * (2 * (m:ℝ) + 1) * U * (1 - g)
        - 4 * ((m:ℝ) + 1) * (1 - g ^ 2) * U ^ 2 * (1 - g)
        - (4 * (m:ℝ) + 8) * (1 - g ^ 2) * U ^ 2 * (K * U) := by
    linear_combination 2 * g * U ^ 2 * hk
  have f3 : 0 ≤ 2 * (2 * (m:ℝ) + 1) * U * (1 - g) := by
    have := sub_nonneg.mpr hg; positivity
  have f4 : 0 ≤ 4 * ((m:ℝ) + 1) * (1 - g ^ 2) * U ^ 2 * (1 - g) := by
    have := sub_nonneg.mpr hg; positivity
  have f5 : 0 ≤ (4 * (m:ℝ) + 8) * (1 - g ^ 2) * U ^ 2 * (K * U) := by positivity
  calc _ ≤ U ^ m * (2 * (2 * (m:ℝ) + 1) * U) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hu0 m); linarith
    _ = _ := by ring

theorem b_zero (g : ℝ) (m : ℕ) : b g m 0 = 0 := by simp [b, j, d]

theorem rho_bound {g r : ℝ} (m : ℕ) (hg : g ≤ 1) (h0 : 0 < r) (h1 : r < 1) (hrg : r ≤ g) :
    ((m:ℝ) + 1) / (2 * (2 * (m:ℝ) + 1)) * ((j g r - 1) * (1 + kap g m * u g r)) ≤ u g r * rho g m r := by
  set C : ℝ := ((m:ℝ) + 1) / (2 * (2 * (m:ℝ) + 1)) with hC
  have hCpos : 0 < C := by positivity
  have hs : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ t * r ∧ t * r < 1 ∧ t * r ≤ g := fun t ht =>
    ⟨mul_nonneg ht.1 h0.le, by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  have hcd : Continuous (d g) := by unfold d; fun_prop
  have hdc : Continuous fun t : ℝ => d g (t * r) := hcd.comp (by fun_prop)
  have hdne : ∀ t ∈ Icc (0:ℝ) 1, d g (t * r) ≠ 0 := fun t ht =>
    (d_pos hg (hs t ht).1 (hs t ht).2.1).ne'
  have hphi : ContinuousOn (fun t : ℝ => r ^ (m + 1) * (((m:ℝ) + 1) * t ^ m * (d g (t * r) ^ (m + 1))⁻¹))
      (Icc 0 1) := by
    have c1 : ContinuousOn (fun t : ℝ => ((m:ℝ) + 1) * t ^ m) (Icc 0 1) := by fun_prop
    have c2 : ContinuousOn (fun t : ℝ => d g (t * r) ^ (m + 1)) (Icc 0 1) :=
      (hdc.pow (m + 1)).continuousOn
    have c3 : ContinuousOn (fun t : ℝ => (d g (t * r) ^ (m + 1))⁻¹) (Icc 0 1) :=
      c2.inv₀ fun t ht => pow_ne_zero _ (hdne t ht)
    exact (continuousOn_const (c := r ^ (m + 1))).mul (c1.mul c3)
  have hbc : ContinuousOn (fun t : ℝ => C * b g m (t * r)) (Icc 0 1) := by
    have c1 : ContinuousOn (fun t : ℝ => t * r) (Icc 0 1) := by fun_prop
    have c2 : ContinuousOn (fun t : ℝ => 1 - (t * r) ^ 2) (Icc 0 1) := by fun_prop
    have hu : ContinuousOn (fun t : ℝ => u g (t * r)) (Icc 0 1) := c1.div hdc.continuousOn hdne
    have hj : ContinuousOn (fun t : ℝ => j g (t * r)) (Icc 0 1) := c2.div hdc.continuousOn hdne
    have c3 : ContinuousOn (fun t : ℝ => 1 + kap g m * u g (t * r)) (Icc 0 1) :=
      (continuousOn_const (c := (1:ℝ))).add ((continuousOn_const (c := kap g m)).mul hu)
    have c4 : ContinuousOn (fun t : ℝ => j g (t * r) - 1) (Icc 0 1) :=
      hj.sub (continuousOn_const (c := (1:ℝ)))
    exact (continuousOn_const (c := C)).mul (c4.mul ((hu.pow m).mul c3))
  have hder : ∀ t ∈ Ioo (0:ℝ) 1, ∃ B' : ℝ, HasDerivAt (fun t : ℝ => C * b g m (t * r)) B' t ∧
      B' ≤ r ^ (m + 1) * (((m:ℝ) + 1) * t ^ m * (d g (t * r) ^ (m + 1))⁻¹) := by
    intro t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨b', hb1, hb2⟩ := b_deriv m hg (mul_pos ht.1 h0) (hs t ht').2.1 (hs t ht').2.2
    have hl : HasDerivAt (fun t : ℝ => t * r) (1 * r) t := (hasDerivAt_id' t).mul_const r
    refine ⟨C * (b' * (1 * r)), (HasDerivAt.comp (h := fun t : ℝ => t * r) t hb1 hl).const_mul C, ?_⟩
    have hdp := d_pos hg (hs t ht').1 (hs t ht').2.1
    have h3 : t * (C * (b' * (1 * r))) ≤
        t * (r ^ (m + 1) * (((m:ℝ) + 1) * t ^ m * (d g (t * r) ^ (m + 1))⁻¹)) := by
      calc t * (C * (b' * (1 * r))) = C * (t * r * b') := by ring
        _ ≤ C * (2 * (2 * (m:ℝ) + 1) * u g (t * r) ^ (m + 1)) := by gcongr
        _ = _ := by
          rw [hC, u, div_pow, mul_pow]; field_simp; ring
    exact le_of_mul_le_mul_left h3 ht.1
  choose! B' hB1 hB2 using hder
  have hint := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le zero_le_one hbc
    (fun t ht => (hB1 t ht).hasDerivWithinAt) hphi.integrableOn_Icc hB2
  rw [intervalIntegral.integral_const_mul] at hint
  simp only [one_mul, zero_mul, b_zero, mul_zero, sub_zero] at hint
  have hdr := d_pos hg h0.le h1
  have hur : 0 < u g r := div_pos h0 hdr
  have h4 : r ^ (m + 1) * Hr g m r = u g r ^ m * (u g r * rho g m r) := by
    have hud : u g r * d g r = r := div_mul_cancel₀ _ hdr.ne'
    have hp : r ^ (m + 1) = u g r ^ (m + 1) * d g r ^ (m + 1) := by rw [← mul_pow, hud]
    unfold rho; linear_combination Hr g m r * hp
  have h5 : C * b g m r = u g r ^ m * (C * ((j g r - 1) * (1 + kap g m * u g r))) := by
    unfold b; ring
  change C * b g m r ≤ r ^ (m + 1) * Hr g m r at hint
  rw [h4, h5] at hint
  exact le_of_mul_le_mul_left hint (pow_pos hur m)

/-- the angle parameter: `d (gam c r) r = (1-r)^2/c` -/
def gam (c r : ℝ) : ℝ := (1 + r ^ 2 - (1 - r) ^ 2 / c) / (2 * r)

/-- `(1-r) * (upper bound for 1/rho)` -/
def Y (c : ℝ) (m : ℕ) (r : ℝ) : ℝ :=
  r * c / (((m:ℝ) + 1) / (2 * (2 * (m:ℝ) + 1)) * (((1 + r) * c - (1 - r)) *
    (1 + ((m:ℝ) + 1) * (1 + gam c r) * (1 - c) / (2 * (m:ℝ) + 3))))

def Om (c : ℝ) (m : ℕ) (r : ℝ) : ℝ :=
  (1 + r) ^ 2 / (2 * r ^ 2) * (((m:ℝ) + 1) ^ 2 * ((1 + r) * c) ^ 2
    - 2 * ((m:ℝ) + 1) * (2 * gam c r * (r * c) - 2 * (1 + gam c r) * (1 - c) * (r * c))
    - (1 - r) ^ 2 - (((m:ℝ) + 1) ^ 2 - 1) * Y c m r ^ 2)

theorem Om_le {c r : ℝ} (m : ℕ) (hc0 : 1 / 2 ≤ c) (hc1 : c ≤ 1) (h0 : 1 / 2 < r) (h1 : r < 1) :
    |gam c r| ≤ 1 ∧ Om c m r ≤ ‖schwarzian (f (gam c r) m) (r:ℂ)‖ * (1 - ‖(r:ℂ)‖ ^ 2) ^ 2 := by
  have hr : 0 < r := by linarith
  have hc : 0 < c := by linarith
  have he : 0 < 1 - r := by linarith
  have hgr : gam c r * (2 * r) = 1 + r ^ 2 - (1 - r) ^ 2 / c := div_mul_cancel₀ _ (by positivity)
  have hcinv : (1 - r) ^ 2 ≤ (1 - r) ^ 2 / c := by
    rw [le_div_iff₀ hc]; nlinarith [sq_nonneg (1 - r)]
  have hcinv2 : (1 - r) ^ 2 / c ≤ 2 * (1 - r) ^ 2 := by
    rw [div_le_iff₀ hc]; nlinarith [sq_nonneg (1 - r)]
  have hg1 : gam c r ≤ 1 := by
    by_contra h; push Not at h; nlinarith
  have hrg : r ≤ gam c r := by
    by_contra h; push Not at h; nlinarith
  have habs : |gam c r| ≤ 1 := abs_le.mpr ⟨by linarith, hg1⟩
  refine ⟨habs, ?_⟩
  have hbd := rho_bound m hg1 hr h1 hrg
  have hd : d (gam c r) r = (1 - r) ^ 2 / c := by unfold d; linear_combination -hgr
  have hrn : ‖(r:ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hrne : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hS := S_formula habs m hrn hrne
  have hu : u (gam c r) r = r * c / (1 - r) ^ 2 := by unfold u; rw [hd]; field_simp
  have hj : j (gam c r) r = (1 + r) * c / (1 - r) := by unfold j; rw [hd]; field_simp; ring
  have h1g : 1 - gam c r = (1 - r) ^ 2 * (1 - c) / (2 * r * c) := by
    unfold gam; field_simp; ring
  have hKu : kap (gam c r) m * u (gam c r) r
      = ((m:ℝ) + 1) * (1 + gam c r) * (1 - c) / (2 * (m:ℝ) + 3) := by
    have : (1 - gam c r ^ 2) = (1 + gam c r) * ((1 - r) ^ 2 * (1 - c) / (2 * r * c)) := by
      rw [← h1g]; ring
    unfold kap; rw [this, hu]; field_simp
  have hrho : 0 < rho (gam c r) m r := by
    have := q_re_pos habs m hrn
    rwa [q_ofReal, Complex.ofReal_re] at this
  -- the real value of the Schwarzian
  set s0 : ℝ := 1 + 2 * ((m:ℝ) + 1) * (2 * gam c r * (u (gam c r) r)
      - 4 * (1 - gam c r ^ 2) * (u (gam c r) r) ^ 2) - ((m:ℝ) + 1) ^ 2 * j (gam c r) r ^ 2
      + (((m:ℝ) + 1) ^ 2 - 1) * (rho (gam c r) m r)⁻¹ ^ 2 with hs0
  have hSr : schwarzian (f (gam c r) m) (r:ℂ) = ((s0 / (2 * r ^ 2) : ℝ) : ℂ) := by
    have h2 : (2 * (r:ℂ) ^ 2) ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero _ hrne)
    rw [Complex.ofReal_div, eq_div_iff (by exact_mod_cast (by positivity : (2 * r ^ 2) ≠ 0))]
    have hju : J (gam c r) (r:ℂ) = ((j (gam c r) r : ℝ) : ℂ) := by
      unfold J j; rw [D_ofReal]; push_cast; rfl
    have huu : (r:ℂ) / D (gam c r) (r:ℂ) = ((u (gam c r) r : ℝ) : ℂ) := by
      unfold u; rw [D_ofReal]; push_cast; rfl
    rw [hju, huu, q_ofReal] at hS
    rw [hs0]; push_cast; linear_combination hS
  have hnorm : -(s0 / (2 * r ^ 2)) ≤ ‖schwarzian (f (gam c r) m) (r:ℂ)‖ := by
    rw [hSr, Complex.norm_real]; exact neg_le_abs _
  rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hnorm (sq_nonneg _))
  -- bound on (1-r)/rho
  have hdenpos : 0 < ((m:ℝ) + 1) / (2 * (2 * (m:ℝ) + 1)) * (((1 + r) * c - (1 - r)) *
      (1 + ((m:ℝ) + 1) * (1 + gam c r) * (1 - c) / (2 * (m:ℝ) + 3))) := by
    have h3 : 0 < (1 + r) * c - (1 - r) := by nlinarith
    have h4 : 0 ≤ (1 + gam c r) * (1 - c) := mul_nonneg (by linarith) (by linarith)
    have h5 : 0 ≤ ((m:ℝ) + 1) * (1 + gam c r) * (1 - c) / (2 * (m:ℝ) + 3) := by
      rw [mul_assoc]; positivity
    positivity
  have hY : (1 - r) * (rho (gam c r) m r)⁻¹ ≤ Y c m r := by
    rw [hKu, hj, hu] at hbd
    unfold Y
    rw [← div_eq_mul_inv, div_le_div_iff₀ hrho hdenpos]
    have h6 := mul_le_mul_of_nonneg_right hbd (sq_nonneg (1 - r))
    have h7 : r * c / (1 - r) ^ 2 * rho (gam c r) m r * (1 - r) ^ 2
        = r * c * rho (gam c r) m r := by field_simp
    have h8 : ((m:ℝ) + 1) / (2 * (2 * (m:ℝ) + 1)) * (((1 + r) * c / (1 - r) - 1) *
        (1 + ((m:ℝ) + 1) * (1 + gam c r) * (1 - c) / (2 * (m:ℝ) + 3))) * (1 - r) ^ 2
        = (1 - r) * (((m:ℝ) + 1) / (2 * (2 * (m:ℝ) + 1)) * (((1 + r) * c - (1 - r)) *
        (1 + ((m:ℝ) + 1) * (1 + gam c r) * (1 - c) / (2 * (m:ℝ) + 3)))) := by
      have : (1 + r) * c / (1 - r) - 1 = ((1 + r) * c - (1 - r)) / (1 - r) := by field_simp
      rw [this]; field_simp
    linarith [h6, h7, h8]
  have hY2 : (1 - r) ^ 2 * (rho (gam c r) m r)⁻¹ ^ 2 ≤ Y c m r ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hY 2
  have hval : -(s0 / (2 * r ^ 2)) * (1 - r ^ 2) ^ 2 = (1 + r) ^ 2 / (2 * r ^ 2) *
      (((m:ℝ) + 1) ^ 2 * ((1 + r) * c) ^ 2
    - 2 * ((m:ℝ) + 1) * (2 * gam c r * (r * c) - 2 * (1 + gam c r) * (1 - c) * (r * c))
    - (1 - r) ^ 2 - (((m:ℝ) + 1) ^ 2 - 1) * ((1 - r) ^ 2 * (rho (gam c r) m r)⁻¹ ^ 2)) := by
    have e1 : (1 - r) ^ 2 * u (gam c r) r = r * c := by rw [hu]; field_simp
    have e2 : (1 - r) * j (gam c r) r = (1 + r) * c := by rw [hj]; field_simp
    have e3 : 2 * (1 - gam c r) * u (gam c r) r = 1 - c := by rw [h1g, hu]; field_simp
    rw [hs0]
    generalize u (gam c r) r = U at *
    generalize j (gam c r) r = W at *
    generalize (rho (gam c r) m r)⁻¹ = X at *
    generalize gam c r = G at *
    have e4 : (1 - r) ^ 2 * (4 * (1 - G ^ 2) * U ^ 2) = 2 * (1 + G) * (1 - c) * (r * c) := by
      linear_combination 2 * (1 + G) * (1 - c) * e1 + 2 * (1 + G) * ((1 - r) ^ 2 * U) * e3
    have e5 : (1 - r) ^ 2 * W ^ 2 = ((1 + r) * c) ^ 2 := by rw [← mul_pow, e2]
    have e6 : -(1 - r) ^ 2 * (1 + 2 * ((m:ℝ) + 1) * (2 * G * U - 4 * (1 - G ^ 2) * U ^ 2)
        - ((m:ℝ) + 1) ^ 2 * W ^ 2 + (((m:ℝ) + 1) ^ 2 - 1) * X ^ 2) =
      ((m:ℝ) + 1) ^ 2 * ((1 + r) * c) ^ 2
      - 2 * ((m:ℝ) + 1) * (2 * G * (r * c) - 2 * (1 + G) * (1 - c) * (r * c))
      - (1 - r) ^ 2 - (((m:ℝ) + 1) ^ 2 - 1) * ((1 - r) ^ 2 * X ^ 2) := by
      linear_combination ((m:ℝ) + 1) ^ 2 * e5 - 4 * ((m:ℝ) + 1) * G * e1 + 2 * ((m:ℝ) + 1) * e4
    rw [← e6]; ring
  rw [hval]
  unfold Om
  have hn : 0 ≤ ((m:ℝ) + 1) ^ 2 - 1 := by nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  gcongr

theorem Om_one (m : ℕ) :
    2 * (3 - 1 / ((m:ℝ) + 1)) * (1 - 1 / ((m:ℝ) + 1)) < Om (1 - 1 / (2 * ((m:ℝ) + 1) ^ 3)) m 1 := by
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hc : (0:ℝ) < 1 - 1 / (2 * ((m:ℝ) + 1) ^ 3) := by
    rw [sub_pos, div_lt_one (by positivity)]
    nlinarith [pow_le_pow_left₀ zero_le_one (by linarith : (1:ℝ) ≤ (m:ℝ) + 1) 3]
  have hg : gam (1 - 1 / (2 * ((m:ℝ) + 1) ^ 3)) 1 = 1 := by unfold gam; norm_num
  have hY : Y (1 - 1 / (2 * ((m:ℝ) + 1) ^ 3)) m 1 =
      (2 * (m:ℝ) + 1) * (2 * (m:ℝ) + 3) * ((m:ℝ) + 1) /
        ((2 * (m:ℝ) + 3) * ((m:ℝ) + 1) ^ 2 + 1) := by
    unfold Y; rw [hg]
    set c : ℝ := 1 - 1 / (2 * ((m:ℝ) + 1) ^ 3) with hcdef
    have h1 : 1 - c = 1 / (2 * ((m:ℝ) + 1) ^ 3) := by rw [hcdef]; ring
    rw [h1]
    field_simp
    ring
  have key : Om (1 - 1 / (2 * ((m:ℝ) + 1) ^ 3)) m 1
      - 2 * (3 - 1 / ((m:ℝ) + 1)) * (1 - 1 / ((m:ℝ) + 1)) =
      2 * (8 * (m:ℝ) ^ 6 + 52 * (m:ℝ) ^ 5 + 136 * (m:ℝ) ^ 4 + 190 * (m:ℝ) ^ 3 + 147 * (m:ℝ) ^ 2
        + 59 * (m:ℝ) + 8) / (((m:ℝ) + 1) ^ 5 * ((m:ℝ) + 2) * (2 * (m:ℝ) ^ 2 + 3 * (m:ℝ) + 2) ^ 2) := by
    unfold Om; rw [hg, hY]
    have h2 : (2 * (m:ℝ) + 3) * ((m:ℝ) + 1) ^ 2 + 1 = ((m:ℝ) + 2) * (2 * (m:ℝ) ^ 2 + 3 * (m:ℝ) + 2) := by
      ring
    rw [h2]
    field_simp
    ring
  have : 0 < 2 * (8 * (m:ℝ) ^ 6 + 52 * (m:ℝ) ^ 5 + 136 * (m:ℝ) ^ 4 + 190 * (m:ℝ) ^ 3
      + 147 * (m:ℝ) ^ 2 + 59 * (m:ℝ) + 8) /
      (((m:ℝ) + 1) ^ 5 * ((m:ℝ) + 2) * (2 * (m:ℝ) ^ 2 + 3 * (m:ℝ) + 2) ^ 2) := by positivity
  linarith

theorem Om_cont {c : ℝ} (m : ℕ) (hc0 : 0 < c) (hc1 : c ≤ 1) : ContinuousAt (Om c m) 1 := by
  have g1 : ContinuousAt (fun r : ℝ => 1 + r ^ 2 - (1 - r) ^ 2 / c) 1 := by fun_prop
  have g2 : ContinuousAt (fun r : ℝ => 2 * r) 1 := by fun_prop
  have hg : ContinuousAt (fun r => gam c r) 1 := g1.div g2 (by norm_num)
  have hg1 : gam c 1 = 1 := by unfold gam; norm_num
  have y1 : ContinuousAt (fun r : ℝ => r * c) 1 := by fun_prop
  have y2 : ContinuousAt (fun r : ℝ => ((m:ℝ) + 1) / (2 * (2 * (m:ℝ) + 1)) * (((1 + r) * c - (1 - r)) *
      (1 + ((m:ℝ) + 1) * (1 + gam c r) * (1 - c) / (2 * (m:ℝ) + 3)))) 1 := by fun_prop
  have hY : ContinuousAt (fun r => Y c m r) 1 := by
    refine y1.div y2 ?_
    have h2 : 0 ≤ 1 - c := by linarith
    have h1 : (1 + 1) * c - (1 - 1) = 2 * c := by ring
    simp only [hg1, h1]; positivity
  have o1 : ContinuousAt (fun r : ℝ => (1 + r) ^ 2) 1 := by fun_prop
  have o2 : ContinuousAt (fun r : ℝ => 2 * r ^ 2) 1 := by fun_prop
  have s1 : ContinuousAt (fun r : ℝ => ((m:ℝ) + 1) ^ 2 * ((1 + r) * c) ^ 2) 1 := by fun_prop
  have s2 : ContinuousAt (fun r : ℝ => 2 * gam c r * (r * c)) 1 :=
    ((continuousAt_const (y := (2:ℝ))).mul hg).mul y1
  have s3 : ContinuousAt (fun r : ℝ => 2 * (1 + gam c r) * (1 - c) * (r * c)) 1 :=
    (((continuousAt_const (y := (2:ℝ))).mul ((continuousAt_const (y := (1:ℝ))).add hg)).mul
      (continuousAt_const (y := 1 - c))).mul y1
  have s4 : ContinuousAt (fun r : ℝ => (1 - r) ^ 2) 1 := by fun_prop
  have o3 := ((s1.sub ((continuousAt_const (y := 2 * ((m:ℝ) + 1))).mul (s2.sub s3))).sub s4).sub
    ((continuousAt_const (y := ((m:ℝ) + 1) ^ 2 - 1)).mul (hY.pow 2))
  exact (o1.div o2 (by norm_num)).mul o3

/-- For every `n = m+1 ≥ 1` some `1/n`-convex function beats the conjectured value. -/
theorem exceeds_succ (m : ℕ) : ∃ F : ℂ → ℂ, IsAlphaConvex (1 / ((m:ℝ) + 1)) F ∧
    ∃ z ∈ ball (0:ℂ) 1, 2 * (3 - 1 / ((m:ℝ) + 1)) * (1 - 1 / ((m:ℝ) + 1))
      < ‖schwarzian F z‖ * (1 - ‖z‖ ^ 2) ^ 2 := by
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  set c : ℝ := 1 - 1 / (2 * ((m:ℝ) + 1) ^ 3) with hc
  have h3 : 1 / (2 * ((m:ℝ) + 1) ^ 3) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le two_pos
    nlinarith [pow_le_pow_left₀ zero_le_one (by linarith : (1:ℝ) ≤ (m:ℝ) + 1) 3]
  have h4 : 0 < 1 / (2 * ((m:ℝ) + 1) ^ 3) := by positivity
  have hc0 : 1 / 2 ≤ c := by linarith
  have hc1 : c ≤ 1 := by linarith
  have hev := (Om_cont m (by linarith) hc1).eventually (lt_mem_nhds (Om_one m))
  have hev2 := (hev.filter_mono (nhdsWithin_le_nhds (s := Iio (1:ℝ)))).and
    (Ioo_mem_nhdsLT (show (1/2:ℝ) < 1 by norm_num))
  obtain ⟨r, hr1, hr2, hr3⟩ := hev2.exists
  obtain ⟨ha, hb⟩ := Om_le m hc0 hc1 hr2 hr3
  refine ⟨f (gam c r) m, f_mem ha m, (r:ℂ), ?_, lt_of_lt_of_le hr1 hb⟩
  rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  exact hr3

theorem exceeds (n : ℕ) (hn : 1 ≤ n) : ∃ F : ℂ → ℂ, IsAlphaConvex (1 / (n:ℝ)) F ∧
    ∃ z ∈ ball (0:ℂ) 1, 2 * (3 - 1 / (n:ℝ)) * (1 - 1 / (n:ℝ))
      < ‖schwarzian F z‖ * (1 - ‖z‖ ^ 2) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have := exceeds_succ m
  push_cast
  exact this

/-- The conjectured value is not the supremum of the Schwarzian norm over `M_{1/n}`. -/
theorem conjecture_false (n : ℕ) (hn : 1 ≤ n) : ¬ IsLUB
    {x : ℝ | ∃ F : ℂ → ℂ, IsAlphaConvex (1 / (n:ℝ)) F ∧
      ∃ z ∈ ball (0:ℂ) 1, x = ‖schwarzian F z‖ * (1 - ‖z‖ ^ 2) ^ 2}
    (2 * (3 - 1 / (n:ℝ)) * (1 - 1 / (n:ℝ))) := by
  intro h
  obtain ⟨F, hF, z, hz, hlt⟩ := exceeds n hn
  exact absurd (h.1 ⟨F, hF, z, hz, rfl⟩) (not_le.mpr hlt)

end
end OAMD.SchwarzianNorm
