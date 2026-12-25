import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Probability.ConditionalProbability
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-
Four random nodes and three moments.

For four independent uniform points on [-1,1], let p(ε) be the probability that the empirical
moments of orders 1, 2, 3 all lie within ε/√4 of the true ones.  For every 0 < ε ≤ 1/100

  3 ε³ (1-25ε)² Λ ≤ p(ε) ≤ 3 ε³ (1+25ε)² Λ,    Λ = log(1/ε) + log(2/√3) + 3/2.

Route: linear change of variables, 48 symmetric chambers, the coordinates
c = d y, s = c² + d², b = (1+y²) t of constant Jacobian 1/2, an elementary sandwich, and the
closed form of ∫∫ (E - 2ty)₊ over 0 < y < 1, 0 < t < β y.
-/

open MeasureTheory Set
open scoped ENNReal

namespace OAMD.FourNodes

lemma lintegral_scale {f : ℝ → ℝ≥0∞} (hf : Measurable f) {k : ℝ} (hk : 0 < k) :
    ∫⁻ x, f x = ENNReal.ofReal k * ∫⁻ x, f (k * x) := by
  conv_lhs => rw [← Real.smul_map_volume_mul_left hk.ne']
  rw [lintegral_smul_measure, lintegral_map hf (measurable_const_mul k), abs_of_pos hk, smul_eq_mul]

lemma lintegral_square {f : ℝ → ℝ≥0∞} (hf : Measurable f) {k : ℝ} (hk : 0 < k) :
    ∫⁻ d in Ioi (0:ℝ), ENNReal.ofReal d * f d =
      ENNReal.ofReal (1 / (2 * k)) * ∫⁻ s in Ioi (0:ℝ), f (√(s / k)) := by
  have him : (fun d : ℝ => k * d ^ 2) '' Ioi 0 = Ioi 0 := by
    ext s
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨d, hd, rfl⟩; positivity
    · intro hs
      refine ⟨√(s / k), Real.sqrt_pos.mpr (div_pos hs hk), ?_⟩
      rw [Real.sq_sqrt (div_pos hs hk).le]; field_simp
  have hd : ∀ x ∈ Ioi (0:ℝ), HasDerivWithinAt (fun d : ℝ => k * d ^ 2) (2 * k * x) (Ioi 0) x := by
    intro x _
    have := ((hasDerivAt_id' x).pow 2).const_mul k
    refine (this.congr_deriv ?_).hasDerivWithinAt
    simp; ring
  have hinj : InjOn (fun d : ℝ => k * d ^ 2) (Ioi 0) := by
    intro x hx y hy h
    have h' : x ^ 2 = y ^ 2 := mul_left_cancel₀ hk.ne' h
    exact (pow_left_inj₀ (le_of_lt hx) (le_of_lt hy) two_ne_zero).mp h'
  have key := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hinj
    (fun s => f (√(s / k)))
  rw [him] at key
  rw [key, ← lintegral_const_mul]
  · refine setLIntegral_congr_fun measurableSet_Ioi ?_
    intro x hx
    have hx : 0 < x := hx
    have h1 : k * x ^ 2 / k = x ^ 2 := by field_simp
    simp only
    rw [h1, Real.sqrt_sq hx.le, abs_of_pos (by positivity), ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
  · fun_prop

/-- The coordinates `c = d y`, `s = c² + d²`, `b = (1 + y²) t`, with constant Jacobian `1/2`. -/
lemma coord {f : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ d in Ioi (0:ℝ), ∫⁻ c, ∫⁻ b, ∫⁻ a, f (d, c, b, a) =
      ENNReal.ofReal (1/2) * ∫⁻ y, ∫⁻ t, ∫⁻ a, ∫⁻ s in Ioi (0:ℝ),
        f (√(s / (1 + y^2)), √(s / (1 + y^2)) * y, (1 + y^2) * t, a) := by
  obtain ⟨G, hG⟩ : ∃ G : ℝ × ℝ → ℝ≥0∞, G = fun p => ∫⁻ b, ∫⁻ a, f (p.1, p.2, b, a) := ⟨_, rfl⟩
  have mG : Measurable G := by
    rw [hG]
    have h1 : Measurable fun q : (ℝ × ℝ) × ℝ => ∫⁻ a, f (q.1.1, q.1.2, q.2, a) := by
      have h2 : Measurable fun q : ((ℝ × ℝ) × ℝ) × ℝ => f (q.1.1.1, q.1.1.2, q.1.2, q.2) :=
        hf.comp (by fun_prop)
      exact h2.lintegral_prod_right'
    exact h1.lintegral_prod_right'
  have step1 : ∫⁻ d in Ioi (0:ℝ), ∫⁻ c, G (d, c) =
      ∫⁻ d in Ioi (0:ℝ), ∫⁻ y, ENNReal.ofReal d * G (d, d * y) := by
    refine setLIntegral_congr_fun measurableSet_Ioi ?_
    intro d hd
    have m1 : Measurable fun c => G (d, c) := mG.comp (by fun_prop)
    have m2 : Measurable fun y => G (d, d * y) := mG.comp (by fun_prop)
    simp only
    rw [lintegral_scale m1 hd, lintegral_const_mul _ m2]
  have step2 : ∫⁻ d in Ioi (0:ℝ), ∫⁻ y, ENNReal.ofReal d * G (d, d * y) =
      ∫⁻ y, ∫⁻ d in Ioi (0:ℝ), ENNReal.ofReal d * G (d, d * y) := by
    have m1 : Measurable fun p : ℝ × ℝ => G (p.1, p.1 * p.2) := mG.comp (by fun_prop)
    have m2 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 * G (p.1, p.1 * p.2) :=
      (ENNReal.measurable_ofReal.comp measurable_fst).mul m1
    exact lintegral_lintegral_swap m2.aemeasurable
  have hL : ∫⁻ d in Ioi (0:ℝ), ∫⁻ c, ∫⁻ b, ∫⁻ a, f (d, c, b, a) =
      ∫⁻ d in Ioi (0:ℝ), ∫⁻ c, G (d, c) := by rw [hG]
  rw [hL, step1, step2]
  have mt : Measurable fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
      f (√(q.2 / (1 + q.1.1.1^2)), √(q.2 / (1 + q.1.1.1^2)) * q.1.1.1,
        (1 + q.1.1.1^2) * q.1.1.2, q.1.2) := hf.comp (by fun_prop)
  have mt1 : Measurable fun q : (ℝ × ℝ) × ℝ => ∫⁻ s in Ioi (0:ℝ),
      f (√(s / (1 + q.1.1^2)), √(s / (1 + q.1.1^2)) * q.1.1,
        (1 + q.1.1^2) * q.1.2, q.2) := mt.lintegral_prod_right'
  have mt2 : Measurable fun q : ℝ × ℝ => ∫⁻ a, ∫⁻ s in Ioi (0:ℝ),
      f (√(s / (1 + q.1^2)), √(s / (1 + q.1^2)) * q.1,
        (1 + q.1^2) * q.2, a) := mt1.lintegral_prod_right'
  have mt3 : Measurable fun y : ℝ => ∫⁻ t, ∫⁻ a, ∫⁻ s in Ioi (0:ℝ),
      f (√(s / (1 + y^2)), √(s / (1 + y^2)) * y,
        (1 + y^2) * t, a) := mt2.lintegral_prod_right'
  rw [← lintegral_const_mul _ mt3]
  refine lintegral_congr fun y => ?_
  have hy : 0 < 1 + y^2 := by positivity
  have m1 : Measurable fun d => G (d, d * y) := mG.comp (by fun_prop)
  rw [lintegral_square m1 hy]
  have hin : ∫⁻ s in Ioi (0:ℝ), G (√(s / (1 + y^2)), √(s / (1 + y^2)) * y) =
      ∫⁻ b, ∫⁻ a, ∫⁻ s in Ioi (0:ℝ),
        f (√(s / (1 + y^2)), √(s / (1 + y^2)) * y, b, a) := by
    rw [hG]
    have n1 : Measurable fun q : (ℝ × ℝ) × ℝ =>
        f (√(q.1.1 / (1 + y^2)), √(q.1.1 / (1 + y^2)) * y, q.1.2, q.2) := hf.comp (by fun_prop)
    have n2 : Measurable fun q : ℝ × ℝ => ∫⁻ a,
        f (√(q.1 / (1 + y^2)), √(q.1 / (1 + y^2)) * y, q.2, a) := n1.lintegral_prod_right'
    refine (lintegral_lintegral_swap n2.aemeasurable).trans ?_
    refine lintegral_congr fun b => ?_
    have n3 : Measurable fun q : ℝ × ℝ =>
        f (√(q.1 / (1 + y^2)), √(q.1 / (1 + y^2)) * y, b, q.2) := hf.comp (by fun_prop)
    exact lintegral_lintegral_swap n3.aemeasurable
  have n4 : Measurable fun q : (ℝ × ℝ) × ℝ =>
      f (√(q.2 / (1 + y^2)), √(q.2 / (1 + y^2)) * y, q.1.1, q.1.2) := hf.comp (by fun_prop)
  have n5 : Measurable fun q : ℝ × ℝ => ∫⁻ s in Ioi (0:ℝ),
      f (√(s / (1 + y^2)), √(s / (1 + y^2)) * y, q.1, q.2) := n4.lintegral_prod_right'
  have n6 : Measurable fun b : ℝ => ∫⁻ a, ∫⁻ s in Ioi (0:ℝ),
      f (√(s / (1 + y^2)), √(s / (1 + y^2)) * y, b, a) := n5.lintegral_prod_right'
  rw [hin, lintegral_scale n6 hy, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

/-- Volume in `Fin 4 → ℝ` as an iterated integral. -/
lemma volume_iterated {s : Set (Fin 4 → ℝ)} (hs : MeasurableSet s) :
    volume s = ∫⁻ d, ∫⁻ c, ∫⁻ b, ∫⁻ a, s.indicator 1 ![d, c, b, a] := by
  have e3 := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm
  have e2 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have e1 := (volume_preserving_finTwoArrow ℝ).symm
  have hi : Measurable (s.indicator (1 : (Fin 4 → ℝ) → ℝ≥0∞)) := measurable_one.indicator hs
  rw [← lintegral_indicator_one hs, ← e3.lintegral_comp hi, Measure.volume_eq_prod]
  refine (lintegral_prod _ (hi.comp e3.measurable).aemeasurable).trans ?_
  refine lintegral_congr fun d => ?_
  have m2 : Measurable fun v : Fin 3 → ℝ => s.indicator (1 : (Fin 4 → ℝ) → ℝ≥0∞)
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm (d, v)) :=
    (hi.comp e3.measurable).comp measurable_prodMk_left
  simp only [Function.comp]
  rw [← e2.lintegral_comp m2, Measure.volume_eq_prod]
  refine (lintegral_prod _ (m2.comp e2.measurable).aemeasurable).trans ?_
  refine lintegral_congr fun c => ?_
  have m1 := (m2.comp e2.measurable).comp (measurable_prodMk_left (x := c))
  refine ((e1.lintegral_comp m1).symm).trans ?_
  rw [Measure.volume_eq_prod]
  refine (lintegral_prod _ (m1.comp e1.measurable).aemeasurable).trans ?_
  refine lintegral_congr fun b => lintegral_congr fun a => ?_
  simp only [Function.comp]
  congr 1
  ext i
  fin_cases i <;> rfl

lemma lintegral_ftc {F f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn F (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x) (h0 : ∀ x ∈ Ioo a b, 0 ≤ f x) :
    ∫⁻ x in Ioo a b, ENNReal.ofReal (f x) = ENNReal.ofReal (F b - F a) := by
  have hi : IntegrableOn f (Ioc a b) := intervalIntegral.integrableOn_deriv_of_nonneg hc hd h0
  have hi' : IntervalIntegrable f volume a b := by
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd hi',
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  refine (ofReal_integral_eq_lintegral_ofReal (hi.mono_set Ioo_subset_Ioc_self) ?_).symm
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using h0 x hx

lemma lintegral_split (f : ℝ → ℝ≥0∞) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∫⁻ x in Ioo a c, f x = (∫⁻ x in Ioo a b, f x) + ∫⁻ x in Ioo b c, f x := by
  simp only [setLIntegral_congr (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))]
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc,
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]

/-- innermost integral -/
lemma slice_a {e u : ℝ} (hu : 0 ≤ u) :
    volume {a : ℝ | |a| ≤ e/2 ∧ |a + 2*u| ≤ e/2} = ENNReal.ofReal (e - 2*u) := by
  have : {a : ℝ | |a| ≤ e/2 ∧ |a + 2*u| ≤ e/2} = Icc (-(e/2)) (e/2 - 2*u) := by
    ext a
    simp only [mem_ofPred_eq, abs_le, mem_Icc]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3,h4⟩; constructor <;> linarith
    · rintro ⟨h1,h2⟩; refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith
  rw [this, Real.volume_Icc]
  congr 1; ring

lemma slice_t_full {e y m : ℝ} (hm : 0 ≤ m) (hy : 0 ≤ y) (h : 2*(m*y) ≤ e) :
    ∫⁻ t in Ioo 0 m, ENNReal.ofReal (e - 2*(t*y)) = ENNReal.ofReal (e*m - y*m^2) := by
  rw [lintegral_ftc (F := fun t => e*t - y*t^2) hm (by fun_prop)]
  · simp
  · intro x _
    have := ((hasDerivAt_id' x).const_mul e).sub (((hasDerivAt_id' x).pow 2).const_mul y)
    refine this.congr_deriv ?_
    simp; ring
  · intro x hx
    have : x*y ≤ m*y := mul_le_mul_of_nonneg_right hx.2.le hy
    linarith

lemma slice_t_cut {e y m : ℝ} (he : 0 < e) (hy : 0 < y) (h : e ≤ 2*(m*y)) :
    ∫⁻ t in Ioo 0 m, ENNReal.ofReal (e - 2*(t*y)) = ENNReal.ofReal (e^2/4*(1/y)) := by
  have h1 : 0 ≤ e/(2*y) := by positivity
  have h2 : e/(2*y) ≤ m := by rw [div_le_iff₀ (by positivity)]; linarith
  rw [lintegral_split _ h1 h2, slice_t_full h1 hy.le (by field_simp; exact le_rfl)]
  have : ∫⁻ t in Ioo (e/(2*y)) m, ENNReal.ofReal (e - 2*(t*y)) = 0 := by
    rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioo]
    · simp
    · intro t ht
      have := ht.1
      rw [div_lt_iff₀ (by positivity)] at this
      exact ENNReal.ofReal_of_nonpos (by linarith)
  rw [this, add_zero]
  congr 1; field_simp; ring

/-- The leading double integral, in closed form. -/
lemma leading {e β : ℝ} (he : 0 < e) (hβ : 0 < β) (h : e ≤ 2*β) :
    ∫⁻ y in Ioo (0:ℝ) 1, ∫⁻ t in Ioo 0 (β*y), ENNReal.ofReal (e - 2*(t*y)) =
      ENNReal.ofReal (e^2/8*(Real.log (2*β/e) + 3/2)) := by
  set q := √(e/(2*β)) with hq
  have hr : 0 < e/(2*β) := by positivity
  have hq0 : 0 < q := Real.sqrt_pos.mpr hr
  have hq2 : q^2 = e/(2*β) := Real.sq_sqrt hr.le
  have hq2' : 2*β*q^2 = e := by rw [hq2]; field_simp
  have hq1 : q ≤ 1 := by
    refine Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
    rw [one_pow, div_le_one (by positivity)]; exact h
  have hlog : Real.log q = -(1/2)*Real.log (2*β/e) := by
    have : Real.log (q^2) = Real.log (e/(2*β)) := by rw [hq2]
    rw [Real.log_pow, ← inv_div, Real.log_inv] at this
    push_cast at this; linarith
  rw [lintegral_split _ hq0.le hq1]
  have p1 : ∫⁻ y in Ioo (0:ℝ) q, ∫⁻ t in Ioo 0 (β*y), ENNReal.ofReal (e - 2*(t*y)) =
      ENNReal.ofReal (3*e^2/16) := by
    have : ∀ y ∈ Ioo (0:ℝ) q, y^2 ≤ q^2 := fun y hy => pow_le_pow_left₀ hy.1.le hy.2.le 2
    rw [setLIntegral_congr_fun (g := fun y => ENNReal.ofReal (e*(β*y) - y*(β*y)^2)) measurableSet_Ioo]
    · rw [lintegral_ftc (F := fun y => e*β*y^2/2 - β^2*y^4/4) hq0.le (by fun_prop)]
      · congr 1
        have : q^4 = (q^2)^2 := by ring
        rw [this, hq2]; field_simp; ring
      · intro x _
        have := ((((hasDerivAt_id' x).pow 2).const_mul (e*β)).div_const 2).sub
          ((((hasDerivAt_id' x).pow 4).const_mul (β^2)).div_const 4)
        refine this.congr_deriv ?_
        simp; ring
      · intro x hx
        have h1 := this x hx
        have h2 : β*x^2 ≤ e := by nlinarith
        have h3 : 0 ≤ β*x := by have := hx.1; positivity
        nlinarith [mul_nonneg h3 (sub_nonneg.mpr h2)]
    · intro y hy
      have h1 := this y hy
      exact slice_t_full (by have := hy.1; positivity) hy.1.le (by nlinarith)
  have p2 : ∫⁻ y in Ioo q 1, ∫⁻ t in Ioo 0 (β*y), ENNReal.ofReal (e - 2*(t*y)) =
      ENNReal.ofReal (e^2/8*Real.log (2*β/e)) := by
    rw [setLIntegral_congr_fun (g := fun y => ENNReal.ofReal (e^2/4*(1/y))) measurableSet_Ioo]
    · rw [lintegral_ftc (F := fun y => e^2/4*Real.log y) hq1]
      · rw [hlog, Real.log_one]; congr 1; ring
      · exact continuousOn_const.mul (Real.continuousOn_log.mono
          (fun x hx => (hq0.trans_le hx.1).ne'))
      · intro x hx
        have := (Real.hasDerivAt_log (hq0.trans hx.1).ne').const_mul (e^2/4)
        simpa using this
      · intro x hx
        have := hq0.trans hx.1
        positivity
    · intro y hy
      have h1 : q^2 ≤ y^2 := pow_le_pow_left₀ hq0.le hy.1.le 2
      exact slice_t_cut he (hq0.trans hy.1) (by nlinarith)
  rw [p1, p2, ← ENNReal.ofReal_add (by positivity)]
  · congr 1; ring
  · have : 0 ≤ Real.log (2*β/e) := Real.log_nonneg (by rw [le_div_iff₀ he]; linarith)
    positivity

lemma small_sq {e a : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1/100) (ha : |a| ≤ e/2) : a^2 ≤ e/400 := by
  have hA := abs_le.mp ha
  have h1 : a^2 ≤ (e/2)^2 := sq_le_sq' (by linarith) hA.2
  have h2 : e*e ≤ e*(1/100) := mul_le_mul_of_nonneg_left he he0
  linarith [show (e/2)^2 = e*e/4 by ring]

/-- For small `e` every solution lies in the open cube, so the cube constraint is automatic. -/
lemma support {e a b c d : ℝ} (he : e ≤ 1/100) (ha : |a| ≤ e/2)
    (hs : |a^2+b^2+c^2+d^2 - 1/3| ≤ e/2)
    (ht : |3*a*(a^2+b^2+c^2+d^2) - 2*a^3 + 6*(b*c*d)| ≤ e/2) :
    |a| + |b| + |c| + |d| < 1 := by
  obtain ⟨s, hsdef⟩ : ∃ s, s = a^2+b^2+c^2+d^2 := ⟨_, rfl⟩
  rw [← hsdef] at hs ht
  have ha' : |a| ≤ 1/200 := by linarith
  have hs2 : s ≤ 0.3384 := by have := (abs_le.mp hs).2; linarith
  have qa := sq_nonneg a
  have qb := sq_nonneg b
  have qc := sq_nonneg c
  have qd := sq_nonneg d
  have hB := abs_nonneg b
  have hC := abs_nonneg c
  have hD := abs_nonneg d
  have h6 : 6 * (|b| * |c| * |d|) ≤ 0.0101 := by
    have e1 : 6 * (|b| * |c| * |d|) = |6*(b*c*d)| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (show (0:ℝ)<6 by norm_num)]
    have e2 : 6*(b*c*d) = (3*a*s - 2*a^3 + 6*(b*c*d)) + (a*(2*a^2-3*s)) := by ring
    have e3 : |a*(2*a^2-3*s)| ≤ 1/200 * 1.0152 := by
      rw [abs_mul]
      refine mul_le_mul ha' ?_ (abs_nonneg _) (by norm_num)
      rw [abs_le]
      constructor <;> linarith
    rw [e1, e2]
    refine (abs_add_le _ _).trans ?_
    linarith
  have small : |b| ≤ 0.12 ∨ |c| ≤ 0.12 ∨ |d| ≤ 0.12 := by
    by_contra! bad
    obtain ⟨h1, h2, h3⟩ := bad
    have k1 : (0.12:ℝ)*0.12 ≤ |b| * |c| := mul_le_mul h1.le h2.le (by norm_num) hB
    have k2 : (0.12:ℝ)*0.12*0.12 ≤ |b| * |c| * |d| :=
      mul_le_mul k1 h3.le (by norm_num) (mul_nonneg hB hC)
    linarith
  have pair : ∀ u v : ℝ, u^2+v^2 ≤ s → |u| + |v| ≤ 0.87 := by
    intro u v h
    have u2 : |u|^2 = u^2 := sq_abs u
    have v2 : |v|^2 = v^2 := sq_abs v
    have h1 := sq_nonneg (|u| - |v|)
    refine abs_le_of_sq_le_sq' (b := (0.87:ℝ)) ?_ (by norm_num) |>.2
    linarith [show (|u| + |v|)^2 = 2*(|u|^2 + |v|^2) - (|u| - |v|)^2 by ring]
  rcases small with h|h|h
  · linarith [pair c d (by linarith)]
  · linarith [pair b d (by linarith)]
  · linarith [pair b c (by linarith)]

lemma lin_part {e a S : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1/100) (ha : |a| ≤ e/2)
    (hS : |S - 1/3| ≤ e/2) : |3*a*(S-1/3) - 2*a^3| ≤ 0.7525*(e*e) := by
  have h1 := small_sq he0 he ha
  have h2 := abs_le.mp hS
  have h0 := sq_nonneg a
  have e1 : 3*a*(S-1/3) - 2*a^3 = a*(3*(S-1/3) - 2*a^2) := by ring
  have h3 : |3*(S-1/3) - 2*a^2| ≤ 1.505*e := by
    rw [abs_le]; constructor <;> linarith
  rw [e1, abs_mul]
  calc |a| * |3*(S-1/3) - 2*a^2| ≤ e/2 * (1.505*e) :=
        mul_le_mul ha h3 (abs_nonneg _) (by linarith)
    _ = 0.7525*(e*e) := by ring

/-- Upper sandwich. Here `b = (1+y²)t`, and `s` stands for `c²+d²`. -/
lemma upper {e a y t s : ℝ} (he0 : 0 < e) (he : e ≤ 1/100) (hy0 : 0 < y) (hy1 : y < 1)
    (ht0 : 0 < t) (ha : |a| ≤ e/2)
    (h2 : |a^2 + ((1+y^2)*t)^2 + s - 1/3| ≤ e/2)
    (h3 : |3*a*(a^2 + ((1+y^2)*t)^2 + s) - 2*a^3 + 6*(t*y*s)| ≤ e/2)
    (ho : (1+y^2)^3*t^2 < y^2*s) :
    |a + 2*(t*y)| ≤ e*(1+25*e)/2 ∧ t^2 < y^2*(1/3*(1+e)^2) := by
  have hY0 : 0 ≤ y^2 := sq_nonneg y
  have hY1 : y^2 ≤ 1 := pow_le_one₀ hy0.le hy1.le
  have hee : e*e ≤ e*(1/100) := mul_le_mul_of_nonneg_left he he0.le
  have hee0 : 0 < e*e := mul_pos he0 he0
  have hT : 0 < t*y := mul_pos ht0 hy0
  have hlin := abs_le.mp (lin_part he0.le he ha h2)
  have hA := abs_le.mp ha
  have ha2 := small_sq he0.le he ha
  have ha0 := sq_nonneg a
  have hS := abs_le.mp h2
  have h3' := abs_le.mp h3
  obtain ⟨B, hB⟩ : ∃ B, B = ((1+y^2)*t)^2 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hB' : B = (1+y^2)^2*t^2 := by rw [hB]; ring
  rw [← hB] at hlin hS h3'
  obtain ⟨T, hTdef⟩ : ∃ T, T = t*y := ⟨_, rfl⟩
  rw [← hTdef] at hT h3' ⊢
  have hbs : 2*B ≤ s := by
    by_contra! hc
    have k1 : (1+y^2)*B < y^2*s := by rw [hB']; linarith [show (1+y^2)*((1+y^2)^2*t^2) = (1+y^2)^3*t^2 by ring]
    have k2 : y^2*s ≤ y^2*(2*B) := mul_le_mul_of_nonneg_left hc.le hY0
    have k3 : 0 ≤ (1-y^2)*B := mul_nonneg (by linarith) hB0
    linarith [show (1+y^2)*B = y^2*(2*B) + (1-y^2)*B by ring]
  have hslo : 0.2188 ≤ s := by linarith
  have hshi : s ≤ 1/3 + e/2 := by linarith
  have key : 3*a*(a^2+B+s) - 2*a^3 + 6*(T*s) =
      a + (3*a*(a^2+B+s-1/3) - 2*a^3) + 6*(T*s) := by ring
  rw [key] at h3'
  have h6 : 6*(T*s) ≤ 1.0076*e := by linarith
  have hTe : T ≤ 0.7676*e := by
    have : T*0.2188 ≤ T*s := mul_le_mul_of_nonneg_left hslo hT.le
    linarith
  have h7 : 1 ≤ (1+y^2)^3 := one_le_pow₀ (by linarith)
  have h5 : t^2 < y^2*s := by
    have := mul_le_mul_of_nonneg_right h7 (sq_nonneg t)
    linarith
  have ht1 : t ≤ 0.5818*y := by
    refine abs_le_of_sq_le_sq' (b := 0.5818*y) ?_ (by positivity) |>.2
    have : y^2*s ≤ y^2*0.33849124 := mul_le_mul_of_nonneg_left (by linarith) hY0
    linarith [show (0.5818*y)^2 = y^2*0.33849124 by ring]
  have ht2 : t^2 ≤ 0.4467*e := by
    have : t*t ≤ t*(0.5818*y) := mul_le_mul_of_nonneg_left ht1 ht0.le
    have e1 : t*(0.5818*y) = 0.5818*T := by rw [hTdef]; ring
    rw [sq]; linarith
  have hb2 : B ≤ 1.7868*e := by
    have k : (1+y^2)^2 ≤ 4 := by
      calc (1+y^2)^2 ≤ 2^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        _ = 4 := by norm_num
    have := mul_le_mul_of_nonneg_right k (sq_nonneg t)
    rw [hB']; linarith
  have hsd : |s - 1/3| ≤ 2.29*e := by
    rw [abs_le]; constructor <;> linarith
  have hprod : |T*(s-1/3)| ≤ 0.7676*e*(2.29*e) := by
    rw [abs_mul, abs_of_pos hT]
    exact mul_le_mul hTe hsd (abs_nonneg _) (by linarith)
  have hp := abs_le.mp hprod
  have e2 : 0.7676*e*(2.29*e) = 1.757804*(e*e) := by ring
  rw [e2] at hp
  have e3 : a + 2*T = (a + (3*a*(a^2+B+s-1/3) - 2*a^3) + 6*(T*s))
      - (3*a*(a^2+B+s-1/3) - 2*a^3) - 6*(T*(s-1/3)) := by ring
  have e4 : e*(1+25*e)/2 = e/2 + 12.5*(e*e) := by ring
  constructor
  · rw [e3, e4, abs_le]
    constructor <;> linarith
  · refine h5.trans_le (mul_le_mul_of_nonneg_left ?_ hY0)
    linarith [show 1/3*(1+e)^2 = 1/3 + 2/3*e + 1/3*(e*e) by ring]

lemma lower_aux {e : ℝ} (he0 : 0 < e) (he : e ≤ 1/100) :
    (1+3*e)^3*(1/3*(1-10*e)^2) < 1/3 - 1.66*e := by
  have hee : e*e ≤ e*(1/100) := mul_le_mul_of_nonneg_left he he0.le
  have hee0 : 0 < e*e := mul_pos he0 he0
  have h3 : e*e*e ≤ e*e*(1/100) := mul_le_mul_of_nonneg_left he hee0.le
  have q1 : (1+3*e)^3 ≤ 1+9.28*e := by
    linarith [show (1+3*e)^3 = 1+9*e+27*(e*e)+27*(e*e*e) by ring]
  have q2 : (1-10*e)^2 ≤ 1-19*e := by
    linarith [show (1-10*e)^2 = 1-20*e+100*(e*e) by ring]
  have := mul_le_mul q1 q2 (sq_nonneg _) (by linarith)
  linarith [show (1+9.28*e)*(1-19*e) = 1-9.72*e-176.32*(e*e) by ring]

/-- Lower sandwich. -/
lemma lower {e a y t s : ℝ} (he0 : 0 < e) (he : e ≤ 1/100) (hy0 : 0 < y) (hy1 : y < 1)
    (ht0 : 0 < t) (ha : |a| ≤ e*(1-25*e)/2) (ha2 : |a + 2*(t*y)| ≤ e*(1-25*e)/2)
    (ht : t^2 ≤ y^2*(1/3*(1-10*e)^2))
    (h2 : |a^2 + ((1+y^2)*t)^2 + s - 1/3| ≤ e/2) :
    0 < s ∧ |a| ≤ e/2 ∧
    |3*a*(a^2 + ((1+y^2)*t)^2 + s) - 2*a^3 + 6*(t*y*s)| ≤ e/2 ∧
    (1+y^2)^3*t^2 < y^2*s := by
  have hY0 : 0 < y^2 := by positivity
  have hY1 : y^2 ≤ 1 := pow_le_one₀ hy0.le hy1.le
  have hee : e*e ≤ e*(1/100) := mul_le_mul_of_nonneg_left he he0.le
  have hee0 : 0 < e*e := mul_pos he0 he0
  have hT : 0 < t*y := mul_pos ht0 hy0
  have e4 : e*(1-25*e)/2 = e/2 - 12.5*(e*e) := by ring
  rw [e4] at ha ha2
  have ha1 : |a| ≤ e/2 := by linarith
  have hlin := abs_le.mp (lin_part he0.le he ha1 h2)
  have hA := abs_le.mp ha
  have hA2 := abs_le.mp ha2
  have ha2' := small_sq he0.le he ha1
  have ha0 := sq_nonneg a
  have hS := abs_le.mp h2
  obtain ⟨B, hB⟩ : ∃ B, B = ((1+y^2)*t)^2 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hB' : B = (1+y^2)^2*t^2 := by rw [hB]; ring
  rw [← hB] at hlin hS ⊢
  obtain ⟨T, hTdef⟩ : ∃ T, T = t*y := ⟨_, rfl⟩
  rw [← hTdef] at hT hA2 ⊢
  have hTe : T ≤ e/2 := by linarith
  have ht1 : t ≤ 0.578*y := by
    refine abs_le_of_sq_le_sq' (b := 0.578*y) ?_ (by positivity) |>.2
    have k : 1/3*(1-10*e)^2 ≤ 0.334084 := by
      linarith [show (1-10*e)^2 = 1-20*e+100*(e*e) by ring]
    have := mul_le_mul_of_nonneg_left k hY0.le
    linarith [show (0.578*y)^2 = y^2*0.334084 by ring]
  have ht2 : t^2 ≤ 0.289*e := by
    have : t*t ≤ t*(0.578*y) := mul_le_mul_of_nonneg_left ht1 ht0.le
    have e1 : t*(0.578*y) = 0.578*T := by rw [hTdef]; ring
    rw [sq]; linarith
  have hb2 : B ≤ 1.156*e := by
    have k : (1+y^2)^2 ≤ 4 := by
      calc (1+y^2)^2 ≤ 2^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        _ = 4 := by norm_num
    have := mul_le_mul_of_nonneg_right k (sq_nonneg t)
    rw [hB']; linarith
  have hsd : |s - 1/3| ≤ 1.66*e := by
    rw [abs_le]; constructor <;> linarith
  have hsd' := abs_le.mp hsd
  have hs3 : 0.3 < s := by linarith
  have hprod : |T*(s-1/3)| ≤ e/2*(1.66*e) := by
    rw [abs_mul, abs_of_pos hT]
    exact mul_le_mul hTe hsd (abs_nonneg _) (by linarith)
  have hp := abs_le.mp hprod
  have e2 : e/2*(1.66*e) = 0.83*(e*e) := by ring
  rw [e2] at hp
  refine ⟨by linarith, ha1, ?_, ?_⟩
  · have e3 : 3*a*(a^2+B+s) - 2*a^3 + 6*(T*s) =
        (a + 2*T) + (3*a*(a^2+B+s-1/3) - 2*a^3) + 6*(T*(s-1/3)) := by ring
    rw [e3, abs_le]
    constructor <;> linarith
  · rcases le_or_gt (y^2) (3*e) with hc|hc
    · have h1 : (1+y^2)^3 ≤ (1+3*e)^3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      have h4 : (1+3*e)^3*(1/3*(1-10*e)^2) < s := by linarith [lower_aux he0 he]
      calc (1+y^2)^3*t^2 ≤ (1+3*e)^3*(y^2*(1/3*(1-10*e)^2)) :=
            mul_le_mul h1 ht (sq_nonneg t) (by positivity)
        _ = y^2*((1+3*e)^3*(1/3*(1-10*e)^2)) := by ring
        _ < y^2*s := mul_lt_mul_of_pos_left h4 hY0
    · have h1 : (1+y^2)^3 ≤ 8 := by
        calc (1+y^2)^3 ≤ 2^3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
          _ = 8 := by norm_num
      have h5 : T^2 ≤ (e/2)^2 := pow_le_pow_left₀ hT.le hTe 2
      have h7 : (3*e)*(3*e) < y^2*y^2 := mul_lt_mul'' hc hc (by positivity) (by positivity)
      have h8 : y^2*y^2*0.3 ≤ y^2*y^2*s := mul_le_mul_of_nonneg_left hs3.le (by positivity)
      have h9 : y^2*(8*t^2) < y^2*(y^2*s) := by
        have e5 : y^2*(8*t^2) = 8*T^2 := by rw [hTdef]; ring
        rw [e5]
        linarith [show (e/2)^2 = e*e/4 by ring, show (3*e)*(3*e) = 9*(e*e) by ring,
          show y^2*(y^2*s) = y^2*y^2*s by ring]
      have h10 : 8*t^2 < y^2*s := lt_of_mul_lt_mul_left h9 hY0.le
      have := mul_le_mul_of_nonneg_right h1 (sq_nonneg t)
      linarith

/-- The three moment conditions in the coordinates `a` (mean), `b, c, d`. -/
def P (e a b c d : ℝ) : Prop :=
  |a| ≤ e/2 ∧ |a^2+b^2+c^2+d^2-1/3| ≤ e/2 ∧
    |3*a*(a^2+b^2+c^2+d^2)-2*a^3+6*(b*c*d)| ≤ e/2

lemma P_neg (e a b c d : ℝ) : P e (-a) (-b) c d ↔ P e a b c d := by
  unfold P
  rw [abs_neg, show (-a)^2+(-b)^2+c^2+d^2 = a^2+b^2+c^2+d^2 by ring,
    show 3*(-a)*(a^2+b^2+c^2+d^2)-2*(-a)^3+6*(-b*c*d) =
      -(3*a*(a^2+b^2+c^2+d^2)-2*a^3+6*(b*c*d)) by ring, abs_neg]

lemma P_bc (e a b c d : ℝ) : P e a c b d ↔ P e a b c d := by
  unfold P
  rw [show a^2+c^2+b^2+d^2 = a^2+b^2+c^2+d^2 by ring, show c*b*d = b*c*d by ring]

lemma P_cd (e a b c d : ℝ) : P e a b d c ↔ P e a b c d := by
  unfold P
  rw [show a^2+b^2+d^2+c^2 = a^2+b^2+c^2+d^2 by ring, show b*d*c = b*c*d by ring]

abbrev V := Fin 4 → ℝ

/-- A linear map whose square is the scalar `k` scales volume by `k²`. -/
lemma vol_preimage (L : V →ₗ[ℝ] V) {k : ℝ} (hk : 0 < k) (h : ∀ u, L (L u) = k • u) (s : Set V) :
    volume (L ⁻¹' s) = ENNReal.ofReal (1/k^2) * volume s := by
  have h1 : L ∘ₗ L = k • LinearMap.id := by
    ext1 i; ext1; simp [h]
  have h2 : LinearMap.det L * LinearMap.det L = k^4 := by
    rw [← LinearMap.det_comp, h1, LinearMap.det_smul]; simp
  have h3 : |LinearMap.det L| = k^2 := by
    have : LinearMap.det L ^ 2 = (k^2)^2 := by rw [sq, h2]; ring
    rw [← abs_of_pos (show 0 < k^2 by positivity)]
    exact (sq_eq_sq_iff_abs_eq_abs _ _).mp this
  have h4 : LinearMap.det L ≠ 0 := by
    intro h0; rw [h0, abs_zero] at h3; exact (pow_pos hk 2).ne h3
  rw [Measure.addHaar_preimage_linearMap volume h4, abs_inv, h3, one_div]

lemma null_plane (l : V →ₗ[ℝ] ℝ) {w : V} (hw : l w ≠ 0) : volume {u : V | l u = 0} = 0 := by
  have : {u : V | l u = 0} = (LinearMap.ker l : Set V) := by ext; simp
  rw [this]
  refine Measure.addHaar_submodule volume _ ?_
  intro htop
  exact hw (LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top))

/-- Halving by a volume-preserving linear involution. -/
lemma half (L : V →ₗ[ℝ] V) (h : ∀ u, L (L u) = u) {A B : Set V} (hB : MeasurableSet B)
    (l : V →ₗ[ℝ] ℝ) {w : V} (hw : l w ≠ 0)
    (h1 : ∀ u ∈ A, l u ≠ 0 → u ∈ B ∨ L u ∈ B) (h2 : B ⊆ A) (h3 : ∀ u, L u ∈ B → u ∈ A)
    (h4 : ∀ u ∈ B, L u ∉ B) : volume A = 2 * volume B := by
  have hL : volume (L ⁻¹' B) = volume B := by
    rw [vol_preimage L one_pos (by simpa using h)]; simp
  have hm : MeasurableSet (L ⁻¹' B) := L.continuous_of_finiteDimensional.measurable hB
  apply le_antisymm
  · have : A ⊆ (B ∪ L ⁻¹' B) ∪ {u | l u = 0} := by
      intro u hu
      by_cases h0 : l u = 0
      · exact Or.inr h0
      · exact Or.inl (h1 u hu h0)
    calc volume A ≤ volume ((B ∪ L ⁻¹' B) ∪ {u | l u = 0}) := measure_mono this
      _ ≤ (volume B + volume (L ⁻¹' B)) + volume {u | l u = 0} :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
      _ = 2 * volume B := by rw [null_plane l hw, hL, add_zero, two_mul]
  · have hd : Disjoint B (L ⁻¹' B) := disjoint_left.mpr fun u hu => h4 u hu
    rw [two_mul]
    nth_rewrite 2 [← hL]
    rw [← measure_union hd hm]
    exact measure_mono (union_subset h2 h3)

/-- `x = a+b+c+d, …` in the order `(d,c,b,a)`; its square is `4`. -/
def N : V →ₗ[ℝ] V where
  toFun u := ![u 0-u 1-u 2+u 3, -u 0+u 1-u 2+u 3, -u 0-u 1+u 2+u 3, u 0+u 1+u 2+u 3]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r u := by ext i; fin_cases i <;> simp <;> ring

lemma N_sq (u : V) : N (N u) = (4:ℝ) • u := by
  ext i; fin_cases i <;> simp [N] <;> ring

def fb : V →ₗ[ℝ] V where
  toFun u := ![u 0, u 1, -u 2, -u 3]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r u := by ext i; fin_cases i <;> simp
def fc : V →ₗ[ℝ] V where
  toFun u := ![u 0, -u 1, u 2, -u 3]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r u := by ext i; fin_cases i <;> simp
def fd : V →ₗ[ℝ] V where
  toFun u := ![-u 0, u 1, u 2, -u 3]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r u := by ext i; fin_cases i <;> simp
def scd : V →ₗ[ℝ] V where
  toFun u := ![u 1, u 0, u 2, u 3]
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' r u := by ext i; fin_cases i <;> simp
def sbc : V →ₗ[ℝ] V where
  toFun u := ![u 0, u 2, u 1, u 3]
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' r u := by ext i; fin_cases i <;> simp
def sbd : V →ₗ[ℝ] V where
  toFun u := ![u 2, u 1, u 0, u 3]
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' r u := by ext i; fin_cases i <;> simp

def S (e : ℝ) : Set V := {u | P e (u 3) (u 2) (u 1) (u 0)}
/-- one chamber `0 < b < c < d` -/
def D (e : ℝ) : Set V := {u | P e (u 3) (u 2) (u 1) (u 0) ∧ 0 < u 2 ∧ u 2 < u 1 ∧ u 1 < u 0}

lemma mP (e : ℝ) : MeasurableSet {u : V | P e (u 3) (u 2) (u 1) (u 0)} := by
  have h1 : IsClosed {u : V | |u 3| ≤ e/2} := isClosed_le (by fun_prop) (by fun_prop)
  have h2 : IsClosed {u : V | |(u 3)^2+(u 2)^2+(u 1)^2+(u 0)^2-1/3| ≤ e/2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have h3 : IsClosed {u : V | |3*(u 3)*((u 3)^2+(u 2)^2+(u 1)^2+(u 0)^2)-2*(u 3)^3+
      6*((u 2)*(u 1)*(u 0))| ≤ e/2} := isClosed_le (by fun_prop) (by fun_prop)
  exact (h1.inter (h2.inter h3)).measurableSet

lemma mlt (i j : Fin 4) : MeasurableSet {u : V | u i < u j} :=
  measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
lemma mpos (i : Fin 4) : MeasurableSet {u : V | 0 < u i} :=
  measurableSet_lt measurable_const (measurable_pi_apply i)

lemma measurable_D (e : ℝ) : MeasurableSet (D e) :=
  (mP e).inter ((mpos 2).inter ((mlt 2 1).inter (mlt 1 0)))

/-- the linear form `u i - u j` -/
def dif (i j : Fin 4) : V →ₗ[ℝ] ℝ where
  toFun u := u i - u j
  map_add' u v := by simp; ring
  map_smul' r u := by simp; ring

lemma chambers (e : ℝ) : volume (S e) = 48 * volume (D e) := by
  let A1 : Set V := {u | P e (u 3) (u 2) (u 1) (u 0) ∧ 0 < u 2}
  let A2 : Set V := {u | P e (u 3) (u 2) (u 1) (u 0) ∧ 0 < u 2 ∧ 0 < u 1}
  let A3 : Set V := {u | P e (u 3) (u 2) (u 1) (u 0) ∧ 0 < u 2 ∧ 0 < u 1 ∧ 0 < u 0}
  let A4 : Set V := {u | P e (u 3) (u 2) (u 1) (u 0) ∧ 0 < u 2 ∧ 0 < u 1 ∧ u 1 < u 0}
  let E : Set V := {u | P e (u 3) (u 2) (u 1) (u 0) ∧ 0 < u 1 ∧ u 1 < u 2 ∧ u 1 < u 0}
  let E' : Set V := {u | P e (u 3) (u 2) (u 1) (u 0) ∧ 0 < u 1 ∧ u 1 < u 2 ∧ u 2 < u 0}
  have m1 : MeasurableSet A1 := (mP e).inter (mpos 2)
  have m2 : MeasurableSet A2 := (mP e).inter ((mpos 2).inter (mpos 1))
  have m3 : MeasurableSet A3 := (mP e).inter ((mpos 2).inter ((mpos 1).inter (mpos 0)))
  have m4 : MeasurableSet A4 := (mP e).inter ((mpos 2).inter ((mpos 1).inter (mlt 1 0)))
  have mE : MeasurableSet E := (mP e).inter ((mpos 1).inter ((mlt 1 2).inter (mlt 1 0)))
  have mE' : MeasurableSet E' := (mP e).inter ((mpos 1).inter ((mlt 1 2).inter (mlt 2 0)))
  have pb : ∀ u : V, P e (-u 3) (-u 2) (u 1) (u 0) ↔ P e (u 3) (u 2) (u 1) (u 0) :=
    fun u => P_neg e _ _ _ _
  have pc : ∀ u : V, P e (-u 3) (u 2) (-u 1) (u 0) ↔ P e (u 3) (u 2) (u 1) (u 0) := by
    intro u; rw [P_bc, P_neg, P_bc]
  have pd : ∀ u : V, P e (-u 3) (u 2) (u 1) (-u 0) ↔ P e (u 3) (u 2) (u 1) (u 0) := by
    intro u; rw [P_cd]; exact (pc ![u 1, u 0, u 2, u 3]).trans (P_cd e _ _ _ _)
  have pbd : ∀ u : V, P e (u 3) (u 0) (u 1) (u 2) ↔ P e (u 3) (u 2) (u 1) (u 0) := by
    intro u; rw [P_bc, P_cd, P_bc]
  have s1 : volume (S e) = 2 * volume A1 := by
    refine half fb (fun u => by ext i; fin_cases i <;> simp [fb]) m1 (LinearMap.proj 2)
      (w := fun _ => 1) (by simp) ?_ ?_ ?_ ?_
    · intro u hu h0
      rcases lt_or_gt_of_ne h0 with h|h
      · exact Or.inr ⟨(pb u).mpr hu, by simpa [fb] using h⟩
      · exact Or.inl ⟨hu, h⟩
    · intro u hu; exact hu.1
    · intro u hu; exact (pb u).mp hu.1
    · intro u hu hu'
      have a1 : 0 < u 2 := hu.2
      have a2 : 0 < -u 2 := hu'.2
      linarith
  have s2 : volume A1 = 2 * volume A2 := by
    refine half fc (fun u => by ext i; fin_cases i <;> simp [fc]) m2 (LinearMap.proj 1)
      (w := fun _ => 1) (by simp) ?_ ?_ ?_ ?_
    · intro u hu h0
      rcases lt_or_gt_of_ne h0 with h|h
      · exact Or.inr ⟨(pc u).mpr hu.1, hu.2, by simpa [fc] using h⟩
      · exact Or.inl ⟨hu.1, hu.2, h⟩
    · intro u hu; exact ⟨hu.1, hu.2.1⟩
    · intro u hu; exact ⟨(pc u).mp hu.1, hu.2.1⟩
    · intro u hu hu'
      have a1 : 0 < u 1 := hu.2.2
      have a2 : 0 < -u 1 := hu'.2.2
      linarith
  have s3 : volume A2 = 2 * volume A3 := by
    refine half fd (fun u => by ext i; fin_cases i <;> simp [fd]) m3 (LinearMap.proj 0)
      (w := fun _ => 1) (by simp) ?_ ?_ ?_ ?_
    · intro u hu h0
      rcases lt_or_gt_of_ne h0 with h|h
      · exact Or.inr ⟨(pd u).mpr hu.1, hu.2.1, hu.2.2, by simpa [fd] using h⟩
      · exact Or.inl ⟨hu.1, hu.2.1, hu.2.2, h⟩
    · intro u hu; exact ⟨hu.1, hu.2.1, hu.2.2.1⟩
    · intro u hu; exact ⟨(pd u).mp hu.1, hu.2.1, hu.2.2.1⟩
    · intro u hu hu'
      have a1 : 0 < u 0 := hu.2.2.2
      have a2 : 0 < -u 0 := hu'.2.2.2
      linarith
  have s4 : volume A3 = 2 * volume A4 := by
    refine half scd (fun u => by ext i; fin_cases i <;> simp [scd]) m4
      (dif 0 1)
      (w := ![1,0,0,0]) (by simp [dif]) ?_ ?_ ?_ ?_
    · intro u hu h0
      have h0' : u 0 - u 1 ≠ 0 := h0
      rcases lt_or_gt_of_ne h0' with h|h
      · exact Or.inr ⟨(P_cd e _ _ _ _).mpr hu.1, hu.2.1, hu.2.2.2, sub_neg.mp h⟩
      · exact Or.inl ⟨hu.1, hu.2.1, hu.2.2.1, sub_pos.mp h⟩
    · intro u hu; exact ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.1.trans hu.2.2.2⟩
    · intro u hu
      have a1 : 0 < u 0 := hu.2.2.1
      have a2 : u 0 < u 1 := hu.2.2.2
      exact ⟨(P_cd e _ _ _ _).mp hu.1, hu.2.1, a1.trans a2, a1⟩
    · intro u hu hu'
      have a1 : u 1 < u 0 := hu.2.2.2
      have a2 : u 0 < u 1 := hu'.2.2.2
      linarith
  have s5 : volume A4 = volume (D e) + volume E := by
    have hd : Disjoint (D e) E := disjoint_left.mpr fun u hu hu' => by
      have a1 : u 2 < u 1 := hu.2.2.1
      have a2 : u 1 < u 2 := hu'.2.2.1
      linarith
    rw [← measure_union hd mE]
    apply le_antisymm
    · have : A4 ⊆ (D e ∪ E) ∪ {u | dif 2 1 u = 0} := by
        intro u hu
        rcases lt_trichotomy (u 2) (u 1) with h|h|h
        · exact Or.inl (Or.inl ⟨hu.1, hu.2.1, h, hu.2.2.2⟩)
        · exact Or.inr (sub_eq_zero.mpr h)
        · exact Or.inl (Or.inr ⟨hu.1, hu.2.2.1, h, hu.2.2.2⟩)
      refine (measure_mono this).trans ((measure_union_le _ _).trans ?_)
      rw [null_plane _ (w := ![0,0,1,0]) (by simp [dif]), add_zero]
    · refine measure_mono (union_subset ?_ ?_)
      · intro u hu; exact ⟨hu.1, hu.2.1, hu.2.1.trans hu.2.2.1, hu.2.2.2⟩
      · intro u hu; exact ⟨hu.1, hu.2.1.trans hu.2.2.1, hu.2.1, hu.2.2.2⟩
  have s6 : volume E = 2 * volume E' := by
    refine half sbd (fun u => by ext i; fin_cases i <;> simp [sbd]) mE'
      (dif 0 2)
      (w := ![1,0,0,0]) (by simp [dif]) ?_ ?_ ?_ ?_
    · intro u hu h0
      have h0' : u 0 - u 2 ≠ 0 := h0
      rcases lt_or_gt_of_ne h0' with h|h
      · exact Or.inr ⟨(pbd u).mpr hu.1, hu.2.1, hu.2.2.2, sub_neg.mp h⟩
      · exact Or.inl ⟨hu.1, hu.2.1, hu.2.2.1, sub_pos.mp h⟩
    · intro u hu; exact ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.1.trans hu.2.2.2⟩
    · intro u hu
      have a1 : u 1 < u 0 := hu.2.2.1
      have a2 : u 0 < u 2 := hu.2.2.2
      exact ⟨(pbd u).mp hu.1, hu.2.1, a1.trans a2, a1⟩
    · intro u hu hu'
      have a1 : u 2 < u 0 := hu.2.2.2
      have a2 : u 0 < u 2 := hu'.2.2.2
      linarith
  have s7 : volume E' = volume (D e) := by
    have : E' = sbc ⁻¹' (D e) := by
      ext u
      constructor
      · intro hu; exact ⟨(P_bc e _ _ _ _).mpr hu.1, hu.2.1, hu.2.2.1, hu.2.2.2⟩
      · intro hu; exact ⟨(P_bc e _ _ _ _).mp hu.1, hu.2.1, hu.2.2.1, hu.2.2.2⟩
    rw [this, vol_preimage sbc one_pos (fun u => by ext i; fin_cases i <;> simp [sbc])]
    simp
  rw [s1, s2, s3, s4, s5, s6, s7]
  ring

/-! ### Assembly -/

/-- The model region in the coordinates `(y,t,a)`. -/
def W (E β y t a : ℝ) : Prop :=
  0 < y ∧ y < 1 ∧ 0 < t ∧ t < β*y ∧ |a| ≤ E/2 ∧ |a + 2*(t*y)| ≤ E/2

lemma model {e E β : ℝ} (hE : 0 < E) (hβ : 0 < β) (h : E ≤ 2*β) :
    ∫⁻ y, ∫⁻ t, ∫⁻ a, {a | W E β y t a}.indicator (fun _ => ENNReal.ofReal e) a =
      ENNReal.ofReal e * ENNReal.ofReal (E^2/8*(Real.log (2*β/E) + 3/2)) := by
  have h1 : ∀ y t, ∫⁻ a, {a | W E β y t a}.indicator (fun _ => ENNReal.ofReal e) a =
      (Ioo (0:ℝ) 1).indicator (fun y => (Ioo 0 (β*y)).indicator
        (fun t => ENNReal.ofReal e * ENNReal.ofReal (E - 2*(t*y))) t) y := by
    intro y t
    by_cases hy : y ∈ Ioo (0:ℝ) 1
    · by_cases ht : t ∈ Ioo 0 (β*y)
      · have : {a | W E β y t a} = {a : ℝ | |a| ≤ E/2 ∧ |a + 2*(t*y)| ≤ E/2} := by
          ext a; simp only [W, mem_ofPred_eq]
          exact ⟨fun h => h.2.2.2.2, fun h => ⟨hy.1, hy.2, ht.1, ht.2, h⟩⟩
        have hm : MeasurableSet {a : ℝ | |a| ≤ E/2 ∧ |a + 2*(t*y)| ≤ E/2} :=
          ((isClosed_le (f := fun a : ℝ => |a|) (by fun_prop) continuous_const).inter
            (isClosed_le (f := fun a : ℝ => |a + 2*(t*y)|) (by fun_prop) continuous_const)).measurableSet
        rw [indicator_of_mem hy, indicator_of_mem ht, this, lintegral_indicator_const hm,
          slice_a (mul_pos ht.1 hy.1).le]
      · have : {a | W E β y t a} = ∅ := by
          ext a; simp only [W, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          exact fun h => ht ⟨h.2.2.1, h.2.2.2.1⟩
        rw [indicator_of_mem hy, indicator_of_notMem ht, this]; simp
    · have : {a | W E β y t a} = ∅ := by
        ext a; simp only [W, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h => hy ⟨h.1, h.2.1⟩
      rw [indicator_of_notMem hy, this]; simp
  simp only [h1]
  have h2 : ∀ y, ∫⁻ t, (Ioo (0:ℝ) 1).indicator (fun y => (Ioo 0 (β*y)).indicator
        (fun t => ENNReal.ofReal e * ENNReal.ofReal (E - 2*(t*y))) t) y =
      (Ioo (0:ℝ) 1).indicator (fun y => ENNReal.ofReal e *
        ∫⁻ t in Ioo 0 (β*y), ENNReal.ofReal (E - 2*(t*y))) y := by
    intro y
    by_cases hy : y ∈ Ioo (0:ℝ) 1
    · simp only [indicator_of_mem hy]
      rw [lintegral_indicator measurableSet_Ioo, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    · simp only [indicator_of_notMem hy, lintegral_zero]
  simp only [h2]
  rw [lintegral_indicator measurableSet_Ioo, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    leading hE hβ h]

lemma vol_D (e : ℝ) : volume (D e) = ENNReal.ofReal (1/2) * ∫⁻ y, ∫⁻ t, ∫⁻ a,
    ∫⁻ s in Ioi (0:ℝ), (D e).indicator 1
      ![√(s / (1 + y^2)), √(s / (1 + y^2)) * y, (1 + y^2) * t, a] := by
  have hv : Measurable fun p : ℝ × ℝ × ℝ × ℝ => (![p.1, p.2.1, p.2.2.1, p.2.2.2] : V) := by
    refine measurable_pi_iff.mpr fun i => ?_
    fin_cases i
    · exact measurable_fst
    · exact measurable_snd.fst
    · exact measurable_snd.snd.fst
    · exact measurable_snd.snd.snd
  have hf : Measurable fun p : ℝ × ℝ × ℝ × ℝ =>
      (D e).indicator (1 : V → ℝ≥0∞) ![p.1, p.2.1, p.2.2.1, p.2.2.2] :=
    (measurable_one.indicator (measurable_D e)).comp hv
  rw [volume_iterated (measurable_D e), ← coord hf, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun d => ?_
  by_cases hd : d ∈ Ioi (0:ℝ)
  · rw [indicator_of_mem hd]
  · rw [indicator_of_notMem hd]
    have : ∀ c b a, (D e).indicator (1 : V → ℝ≥0∞) ![d, c, b, a] = 0 := by
      intro c b a
      refine indicator_of_notMem ?_ _
      intro h
      have h1 : 0 < b := h.2.1
      have h2 : b < c := h.2.2.1
      have h3 : c < d := h.2.2.2
      exact hd (h1.trans (h2.trans h3))
    simp [this]

lemma mem_D {e y t a s : ℝ} (hs : 0 < s) :
    ![√(s / (1 + y^2)), √(s / (1 + y^2)) * y, (1 + y^2) * t, a] ∈ D e ↔
      0 < y ∧ y < 1 ∧ 0 < t ∧ |a| ≤ e/2 ∧ |a^2 + ((1+y^2)*t)^2 + s - 1/3| ≤ e/2 ∧
      |3*a*(a^2 + ((1+y^2)*t)^2 + s) - 2*a^3 + 6*(t*y*s)| ≤ e/2 ∧
      (1+y^2)^3*t^2 < y^2*s := by
  have hy : 0 < 1 + y^2 := by positivity
  obtain ⟨r, hr⟩ : ∃ r, r = √(s / (1 + y^2)) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.mpr (div_pos hs hy)
  have hr2 : r^2*(1+y^2) = s := by
    rw [hr, Real.sq_sqrt (div_pos hs hy).le]; field_simp
  rw [← hr]
  have e1 : a^2 + ((1+y^2)*t)^2 + (r*y)^2 + r^2 = a^2 + ((1+y^2)*t)^2 + s := by rw [← hr2]; ring
  have e2 : (1+y^2)*t*(r*y)*r = t*y*s := by rw [← hr2]; ring
  have e3 : (1+y^2)*(r*y)^2 = y^2*s := by rw [← hr2]; ring
  have e4 : (1+y^2)*((1+y^2)*t)^2 = (1+y^2)^3*t^2 := by ring
  have hD : ![r, r * y, (1 + y^2) * t, a] ∈ D e ↔ P e a ((1+y^2)*t) (r*y) r ∧
      0 < (1+y^2)*t ∧ (1+y^2)*t < r*y ∧ r*y < r := Iff.rfl
  rw [hD, P, e1, e2]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
    have hb : ((1+y^2)*t)^2 < (r*y)^2 := pow_lt_pow_left₀ h5 h4.le two_ne_zero
    refine ⟨pos_of_mul_pos_right (h4.trans h5) hr0.le, ?_, pos_of_mul_pos_right h4 hy.le,
      h1, h2, h3, ?_⟩
    · exact lt_of_mul_lt_mul_left (by linarith) hr0.le
    · rw [← e3, ← e4]; exact mul_lt_mul_of_pos_left hb hy
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨⟨h4, h5, h6⟩, mul_pos hy h3, ?_, ?_⟩
    · rw [← e3, ← e4] at h7
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (lt_of_mul_lt_mul_left h7 hy.le)
    · exact mul_lt_of_lt_one_right hr0 h2

lemma vol_window (e k : ℝ) : volume {s : ℝ | |k + s - 1/3| ≤ e/2} = ENNReal.ofReal e := by
  have : {s : ℝ | |k + s - 1/3| ≤ e/2} = Icc (1/3 - k - e/2) (1/3 - k + e/2) := by
    ext s; simp only [mem_ofPred_eq, abs_le, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [this, Real.volume_Icc]; congr 1; ring

lemma measurable_window (e k : ℝ) : MeasurableSet {s : ℝ | |k + s - 1/3| ≤ e/2} :=
  (isClosed_le (f := fun s : ℝ => |k + s - 1/3|) (by fun_prop) continuous_const).measurableSet

lemma root_lt {β k t y : ℝ} (hβ : 0 < β) (hy : 0 < y) (hb : β^2 = 1/3*k^2)
    (h : t^2 < y^2*(1/3*k^2)) : t < β*y := by
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [mul_pow, hb]; linarith

lemma root_le {β k t y : ℝ} (ht : 0 < t) (hb : β^2 = 1/3*k^2)
    (h : t < β*y) : t^2 ≤ y^2*(1/3*k^2) := by
  have := pow_le_pow_left₀ ht.le h.le 2
  rw [mul_pow, hb] at this; linarith

lemma inner_upper {e β y t a : ℝ} (he0 : 0 < e) (he : e ≤ 1/100) (hβ : 0 < β)
    (hb : β^2 = 1/3*(1+e)^2) :
    ∫⁻ s in Ioi (0:ℝ), (D e).indicator (1 : V → ℝ≥0∞)
        ![√(s / (1 + y^2)), √(s / (1 + y^2)) * y, (1 + y^2) * t, a] ≤
      {a | W (e*(1+25*e)) β y t a}.indicator (fun _ => ENNReal.ofReal e) a := by
  by_cases hW : W (e*(1+25*e)) β y t a
  · rw [indicator_of_mem (show a ∈ {a | W (e*(1+25*e)) β y t a} from hW),
      ← vol_window e (a^2 + ((1+y^2)*t)^2),
      ← lintegral_indicator_one (measurable_window _ _)]
    refine (setLIntegral_mono' measurableSet_Ioi ?_).trans (setLIntegral_le_lintegral _ _)
    intro s hs
    by_cases hm : ![√(s / (1 + y^2)), √(s / (1 + y^2)) * y, (1 + y^2) * t, a] ∈ D e
    · have := ((mem_D hs).mp hm).2.2.2.2.1
      rw [indicator_of_mem hm, indicator_of_mem
        (show s ∈ {s : ℝ | |a^2 + ((1+y^2)*t)^2 + s - 1/3| ≤ e/2} from this)]
      rfl
    · rw [indicator_of_notMem hm]; exact zero_le
  · rw [indicator_of_notMem (show a ∉ {a | W (e*(1+25*e)) β y t a} from hW)]
    rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi]
    · simp
    · intro s hs
      refine indicator_of_notMem ?_ _
      intro hm
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := (mem_D hs).mp hm
      obtain ⟨k1, k2⟩ := upper he0 he h1 h2 h3 h4 h5 h6 h7
      refine hW ⟨h1, h2, h3, root_lt hβ h1 hb k2, h4.trans ?_, k1⟩
      linarith [mul_pos he0 he0]

lemma inner_lower {e β y t a : ℝ} (he0 : 0 < e) (he : e ≤ 1/100)
    (hb : β^2 = 1/3*(1-10*e)^2) :
    {a | W (e*(1-25*e)) β y t a}.indicator (fun _ => ENNReal.ofReal e) a ≤
    ∫⁻ s in Ioi (0:ℝ), (D e).indicator (1 : V → ℝ≥0∞)
        ![√(s / (1 + y^2)), √(s / (1 + y^2)) * y, (1 + y^2) * t, a] := by
  by_cases hW : W (e*(1-25*e)) β y t a
  · rw [indicator_of_mem (show a ∈ {a | W (e*(1-25*e)) β y t a} from hW),
      ← vol_window e (a^2 + ((1+y^2)*t)^2),
      ← lintegral_indicator_one (measurable_window _ _), ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_mono fun s => ?_
    by_cases hs : s ∈ {s : ℝ | |a^2 + ((1+y^2)*t)^2 + s - 1/3| ≤ e/2}
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hW
      obtain ⟨k0, k1, k2, k3⟩ := lower he0 he h1 h2 h3 h5 h6 (root_le h3 hb h4) hs
      have hm : ![√(s / (1 + y^2)), √(s / (1 + y^2)) * y, (1 + y^2) * t, a] ∈ D e :=
        (mem_D k0).mpr ⟨h1, h2, h3, k1, hs, k2, k3⟩
      simp only
      rw [indicator_of_mem hs, indicator_of_mem (show s ∈ Ioi (0:ℝ) from k0), indicator_of_mem hm]
      rfl
    · simp only
      rw [indicator_of_notMem hs]; exact zero_le
  · rw [indicator_of_notMem (show a ∉ {a | W (e*(1-25*e)) β y t a} from hW)]
    exact zero_le

/-- `log(1/ε) + log(2/√3) + 3/2`. -/
noncomputable def lam (e : ℝ) : ℝ := Real.log (1/e) + Real.log (2/√3) + 3/2

lemma beta_facts : 0 < √(1/3:ℝ) ∧ √(1/3:ℝ)^2 = 1/3 ∧ 2*√(1/3:ℝ) = 2/√3 ∧ 1 ≤ 2/√3 := by
  refine ⟨Real.sqrt_pos.mpr (by norm_num), Real.sq_sqrt (by norm_num), ?_, ?_⟩
  · rw [Real.sqrt_div zero_le_one, Real.sqrt_one]; ring
  · rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)), one_mul]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

lemma lam_pos {e : ℝ} (he0 : 0 < e) (he : e ≤ 1/100) : 0 < lam e := by
  have h1 : 0 ≤ Real.log (1/e) := Real.log_nonneg (by rw [le_div_iff₀ he0]; linarith)
  have h2 : 0 ≤ Real.log (2/√3) := Real.log_nonneg beta_facts.2.2.2
  unfold lam; linarith

lemma volS_upper {e : ℝ} (he0 : 0 < e) (he : e ≤ 1/100) :
    volume (S e) ≤ ENNReal.ofReal (3*e^3*(1+25*e)^2*lam e) := by
  obtain ⟨b0, b2, b3, b4⟩ := beta_facts
  set β := √(1/3:ℝ)*(1+e) with hβ
  have hβ0 : 0 < β := by positivity
  have hb : β^2 = 1/3*(1+e)^2 := by rw [hβ, mul_pow, b2]
  have hE : 0 < e*(1+25*e) := by positivity
  have h2β : 2*β = 2/√3*(1+e) := by rw [hβ, ← b3]; ring
  have hEβ : e*(1+25*e) ≤ 2*β := by
    rw [h2β]
    have : 1*1 ≤ 2/√3*(1+e) := mul_le_mul b4 (by linarith) zero_le_one (by positivity)
    have h2 : e*(1+25*e) ≤ 1/100*(1+25*e) := mul_le_mul_of_nonneg_right he (by linarith)
    linarith
  have hlog : Real.log (2*β/(e*(1+25*e))) ≤ Real.log (1/e) + Real.log (2/√3) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    rw [h2β, div_le_iff₀ hE]
    have : 1/e*(2/√3)*(e*(1+25*e)) = 2/√3*(1+25*e) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hI : ∫⁻ y, ∫⁻ t, ∫⁻ a, ∫⁻ s in Ioi (0:ℝ), (D e).indicator (1 : V → ℝ≥0∞)
        ![√(s / (1 + y^2)), √(s / (1 + y^2)) * y, (1 + y^2) * t, a] ≤
      ∫⁻ y, ∫⁻ t, ∫⁻ a, {a | W (e*(1+25*e)) β y t a}.indicator (fun _ => ENNReal.ofReal e) a :=
    lintegral_mono fun _ => lintegral_mono fun _ => lintegral_mono fun _ =>
      inner_upper he0 he hβ0 hb
  rw [model hE hβ0 hEβ] at hI
  rw [chambers, vol_D]
  calc 48 * (ENNReal.ofReal (1/2) * _) ≤ 48 * (ENNReal.ofReal (1/2) * _) :=
        mul_le_mul_right (mul_le_mul_right hI _) _
    _ = ENNReal.ofReal (3*e*(e*(1+25*e))^2*(Real.log (2*β/(e*(1+25*e))) + 3/2)) := by
        rw [show (48:ℝ≥0∞) = ENNReal.ofReal 48 by simp, ← ENNReal.ofReal_mul he0.le,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 : 3*e^3*(1+25*e)^2*lam e = 3*e*(e*(1+25*e))^2*lam e := by ring
        rw [h3]
        exact mul_le_mul_of_nonneg_left (by unfold lam; linarith) (by positivity)

lemma volS_lower {e : ℝ} (he0 : 0 < e) (he : e ≤ 1/100) :
    ENNReal.ofReal (3*e^3*(1-25*e)^2*lam e) ≤ volume (S e) := by
  obtain ⟨b0, b2, b3, b4⟩ := beta_facts
  set β := √(1/3:ℝ)*(1-10*e) with hβ
  have h10 : 0 < 1-10*e := by linarith
  have h25 : 0 < 1-25*e := by linarith
  have hβ0 : 0 < β := by positivity
  have hb : β^2 = 1/3*(1-10*e)^2 := by rw [hβ, mul_pow, b2]
  have hE : 0 < e*(1-25*e) := by positivity
  have h2β : 2*β = 2/√3*(1-10*e) := by rw [hβ, ← b3]; ring
  have hEβ : e*(1-25*e) ≤ 2*β := by
    rw [h2β]
    have : 1*(1-10*e) ≤ 2/√3*(1-10*e) := mul_le_mul_of_nonneg_right b4 h10.le
    have h2 : e*(1-25*e) ≤ e*1 := mul_le_mul_of_nonneg_left (by linarith) he0.le
    linarith
  have hlog : Real.log (1/e) + Real.log (2/√3) ≤ Real.log (2*β/(e*(1-25*e))) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    rw [h2β, le_div_iff₀ hE]
    have : 1/e*(2/√3)*(e*(1-25*e)) = 2/√3*(1-25*e) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hI : ∫⁻ y, ∫⁻ t, ∫⁻ a, {a | W (e*(1-25*e)) β y t a}.indicator
        (fun _ => ENNReal.ofReal e) a ≤
      ∫⁻ y, ∫⁻ t, ∫⁻ a, ∫⁻ s in Ioi (0:ℝ), (D e).indicator (1 : V → ℝ≥0∞)
        ![√(s / (1 + y^2)), √(s / (1 + y^2)) * y, (1 + y^2) * t, a] :=
    lintegral_mono fun _ => lintegral_mono fun _ => lintegral_mono fun _ =>
      inner_lower he0 he hb
  rw [model hE hβ0 hEβ] at hI
  rw [chambers, vol_D]
  calc ENNReal.ofReal (3*e^3*(1-25*e)^2*lam e)
      ≤ ENNReal.ofReal (3*e*(e*(1-25*e))^2*(Real.log (2*β/(e*(1-25*e))) + 3/2)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 : 3*e^3*(1-25*e)^2*lam e = 3*e*(e*(1-25*e))^2*lam e := by ring
        rw [h3]
        exact mul_le_mul_of_nonneg_left (by unfold lam; linarith) (by positivity)
    _ = 48 * (ENNReal.ofReal (1/2) * (ENNReal.ofReal e * ENNReal.ofReal
          ((e*(1-25*e))^2/8*(Real.log (2*β/(e*(1-25*e))) + 3/2)))) := by
        rw [show (48:ℝ≥0∞) = ENNReal.ofReal 48 by simp, ← ENNReal.ofReal_mul he0.le,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring
    _ ≤ _ := mul_le_mul_right (mul_le_mul_right hI _) _

/-! ### The probability -/

/-- The uniform probability measure on `[-1,1]`. -/
noncomputable def unif : Measure ℝ := ProbabilityTheory.cond volume (Icc (-1) 1)

instance : IsProbabilityMeasure unif :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite (by simp) (by simp)

lemma unif_eq : unif = (ENNReal.ofReal (1/2)) • volume.restrict (Icc (-1:ℝ) 1) := by
  unfold unif ProbabilityTheory.cond
  congr 1
  rw [Real.volume_Icc, one_div, ENNReal.ofReal_inv_of_pos two_pos]
  norm_num

lemma moment (k : ℕ) : ∫ z, z^k ∂unif = (1 - (-1)^(k+1))/(2*(k+1)) := by
  have hk : (k:ℝ)+1 ≠ 0 := by positivity
  rw [unif_eq, integral_smul_measure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z : ℝ => z^(k+1)/(k+1))]
  · rw [ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    field_simp
    simp
  · intro x _
    have := ((hasDerivAt_id' x).pow (k+1)).div_const ((k:ℝ)+1)
    refine this.congr_deriv ?_
    simp
    field_simp
  · exact (by fun_prop : Continuous fun z : ℝ => z^k).intervalIntegrable _ _

/-- Four independent uniform nodes match the moments of orders `1,2,3` of the
uniform law on `[-1,1]` up to `ε/√4`. -/
def Match (e : ℝ) : Set (Fin 4 → ℝ) :=
  {x | ∀ k ∈ Finset.Icc 1 3, |(∑ i, x i ^ k)/4 - ∫ z, z^k ∂unif| ≤ e/√4}

/-- Peled's probability `p_{4,3,ε}` for the uniform law on `[-1,1]`. -/
noncomputable def p (e : ℝ) : ℝ := (Measure.pi fun _ : Fin 4 => unif).real (Match e)

lemma mem_Match {e : ℝ} {x : Fin 4 → ℝ} : x ∈ Match e ↔
    |(x 0 + x 1 + x 2 + x 3)/4| ≤ e/2 ∧ |(x 0^2 + x 1^2 + x 2^2 + x 3^2)/4 - 1/3| ≤ e/2 ∧
      |(x 0^3 + x 1^3 + x 2^3 + x 3^3)/4| ≤ e/2 := by
  have h4 : √(4:ℝ) = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have hI : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  simp only [Match, mem_ofPred_eq, hI, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
    forall_eq, moment, h4, Fin.sum_univ_four]
  norm_num

lemma measurable_Match (e : ℝ) : MeasurableSet (Match e) := by
  have h1 : IsClosed {x : V | |(x 0 + x 1 + x 2 + x 3)/4| ≤ e/2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have h2 : IsClosed {x : V | |(x 0^2 + x 1^2 + x 2^2 + x 3^2)/4 - 1/3| ≤ e/2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have h3 : IsClosed {x : V | |(x 0^3 + x 1^3 + x 2^3 + x 3^3)/4| ≤ e/2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have : Match e = {x : V | |(x 0 + x 1 + x 2 + x 3)/4| ≤ e/2} ∩
      ({x : V | |(x 0^2 + x 1^2 + x 2^2 + x 3^2)/4 - 1/3| ≤ e/2} ∩
        {x : V | |(x 0^3 + x 1^3 + x 2^3 + x 3^3)/4| ≤ e/2}) := by
    ext x; exact mem_Match
  rw [this]
  exact (h1.inter (h2.inter h3)).measurableSet

/-- the closed cube -/
def Q : Set V := Set.pi univ fun _ => Icc (-1:ℝ) 1

lemma pi_unif : (Measure.pi fun _ : Fin 4 => unif) =
    (ENNReal.ofReal (1/16)) • volume.restrict Q := by
  refine (Measure.pi_eq fun s hs => ?_)
  rw [smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs), Q, ← pi_inter_distrib,
    volume_pi_pi]
  simp only [unif_eq, smul_apply, Measure.restrict_apply (hs _), smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by norm_num)]
  norm_num

/-- After the linear change of variables the cube constraint disappears. -/
lemma preimage_N {e : ℝ} (he : e ≤ 1/100) : N ⁻¹' (Match e ∩ Q) = S e := by
  ext u
  have n0 : N u 0 = u 0-u 1-u 2+u 3 := rfl
  have n1 : N u 1 = -u 0+u 1-u 2+u 3 := rfl
  have n2 : N u 2 = -u 0-u 1+u 2+u 3 := rfl
  have n3 : N u 3 = u 0+u 1+u 2+u 3 := rfl
  have e1 : (N u 0 + N u 1 + N u 2 + N u 3)/4 = u 3 := by rw [n0,n1,n2,n3]; ring
  have e2 : (N u 0^2 + N u 1^2 + N u 2^2 + N u 3^2)/4 = u 3^2+u 2^2+u 1^2+u 0^2 := by
    rw [n0,n1,n2,n3]; ring
  have e3 : (N u 0^3 + N u 1^3 + N u 2^3 + N u 3^3)/4 =
      3*u 3*(u 3^2+u 2^2+u 1^2+u 0^2)-2*u 3^3+6*(u 2*u 1*u 0) := by
    rw [n0,n1,n2,n3]; ring
  have hM : N u ∈ Match e ↔ u ∈ S e := by rw [mem_Match, e1, e2, e3]; rfl
  constructor
  · intro h; exact hM.mp h.1
  · intro h
    refine ⟨hM.mpr h, ?_⟩
    have hs := support he h.1 h.2.1 h.2.2
    have a0 := abs_le.mp (le_refl |u 0|)
    have a1 := abs_le.mp (le_refl |u 1|)
    have a2 := abs_le.mp (le_refl |u 2|)
    have a3 := abs_le.mp (le_refl |u 3|)
    intro i _
    fin_cases i
    · change N u 0 ∈ _; rw [n0]; constructor <;> linarith
    · change N u 1 ∈ _; rw [n1]; constructor <;> linarith
    · change N u 2 ∈ _; rw [n2]; constructor <;> linarith
    · change N u 3 ∈ _; rw [n3]; constructor <;> linarith

lemma p_eq {e : ℝ} (he : e ≤ 1/100) : p e = (volume (S e)).toReal := by
  unfold p Measure.real
  rw [pi_unif, smul_apply, Measure.restrict_apply (measurable_Match e), ← preimage_N he,
    vol_preimage N (by norm_num : (0:ℝ) < 4) N_sq, smul_eq_mul]
  norm_num

/-- **Main theorem.** Two-sided bounds with the exact constant, for every `0 < ε ≤ 1/100`. -/
theorem four_nodes {e : ℝ} (he0 : 0 < e) (he : e ≤ 1/100) :
    3*e^3*(1-25*e)^2*(Real.log (1/e) + Real.log (2/√3) + 3/2) ≤ p e ∧
    p e ≤ 3*e^3*(1+25*e)^2*(Real.log (1/e) + Real.log (2/√3) + 3/2) := by
  have hl := lam_pos he0 he
  have hu := volS_upper he0 he
  have hd := volS_lower he0 he
  have hfin : volume (S e) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  rw [p_eq he]
  constructor
  · exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hd
  · exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity) hl.le) hu

/-- Additive form of the error. -/
theorem four_nodes_error {e : ℝ} (he0 : 0 < e) (he : e ≤ 1/100) :
    |p e - 3*e^3*(Real.log (1/e) + Real.log (2/√3) + 3/2)| ≤
      170*e^4*(Real.log (1/e) + Real.log (2/√3) + 3/2) := by
  obtain ⟨h1, h2⟩ := four_nodes he0 he
  have hl := lam_pos he0 he
  unfold lam at hl
  set l := Real.log (1/e) + Real.log (2/√3) + 3/2
  have h3 : 0 < e^3*l := by positivity
  have h4 : 0 ≤ e^3*l*e*(1/100-e) := mul_nonneg (by positivity) (by linarith)
  have h5 : 0 ≤ e^3*l*e*e := by positivity
  rw [abs_le]
  constructor
  · linarith [show 3*e^3*(1-25*e)^2*l = 3*e^3*l - 150*(e^3*l*e) + 1875*(e^3*l*e*e) by ring,
      show 170*e^4*l = 170*(e^3*l*e) by ring, mul_pos h3 he0]
  · linarith [show 3*e^3*(1+25*e)^2*l = 3*e^3*l + 150*(e^3*l*e) + 1875*(e^3*l*e*e) by ring,
      show 170*e^4*l = 170*(e^3*l*e) by ring, mul_pos h3 he0,
      show e^3*l*e*(1/100-e) = 1/100*(e^3*l*e) - e^3*l*e*e by ring]

open Filter Topology Asymptotics

/-- The asymptotic expansion with remainder `O(ε⁴ log(1/ε))`. -/
theorem four_nodes_isBigO :
    (fun e => p e - 3*e^3*(Real.log (1/e) + Real.log (2/√3) + 3/2)) =O[𝓝[>] 0]
      fun e => e^4*Real.log (1/e) := by
  refine IsBigO.of_bound 340 ?_
  have h0 : ∀ᶠ e : ℝ in 𝓝[>] 0, e ∈ Ioo (0:ℝ) (1/100) :=
    Ioo_mem_nhdsGT (by norm_num)
  have h1 : Tendsto (fun e : ℝ => Real.log (1/e)) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  filter_upwards [h0, h1.eventually_ge_atTop (Real.log (2/√3) + 3/2)] with e he hL
  have h2 : 0 ≤ Real.log (2/√3) := Real.log_nonneg beta_facts.2.2.2
  have h3 : 0 ≤ Real.log (1/e) := by linarith
  have h4 : 0 < e^4 := pow_pos he.1 4
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h4.le h3)]
  refine (four_nodes_error he.1 he.2.le).trans ?_
  have := mul_le_mul_of_nonneg_left hL h4.le
  linarith [show 170*e^4*(Real.log (1/e) + Real.log (2/√3) + 3/2) =
    170*(e^4*Real.log (1/e)) + 170*(e^4*(Real.log (2/√3) + 3/2)) by ring]

/-- The second-order constant as a limit. -/
theorem four_nodes_limit :
    Tendsto (fun e => p e/(3*e^3) - Real.log (1/e)) (𝓝[>] 0) (𝓝 (Real.log (2/√3) + 3/2)) := by
  have hz : Tendsto (fun e : ℝ => 57*(e*(Real.log (1/e) + Real.log (2/√3) + 3/2))) (𝓝[>] 0) (𝓝 0) := by
    have a1 : Tendsto (fun e : ℝ => Real.log e * e) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    have a2 : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have := ((a2.mul_const (Real.log (2/√3) + 3/2)).sub a1).const_mul 57
    rw [zero_mul, sub_zero, mul_zero] at this
    refine this.congr fun e => ?_
    rw [one_div, Real.log_inv]; ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
  have h0 : ∀ᶠ e : ℝ in 𝓝[>] 0, e ∈ Ioo (0:ℝ) (1/100) := Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [h0] with e he
  have h3 : 0 < 3*e^3 := by have := he.1; positivity
  have he0 := he.1
  have hl := lam_pos he.1 he.2.le
  unfold lam at hl
  have := four_nodes_error he.1 he.2.le
  have e1 : p e/(3*e^3) - Real.log (1/e) - (Real.log (2/√3) + 3/2) =
      (p e - 3*e^3*(Real.log (1/e) + Real.log (2/√3) + 3/2))/(3*e^3) := by
    field_simp; ring
  rw [e1, Real.norm_eq_abs, abs_div, abs_of_pos h3, div_le_iff₀ h3]
  refine this.trans ?_
  have h5 : 0 ≤ e^4*(Real.log (1/e) + Real.log (2/√3) + 3/2) := by positivity
  linarith [show 57*(e*(Real.log (1/e) + Real.log (2/√3) + 3/2))*(3*e^3) =
    171*(e^4*(Real.log (1/e) + Real.log (2/√3) + 3/2)) by ring]

/-- The leading order is `3 ε³ log(1/ε)`, not a constant times `ε³`. -/
theorem four_nodes_leading :
    Tendsto (fun e => p e/(e^3*Real.log (1/e))) (𝓝[>] 0) (𝓝 3) := by
  have h1 : Tendsto (fun e : ℝ => Real.log (1/e)) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have h2 := ((four_nodes_limit.mul (tendsto_inv_atTop_zero.comp h1)).const_add 1).const_mul 3
  rw [mul_zero, add_zero, mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin, h1.eventually_gt_atTop 0] with e he hL
  have he' : 0 < e := he
  simp only [Function.comp]
  field_simp
  ring

/-- Consequently `p ε / ε³ → ∞`: the empirical moment vector of four nodes has no density that is
bounded near the target. -/
theorem four_nodes_unbounded : Tendsto (fun e => p e/e^3) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun e : ℝ => Real.log (1/e)) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  refine (four_nodes_leading.pos_mul_atTop three_pos h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin, h1.eventually_gt_atTop 0] with e he hL
  have he' : 0 < e := he
  field_simp

/-- The same probability as an elementary four-dimensional volume divided by `16`. -/
theorem p_volume (e : ℝ) : p e = (volume {x : Fin 4 → ℝ | (∀ i, -1 ≤ x i ∧ x i ≤ 1) ∧
    |(x 0 + x 1 + x 2 + x 3)/4| ≤ e/2 ∧ |(x 0^2 + x 1^2 + x 2^2 + x 3^2)/4 - 1/3| ≤ e/2 ∧
    |(x 0^3 + x 1^3 + x 2^3 + x 3^3)/4| ≤ e/2}).toReal/16 := by
  have : {x : Fin 4 → ℝ | (∀ i, -1 ≤ x i ∧ x i ≤ 1) ∧
      |(x 0 + x 1 + x 2 + x 3)/4| ≤ e/2 ∧ |(x 0^2 + x 1^2 + x 2^2 + x 3^2)/4 - 1/3| ≤ e/2 ∧
      |(x 0^3 + x 1^3 + x 2^3 + x 3^3)/4| ≤ e/2} = Match e ∩ Q := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨mem_Match.mpr h2, fun i _ => h1 i⟩
    · rintro ⟨h1, h2⟩; exact ⟨fun i => h2 i (mem_univ i), mem_Match.mp h1⟩
  rw [this]
  unfold p Measure.real
  rw [pi_unif, smul_apply, Measure.restrict_apply (measurable_Match e), smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
  ring

/-- Four numbers with sum zero have third power sum zero exactly when they split into two
opposite pairs. So the exact solutions are the sets `{±u, ±v}` with `u² + v² = 2/3`. -/
theorem opposite_pairs {x0 x1 x2 x3 : ℝ} (h : x0 + x1 + x2 + x3 = 0) :
    x0^3 + x1^3 + x2^3 + x3^3 = 0 ↔
      (x0 = -x1 ∧ x2 = -x3) ∨ (x0 = -x2 ∧ x1 = -x3) ∨ (x0 = -x3 ∧ x1 = -x2) := by
  have h3 : x3 = -(x0 + x1 + x2) := by linarith
  have key : x0^3 + x1^3 + x2^3 + x3^3 = 3*((x0 + x1)*((x0 + x2)*(x0 + x3))) := by
    rw [h3]; ring
  rw [key]
  constructor
  · intro hk
    have hk' : (x0 + x1)*((x0 + x2)*(x0 + x3)) = 0 := by linarith
    rcases mul_eq_zero.mp hk' with h1 | h1
    · exact Or.inl ⟨by linarith, by linarith⟩
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
      · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
  · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
    · rw [show x0 + x1 = 0 by linarith]; ring
    · rw [show x0 + x2 = 0 by linarith]; ring
    · rw [show x0 + x3 = 0 by linarith]; ring

end OAMD.FourNodes
