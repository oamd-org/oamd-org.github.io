import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
open Real MeasureTheory
open scoped RealInnerProductSpace
/-!
# The variance of the width of zonotopes (a conjecture of J. Linhart, 1988)

The proof has three parts.
* The mean of `|⟪u,x⟫| |⟪v,x⟫|` over a uniform random direction `x` is `2/(π d) ‖u‖ ‖v‖ h(ρ)`, where `ρ` is the cosine of
  the angle between `u` and `v` and `h ρ = √(1-ρ²) + ρ arcsin ρ` (`IsUniform.pair`).
* `h` lies above its tangent, as a function of `ρ²` (`tangent`).
* Two applications of the Cauchy-Schwarz inequality, one for the directions and one for the lengths, written as exact
  sums of squares (`fr_dev`, `len_dev`, `energy`).
-/
namespace OAMD.Linhart

/-- `h ρ = √(1-ρ²) + ρ arcsin ρ` -/
noncomputable def h (ρ : ℝ) : ℝ := √(1 - ρ^2) + ρ * arcsin ρ

lemma h_neg (ρ : ℝ) : h (-ρ) = h ρ := by simp [h, arcsin_neg]

lemma h_one : h 1 = π/2 := by simp [h]

lemma h_cos {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ π/2) : h (cos α) = sin α + (π/2 - α) * cos α := by
  unfold h
  have hs := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  rw [arcsin_eq_pi_div_two_sub_arccos, arccos_cos h0 (by linarith [pi_pos]),
    show 1 - cos α^2 = sin α^2 by linarith [sin_sq_add_cos_sq α], sqrt_sq hs]; ring

lemma prim (α a b : ℝ) : ∫ θ in a..b, cos θ * cos (θ + α)
    = (sin (2*b+α)/4 + b * cos α/2) - (sin (2*a+α)/4 + a * cos α/2) := by
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun θ => sin (2*θ+α)/4 + θ * cos α/2) (cos x * cos (x+α)) x := by
    intro x _
    have h1 : HasDerivAt (fun θ : ℝ => 2*θ+α) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul 2).add_const α
    have h2 := (h1.sin.div_const 4).add (((hasDerivAt_id x).mul_const (cos α)).div_const 2)
    have e1 : cos (2*x+α) = cos x * cos (x+α) - sin x * sin (x+α) := by rw [← cos_add]; ring_nf
    have e2 : cos α = cos (x+α) * cos x + sin (x+α) * sin x := by rw [← cos_sub]; ring_nf
    have e3 : cos x * cos (x+α) = cos (2*x+α) * 2 / 4 + 1 * cos α / 2 := by rw [e1, e2]; ring
    rw [e3]; exact h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]

lemma int_half {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ π/2) :
    ∫ θ in (-(π/2))..(π/2), |cos θ * cos (θ + α)| = h (cos α) := by
  have hp := pi_pos
  have hc : Continuous (fun θ => |cos θ * cos (θ + α)|) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π/2 - α)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have e1 : ∫ θ in (-(π/2))..(π/2-α), |cos θ * cos (θ + α)| = ∫ θ in (-(π/2))..(π/2-α), cos θ * cos (θ + α) := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by linarith)] at hθ
    exact abs_of_nonneg (mul_nonneg (cos_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2]⟩)
      (cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2]⟩))
  have e2 : ∫ θ in (π/2-α)..(π/2), |cos θ * cos (θ + α)| = ∫ θ in (π/2-α)..(π/2), -(cos θ * cos (θ + α)) := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by linarith)] at hθ
    exact abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩)
      (cos_nonpos_of_pi_div_two_le_of_le (by linarith [hθ.1]) (by linarith [hθ.2])))
  rw [e1, e2, intervalIntegral.integral_neg, prim, prim, h_cos h0 h1]
  have a1 : sin (2*(π/2-α)+α) = sin α := by rw [show 2*(π/2-α)+α = π - α by ring, sin_pi_sub]
  have a2 : sin (2*(π/2)+α) = - sin α := by rw [show 2*(π/2)+α = α + π by ring, sin_add_pi]
  have a3 : sin (2*(-(π/2))+α) = - sin α := by rw [show 2*(-(π/2))+α = α - π by ring, sin_sub_pi]
  rw [a1, a2, a3]; ring

lemma per (α : ℝ) : Function.Periodic (fun θ => |cos θ * cos (θ + α)|) π := by
  intro θ
  simp only [show θ + π + α = (θ + α) + π by ring, cos_add_pi]; congr 1; ring

lemma int_pi {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ π/2) (ψ : ℝ) :
    ∫ φ in (0:ℝ)..π, |cos (φ - ψ) * cos (φ - ψ + α)| = h (cos α) := by
  rw [intervalIntegral.integral_comp_sub_right (fun θ => |cos θ * cos (θ + α)|) ψ]
  have := (per α).intervalIntegral_add_eq (0 - ψ) (-(π/2))
  rw [show 0 - ψ + π = π - ψ by ring, show -(π/2) + π = π/2 by ring] at this
  rw [this, int_half h0 h1]

/-- the integral over the rotations of one plane by the angles from `0` to `π` -/
lemma plane {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ π/2) (A B : ℝ) :
    ∫ φ in (0:ℝ)..π, |cos φ * A + sin φ * B| *
      |cos α * (cos φ * A + sin φ * B) + sin α * (-sin φ * A + cos φ * B)| = (A^2+B^2) * h (cos α) := by
  obtain ⟨r, ψ, hA, hB⟩ : ∃ r ψ : ℝ, A = r * cos ψ ∧ B = r * sin ψ :=
    ⟨‖(⟨A, B⟩ : ℂ)‖, Complex.arg ⟨A, B⟩, (Complex.norm_mul_cos_arg ⟨A, B⟩).symm, (Complex.norm_mul_sin_arg ⟨A, B⟩).symm⟩
  have e : ∀ φ, |cos φ * A + sin φ * B| *
      |cos α * (cos φ * A + sin φ * B) + sin α * (-sin φ * A + cos φ * B)|
      = r^2 * |cos (φ - ψ) * cos (φ - ψ + α)| := by
    intro φ
    have x1 : cos φ * A + sin φ * B = r * cos (φ - ψ) := by rw [cos_sub, hA, hB]; ring
    have x2 : -sin φ * A + cos φ * B = - r * sin (φ - ψ) := by rw [sin_sub, hA, hB]; ring
    rw [x1, x2, ← abs_mul, cos_add]
    conv_rhs => rw [← abs_of_nonneg (sq_nonneg r), ← abs_mul]
    congr 1; ring
  simp only [e]
  rw [intervalIntegral.integral_const_mul, int_pi h0 h1, hA, hB]
  linear_combination -(r^2 * h (cos α)) * (sin_sq_add_cos_sq ψ)

/-! tangent -/
lemma mul_cos_le_sin {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π) : x * cos x ≤ sin x := by
  have hm : MonotoneOn (fun y : ℝ => sin y - y * cos y) (Set.Icc 0 π) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by fun_prop) (by fun_prop) ?_
    intro y hy
    rw [interior_Icc] at hy
    have : HasDerivAt (fun y : ℝ => sin y - y * cos y) (cos y - (1 * cos y + y * (-sin y))) y :=
      (hasDerivAt_sin y).sub ((hasDerivAt_id y).mul (hasDerivAt_cos y))
    rw [this.deriv]
    have := mul_nonneg hy.1.le (sin_nonneg_of_nonneg_of_le_pi hy.1.le hy.2.le)
    linarith
  have := hm ⟨le_rfl, pi_pos.le⟩ ⟨h0, h1⟩ h0
  simp at this; linarith

/-- strict form of `x / sin x < y / sin y` -/
lemma cross {x y : ℝ} (h0 : 0 < x) (hxy : x < y) (h1 : y ≤ π/2) : x * sin y < y * sin x := by
  have hp := pi_pos
  have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hm : StrictMonoOn (fun z : ℝ => z * sin x - x * sin z) (Set.Icc x (π/2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) ?_
    intro z hz
    rw [interior_Icc] at hz
    have : HasDerivAt (fun z : ℝ => z * sin x - x * sin z) (1 * sin x - x * cos z) z :=
      ((hasDerivAt_id z).mul_const _).sub ((hasDerivAt_sin z).const_mul _)
    rw [this.deriv]
    have a := mul_cos_le_sin h0.le (by linarith)
    have b := mul_lt_mul_of_pos_left (cos_lt_cos_of_nonneg_of_le_pi_div_two h0.le hz.2.le hz.1) h0
    linarith
  have := hm ⟨le_rfl, hxy.le.trans h1⟩ ⟨hxy.le, h1⟩ hxy
  simp only at this; linarith

lemma sin_lt_self {x : ℝ} (h0 : 0 < x) (h1 : x ≤ π/2) : sin x < x := by
  have hm : StrictMonoOn (fun z : ℝ => z - sin z) (Set.Icc 0 (π/2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) ?_
    intro z hz
    rw [interior_Icc] at hz
    have : HasDerivAt (fun z : ℝ => z - sin z) (1 - cos z) z := (hasDerivAt_id z).sub (hasDerivAt_sin z)
    rw [this.deriv]
    have := cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hz.2.le hz.1
    rw [cos_zero] at this; linarith
  have := hm ⟨le_rfl, h0.le.trans h1⟩ ⟨h0.le, h1⟩ h0
  simp at this; exact this

/-- tangent line in the variable `ρ²`, in terms of `c = arcsin ρ` -/
lemma tangent_c {c0 : ℝ} (h0 : 0 ≤ c0) (h1 : c0 < π/2) : ∃ l : ℝ, 0 < l ∧ ∀ c, 0 ≤ c → c ≤ π/2 → c ≠ c0 →
    cos c0 + c0 * sin c0 + l * (sin c^2 - sin c0^2) < cos c + c * sin c := by
  have hp := pi_pos
  -- the slope
  obtain ⟨l, hl, hlo, hhi⟩ : ∃ l : ℝ, 0 < l ∧ (∀ c, 0 < c → c < c0 → c - 2*l*sin c < 0) ∧
      (∀ c, c0 < c → c ≤ π/2 → 0 < c - 2*l*sin c) := by
    rcases h0.eq_or_lt with rfl | hpos
    · refine ⟨1/2, by norm_num, fun c a b => absurd (a.trans b) (lt_irrefl _), fun c a b => ?_⟩
      have := sin_lt_self a b; linarith
    · have hs : 0 < sin c0 := sin_pos_of_pos_of_lt_pi hpos (by linarith)
      refine ⟨c0/(2*sin c0), by positivity, fun c a b => ?_, fun c a b => ?_⟩
      · have := cross a b h1.le
        have e : c - 2*(c0/(2*sin c0))*sin c = (c * sin c0 - c0 * sin c)/sin c0 := by field_simp
        rw [e]; exact div_neg_of_neg_of_pos (by linarith) hs
      · have := cross hpos a b
        have e : c - 2*(c0/(2*sin c0))*sin c = (c * sin c0 - c0 * sin c)/sin c0 := by field_simp
        rw [e]; exact div_pos (by linarith) hs
  refine ⟨l, hl, ?_⟩
  have hd : ∀ x, HasDerivAt (fun c : ℝ => cos c + c * sin c - l * sin c^2) (cos x * (x - 2*l*sin x)) x := by
    intro x
    have := ((hasDerivAt_cos x).add ((hasDerivAt_id x).mul (hasDerivAt_sin x))).sub
      (((hasDerivAt_sin x).pow 2).const_mul l)
    have e : cos x * (x - 2*l*sin x) = (-sin x + (1 * sin x + x * cos x)) - l * (((2:ℕ):ℝ) * sin x ^ (2-1) * cos x) := by
      push_cast; ring
    rw [e]; exact this
  have hcont : Continuous (fun c : ℝ => cos c + c * sin c - l * sin c^2) := by fun_prop
  have anti : StrictAntiOn (fun c : ℝ => cos c + c * sin c - l * sin c^2) (Set.Icc 0 c0) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn ?_
    intro x hx; rw [interior_Icc] at hx; rw [(hd x).deriv]
    exact mul_neg_of_pos_of_neg (cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩) (hlo x hx.1 hx.2)
  have mono : StrictMonoOn (fun c : ℝ => cos c + c * sin c - l * sin c^2) (Set.Icc c0 (π/2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn ?_
    intro x hx; rw [interior_Icc] at hx; rw [(hd x).deriv]
    exact mul_pos (cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩) (hhi x hx.1 hx.2.le)
  intro c hc0 hc1 hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := anti ⟨hc0, hlt.le⟩ ⟨h0, le_rfl⟩ hlt
    simp only at this; linarith
  · have := mono ⟨le_rfl, h1.le⟩ ⟨hgt.le, hc1⟩ hgt
    simp only at this; linarith

lemma h_sin {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ π/2) : h (sin c) = cos c + c * sin c := by
  unfold h
  rw [arcsin_sin (by linarith [pi_pos]) h1, show 1 - sin c^2 = cos c^2 by linarith [sin_sq_add_cos_sq c],
    sqrt_sq (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h1⟩)]; ring

lemma tangent {r0 : ℝ} (h0 : 0 ≤ r0) (h1 : r0 < 1) : ∃ l : ℝ, 0 < l ∧
    ∀ r, |r| ≤ 1 → h r0 + l * (r^2 - r0^2) ≤ h r ∧ (h r = h r0 + l * (r^2 - r0^2) → |r| = r0) := by
  have hp := pi_pos
  obtain ⟨l, hl, H⟩ := tangent_c (c0 := arcsin r0) (arcsin_nonneg.2 h0) (arcsin_lt_pi_div_two.2 h1)
  refine ⟨l, hl, fun r hr => ?_⟩
  have e0 : h r0 = cos (arcsin r0) + arcsin r0 * sin (arcsin r0) := by
    rw [← h_sin (arcsin_nonneg.2 h0) (arcsin_le_pi_div_two _), sin_arcsin (by linarith) h1.le]
  have er : h r = cos (arcsin |r|) + arcsin |r| * sin (arcsin |r|) := by
    rw [← h_sin (arcsin_nonneg.2 (abs_nonneg r)) (arcsin_le_pi_div_two _),
      sin_arcsin (by linarith [abs_nonneg r]) hr]
    rcases abs_choice r with e | e <;> rw [e]
    rw [h_neg]
  by_cases hne : |r| = r0
  · refine ⟨?_, fun _ => hne⟩
    have : h r = h r0 := by rw [er, hne, e0]
    rw [this, ← sq_abs r, hne]; simp
  · have hc : arcsin |r| ≠ arcsin r0 := fun e => hne
      ((injOn_arcsin (Set.mem_Icc.2 ⟨by linarith [abs_nonneg r], hr⟩) (Set.mem_Icc.2 ⟨by linarith, h1.le⟩) e))
    have := H _ (arcsin_nonneg.2 (abs_nonneg r)) (arcsin_le_pi_div_two _) hc
    rw [← e0, ← er, sin_arcsin (by linarith [abs_nonneg r]) hr, sin_arcsin (by linarith) h1.le, sq_abs] at this
    exact ⟨this.le, fun e => absurd e (ne_of_gt this)⟩

/-! ### the uniform distribution on the unit sphere -/

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- `μ` is a uniform distribution on the unit sphere: a probability measure carried by the sphere
and invariant under every linear isometry. -/
structure IsUniform {d : ℕ} (μ : Measure (E d)) : Prop where
  prob : IsProbabilityMeasure μ
  sphere : ∀ᵐ x ∂μ, ‖x‖ = 1
  invariant : ∀ f : E d ≃ₗᵢ[ℝ] E d, μ.map f = μ

variable {d : ℕ} {μ : Measure (E d)}

lemma IsUniform.integral_comp (hμ : IsUniform μ) (f : E d ≃ₗᵢ[ℝ] E d) {F : E d → ℝ} (hF : Continuous F) :
    ∫ x, F (f x) ∂μ = ∫ x, F x ∂μ := by
  conv_rhs => rw [← hμ.invariant f]
  rw [integral_map f.continuous.aemeasurable hF.aestronglyMeasurable]

lemma IsUniform.integrable (hμ : IsUniform μ) {F : E d → ℝ} (hF : Continuous F) : Integrable F μ := by
  have := hμ.prob
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : E d) 1).exists_bound_of_continuousOn hF.continuousOn
  refine Integrable.of_bound hF.aestronglyMeasurable C ?_
  filter_upwards [hμ.sphere] with x hx
  exact hC x (by simpa using hx)

lemma IsUniform.swap (hμ : IsUniform μ) {F : ℝ → E d → ℝ} (hF : Continuous (Function.uncurry F)) :
    ∫ φ in (0:ℝ)..π, ∫ x, F φ x ∂μ = ∫ x, (∫ φ in (0:ℝ)..π, F φ x) ∂μ := by
  have := hμ.prob
  simp only [intervalIntegral.integral_of_le pi_pos.le]
  refine integral_integral_swap ?_
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := π)).prod
    (isCompact_sphere (0 : E d) 1)).exists_bound_of_continuousOn hF.continuousOn
  refine Integrable.of_bound hF.aestronglyMeasurable C ?_
  have h1 : ∀ᵐ z ∂((volume.restrict (Set.Ioc 0 π)).prod μ), z.1 ∈ Set.Ioc 0 π :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have h2 : ∀ᵐ z ∂((volume.restrict (Set.Ioc 0 π)).prod μ), ‖z.2‖ = 1 :=
    Measure.quasiMeasurePreserving_snd.ae hμ.sphere
  filter_upwards [h1, h2] with z a b
  exact hC z ⟨⟨a.1.le, a.2⟩, by simpa using b⟩

/-- functions of one coordinate have the same mean in every direction -/
lemma IsUniform.direction (hμ : IsUniform μ) {G : ℝ → ℝ} (hG : Continuous G) {v w : E d} (h : ‖v‖ = ‖w‖) :
    ∫ x, G ⟪v, x⟫ ∂μ = ∫ x, G ⟪w, x⟫ ∂μ := by
  have e := Submodule.reflection_sub h
  set R := (ℝ ∙ (v - w))ᗮ.reflection
  have := hμ.integral_comp R (F := fun x => G ⟪w, x⟫) (by fun_prop)
  rw [← this]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [← e, LinearIsometryEquiv.inner_map_map]

lemma IsUniform.second (hμ : IsUniform μ) (hd : 0 < d) {v : E d} (hv : ‖v‖ = 1) :
    ∫ x, ⟪v, x⟫^2 ∂μ = 1/d := by
  have := hμ.prob
  have h1 : ∀ i : Fin d, ∫ x, ⟪v, x⟫^2 ∂μ = ∫ x : E d, (x i)^2 ∂μ := by
    intro i
    rw [hμ.direction (G := fun t => t^2) (by fun_prop) (v := v) (w := EuclideanSpace.single i 1) (by simp [hv])]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [EuclideanSpace.inner_single_left]; simp
  have h2 : ∑ i : Fin d, ∫ x : E d, (x i)^2 ∂μ = 1 := by
    rw [← integral_finsetSum _ (fun i _ => hμ.integrable (by fun_prop))]
    have : ∫ x : E d, ∑ i, (x i)^2 ∂μ = ∫ x : E d, (1:ℝ) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hμ.sphere] with x hx
      rw [← EuclideanSpace.real_norm_sq_eq, hx]; norm_num
    rw [this]; simp
  rw [← Finset.sum_congr rfl (fun i _ => h1 i)] at h2
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  simp at h2
  field_simp; linarith

lemma IsUniform.plane_avg (hμ : IsUniform μ) (hd : 0 < d) {e f : E d} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hef : ⟪e, f⟫ = 0) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ π/2) :
    ∫ x, |⟪e, x⟫| * |⟪cos α • e - sin α • f, x⟫| ∂μ = 2/(π*d) * h (cos α) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  set I := ∫ x, |⟪e, x⟫| * |⟪cos α • e - sin α • f, x⟫| ∂μ with hI
  have hfe : ⟪f, e⟫ = 0 := by rw [real_inner_comm]; exact hef
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hff : ⟪f, f⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hf]; norm_num
  obtain ⟨F, hFd⟩ : ∃ F : ℝ → E d → ℝ, ∀ φ x, F φ x = |cos φ * ⟪e, x⟫ + sin φ * ⟪f, x⟫| *
      |cos α * (cos φ * ⟪e, x⟫ + sin φ * ⟪f, x⟫) + sin α * (-sin φ * ⟪e, x⟫ + cos φ * ⟪f, x⟫)| := ⟨_, fun _ _ => rfl⟩
  have hF : Continuous (Function.uncurry F) := by
    simp only [Function.uncurry_def, hFd]; fun_prop
  have key : ∀ φ, ∫ x, F φ x ∂μ = I := by
    intro φ
    let u : E d := cos (φ/2) • e + sin (φ/2) • f
    have hu : ‖u‖^2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [u, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hee, hff, hef, hfe]
      simp; linarith [sin_sq_add_cos_sq (φ/2)]
    have hR : ∀ x, (ℝ ∙ u).reflection x = (2 * ⟪u, x⟫) • u - x := by
      intro x
      rw [Submodule.reflection_singleton_apply]
      simp [hu, ← smul_assoc]
    rw [hI, ← hμ.integral_comp (ℝ ∙ u).reflection (F := fun x => |⟪e, x⟫| * |⟪cos α • e - sin α • f, x⟫|) (by fun_prop)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have c2 : cos φ = 2 * cos (φ/2)^2 - 1 := by rw [← cos_two_mul]; ring_nf
    have s2 : sin φ = 2 * sin (φ/2) * cos (φ/2) := by rw [← sin_two_mul]; ring_nf
    have sc := sin_sq_add_cos_sq (φ/2)
    have a1 : ⟪e, (ℝ ∙ u).reflection x⟫ = cos φ * ⟪e, x⟫ + sin φ * ⟪f, x⟫ := by
      rw [hR]
      simp only [u, inner_sub_right, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hee, hef]
      simp only [conj_trivial]
      rw [c2, s2]; ring
    have a2 : ⟪f, (ℝ ∙ u).reflection x⟫ = sin φ * ⟪e, x⟫ - cos φ * ⟪f, x⟫ := by
      rw [hR]
      simp only [u, inner_sub_right, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hff, hfe]
      simp only [conj_trivial]
      rw [c2, s2]; linear_combination (2 * ⟪f, x⟫) * sc
    have a3 : ⟪cos α • e - sin α • f, (ℝ ∙ u).reflection x⟫
        = cos α * (cos φ * ⟪e, x⟫ + sin φ * ⟪f, x⟫) + sin α * (-sin φ * ⟪e, x⟫ + cos φ * ⟪f, x⟫) := by
      rw [inner_sub_left, inner_smul_left, inner_smul_left, a1, a2]
      simp only [conj_trivial]; ring
    exact (hFd φ x).trans (by simp only [a3, a1])
  have h3 := hμ.swap hF
  simp only [key] at h3
  have h4 : ∀ x : E d, ∫ φ in (0:ℝ)..π, F φ x = (⟪e, x⟫^2 + ⟪f, x⟫^2) * h (cos α) := fun x => by
    simp only [hFd]; exact plane h0 h1 _ _
  simp only [h4] at h3
  rw [integral_mul_const, integral_add (hμ.integrable (by fun_prop)) (hμ.integrable (by fun_prop)),
    hμ.second hd he, hμ.second hd hf, intervalIntegral.integral_const] at h3
  simp only [sub_zero, smul_eq_mul] at h3
  have hp := pi_pos
  field_simp at h3 ⊢
  linarith

lemma IsUniform.unit_nonneg (hμ : IsUniform μ) (hd : 0 < d) {e e' : E d} (he : ‖e‖ = 1) (he' : ‖e'‖ = 1)
    (hr : 0 ≤ ⟪e, e'⟫) : ∫ x, |⟪e, x⟫| * |⟪e', x⟫| ∂μ = 2/(π*d) * h ⟪e, e'⟫ := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hp := pi_pos
  have hle : ⟪e, e'⟫ ≤ 1 := by simpa [he, he'] using real_inner_le_norm e e'
  by_cases h1 : ⟪e, e'⟫ = 1
  · have : e = e' := (inner_eq_one_iff_of_norm_eq_one he he').1 h1
    subst this
    rw [h1, h_one]
    have : ∀ x : E d, |⟪e, x⟫| * |⟪e, x⟫| = ⟪e, x⟫^2 := fun x => by rw [abs_mul_abs_self]; ring
    simp only [this]
    rw [hμ.second hd he]; field_simp
  · have hlt : ⟪e, e'⟫ < 1 := lt_of_le_of_ne hle h1
    set ρ := ⟪e, e'⟫ with hρ
    have hc : cos (arccos ρ) = ρ := cos_arccos (by linarith) hle
    have ha0 := arccos_nonneg ρ
    have ha1 : arccos ρ ≤ π/2 := arccos_le_pi_div_two.2 hr
    have hs : 0 < sin (arccos ρ) := by
      refine sin_pos_of_pos_of_lt_pi (arccos_pos.2 hlt) (by linarith)
    set α := arccos ρ
    have sc := sin_sq_add_cos_sq α
    have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
    have hff : ⟪e', e'⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he']; norm_num
    let f : E d := (sin α)⁻¹ • (cos α • e - e')
    have hf : ‖f‖ = 1 := by
      have : ‖f‖^2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [f, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hee, hff, ← hρ,
          real_inner_comm e e', conj_trivial]
        rw [hc] at sc ⊢
        field_simp; linarith
      nlinarith [norm_nonneg f]
    have hef : ⟪e, f⟫ = 0 := by
      simp only [f, inner_sub_right, inner_smul_right, hee, ← hρ, hc]; ring
    have e2 : cos α • e - sin α • f = e' := by
      simp only [f, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]; abel
    have := hμ.plane_avg hd he hf hef ha0 ha1
    rw [e2, hc] at this
    exact this

lemma IsUniform.pair (hμ : IsUniform μ) (hd : 0 < d) (u v : E d) :
    ∫ x, |⟪u, x⟫| * |⟪v, x⟫| ∂μ = 2/(π*d) * (‖u‖ * ‖v‖ * h (⟪u, v⟫ / (‖u‖ * ‖v‖))) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hu' := norm_pos_iff.2 hu
  have hv' := norm_pos_iff.2 hv
  let e := ‖u‖⁻¹ • u
  let e' := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by simp [e, norm_smul, hu'.ne']
  have he' : ‖e'‖ = 1 := by simp [e', norm_smul, hv'.ne']
  have hue : u = ‖u‖ • e := by simp [e, smul_smul, hu'.ne']
  have hve : v = ‖v‖ • e' := by simp [e', smul_smul, hv'.ne']
  have hr : ⟪u, v⟫ / (‖u‖ * ‖v‖) = ⟪e, e'⟫ := by
    simp only [e, e', inner_smul_left, inner_smul_right, conj_trivial]; field_simp
  have hx : ∀ x, |⟪u, x⟫| * |⟪v, x⟫| = ‖u‖ * ‖v‖ * (|⟪e, x⟫| * |⟪e', x⟫|) := by
    intro x
    have a : ⟪u, x⟫ = ‖u‖ * ⟪e, x⟫ := by
      simp only [e, inner_smul_left, conj_trivial]; field_simp
    have b : ⟪v, x⟫ = ‖v‖ * ⟪e', x⟫ := by
      simp only [e', inner_smul_left, conj_trivial]; field_simp
    rw [a, b, abs_mul, abs_mul, abs_norm, abs_norm]; ring
  simp only [hx]
  rw [integral_const_mul, hr]
  have : ∫ x, |⟪e, x⟫| * |⟪e', x⟫| ∂μ = 2/(π*d) * h ⟪e, e'⟫ := by
    rcases le_total 0 ⟪e, e'⟫ with h | h
    · exact hμ.unit_nonneg hd he he' h
    · have := hμ.unit_nonneg hd he (e' := -e') (by simpa using he') (by simpa using h)
      simpa [h_neg] using this
  rw [this]; ring

lemma IsUniform.first (hμ : IsUniform μ) (hd : 0 < d) :
    ∃ m : ℝ, 0 < m ∧ ∀ u : E d, ∫ x, |⟪u, x⟫| ∂μ = m * ‖u‖ := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  obtain ⟨w, hw⟩ : ∃ w : E d, ‖w‖ = 1 := ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp⟩
  refine ⟨∫ x, |⟪w, x⟫| ∂μ, ?_, fun u => ?_⟩
  · have h1 : ∫ x, ⟪w, x⟫^2 ∂μ ≤ ∫ x, |⟪w, x⟫| ∂μ := by
      refine integral_mono_ae (hμ.integrable (by fun_prop)) (hμ.integrable (by fun_prop)) ?_
      filter_upwards [hμ.sphere] with x hx
      have : |⟪w, x⟫| ≤ 1 := by simpa [hw, hx] using abs_real_inner_le_norm w x
      show ⟪w, x⟫^2 ≤ |⟪w, x⟫|
      rw [← sq_abs]; nlinarith [abs_nonneg ⟪w, x⟫]
    rw [hμ.second hd hw] at h1
    exact lt_of_lt_of_le (by positivity) h1
  · have := hμ.direction (G := fun t => |t|) (by fun_prop) (v := u) (w := ‖u‖ • w) (by simp [norm_smul, hw])
    rw [this]
    simp only [inner_smul_left, abs_mul, conj_trivial, abs_norm]
    rw [integral_const_mul]; ring

/-! ### the zonotope and its width -/

/-- the zonotope spanned by the segments `[0, u i]` -/
def zonotope {n : ℕ} (u : Fin n → E d) : Set (E d) :=
  {y | ∃ t : Fin n → ℝ, (∀ i, t i ∈ Set.Icc (0:ℝ) 1) ∧ y = ∑ i, t i • u i}

/-- the width of `K` in the direction `x`, for a unit vector `x` -/
noncomputable def width (K : Set (E d)) (x : E d) : ℝ :=
  sSup ((fun y => ⟪y, x⟫) '' K) - sInf ((fun y => ⟪y, x⟫) '' K)

/-- the variance of `F` for a random direction with distribution `μ` -/
noncomputable def variance (μ : Measure (E d)) (F : E d → ℝ) : ℝ :=
  ∫ x, (F x - ∫ y, F y ∂μ)^2 ∂μ

/-- the segments of a regular zonotope in the sense of Linhart: equal positive lengths, a eutactic star,
and the same angle between the lines of any two of them -/
structure Regular {n : ℕ} (u : Fin n → E d) : Prop where
  length : ∃ l : ℝ, 0 < l ∧ ∀ i, ‖u i‖ = l
  eutactic : ∃ c : ℝ, ∀ k l : Fin d, ∑ i, u i k * u i l = if k = l then c else 0
  angle : ∃ r : ℝ, ∀ i j, i ≠ j → |⟪u i, u j⟫| = r

lemma width_zonotope {n : ℕ} (u : Fin n → E d) (x : E d) : width (zonotope u) x = ∑ i, |⟪u i, x⟫| := by
  have hS : IsGreatest ((fun y => ⟪y, x⟫) '' zonotope u) (∑ i, max ⟪u i, x⟫ 0) := by
    constructor
    · refine ⟨∑ i, (if 0 ≤ ⟪u i, x⟫ then (1:ℝ) else 0) • u i, ⟨_, fun i => ?_, rfl⟩, ?_⟩
      · split_ifs <;> simp
      · simp only [sum_inner, inner_smul_left, conj_trivial]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with h
        · rw [max_eq_left h]; ring
        · rw [max_eq_right (not_le.1 h).le]; ring
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      simp only [sum_inner, inner_smul_left, conj_trivial]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 := le_max_left ⟪u i, x⟫ 0
      have h2 := le_max_right ⟪u i, x⟫ 0
      nlinarith [(ht i).1, (ht i).2, mul_nonneg (ht i).1 (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 (ht i).2) h2]
  have hI : IsLeast ((fun y => ⟪y, x⟫) '' zonotope u) (∑ i, min ⟪u i, x⟫ 0) := by
    constructor
    · refine ⟨∑ i, (if 0 ≤ ⟪u i, x⟫ then (0:ℝ) else 1) • u i, ⟨_, fun i => ?_, rfl⟩, ?_⟩
      · split_ifs <;> simp
      · simp only [sum_inner, inner_smul_left, conj_trivial]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with h
        · rw [min_eq_right h]; ring
        · rw [min_eq_left (not_le.1 h).le]; ring
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      simp only [sum_inner, inner_smul_left, conj_trivial]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 := min_le_left ⟪u i, x⟫ 0
      have h2 := min_le_right ⟪u i, x⟫ 0
      nlinarith [(ht i).1, (ht i).2, mul_nonneg (ht i).1 (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 (ht i).2) (neg_nonneg.2 h2)]
  rw [width, hS.csSup_eq, hI.csInf_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases le_total 0 ⟪u i, x⟫ with h | h
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg h]; ring
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos h]; ring

/-! ### the finite inequality -/

/-- the energy of the system `u` -/
noncomputable def Q {n : ℕ} (u : Fin n → E d) : ℝ :=
  ∑ i, ∑ j, ‖u i‖ * ‖u j‖ * h (⟪u i, u j⟫ / (‖u i‖ * ‖u j‖))

lemma IsUniform.mean_square (hμ : IsUniform μ) (hd : 0 < d) {n : ℕ} (u : Fin n → E d) :
    ∫ x, (∑ i, |⟪u i, x⟫|)^2 ∂μ = 2/(π*d) * Q u := by
  simp only [sq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ (fun i _ => hμ.integrable (by fun_prop)), Q, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun i _ => hμ.integrable (by fun_prop)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => hμ.pair hd _ _

lemma IsUniform.variance_eq (hμ : IsUniform μ) (hd : 0 < d) : ∃ m : ℝ, ∀ {n : ℕ} (u : Fin n → E d),
    variance μ (width (zonotope u)) = 2/(π*d) * Q u - (m * ∑ i, ‖u i‖)^2 := by
  have := hμ.prob
  obtain ⟨m, -, hm⟩ := hμ.first hd
  refine ⟨m, fun {n} u => ?_⟩
  have h1 : ∫ x, ∑ i, |⟪u i, x⟫| ∂μ = m * ∑ i, ‖u i‖ := by
    rw [integral_finsetSum _ (fun i _ => hμ.integrable (by fun_prop)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hm _
  have h2 := hμ.mean_square hd u
  have hw : width (zonotope u) = fun x => ∑ i, |⟪u i, x⟫| := funext (width_zonotope u)
  rw [variance, hw]
  simp only [h1]
  set M := m * ∑ i, ‖u i‖
  have h3 : ∀ x : E d, (∑ i, |⟪u i, x⟫| - M)^2 = (∑ i, |⟪u i, x⟫|)^2 - 2*M*(∑ i, |⟪u i, x⟫|) + M^2 :=
    fun x => by ring
  simp only [h3]
  rw [integral_add (hμ.integrable (by fun_prop)) (hμ.integrable (by fun_prop)),
    integral_sub (hμ.integrable (by fun_prop)) (hμ.integrable (by fun_prop)), h2, integral_const_mul, h1]
  simp; ring

/-- the frame matrix of the unit vectors, weighted with the lengths -/
noncomputable def fr {n : ℕ} (u : Fin n → E d) (k l : Fin d) : ℝ := ∑ i, ‖u i‖⁻¹ * (u i k * u i l)

lemma inner_eq_sum (x y : E d) : ⟪x, y⟫ = ∑ k, x k * y k := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]

lemma fr_trace {n : ℕ} (u : Fin n → E d) : ∑ k, fr u k k = ∑ i, ‖u i‖ := by
  unfold fr
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, ← inner_eq_sum, real_inner_self_eq_norm_sq]
  rcases eq_or_ne ‖u i‖ 0 with h | h
  · simp [h]
  · field_simp

lemma fr_sq {n : ℕ} (u : Fin n → E d) : ∑ k, ∑ l, (fr u k l)^2
    = ∑ i, ∑ j, ‖u i‖⁻¹ * ‖u j‖⁻¹ * ⟪u i, u j⟫^2 := by
  have e1 : ∀ k l, (fr u k l)^2 = ∑ i, ∑ j, ‖u i‖⁻¹ * ‖u j‖⁻¹ * ((u i k * u j k) * (u i l * u j l)) := by
    intro k l
    rw [fr, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∀ i j, ‖u i‖⁻¹ * ‖u j‖⁻¹ * ⟪u i, u j⟫^2
      = ∑ k, ∑ l, ‖u i‖⁻¹ * ‖u j‖⁻¹ * ((u i k * u j k) * (u i l * u j l)) := by
    intro i j
    rw [inner_eq_sum, sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
  simp only [e1, e2]
  calc _ = ∑ k, ∑ i, ∑ l, ∑ j, ‖u i‖⁻¹ * ‖u j‖⁻¹ * ((u i k * u j k) * (u i l * u j l)) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ l, ∑ j, ‖u i‖⁻¹ * ‖u j‖⁻¹ * ((u i k * u j k) * (u i l * u j l)) := Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ j, ∑ l, ‖u i‖⁻¹ * ‖u j‖⁻¹ * ((u i k * u j k) * (u i l * u j l)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm

lemma fr_dev {n : ℕ} (hd : 0 < d) (u : Fin n → E d) :
    ∑ k, ∑ l, (fr u k l - if k = l then (∑ i, ‖u i‖)/d else 0)^2
      = ∑ k, ∑ l, (fr u k l)^2 - (∑ i, ‖u i‖)^2/d := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  set S := ∑ i, ‖u i‖ with hS
  have e : ∀ k l, (fr u k l - if k = l then S/d else 0)^2
      = (fr u k l)^2 - (if k = l then 2*(S/d)*fr u k l - (S/d)^2 else 0) := by
    intro k l; split_ifs <;> ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.mul_sum, fr_trace, ← hS]
  simp; field_simp; ring

lemma len_dev {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) :
    ∑ i, (a i - (∑ i, a i)/n)^2 = ∑ i, (a i)^2 - (∑ i, a i)^2/n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set S := ∑ i, a i with hS
  have e : ∀ i, (a i - S/n)^2 = (a i)^2 - 2*(S/n)*a i + (S/n)^2 := fun i => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, ← hS]
  simp; field_simp; ring

/-- the square of the cosine of the common angle of a regular system -/
noncomputable def R (n d : ℕ) : ℝ := ((n:ℝ) - d) / (d * (n - 1))

lemma R_nonneg {n d : ℕ} (hd : 2 ≤ d) (hn : d ≤ n) : 0 ≤ R n d := by
  have h1 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have h2 : (d:ℝ) ≤ n := by exact_mod_cast hn
  exact div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))

lemma R_lt_one {n d : ℕ} (hd : 2 ≤ d) (hn : d ≤ n) : R n d < 1 := by
  have h1 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have h2 : (d:ℝ) ≤ n := by exact_mod_cast hn
  rw [R, div_lt_one (mul_pos (by linarith) (by linarith))]
  nlinarith

/-- the cosines -/
noncomputable def ρ {n : ℕ} (u : Fin n → E d) (i j : Fin n) : ℝ := ⟪u i, u j⟫ / (‖u i‖ * ‖u j‖)

lemma abs_ρ_le {n : ℕ} (u : Fin n → E d) (i j : Fin n) : |ρ u i j| ≤ 1 := abs_real_inner_div_norm_mul_norm_le_one _ _

/-- the exact defect in the energy bound -/
lemma energy {n : ℕ} (hd : 2 ≤ d) (hn : d ≤ n) : ∃ l D : ℝ, ∃ T : ℝ → ℝ, 0 < l ∧ 0 < D ∧
    (∀ r, |r| ≤ 1 → 0 ≤ T r ∧ (T r = 0 ↔ |r| = √(R n d))) ∧
    ∀ u : Fin n → E d, Q u = (∑ i, ‖u i‖)^2 * ((1 - 1/n) * h √(R n d) + π/2/n)
      + ∑ i, ∑ j, (if i = j then 0 else ‖u i‖ * ‖u j‖ * T (ρ u i j))
      + l * ∑ k, ∑ m, (fr u k m - if k = m then (∑ i, ‖u i‖)/d else 0)^2
      + D * ∑ i, (‖u i‖ - (∑ i, ‖u i‖)/n)^2 := by
  have h1 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have h2 : (d:ℝ) ≤ n := by exact_mod_cast hn
  have hR0 := R_nonneg hd hn
  have hR1 := R_lt_one hd hn
  set r0 := √(R n d) with hr0
  have hs : r0^2 = R n d := sq_sqrt hR0
  have h00 : 0 ≤ r0 := sqrt_nonneg _
  have h01 : r0 < 1 := by rw [hr0, sqrt_lt' one_pos]; simpa using hR1
  obtain ⟨l, hl, H⟩ := tangent h00 h01
  have H1 := H 1 (by simp)
  have hD : 0 < h 1 - (h r0 + l * (1 - r0^2)) := by
    rcases lt_or_eq_of_le H1.1 with a | a
    · rw [one_pow] at a; linarith
    · have := H1.2 a.symm; rw [abs_one] at this; linarith
  refine ⟨l, _, fun r => h r - (h r0 + l * (r^2 - r0^2)), hl, hD, fun r hr => ⟨by linarith [(H r hr).1], ?_⟩, fun u => ?_⟩
  · constructor
    · intro e; exact (H r hr).2 (by linarith)
    · intro e
      have : h r = h r0 := by
        rcases abs_choice r with a | a
        · rw [← e, a]
        · rw [← e, a, h_neg]
      show h r - (h r0 + l * (r^2 - r0^2)) = 0
      rw [this, ← sq_abs r, e]; ring
  · rw [fr_dev (by omega), len_dev (by omega), fr_sq]
    set S := ∑ i, ‖u i‖ with hS
    set D := h 1 - (h r0 + l * (1 - r0^2)) with hDd
    have key : ∀ i j, ‖u i‖ * ‖u j‖ * h (⟪u i, u j⟫ / (‖u i‖ * ‖u j‖))
        = (if i = j then 0 else ‖u i‖ * ‖u j‖ * (h (ρ u i j) - (h r0 + l * ((ρ u i j)^2 - r0^2))))
          + (h r0 - l * r0^2) * (‖u i‖ * ‖u j‖) + l * (‖u i‖⁻¹ * ‖u j‖⁻¹ * ⟪u i, u j⟫^2)
          + (if i = j then D * ‖u i‖^2 else 0) := by
      intro i j
      have e1 : ‖u i‖⁻¹ * ‖u j‖⁻¹ * ⟪u i, u j⟫^2 = ‖u i‖ * ‖u j‖ * (ρ u i j)^2 := by
        unfold ρ
        rcases eq_or_ne ‖u i‖ 0 with a | a
        · simp [a]
        rcases eq_or_ne ‖u j‖ 0 with b | b
        · simp [b]
        field_simp
      rw [e1]
      change ‖u i‖ * ‖u j‖ * h (ρ u i j) = _
      split_ifs with hij
      · subst hij
        rcases eq_or_ne ‖u i‖ 0 with a | a
        · simp [a]
        · have : ρ u i i = 1 := by
            unfold ρ; rw [real_inner_self_eq_norm_sq]; field_simp
          rw [this, hDd]; ring
      · ring
    unfold Q
    simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.sum_mul, ← hS, hDd, h_one, hs]
    have h3 : (n:ℝ) - 1 ≠ 0 := by linarith
    have h4 : (d:ℝ) ≠ 0 := by linarith
    have h5 : (n:ℝ) ≠ 0 := by linarith
    have h6 : R n d = 1/d - (1 - R n d)/n := by unfold R; field_simp; ring
    linear_combination (-l * S^2) * h6

/-- counting in a regular system -/
lemma Regular.count {n : ℕ} (hd : 2 ≤ d) (hn : 0 < n) {u : Fin n → E d} (hu : Regular u) :
    d ≤ n ∧ (∀ k m, fr u k m = if k = m then (∑ i, ‖u i‖)/d else 0) ∧ (∀ i j, i ≠ j → |ρ u i j| = √(R n d)) := by
  obtain ⟨⟨l, hl, hlen⟩, ⟨c, hc⟩, ⟨r, hr⟩⟩ := hu
  have hd1 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hd0 : (d:ℝ) ≠ 0 := by linarith
  have hn0 : (n:ℝ) ≠ 0 := by linarith
  have hS : ∑ i, ‖u i‖ = n * l := by simp [hlen]
  have hf : ∀ k m, fr u k m = if k = m then l⁻¹ * c else 0 := by
    intro k m
    simp only [fr, hlen]
    rw [← Finset.mul_sum, hc]; split_ifs <;> simp
  have ht := fr_trace u
  simp only [hf, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
  have hfr : ∀ k m, fr u k m = if k = m then (∑ i, ‖u i‖)/d else 0 := by
    intro k m; rw [hf, ← ht]; split_ifs <;> field_simp
  have h1 := fr_dev (by omega) u
  have h2 : ∑ k, ∑ m, (fr u k m - if k = m then (∑ i, ‖u i‖)/d else 0)^2 = 0 := by simp [hfr]
  rw [h2, fr_sq, hS] at h1
  have h3 : ∀ i j, ‖u i‖⁻¹ * ‖u j‖⁻¹ * ⟪u i, u j⟫^2 = l⁻¹^2 * r^2 + if i = j then l^2 - l⁻¹^2 * r^2 else 0 := by
    intro i j
    rw [hlen, hlen]
    split_ifs with hij
    · subst hij; rw [real_inner_self_eq_norm_sq, hlen]; field_simp; ring
    · rw [← sq_abs ⟪u i, u j⟫, hr i j hij]; ring
  simp only [h3, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  -- `l^4 + (n-1) r^2 = n l^4 / d`
  have h4 : d * (l^4 + (n - 1) * r^2) = n * l^4 := by
    field_simp at h1
    have : (n:ℝ) * (d * (l^4 + (n - 1) * r^2) - n * l^4) = 0 := by linear_combination -h1
    rcases mul_eq_zero.1 this with a | a
    · exact absurd a hn0
    · linarith
  have hl4 : 0 < l^4 := by positivity
  have hdn : d ≤ n := by
    have : (d:ℝ) * l^4 ≤ n * l^4 := by
      rw [← h4]; nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ d) (by linarith : (0:ℝ) ≤ n - 1)) (sq_nonneg r)]
    exact_mod_cast le_of_mul_le_mul_right this hl4
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hd.trans hdn
  refine ⟨hdn, hfr, fun i j hij => ?_⟩
  have h5 : |ρ u i j|^2 = R n d := by
    unfold ρ R
    rw [abs_div, hr i j hij, hlen, hlen, abs_of_pos (by positivity)]
    have : (n:ℝ) - 1 ≠ 0 := by linarith
    field_simp
    linear_combination h4
  rw [← h5, sqrt_sq (abs_nonneg _)]

/-- the constant of the bound for the energy -/
noncomputable def K (n d : ℕ) : ℝ := (1 - 1/n) * h √(R n d) + π/2/n

theorem energy_bound {n : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n) (v : Fin n → E d) :
    (∑ i, ‖v i‖)^2 * K n d ≤ Q v ∧ (0 < ∑ i, ‖v i‖ → (Q v = (∑ i, ‖v i‖)^2 * K n d ↔ Regular v)) := by
  obtain ⟨l, D, T, hl, hD, hT, hQ⟩ := energy (n := n) hd hdn
  have hd1 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hn1 : (2:ℝ) ≤ n := by exact_mod_cast hd.trans hdn
  have hn0 : (n:ℝ) ≠ 0 := by linarith
  have hQv : Q v = (∑ i, ‖v i‖)^2 * K n d + _ + _ + _ := hQ v
  have p1 : ∀ i j, 0 ≤ (if i = j then 0 else ‖v i‖ * ‖v j‖ * T (ρ v i j)) := by
    intro i j
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity) (hT _ (abs_ρ_le v i j)).1
  set A1 := ∑ i, ∑ j, (if i = j then 0 else ‖v i‖ * ‖v j‖ * T (ρ v i j)) with hA1
  set A2 := ∑ k, ∑ m, (fr v k m - if k = m then (∑ i, ‖v i‖)/d else 0)^2 with hA2
  set A3 := ∑ i, (‖v i‖ - (∑ i, ‖v i‖)/n)^2 with hA3
  have q1 : 0 ≤ A1 := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => p1 i j
  have q2 : 0 ≤ A2 := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have q3 : 0 ≤ A3 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have q2' := mul_nonneg hl.le q2
  have q3' := mul_nonneg hD.le q3
  refine ⟨by linarith, fun hS => ⟨fun he => ?_, fun hv => ?_⟩⟩
  · have z1 : A1 = 0 := by linarith
    have z2 : A2 = 0 := by
      have : l * A2 = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hl.ne'
    have z3 : A3 = 0 := by
      have : D * A3 = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hD.ne'
    obtain ⟨a, ha⟩ : ∃ a, a = (∑ i, ‖v i‖)/n := ⟨_, rfl⟩
    have ha0 : 0 < a := by rw [ha]; exact div_pos hS (by linarith)
    have w3 : ∀ i, ‖v i‖ = a := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).1 z3 i (Finset.mem_univ i)
      have := pow_eq_zero_iff (two_ne_zero) |>.1 this
      rw [ha]; linarith
    refine ⟨⟨a, ha0, w3⟩, ⟨a * ((∑ i, ‖v i‖)/d), fun k m => ?_⟩, ⟨√(R n d) * (a * a), fun i j hij => ?_⟩⟩
    · have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Finset.sum_nonneg fun m _ => sq_nonneg _)).1 z2 k (Finset.mem_univ k)
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => sq_nonneg _)).1 this m (Finset.mem_univ m)
      have := sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 this)
      have e : ∑ i, v i k * v i m = a * fr v k m := by
        simp only [fr, w3]
        rw [← Finset.mul_sum]; field_simp
      rw [e, this]; split_ifs <;> simp
    · have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => p1 i j)).1 z1 i (Finset.mem_univ i)
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => p1 i j)).1 this j (Finset.mem_univ j)
      simp only [hij, ite_false, w3] at this
      have hT0 := (mul_eq_zero.1 this).resolve_left (by positivity)
      have := (hT _ (abs_ρ_le v i j)).2.1 hT0
      rw [← this, ρ, w3, w3, abs_div, abs_of_pos (show 0 < a * a by positivity)]
      field_simp
  · obtain ⟨-, hfr, hang⟩ := hv.count hd (by omega)
    obtain ⟨a, ha, hlen⟩ := hv.length
    have e1 : A1 = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hij
      · rfl
      · rw [(hT _ (abs_ρ_le v i j)).2.2 (hang i j hij), mul_zero]
    have e2 : A2 = 0 := by rw [hA2]; simp [hfr]
    have e3 : A3 = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have : ∑ i, ‖v i‖ = n * a := by simp [hlen]
      rw [this, hlen]; field_simp; ring
    rw [hQv, e1, e2, e3]; ring

/-- the mean square of the width, for any `n ≥ d ≥ 2` segments that are not all zero; equality holds only for regular zonotopes -/
theorem mean_square_bound {n : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n) (hμ : IsUniform μ) (v : Fin n → E d)
    (hS : 0 < ∑ i, ‖v i‖) :
    2/(π*d) * ((∑ i, ‖v i‖)^2 * K n d) ≤ ∫ x, (width (zonotope v) x)^2 ∂μ ∧
    (∫ x, (width (zonotope v) x)^2 ∂μ = 2/(π*d) * ((∑ i, ‖v i‖)^2 * K n d) ↔ Regular v) := by
  have hd1 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp := pi_pos
  have hk : (0:ℝ) < 2/(π*d) := by positivity
  obtain ⟨h1, h2⟩ := energy_bound hd hdn v
  simp only [width_zonotope]
  rw [hμ.mean_square (by omega), ← h2 hS]
  exact ⟨mul_le_mul_of_nonneg_left h1 hk.le, mul_right_inj' hk.ne'⟩

/-- the mean width is a fixed positive multiple of the sum of the lengths -/
theorem mean_width (hd : 0 < d) (hμ : IsUniform μ) : ∃ m : ℝ, 0 < m ∧ ∀ {n : ℕ} (u : Fin n → E d),
    ∫ x, width (zonotope u) x ∂μ = m * ∑ i, ‖u i‖ := by
  obtain ⟨m, hm0, hm⟩ := hμ.first hd
  refine ⟨m, hm0, fun {n} u => ?_⟩
  simp only [width_zonotope]
  rw [integral_finsetSum _ (fun i _ => hμ.integrable (by fun_prop)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => hm _

/-- **Linhart's conjecture (1988).** Among all zonotopes spanned by `n` segments in dimension `d ≥ 2` with a given
sum of lengths, a regular zonotope has the smallest variance of the width, and only regular ones have it. -/
theorem linhart {n : ℕ} (hd : 2 ≤ d) (hμ : IsUniform μ) (u v : Fin n → E d) (hu : Regular u)
    (hS : ∑ i, ‖v i‖ = ∑ i, ‖u i‖) :
    variance μ (width (zonotope u)) ≤ variance μ (width (zonotope v)) ∧
    (variance μ (width (zonotope v)) = variance μ (width (zonotope u)) ↔ Regular v) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : v = u := Subsingleton.elim _ _
    subst this
    exact ⟨le_rfl, fun _ => hu, fun _ => rfl⟩
  obtain ⟨hdn, -, -⟩ := hu.count hd hn
  obtain ⟨m, hm⟩ := hμ.variance_eq (by omega)
  obtain ⟨a, ha, hlen⟩ := hu.length
  have hn1 : (0:ℝ) < n := by exact_mod_cast hn
  have hS0 : 0 < ∑ i, ‖u i‖ := by simp only [hlen]; simp; positivity
  have hd1 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp := pi_pos
  have hk : (0:ℝ) < 2/(π*d) := by positivity
  have h1 := ((energy_bound hd hdn u).2 hS0).2 hu
  obtain ⟨h2, h3⟩ := energy_bound hd hdn v
  rw [hS, ← h1] at h2 h3
  rw [hm, hm, hS, sub_left_inj, mul_right_inj' hk.ne', h3 hS0]
  exact ⟨sub_le_sub_right (mul_le_mul_of_nonneg_left h2 hk.le) _, Iff.rfl⟩

/-- the same with Linhart's own side condition, equal mean widths -/
theorem linhart_mean_width {n : ℕ} (hd : 2 ≤ d) (hμ : IsUniform μ) (u v : Fin n → E d) (hu : Regular u)
    (hW : ∫ x, width (zonotope v) x ∂μ = ∫ x, width (zonotope u) x ∂μ) :
    variance μ (width (zonotope u)) ≤ variance μ (width (zonotope v)) ∧
    (variance μ (width (zonotope v)) = variance μ (width (zonotope u)) ↔ Regular v) := by
  obtain ⟨m, hm0, hm⟩ := mean_width (by omega) hμ
  rw [hm, hm] at hW
  exact linhart hd hμ u v hu (mul_left_cancel₀ hm0.ne' hW)

/-! ### the hypotheses can be satisfied -/

/-- there is a uniform distribution on the sphere: the direction of a random point of the unit ball -/
theorem exists_uniform (hd : 0 < d) : ∃ μ : Measure (E d), IsUniform μ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set B : Set (E d) := Metric.ball 0 1
  have hB0 : volume B ≠ 0 := (Metric.measure_ball_pos volume 0 one_pos).ne'
  have hB1 : volume B ≠ ⊤ := measure_ball_lt_top.ne
  let g : E d → E d := fun x => ‖x‖⁻¹ • x
  have hg : Measurable g := by fun_prop
  let ν : Measure (E d) := (volume B)⁻¹ • volume.restrict B
  have hν : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_mul_cancel hB0 hB1]⟩
  refine ⟨ν.map g, ⟨(Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 hν, ?_, fun f => ?_⟩⟩
  · rw [ae_map_iff hg.aemeasurable (measurableSet_eq_fun measurable_norm measurable_const)]
    refine Measure.ae_smul_measure (ae_restrict_of_ae ?_) _
    have : ∀ᵐ x : E d, x ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [this] with x hx
    simp [g, norm_smul, hx]
  · have hf : Measurable f := f.continuous.measurable
    rw [Measure.map_map hf hg]
    have e : f ∘ g = g ∘ f := by funext x; simp [g]
    rw [e, ← Measure.map_map hg hf]
    congr 1
    have h1 : (volume.restrict B).map f = volume.restrict B := by
      have := f.measurePreserving.restrict_preimage (s := B) Metric.isOpen_ball.measurableSet
      have hp : f ⁻¹' B = B := by ext x; simp [B]
      rw [hp] at this
      exact this.map_eq
    simp only [ν]
    rw [Measure.map_smul _ hf.aemeasurable, h1]

/-- the cube is regular -/
theorem regular_cube (d : ℕ) : Regular (fun i : Fin d => (EuclideanSpace.single i 1 : E d)) := by
  refine ⟨⟨1, one_pos, by simp⟩, ⟨1, fun k l => ?_⟩, ⟨0, fun i j hij => ?_⟩⟩
  · simp
  · rw [EuclideanSpace.inner_single_left]; simp [hij]

end OAMD.Linhart
