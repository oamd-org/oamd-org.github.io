import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The earth mover's correlation of a bivariate normal pair

Source: T. F. Móri and G. J. Székely, *The Earth Mover's Correlation*, arXiv:2009.04313, Conjecture 1:
for a bivariate normal pair with correlation `ρ`, `eCor(X, Y) = √(1 - √(1-ρ²))`.
Pairs are compared by the Manhattan distance `|x-x'| + |y-y'|`. `X` has standard deviation `r ≥ 1` and `Y` has
standard deviation `1`; every case with positive standard deviations reduces to this one by a change of units and order.

Main results, for `0 < |ρ| < 1`:

* `conjecture_iff`: Conjecture 1 holds if and only if `2 r ≤ |ρ| (1 + r²)`.
* `eCor_lt_conjecture`: otherwise the true value is strictly smaller. `eCor_lt_equal_variances` is the case `r = 1`.
* `eCor_lower_bound`: a lower bound in closed form. The written proof shows that it is the exact value when
  `|ρ| (1 + r²) ≤ 2 r`. That upper bound is NOT proved here. Only one step of it is: `toward_optimal`.

Way of the proof: `coupling_lower_bound` (a potential), `cycle_improves` (a cyclic shift of finitely many small
pieces of mass gives a cheaper plan) and `exists_cycle` (points for which such a shift helps).
The normal law is built here from the density `exp (-x²/2)`, divided by its total mass.
-/

open MeasureTheory

namespace OAMD.EarthMover

/-- The potential `f (x, y) = -|y - q x|` is Lipschitz for the cost `r|x-x'| + |y-y'|` when `|q| ≤ r`. -/
theorem potential_lipschitz {q r : ℝ} (hq : |q| ≤ r) (x x' y y' : ℝ) :
    |y' - q * x'| - |y - q * x| ≤ r * |x - x'| + |y - y'| := by
  have h1 : |y' - q * x'| - |y - q * x| ≤ |(y' - q * x') - (y - q * x)| := abs_sub_abs_le_abs_sub _ _
  have h2 : |(y' - q * x') - (y - q * x)| ≤ |q * (x - x')| + |y - y'| := by
    have e : (y' - q * x') - (y - q * x) = q * (x - x') - (y - y') := by ring
    rw [e]; exact abs_sub _ _
  have h3 : |q * (x - x')| ≤ r * |x - x'| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)
  linarith

/-- The threshold in terms of the slope `(1+s)/ρ`. -/
theorem threshold_iff {ρ s r : ℝ} (hρ : 0 < ρ) (hs : 0 < s) (h : ρ ^ 2 + s ^ 2 = 1) (hr : 1 ≤ r) :
    (1 + s) / ρ ≤ r ↔ 2 * r ≤ ρ * (1 + r ^ 2) := by
  rw [div_le_iff₀ hρ]
  constructor
  · intro h1
    have h2 : s ≤ r * ρ - 1 := by linarith
    have h3 : s ^ 2 ≤ (r * ρ - 1) ^ 2 := pow_le_pow_left₀ hs.le h2 2
    have h4 : 0 ≤ ρ * (ρ * (1 + r ^ 2) - 2 * r) := by nlinarith
    have := nonneg_of_mul_nonneg_right h4 hρ
    linarith
  · intro h1
    by_contra h2
    push Not at h2
    have h3 : s ^ 2 ≤ (r * ρ - 1) ^ 2 := by nlinarith
    have h4 : r * ρ - 1 < s := by linarith
    have h5 : r * ρ - 1 ≤ -s := by
      by_contra h6
      push Not at h6
      nlinarith
    have h6 : ρ ≤ 1 - s := by nlinarith
    nlinarith

/-- The cost of a plan `π` that moves `w.1 = (x, y)` to `w.2 = (x', y')`. -/
noncomputable def cost (r : ℝ) (π : Measure ((ℝ × ℝ) × (ℝ × ℝ))) : ℝ :=
  ∫ w, (r * |w.1.1 - w.2.1| + |w.1.2 - w.2.2|) ∂π

/-- Both coordinates of the law `P` on the plane have finite mean. -/
def FiniteMean (P : Measure (ℝ × ℝ)) : Prop :=
  Integrable (fun p : ℝ × ℝ => p.1) P ∧ Integrable (fun p : ℝ × ℝ => p.2) P

theorem transfer {P : Measure (ℝ × ℝ)} {π : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    {T : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ} (hT : Measurable T) (h : π.map T = P)
    {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    (∫ w, g (T w) ∂π = ∫ p, g p ∂P) ∧ (Integrable g P → Integrable (fun w => g (T w)) π) := by
  subst h
  refine ⟨(integral_map hT.aemeasurable hg.aestronglyMeasurable).symm, fun hi => ?_⟩
  exact (integrable_map_measure hg.aestronglyMeasurable hT.aemeasurable).1 hi

theorem integrable_dist {P : Measure (ℝ × ℝ)} (hP : FiniteMean P) (q : ℝ) :
    Integrable (fun p : ℝ × ℝ => |p.2 - q * p.1|) P := by
  have h1 : Integrable (fun p : ℝ × ℝ => p.2 - q * p.1) P := hP.2.sub (hP.1.const_mul q)
  exact h1.abs

theorem integrable_cost {P Q : Measure (ℝ × ℝ)} (hP : FiniteMean P) (hQ : FiniteMean Q)
    {π : Measure ((ℝ × ℝ) × (ℝ × ℝ))} (h1 : π.map Prod.fst = P) (h2 : π.map Prod.snd = Q) (r : ℝ) :
    Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => r * |w.1.1 - w.2.1| + |w.1.2 - w.2.2|) π := by
  have a1 : Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => w.1.1) π :=
    (transfer measurable_fst h1 continuous_fst).2 hP.1
  have a2 : Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => w.1.2) π :=
    (transfer measurable_fst h1 continuous_snd).2 hP.2
  have b1 : Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => w.2.1) π :=
    (transfer measurable_snd h2 continuous_fst).2 hQ.1
  have b2 : Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => w.2.2) π :=
    (transfer measurable_snd h2 continuous_snd).2 hQ.2
  have c1 : Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => w.1.1 - w.2.1) π := a1.sub b1
  have c2 : Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => w.1.2 - w.2.2) π := a2.sub b2
  exact (c1.abs.const_mul r).add c2.abs

/-- **Lower bound for every coupling.** If `|q| ≤ r`, no plan from `P` to `Q` costs less than the
difference of the mean values of `|y - q x|`. -/
theorem coupling_lower_bound {P Q : Measure (ℝ × ℝ)} (hP : FiniteMean P) (hQ : FiniteMean Q)
    {q r : ℝ} (hq : |q| ≤ r) (π : Measure ((ℝ × ℝ) × (ℝ × ℝ)))
    (h1 : π.map Prod.fst = P) (h2 : π.map Prod.snd = Q) :
    ∫ p, |p.2 - q * p.1| ∂Q - ∫ p, |p.2 - q * p.1| ∂P ≤ cost r π := by
  have cg : Continuous fun p : ℝ × ℝ => |p.2 - q * p.1| := by fun_prop
  have t1 := transfer measurable_fst h1 cg
  have t2 := transfer measurable_snd h2 cg
  have j1 := t1.2 (integrable_dist hP q)
  have j2 := t2.2 (integrable_dist hQ q)
  rw [← t1.1, ← t2.1, ← integral_sub j2 j1]
  exact integral_mono (j2.sub j1) (integrable_cost hP hQ h1 h2 r)
    fun w => potential_lipschitz hq w.1.1 w.2.1 w.1.2 w.2.2

/-- `(x, y)` lies between `(x', y')` and the line `y = r x`: on the same closed side of the line, with both
coordinates moved towards the line. -/
def Toward (r : ℝ) (p p' : ℝ × ℝ) : Prop :=
  (r * p.1 ≤ p.2 ∧ p'.1 ≤ p.1 ∧ p.2 ≤ p'.2) ∨ (p.2 ≤ r * p.1 ∧ p.1 ≤ p'.1 ∧ p'.2 ≤ p.2)

theorem toward_cost {r : ℝ} (hr : 0 ≤ r) {p p' : ℝ × ℝ} (h : Toward r p p') :
    r * |p.1 - p'.1| + |p.2 - p'.2| = |p'.2 - r * p'.1| - |p.2 - r * p.1| := by
  rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · have h3 : r * p'.1 ≤ r * p.1 := mul_le_mul_of_nonneg_left h1 hr
    rw [abs_of_nonneg (by linarith : 0 ≤ p.1 - p'.1), abs_of_nonpos (by linarith : p.2 - p'.2 ≤ 0),
      abs_of_nonneg (by linarith : 0 ≤ p'.2 - r * p'.1), abs_of_nonneg (by linarith : 0 ≤ p.2 - r * p.1)]
    ring
  · have h3 : r * p.1 ≤ r * p'.1 := mul_le_mul_of_nonneg_left h1 hr
    rw [abs_of_nonpos (by linarith : p.1 - p'.1 ≤ 0), abs_of_nonneg (by linarith : 0 ≤ p.2 - p'.2),
      abs_of_nonpos (by linarith : p'.2 - r * p'.1 ≤ 0), abs_of_nonpos (by linarith : p.2 - r * p.1 ≤ 0)]
    ring

/-- **A coupling that moves towards the line `y = r x` is optimal**, and its cost is the difference of the
mean values of `|y - r x|`. -/
theorem toward_optimal {P Q : Measure (ℝ × ℝ)} (hP : FiniteMean P) (hQ : FiniteMean Q)
    {r : ℝ} (hr : 0 ≤ r) (π₀ : Measure ((ℝ × ℝ) × (ℝ × ℝ)))
    (h1 : π₀.map Prod.fst = P) (h2 : π₀.map Prod.snd = Q) (h : ∀ᵐ w ∂π₀, Toward r w.1 w.2) :
    cost r π₀ = ∫ p, |p.2 - r * p.1| ∂Q - ∫ p, |p.2 - r * p.1| ∂P ∧
      ∀ π : Measure ((ℝ × ℝ) × (ℝ × ℝ)), π.map Prod.fst = P → π.map Prod.snd = Q →
        cost r π₀ ≤ cost r π := by
  have cg : Continuous fun p : ℝ × ℝ => |p.2 - r * p.1| := by fun_prop
  have t1 := transfer measurable_fst h1 cg
  have t2 := transfer measurable_snd h2 cg
  have e : cost r π₀ = ∫ p, |p.2 - r * p.1| ∂Q - ∫ p, |p.2 - r * p.1| ∂P := by
    rw [← t1.1, ← t2.1, ← integral_sub (t2.2 (integrable_dist hQ r)) (t1.2 (integrable_dist hP r))]
    exact integral_congr_ae (h.mono fun w hw => toward_cost hr hw)
  refine ⟨e, fun π k1 k2 => ?_⟩
  rw [e]
  exact coupling_lower_bound hP hQ (abs_of_nonneg hr).le π k1 k2

/-- The cost of moving a unit mass from `p` to `p'` for equal variances. -/
def dist1 (p p' : ℝ × ℝ) : ℝ := |p.1 - p'.1| + |p.2 - p'.2|

theorem dist1_continuous : Continuous fun w : (ℝ × ℝ) × (ℝ × ℝ) => dist1 w.1 w.2 := by
  unfold dist1; fun_prop

theorem integrable_box {F : ℝ × ℝ → ℝ} (hF : Continuous F) (c : NNReal) (r : ℝ) :
    Integrable F (c • volume.restrict (Metric.closedBall (0 : ℝ × ℝ) r)) := by
  have h : IntegrableOn F (Metric.closedBall (0 : ℝ × ℝ) r) volume :=
    hF.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  exact h.smul_measure_nnreal

/-- **Rearranging a cycle.** Let `μ` have a density that is bounded below by a positive number on every ball.
If the plan that moves `T p` to `U p` can be improved on finitely many points by a cyclic shift, then
some plan with the same marginals costs less. -/
theorem cycle_improves {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (hpos : ∀ R : ℝ, ∃ ε : NNReal, 0 < ε ∧ ε • volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R) ≤ μ)
    {T U : ℝ × ℝ → ℝ × ℝ} (hT : Continuous T) (hU : Continuous U)
    (hi : Integrable (fun p => dist1 (T p) (U p)) μ)
    (f : ℕ → ℝ × ℝ) (L : ℕ)
    (hlt : ∑ i ∈ Finset.range L, dist1 (T (f i)) (U (f (i + 1))) + dist1 (T (f L)) (U (f 0))
      < ∑ i ∈ Finset.range (L + 1), dist1 (T (f i)) (U (f i))) :
    ∃ π : Measure ((ℝ × ℝ) × (ℝ × ℝ)), π.map Prod.fst = μ.map T ∧ π.map Prod.snd = μ.map U ∧
      ∫ w, dist1 w.1 w.2 ∂π < ∫ p, dist1 (T p) (U p) ∂μ := by
  -- the gain after a small shift `v` of all points
  set D : ℝ × ℝ → ℝ := fun v => ∑ i ∈ Finset.range L, dist1 (T (f i + v)) (U (f (i + 1) + v))
    + dist1 (T (f L + v)) (U (f 0 + v)) - ∑ i ∈ Finset.range (L + 1), dist1 (T (f i + v)) (U (f i + v)) with hD
  have cd : ∀ a b : ℝ × ℝ, Continuous fun v => dist1 (T (a + v)) (U (b + v)) := fun a b =>
    dist1_continuous.comp ((hT.comp (continuous_const.add continuous_id)).prodMk
      (hU.comp (continuous_const.add continuous_id)))
  have cD : Continuous D := by
    refine ((continuous_finsetSum _ fun i _ => cd _ _).add (cd _ _)).sub
      (continuous_finsetSum _ fun i _ => cd _ _)
  have hD0 : D 0 < 0 := by simp only [hD, add_zero]; linarith
  obtain ⟨r₀, hr₀, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_Iio.preimage cD).mem_nhds (show D 0 < D 0 / 2 by linarith))
  set r := min r₀ 1 with hr
  have hr0 : 0 < r := lt_min hr₀ one_pos
  have hDr : ∀ v ∈ Metric.closedBall (0 : ℝ × ℝ) r, D v ≤ D 0 / 2 := fun v hv =>
    (show D v < D 0 / 2 from hball (Metric.closedBall_subset_closedBall (min_le_left _ _) hv)).le
  set R := ∑ i ∈ Finset.range (L + 1), ‖f i‖ + 1 with hR
  obtain ⟨ε, hε, hεμ⟩ := hpos R
  set c : NNReal := ε / (L + 1) with hc
  have hc0 : 0 < c := by positivity
  set lam : Measure (ℝ × ℝ) := c • volume.restrict (Metric.closedBall (0 : ℝ × ℝ) r) with hlam
  have hfin : volume (Metric.closedBall (0 : ℝ × ℝ) r) < ⊤ := (isCompact_closedBall _ _).measure_lt_top
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) r)) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  have : IsFiniteMeasure lam := by rw [hlam]; infer_instance
  have mA : ∀ a : ℝ × ℝ, Measurable fun v : ℝ × ℝ => a + v := fun a => measurable_const_add a
  have hinv : (volume : Measure (ℝ × ℝ)).IsAddLeftInvariant := by
    rw [Measure.volume_eq_prod]; infer_instance
  set κ : Measure (ℝ × ℝ) := ∑ i ∈ Finset.range (L + 1), lam.map (fun v => f i + v) with hκ
  have hκμ : κ ≤ μ := by
    refine Measure.le_iff.2 fun S hS => ?_
    have h1 : ∀ i ∈ Finset.range (L + 1), (lam.map (fun v => f i + v)) S
        ≤ (c : ENNReal) * volume (S ∩ Metric.closedBall 0 R) := by
      intro i hi'
      rw [Measure.map_apply (mA _) hS, hlam, smul_apply,
        Measure.restrict_apply ((mA _) hS), ← measure_preimage_add volume (f i) (S ∩ Metric.closedBall 0 R)]
      refine mul_le_mul_right ?_ _
      refine measure_mono fun v hv => ⟨hv.1, ?_⟩
      have h2 : ‖f i‖ ≤ ∑ i ∈ Finset.range (L + 1), ‖f i‖ :=
        Finset.single_le_sum (f := fun i => ‖f i‖) (fun _ _ => norm_nonneg _) hi'
      have h3 : ‖v‖ ≤ r := by simpa using hv.2
      have h4 : r ≤ 1 := min_le_right _ _
      show f i + v ∈ Metric.closedBall 0 R
      rw [mem_closedBall_zero_iff]
      linarith [norm_add_le (f i) v]
    rw [hκ, _root_.sum_apply]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
    have h5 : ((L + 1 : ℕ) : ENNReal) * (c : ENNReal) = (ε : ENNReal) := by
      have : ((L + 1 : ℕ) : NNReal) * c = ε := by
        rw [hc]; push_cast; field_simp
      rw [← this]; push_cast; rfl
    rw [h5]
    have h6 := Measure.le_iff.1 hεμ S hS
    rwa [smul_apply, Measure.restrict_apply hS] at h6
  have : IsFiniteMeasure κ := ⟨(hκμ Set.univ).trans_lt (measure_lt_top _ _)⟩
  have hsub : (μ - κ) + κ = μ := Measure.sub_add_cancel_of_le hκμ
  set μ₀ := μ - κ with hμ₀
  have mT := hT.measurable
  have mU := hU.measurable
  have mP : ∀ a b : ℝ × ℝ, Measurable fun v : ℝ × ℝ => (T (a + v), U (b + v)) := fun a b =>
    (mT.comp (mA a)).prodMk (mU.comp (mA b))
  have mTp : Measurable fun p : ℝ × ℝ => (T p, U p) := mT.prodMk mU
  set π₁ : Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
    ∑ i ∈ Finset.range L, lam.map (fun v => (T (f i + v), U (f (i + 1) + v))) with hπ₁
  set π₂ : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := lam.map (fun v => (T (f L + v), U (f 0 + v))) with hπ₂
  refine ⟨μ₀.map (fun p => (T p, U p)) + (π₁ + π₂), ?_, ?_, ?_⟩
  · rw [Measure.map_add _ _ measurable_fst, Measure.map_add _ _ measurable_fst,
      Measure.map_map measurable_fst mTp, hπ₁, Measure.map_finset_sum measurable_fst.aemeasurable, hπ₂,
      Measure.map_map measurable_fst (mP _ _)]
    have e1 : ∀ i ∈ Finset.range L, (lam.map (fun v => (T (f i + v), U (f (i + 1) + v)))).map Prod.fst
        = (lam.map fun v => f i + v).map T := fun i _ => by
      rw [Measure.map_map measurable_fst (mP _ _), Measure.map_map mT (mA _)]; rfl
    rw [Finset.sum_congr rfl e1]
    conv_rhs => rw [← hsub, Measure.map_add _ _ mT, hκ, Measure.map_finset_sum mT.aemeasurable,
      Finset.sum_range_succ, Measure.map_map mT (mA _)]
    rfl
  · rw [Measure.map_add _ _ measurable_snd, Measure.map_add _ _ measurable_snd,
      Measure.map_map measurable_snd mTp, hπ₁, Measure.map_finset_sum measurable_snd.aemeasurable, hπ₂,
      Measure.map_map measurable_snd (mP _ _)]
    have e1 : ∀ i ∈ Finset.range L, (lam.map (fun v => (T (f i + v), U (f (i + 1) + v)))).map Prod.snd
        = (lam.map fun v => f (i + 1) + v).map U := fun i _ => by
      rw [Measure.map_map measurable_snd (mP _ _), Measure.map_map mU (mA _)]; rfl
    rw [Finset.sum_congr rfl e1]
    conv_rhs => rw [← hsub, Measure.map_add _ _ mU, hκ, Measure.map_finset_sum mU.aemeasurable,
      Finset.sum_range_succ', Measure.map_map mU (mA _)]
    rfl
  · have cc := dist1_continuous
    have csm : ∀ ν : Measure ((ℝ × ℝ) × (ℝ × ℝ)),
        AEStronglyMeasurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => dist1 w.1 w.2) ν :=
      fun ν => cc.aestronglyMeasurable
    have cG : Continuous fun p : ℝ × ℝ => dist1 (T p) (U p) := cc.comp (hT.prodMk hU)
    have iμ₀ : Integrable (fun p => dist1 (T p) (U p)) μ₀ :=
      hi.mono_measure (Measure.sub_le)
    have iL : ∀ a b : ℝ × ℝ, Integrable (fun v => dist1 (T (a + v)) (U (b + v))) lam := fun a b =>
      integrable_box (cd a b) c r
    have j0 : Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => dist1 w.1 w.2) (μ₀.map fun p => (T p, U p)) :=
      (integrable_map_measure (csm _) mTp.aemeasurable).2 iμ₀
    have j1 : ∀ a b : ℝ × ℝ, Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => dist1 w.1 w.2)
        (lam.map fun v => (T (a + v), U (b + v))) := fun a b =>
      (integrable_map_measure (csm _) (mP a b).aemeasurable).2 (iL a b)
    have k1 : ∀ a b : ℝ × ℝ, ∫ w, dist1 w.1 w.2 ∂(lam.map fun v => (T (a + v), U (b + v)))
        = ∫ v, dist1 (T (a + v)) (U (b + v)) ∂lam := fun a b =>
      integral_map (mP a b).aemeasurable (csm _)
    have jκ : ∀ i ∈ Finset.range (L + 1),
        Integrable (fun p => dist1 (T p) (U p)) (lam.map fun v => f i + v) := fun i _ =>
      (integrable_map_measure cG.aestronglyMeasurable (mA _).aemeasurable).2 (iL _ _)
    have E1 : ∫ w, dist1 w.1 w.2 ∂(μ₀.map (fun p => (T p, U p)) + (π₁ + π₂))
        = ∫ p, dist1 (T p) (U p) ∂μ₀ + (∑ i ∈ Finset.range L, ∫ v, dist1 (T (f i + v)) (U (f (i + 1) + v)) ∂lam
          + ∫ v, dist1 (T (f L + v)) (U (f 0 + v)) ∂lam) := by
      have jπ₁ : Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => dist1 w.1 w.2) π₁ :=
        integrable_finsetSum_measure.2 fun i _ => j1 _ _
      rw [integral_add_measure j0 (jπ₁.add_measure (j1 _ _)), integral_add_measure jπ₁ (j1 _ _),
        integral_map mTp.aemeasurable (csm _), hπ₁, integral_finsetSum_measure fun i _ => j1 _ _, k1,
        Finset.sum_congr rfl fun i _ => k1 _ _]
    have E2 : ∫ p, dist1 (T p) (U p) ∂μ = ∫ p, dist1 (T p) (U p) ∂μ₀
        + ∑ i ∈ Finset.range (L + 1), ∫ v, dist1 (T (f i + v)) (U (f i + v)) ∂lam := by
      conv_lhs => rw [← hsub]
      rw [integral_add_measure iμ₀ (integrable_finsetSum_measure.2 jκ), integral_finsetSum_measure jκ]
      congr 1
      exact Finset.sum_congr rfl fun i _ =>
        integral_map (mA _).aemeasurable cG.aestronglyMeasurable
    have E3 : ∫ v, D v ∂lam = ∑ i ∈ Finset.range L, ∫ v, dist1 (T (f i + v)) (U (f (i + 1) + v)) ∂lam
          + ∫ v, dist1 (T (f L + v)) (U (f 0 + v)) ∂lam
          - ∑ i ∈ Finset.range (L + 1), ∫ v, dist1 (T (f i + v)) (U (f i + v)) ∂lam := by
      have s1 : Integrable (fun v => ∑ i ∈ Finset.range L, dist1 (T (f i + v)) (U (f (i + 1) + v))) lam :=
        integrable_finsetSum _ fun i _ => iL _ _
      have s2 : Integrable (fun v => ∑ i ∈ Finset.range (L + 1), dist1 (T (f i + v)) (U (f i + v))) lam :=
        integrable_finsetSum _ fun i _ => iL _ _
      have s3 : Integrable (fun v => ∑ i ∈ Finset.range L, dist1 (T (f i + v)) (U (f (i + 1) + v))
          + dist1 (T (f L + v)) (U (f 0 + v))) lam := s1.add (iL _ _)
      rw [hD, integral_sub s3 s2, integral_add s1 (iL _ _), integral_finsetSum _ fun i _ => iL _ _,
        integral_finsetSum _ fun i _ => iL _ _]
    have iD : Integrable D lam := integrable_box cD c r
    have E4 : ∫ v, D v ∂lam ≤ ∫ _, D 0 / 2 ∂lam := by
      refine integral_mono_ae iD (integrable_const _) ?_
      rw [hlam]
      refine Measure.ae_smul_measure ?_ c
      exact (ae_restrict_iff' measurableSet_closedBall).2 (Filter.Eventually.of_forall hDr)
    have hmass : 0 < lam.real Set.univ := by
      rw [measureReal_def, ENNReal.toReal_pos_iff]
      refine ⟨?_, measure_lt_top _ _⟩
      rw [hlam, smul_apply, Measure.restrict_apply_univ]
      have := Metric.measure_closedBall_pos volume (0 : ℝ × ℝ) hr0
      exact ENNReal.mul_pos (by simpa using hc0.ne') this.ne'
    rw [integral_const, smul_eq_mul] at E4
    have E5 : ∫ v, D v ∂lam < 0 := by nlinarith
    rw [E1, E2]
    rw [E3] at E5
    linarith

/-- The measure on the line with density `exp (-x²/2)`. -/
noncomputable def bell : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (Real.exp (-x ^ 2 / 2))

/-- The standard normal law: density proportional to `exp (-x²/2)`, total mass one. -/
noncomputable def stdNormal : Measure ℝ := (bell Set.univ)⁻¹ • bell

theorem integrable_exp_neg_abs : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
  have h1 : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Set.Ioi 0) := by
    refine integrableOn_Ioi_deriv_of_nonneg' (g := fun x => -Real.exp (-x)) (l := -0)
      (fun x _ => ?_) (fun x _ => (Real.exp_pos _).le) ?_
    · have h : HasDerivAt (fun x : ℝ => -Real.exp (-x)) (-(Real.exp (-x) * -1)) x :=
        ((hasDerivAt_neg x).exp).neg
      exact h.congr_deriv (by ring)
    · exact (Real.tendsto_exp_neg_atTop_nhds_zero).neg
  have h2 : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Set.Ioi 0) :=
    h1.congr_fun (fun x hx => by simp only [abs_of_pos (Set.mem_Ioi.1 hx)]) measurableSet_Ioi
  have h3 : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Set.Iio 0) := by
    have := (MeasurePreserving.integrableOn_comp_preimage (Measure.measurePreserving_neg volume)
      (Homeomorph.neg ℝ).measurableEmbedding (f := fun x : ℝ => Real.exp (-|x|)) (s := Set.Ioi 0)).2 h2
    have e : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi 0 = Set.Iio 0 := by ext x; simp
    have e2 : (fun x : ℝ => Real.exp (-|x|)) ∘ Neg.neg = fun x : ℝ => Real.exp (-|x|) := by
      ext x; simp
    rwa [e, e2] at this
  have h4 : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Set.Iic 0) :=
    (integrableOn_Iic_iff_integrableOn_Iio (by finiteness)).2 h3
  have := h4.union h2
  rwa [Set.Iic_union_Ioi, integrableOn_univ] at this

theorem bell_bound (x : ℝ) : (1 + |x|) * Real.exp (-x ^ 2 / 2) ≤ Real.exp 2 * Real.exp (-|x|) := by
  have h1 : 1 + |x| ≤ Real.exp |x| := by linarith [Real.add_one_le_exp |x|]
  have h2 : Real.exp |x| * Real.exp (-x ^ 2 / 2) ≤ Real.exp 2 * Real.exp (-|x|) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith [sq_nonneg (|x| - 2), sq_abs x]
  exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans h2

theorem integrable_bell_density : Integrable (fun x : ℝ => Real.exp (-x ^ 2 / 2)) := by
  refine (integrable_exp_neg_abs.const_mul (Real.exp 2)).mono' (by fun_prop) ?_
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine le_trans ?_ (bell_bound x)
  nlinarith [abs_nonneg x, Real.exp_pos (-x ^ 2 / 2)]

theorem measurable_bell_density : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-x ^ 2 / 2)) := by
  fun_prop

theorem integrable_id_bell : Integrable (fun x : ℝ => x) bell := by
  rw [bell, integrable_withDensity_iff measurable_bell_density
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine (integrable_exp_neg_abs.const_mul (Real.exp 2)).mono' (by fun_prop) ?_
  refine Filter.Eventually.of_forall fun x => ?_
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_eq_abs]
  refine le_trans ?_ (bell_bound x)
  nlinarith [abs_nonneg x, Real.exp_pos (-x ^ 2 / 2)]

theorem bell_univ_ne_top : bell Set.univ ≠ ⊤ := by
  rw [bell, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have := integrable_bell_density.lintegral_lt_top
  exact this.ne

theorem bell_univ_ne_zero : bell Set.univ ≠ 0 := by
  rw [bell, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  intro h
  rw [lintegral_eq_zero_iff measurable_bell_density] at h
  have h2 : ∀ᵐ _ : ℝ, False := h.mono fun x hx => by
    have : 0 < ENNReal.ofReal (Real.exp (-x ^ 2 / 2)) := ENNReal.ofReal_pos.2 (Real.exp_pos _)
    exact this.ne' hx
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at h2
  exact NeZero.ne (volume : Measure ℝ) h2

instance : IsProbabilityMeasure stdNormal := by
  refine ⟨?_⟩
  rw [stdNormal, smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel bell_univ_ne_zero bell_univ_ne_top

theorem integrable_id_stdNormal : Integrable (fun x : ℝ => x) stdNormal :=
  integrable_id_bell.smul_measure (ENNReal.inv_ne_top.2 bell_univ_ne_zero)

/-- Two independent standard normal variables. -/
noncomputable def normal2 : Measure (ℝ × ℝ) := stdNormal.prod stdNormal

instance : IsProbabilityMeasure normal2 := by unfold normal2; infer_instance

/-- The density of `normal2`, with its constant. -/
noncomputable def density2 (p : ℝ × ℝ) : ENNReal :=
  (bell Set.univ)⁻¹ * (bell Set.univ)⁻¹ * ENNReal.ofReal (Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2))

theorem measurable_density2 : Measurable density2 := by unfold density2; fun_prop

instance : SFinite bell := by unfold bell; infer_instance

theorem normal2_eq : normal2 = volume.withDensity density2 := by
  have h0 : bell.prod bell = volume.withDensity
      fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) := by
    rw [bell, prod_withDensity measurable_bell_density measurable_bell_density, Measure.volume_eq_prod]
    congr 1; ext p
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  have hc : (bell Set.univ)⁻¹ * (bell Set.univ)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 bell_univ_ne_zero) (ENNReal.inv_ne_top.2 bell_univ_ne_zero)
  rw [normal2, stdNormal, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, h0,
    ← withDensity_smul' _ _ hc]
  rfl

/-- `normal2` does not change under a rotation. -/
theorem rotation {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    MeasurePreserving (fun p : ℝ × ℝ => (a * p.1 + b * p.2, -b * p.1 + a * p.2)) normal2 normal2 := by
  set A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![a, b; -b, a] with hA
  have eA : (fun p : ℝ × ℝ => (a * p.1 + b * p.2, -b * p.1 + a * p.2)) = A := by
    ext p <;> simp [hA, Matrix.toLin_finTwoProd_apply]
  have hd : LinearMap.det A = 1 := by
    rw [hA, LinearMap.det_toLin, Matrix.det_fin_two_of]; linarith
  have hhaar : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have mR : Measurable fun p : ℝ × ℝ => (a * p.1 + b * p.2, -b * p.1 + a * p.2) := by fun_prop
  have hv : MeasurePreserving (fun p : ℝ × ℝ => (a * p.1 + b * p.2, -b * p.1 + a * p.2))
      (volume : Measure (ℝ × ℝ)) volume := by
    refine ⟨mR, ?_⟩
    rw [eA, Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hd]; exact one_ne_zero), hd]
    simp
  refine ⟨mR, ?_⟩
  ext S hS
  rw [Measure.map_apply mR hS, normal2_eq, withDensity_apply _ (mR hS), withDensity_apply _ hS,
    ← hv.setLIntegral_comp_preimage hS measurable_density2]
  refine lintegral_congr fun p => ?_
  unfold density2
  congr 4
  linear_combination (p.1 ^ 2 + p.2 ^ 2) * h

theorem normal2_lower (R : ℝ) :
    ∃ ε : NNReal, 0 < ε ∧ ε • volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R) ≤ normal2 := by
  set C := (bell Set.univ)⁻¹ * (bell Set.univ)⁻¹ with hC
  have hc : C ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 bell_univ_ne_zero) (ENNReal.inv_ne_top.2 bell_univ_ne_zero)
  have hc0 : C ≠ 0 := mul_ne_zero (ENNReal.inv_ne_zero.2 bell_univ_ne_top) (ENNReal.inv_ne_zero.2 bell_univ_ne_top)
  refine ⟨C.toNNReal * Real.toNNReal (Real.exp (-R ^ 2)), ?_, ?_⟩
  · exact mul_pos (ENNReal.toNNReal_pos hc0 hc) (Real.toNNReal_pos.2 (Real.exp_pos _))
  · set ε := C.toNNReal * Real.toNNReal (Real.exp (-R ^ 2)) with hε
    have e : ε • volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)
        = volume.withDensity ((Metric.closedBall (0 : ℝ × ℝ) R).indicator fun _ => (ε : ENNReal)) := by
      rw [withDensity_indicator measurableSet_closedBall, withDensity_const]; rfl
    rw [e, normal2_eq]
    refine withDensity_mono (Filter.Eventually.of_forall fun p => ?_)
    refine Set.indicator_le (fun p hp => ?_) p
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hp
    unfold density2
    rw [hε, ENNReal.coe_mul, ENNReal.coe_toNNReal hc]
    refine mul_le_mul_right ?_ _
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h1 : p.1 ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hp.1).1]) (abs_le.1 hp.1).2
    have h2 : p.2 ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hp.2).1]) (abs_le.1 hp.2).2
    linarith

/-- The mean absolute value of a standard normal variable. -/
noncomputable def meanAbs : ℝ := ∫ x, |x| ∂stdNormal

theorem fst_normal2 : normal2.map Prod.fst = stdNormal := by simp [normal2]
theorem snd_normal2 : normal2.map Prod.snd = stdNormal := by simp [normal2]

theorem linear_map_normal2 {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    normal2.map (fun p => a * p.1 + b * p.2) = stdNormal := by
  have h1 := (rotation h).map_eq
  have h2 : (normal2.map fun p : ℝ × ℝ => (a * p.1 + b * p.2, -b * p.1 + a * p.2)).map Prod.fst
      = stdNormal := by rw [h1, fst_normal2]
  rwa [Measure.map_map measurable_fst (rotation h).measurable] at h2

theorem mean_abs_linear {a b σ : ℝ} (hσ : 0 < σ) (h : a ^ 2 + b ^ 2 = σ ^ 2) :
    ∫ p, |a * p.1 + b * p.2| ∂normal2 = σ * meanAbs := by
  have h1 : (a / σ) ^ 2 + (b / σ) ^ 2 = 1 := by field_simp; exact h
  have h2 := linear_map_normal2 h1
  have m : Measurable fun p : ℝ × ℝ => a / σ * p.1 + b / σ * p.2 := by fun_prop
  rw [meanAbs, ← h2, integral_map m.aemeasurable continuous_abs.aestronglyMeasurable,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  show |a * p.1 + b * p.2| = σ * |a / σ * p.1 + b / σ * p.2|
  rw [← abs_of_pos hσ, ← abs_mul, abs_of_pos hσ]
  congr 1; field_simp

/-- The map that turns two independent variables `(x, z)` into the pair `(r x, ρ x + s z)`. -/
def mix (r ρ s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (r * p.1, ρ * p.1 + s * p.2)

/-- The map that turns two independent variables `(x, z)` into the independent pair `(r x, z)`. -/
def stretch (r : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (r * p.1, p.2)

theorem mix_continuous (r ρ s : ℝ) : Continuous (mix r ρ s) := by unfold mix; fun_prop

theorem stretch_continuous (r : ℝ) : Continuous (stretch r) := by unfold stretch; fun_prop

/-- Points that show that the vertical plan is not cyclically monotone, for positive `ρ`. -/
theorem exists_cycle_pos {r ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) (h : ρ ^ 2 + s ^ 2 = 1)
    (hr : 1 ≤ r) (hlt : ρ * (1 + r ^ 2) < 2 * r) :
    ∃ (f : ℕ → ℝ × ℝ) (L : ℕ),
      ∑ i ∈ Finset.range L, dist1 (mix r ρ s (f i)) (stretch r (f (i + 1))) + dist1 (mix r ρ s (f L)) (stretch r (f 0))
        < ∑ i ∈ Finset.range (L + 1), dist1 (mix r ρ s (f i)) (stretch r (f i)) := by
  have hs1 : s < 1 := by nlinarith
  have hρ1 : ρ < 1 := by nlinarith
  obtain ⟨k, hk1, hkρ⟩ : ∃ k : ℝ, r < k ∧ k * (1 - s) = ρ := by
    refine ⟨(1 + s) / ρ, ?_, ?_⟩
    · exact not_le.1 fun hc => absurd ((threshold_iff hρ hs h hr).1 hc) (not_le.2 hlt)
    · field_simp; nlinarith
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < (k - r) / (k + r) by
    apply div_pos <;> linarith) hs1
  have hq0 : 0 < s ^ (m + 1) := pow_pos hs _
  have hq : s ^ (m + 1) * (k + r) < k - r := by
    have h1 : s ^ (m + 1) ≤ s ^ m := pow_le_pow_of_le_one hs.le hs1.le (Nat.le_succ m)
    rw [lt_div_iff₀ (by linarith)] at hm
    nlinarith
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H * (1 + s ^ (m + 1)) = k := ⟨k / (1 + s ^ (m + 1)), by field_simp⟩
  have hH0 : 0 < H := by
    by_contra hn
    push Not at hn
    nlinarith
  have hgain : r < H * (1 - s ^ (m + 1)) := by
    have : 0 < (H * (1 - s ^ (m + 1)) - r) * (1 + s ^ (m + 1)) := by
      have e : (H * (1 - s ^ (m + 1)) - r) * (1 + s ^ (m + 1))
          = H * (1 + s ^ (m + 1)) * (1 - s ^ (m + 1)) - r * (1 + s ^ (m + 1)) := by ring
      rw [e, hH]; linarith
    have := (mul_pos_iff_of_pos_right (by linarith : 0 < 1 + s ^ (m + 1))).1 this
    linarith
  set f : ℕ → ℝ × ℝ := fun i => if i < m + 1 then (0, s ^ i * H) else (1, k - s ^ (i - (m + 1)) * H) with hf
  have lo : ∀ i, i < m + 1 → f i = (0, s ^ i * H) := fun i hi => by simp only [hf, ite_eq_left hi]
  have hi : ∀ j, f (m + 1 + j) = (1, k - s ^ j * H) := fun j => by
    simp only [hf, ite_eq_right (by omega : ¬ m + 1 + j < m + 1), Nat.add_sub_cancel_left]
  have Tlo : ∀ i, i < m + 1 → mix r ρ s (f i) = (0, s ^ (i + 1) * H) := fun i h' => by
    rw [lo i h']; simp only [mix, Prod.mk.injEq]; constructor <;> ring
  have Thi : ∀ j, mix r ρ s (f (m + 1 + j)) = (r, k - s ^ (j + 1) * H) := fun j => by
    rw [hi j, ← hkρ]; simp only [mix, Prod.mk.injEq]; constructor <;> ring
  have hmono : ∀ i, 0 ≤ s ^ i * H - s ^ (i + 1) * H := fun i => by
    have : s ^ i * H - s ^ (i + 1) * H = s ^ i * H * (1 - s) := by ring
    rw [this]
    have := pow_pos hs i
    have h3 : 0 < 1 - s := by linarith
    positivity
  refine ⟨f, m + 1 + m, ?_⟩
  have z1 : ∀ i ∈ Finset.range m, dist1 (mix r ρ s (f i)) (stretch r (f (i + 1))) = 0 := fun i h' => by
    have h2 := Finset.mem_range.1 h'
    rw [Tlo i (by omega), lo (i + 1) (by omega)]; simp [dist1, stretch]
  have z2 : ∀ j ∈ Finset.range m, dist1 (mix r ρ s (f (m + 1 + j))) (stretch r (f (m + 1 + j + 1))) = 0 := fun j _ => by
    rw [Thi j, add_assoc, hi (j + 1)]; simp [dist1, stretch]
  have e1 : dist1 (mix r ρ s (f m)) (stretch r (f (m + 1))) = r := by
    have h1 := hi 0
    rw [add_zero] at h1
    rw [Tlo m (by omega), h1]
    have : s ^ (m + 1) * H - (k - s ^ 0 * H) = 0 := by rw [← hH]; ring
    simp only [dist1, stretch]; rw [this]; simp [abs_of_pos (by linarith : 0 < r)]
  have e2 : dist1 (mix r ρ s (f (m + 1 + m))) (stretch r (f 0)) = r := by
    rw [Thi m, lo 0 (by omega)]
    have : k - s ^ (m + 1) * H - s ^ 0 * H = 0 := by rw [← hH]; ring
    simp only [dist1, stretch]; rw [this]; simp [abs_of_pos (by linarith : 0 < r)]
  have o1 : ∀ i ∈ Finset.range (m + 1), dist1 (mix r ρ s (f i)) (stretch r (f i)) = s ^ i * H - s ^ (i + 1) * H :=
    fun i h' => by
      rw [Tlo i (Finset.mem_range.1 h'), lo i (Finset.mem_range.1 h')]
      simp only [dist1, stretch, mul_zero, sub_self, abs_zero, zero_add]
      rw [abs_sub_comm, abs_of_nonneg (hmono i)]
  have o2 : ∀ j ∈ Finset.range (m + 1), dist1 (mix r ρ s (f (m + 1 + j))) (stretch r (f (m + 1 + j)))
      = s ^ j * H - s ^ (j + 1) * H := fun j _ => by
      rw [Thi j, hi j]
      simp only [dist1, stretch, mul_one, sub_self, abs_zero, zero_add]
      rw [show k - s ^ (j + 1) * H - (k - s ^ j * H) = s ^ j * H - s ^ (j + 1) * H by ring,
        abs_of_nonneg (hmono j)]
  rw [Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_eq_zero z1, Finset.sum_eq_zero z2, e1, e2,
    add_assoc (m + 1) m 1, Finset.sum_range_add, Finset.sum_congr rfl o1, Finset.sum_congr rfl o2,
    Finset.sum_range_sub' (fun i => s ^ i * H)]
  simp only [pow_zero, one_mul]
  linarith

theorem exists_cycle {r ρ s : ℝ} (hρ : ρ ≠ 0) (hs : 0 < s) (h : ρ ^ 2 + s ^ 2 = 1)
    (hr : 1 ≤ r) (hlt : |ρ| * (1 + r ^ 2) < 2 * r) :
    ∃ (f : ℕ → ℝ × ℝ) (L : ℕ),
      ∑ i ∈ Finset.range L, dist1 (mix r ρ s (f i)) (stretch r (f (i + 1))) + dist1 (mix r ρ s (f L)) (stretch r (f 0))
        < ∑ i ∈ Finset.range (L + 1), dist1 (mix r ρ s (f i)) (stretch r (f i)) := by
  rcases lt_or_gt_of_ne hρ with hn | hp
  · obtain ⟨f, L, hfL⟩ := exists_cycle_pos (neg_pos.2 hn) hs (by rw [neg_sq]; exact h) hr
      (by rwa [abs_of_neg hn] at hlt)
    refine ⟨fun i => ((f i).1, -(f i).2), L, ?_⟩
    have e : ∀ p q : ℝ × ℝ, dist1 (mix r ρ s (p.1, -p.2)) (stretch r (q.1, -q.2))
        = dist1 (mix r (-ρ) s p) (stretch r q) := by
      intro p q
      simp only [dist1, mix, stretch]
      rw [← abs_neg (ρ * p.1 + s * -p.2 - -q.2)]
      congr 2; ring
    simpa only [e] using hfL
  · exact exists_cycle_pos hp hs h hr (by rwa [abs_of_pos hp] at hlt)

/-- The bivariate normal law with means `0`, standard deviations `r` and `1` and correlation `ρ`: the law of
`(r x, ρ x + √(1-ρ²) z)` for independent standard normal `x` and `z`. -/
noncomputable def binormal (r ρ : ℝ) : Measure (ℝ × ℝ) := normal2.map (mix r ρ √(1 - ρ ^ 2))

/-- Earth mover's covariance of the pair of coordinates of `P`: the least mean of `|x-x'| + |y-y'|` over
all couplings of `P` with the product of its two marginals. -/
noncomputable def eCov (P : Measure (ℝ × ℝ)) : ℝ :=
  sInf {c | ∃ π : Measure ((ℝ × ℝ) × (ℝ × ℝ)), π.map Prod.fst = P ∧
    π.map Prod.snd = (P.map Prod.fst).prod (P.map Prod.snd) ∧
    c = ∫ w, (|w.1.1 - w.2.1| + |w.1.2 - w.2.2|) ∂π}

/-- Earth mover's variance on the line, that is, Gini's mean difference `E|x - x'|`. -/
noncomputable def eVar (μ : Measure ℝ) : ℝ := ∫ p, |p.1 - p.2| ∂(μ.prod μ)

/-- Earth mover's correlation. -/
noncomputable def eCor (P : Measure (ℝ × ℝ)) : ℝ :=
  eCov P / min (eVar (P.map Prod.fst)) (eVar (P.map Prod.snd))

theorem sq_add_sq_sqrt {ρ : ℝ} (h1 : |ρ| < 1) : ρ ^ 2 + √(1 - ρ ^ 2) ^ 2 = 1 := by
  rw [Real.sq_sqrt (by have := sq_lt_one_iff_abs_lt_one ρ |>.2 h1; linarith)]; ring

theorem binormal_fst (r ρ : ℝ) : (binormal r ρ).map Prod.fst = stdNormal.map (r * ·) := by
  rw [binormal, Measure.map_map measurable_fst (mix_continuous _ _ _).measurable, ← fst_normal2,
    Measure.map_map (measurable_const_mul r) measurable_fst]
  rfl

theorem binormal_snd (r : ℝ) {ρ : ℝ} (h1 : |ρ| < 1) : (binormal r ρ).map Prod.snd = stdNormal := by
  rw [binormal, Measure.map_map measurable_snd (mix_continuous _ _ _).measurable]
  exact linear_map_normal2 (sq_add_sq_sqrt h1)

theorem prod_marginals (r : ℝ) : (stdNormal.map (r * ·)).prod stdNormal = normal2.map (stretch r) := by
  conv_lhs => rw [← Measure.map_id (μ := stdNormal), Measure.map_map (measurable_const_mul r) measurable_id]
  rw [Measure.map_prod_map _ _ ((measurable_const_mul r).comp measurable_id) measurable_id]
  rfl

theorem eVar_stdNormal : eVar stdNormal = √2 * meanAbs := by
  rw [eVar, ← mean_abs_linear (a := 1) (b := -1) (Real.sqrt_pos.2 two_pos)
    (by rw [Real.sq_sqrt two_pos.le]; norm_num)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  show |p.1 - p.2| = |1 * p.1 + -1 * p.2|
  congr 1; ring

theorem eVar_scaled {r : ℝ} (hr : 0 ≤ r) : eVar (stdNormal.map (r * ·)) = r * eVar stdNormal := by
  have m : Measurable (r * · : ℝ → ℝ) := measurable_const_mul r
  rw [eVar, eVar, Measure.map_prod_map _ _ m m, integral_map (m.prodMap m).aemeasurable
    (by fun_prop : Continuous fun p : ℝ × ℝ => |p.1 - p.2|).aestronglyMeasurable, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  show |r * p.1 - r * p.2| = r * |p.1 - p.2|
  rw [← mul_sub, abs_mul, abs_of_nonneg hr]

theorem meanAbs_nonneg : 0 ≤ meanAbs := integral_nonneg fun _ => abs_nonneg _

theorem eCor_binormal {r ρ : ℝ} (hr : 1 ≤ r) (h1 : |ρ| < 1) :
    eCor (binormal r ρ) = eCov (binormal r ρ) / (√2 * meanAbs) := by
  have h0 : 0 ≤ √2 * meanAbs := mul_nonneg (Real.sqrt_nonneg _) meanAbs_nonneg
  rw [eCor, binormal_fst, binormal_snd r h1, eVar_scaled (by linarith), eVar_stdNormal,
    min_eq_right (le_mul_of_one_le_left h0 hr)]

theorem finiteMean_normal2 : FiniteMean normal2 :=
  ⟨integrable_id_stdNormal.comp_fst stdNormal, integrable_id_stdNormal.comp_snd stdNormal⟩

theorem finiteMean_binormal (r ρ : ℝ) : FiniteMean (binormal r ρ) := by
  have mT := (mix_continuous r ρ √(1 - ρ ^ 2)).measurable.aemeasurable (μ := normal2)
  refine ⟨(integrable_map_measure continuous_fst.aestronglyMeasurable mT).2 (finiteMean_normal2.1.const_mul r),
    (integrable_map_measure continuous_snd.aestronglyMeasurable mT).2 ?_⟩
  exact (finiteMean_normal2.1.const_mul ρ).add (finiteMean_normal2.2.const_mul _)

theorem finiteMean_stretch (r : ℝ) : FiniteMean (normal2.map (stretch r)) := by
  have mT := (stretch_continuous r).measurable.aemeasurable (μ := normal2)
  exact ⟨(integrable_map_measure continuous_fst.aestronglyMeasurable mT).2 (finiteMean_normal2.1.const_mul r),
    (integrable_map_measure continuous_snd.aestronglyMeasurable mT).2 finiteMean_normal2.2⟩

/-- The costs of all plans in the definition of `eCov (binormal r ρ)`. -/
def planCosts (r ρ : ℝ) : Set ℝ :=
  {c | ∃ π : Measure ((ℝ × ℝ) × (ℝ × ℝ)), π.map Prod.fst = binormal r ρ ∧
    π.map Prod.snd = normal2.map (stretch r) ∧ c = ∫ w, (|w.1.1 - w.2.1| + |w.1.2 - w.2.2|) ∂π}

theorem eCov_binormal (r : ℝ) {ρ : ℝ} (h1 : |ρ| < 1) : eCov (binormal r ρ) = sInf (planCosts r ρ) := by
  rw [eCov, binormal_fst, binormal_snd r h1, prod_marginals]; rfl

theorem planCosts_bddBelow (r ρ : ℝ) : BddBelow (planCosts r ρ) := by
  refine ⟨0, ?_⟩
  rintro c ⟨π', -, -, rfl⟩
  exact integral_nonneg fun w => by positivity

/-- The cost of the vertical plan, which gives the value in Conjecture 1. -/
theorem vertical_cost (r : ℝ) {ρ : ℝ} (h0 : ρ ≠ 0) (h1 : |ρ| < 1) :
    ∫ p, dist1 (mix r ρ √(1 - ρ ^ 2) p) (stretch r p) ∂normal2 = √(2 * (1 - √(1 - ρ ^ 2))) * meanAbs := by
  have h := sq_add_sq_sqrt h1
  have hs0 := Real.sqrt_nonneg (1 - ρ ^ 2)
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hs1 : √(1 - ρ ^ 2) < 1 := by nlinarith
  rw [← mean_abs_linear (a := ρ) (b := √(1 - ρ ^ 2) - 1) (Real.sqrt_pos.2 (by linarith))
    (by rw [Real.sq_sqrt (by linarith)]; nlinarith)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  show |r * p.1 - r * p.1| + |ρ * p.1 + √(1 - ρ ^ 2) * p.2 - p.2| = _
  rw [sub_self, abs_zero, zero_add]
  congr 1; ring

theorem vertical_mem (r : ℝ) {ρ : ℝ} (h0 : ρ ≠ 0) (h1 : |ρ| < 1) :
    √(2 * (1 - √(1 - ρ ^ 2))) * meanAbs ∈ planCosts r ρ := by
  have mT : Measurable fun p : ℝ × ℝ => (mix r ρ √(1 - ρ ^ 2) p, stretch r p) :=
    (mix_continuous _ _ _).measurable.prodMk (stretch_continuous r).measurable
  refine ⟨normal2.map fun p => (mix r ρ √(1 - ρ ^ 2) p, stretch r p), ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst mT]; rfl
  · rw [Measure.map_map measurable_snd mT]; rfl
  · rw [← vertical_cost r h0 h1]
    exact (integral_map mT.aemeasurable dist1_continuous.aestronglyMeasurable).symm

/-- Below the threshold some plan costs less than the vertical plan. -/
theorem eCov_lt {r ρ : ℝ} (hr : 1 ≤ r) (h0 : ρ ≠ 0) (h1 : |ρ| < 1) (hlt : |ρ| * (1 + r ^ 2) < 2 * r) :
    0 ≤ eCov (binormal r ρ) ∧ eCov (binormal r ρ) < √(2 * (1 - √(1 - ρ ^ 2))) * meanAbs := by
  have h := sq_add_sq_sqrt h1
  have hs : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (by
    have := sq_lt_one_iff_abs_lt_one ρ |>.2 h1; linarith)
  obtain ⟨f, L, hfL⟩ := exists_cycle h0 hs h hr hlt
  have hi : Integrable (fun p => dist1 (mix r ρ √(1 - ρ ^ 2) p) (stretch r p)) normal2 := by
    have i2 : Integrable (fun p : ℝ × ℝ => ρ * p.1 + √(1 - ρ ^ 2) * p.2 - p.2) normal2 :=
      ((finiteMean_normal2.1.const_mul ρ).add (finiteMean_normal2.2.const_mul _)).sub finiteMean_normal2.2
    have i1 : Integrable (fun p : ℝ × ℝ => r * p.1 - r * p.1) normal2 :=
      (finiteMean_normal2.1.const_mul r).sub (finiteMean_normal2.1.const_mul r)
    exact i1.abs.add i2.abs
  obtain ⟨π, p1, p2, p3⟩ := cycle_improves normal2_lower (mix_continuous r ρ √(1 - ρ ^ 2))
    (stretch_continuous r) hi f L hfL
  rw [vertical_cost r h0 h1] at p3
  rw [eCov_binormal r h1]
  refine ⟨Real.sInf_nonneg ?_, csInf_lt_of_lt (planCosts_bddBelow r ρ) ⟨π, p1, p2, rfl⟩ p3⟩
  rintro c ⟨π', -, -, rfl⟩
  exact integral_nonneg fun w => by positivity

theorem meanAbs_pos : 0 < meanAbs := by
  have h := eCov_lt (r := 1) (ρ := 1 / 2) le_rfl (by norm_num) (by rw [abs_of_pos] <;> norm_num)
    (by rw [abs_of_pos] <;> norm_num)
  have h2 : 0 < √(2 * (1 - √(1 - (1 / 2 : ℝ) ^ 2))) * meanAbs := h.1.trans_lt h.2
  by_contra hn
  exact absurd h2 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (not_lt.1 hn)))

/-- The lower bound that comes from the potential `-|y - u x / r|`. -/
theorem eCov_lower {r ρ u : ℝ} (hr : 1 ≤ r) (h0 : ρ ≠ 0) (h1 : |ρ| < 1) (hu : |u| ≤ r) :
    (√(1 + u ^ 2) - √(1 + u ^ 2 - 2 * ρ * u)) * meanAbs ≤ eCov (binormal r ρ) := by
  have h := sq_add_sq_sqrt h1
  have hr0 : 0 < r := by linarith
  have hρ2 : ρ ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one ρ).2 h1
  have hq : |u / r| ≤ 1 := by rw [abs_div, abs_of_pos hr0, div_le_one hr0]; exact hu
  have p1 : 0 < 1 + u ^ 2 := by positivity
  have p2 : 0 < 1 + u ^ 2 - 2 * ρ * u := by nlinarith [sq_nonneg (u - ρ)]
  have cg : Continuous fun p : ℝ × ℝ => |p.2 - u / r * p.1| := by fun_prop
  have a1 : ∫ p, |p.2 - u / r * p.1| ∂(normal2.map (stretch r)) = √(1 + u ^ 2) * meanAbs := by
    rw [integral_map (stretch_continuous _).measurable.aemeasurable cg.aestronglyMeasurable,
      ← mean_abs_linear (a := -u) (b := 1) (Real.sqrt_pos.2 p1) (by rw [Real.sq_sqrt p1.le]; ring)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    show |p.2 - u / r * (r * p.1)| = |-u * p.1 + 1 * p.2|
    congr 1; field_simp; ring
  have a2 : ∫ p, |p.2 - u / r * p.1| ∂(binormal r ρ) = √(1 + u ^ 2 - 2 * ρ * u) * meanAbs := by
    rw [binormal, integral_map (mix_continuous _ _ _).measurable.aemeasurable cg.aestronglyMeasurable,
      ← mean_abs_linear (a := ρ - u) (b := √(1 - ρ ^ 2)) (Real.sqrt_pos.2 p2)
        (by rw [Real.sq_sqrt p2.le]; linear_combination h)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    show |ρ * p.1 + √(1 - ρ ^ 2) * p.2 - u / r * (r * p.1)| = |(ρ - u) * p.1 + √(1 - ρ ^ 2) * p.2|
    congr 1; field_simp; ring
  rw [eCov_binormal r h1]
  refine le_csInf ⟨_, vertical_mem r h0 h1⟩ ?_
  rintro c ⟨π, k1, k2, rfl⟩
  have hb := coupling_lower_bound (finiteMean_binormal r ρ) (finiteMean_stretch r) hq π k1 k2
  rw [a1, a2] at hb
  simp only [cost, one_mul] at hb
  linarith

/-- **Conjecture 1 fails below the threshold.** `X` has standard deviation `r ≥ 1`, `Y` has standard deviation
`1`, the correlation `ρ` satisfies `0 < |ρ| < 1` and `|ρ| (1 + r²) < 2 r`. Then the earth mover's correlation is
strictly smaller than the conjectured value `√(1 - √(1-ρ²))`. -/
theorem eCor_lt_conjecture {r ρ : ℝ} (hr : 1 ≤ r) (h0 : ρ ≠ 0) (h1 : |ρ| < 1)
    (hlt : |ρ| * (1 + r ^ 2) < 2 * r) : eCor (binormal r ρ) < √(1 - √(1 - ρ ^ 2)) := by
  have hm := meanAbs_pos
  rw [eCor_binormal hr h1, div_lt_iff₀ (by positivity)]
  have h := (eCov_lt hr h0 h1 hlt).2
  rw [Real.sqrt_mul two_pos.le] at h
  linarith

/-- **Equal variances.** Conjecture 1 fails for every correlation `ρ` with `0 < |ρ| < 1`. -/
theorem eCor_lt_equal_variances {ρ : ℝ} (h0 : ρ ≠ 0) (h1 : |ρ| < 1) :
    eCor (binormal 1 ρ) < √(1 - √(1 - ρ ^ 2)) :=
  eCor_lt_conjecture le_rfl h0 h1 (by linarith)

/-- **Conjecture 1 holds from the threshold on.** -/
theorem eCor_eq_conjecture {r ρ : ℝ} (hr : 1 ≤ r) (h0 : ρ ≠ 0) (h1 : |ρ| < 1)
    (hle : 2 * r ≤ |ρ| * (1 + r ^ 2)) : eCor (binormal r ρ) = √(1 - √(1 - ρ ^ 2)) := by
  have hm := meanAbs_pos
  have h := sq_add_sq_sqrt h1
  have ha : 0 < |ρ| := abs_pos.2 h0
  have hs : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (by
    have := sq_lt_one_iff_abs_lt_one ρ |>.2 h1; linarith)
  have h' : |ρ| ^ 2 + √(1 - ρ ^ 2) ^ 2 = 1 := by rw [sq_abs]; exact h
  have hk := (threshold_iff ha hs h' hr).2 hle
  have up : eCov (binormal r ρ) ≤ √(2 * (1 - √(1 - ρ ^ 2))) * meanAbs := by
    rw [eCov_binormal r h1]
    exact csInf_le (planCosts_bddBelow r ρ) (vertical_mem r h0 h1)
  have low : √(2 * (1 - √(1 - ρ ^ 2))) * meanAbs ≤ eCov (binormal r ρ) := by
    generalize √(1 - ρ ^ 2) = s at *
    have hs1 : s < 1 := by nlinarith
    obtain ⟨u, hu, hu2, huρ⟩ : ∃ u : ℝ, |u| = (1 + s) / |ρ| ∧ u ^ 2 * ρ ^ 2 = (1 + s) ^ 2 ∧ ρ * u = 1 + s := by
      refine ⟨(1 + s) / ρ, ?_, ?_, ?_⟩
      · rw [abs_div, abs_of_pos (by linarith : 0 < 1 + s)]
      · field_simp
      · field_simp
    have hb := eCov_lower hr h0 h1 (hu.trans_le hk)
    -- `1 + u² - 2 ρ u = s² (1 + u²)` and `(1 - s)² (1 + u²) = 2 (1 - s)`
    have hρ2 : 0 < ρ ^ 2 := by positivity
    have e1 : ρ ^ 2 * (1 + u ^ 2) = 2 * (1 + s) := by linear_combination h + hu2
    have e2 : 1 + u ^ 2 - 2 * ρ * u = s ^ 2 * (1 + u ^ 2) := by
      have : ρ ^ 2 * (1 + u ^ 2) * (1 - s ^ 2) = ρ ^ 2 * (2 * (1 + s)) := by rw [e1, ← h]; ring
      have h3 : ρ ^ 2 * ((1 + u ^ 2) * (1 - s ^ 2) - 2 * (1 + s)) = 0 := by linear_combination this
      have h4 := (mul_eq_zero.1 h3).resolve_left hρ2.ne'
      linear_combination h4 - 2 * huρ
    have e3 : 2 * (1 - s) = (1 - s) ^ 2 * (1 + u ^ 2) := by
      have h3 : ρ ^ 2 * (2 * (1 - s) - (1 - s) ^ 2 * (1 + u ^ 2)) = 0 := by
        have : ρ ^ 2 = (1 - s) * (1 + s) := by linear_combination h
        calc ρ ^ 2 * (2 * (1 - s) - (1 - s) ^ 2 * (1 + u ^ 2))
            = ρ ^ 2 * (2 * (1 - s)) - (1 - s) ^ 2 * (ρ ^ 2 * (1 + u ^ 2)) := by ring
          _ = 0 := by rw [e1, this]; ring
      linarith [(mul_eq_zero.1 h3).resolve_left hρ2.ne']
    rw [e2, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le] at hb
    rw [e3, Real.sqrt_mul (sq_nonneg (1 - s)), Real.sqrt_sq (by linarith)]
    linarith
  rw [eCor_binormal hr h1, le_antisymm up low, Real.sqrt_mul two_pos.le]
  field_simp

/-- **Exactly when Conjecture 1 holds.** -/
theorem conjecture_iff {r ρ : ℝ} (hr : 1 ≤ r) (h0 : ρ ≠ 0) (h1 : |ρ| < 1) :
    eCor (binormal r ρ) = √(1 - √(1 - ρ ^ 2)) ↔ 2 * r ≤ |ρ| * (1 + r ^ 2) := by
  refine ⟨fun he => ?_, eCor_eq_conjecture hr h0 h1⟩
  by_contra hn
  exact (eCor_lt_conjecture hr h0 h1 (not_le.1 hn)).ne he

/-- The lower bound with `|u| = r`. Below the threshold it is the exact value according to the written proof. -/
theorem eCor_lower_bound {r ρ : ℝ} (hr : 1 ≤ r) (h0 : ρ ≠ 0) (h1 : |ρ| < 1) :
    (√(1 + r ^ 2) - √(1 + r ^ 2 - 2 * |ρ| * r)) / √2 ≤ eCor (binormal r ρ) := by
  have hm := meanAbs_pos
  obtain ⟨u, hu, hu2, huρ⟩ : ∃ u : ℝ, |u| = r ∧ u ^ 2 = r ^ 2 ∧ ρ * u = |ρ| * r := by
    rcases lt_or_gt_of_ne h0 with hn | hp
    · exact ⟨-r, by rw [abs_neg, abs_of_pos (by linarith)], by ring, by rw [abs_of_neg hn]; ring⟩
    · exact ⟨r, abs_of_pos (by linarith), rfl, by rw [abs_of_pos hp]⟩
  have h := eCov_lower hr h0 h1 hu.le
  rw [hu2, show 2 * ρ * u = 2 * |ρ| * r by linear_combination 2 * huρ] at h
  rw [eCor_binormal hr h1, div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : 0 ≤ √2 := Real.sqrt_nonneg 2
  nlinarith [mul_le_mul_of_nonneg_right h h2]

end OAMD.EarthMover
