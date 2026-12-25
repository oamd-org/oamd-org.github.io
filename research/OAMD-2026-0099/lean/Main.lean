import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.UnitInterval
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A lower bound of `10/9` for every randomized strategyproof rule that builds one of two facilities.
The two facilities are the Booleans `true` and `false`. An outcome `(j, y)` builds facility `j` at the point `y`. -/

open MeasureTheory

namespace OAMD.OneOfTwo

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Utility at the outcome `o` of an agent at `x` who wants only facility `j`: `1 - distance` if `j` is built, otherwise `0`. -/
noncomputable def util (j : Bool) (x : X) (o : Bool × X) : ℝ := if o.1 = j then 1 - dist x o.2 else 0

/-- Welfare of the outcome `o` for agents at `x i` who want only facility `w i`. -/
noncomputable def welfare {n : ℕ} (w : Fin n → Bool) (x : Fin n → X) (o : Bool × X) : ℝ := ∑ i, util (w i) (x i) o

/-- The public wishes: agents 0, 1, 2 want facility `true`, agents 3, 4, 5 want facility `false`. -/
def wish : Fin 6 → Bool := ![true, true, true, false, false, false]

/-- No agent gains in expectation by reporting another position. Wishes are public. -/
def PositionProof {n : ℕ} (w : Fin n → Bool) (f : (Fin n → X) → Measure (Bool × X)) : Prop :=
  ∀ (x : Fin n → X) (i : Fin n) (z : X),
    ∫ o, util (w i) (x i) o ∂(f (Function.update x i z)) ≤ ∫ o, util (w i) (x i) o ∂(f x)

omit [MeasurableSpace X] [BorelSpace X] in
theorem util_continuous (j : Bool) (x : X) : Continuous (util j x) := by
  have h : util j x = fun o : Bool × X => (if o.1 = j then (1 : ℝ) else 0) * (1 - dist x o.2) := by
    funext o; unfold util; split_ifs <;> simp
  rw [h]
  have h1 : Continuous fun b : Bool => if b = j then (1 : ℝ) else 0 := continuous_of_discreteTopology
  exact (h1.comp continuous_fst).mul (continuous_const.sub (continuous_const.dist continuous_snd))

theorem util_integrable (hX : ∀ x y : X, dist x y ≤ 1) (j : Bool) (x : X) (μ : Measure (Bool × X)) [IsProbabilityMeasure μ] :
    Integrable (util j x) μ := by
  refine Integrable.of_mem_Icc 0 1 (util_continuous j x).measurable.aemeasurable (Filter.Eventually.of_forall fun o => ?_)
  have h1 := hX x o.2
  have h2 : 0 ≤ dist x o.2 := dist_nonneg
  unfold util
  split_ifs
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨le_rfl, zero_le_one⟩

omit [MeasurableSpace X] [BorelSpace X] in
/-- The two agents at the ends who want `j`, and the two who want the other facility, have total utility at most 1. -/
theorem ends_le {a b : X} (hab : dist a b = 1) (o : Bool × X) :
    util true a o + util true b o + util false a o + util false b o ≤ 1 := by
  have h := dist_triangle_right a b o.2
  unfold util
  rcases o with ⟨j, y⟩
  cases j <;> simp at h ⊢ <;> linarith

omit [MeasurableSpace X] [BorelSpace X] in
/-- After the move from `a` to `m` the welfare is at most `2` plus the utility of an agent who is really at `a`. -/
theorem after_le {a m b : X} (hab : dist a b = 1) (ham : dist a m = 1 / 2) (hmb : dist m b = 1 / 2) (j : Bool) (o : Bool × X) :
    util j m o + util j m o + util j b o + (util (!j) a o + util (!j) m o + util (!j) b o) ≤ 2 + util j a o := by
  have h1 := dist_triangle a m o.2
  have h2 := dist_triangle_right m b o.2
  have h3 := dist_triangle_right a b o.2
  have h4 : (0 : ℝ) ≤ dist m o.2 := dist_nonneg
  unfold util
  rcases o with ⟨k, y⟩
  cases j <;> cases k <;> simp only [Bool.not_true, Bool.not_false, reduceCtorEq, ite_true, ite_false] <;> linarith

omit [MeasurableSpace X] [BorelSpace X] in
/-- After the move no outcome has welfare above `5/2`. -/
theorem after_opt {a m b : X} (hab : dist a b = 1) (hmb : dist m b = 1 / 2) (j : Bool) (o : Bool × X) :
    util j m o + util j m o + util j b o + (util (!j) a o + util (!j) m o + util (!j) b o) ≤ 5 / 2 := by
  have h2 := dist_triangle_right m b o.2
  have h3 := dist_triangle_right a b o.2
  have h4 : (0 : ℝ) ≤ dist m o.2 := dist_nonneg
  unfold util
  rcases o with ⟨k, y⟩
  cases j <;> cases k <;> simp only [Bool.not_true, Bool.not_false, reduceCtorEq, ite_true, ite_false] <;> linarith

/-- The six agents: one of each wish at each of the places `a`, `m`, `b`. -/
def start (a m b : X) : Fin 6 → X := ![a, m, b, a, m, b]

/-- **Main theorem.** `a`, `b` have distance 1 and `m` is their midpoint. For every randomized rule that is strategyproof for
positions there are six agents, three for each facility, for whom the largest welfare of any outcome is `5/2` and the rule has expected welfare at most `9/4`. -/
theorem six_agents {a m b : X} (hab : dist a b = 1) (ham : dist a m = 1 / 2) (hmb : dist m b = 1 / 2)
    (hX : ∀ x y : X, dist x y ≤ 1)
    (f : (Fin 6 → X) → Measure (Bool × X)) [hf : ∀ x, IsProbabilityMeasure (f x)] (hsp : PositionProof wish f) :
    ∃ x : Fin 6 → X, (∀ i, x i = a ∨ x i = m ∨ x i = b) ∧ (∃ j : Bool, welfare wish x (j, m) = 5 / 2) ∧
      (∀ o, welfare wish x o ≤ 5 / 2) ∧
      ∫ o, welfare wish x o ∂(f x) ≤ 9 / 4 := by
  have hba : dist b a = 1 := by rw [dist_comm]; exact hab
  have hbm : dist b m = 1 / 2 := by rw [dist_comm]; exact hmb
  have hma : dist m a = 1 / 2 := by rw [dist_comm]; exact ham
  -- the four agents at the ends together have expected utility at most 1
  have hsum : ∫ o, util true a o ∂(f (start a m b)) + ∫ o, util true b o ∂(f (start a m b)) +
      ∫ o, util false a o ∂(f (start a m b)) + ∫ o, util false b o ∂(f (start a m b)) ≤ 1 := by
    have I := fun (j : Bool) (x : X) => util_integrable hX j x (f (start a m b))
    have e1 := integral_add (I true a) (I true b)
    have e2 := integral_add ((I true a).add (I true b)) (I false a)
    have e3 := integral_add (((I true a).add (I true b)).add (I false a)) (I false b)
    have e4 := integral_mono ((((I true a).add (I true b)).add (I false a)).add (I false b)) (integrable_const (1 : ℝ))
      fun o => ends_le hab o
    simp only [Pi.add_apply, integral_const, probReal_univ, smul_eq_mul, mul_one] at e1 e2 e3 e4
    linarith
  -- the common last step: agent `i`, who wants `j` and is at `c`, moves to `m`
  have last : ∀ (j : Bool) (c d : X) (i : Fin 6), dist c d = 1 → dist c m = 1 / 2 → dist m d = 1 / 2 →
      wish i = j → start a m b i = c →
      (∀ o, welfare wish (Function.update (start a m b) i m) o =
        util j m o + util j m o + util j d o + (util (!j) c o + util (!j) m o + util (!j) d o)) →
      ∫ o, util j c o ∂(f (start a m b)) ≤ 1 / 4 →
      ∃ x : Fin 6 → X, (∀ i, x i = a ∨ x i = m ∨ x i = b) ∧ (∃ j : Bool, welfare wish x (j, m) = 5 / 2) ∧
      (∀ o, welfare wish x o ≤ 5 / 2) ∧
        ∫ o, welfare wish x o ∂(f x) ≤ 9 / 4 := by
    intro j c d i hcd hcm hmd hw hs hW hu
    refine ⟨Function.update (start a m b) i m, ?_, ⟨j, ?_⟩, fun o => ?_, ?_⟩
    · intro k
      by_cases hk : k = i
      · subst hk; simp
      · rw [Function.update_of_ne hk]
        fin_cases k <;> simp [start]
    · have hdm : dist d m = 1 / 2 := by rw [dist_comm]; exact hmd
      rw [hW]
      cases j <;> simp [util, hdm] <;> norm_num
    · rw [hW o]
      exact after_opt hcd hmd j o
    · have h := hsp (start a m b) i m
      rw [hw, hs] at h
      set μ := f (Function.update (start a m b) i m)
      calc ∫ o, welfare wish (Function.update (start a m b) i m) o ∂μ
          ≤ ∫ o, (2 + util j c o) ∂μ := by
            refine integral_mono ?_ ((integrable_const _).add (util_integrable hX j c μ)) fun o => ?_
            · unfold welfare
              exact integrable_finsetSum _ fun i _ => util_integrable hX _ _ μ
            · rw [hW o]
              exact after_le hcd hcm hmd j o
        _ = 2 + ∫ o, util j c o ∂μ := by
            rw [integral_add (integrable_const _) (util_integrable hX j c μ)]; simp
        _ ≤ 9 / 4 := by linarith
  by_cases h0 : ∫ o, util true a o ∂(f (start a m b)) ≤ 1 / 4
  · refine last true a b 0 hab ham hmb rfl rfl (fun o => ?_) h0
    simp [welfare, wish, start, Fin.sum_univ_six, Function.update_apply]; ring
  by_cases h2 : ∫ o, util true b o ∂(f (start a m b)) ≤ 1 / 4
  · refine last true b a 2 hba hbm hma rfl rfl (fun o => ?_) h2
    simp [welfare, wish, start, Fin.sum_univ_six, Function.update_apply]; ring
  by_cases h3 : ∫ o, util false a o ∂(f (start a m b)) ≤ 1 / 4
  · refine last false a b 3 hab ham hmb rfl rfl (fun o => ?_) h3
    simp [welfare, wish, start, Fin.sum_univ_six, Function.update_apply]; ring
  · refine last false b a 5 hba hbm hma rfl rfl (fun o => ?_) ?_
    · simp [welfare, wish, start, Fin.sum_univ_six, Function.update_apply]; ring
    · push Not at h0 h2 h3
      linarith

/-- If the welfare of every outcome is at most `ρ` times the expected welfare of the rule, then `10/9 ≤ ρ`. -/
theorem ratio_lower {a m b : X} (hab : dist a b = 1) (ham : dist a m = 1 / 2) (hmb : dist m b = 1 / 2)
    (hX : ∀ x y : X, dist x y ≤ 1)
    (f : (Fin 6 → X) → Measure (Bool × X)) [hf : ∀ x, IsProbabilityMeasure (f x)] (hsp : PositionProof wish f)
    (ρ : ℝ) (h : ∀ x o, welfare wish x o ≤ ρ * ∫ o', welfare wish x o' ∂(f x)) : 10 / 9 ≤ ρ := by
  obtain ⟨x, -, ⟨j, h1⟩, -, h2⟩ := six_agents hab ham hmb hX f hsp
  have h3 := h x (j, m)
  rw [h1] at h3
  have h4 : 0 ≤ ∫ o', welfare wish x o' ∂(f x) := integral_nonneg fun o => by
    unfold welfare util
    refine Finset.sum_nonneg fun i _ => ?_
    split_ifs
    · linarith [hX (x i) o.2]
    · exact le_rfl
  by_contra hc
  push Not at hc
  rcases le_or_gt ρ 0 with h5 | h5
  · linarith [mul_nonpos_of_nonpos_of_nonneg h5 h4]
  · linarith [mul_le_mul_of_nonneg_left h2 h5.le]

end OAMD.OneOfTwo
