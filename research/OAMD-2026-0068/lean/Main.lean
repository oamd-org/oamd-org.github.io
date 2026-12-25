import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The random threshold dictator for obnoxious facility location

Source of the mechanism: H. Chan, J. Lin, C. Wang, arXiv:2609.07261v1, Mechanism 2 (`M_λ`).
Agents sit at points of `[0,1]`; the utility of an agent is the distance to the facility; the aim is a large sum of utilities.

* `strategyproof`: no agent gains in expectation by a false report.
* `ratio_21_25`, `ratio_93_100`: guarantees of `M_λ` for `λ = 21/25` and for the value `λ = 93/100` of the source.
* `family_floor`: one profile of seven agents that limits `M_λ` for every `λ` in `[0,1]`.

Idea: with `G` the symmetrised kernel minus the linear target, `G(1,1) G(x,z) ≥ G(x,1) G(z,1)` on the unit square,
so the double sum of `G` over any profile is at least a square.
-/

open MeasureTheory

set_option linter.unusedVariables false

namespace OAMD.Obnoxious

/-- Location chosen by the threshold rule `T` when the selected agent reports `z`:
the right candidate `min 1 (2T)` if `z ≤ T`, the left candidate `max 0 (2T-1)` otherwise. -/
noncomputable def out (T z : ℝ) : ℝ := if z ≤ T then min 1 (2*T) else max 0 (2*T-1)

/-- Expected utility of an agent at `x` when the selected agent reports `z`:
the threshold is uniform on `[0,1]` with probability `l`, and `1/2` with probability `1-l`. -/
noncomputable def util (l x z : ℝ) : ℝ :=
  l * (∫ T in (0:ℝ)..1, |x - out T z|) + (1-l) * |x - out (1/2) z|

/-- Expected social utility of the random threshold dictator mechanism `M_l`. -/
noncomputable def SU (l : ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (1/(n:ℝ)) * ∑ j, ∑ i, util l (x i) (x j)

/-- Strategyproof for every threshold: no report improves the selected agent's distance. -/
theorem out_sp (T : ℝ) (h0 : 0 ≤ T) (h1 : T ≤ 1) (x r : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    |x - out T r| ≤ |x - out T x| := by
  unfold out
  rcases le_total T (1/2) with h | h
  · have e1 : min 1 (2*T) = 2*T := min_eq_right (by linarith)
    have e2 : max 0 (2*T-1) = 0 := max_eq_left (by linarith)
    rw [e1, e2]
    split_ifs with a b b
    · exact le_rfl
    · rw [abs_le]; constructor <;> rw [sub_zero, abs_of_nonneg hx] <;> linarith
    · rw [sub_zero, abs_of_nonneg hx, abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
    · exact le_rfl
  · have e1 : min 1 (2*T) = 1 := min_eq_left (by linarith)
    have e2 : max 0 (2*T-1) = 2*T-1 := max_eq_right (by linarith)
    rw [e1, e2]
    split_ifs with a b b
    · exact le_rfl
    · rw [abs_sub_comm x 1, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1-x)]
      exact le_trans (by linarith) (le_abs_self _)
    · rw [abs_sub_comm x 1, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1-x), abs_le]
      constructor <;> linarith
    · exact le_rfl

theorem hasDeriv_absmul (t : ℝ) : HasDerivAt (fun s : ℝ => s*|s|/2) |t| t := by
  rcases lt_trichotomy t 0 with h | h | h
  · have : HasDerivAt (fun s : ℝ => -(s^2)/2) (-t) t := by
      have := ((hasDerivAt_pow 2 t).neg).div_const 2
      convert this using 1; simp; ring
    rw [abs_of_neg h]
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with s hs
    rw [abs_of_neg hs]; ring
  · subst h
    rw [abs_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, abs_zero, mul_zero, zero_div, sub_zero, smul_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hc] with s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul, abs_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    nlinarith [abs_nonneg s, mul_nonneg (abs_nonneg s) (sub_nonneg.2 hs.le)]
  · have : HasDerivAt (fun s : ℝ => (s^2)/2) t t := by
      have := (hasDerivAt_pow 2 t).div_const 2
      convert this using 1; simp
    rw [abs_of_pos h]
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with s hs
    rw [abs_of_pos hs]; ring

theorem int_abs (c a b : ℝ) :
    ∫ T in a..b, |2*T - c| = ((2*b-c)*|2*b-c| - (2*a-c)*|2*a-c|)/4 := by
  have h : ∀ T ∈ Set.uIcc a b, HasDerivAt (fun T : ℝ => ((2*T-c)*|2*T-c|/2)/2) |2*T-c| T := by
    intro T _
    have h1 : HasDerivAt (fun T : ℝ => 2*T-c) 2 T := by
      have := ((hasDerivAt_id T).const_mul 2).sub_const c
      simpa using this
    have h2 : HasDerivAt ((fun s : ℝ => s*|s|/2) ∘ fun T : ℝ => 2*T-c) ((abs (2*T-c))*2) T :=
      HasDerivAt.comp T (hasDeriv_absmul (2*T-c)) h1
    have h3 := h2.div_const 2
    rw [mul_div_cancel_right₀ _ (two_ne_zero' ℝ)] at h3
    exact h3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((by fun_prop : Continuous fun T : ℝ => |2*T-c|).intervalIntegrable _ _)]
  ring

theorem piece {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ T, a < T → T < b → f T = g T) :
    IntervalIntegrable f volume a b ∧ ∫ T in a..b, f T = ∫ T in a..b, g T := by
  have hae : ∀ᵐ T ∂volume, T ∈ Set.uIoc a b → g T = f T := by
    filter_upwards [Measure.ae_ne volume b] with T hT hm
    rw [Set.uIoc_of_le hab] at hm
    exact (h T hm.1 (lt_of_le_of_ne hm.2 hT)).symm
  refine ⟨(hg.intervalIntegrable a b).congr_ae ?_, (intervalIntegral.integral_congr_ae hae).symm⟩
  exact (ae_restrict_iff' measurableSet_uIoc).2 hae

/-- positive part -/
noncomputable def pos (t : ℝ) : ℝ := max t 0

theorem mulabs (t : ℝ) : t*|t| = 2*pos t^2 - t^2 := by
  unfold pos
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h, max_eq_left h]; ring
  · rw [abs_of_nonpos h, max_eq_right h]; ring

theorem mulabs' (t : ℝ) : t*|t| = t^2 - 2*pos (-t)^2 := by
  have := mulabs (-t); rw [abs_neg] at this; linarith [neg_sq t]

/-- The uniform part of the kernel in closed form. -/
theorem KU_eq (x z : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    ∫ T in (0:ℝ)..1, |x - out T z| =
      2*x*z - x - z^2 + 3/4 + 1/2*pos (x-2*z)^2 + 1/2*pos (2*z-1-x)^2 := by
  rcases le_total z (1/2) with h | h
  · obtain ⟨i1, e1⟩ := piece (f := fun T => |x - out T z|) (g := fun _ => x) hz continuous_const (by
      intro T h0 h1
      have : out T z = 0 := by
        unfold out; rw [ite_eq_right (by linarith), max_eq_left (by linarith)]
      simp only [this, sub_zero, abs_of_nonneg hx])
    obtain ⟨i2, e2⟩ := piece (f := fun T => |x - out T z|) (g := fun T => |2*T - x|) h (by fun_prop) (by
      intro T h0 h1
      have : out T z = 2*T := by
        unfold out; rw [ite_eq_left (by linarith), min_eq_right (by linarith)]
      simp only [this]; exact abs_sub_comm _ _)
    obtain ⟨i3, e3⟩ := piece (f := fun T => |x - out T z|) (g := fun _ => 1-x) (by norm_num : (1/2:ℝ) ≤ 1)
      continuous_const (by
      intro T h0 h1
      have : out T z = 1 := by
        unfold out; rw [ite_eq_left (by linarith), min_eq_left (by linarith)]
      simp only [this]; rw [abs_sub_comm]; exact abs_of_nonneg (by linarith))
    rw [← intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
      ← intervalIntegral.integral_add_adjacent_intervals i1 i2, e1, e2, e3, int_abs]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    have p2 : pos (2*z-1-x) = 0 := max_eq_right (by linarith)
    have m1 := mulabs' (2*z-x)
    rw [neg_sub] at m1
    rw [p2, m1, show 2*(1/2:ℝ)-x = 1-x by ring, abs_of_nonneg (by linarith : 0 ≤ 1-x)]
    ring
  · obtain ⟨i1, e1⟩ := piece (f := fun T => |x - out T z|) (g := fun _ => x) (by norm_num : (0:ℝ) ≤ 1/2)
      continuous_const (by
      intro T h0 h1
      have : out T z = 0 := by
        unfold out; rw [ite_eq_right (by linarith), max_eq_left (by linarith)]
      simp only [this, sub_zero, abs_of_nonneg hx])
    obtain ⟨i2, e2⟩ := piece (f := fun T => |x - out T z|) (g := fun T => |2*T - (1+x)|) h (by fun_prop) (by
      intro T h0 h1
      have : out T z = 2*T-1 := by
        unfold out; rw [ite_eq_right (by linarith), max_eq_right (by linarith)]
      simp only [this]; rw [abs_sub_comm]; congr 1; ring)
    obtain ⟨i3, e3⟩ := piece (f := fun T => |x - out T z|) (g := fun _ => 1-x) hz'
      continuous_const (by
      intro T h0 h1
      have : out T z = 1 := by
        unfold out; rw [ite_eq_left (by linarith), min_eq_left (by linarith)]
      simp only [this]; rw [abs_sub_comm]; exact abs_of_nonneg (by linarith))
    rw [← intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
      ← intervalIntegral.integral_add_adjacent_intervals i1 i2, e1, e2, e3, int_abs]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    have p1 : pos (x-2*z) = 0 := max_eq_right (by linarith)
    have m1 := mulabs (2*z-(1+x))
    rw [show 2*z-(1+x) = 2*z-1-x by ring] at m1 ⊢
    rw [p1, m1, show 2*(1/2:ℝ)-(1+x) = -x by ring, abs_neg, abs_of_nonneg hx]
    ring

/-- The atom at `1/2`. -/
theorem atom_eq (x z : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    |x - out (1/2) z| = if z ≤ 1/2 then 1-x else x := by
  unfold out
  split_ifs with h
  · rw [min_eq_left (by norm_num), abs_sub_comm]; exact abs_of_nonneg (by linarith)
  · rw [max_eq_left (by norm_num), sub_zero, abs_of_nonneg hx]


/-- auxiliary row functions -/
noncomputable def gL (l b x : ℝ) : ℝ := l*(3/4*x^2+1/4)+(1-l)*x/2-b*(x+1)/2
noncomputable def gR (l b x : ℝ) : ℝ := l*(x-x^2/4)+(1-l)*(1+x)/2-b*(1+x)/2
noncomputable def base (l b x z : ℝ) : ℝ := l*(2*x*z-(x+z)/2-(x^2+z^2)/2+3/4)-b*(x+z)/2

/-- concavity in the product, both agents in the left half -/
theorem concave_step (A a0 a1 q q0 qm : ℝ) (h0 : q0 ≤ q) (h1 : q ≤ qm)
    (e0 : 0 ≤ a0 + a1*q0 - A^2*q0^2) (e1 : 0 ≤ a0 + a1*qm - A^2*qm^2) :
    0 ≤ a0 + a1*q - A^2*q^2 := by
  rcases eq_or_lt_of_le (h0.trans h1) with h | h
  · have : q = q0 := le_antisymm (by linarith) h0
    rw [this]; exact e0
  · have key : (qm-q0)*(a0 + a1*q - A^2*q^2) = (q-q0)*(a0 + a1*qm - A^2*qm^2)
        + (qm-q)*(a0 + a1*q0 - A^2*q0^2) + A^2*((q-q0)*(qm-q)*(qm-q0)) := by ring
    have : 0 ≤ (qm-q0)*(a0 + a1*q - A^2*q^2) := by
      rw [key]
      have := sub_nonneg.2 h0; have := sub_nonneg.2 h1; have := (sub_pos.2 h).le
      positivity
    exact nonneg_of_mul_nonneg_right (by linarith) (sub_pos.2 h)


theorem LL1 (x z : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/2) (hz : 0 ≤ z) (hz' : z ≤ 1/2) :
    0 ≤ (911/10000)*(base (21/25) (6989/10000) x z + (1-(21/25))*(1-(x+z)/2)) - gL (21/25) (6989/10000) x * gL (21/25) (6989/10000) z := by
  have diag : ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → 0 ≤ (911/10000)*(base (21/25) (6989/10000) t t + (1-(21/25))*(1-(t+t)/2)) - gL (21/25) (6989/10000) t * gL (21/25) (6989/10000) t := by
    intro t h0 h1
    have hw : 0 ≤ (-3969/10000)*t^2 + (-363573/10000000)*t + (9367328297/40000000000) := by nlinarith
    have hm := mul_nonneg (sq_nonneg (t-(947/2000))) hw
    unfold base gL; nlinarith
  have edge0 : ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → 0 ≤ (911/10000)*(base (21/25) (6989/10000) 0 t + (1-(21/25))*(1-(0+t)/2)) - gL (21/25) (6989/10000) 0 * gL (21/25) (6989/10000) t := by
    intro t h0 h1; unfold base gL; nlinarith
  have edge1 : ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → 0 ≤ (911/10000)*(base (21/25) (6989/10000) t (1/2) + (1-(21/25))*(1-(t+(1/2))/2)) - gL (21/25) (6989/10000) t * gL (21/25) (6989/10000) (1/2) := by
    intro t h0 h1; unfold base gL; nlinarith [sq_nonneg (t-(229/500))]
  set s := x+z with hs
  let a0 : ℝ := (21009079/400000000) + (-45983879/400000000)*s + (99183/2000000)*s^2
  let a1 : ℝ := (-7495321/400000000) + (339507/2000000)*s
  have form : ∀ u v : ℝ, u+v = s → (911/10000)*(base (21/25) (6989/10000) u v + (1-(21/25))*(1-(u+v)/2)) - gL (21/25) (6989/10000) u * gL (21/25) (6989/10000) v = a0 + a1*(u*v) - (63/100)^2*(u*v)^2 := by
    intro u v h; simp only [a0, a1, ← h]; unfold base gL; ring
  rw [form x z rfl]
  have hd := diag (s/2) (by linarith) (by linarith)
  rw [form (s/2) (s/2) (by ring)] at hd
  have hqm : x*z ≤ s/2*(s/2) := by rw [hs]; nlinarith [sq_nonneg (x-z)]
  rcases le_total s (1/2) with h | h
  · have he := edge0 s (by linarith) h
    rw [form 0 s (by ring)] at he
    exact concave_step _ _ _ _ _ _ (by nlinarith [mul_nonneg hx hz]) hqm he hd
  · have he := edge1 (s-1/2) (by linarith) (by linarith)
    rw [form (s-1/2) (1/2) (by ring)] at he
    exact concave_step _ _ _ _ _ _
      (by rw [hs]; nlinarith [mul_nonneg (sub_nonneg.2 hx') (sub_nonneg.2 hz')]) hqm he hd

theorem LR1 (x z p1 p2 : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/2) (hz : 1/2 ≤ z) (hz' : z ≤ 1)
    (h1 : (z-2*x)^2 - 4*x^2*(1-z)^2 ≤ p1) (h2 : (2*z-1-x)^2 - 4*x^2*(1-z)^2 ≤ p2) :
    0 ≤ (911/10000)*(base (21/25) (6989/10000) x z + (1-(21/25))*(1+x-z)/2 + (21/25)/4*(p1+p2))
      - gL (21/25) (6989/10000) x * gR (21/25) (6989/10000) z := by
  have q0 : 0 ≤ (33789/400000)*x^2 + (-27543179/400000000)*x + (12873179/400000000) := by nlinarith [sq_nonneg (x-(51/125))]
  have q1 : 0 ≤ (189693/2000000)*x^2 + (-16226279/400000000)*x + (7251479/400000000) := by nlinarith [sq_nonneg (x-(107/500))]
  have a := mul_nonneg (mul_nonneg (sub_nonneg.2 hz') (sub_nonneg.2 hz')) q0
  have c := mul_nonneg (mul_nonneg (sub_nonneg.2 hz') (sub_nonneg.2 hz)) q1
  have e : (911/10000)*(base (21/25) (6989/10000) x z + (1-(21/25))*(1+x-z)/2 + (21/25)/4*(p1+p2))
      - gL (21/25) (6989/10000) x * gR (21/25) (6989/10000) z
      = 2*((1-z)*(1-z)*((33789/400000)*x^2 + (-27543179/400000000)*x + (12873179/400000000))) + 2*((1-z)*(z-1/2)*((189693/2000000)*x^2 + (-16226279/400000000)*x + (7251479/400000000)))
        + (19131/1000000)*(p1-((z-2*x)^2 - 4*x^2*(1-z)^2)) + (19131/1000000)*(p2-((2*z-1-x)^2 - 4*x^2*(1-z)^2)) := by
    unfold base gL gR; ring
  rw [e]
  have := sub_nonneg.2 h1; have := sub_nonneg.2 h2
  positivity

theorem RR1 (u v p : ℝ) (hv : 0 ≤ v) (huv : v ≤ u) (hu : u ≤ 1/2) (hp0 : 0 ≤ p)
    (hp : 2*v ≤ u → (u-2*v)^2 ≤ p) :
    0 ≤ (911/10000)*(base (21/25) (6989/10000) (1-u) (1-v) + (1-(21/25))*((1-u)+(1-v))/2 + (21/25)/4*p)
      - gR (21/25) (6989/10000) (1-u) * gR (21/25) (6989/10000) (1-v) := by
  have e : (911/10000)*(base (21/25) (6989/10000) (1-u) (1-v) + (1-(21/25))*((1-u)+(1-v))/2 + (21/25)/4*p)
      - gR (21/25) (6989/10000) (1-u) * gR (21/25) (6989/10000) (1-v)
      = u*v*((-441/10000)*(u*v) + (-63231/2000000)*(u+v) + (52153079/400000000)) - (19131/1000000)*(u^2+v^2) + (19131/1000000)*p := by
    unfold base gR; ring
  rw [e]
  have hu0 : 0 ≤ u := hv.trans huv
  rcases le_total u (2*v) with h | h
  · have hh : 5/2*(19131/1000000) ≤ ((-441/10000)*(u*v) + (-63231/2000000)*(u+v) + (52153079/400000000)) := by nlinarith [mul_nonneg hu0 hv, mul_nonneg (sub_nonneg.2 hu) (sub_nonneg.2 (huv.trans hu))]
    have h3 := mul_le_mul_of_nonneg_left hh (mul_nonneg hu0 hv)
    have h4 : 0 ≤ (2*u-v)*(2*v-u) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · have hv4 : v ≤ 1/4 := by linarith
    have hh : 4*(19131/1000000) ≤ ((-441/10000)*(u*v) + (-63231/2000000)*(u+v) + (52153079/400000000)) := by nlinarith [mul_nonneg hu0 hv, mul_nonneg (sub_nonneg.2 hu) (sub_nonneg.2 hv4)]
    have h3 := mul_le_mul_of_nonneg_left hh (mul_nonneg hu0 hv)
    have h4 := hp h
    nlinarith [sq_nonneg v]

theorem LL2 (x z : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/2) (hz : 0 ≤ z) (hz' : z ≤ 1/2) :
    0 ≤ (177/2500)*(base (93/100) (6967/10000) x z + (1-(93/100))*(1-(x+z)/2)) - gL (93/100) (6967/10000) x * gL (93/100) (6967/10000) z := by
  have diag : ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → 0 ≤ (177/2500)*(base (93/100) (6967/10000) t t + (1-(93/100))*(1-(t+t)/2)) - gL (93/100) (6967/10000) t * gL (93/100) (6967/10000) t := by
    intro t h0 h1
    have hw : 0 ≤ (-77841/160000)*t^2 + (3702051/100000000)*t + (60493329567/250000000000) := by nlinarith
    have hm := mul_nonneg (sq_nonneg (t-(257/625))) hw
    unfold base gL; nlinarith
  have edge0 : ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → 0 ≤ (177/2500)*(base (93/100) (6967/10000) 0 t + (1-(93/100))*(1-(0+t)/2)) - gL (93/100) (6967/10000) 0 * gL (93/100) (6967/10000) t := by
    intro t h0 h1; unfold base gL; nlinarith
  have edge1 : ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → 0 ≤ (177/2500)*(base (93/100) (6967/10000) t (1/2) + (1-(93/100))*(1-(t+(1/2))/2)) - gL (93/100) (6967/10000) t * gL (93/100) (6967/10000) (1/2) := by
    intro t h0 h1; unfold base gL; nlinarith [sq_nonneg (t-(351/1000))]
  set s := x+z with hs
  let a0 : ℝ := (16367111/400000000) + (-38545911/400000000)*s + (383067/8000000)*s^2
  let a1 : ℝ := (-24906789/400000000) + (1748493/8000000)*s
  have form : ∀ u v : ℝ, u+v = s → (177/2500)*(base (93/100) (6967/10000) u v + (1-(93/100))*(1-(u+v)/2)) - gL (93/100) (6967/10000) u * gL (93/100) (6967/10000) v = a0 + a1*(u*v) - (279/400)^2*(u*v)^2 := by
    intro u v h; simp only [a0, a1, ← h]; unfold base gL; ring
  rw [form x z rfl]
  have hd := diag (s/2) (by linarith) (by linarith)
  rw [form (s/2) (s/2) (by ring)] at hd
  have hqm : x*z ≤ s/2*(s/2) := by rw [hs]; nlinarith [sq_nonneg (x-z)]
  rcases le_total s (1/2) with h | h
  · have he := edge0 s (by linarith) h
    rw [form 0 s (by ring)] at he
    exact concave_step _ _ _ _ _ _ (by nlinarith [mul_nonneg hx hz]) hqm he hd
  · have he := edge1 (s-1/2) (by linarith) (by linarith)
    rw [form (s-1/2) (1/2) (by ring)] at he
    exact concave_step _ _ _ _ _ _
      (by rw [hs]; nlinarith [mul_nonneg (sub_nonneg.2 hx') (sub_nonneg.2 hz')]) hqm he hd

theorem LR2 (x z p1 p2 : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/2) (hz : 1/2 ≤ z) (hz' : z ≤ 1)
    (h1 : (z-2*x)^2 - 4*x^2*(1-z)^2 ≤ p1) (h2 : (2*z-1-x)^2 - 4*x^2*(1-z)^2 ≤ p2) :
    0 ≤ (177/2500)*(base (93/100) (6967/10000) x z + (1-(93/100))*(1+x-z)/2 + (93/100)/4*(p1+p2))
      - gL (93/100) (6967/10000) x * gR (93/100) (6967/10000) z := by
  have q0 : 0 ≤ (96813/800000)*x^2 + (-16789293/200000000)*x + (4159293/200000000) := by nlinarith [sq_nonneg (x-(347/1000))]
  have q1 : 0 ≤ (846207/8000000)*x^2 + (-19007811/400000000)*x + (3829011/400000000) := by nlinarith [sq_nonneg (x-(9/40))]
  have a := mul_nonneg (mul_nonneg (sub_nonneg.2 hz') (sub_nonneg.2 hz')) q0
  have c := mul_nonneg (mul_nonneg (sub_nonneg.2 hz') (sub_nonneg.2 hz)) q1
  have e : (177/2500)*(base (93/100) (6967/10000) x z + (1-(93/100))*(1+x-z)/2 + (93/100)/4*(p1+p2))
      - gL (93/100) (6967/10000) x * gR (93/100) (6967/10000) z
      = 2*((1-z)*(1-z)*((96813/800000)*x^2 + (-16789293/200000000)*x + (4159293/200000000))) + 2*((1-z)*(z-1/2)*((846207/8000000)*x^2 + (-19007811/400000000)*x + (3829011/400000000)))
        + (16461/1000000)*(p1-((z-2*x)^2 - 4*x^2*(1-z)^2)) + (16461/1000000)*(p2-((2*z-1-x)^2 - 4*x^2*(1-z)^2)) := by
    unfold base gL gR; ring
  rw [e]
  have := sub_nonneg.2 h1; have := sub_nonneg.2 h2
  positivity

theorem RR2 (u v p : ℝ) (hv : 0 ≤ v) (huv : v ≤ u) (hu : u ≤ 1/2) (hp0 : 0 ≤ p)
    (hp : 2*v ≤ u → (u-2*v)^2 ≤ p) :
    0 ≤ (177/2500)*(base (93/100) (6967/10000) (1-u) (1-v) + (1-(93/100))*((1-u)+(1-v))/2 + (93/100)/4*p)
      - gR (93/100) (6967/10000) (1-u) * gR (93/100) (6967/10000) (1-v) := by
  have e : (177/2500)*(base (93/100) (6967/10000) (1-u) (1-v) + (1-(93/100))*((1-u)+(1-v))/2 + (93/100)/4*p)
      - gR (93/100) (6967/10000) (1-u) * gR (93/100) (6967/10000) (1-v)
      = u*v*((-8649/160000)*(u*v) + (-282069/8000000)*(u+v) + (43476111/400000000)) - (16461/1000000)*(u^2+v^2) + (16461/1000000)*p := by
    unfold base gR; ring
  rw [e]
  have hu0 : 0 ≤ u := hv.trans huv
  rcases le_total u (2*v) with h | h
  · have hh : 5/2*(16461/1000000) ≤ ((-8649/160000)*(u*v) + (-282069/8000000)*(u+v) + (43476111/400000000)) := by nlinarith [mul_nonneg hu0 hv, mul_nonneg (sub_nonneg.2 hu) (sub_nonneg.2 (huv.trans hu))]
    have h3 := mul_le_mul_of_nonneg_left hh (mul_nonneg hu0 hv)
    have h4 : 0 ≤ (2*u-v)*(2*v-u) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · have hv4 : v ≤ 1/4 := by linarith
    have hh : 4*(16461/1000000) ≤ ((-8649/160000)*(u*v) + (-282069/8000000)*(u+v) + (43476111/400000000)) := by nlinarith [mul_nonneg hu0 hv, mul_nonneg (sub_nonneg.2 hu) (sub_nonneg.2 hv4)]
    have h3 := mul_le_mul_of_nonneg_left hh (mul_nonneg hu0 hv)
    have h4 := hp h
    nlinarith [sq_nonneg v]


/-- The symmetrised kernel minus the linear target. -/
noncomputable def G (l b x z : ℝ) : ℝ := (util l x z + util l z x)/2 - b*(x+z)/2

theorem G_eq (l b x z : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    G l b x z = base l b x z
      + (1-l)*((if z ≤ 1/2 then 1-x else x) + (if x ≤ 1/2 then 1-z else z))/2
      + l/4*(pos (x-2*z)^2 + pos (2*z-1-x)^2 + pos (z-2*x)^2 + pos (2*x-1-z)^2) := by
  unfold G util base
  rw [KU_eq x z hx hx' hz hz', KU_eq z x hz hz' hx hx', atom_eq x z hx hx', atom_eq z x hz hz']
  ring

theorem G_symm (l b x z : ℝ) : G l b x z = G l b z x := by unfold G; ring

theorem pos_sq_ge (t c : ℝ) (hc : -t ≤ c) : t^2 - c^2 ≤ pos t^2 := by
  unfold pos
  rcases le_total 0 t with h | h
  · rw [max_eq_left h]; nlinarith [sq_nonneg c]
  · rw [max_eq_right h]; nlinarith

/-- row function -/
noncomputable def row (l b x : ℝ) : ℝ := if x ≤ 1/2 then gL l b x else gR l b x

/-- the three polynomial facts needed for a parameter pair -/
structure Cert (l b g : ℝ) : Prop where
  l0 : 0 ≤ l
  l1 : l ≤ 1
  g0 : 0 < g
  b0 : 0 ≤ b
  LL : ∀ x z : ℝ, 0 ≤ x → x ≤ 1/2 → 0 ≤ z → z ≤ 1/2 →
    0 ≤ g*(base l b x z + (1-l)*(1-(x+z)/2)) - gL l b x * gL l b z
  LR : ∀ x z p1 p2 : ℝ, 0 ≤ x → x ≤ 1/2 → 1/2 ≤ z → z ≤ 1 →
    (z-2*x)^2 - 4*x^2*(1-z)^2 ≤ p1 → (2*z-1-x)^2 - 4*x^2*(1-z)^2 ≤ p2 →
    0 ≤ g*(base l b x z + (1-l)*(1+x-z)/2 + l/4*(p1+p2)) - gL l b x * gR l b z
  RR : ∀ u v p : ℝ, 0 ≤ v → v ≤ u → u ≤ 1/2 → 0 ≤ p → (2*v ≤ u → (u-2*v)^2 ≤ p) →
    0 ≤ g*(base l b (1-u) (1-v) + (1-l)*((1-u)+(1-v))/2 + l/4*p) - gR l b (1-u) * gR l b (1-v)

theorem cert1 : Cert (21/25) (6989/10000) (911/10000) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, LL1, LR1, RR1⟩
theorem cert2 : Cert (93/100) (6967/10000) (177/2500) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, LL2, LR2, RR2⟩

/-- Key inequality `row x * row z ≤ g * G x z` on the unit square. -/
theorem key_le {l b g : ℝ} (C : Cert l b g) (x z : ℝ) (hx : 0 ≤ x) (hz' : z ≤ 1) (hxz : x ≤ z) :
    row l b x * row l b z ≤ g * G l b x z := by
  have hz := hx.trans hxz
  have hx' := hxz.trans hz'
  have hl : 0 ≤ l/4 := by linarith [C.l0]
  have s1 := sq_nonneg (pos (x-2*z)); have s2 := sq_nonneg (pos (2*z-1-x))
  have s3 := sq_nonneg (pos (z-2*x)); have s4 := sq_nonneg (pos (2*x-1-z))
  rw [G_eq l b x z hx hx' hz hz']
  unfold row
  rcases le_or_gt z (1/2) with h | h
  · have h2 : x ≤ 1/2 := hxz.trans h
    simp only [h, h2, ite_true]
    have := C.LL x z hx h2 hz h
    have e := mul_nonneg C.g0.le (mul_nonneg hl (add_nonneg (add_nonneg (add_nonneg s1 s2) s3) s4))
    linarith
  · have h' : ¬ z ≤ 1/2 := not_le.2 h
    rcases le_or_gt x (1/2) with k | k
    · simp only [h', k, ite_true, ite_false]
      have hc : 0 ≤ x*(1-z) := mul_nonneg hx (by linarith)
      have a1 := pos_sq_ge (z-2*x) (2*(x*(1-z))) (by nlinarith [mul_nonneg hz (sub_nonneg.2 k)])
      have a2 := pos_sq_ge (2*z-1-x) (2*(x*(1-z))) (by nlinarith [mul_nonneg (sub_nonneg.2 h.le) (by linarith : (0:ℝ) ≤ 1-x)])
      have := C.LR x z (pos (z-2*x)^2) (pos (2*z-1-x)^2) hx k h.le hz' (by linarith [a1]) (by linarith [a2])
      have e := mul_nonneg C.g0.le (mul_nonneg hl (add_nonneg s1 s4))
      linarith
    · have k' : ¬ x ≤ 1/2 := not_le.2 k
      simp only [h', k', ite_false]
      have := C.RR (1-x) (1-z) (pos (2*z-1-x)^2) (by linarith) (by linarith) (by linarith) s2 (by
        intro _
        have := pos_sq_ge (2*z-1-x) 0 (by linarith)
        nlinarith)
      rw [sub_sub_cancel, sub_sub_cancel] at this
      have e := mul_nonneg C.g0.le (mul_nonneg hl (add_nonneg (add_nonneg s1 s3) s4))
      linarith

theorem key {l b g : ℝ} (C : Cert l b g) (x z : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (hz : 0 ≤ z)
    (hz' : z ≤ 1) : row l b x * row l b z ≤ g * G l b x z := by
  rcases le_total x z with h | h
  · exact key_le C x z hx hz' h
  · rw [G_symm, mul_comm]; exact key_le C z x hz hx' h

/-- For every profile the expected welfare is at least `b` times the sum of the positions. -/
theorem right_half {l b g : ℝ} (C : Cert l b g) {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) : b * ∑ i, x i ≤ SU l x := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : 0 ≤ g * ∑ j, ∑ i, G l b (x i) (x j) := by
    calc (0:ℝ) ≤ (∑ i, row l b (x i)) * (∑ j, row l b (x j)) := mul_self_nonneg _
      _ = ∑ j, ∑ i, row l b (x i) * row l b (x j) := by
        rw [Finset.sum_mul_sum, Finset.sum_comm]
      _ ≤ ∑ j, ∑ i, g * G l b (x i) (x j) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
          key C _ _ (hx i).1 (hx i).2 (hx j).1 (hx j).2
      _ = _ := by simp only [Finset.mul_sum]
  have h2 : 0 ≤ ∑ j, ∑ i, G l b (x i) (x j) := nonneg_of_mul_nonneg_right h1 C.g0
  have h3 : ∑ j, ∑ i, G l b (x i) (x j)
      = ∑ j, ∑ i, util l (x i) (x j) - n * (b * ∑ i, x i) := by
    have c1 : ∑ j, ∑ i, util l (x j) (x i) = ∑ j, ∑ i, util l (x i) (x j) := Finset.sum_comm
    have c2 : ∑ j : Fin n, ∑ i, x i = n * ∑ i, x i := by simp
    have c3 : ∑ j, ∑ _i : Fin n, x j = n * ∑ i, x i := by
      simp [Finset.mul_sum]
    have : ∀ j i, G l b (x i) (x j) = 1/2 * util l (x i) (x j) + 1/2 * util l (x j) (x i)
        - (b/2 * x i + b/2 * x j) := by intro j i; unfold G; ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [c1, c2, c3]; ring
  rw [h3] at h2
  unfold SU
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hn']
  linarith

/-- Reflection can only lose welfare when the mean is at most one half. -/
theorem reflect {l : ℝ} (l1 : l ≤ 1) {n : ℕ} (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hm : 2 * ∑ i, x i ≤ n) :
    SU l (fun i => 1 - x i) ≤ SU l x := by
  unfold SU
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
  have hu : ∀ i, util l (1 - x i) (1 - x j) - util l (x i) (x j)
      = (1-l) * ((if 1 - x j ≤ 1/2 then x i else 1 - x i) - (if x j ≤ 1/2 then 1 - x i else x i)) := by
    intro i
    have a := hx i; have c := hx j
    unfold util
    rw [KU_eq _ _ (by linarith) (by linarith) (by linarith) (by linarith),
      KU_eq _ _ a.1 a.2 c.1 c.2, atom_eq _ _ (by linarith) (by linarith), atom_eq _ _ a.1 a.2,
      show 1 - x i - 2*(1 - x j) = 2 * x j - 1 - x i by ring,
      show 2*(1 - x j) - 1 - (1 - x i) = x i - 2 * x j by ring, sub_sub_cancel]
    ring
  rw [← sub_nonpos, ← Finset.sum_sub_distrib]
  simp only [hu]
  rw [← Finset.mul_sum]
  refine mul_nonpos_of_nonneg_of_nonpos (by linarith) ?_
  rcases lt_trichotomy (x j) (1/2) with h | h | h
  · simp only [h.le, ite_true, not_le.2 (by linarith : 1/2 < 1 - x j), ite_false, sub_self,
      Finset.sum_const_zero, le_refl]
  · simp only [h, show (1:ℝ) - 1/2 ≤ 1/2 by norm_num, le_refl, ite_true]
    have : ∑ i, (x i - (1 - x i)) = 2 * ∑ i, x i - n := by
      rw [show (fun i => x i - (1 - x i)) = fun i => 2 * x i - 1 from funext fun i => by ring,
        Finset.sum_sub_distrib, ← Finset.mul_sum]; simp
    rw [this]; linarith
  · simp only [not_le.2 h, ite_false, (by linarith : 1 - x j ≤ 1/2), ite_true, sub_self,
      Finset.sum_const_zero, le_refl]

/-- Guarantee against every facility location. -/
theorem guarantee {l b g : ℝ} (C : Cert l b g) {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    b * ∑ i, |x i - y| ≤ SU l x := by
  have h1 : ∑ i, |x i - y| ≤ (1-y) * ∑ i, x i + y * (n - ∑ i, x i) := by
    have : (1-y) * ∑ i, x i + y * (n - ∑ i, x i) = ∑ i, ((1-y) * x i + y * (1 - x i)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]; simp
    rw [this]
    refine Finset.sum_le_sum fun i _ => ?_
    have := hx i
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hy this.1, mul_nonneg hy (sub_nonneg.2 this.2),
      mul_nonneg (sub_nonneg.2 hy') this.1]
  have b0 := C.b0
  rcases le_total (2 * ∑ i, x i) n with hm | hm
  · have h2 := right_half C hn (fun i => 1 - x i) (fun i => ⟨by linarith [hx i], by linarith [hx i]⟩)
    have h3 := reflect C.l1 x hx hm
    have h4 : ∑ i, (1 - x i) = n - ∑ i, x i := by rw [Finset.sum_sub_distrib]; simp
    rw [h4] at h2
    have h5 : ∑ i, |x i - y| ≤ n - ∑ i, x i := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h5 b0]
  · have h2 := right_half C hn x hx
    have h5 : ∑ i, |x i - y| ≤ ∑ i, x i := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h5 b0]

/-- One selected agent: a false report `r` does not raise the expected utility. -/
theorem util_report (l : ℝ) (l0 : 0 ≤ l) (l1 : l ≤ 1) (x r : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) : util l x r ≤ util l x x := by
  unfold util
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ l0)
    (mul_le_mul_of_nonneg_left (out_sp (1/2) (by norm_num) (by norm_num) x r hx hx') (by linarith))
  rw [KU_eq x r hx hx' hr hr', KU_eq x x hx hx' hx hx']
  have e1 : pos (x-2*x) = 0 := max_eq_right (by linarith)
  have e2 : pos (2*x-1-x) = 0 := max_eq_right (by linarith)
  rw [e1, e2]
  have hsq : pos (x-2*r)^2 ≤ (x-r)^2 ∧ pos (2*r-1-x)^2 ≤ (x-r)^2 := by
    unfold pos
    constructor
    · rcases le_total 0 (x-2*r) with h | h
      · rw [max_eq_left h]; nlinarith
      · rw [max_eq_right h]; nlinarith [sq_nonneg (x-r)]
    · rcases le_total 0 (2*r-1-x) with h | h
      · rw [max_eq_left h]; nlinarith
      · rw [max_eq_right h]; nlinarith [sq_nonneg (x-r)]
  nlinarith [hsq.1, hsq.2]

/-- **Strategyproofness in expectation.** Agent `i` at `x i` does not gain by reporting `r` instead. -/
theorem strategyproof (l : ℝ) (l0 : 0 ≤ l) (l1 : l ≤ 1) (n : ℕ) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (i : Fin n) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (1/(n:ℝ)) * ∑ j, util l (x i) (Function.update x i r j) ≤ (1/(n:ℝ)) * ∑ j, util l (x i) (x j) := by
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
  by_cases h : j = i
  · subst h; rw [Function.update_self]; exact util_report l l0 l1 _ r (hx j).1 (hx j).2 hr hr'
  · rw [Function.update_of_ne h]

/-- The profile with three agents at `13/28` and four at `1`. -/
noncomputable def bad : Fin 7 → ℝ := ![13/28, 13/28, 13/28, 1, 1, 1, 1]

theorem util_val (l x z : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    util l x z = l*(2*x*z - x - z^2 + 3/4 + 1/2*pos (x-2*z)^2 + 1/2*pos (2*z-1-x)^2)
      + (1-l)*(if z ≤ 1/2 then 1-x else x) := by
  unfold util; rw [KU_eq x z hx hx' hz hz', atom_eq x z hx hx']

theorem bad_welfare (l : ℝ) (l0 : 0 ≤ l) (l1 : l ≤ 1) :
    14303/10000 * SU l bad ≤ ∑ i, |bad i - 0| := by
  have u1 : util l (13/28) (13/28) = l*(393/784) + (1-l)*(15/28) := by
    rw [util_val _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      ite_eq_left (by norm_num), show pos (13/28-2*(13/28)) = 0 from max_eq_right (by norm_num),
      show pos (2*(13/28)-1-13/28) = 0 from max_eq_right (by norm_num)]; ring
  have u2 : util l (13/28) 1 = l*(561/1568) + (1-l)*(13/28) := by
    rw [util_val _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      ite_eq_right (by norm_num), show pos (13/28-2*1) = 0 from max_eq_right (by norm_num),
      show pos (2*1-1-13/28) = 15/28 by unfold pos; norm_num]; ring
  have u3 : util l 1 (13/28) = l*(365/784) + (1-l)*0 := by
    rw [util_val _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      ite_eq_left (by norm_num), show pos (1-2*(13/28)) = 1/14 by unfold pos; norm_num,
      show pos (2*(13/28)-1-1) = 0 from max_eq_right (by norm_num)]; ring
  have u4 : util l 1 1 = l*(3/4) + (1-l)*1 := by
    rw [util_val _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      ite_eq_right (by norm_num), show pos (1-2*1) = 0 from max_eq_right (by norm_num),
      show pos (2*1-1-1) = 0 by unfold pos; norm_num]; ring
  unfold SU bad
  simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.sum_univ_zero,
    Matrix.cons_val_fin_one, u1, u2, u3, u4, sub_zero]
  rw [abs_of_pos (by norm_num : (0:ℝ) < 13/28), abs_one]
  push_cast
  nlinarith

/-- **Guarantee for `λ = 21/25`**: the ratio is at most `10000/6989`. -/
theorem ratio_21_25 (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1) : 6989/10000 * ∑ i, |x i - y| ≤ SU (21/25) x :=
  guarantee cert1 hn x hx y hy hy'

/-- **Guarantee for `λ = 93/100`**, the value of the source: the ratio is at most `10000/6967`. -/
theorem ratio_93_100 (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1) : 6967/10000 * ∑ i, |x i - y| ≤ SU (93/100) x :=
  guarantee cert2 hn x hx y hy hy'

theorem bad_mem (i : Fin 7) : 0 ≤ bad i ∧ bad i ≤ 1 := by
  fin_cases i <;> simp [bad] <;> norm_num

/-- **Floor for the family**: on the profile `bad` every `M_λ` has ratio at least `1.4303`. -/
theorem family_floor (l : ℝ) (l0 : 0 ≤ l) (l1 : l ≤ 1) :
    14303/10000 * SU l bad ≤ ∑ i, |bad i - 0| := bad_welfare l l0 l1

/-- The profile `bad` has positive expected welfare for every `λ`, so the floor is a statement about a true quotient. -/
theorem bad_pos (l : ℝ) (l0 : 0 ≤ l) (l1 : l ≤ 1) : 0 < SU l bad := by
  have hK : ∀ i j, 0 ≤ util l (bad i) (bad j) := by
    intro i j; unfold util
    refine add_nonneg (mul_nonneg l0 ?_) (mul_nonneg (by linarith) (abs_nonneg _))
    exact intervalIntegral.integral_nonneg (by norm_num) fun _ _ => abs_nonneg _
  have h33 : 0 < util l (bad 3) (bad 3) := by
    have : bad 3 = 1 := by simp [bad]
    rw [this, util_val _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      ite_eq_right (by norm_num), show pos (1-2*1) = 0 from max_eq_right (by norm_num),
      show pos (2*1-1-1) = 0 by unfold pos; norm_num]
    nlinarith
  unfold SU
  refine mul_pos (by norm_num) ?_
  exact Finset.sum_pos' (fun j _ => Finset.sum_nonneg fun i _ => hK i j)
    ⟨3, Finset.mem_univ _, Finset.sum_pos' (fun i _ => hK i 3) ⟨3, Finset.mem_univ _, h33⟩⟩

end OAMD.Obnoxious
