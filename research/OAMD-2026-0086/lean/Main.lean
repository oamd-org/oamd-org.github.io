import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Global stability in rational recurrences with ordered coefficient ratios

`x (n+2) = (a + b * x (n+1) * x n + g * x n) / (A + B * x (n+1) * x n + C * x n)` with nonnegative
coefficients. If `b/B ≤ a/A ≤ g/C` (cross-multiplied) and numerator and denominator share a monomial,
a positive equilibrium attracts every positive solution and is stable (`global_stability`).

The proof uses one metric: for the logarithms `p, q` of two consecutive ratios of two solutions,
`max |p| |q| |p + q|` never grows (`contr`).

Consequences: equations #1, #7, #14, #22 of Amleh, Camouzis and Ladas (Int. J. Difference
Equ. 3 (2008)) for all parameters, #11 for `A < α`, and #25, #27, #30 for part of the parameters.
-/

open Filter Topology

namespace OAMD.RatioOrder

/-- Numerator and denominator are both of the form `a + b*u*v + g*v`. -/
def P (a b g u v : ℝ) : ℝ := a + b * u * v + g * v

/-- upper bound for the new ratio -/
theorem ratio_le {a b g A B C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 0 ≤ A) (hC : 0 ≤ C) (h1 : b * A ≤ a * B) (h2 : b * C ≤ g * B) (h3 : a * C ≤ g * A)
    {M s t u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hs : 0 < s) (ht : 0 < t) (hM : 1 ≤ M)
    (hs1 : 1 ≤ M * s) (ht2 : t ≤ M) (hst1 : 1 ≤ M * (s * t)) :
    P a b g (s * u) (t * v) * P A B C u v + (M - 1) * (a * A + b * B * (s * t) * (u * v) ^ 2 + g * C * t * v ^ 2)
      ≤ M * (P a b g u v * P A B C (s * u) (t * v)) := by
  have e1 : 0 ≤ (a * B - b * A) * (M * (s * t) - 1) * (u * v) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  have e2 : 0 ≤ b * A * ((M - 1) * (1 + s * t)) * (u * v) :=
    mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (by linarith) (by positivity))) (by positivity)
  have e3 : 0 ≤ (g * A - a * C) * (M - t) * v :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hv.le
  have e4 : 0 ≤ a * C * ((M - 1) * (1 + t)) * v :=
    mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (by linarith) (by positivity))) hv.le
  have e5 : 0 ≤ (g * B - b * C) * (M * s - 1) * (t * (u * v * v)) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  have e6 : 0 ≤ b * C * ((M - 1) * (1 + s)) * (t * (u * v * v)) :=
    mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (by linarith) (by positivity))) (by positivity)
  unfold P
  nlinarith [e1, e2, e3, e4, e5, e6]

/-- upper bound for the product of the new ratio with the previous one -/
theorem prod_le {a b g A B C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 0 ≤ A) (hC : 0 ≤ C) (h1 : b * A ≤ a * B) (h2 : b * C ≤ g * B) (h3 : a * C ≤ g * A)
    {M s t u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hs : 0 < s) (ht : 0 < t) (hM : 1 ≤ M)
    (hs2 : s ≤ M) (ht1 : 1 ≤ M * t) (hst2 : s * t ≤ M) :
    s * (P a b g (s * u) (t * v) * P A B C u v)
        + (M - s) * (a * A + b * B * (s * t) * (u * v) ^ 2 + g * C * t * v ^ 2)
      ≤ M * (P a b g u v * P A B C (s * u) (t * v)) := by
  have e1 : 0 ≤ (a * B - b * A) * (M * t - 1) * (s * (u * v)) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  have e2 : 0 ≤ b * A * ((M - s) * (1 + s * t)) * (u * v) :=
    mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (by linarith) (by positivity))) (by positivity)
  have e3 : 0 ≤ (g * A - a * C) * (M - s * t) * v :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hv.le
  have e4 : 0 ≤ a * C * ((M - s) * (1 + t)) * v :=
    mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (by linarith) (by positivity))) hv.le
  have e5 : 0 ≤ (g * B - b * C) * (M - 1) * (s * t * (u * v * v)) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  have e6 : 0 ≤ b * C * ((M - s) * (1 + s)) * (t * (u * v * v)) :=
    mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (by linarith) (by positivity))) (by positivity)
  unfold P
  nlinarith [e1, e2, e3, e4, e5, e6]

/-- LaSalle in the form needed here. -/
theorem lasalle (G : ℝ × ℝ → ℝ × ℝ) (V : ℝ × ℝ → ℝ) (hG : Continuous G) (hV : Continuous V)
    (h0 : V 0 = 0) (hn : ∀ w, ‖w‖ ≤ V w) (hmono : ∀ w, V (G w) ≤ V w)
    (hstr : ∀ w, w ≠ 0 → V (G (G w)) < V w) (w : ℝ × ℝ) :
    Tendsto (fun n => G^[n] w) atTop (𝓝 0) := by
  have hanti : Antitone (fun n => V (G^[n] w)) := by
    apply antitone_nat_of_succ_le
    intro n
    simp only [Function.iterate_succ_apply']
    exact hmono _
  have hbdd : BddBelow (Set.range (fun n => V (G^[n] w))) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact (norm_nonneg _).trans (hn _)⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  set l := ⨅ n, V (G^[n] w) with hl
  have hball : ∀ n, G^[n] w ∈ Metric.closedBall (0 : ℝ × ℝ) (V w) := by
    intro n
    rw [mem_closedBall_zero_iff]
    exact (hn _).trans (by simpa using hanti (Nat.zero_le n))
  obtain ⟨z, -, φ, hφ, hz⟩ := (isCompact_closedBall (0 : ℝ × ℝ) (V w)).tendsto_subseq hball
  have hVz : V z = l :=
    tendsto_nhds_unique ((hV.tendsto z).comp hz) (hlim.comp hφ.tendsto_atTop)
  have hVGz : V (G (G z)) = l := by
    have t1 : Tendsto (fun k => V (G (G (G^[φ k] w)))) atTop (𝓝 (V (G (G z)))) :=
      ((hV.comp (hG.comp hG)).tendsto z).comp hz
    have t2 : Tendsto (fun k => V (G^[φ k + 2] w)) atTop (𝓝 l) :=
      hlim.comp ((tendsto_add_atTop_nat 2).comp hφ.tendsto_atTop)
    refine tendsto_nhds_unique t1 (t2.congr fun k => ?_)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  have hz0 : z = 0 := by
    by_contra h
    have := hstr z h
    linarith
  have hl0 : l = 0 := by rw [← hVz, hz0, h0]
  rw [hl0] at hlim
  exact squeeze_zero_norm (fun n => hn _) hlim

/-- The hypotheses on the six coefficients. -/
structure Good (a b g A B C : ℝ) : Prop where
  ha : 0 ≤ a
  hb : 0 ≤ b
  hg : 0 ≤ g
  hA : 0 ≤ A
  hB : 0 ≤ B
  hC : 0 ≤ C
  h1 : b * A ≤ a * B
  h2 : b * C ≤ g * B
  h3 : a * C ≤ g * A
  hc : 0 < a * A + b * B + g * C

variable {a b g A B C : ℝ}

theorem Good.common (h : Good a b g A B C) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < a * A + b * B * p + g * C * q := by
  obtain ⟨ha, hb, hg, hA, hB, hC, -, -, -, hc⟩ := h
  have x1 := mul_nonneg ha hA
  have x2 := mul_nonneg hb hB
  have x3 := mul_nonneg hg hC
  rcases x1.lt_or_eq with h | h
  · have := mul_nonneg x2 hp.le
    have := mul_nonneg x3 hq.le
    linarith
  rcases x2.lt_or_eq with h' | h'
  · have := mul_pos h' hp
    have := mul_nonneg x3 hq.le
    linarith
  · have h'' : 0 < g * C := by linarith
    have := mul_pos h'' hq
    have := mul_nonneg x2 hp.le
    linarith

theorem Good.num_pos (h : Good a b g A B C) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    0 < P a b g u v := by
  obtain ⟨ha, hb, hg, hA, hB, hC, -, -, -, hc⟩ := h
  have y1 : 0 ≤ a := ha
  have y2 : 0 ≤ b * u * v := by positivity
  have y3 : 0 ≤ g * v := by positivity
  unfold P
  rcases ha.lt_or_eq with h | h
  · linarith
  rcases hb.lt_or_eq with h' | h'
  · have : 0 < b * u * v := by positivity
    linarith
  · have : 0 < g := by
      rcases hg.lt_or_eq with h'' | h''
      · exact h''
      · rw [← h, ← h', ← h''] at hc; simp at hc
    have : 0 < g * v := by positivity
    linarith

theorem Good.den_pos (h : Good a b g A B C) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    0 < P A B C u v := by
  obtain ⟨ha, hb, hg, hA, hB, hC, -, -, -, hc⟩ := h
  have y2 : 0 ≤ B * u * v := by positivity
  have y3 : 0 ≤ C * v := by positivity
  unfold P
  rcases hA.lt_or_eq with h | h
  · linarith
  rcases hB.lt_or_eq with h' | h'
  · have : 0 < B * u * v := by positivity
    linarith
  · have : 0 < C := by
      rcases hC.lt_or_eq with h'' | h''
      · exact h''
      · rw [← h, ← h', ← h''] at hc; simp at hc
    have : 0 < C * v := by positivity
    linarith

/-- The right-hand side of the recurrence, `u` the newer and `v` the older term. -/
noncomputable def F (a b g A B C u v : ℝ) : ℝ := P a b g u v / P A B C u v

/-- One step for two states: the hexagon metric does not grow. -/
theorem contr (h : Good a b g A B C) {M u v u' v' : ℝ} (hu : 0 < u) (hv : 0 < v) (hu' : 0 < u')
    (hv' : 0 < v') (hM : 1 ≤ M) (k1 : u' ≤ M * u) (k2 : u ≤ M * u') (k3 : v' ≤ M * v)
    (k4 : v ≤ M * v') (k5 : u' * v' ≤ M * (u * v)) (k6 : u * v ≤ M * (u' * v')) :
    F a b g A B C u' v' ≤ M * F a b g A B C u v ∧
    (1 < M → F a b g A B C u' v' < M * F a b g A B C u v) ∧
    u' * F a b g A B C u' v' ≤ M * (u * F a b g A B C u v) ∧
    (u' < M * u → u' * F a b g A B C u' v' < M * (u * F a b g A B C u v)) := by
  have d := h.den_pos hu hv
  have d' := h.den_pos hu' hv'
  set s := u' / u with hs
  set t := v' / v with ht
  have es : u' = s * u := by rw [hs]; field_simp
  have et : v' = t * v := by rw [ht]; field_simp
  have hs0 : 0 < s := div_pos hu' hu
  have ht0 : 0 < t := div_pos hv' hv
  clear_value s t
  subst es et
  have s2 : s ≤ M := le_of_mul_le_mul_right k1 hu
  have t2 : t ≤ M := le_of_mul_le_mul_right k3 hv
  have s1 : 1 ≤ M * s := le_of_mul_le_mul_right (by linarith) hu
  have t1 : 1 ≤ M * t := le_of_mul_le_mul_right (by linarith) hv
  have huv := mul_pos hu hv
  have st2 : s * t ≤ M := le_of_mul_le_mul_right (by linarith) huv
  have st1 : 1 ≤ M * (s * t) := le_of_mul_le_mul_right (by linarith) huv
  have K : 0 < a * A + b * B * (s * t) * (u * v) ^ 2 + g * C * t * v ^ 2 := by
    have := h.common (p := s * t * (u * v) ^ 2) (q := t * v ^ 2) (by positivity) (by positivity)
    linarith
  have r1 := ratio_le h.ha h.hb h.hA h.hC h.h1 h.h2 h.h3 hu hv hs0 ht0 hM s1 t2 st1
  have r2 := prod_le h.ha h.hb h.hA h.hC h.h1 h.h2 h.h3 hu hv hs0 ht0 hM s2 t1 st2
  have eF : M * F a b g A B C u v = M * P a b g u v / P A B C u v := by unfold F; ring
  have eF2 : s * u * F a b g A B C (s * u) (t * v)
      = s * u * P a b g (s * u) (t * v) / P A B C (s * u) (t * v) := by unfold F; ring
  have eF3 : M * (u * F a b g A B C u v) = M * u * P a b g u v / P A B C u v := by unfold F; ring
  rw [eF, eF2, eF3]
  unfold F
  refine ⟨?_, fun hM1 => ?_, ?_, fun hs1 => ?_⟩
  · rw [div_le_div_iff₀ d' d]
    have := mul_nonneg (sub_nonneg.2 hM) K.le
    linarith
  · rw [div_lt_div_iff₀ d' d]
    have := mul_pos (sub_pos.2 hM1) K
    linarith
  · rw [div_le_div_iff₀ d' d]
    have := mul_le_mul_of_nonneg_left r2 hu.le
    have := mul_nonneg hu.le (mul_nonneg (sub_nonneg.2 s2) K.le)
    linarith
  · rw [div_lt_div_iff₀ d' d]
    have s3 : s < M := lt_of_mul_lt_mul_right hs1 hu.le
    have := mul_le_mul_of_nonneg_left r2 hu.le
    have := mul_pos hu (mul_pos (sub_pos.2 s3) K)
    linarith

/-- The recurrence in logarithmic coordinates centred at `e`. -/
noncomputable def L (a b g A B C e : ℝ) (w : ℝ × ℝ) : ℝ :=
  Real.log (F a b g A B C (e * Real.exp w.2) (e * Real.exp w.1) / e)

theorem F_pos (h : Good a b g A B C) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    0 < F a b g A B C u v := div_pos (h.num_pos hu hv) (h.den_pos hu hv)

theorem L_bounds (h : Good a b g A B C) {e : ℝ} (he : 0 < e) (hfix : F a b g A B C e e = e)
    {w : ℝ × ℝ} {m : ℝ} (m1 : |w.1| ≤ m) (m2 : |w.2| ≤ m) (m3 : |w.1 + w.2| ≤ m) :
    |L a b g A B C e w| ≤ m ∧ (0 < m → |L a b g A B C e w| < m) ∧
    |w.2 + L a b g A B C e w| ≤ m ∧ (|w.2| < m → |w.2 + L a b g A B C e w| < m) := by
  obtain ⟨p, q⟩ := w
  simp only at m1 m2 m3 ⊢
  have hm : 0 ≤ m := (abs_nonneg _).trans m1
  rw [abs_le] at m1 m2 m3
  have hM : 1 ≤ Real.exp m := Real.one_le_exp hm
  have hF := F_pos h (mul_pos he (Real.exp_pos q)) (mul_pos he (Real.exp_pos p))
  set y := L a b g A B C e (p, q) with hy
  have ey : F a b g A B C (e * Real.exp q) (e * Real.exp p) = e * Real.exp y := by
    rw [hy]; unfold L; rw [Real.exp_log (div_pos hF he)]; field_simp
  have key : ∀ z z' : ℝ, z ≤ m + z' → e * Real.exp z ≤ Real.exp m * (e * Real.exp z') := by
    intro z z' hz
    have : Real.exp z ≤ Real.exp m * Real.exp z' := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 hz
    nlinarith
  have key2 : ∀ z z' : ℝ, z ≤ m + z' →
      e * e * Real.exp z ≤ Real.exp m * (e * e * Real.exp z') := by
    intro z z' hz
    have : Real.exp z ≤ Real.exp m * Real.exp z' := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 hz
    have := mul_le_mul_of_nonneg_left this (mul_pos he he).le
    linarith
  have back : ∀ z z' : ℝ, e * Real.exp z ≤ Real.exp m * (e * Real.exp z') → z ≤ m + z' := by
    intro z z' hz
    rw [← Real.exp_le_exp, Real.exp_add]
    refine le_of_mul_le_mul_left ?_ he
    linarith
  have back' : ∀ z z' : ℝ, e * Real.exp z < Real.exp m * (e * Real.exp z') → z < m + z' := by
    intro z z' hz
    rw [← Real.exp_lt_exp, Real.exp_add]
    refine lt_of_mul_lt_mul_left ?_ he.le
    linarith
  have e0 : e = e * Real.exp 0 := by simp
  have pr : ∀ z z' : ℝ, e * Real.exp z * (e * Real.exp z') = e * e * Real.exp (z + z') := by
    intro z z'; rw [Real.exp_add]; ring
  have hfix' : F a b g A B C (e * Real.exp 0) (e * Real.exp 0) = e * Real.exp 0 := by
    simpa using hfix
  have ex : ∀ z : ℝ, 0 < e * Real.exp z := fun z => mul_pos he (Real.exp_pos z)
  obtain ⟨c1, c2, c3, c4⟩ := contr h (M := Real.exp m) (ex 0) (ex 0) (ex q) (ex p) hM
    (key _ _ (by linarith)) (key _ _ (by linarith)) (key _ _ (by linarith)) (key _ _ (by linarith))
    (by rw [pr, pr]; exact key2 _ _ (by linarith)) (by rw [pr, pr]; exact key2 _ _ (by linarith))
  obtain ⟨c1', c2', c3', c4'⟩ := contr h (M := Real.exp m) (ex q) (ex p) (ex 0) (ex 0) hM
    (key _ _ (by linarith)) (key _ _ (by linarith)) (key _ _ (by linarith)) (key _ _ (by linarith))
    (by rw [pr, pr]; exact key2 _ _ (by linarith)) (by rw [pr, pr]; exact key2 _ _ (by linarith))
  rw [ey, hfix'] at c1 c2 c3 c4 c1' c2' c3' c4'
  have cancel : ∀ z z' z2 z3 : ℝ,
      e * Real.exp z * (e * Real.exp z') ≤ Real.exp m * (e * Real.exp z2 * (e * Real.exp z3)) →
      z + z' ≤ m + (z2 + z3) := by
    intro z z' z2 z3 hz
    apply back
    rw [pr, pr] at hz
    refine le_of_mul_le_mul_left ?_ he
    linarith
  have cancel' : ∀ z z' z2 z3 : ℝ,
      e * Real.exp z * (e * Real.exp z') < Real.exp m * (e * Real.exp z2 * (e * Real.exp z3)) →
      z + z' < m + (z2 + z3) := by
    intro z z' z2 z3 hz
    apply back'
    rw [pr, pr] at hz
    refine lt_of_mul_lt_mul_left ?_ he.le
    linarith
  refine ⟨?_, fun hm0 => ?_, ?_, fun hq => ?_⟩
  · rw [abs_le]
    constructor
    · linarith [back _ _ c1']
    · linarith [back _ _ c1]
  · have hM1 : 1 < Real.exp m := Real.one_lt_exp_iff.2 hm0
    rw [abs_lt]
    constructor
    · linarith [back' _ _ (c2' hM1)]
    · linarith [back' _ _ (c2 hM1)]
  · rw [abs_le]
    constructor
    · linarith [cancel _ _ _ _ c3']
    · linarith [cancel _ _ _ _ c3]
  · rw [abs_lt] at hq
    have lt1 : ∀ z z' : ℝ, z < m + z' → e * Real.exp z < Real.exp m * (e * Real.exp z') := by
      intro z z' hz
      have : Real.exp z < Real.exp m * Real.exp z' := by
        rw [← Real.exp_add]; exact Real.exp_lt_exp.2 hz
      nlinarith
    rw [abs_lt]
    constructor
    · linarith [cancel' _ _ _ _ (c4' (lt1 _ _ (by linarith)))]
    · linarith [cancel' _ _ _ _ (c4 (lt1 _ _ (by linarith)))]

/-- The hexagon norm. -/
noncomputable def V (w : ℝ × ℝ) : ℝ := max (max |w.1| |w.2|) |w.1 + w.2|

/-- The planar map in logarithmic coordinates. -/
noncomputable def G (a b g A B C e : ℝ) (w : ℝ × ℝ) : ℝ × ℝ := (w.2, L a b g A B C e w)

theorem V_G_le (h : Good a b g A B C) {e : ℝ} (he : 0 < e) (hfix : F a b g A B C e e = e)
    (w : ℝ × ℝ) : V (G a b g A B C e w) ≤ V w := by
  obtain ⟨c1, -, c3, -⟩ := L_bounds h he hfix (w := w) (m := V w)
    ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
    (le_max_right _ _)
  exact max_le (max_le ((le_max_right _ _).trans (le_max_left _ _)) c1) c3

theorem V_G_lt (h : Good a b g A B C) {e : ℝ} (he : 0 < e) (hfix : F a b g A B C e e = e)
    (w : ℝ × ℝ) (hw : w ≠ 0) : V (G a b g A B C e (G a b g A B C e w)) < V w := by
  have hpos : 0 < V w := by
    by_contra hn
    apply hw
    have k1 : |w.1| ≤ V w := (le_max_left _ _).trans (le_max_left _ _)
    have k2 : |w.2| ≤ V w := (le_max_right _ _).trans (le_max_left _ _)
    have q1 : w.1 = 0 := abs_nonpos_iff.1 (by linarith)
    have q2 : w.2 = 0 := abs_nonpos_iff.1 (by linarith)
    exact Prod.ext q1 q2
  obtain ⟨c1, c2, c3, -⟩ := L_bounds h he hfix (w := w) (m := V w)
    ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
    (le_max_right _ _)
  obtain ⟨-, d2, -, d4⟩ := L_bounds h he hfix (w := G a b g A B C e w) (m := V w)
    ((le_max_right _ _).trans (le_max_left _ _)) c1 c3
  exact max_lt (max_lt (c2 hpos) (d2 hpos)) (d4 (c2 hpos))

theorem P_cont (a b g e : ℝ) :
    Continuous fun w : ℝ × ℝ => P a b g (e * Real.exp w.2) (e * Real.exp w.1) := by
  unfold P
  fun_prop

theorem G_cont (h : Good a b g A B C) {e : ℝ} (he : 0 < e) : Continuous (G a b g A B C e) := by
  unfold G L F
  refine continuous_snd.prodMk (Continuous.log ?_ fun w => ?_)
  · refine ((P_cont a b g e).div (P_cont A B C e) fun w => ?_).div_const e
    exact (h.den_pos (mul_pos he (Real.exp_pos _)) (mul_pos he (Real.exp_pos _))).ne'
  · exact (div_pos (F_pos h (mul_pos he (Real.exp_pos _)) (mul_pos he (Real.exp_pos _))) he).ne'

theorem G_tendsto (h : Good a b g A B C) {e : ℝ} (he : 0 < e) (hfix : F a b g A B C e e = e)
    (w : ℝ × ℝ) : Tendsto (fun n => (G a b g A B C e)^[n] w) atTop (𝓝 0) := by
  refine lasalle _ V (G_cont h he) ?_ ?_ ?_ (V_G_le h he hfix) (V_G_lt h he hfix) w
  · unfold V; fun_prop
  · simp [V]
  · intro w
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact le_max_left _ _

theorem orbit (_h : Good a b g A B C) {e : ℝ} (he : 0 < e) {x : ℕ → ℝ} (hx : ∀ n, 0 < x n)
    (hrec : ∀ n, x (n + 2) = F a b g A B C (x (n + 1)) (x n)) (n : ℕ) :
    (G a b g A B C e)^[n] (Real.log (x 0 / e), Real.log (x 1 / e))
      = (Real.log (x n / e), Real.log (x (n + 1) / e)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold G L
    simp only
    rw [Real.exp_log (div_pos (hx _) he), Real.exp_log (div_pos (hx _) he),
      mul_div_cancel₀ _ he.ne', mul_div_cancel₀ _ he.ne', ← hrec]

/-- Every positive solution converges to the equilibrium. -/
theorem attract (h : Good a b g A B C) {e : ℝ} (he : 0 < e) (hfix : F a b g A B C e e = e)
    {x : ℕ → ℝ} (hx : ∀ n, 0 < x n)
    (hrec : ∀ n, x (n + 2) = F a b g A B C (x (n + 1)) (x n)) : Tendsto x atTop (𝓝 e) := by
  have t := G_tendsto h he hfix (Real.log (x 0 / e), Real.log (x 1 / e))
  simp only [orbit h he hx hrec] at t
  have t1 : Tendsto (fun n => Real.log (x n / e)) atTop (𝓝 0) :=
    (continuous_fst.tendsto (0 : ℝ × ℝ)).comp t
  have t2 : Tendsto (fun n => e * Real.exp (Real.log (x n / e))) atTop (𝓝 (e * Real.exp 0)) :=
    ((Real.continuous_exp.tendsto 0).comp t1).const_mul e
  simp only [Real.exp_zero, mul_one] at t2
  refine t2.congr fun n => ?_
  rw [Real.exp_log (div_pos (hx n) he), mul_div_cancel₀ _ he.ne']

/-- The equilibrium is stable. -/
theorem stable (h : Good a b g A B C) {e : ℝ} (he : 0 < e) (hfix : F a b g A B C e e = e)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
      (∀ n, x (n + 2) = F a b g A B C (x (n + 1)) (x n)) → |x 0 - e| < δ → |x 1 - e| < δ →
      ∀ n, |x n - e| < ε := by
  have k1 : Tendsto (fun z => e * Real.exp z) (𝓝 0) (𝓝 (e * Real.exp 0)) :=
    ((Real.continuous_exp.tendsto 0)).const_mul e
  rw [Real.exp_zero, mul_one, Metric.tendsto_nhds_nhds] at k1
  obtain ⟨η, hη, k1⟩ := k1 ε hε
  have k2 : Tendsto (fun z => Real.log (z / e)) (𝓝 e) (𝓝 0) := by
    have c : ContinuousAt (fun z => Real.log (z / e)) e :=
      ContinuousAt.log (continuousAt_id.div_const e) (by simp [he.ne'])
    have e1 : Real.log (e / e) = 0 := by rw [div_self he.ne', Real.log_one]
    rw [← e1]
    exact c
  rw [Metric.tendsto_nhds_nhds] at k2
  obtain ⟨δ, hδ, k2⟩ := k2 (η / 2) (by linarith)
  refine ⟨δ, hδ, fun x hx hrec h0 h1 n => ?_⟩
  have w0 := k2 (x := x 0) (by rwa [Real.dist_eq])
  have w1 := k2 (x := x 1) (by rwa [Real.dist_eq])
  rw [Real.dist_eq, sub_zero] at w0 w1
  have hV : ∀ n, V ((G a b g A B C e)^[n] (Real.log (x 0 / e), Real.log (x 1 / e))) < η := by
    intro n
    induction n with
    | zero =>
      have := abs_add_le (Real.log (x 0 / e)) (Real.log (x 1 / e))
      exact max_lt (max_lt (by simpa using w0.trans (by linarith))
        (by simpa using w1.trans (by linarith))) (by simp only [Function.iterate_zero, id]; linarith)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (V_G_le h he hfix _).trans_lt ih
  have := hV n
  rw [orbit h he hx hrec] at this
  have hn : |Real.log (x n / e)| < η := (((le_max_left _ _).trans (le_max_left _ _)).trans_lt this)
  have := k1 (x := Real.log (x n / e)) (by rwa [Real.dist_eq, sub_zero])
  rwa [Real.dist_eq, Real.exp_log (div_pos (hx n) he), mul_div_cancel₀ _ he.ne'] at this

/-- A positive equilibrium exists when `a > 0` and `B > 0`. -/
theorem exists_eq (ha : 0 < a) (hb : 0 ≤ b) (hg : 0 ≤ g) (hA : 0 ≤ A) (hB : 0 < B) (hC : 0 ≤ C) :
    ∃ e, 0 < e ∧ F a b g A B C e e = e := by
  let φ : ℝ → ℝ := fun e => e * P A B C e e - P a b g e e
  have hφ : Continuous φ := by simp only [φ, P]; fun_prop
  set R := 1 + (a + b + g) / B with hR
  have hR1 : 1 ≤ R := by
    have : 0 ≤ (a + b + g) / B := by positivity
    linarith
  have hBR : B * R = B + (a + b + g) := by rw [hR]; field_simp
  have h0 : φ 0 ≤ 0 := by simp only [φ, P]; linarith
  have h1 : 0 ≤ φ R := by
    have e1 : φ R = A * R + C * R ^ 2 + (B * R) * R ^ 2 - (a + b * R ^ 2 + g * R) := by
      simp only [φ, P]; ring
    rw [e1, hBR]
    have q1 : 1 ≤ R ^ 2 := one_le_pow₀ hR1
    have q2 : R ≤ R ^ 2 := by nlinarith
    have q3 : 0 ≤ A * R := by positivity
    have q4 : 0 ≤ C * R ^ 2 := by positivity
    have q5 : 0 ≤ B * R ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left q1 ha.le, mul_le_mul_of_nonneg_left q2 hg]
  obtain ⟨e, ⟨he0, -⟩, he⟩ :=
    intermediate_value_Icc (by linarith : (0 : ℝ) ≤ R) hφ.continuousOn ⟨h0, h1⟩
  have hpos : 0 < e := by
    rcases he0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at he
      simp only [φ, P] at he
      linarith
  refine ⟨e, hpos, ?_⟩
  have hd : 0 < P A B C e e := by unfold P; positivity
  have : e * P A B C e e - P a b g e e = 0 := he
  unfold F
  rw [div_eq_iff hd.ne']
  linarith

/-- Closeness of two positive numbers in the logarithmic scale. -/
theorem abs_log_le {p q N : ℝ} (hp : 0 < p) (hq : 0 < q) :
    |Real.log (p / q)| ≤ N ↔ p ≤ Real.exp N * q ∧ q ≤ Real.exp N * p := by
  have hd := div_pos hp hq
  have e1 : Real.log (p / q) ≤ N ↔ p ≤ Real.exp N * q := by
    rw [Real.log_le_iff_le_exp hd, div_le_iff₀ hq]
  have e2 : -N ≤ Real.log (p / q) ↔ q ≤ Real.exp N * p := by
    rw [Real.le_log_iff_exp_le hd, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos N),
      ← div_le_iff₀ (Real.exp_pos N), one_div, le_div_iff₀ hq, inv_mul_le_iff₀ (Real.exp_pos N)]
  rw [abs_le, e1, e2, and_comm]

/-- **Contraction.** Along any two positive solutions the distance
`max |p| |q| |p + q|` of two consecutive logarithmic ratios never increases. -/
theorem contraction (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (h1 : b * A ≤ a * B) (h2 : b * C ≤ g * B) (h3 : a * C ≤ g * A)
    (hc : 0 < a * A + b * B + g * C) {x y : ℕ → ℝ} (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n)
    (rx : ∀ n, x (n + 2) = (a + b * x (n + 1) * x n + g * x n) / (A + B * x (n + 1) * x n + C * x n))
    (ry : ∀ n, y (n + 2) = (a + b * y (n + 1) * y n + g * y n) / (A + B * y (n + 1) * y n + C * y n))
    (n : ℕ) :
    max (max |Real.log (x (n + 1) / y (n + 1))| |Real.log (x (n + 2) / y (n + 2))|)
        |Real.log (x (n + 1) / y (n + 1)) + Real.log (x (n + 2) / y (n + 2))| ≤
      max (max |Real.log (x n / y n)| |Real.log (x (n + 1) / y (n + 1))|)
        |Real.log (x n / y n) + Real.log (x (n + 1) / y (n + 1))| := by
  have h : Good a b g A B C := ⟨ha, hb, hg, hA, hB, hC, h1, h2, h3, hc⟩
  have add : ∀ i j, Real.log (x i / y i) + Real.log (x j / y j)
      = Real.log (x i * x j / (y i * y j)) := by
    intro i j
    rw [← Real.log_mul (div_pos (hx i) (hy i)).ne' (div_pos (hx j) (hy j)).ne', div_mul_div_comm]
  rw [add, add]
  set N := max (max |Real.log (x n / y n)| |Real.log (x (n + 1) / y (n + 1))|)
    |Real.log (x n * x (n + 1) / (y n * y (n + 1)))| with hN
  have m1 : |Real.log (x n / y n)| ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have m2 : |Real.log (x (n + 1) / y (n + 1))| ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  have m3 : |Real.log (x n * x (n + 1) / (y n * y (n + 1)))| ≤ N := le_max_right _ _
  clear_value N
  have hM : 1 ≤ Real.exp N := Real.one_le_exp ((abs_nonneg _).trans m1)
  obtain ⟨k1, k2⟩ := (abs_log_le (hx _) (hy _)).1 m1
  have m2' := m2
  obtain ⟨k3, k4⟩ := (abs_log_le (hx _) (hy _)).1 m2
  obtain ⟨k5, k6⟩ := (abs_log_le (mul_pos (hx _) (hx _)) (mul_pos (hy _) (hy _))).1 m3
  have k5' : x (n + 1) * x n ≤ Real.exp N * (y (n + 1) * y n) := by linarith
  have k6' : y (n + 1) * y n ≤ Real.exp N * (x (n + 1) * x n) := by linarith
  obtain ⟨c1, -, c3, -⟩ := contr h (hy (n + 1)) (hy n) (hx (n + 1)) (hx n) hM k3 k4 k1 k2 k5' k6'
  obtain ⟨d1, -, d3, -⟩ := contr h (hx (n + 1)) (hx n) (hy (n + 1)) (hy n) hM k4 k3 k2 k1 k6' k5'
  have fx : F a b g A B C (x (n + 1)) (x n) = x (n + 2) := (rx n).symm
  have fy : F a b g A B C (y (n + 1)) (y n) = y (n + 2) := (ry n).symm
  rw [fx, fy] at c1 c3 d1 d3
  exact max_le (max_le m2' ((abs_log_le (hx _) (hy _)).2 ⟨c1, d1⟩))
    ((abs_log_le (mul_pos (hx _) (hx _)) (mul_pos (hy _) (hy _))).2 ⟨c3, d3⟩)

/-- **Main theorem.** If `b/B ≤ a/A ≤ g/C` (cross-multiplied) and numerator and denominator share a
monomial, then a positive equilibrium attracts every positive solution and is stable. -/
theorem global_stability (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (h1 : b * A ≤ a * B) (h2 : b * C ≤ g * B) (h3 : a * C ≤ g * A)
    (hc : 0 < a * A + b * B + g * C) {e : ℝ} (he : 0 < e)
    (hfix : (a + b * e * e + g * e) / (A + B * e * e + C * e) = e) :
    (∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
      (∀ n, x (n + 2) = (a + b * x (n + 1) * x n + g * x n) / (A + B * x (n + 1) * x n + C * x n)) →
      Tendsto x atTop (𝓝 e)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
      (∀ n, x (n + 2) = (a + b * x (n + 1) * x n + g * x n) / (A + B * x (n + 1) * x n + C * x n)) →
      |x 0 - e| < δ → |x 1 - e| < δ → ∀ n, |x n - e| < ε) := by
  have h : Good a b g A B C := ⟨ha, hb, hg, hA, hB, hC, h1, h2, h3, hc⟩
  exact ⟨fun x hx hrec => attract h he hfix hx hrec, fun ε hε => stable h he hfix hε⟩

/-- The equilibrium is unique among positive numbers. -/
theorem unique_equilibrium (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (h1 : b * A ≤ a * B) (h2 : b * C ≤ g * B) (h3 : a * C ≤ g * A)
    (hc : 0 < a * A + b * B + g * C) {e e' : ℝ} (he : 0 < e) (he' : 0 < e')
    (hfix : (a + b * e * e + g * e) / (A + B * e * e + C * e) = e)
    (hfix' : (a + b * e' * e' + g * e') / (A + B * e' * e' + C * e') = e') : e' = e :=
  tendsto_nhds_unique tendsto_const_nhds
    ((global_stability ha hb hg hA hB hC h1 h2 h3 hc he hfix).1 (fun _ => e') (fun _ => he')
      fun _ => hfix'.symm)

/-- **Nonnegative initial values**, for `a, A, B > 0`: there is a positive equilibrium, it attracts
every solution with nonnegative initial values, and it is stable among them. -/
theorem global_stability_nonneg (ha : 0 < a) (hb : 0 ≤ b) (hg : 0 ≤ g) (hA : 0 < A) (hB : 0 < B)
    (hC : 0 ≤ C) (h1 : b * A ≤ a * B) (h2 : b * C ≤ g * B) (h3 : a * C ≤ g * A) :
    ∃ e, 0 < e ∧ (a + b * e * e + g * e) / (A + B * e * e + C * e) = e ∧
    (∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 →
      (∀ n, x (n + 2) = (a + b * x (n + 1) * x n + g * x n) / (A + B * x (n + 1) * x n + C * x n)) →
      Tendsto x atTop (𝓝 e)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 →
      (∀ n, x (n + 2) = (a + b * x (n + 1) * x n + g * x n) / (A + B * x (n + 1) * x n + C * x n)) →
      |x 0 - e| < δ → |x 1 - e| < δ → ∀ n, |x n - e| < ε) := by
  have hc : 0 < a * A + b * B + g * C := by positivity
  have h : Good a b g A B C := ⟨ha.le, hb, hg, hA.le, hB.le, hC, h1, h2, h3, hc⟩
  obtain ⟨e, he, hfix⟩ := exists_eq (b := b) (g := g) (A := A) (C := C) ha hb hg hA.le hB hC
  have hn : ∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 →
      (∀ n, x (n + 2) = (a + b * x (n + 1) * x n + g * x n) /
        (A + B * x (n + 1) * x n + C * x n)) → ∀ n, 0 ≤ x n ∧ 0 ≤ x (n + 1) := by
    intro x hx0 hx1 hrec n
    induction n with
    | zero => exact ⟨hx0, hx1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have := ih.1
      have := ih.2
      rw [hrec n]
      positivity
  have hpos : ∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 →
      (∀ n, x (n + 2) = (a + b * x (n + 1) * x n + g * x n) /
        (A + B * x (n + 1) * x n + C * x n)) → ∀ n, 0 < x (n + 2) := by
    intro x hx0 hx1 hrec n
    have := (hn x hx0 hx1 hrec n).1
    have := (hn x hx0 hx1 hrec n).2
    rw [hrec n]
    positivity
  refine ⟨e, he, hfix, fun x hx0 hx1 hrec => (tendsto_add_atTop_iff_nat 2).1 ?_, fun ε hε => ?_⟩
  · exact attract h he hfix (x := fun n => x (n + 2)) (hpos x hx0 hx1 hrec) (fun n => hrec (n + 2))
  · obtain ⟨δ, hδ, hs⟩ := stable h he hfix hε
    refine ⟨min δ e, lt_min hδ he, fun x hx0 hx1 hrec d0 d1 => ?_⟩
    refine hs x (fun n => ?_) hrec (d0.trans_le (min_le_left _ _)) (d1.trans_le (min_le_left _ _))
    have p0 := (abs_lt.1 (d0.trans_le (min_le_right _ _))).1
    have p1 := (abs_lt.1 (d1.trans_le (min_le_right _ _))).1
    match n with
    | 0 => linarith
    | 1 => linarith
    | n + 2 => exact hpos x hx0 hx1 hrec n

/-- The limit statement alone. -/
theorem converges (ha : 0 < a) (hb : 0 ≤ b) (hg : 0 ≤ g) (hA : 0 < A) (hB : 0 < B)
    (hC : 0 ≤ C) (h1 : b * A ≤ a * B) (h2 : b * C ≤ g * B) (h3 : a * C ≤ g * A)
    {x : ℕ → ℝ} (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1)
    (hrec : ∀ n, x (n + 2) = (a + b * x (n + 1) * x n + g * x n) /
      (A + B * x (n + 1) * x n + C * x n)) :
    ∃ e, 0 < e ∧ Tendsto x atTop (𝓝 e) := by
  obtain ⟨e, he, -, h, -⟩ := global_stability_nonneg ha hb hg hA hB hC h1 h2 h3
  exact ⟨e, he, h x hx0 hx1 hrec⟩

/-- Version with positive solutions, for `a, b > 0`, `A = C = 0` and `B = 1`. -/
theorem converges_pos (ha : 0 < a) (hb : 0 < b) (hg : 0 ≤ g) {x : ℕ → ℝ} (hx : ∀ n, 0 < x n)
    (hrec : ∀ n, x (n + 2) = (a + b * x (n + 1) * x n + g * x n) / (x (n + 1) * x n)) :
    ∃ e, 0 < e ∧ Tendsto x atTop (𝓝 e) := by
  have h : Good a b g 0 1 0 := ⟨ha.le, hb.le, hg, le_rfl, zero_le_one, le_rfl, by linarith,
    by linarith, by linarith, by linarith⟩
  obtain ⟨e, he, hfix⟩ := exists_eq (b := b) (g := g) (A := 0) (B := 1) (C := 0) ha hb.le hg le_rfl
    one_pos le_rfl
  refine ⟨e, he, attract h he hfix hx fun n => ?_⟩
  rw [hrec n]
  unfold F P
  congr 1
  ring

/-- Equation #14, `α, A > 0`. -/
theorem equation14 {α A : ℝ} (hα : 0 < α) (hA : 0 < A) {x : ℕ → ℝ} (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1)
    (hrec : ∀ n, x (n + 2) = (α + x n) / (A + x (n + 1) * x n)) :
    ∃ e, 0 < e ∧ Tendsto x atTop (𝓝 e) :=
  converges (a := α) (b := 0) (g := 1) (A := A) (B := 1) (C := 0) hα le_rfl zero_le_one hA one_pos
    le_rfl (by linarith) (by linarith) (by linarith) hx0 hx1
    (fun n => by rw [hrec n]; congr 1 <;> ring)

/-- Equation #11, `α > A > 0`. -/
theorem equation11 {α A : ℝ} (hA : 0 < A) (hα : A < α) {x : ℕ → ℝ} (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1)
    (hrec : ∀ n, x (n + 2) = (α + x (n + 1) * x n) / (A + x (n + 1) * x n)) :
    ∃ e, 0 < e ∧ Tendsto x atTop (𝓝 e) :=
  converges (a := α) (b := 1) (g := 0) (A := A) (B := 1) (C := 0) (hA.trans hα) zero_le_one le_rfl hA
    one_pos le_rfl (by linarith) (by linarith) (by linarith) hx0 hx1
    (fun n => by rw [hrec n]; congr 1 <;> ring)

/-- Equation #11, `α > A > 0`, in full: the equilibrium is globally asymptotically stable. -/
theorem equation11_stable {α A : ℝ} (hA : 0 < A) (hα : A < α) :
    ∃ e, 0 < e ∧ (α + e * e) / (A + e * e) = e ∧
    (∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 →
      (∀ n, x (n + 2) = (α + x (n + 1) * x n) / (A + x (n + 1) * x n)) → Tendsto x atTop (𝓝 e)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 →
      (∀ n, x (n + 2) = (α + x (n + 1) * x n) / (A + x (n + 1) * x n)) →
      |x 0 - e| < δ → |x 1 - e| < δ → ∀ n, |x n - e| < ε) := by
  have := global_stability_nonneg (a := α) (b := 1) (g := 0) (A := A) (B := 1) (C := 0)
    (hA.trans hα) zero_le_one le_rfl hA one_pos le_rfl (by linarith) (by linarith) (by linarith)
  simpa only [one_mul, zero_mul, add_zero] using this

/-- Equation #22, `α, β > 0`. -/
theorem equation22 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {x : ℕ → ℝ} (hx : ∀ n, 0 < x n)
    (hrec : ∀ n, x (n + 2) = (α + β * x (n + 1) * x n + x n) / (x (n + 1) * x n)) :
    ∃ e, 0 < e ∧ Tendsto x atTop (𝓝 e) :=
  converges_pos (a := α) (b := β) (g := 1) hα hβ zero_le_one hx
    (fun n => by rw [hrec n]; congr 1; ring)

/-- Equation #1, `α > 0`. -/
theorem equation1 {α : ℝ} (hα : 0 < α) {x : ℕ → ℝ} (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1)
    (hrec : ∀ n, x (n + 2) = α / (1 + x (n + 1) * x n)) :
    ∃ e, 0 < e ∧ Tendsto x atTop (𝓝 e) :=
  converges (a := α) (b := 0) (g := 0) (A := 1) (B := 1) (C := 0) hα le_rfl le_rfl one_pos
    one_pos le_rfl (by linarith) (by linarith) (by linarith) hx0 hx1
    (fun n => by rw [hrec n]; congr 1 <;> ring)

/-- Equation #7, `β > 0`. -/
theorem equation7 {β : ℝ} (hβ : 0 < β) {x : ℕ → ℝ} (hx : ∀ n, 0 < x n)
    (hrec : ∀ n, x (n + 2) = β + 1 / (x (n + 1) * x n)) :
    ∃ e, 0 < e ∧ Tendsto x atTop (𝓝 e) :=
  converges_pos (a := 1) (b := β) (g := 0) one_pos hβ le_rfl hx
    (fun n => by
      have h1 := (hx (n + 1)).ne'
      have h0 := (hx n).ne'
      rw [hrec n]; field_simp; ring)

/-- Equation #25 for `α ≤ γ`. -/
theorem equation25 {α γ B : ℝ} (hα : 0 < α) (hγ : α ≤ γ) (hB : 0 < B) {x : ℕ → ℝ} (hx0 : 0 ≤ x 0)
    (hx1 : 0 ≤ x 1) (hrec : ∀ n, x (n + 2) = (α + γ * x n) / (1 + B * x (n + 1) * x n + x n)) :
    ∃ e, 0 < e ∧ Tendsto x atTop (𝓝 e) :=
  converges (a := α) (b := 0) (g := γ) (A := 1) (B := B) (C := 1) hα le_rfl (hα.le.trans hγ) one_pos
    hB zero_le_one (by nlinarith) (by nlinarith) (by linarith) hx0 hx1
    (fun n => by rw [hrec n]; congr 1 <;> ring)

/-- Equation #27 for `β * A ≤ α`. -/
theorem equation27 {α β A : ℝ} (hα : 0 < α) (hβ : 0 < β) (hA : 0 < A) (hβA : β * A ≤ α) {x : ℕ → ℝ}
    (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1)
    (hrec : ∀ n, x (n + 2) = (α + β * x (n + 1) * x n + x n) / (A + x (n + 1) * x n)) :
    ∃ e, 0 < e ∧ Tendsto x atTop (𝓝 e) :=
  converges (a := α) (b := β) (g := 1) (A := A) (B := 1) (C := 0) hα hβ.le zero_le_one hA
    one_pos le_rfl (by linarith) (by linarith) (by linarith) hx0 hx1
    (fun n => by rw [hrec n]; congr 1 <;> ring)

/-- Equation #30 for `β/B ≤ α/A ≤ 1`. -/
theorem equation30 {α β A B : ℝ} (hα : 0 < α) (hβ : 0 < β) (hA : 0 < A) (hB : 0 < B)
    (hβA : β * A ≤ α * B) (hαA : α ≤ A) {x : ℕ → ℝ} (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1)
    (hrec : ∀ n, x (n + 2) = (α + β * x (n + 1) * x n + x n) / (A + B * x (n + 1) * x n + x n)) :
    ∃ e, 0 < e ∧ Tendsto x atTop (𝓝 e) := by
  have hβB : β ≤ B := by
    by_contra hn
    push Not at hn
    have := mul_lt_mul_of_pos_right hn hA
    have := mul_le_mul_of_nonneg_right hαA hB.le
    linarith
  exact converges (a := α) (b := β) (g := 1) (A := A) (B := B) (C := 1) hα hβ.le zero_le_one hA
    hB zero_le_one hβA (by linarith) (by linarith) hx0 hx1
    (fun n => by rw [hrec n]; congr 1 <;> ring)

end OAMD.RatioOrder
