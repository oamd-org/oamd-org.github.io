import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Four constants in quadruple inequalities

C. Schötz, "Quadruple inequalities: between Cauchy-Schwarz and triangle", arXiv:2307.01361v5, Section 5.4, asks for the exact
values of the constants `K_a`, `J_a` (`1 ≤ a ≤ 2`) and `K_{S₀}`, `J_{S₀}`. They are suprema over four pairwise distinct points
`y, z, q, p` of a metric space with `d(y,q)² - d(y,p)² - d(z,q)² + d(z,p)² ≤ 2 d(q,p) d(y,z)` (inequality (Q) of our text, (5) in that paper).

The values are `K_a = 2`, `J_a = 1`, `K_{S₀} = 4`, `J_{S₀} = 2`: theorem `quadruple_constants` at the end.
In the lemmas, `A, B, C, D, u, v` are `d(y,q), d(y,p), d(z,q), d(z,p), d(q,p), d(y,z)`.

Theorem `snowflake`: if four points satisfy (Q) for `d`, then they satisfy it for `d^a`, `0 < a ≤ 1`. For `1/2 < a < 1` this was
left open in C. Schötz, "Convergence rates for the generalized Fréchet mean via the quadruple inequality", arXiv:1812.08037.
-/

namespace OAMD.Quadruple

open Set Real

/-- `y^{-b} ≥ 1 - b (y - 1)` for `y > 0`, `b ≥ 0`. -/
lemma rpow_neg_ge {y b : ℝ} (hy : 0 < y) (hb : 0 ≤ b) : 1 - b * (y - 1) ≤ y ^ (-b) := by
  rw [rpow_def_of_pos hy]
  have h1 := add_one_le_exp (log y * -b)
  have h2 := log_le_sub_one_of_pos hy
  nlinarith [mul_le_mul_of_nonneg_left h2 hb]

/-- Convex functions have nonnegative mixed second differences. -/
lemma convex_mixed {g : ℝ → ℝ} {s : Set ℝ} (hg : ConvexOn ℝ s g) {x p q : ℝ} (hx : x ∈ s)
    (hT : x + p + q ∈ s) (hp : 0 ≤ p) (hq : 0 < q) :
    g (x + p) + g (x + q) ≤ g x + g (x + p + q) := by
  have hpq : 0 < p + q := by linarith
  have h1 := hg.2 hx hT (div_nonneg hq.le hpq.le) (div_nonneg hp hpq.le) (by field_simp; ring)
  have h2 := hg.2 hx hT (div_nonneg hp hpq.le) (div_nonneg hq.le hpq.le) (by field_simp)
  simp only [smul_eq_mul] at h1 h2
  rw [show q / (p + q) * x + p / (p + q) * (x + p + q) = x + p by field_simp; ring] at h1
  rw [show p / (p + q) * x + q / (p + q) * (x + p + q) = x + q by field_simp; ring] at h2
  have e : q / (p + q) + p / (p + q) = 1 := by field_simp; ring
  have e1 : q / (p + q) * g x + p / (p + q) * g x = g x := by rw [← add_mul, e, one_mul]
  have e2 : q / (p + q) * g (x + p + q) + p / (p + q) * g (x + p + q) = g (x + p + q) := by
    rw [← add_mul, e, one_mul]
  linarith

/-- Midpoint bound for the mixed second difference of `t ↦ t^a`, `1 ≤ a ≤ 2`. -/
lemma mixed_rpow {a x p q : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2) (hx : 0 < x) (hp : 0 ≤ p) (hq : 0 < q) :
    a * (a - 1) * (p * q) * (x + (p + q) / 2) ^ (a - 2) ≤
      x ^ a + (x + p + q) ^ a - (x + p) ^ a - (x + q) ^ a := by
  set m := x + (p + q) / 2 with hm
  have hm0 : 0 < m := by positivity
  set M := a * (a - 1) * m ^ (a - 2) with hM
  let P : ℝ → ℝ := fun t => M * ((3 - a) * t ^ 2 / 2 - (2 - a) * t ^ 3 / (6 * m))
  let g : ℝ → ℝ := fun t => t ^ a - P t
  have d1 : ∀ t ∈ Ioi (0:ℝ), HasDerivAt g
      (a * t ^ (a - 1) - M * ((3 - a) * t - (2 - a) * t ^ 2 / (2 * m))) t := by
    intro t ht
    have h1 := hasDerivAt_rpow_const (x := t) (p := a) (Or.inl (ne_of_gt ht))
    have h2 : HasDerivAt P (M * ((3 - a) * t - (2 - a) * t ^ 2 / (2 * m))) t := by
      have h := ((((hasDerivAt_pow 2 t).const_mul (3 - a)).div_const 2).sub
        (((hasDerivAt_pow 3 t).const_mul (2 - a)).div_const (6 * m))).const_mul M
      convert h using 1
      push_cast
      field_simp
      ring
    exact h1.sub h2
  have d2 : ∀ t ∈ Ioi (0:ℝ), HasDerivAt
      (fun t => a * t ^ (a - 1) - M * ((3 - a) * t - (2 - a) * t ^ 2 / (2 * m)))
      (a * ((a - 1) * t ^ (a - 2)) - M * ((3 - a) - (2 - a) * t / m)) t := by
    intro t ht
    have h1 := (hasDerivAt_rpow_const (x := t) (p := a - 1) (Or.inl (ne_of_gt ht))).const_mul a
    rw [show a - 1 - 1 = a - 2 by ring] at h1
    have h := ((((hasDerivAt_id t).const_mul (3 - a))).sub
        (((hasDerivAt_pow 2 t).const_mul (2 - a)).div_const (2 * m))).const_mul M
    refine (h1.sub (h.congr_deriv ?_))
    push_cast
    field_simp
  have eqd : ∀ t ∈ Ioi (0:ℝ), deriv g t =
      a * t ^ (a - 1) - M * ((3 - a) * t - (2 - a) * t ^ 2 / (2 * m)) := fun t ht => (d1 t ht).deriv
  have hconv : ConvexOn ℝ (Ioi 0) g := by
    have hd2 : ∀ t ∈ Ioi (0:ℝ), HasDerivAt (deriv g)
        (a * ((a - 1) * t ^ (a - 2)) - M * ((3 - a) - (2 - a) * t / m)) t := by
      intro t ht
      refine (d2 t ht).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs using eqd s hs
    refine convexOn_of_deriv2_nonneg' (convex_Ioi 0)
      (fun t ht => (d1 t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd2 t ht).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, (hd2 t ht).deriv]
    have hb := rpow_neg_ge (y := t / m) (b := 2 - a) (div_pos ht0 hm0) (by linarith)
    rw [show -(2 - a) = a - 2 by ring, div_rpow ht0.le hm0.le] at hb
    have hmp : 0 < m ^ (a - 2) := rpow_pos_of_pos hm0 _
    have hb' : m ^ (a - 2) * (1 - (2 - a) * (t / m - 1)) ≤ t ^ (a - 2) := by
      rw [le_div_iff₀ hmp] at hb; linarith
    have : 0 ≤ a * (a - 1) := by nlinarith
    have := mul_le_mul_of_nonneg_left hb' this
    have e : M * ((3 - a) - (2 - a) * t / m) =
        a * (a - 1) * (m ^ (a - 2) * (1 - (2 - a) * (t / m - 1))) := by rw [hM]; ring
    rw [e]; linarith
  have key := convex_mixed hconv (x := x) (p := p) (q := q) hx
    (show (0:ℝ) < x + p + q by positivity) hp hq
  have hP : P x + P (x + p + q) - P (x + p) - P (x + q) = M * (p * q) := by
    simp only [P]
    have : (2 - a) * m = (2 - a) * (x + (p + q) / 2) := by rw [hm]
    field_simp
    rw [hm]; ring
  have : a * (a - 1) * (p * q) * m ^ (a - 2) = M * (p * q) := by rw [hM]; ring
  rw [this]
  simp only [g] at key
  linarith

/-- Trapezoid bound: `4 (t^a - c^a) ≤ a (t² - c²)(c^{a-2} + t^{a-2})`. -/
lemma trapezoid_rpow {a c t : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2) (hc : 0 < c) (hct : c ≤ t) :
    4 * (t ^ a - c ^ a) ≤ a * (t ^ 2 - c ^ 2) * (c ^ (a - 2) + t ^ (a - 2)) := by
  let G : ℝ → ℝ := fun t => a * (t ^ 2 - c ^ 2) * (c ^ (a - 2) + t ^ (a - 2)) - 4 * (t ^ a - c ^ a)
  have d : ∀ s ∈ Ici c, HasDerivAt G
      (a * (2 * s) * (c ^ (a - 2) + s ^ (a - 2)) + a * (s ^ 2 - c ^ 2) * ((a - 2) * s ^ (a - 3))
        - 4 * (a * s ^ (a - 1))) s := by
    intro s hs
    have hs0 : s ≠ 0 := (hc.trans_le hs).ne'
    have h1 := hasDerivAt_rpow_const (x := s) (p := a) (Or.inl hs0)
    have h2 := hasDerivAt_rpow_const (x := s) (p := a - 2) (Or.inl hs0)
    rw [show a - 2 - 1 = a - 3 by ring] at h2
    have h3 := (((hasDerivAt_pow 2 s).sub_const (c ^ 2)).const_mul a).mul (h2.const_add (c ^ (a - 2)))
    have h4 := (h1.sub_const (c ^ a)).const_mul 4
    refine (h3.sub h4).congr_deriv ?_
    push_cast; ring
  have mono : MonotoneOn G (Ici c) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici c)
      (fun s hs => (d s hs).continuousAt.continuousWithinAt)
      (fun s hs => (d s (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    have hs' := interior_subset hs
    rw [(d s hs').deriv]
    have hs0 : 0 < s := hc.trans_le hs'
    have hcs : c ≤ s := hs'
    have e1 : s ^ (a - 1) = s ^ (a - 2) * s := by
      rw [← rpow_add_one hs0.ne']; congr 1; ring
    have e2 : s ^ (a - 2) = s ^ (a - 3) * s := by
      rw [← rpow_add_one hs0.ne']; congr 1; ring
    have hpos : 0 < s ^ (a - 3) := rpow_pos_of_pos hs0 _
    -- `(c/s)^{a-2} ≥ 1 + (2-a)(1 - (c/s)²)/2`
    have hb : s ^ (a - 2) * (1 + (2 - a) * (1 - (c / s) ^ 2) / 2) ≤ c ^ (a - 2) := by
      have h := rpow_neg_ge (y := (c / s) ^ 2) (b := (2 - a) / 2) (by positivity) (by linarith)
      have e : ((c / s) ^ 2) ^ (-((2 - a) / 2)) = c ^ (a - 2) / s ^ (a - 2) := by
        rw [← rpow_natCast (c / s) 2, ← rpow_mul (by positivity), ← div_rpow hc.le hs0.le]
        congr 1; push_cast; ring
      rw [e, le_div_iff₀ (rpow_pos_of_pos hs0 _)] at h
      linarith
    have hb2 : s ^ (a - 3) * (s ^ 2 + (2 - a) * (s ^ 2 - c ^ 2) / 2) ≤ c ^ (a - 2) * s := by
      have := mul_le_mul_of_nonneg_right hb hs0.le
      refine le_trans (le_of_eq ?_) this
      rw [e2]; field_simp
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_left hb2 (show 0 ≤ 2 * a by linarith)
    nlinarith [this]
  have := mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hct) hct
  simp only [G] at this
  linarith

/-- Increments of a concave function decrease. -/
lemma concave_incr {h : ℝ → ℝ} (hh : ConcaveOn ℝ (Ici 0) h) {x y k : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hk : 0 ≤ k) : h (y + k) + h x ≤ h (x + k) + h y := by
  rcases hk.eq_or_lt with rfl | hk
  · simp [add_comm]
  have := convex_mixed (g := fun t => -h t) hh.neg (x := x) (p := y - x) (q := k) hx
    (show (0:ℝ) ≤ _ by linarith) (by linarith) hk
  rw [show x + (y - x) = y by ring] at this
  linarith

lemma concave_subadd {h : ℝ → ℝ} (hh : ConcaveOn ℝ (Ici 0) h) (h0 : h 0 = 0) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : h (x + y) ≤ h x + h y := by
  have := concave_incr hh le_rfl hx hy
  rw [h0, zero_add] at this
  linarith

/-- All orders of the squared distances except one. -/
lemma easy_orders {h : ℝ → ℝ} (hh : ConcaveOn ℝ (Ici 0) h) (hm : MonotoneOn h (Ici 0))
    (h0 : h 0 = 0) {a b c d w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hw : 0 ≤ w)
    (hbc : b ≤ c) (H : a + d ≤ b + c + 2 * w) (K : c ≤ a ∨ d ≤ b + 2 * w) :
    h a + h d ≤ h b + h c + 2 * h w := by
  have two : h (b + 2 * w) ≤ h b + 2 * h w := by
    have h1 := concave_subadd hh h0 hb (show 0 ≤ 2 * w by linarith)
    have h2 := concave_subadd hh h0 hw hw
    rw [← two_mul] at h2
    linarith
  rcases le_total a c with hac | hca
  · have K' : d ≤ b + 2 * w := by
      rcases K with K | K
      · linarith
      · exact K
    have h1 := hm (mem_Ici.mpr ha) (mem_Ici.mpr hc) hac
    have h2 := hm (mem_Ici.mpr hd) (mem_Ici.mpr (show 0 ≤ b + 2 * w by linarith)) K'
    linarith
  rcases le_total b d with hbd | hdb
  · have h1 := concave_subadd hh h0 hc (show 0 ≤ a - c by linarith)
    have h2 := concave_subadd hh h0 hb (show 0 ≤ d - b by linarith)
    rw [show c + (a - c) = a by ring] at h1
    rw [show b + (d - b) = d by ring] at h2
    have h3 := hh.2 (show (a - c) ∈ Ici (0:ℝ) from mem_Ici.mpr (by linarith))
      (show (d - b) ∈ Ici (0:ℝ) from mem_Ici.mpr (by linarith))
      (show (0:ℝ) ≤ 1 / 2 by norm_num) (show (0:ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at h3
    have h4 := hm (show 1 / 2 * (a - c) + 1 / 2 * (d - b) ∈ Ici (0:ℝ) from
      mem_Ici.mpr (by linarith)) (mem_Ici.mpr hw) (by linarith)
    linarith
  · have h1 := concave_incr hh hd (show d ≤ c by linarith) (show 0 ≤ a - c by linarith)
    rw [show c + (a - c) = a by ring] at h1
    have h2 := hm (mem_Ici.mpr (show 0 ≤ d + (a - c) by linarith))
      (mem_Ici.mpr (show 0 ≤ b + 2 * w by linarith)) (by linarith)
    linarith

/-- Reduction to `B ≤ C`, `D ≤ A` by relabelling the four points. -/
lemma relabel (f : ℝ → ℝ) (k : ℝ)
    (H : ∀ A B C D u v : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ C → 0 ≤ D → 0 ≤ u → 0 ≤ v →
      A ≤ B + u → A ≤ C + v → D ≤ C + u → D ≤ B + v →
      A ^ 2 + D ^ 2 ≤ B ^ 2 + C ^ 2 + 2 * (u * v) → B ≤ C → D ≤ A →
      f A + f D ≤ f B + f C + k * f √(u * v))
    {A B C D u v : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h1 : A ≤ B + u) (h2 : A ≤ C + v) (h3 : D ≤ C + u) (h4 : D ≤ B + v)
    (h5 : A ^ 2 + D ^ 2 ≤ B ^ 2 + C ^ 2 + 2 * (u * v)) :
    f A + f D ≤ f B + f C + k * f √(u * v) := by
  rcases le_total B C with hBC | hBC <;> rcases le_total D A with hDA | hDA
  · exact H A B C D u v hA hB hC hD hu hv h1 h2 h3 h4 h5 hBC hDA
  · have := H D B C A v u hD hB hC hA hv hu h4 h3 h2 h1 (by linarith) hBC hDA
    rw [mul_comm v u] at this; linarith
  · have := H A C B D v u hA hC hB hD hv hu h2 h1 h4 h3 (by linarith) hBC hDA
    rw [mul_comm v u] at this; linarith
  · have := H D C B A u v hD hC hB hA hu hv h3 h4 h1 h2 (by linarith) hBC hDA
    linarith

/-- The class `S₀` of the paper: `τ(0) = 0`, `τ` nondecreasing, convex, differentiable on `[0,∞)`,
with concave derivative. -/
def InS0 (τ : ℝ → ℝ) : Prop :=
  τ 0 = 0 ∧ MonotoneOn τ (Ici 0) ∧ ConvexOn ℝ (Ici 0) τ ∧ DifferentiableOn ℝ τ (Ici 0) ∧
    ConcaveOn ℝ (Ici 0) (derivWithin τ (Ici 0))

lemma hasDerivAt_sqrt_pos {s : ℝ} (hs : 0 < s) : HasDerivAt (fun s => √s) (1 / (2 * √s)) s := by
  have h := hasDerivAt_rpow_const (x := s) (p := 1 / 2) (Or.inl hs.ne')
  have e : (fun s : ℝ => √s) = fun s => s ^ (1 / 2 : ℝ) := funext fun s => sqrt_eq_rpow s
  rw [e]
  refine h.congr_deriv ?_
  rw [show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num, rpow_neg hs.le, ← sqrt_eq_rpow]
  field_simp

/-- For `τ ∈ S₀` the function `s ↦ τ(√s)` is concave. -/
lemma InS0.concave_sqrt {τ : ℝ → ℝ} (h : InS0 τ) : ConcaveOn ℝ (Ici 0) (fun s => τ √s) := by
  obtain ⟨-, hm, -, hd, hc⟩ := h
  have D : ∀ s ∈ Ioi (0:ℝ), HasDerivAt (fun s => τ √s) (derivWithin τ (Ici 0) √s * (1 / (2 * √s))) s := by
    intro s hs
    have hs0 : 0 < √s := sqrt_pos.mpr hs
    have h1 : HasDerivAt τ (derivWithin τ (Ici 0) √s) √s :=
      ((hd √s hs0.le).hasDerivWithinAt).hasDerivAt (Ici_mem_nhds hs0)
    exact h1.comp s (hasDerivAt_sqrt_pos hs)
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) ?_ ?_ ?_
  · exact hd.continuousOn.comp continuous_sqrt.continuousOn (fun s _ => sqrt_nonneg s)
  · rw [interior_Ici]
    exact fun s hs => (D s hs).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro s hs t ht hst
    rw [(D s hs).deriv, (D t ht).deriv]
    set g := derivWithin τ (Ici 0)
    have hx : 0 < √s := sqrt_pos.mpr hs
    have hy : 0 < √t := sqrt_pos.mpr ht
    have hxy : √s ≤ √t := sqrt_le_sqrt hst
    have g0 : 0 ≤ g 0 := hm.derivWithin_nonneg
    have := hc.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy.le)
      (show 0 ≤ 1 - √s / √t by rw [sub_nonneg, div_le_one hy]; exact hxy)
      (show 0 ≤ √s / √t by positivity) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add] at this
    rw [show √s / √t * √t = √s by field_simp] at this
    have h1 : 0 ≤ (1 - √s / √t) * g 0 :=
      mul_nonneg (by rw [sub_nonneg, div_le_one hy]; exact hxy) g0
    have h2 : √s / √t * g √t ≤ g √s := by linarith
    calc g √t * (1 / (2 * √t)) = (√s / √t * g √t) * (1 / (2 * √s)) := by field_simp
      _ ≤ g √s * (1 / (2 * √s)) := mul_le_mul_of_nonneg_right h2 (by positivity)

/-- **Upper bound 4** for the class `S₀`. -/
theorem s0_bound {τ : ℝ → ℝ} (h : InS0 τ) {A B C D u v : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h1 : A ≤ B + u) (h2 : A ≤ C + v) (h3 : D ≤ C + u) (h4 : D ≤ B + v)
    (h5 : A ^ 2 + D ^ 2 ≤ B ^ 2 + C ^ 2 + 2 * (u * v)) :
    τ A + τ D ≤ τ B + τ C + 4 * τ √(u * v) := by
  refine relabel τ 4 ?_ hA hB hC hD hu hv h1 h2 h3 h4 h5
  clear! A B C D u v
  intro A B C D u v hA hB hC hD hu hv h1 h2 h3 h4 h5 hBC hDA
  have hc := h.concave_sqrt
  have hm : MonotoneOn (fun s => τ √s) (Ici 0) := fun x _ y _ hxy =>
    h.2.1 (sqrt_nonneg x) (sqrt_nonneg y) (sqrt_le_sqrt hxy)
  have h0 : (fun s => τ √s) 0 = 0 := by simp [h.1]
  have hw : 0 ≤ u * v := mul_nonneg hu hv
  have hτ : 0 ≤ τ √(u * v) := by
    have := h.2.1 (mem_Ici.mpr le_rfl) (mem_Ici.mpr (sqrt_nonneg (u * v))) (sqrt_nonneg _)
    rwa [h.1] at this
  by_cases K : C ^ 2 ≤ A ^ 2 ∨ D ^ 2 ≤ B ^ 2 + 2 * (u * v)
  · have := easy_orders hc hm h0 (sq_nonneg A) (sq_nonneg B) (sq_nonneg C) (sq_nonneg D) hw
      (pow_le_pow_left₀ hB hBC 2) h5 K
    simp only [sqrt_sq hA, sqrt_sq hB, sqrt_sq hC, sqrt_sq hD] at this
    linarith
  · push Not at K
    obtain ⟨K1, K2⟩ := K
    have hBD : B < D := lt_of_pow_lt_pow_left₀ 2 hD (by linarith)
    have e1 := convex_mixed h.2.2.1 (x := B) (p := A - B) (q := D - B) hB
      (show (0:ℝ) ≤ _ by linarith) (by linarith) (by linarith)
    rw [show B + (A - B) = A by ring, show B + (D - B) = D by ring] at e1
    have hE : 0 ≤ A + (D - B) := by linarith
    have e2 : (A + (D - B)) ^ 2 ≤ C ^ 2 + 4 * (u * v) := by
      nlinarith [mul_le_mul (show A - B ≤ u by linarith) (show D - B ≤ v by linarith)
        (by linarith) hu]
    have e3 := hm (mem_Ici.mpr (sq_nonneg (A + (D - B))))
      (mem_Ici.mpr (show 0 ≤ C ^ 2 + 4 * (u * v) by positivity)) e2
    have e4 := concave_subadd hc h0 (sq_nonneg C) (show 0 ≤ 4 * (u * v) by linarith)
    have e5 := concave_subadd hc h0 (show 0 ≤ 2 * (u * v) by linarith) (show 0 ≤ 2 * (u * v) by linarith)
    have e6 := concave_subadd hc h0 hw hw
    rw [show 2 * (u * v) + 2 * (u * v) = 4 * (u * v) by ring] at e5
    rw [show u * v + u * v = 2 * (u * v) by ring] at e6
    simp only [sqrt_sq hE, sqrt_sq hC] at e3 e4 e5 e6
    linarith

/-- `2 τ(√(uv)) ≤ τ(u) + τ(v)` for `τ ∈ S₀`. -/
lemma InS0.am_gm {τ : ℝ → ℝ} (h : InS0 τ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    2 * τ √(u * v) ≤ τ u + τ v := by
  have h1 : √(u * v) ≤ 1 / 2 * u + 1 / 2 * v := by
    rw [show 1 / 2 * u + 1 / 2 * v = √((1 / 2 * u + 1 / 2 * v) ^ 2) from (sqrt_sq (by positivity)).symm]
    exact sqrt_le_sqrt (by nlinarith [sq_nonneg (u - v)])
  have h2 := h.2.1 (mem_Ici.mpr (sqrt_nonneg _)) (mem_Ici.mpr (by positivity)) h1
  have h3 := h.2.2.1.2 (mem_Ici.mpr hu) (mem_Ici.mpr hv) (show (0:ℝ) ≤ 1 / 2 by norm_num)
    (show (0:ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h3
  linarith

/-- The Huber function with threshold `R`. -/
noncomputable def huber (R t : ℝ) : ℝ := t ^ 2 - (max (t - R) 0) ^ 2

lemma hasDerivAt_huber (R t : ℝ) : HasDerivAt (huber R) (2 * min t R) t := by
  have hmax : ∀ y : ℝ, HasDerivAt (fun y : ℝ => (max y 0) ^ 2) (2 * max y 0) y := by
    have ne : ∀ y ≠ (0:ℝ), HasDerivAt (fun y : ℝ => (max y 0) ^ 2) (2 * max y 0) y := by
      intro y hy
      rcases lt_or_gt_of_ne hy with hy | hy
      · rw [max_eq_right hy.le, mul_zero]
        refine (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Iio.mem_nhds hy] with z hz
        rw [max_eq_right (le_of_lt hz)]; norm_num
      · rw [max_eq_left hy.le]
        have := hasDerivAt_pow 2 y
        refine (this.congr_deriv (by norm_num)).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioi.mem_nhds (show y ∈ Ioi (0:ℝ) from hy)] with z hz
        rw [max_eq_left (le_of_lt (show (0:ℝ) < z from hz))]
    exact hasDerivAt_of_hasDerivAt_of_ne' (x := 0) (g := fun y => 2 * max y 0) ne
      (by fun_prop) (by fun_prop)
  have h1 := (hasDerivAt_pow 2 t).sub ((hmax (t - R)).comp t ((hasDerivAt_id t).sub_const R))
  refine h1.congr_deriv ?_
  rcases le_total t R with h | h
  · rw [max_eq_right (by linarith), min_eq_left h]; norm_num
  · rw [max_eq_left (by linarith), min_eq_right h]; norm_num; ring

lemma huber_inS0 {R : ℝ} (hR : 0 ≤ R) : InS0 (huber R) := by
  have hdiff : Differentiable ℝ (huber R) := fun t => (hasDerivAt_huber R t).differentiableAt
  have hder : deriv (huber R) = fun t => 2 * min t R := funext fun t => (hasDerivAt_huber R t).deriv
  refine ⟨by simp [huber, hR], ?_, ?_, hdiff.differentiableOn, ?_⟩
  · refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn ?_
    intro x hx
    rw [interior_Ici] at hx
    rw [hder]
    have := le_min (le_of_lt hx) hR
    simp only; linarith
  · refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn ?_
    rw [hder]
    intro x _ y _ hxy
    have := min_le_min_right R hxy
    simp only; linarith
  · have h1 : ConcaveOn ℝ (Ici (0:ℝ)) (fun t => (2:ℝ) • min t R) :=
      ((concaveOn_id (convex_Ici 0)).inf (concaveOn_const R (convex_Ici 0))).smul (by norm_num)
    refine h1.congr ?_
    intro t ht
    simp only [smul_eq_mul]
    exact ((hasDerivAt_huber R t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)).symm

lemma sq_rpow_half {X : ℝ} (hX : 0 ≤ X) (a : ℝ) : (X ^ 2) ^ (a / 2) = X ^ a := by
  rw [← rpow_natCast X 2, ← rpow_mul hX]; congr 1; push_cast; ring

lemma sqrt_rpow {s : ℝ} (hs : 0 ≤ s) (a : ℝ) : √s ^ a = s ^ (a / 2) := by
  rw [sqrt_eq_rpow, ← rpow_mul hs]; congr 1; ring

lemma concave_rpow {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ConcaveOn ℝ (Ici 0) (fun s : ℝ => s ^ p) := by
  have d : ∀ s ∈ Ioi (0:ℝ), HasDerivAt (fun s : ℝ => s ^ p) (p * s ^ (p - 1)) s :=
    fun s hs => hasDerivAt_rpow_const (Or.inl (ne_of_gt hs))
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) ?_ ?_ ?_
  · exact (continuous_id.rpow_const fun _ => Or.inr hp0.le).continuousOn
  · rw [interior_Ici]
    exact fun s hs => (d s hs).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro s hs t ht hst
    rw [(d s hs).deriv, (d t ht).deriv]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hs hst (by linarith)) hp0.le

/-- The extremal inequality behind the critical order of the distances. -/
lemma extremal_ineq {a x d u c : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2) (hx : 0 < x) (hd : 0 < d)
    (hdu : d ≤ u) (hc2 : c ^ 2 = (x + u + d) ^ 2 - 4 * (u * d)) (hxc : x + u ≤ c) :
    (x + d) ^ a + (x + u) ^ a ≤ x ^ a + c ^ a + 2 * √(u * d) ^ a := by
  have hu : 0 < u := hd.trans_le hdu
  have hc : 0 < c := by linarith
  have hud : 0 < u * d := mul_pos hu hd
  have hw : 0 < √(u * d) := sqrt_pos.mpr hud
  have hw2 : √(u * d) ^ 2 = u * d := sq_sqrt hud.le
  set w := √(u * d) with hwdef
  have hcT : c ≤ x + u + d := by
    refine le_of_sq_le_sq ?_ (by positivity)
    linarith
  have hI := mixed_rpow (p := u) (q := d) ha1 ha2 hx hu.le hd
  have hII := trapezoid_rpow ha1 ha2 hc hcT
  rw [show (x + u + d) ^ 2 - c ^ 2 = 4 * (u * d) by linarith] at hII
  have hwu : w ≤ u := by
    refine le_of_sq_le_sq ?_ hu.le
    rw [hw2]; nlinarith
  have hr : c ^ (a - 2) ≤ (x + (u + d) / 2) ^ (a - 2) :=
    rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have hp : c ^ (a - 2) ≤ w ^ (a - 2) :=
    rpow_le_rpow_of_nonpos hw (by linarith) (by linarith)
  have h2w : 2 * w ≤ x + u + d := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hw2]; nlinarith [sq_nonneg (u - d), mul_pos hx hu, mul_pos hx hd, sq_nonneg x]
  have hq : (x + u + d) ^ (a - 2) ≤ a / 2 * w ^ (a - 2) := by
    have h1 : (x + u + d) ^ (a - 2) ≤ (2 * w) ^ (a - 2) :=
      rpow_le_rpow_of_nonpos (by positivity) h2w (by linarith)
    rw [mul_rpow (by norm_num) hw.le] at h1
    have h2 := rpow_one_add_le_one_add_mul_self (s := 1) (p := a - 1) (by norm_num)
      (by linarith) (by linarith)
    have h3 : (2:ℝ) ^ (a - 1) = 2 ^ (a - 2) * 2 := by
      rw [← rpow_add_one (by norm_num)]; congr 1; ring
    rw [show (1:ℝ) + 1 = 2 by norm_num, h3] at h2
    refine h1.trans (mul_le_mul_of_nonneg_right (by linarith) (rpow_nonneg hw.le _))
  have hwa : w ^ a = w ^ (a - 2) * (u * d) := by
    rw [← hw2, ← rpow_natCast w 2, ← rpow_add hw]; congr 1; push_cast; ring
  rw [hwa]
  set W := w ^ (a - 2)
  set P := c ^ (a - 2)
  set K := (x + u + d) ^ (a - 2)
  set M := (x + (u + d) / 2) ^ (a - 2)
  have hW : 0 < W := rpow_pos_of_pos hw _
  -- everything is linear in the four powers now
  have s1 : a * (a - 1) * (u * d) * P ≤ a * (a - 1) * (u * d) * M :=
    mul_le_mul_of_nonneg_left hr (mul_nonneg (by nlinarith) hud.le)
  have s2 : a * (2 - a) * (u * d) * P ≤ a * (2 - a) * (u * d) * W :=
    mul_le_mul_of_nonneg_left hp (mul_nonneg (by nlinarith) hud.le)
  have s3 : a * (u * d) * K ≤ a * (u * d) * (a / 2 * W) :=
    mul_le_mul_of_nonneg_left hq (mul_nonneg (by linarith) hud.le)
  have s4 : 0 ≤ (u * d) * W * (a - 2) ^ 2 := by positivity
  nlinarith [hI, hII, s1, s2, s3, s4]

/-- **Upper bound 2** for the powers `t^a`, `1 ≤ a ≤ 2`. -/
theorem power_bound {a : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2) {A B C D u v : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h1 : A ≤ B + u) (h2 : A ≤ C + v) (h3 : D ≤ C + u) (h4 : D ≤ B + v)
    (h5 : A ^ 2 + D ^ 2 ≤ B ^ 2 + C ^ 2 + 2 * (u * v)) :
    A ^ a + D ^ a ≤ B ^ a + C ^ a + 2 * √(u * v) ^ a := by
  refine relabel (fun t => t ^ a) 2 ?_ hA hB hC hD hu hv h1 h2 h3 h4 h5
  clear! A B C D u v
  intro A B C D u v hA hB hC hD hu hv h1 h2 h3 h4 h5 hBC hDA
  have hc : ConcaveOn ℝ (Ici 0) (fun s : ℝ => s ^ (a / 2)) :=
    concave_rpow (by linarith) (by linarith)
  have hm : MonotoneOn (fun s : ℝ => s ^ (a / 2)) (Ici 0) := fun x hx y _ hxy =>
    rpow_le_rpow hx hxy (by linarith)
  have h0 : (fun s : ℝ => s ^ (a / 2)) 0 = 0 := by
    exact zero_rpow (by linarith)
  have hw : 0 ≤ u * v := mul_nonneg hu hv
  rw [sqrt_rpow hw]
  by_cases K : C ^ 2 ≤ A ^ 2 ∨ D ^ 2 ≤ B ^ 2 + 2 * (u * v)
  · have := easy_orders hc hm h0 (sq_nonneg A) (sq_nonneg B) (sq_nonneg C) (sq_nonneg D) hw
      (pow_le_pow_left₀ hB hBC 2) h5 K
    simpa only [sq_rpow_half hA, sq_rpow_half hB, sq_rpow_half hC, sq_rpow_half hD] using this
  · push Not at K
    obtain ⟨K1, K2⟩ := K
    have hBD : B < D := lt_of_pow_lt_pow_left₀ 2 hD (by linarith)
    obtain ⟨d, hd⟩ : ∃ d, d = D - B := ⟨_, rfl⟩
    have hd0 : 0 < d := by linarith
    have hdu : d ≤ u := by linarith
    have hdv : d ≤ v := by linarith
    have hDd : D = B + d := by linarith
    have hs : u * d ≤ u * v := mul_le_mul_of_nonneg_left hdv hu
    have hB0 : 0 < B := by
      by_contra hneg
      have hB' : B = 0 := le_antisymm (not_lt.mp hneg) hB
      rw [hDd, hB'] at K2
      nlinarith
    set k := D ^ 2 - B ^ 2 - 2 * (u * v) with hk
    have hk0 : 0 < k := by linarith
    have hAu : A ^ 2 ≤ (B + u) ^ 2 := pow_le_pow_left₀ hA h1 2
    set y := (B + u) ^ 2 + k with hy
    have hy0 : u * d ≤ y := by nlinarith
    set c := √((B + u + d) ^ 2 - 4 * (u * d)) with hcdef
    have hrad : (B + u + d) ^ 2 - 4 * (u * d) = y + (u * v - u * d) + (u * v - u * d) := by
      rw [hy, hk, hDd]; ring
    have hrad0 : 0 ≤ (B + u + d) ^ 2 - 4 * (u * d) := by
      nlinarith [sq_nonneg (u - d), mul_nonneg hB hu, mul_nonneg hB hd0.le]
    have hc2 : c ^ 2 = (B + u + d) ^ 2 - 4 * (u * d) := sq_sqrt hrad0
    have hc0 : 0 ≤ c := sqrt_nonneg _
    have hxc : B + u ≤ c := by
      refine le_of_sq_le_sq ?_ hc0
      rw [hc2, hrad]; linarith
    have E := extremal_ineq ha1 ha2 hB0 hd0 hdu hc2 hxc
    have hud : 0 ≤ u * d := mul_nonneg hu hd0.le
    have g1 := concave_incr hc hud hy0 (sub_nonneg.mpr hs)
    have g2 := concave_incr hc hud (show u * d ≤ y + (u * v - u * d) by linarith)
      (sub_nonneg.mpr hs)
    have g3 := concave_incr hc (sq_nonneg A) hAu hk0.le
    have g4 := hm (mem_Ici.mpr (show 0 ≤ A ^ 2 + k by positivity)) (mem_Ici.mpr (sq_nonneg C))
      (by linarith)
    rw [show u * d + (u * v - u * d) = u * v by ring] at g1 g2
    rw [← hrad, ← hc2] at g2
    rw [sqrt_rpow hud] at E
    simp only [sq_rpow_half hA, sq_rpow_half hC, sq_rpow_half hc0,
      sq_rpow_half (show 0 ≤ B + u by linarith)] at g1 g2 g3 g4
    rw [hDd]
    linarith

/-! ## The four constants -/

/-- `K_a`: all ratios with `(d(q,p) d(y,z))^{a/2}` in the denominator. -/
def KPow (a : ℝ) : Set ℝ :=
  {r | ∃ (Q : Type) (_ : MetricSpace Q) (y z q p : Q),
    (y ≠ z ∧ y ≠ q ∧ y ≠ p ∧ z ≠ q ∧ z ≠ p ∧ q ≠ p) ∧
    dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤ 2 * dist q p * dist y z ∧
    r = (dist y q ^ a - dist y p ^ a - dist z q ^ a + dist z p ^ a) /
      (dist q p ^ (a / 2) * dist y z ^ (a / 2))}

/-- `J_a`: all ratios with `d(q,p)^a + d(y,z)^a` in the denominator. -/
def JPow (a : ℝ) : Set ℝ :=
  {r | ∃ (Q : Type) (_ : MetricSpace Q) (y z q p : Q),
    (y ≠ z ∧ y ≠ q ∧ y ≠ p ∧ z ≠ q ∧ z ≠ p ∧ q ≠ p) ∧
    dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤ 2 * dist q p * dist y z ∧
    r = (dist y q ^ a - dist y p ^ a - dist z q ^ a + dist z p ^ a) /
      (dist q p ^ a + dist y z ^ a)}

/-- `K_{S₀}`. -/
def KS0 : Set ℝ :=
  {r | ∃ τ : ℝ → ℝ, InS0 τ ∧ (∃ x, 0 ≤ x ∧ τ x ≠ 0) ∧
    ∃ (Q : Type) (_ : MetricSpace Q) (y z q p : Q),
    (y ≠ z ∧ y ≠ q ∧ y ≠ p ∧ z ≠ q ∧ z ≠ p ∧ q ≠ p) ∧
    dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤ 2 * dist q p * dist y z ∧
    r = (τ (dist y q) - τ (dist y p) - τ (dist z q) + τ (dist z p)) / τ √(dist q p * dist y z)}

/-- `J_{S₀}`. -/
def JS0 : Set ℝ :=
  {r | ∃ τ : ℝ → ℝ, InS0 τ ∧ (∃ x, 0 ≤ x ∧ τ x ≠ 0) ∧
    ∃ (Q : Type) (_ : MetricSpace Q) (y z q p : Q),
    (y ≠ z ∧ y ≠ q ∧ y ≠ p ∧ z ≠ q ∧ z ≠ p ∧ q ≠ p) ∧
    dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤ 2 * dist q p * dist y z ∧
    r = (τ (dist y q) - τ (dist y p) - τ (dist z q) + τ (dist z p)) /
      (τ (dist q p) + τ (dist y z))}

lemma tri {Q : Type*} [MetricSpace Q] (y z q p : Q) :
    dist y q ≤ dist y p + dist q p ∧ dist y q ≤ dist z q + dist y z ∧
    dist z p ≤ dist z q + dist q p ∧ dist z p ≤ dist y p + dist y z := by
  refine ⟨?_, ?_, dist_triangle z q p, ?_⟩
  · have := dist_triangle y p q; rwa [dist_comm p q] at this
  · have := dist_triangle y z q; linarith
  · have := dist_triangle z y p; rw [dist_comm z y] at this; linarith

theorem power_metric {a : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2) {Q : Type*} [MetricSpace Q] (y z q p : Q)
    (h : dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤ 2 * dist q p * dist y z) :
    dist y q ^ a - dist y p ^ a - dist z q ^ a + dist z p ^ a ≤ 2 * √(dist q p * dist y z) ^ a := by
  obtain ⟨t1, t2, t3, t4⟩ := tri y z q p
  have := power_bound ha1 ha2 dist_nonneg dist_nonneg dist_nonneg dist_nonneg dist_nonneg dist_nonneg
    t1 t2 t3 t4 (by linarith)
  linarith

theorem s0_metric {τ : ℝ → ℝ} (hτ : InS0 τ) {Q : Type*} [MetricSpace Q] (y z q p : Q)
    (h : dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤ 2 * dist q p * dist y z) :
    τ (dist y q) - τ (dist y p) - τ (dist z q) + τ (dist z p) ≤ 4 * τ √(dist q p * dist y z) := by
  obtain ⟨t1, t2, t3, t4⟩ := tri y z q p
  have := s0_bound hτ dist_nonneg dist_nonneg dist_nonneg dist_nonneg dist_nonneg dist_nonneg
    t1 t2 t3 t4 (by linarith)
  linarith

/-- The collinear points `0, 1+e, 1, e`. -/
lemma line_points {e : ℝ} (h0 : 0 < e) (h1 : e < 1) :
    ((0:ℝ) ≠ 1 + e ∧ (0:ℝ) ≠ 1 ∧ (0:ℝ) ≠ e ∧ 1 + e ≠ 1 ∧ 1 + e ≠ e ∧ (1:ℝ) ≠ e) ∧
    dist (0:ℝ) 1 = 1 ∧ dist (0:ℝ) e = e ∧ dist (1 + e) 1 = e ∧ dist (1 + e) e = 1 ∧
    dist 1 e = 1 - e ∧ dist 0 (1 + e) = 1 + e := by
  refine ⟨⟨by linarith, by norm_num, h0.ne, by linarith, by linarith, h1.ne'⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · rw [dist_comm, Real.dist_eq, sub_zero, abs_of_pos h0]
  · rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos h0]
  · rw [Real.dist_eq, add_sub_cancel_right, abs_one]
  · rw [Real.dist_eq, abs_of_pos (by linarith)]
  · rw [dist_comm, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]

theorem KPow_isLUB {a : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2) : IsLUB (KPow a) 2 := by
  constructor
  · rintro r ⟨Q, _, y, z, q, p, -, h, rfl⟩
    have := power_metric ha1 ha2 y z q p h
    rw [sqrt_rpow (by positivity), mul_rpow dist_nonneg dist_nonneg] at this
    exact div_le_of_le_mul₀ (by positivity) (by norm_num) this
  · intro b hb
    refine le_of_forall_pos_le_add fun s hs => ?_
    set e := min (1 / 2) (s / 2) with he
    have e0 : 0 < e := lt_min (by norm_num) (by linarith)
    have e1 : e < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have e2 : e ≤ s / 2 := min_le_right _ _
    obtain ⟨hne, d1, d2, d3, d4, d5, d6⟩ := line_points e0 e1
    have := hb ⟨ℝ, inferInstance, 0, 1 + e, 1, e, hne, by rw [d1, d2, d3, d4, d5, d6]; nlinarith, rfl⟩
    rw [d1, d2, d3, d4, d5, d6, one_rpow, ← mul_rpow (by linarith) (by linarith)] at this
    have hea : e ^ a ≤ e := by
      simpa using rpow_le_rpow_of_exponent_ge e0 e1.le ha1
    have hden : ((1 - e) * (1 + e)) ^ (a / 2) ≤ 1 :=
      rpow_le_one (by nlinarith) (by nlinarith) (by linarith)
    have hden0 : 0 < ((1 - e) * (1 + e)) ^ (a / 2) := rpow_pos_of_pos (by nlinarith) _
    have hnum : 1 - e ^ a - e ^ a + 1 ≤ (1 - e ^ a - e ^ a + 1) / ((1 - e) * (1 + e)) ^ (a / 2) := by
      rw [le_div_iff₀ hden0]
      exact mul_le_of_le_one_right (by linarith) hden
    linarith

theorem JPow_isLUB {a : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2) : IsLUB (JPow a) 1 := by
  constructor
  · rintro r ⟨Q, _, y, z, q, p, -, h, rfl⟩
    have := power_metric ha1 ha2 y z q p h
    have h2 : 2 * √(dist q p * dist y z) ^ a ≤ dist q p ^ a + dist y z ^ a := by
      rw [sqrt_rpow (by positivity), mul_rpow dist_nonneg dist_nonneg]
      have e : ∀ X : ℝ, 0 ≤ X → X ^ a = (X ^ (a / 2)) ^ 2 := by
        intro X hX
        rw [← rpow_natCast (X ^ (a / 2)) 2, ← rpow_mul hX]; congr 1; push_cast; ring
      rw [e _ (dist_nonneg (x := q) (y := p)), e _ (dist_nonneg (x := y) (y := z))]
      nlinarith [sq_nonneg (dist q p ^ (a / 2) - dist y z ^ (a / 2))]
    exact div_le_of_le_mul₀ (by positivity) (by norm_num) (by linarith)
  · intro b hb
    by_contra hlt
    push Not at hlt
    set e := min (1 / 2) ((1 - b) / 5) with he
    have e0 : 0 < e := lt_min (by norm_num) (by linarith)
    have e1 : e ≤ 1 / 2 := min_le_left _ _
    have e2 : e ≤ (1 - b) / 5 := min_le_right _ _
    obtain ⟨hne, d1, d2, d3, d4, d5, d6⟩ := line_points e0 (by linarith)
    have := hb ⟨ℝ, inferInstance, 0, 1 + e, 1, e, hne, by rw [d1, d2, d3, d4, d5, d6]; nlinarith, rfl⟩
    rw [d1, d2, d3, d4, d5, d6, one_rpow] at this
    have hea : e ^ a ≤ e := by
      simpa using rpow_le_rpow_of_exponent_ge e0 (by linarith) ha1
    have f1 : (1 - e) ^ a ≤ 1 := rpow_le_one (by linarith) (by linarith) (by linarith)
    have f2 : (1 + e) ^ a ≤ (1 + e) ^ 2 := by
      have := rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + e by linarith) ha2
      rwa [rpow_two] at this
    have f0 : 0 < (1 - e) ^ a + (1 + e) ^ a := by
      have := rpow_pos_of_pos (show 0 < 1 - e by linarith) a
      have := rpow_pos_of_pos (show 0 < 1 + e by linarith) a
      linarith
    rw [div_le_iff₀ f0] at this
    have hb0 : 0 < b := by
      by_contra hb0
      push Not at hb0
      nlinarith
    nlinarith

/-- Distance table of the extremal four-point spaces, in the order `y, z, q, p`; `t = R/(R+2)`. -/
def dtab (R t : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0, 1, R + 1, R], ![1, 0, R + 1 + t, R + 1], ![R + 1, R + 1 + t, 0, 1], ![R, R + 1, 1, 0]]

/-- The table is a metric. -/
@[instance_reducible]
noncomputable def fourPoint (R t : ℝ) (hR : 1 ≤ R) (h0 : 0 < t) (h1 : t < 1) :
    MetricSpace (Fin 4) where
  dist := dtab R t
  dist_self i := by fin_cases i <;> simp [dtab]
  dist_comm i j := by fin_cases i <;> fin_cases j <;> simp [dtab]
  dist_triangle i j k := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [dtab] <;> linarith
  eq_of_dist_eq_zero {i j} h := by
    fin_cases i <;> fin_cases j <;> simp [dtab] at h ⊢ <;> linarith

/-- The Huber function on the extremal four-point space. -/
lemma huber_values {R t : ℝ} (hR : 1 ≤ R) (h0 : 0 < t) :
    huber R (R + 1) - huber R R - huber R (R + 1 + t) + huber R (R + 1) = 2 * R * (1 - t) ∧
    huber R 1 = 1 := by
  unfold huber
  rw [max_eq_left (by linarith : (0:ℝ) ≤ R + 1 - R), max_eq_left (by linarith : (0:ℝ) ≤ R - R),
    max_eq_left (by linarith : (0:ℝ) ≤ R + 1 + t - R), max_eq_right (by linarith : 1 - R ≤ (0:ℝ))]
  constructor <;> ring

lemma s0_witness {R : ℝ} (hR : 1 ≤ R) :
    4 * R / (R + 2) ∈ KS0 ∧ 2 * R / (R + 2) ∈ JS0 := by
  have h2 : 0 < R + 2 := by linarith
  have h0 : 0 < R / (R + 2) := by positivity
  have h1 : R / (R + 2) < 1 := by rw [div_lt_one h2]; linarith
  obtain ⟨t, ht⟩ : ∃ t, t = R / (R + 2) := ⟨_, rfl⟩
  rw [← ht] at h0 h1
  have ht' : t * (R + 2) = R := by rw [ht]; field_simp
  obtain ⟨v1, v2⟩ := huber_values hR h0
  have hS := huber_inS0 (show 0 ≤ R by linarith)
  have hne : ∃ x, 0 ≤ x ∧ huber R x ≠ 0 := ⟨1, by norm_num, by rw [v2]; norm_num⟩
  have hdist : ((0 : Fin 4) ≠ 1 ∧ (0 : Fin 4) ≠ 2 ∧ (0 : Fin 4) ≠ 3 ∧ (1 : Fin 4) ≠ 2 ∧
    (1 : Fin 4) ≠ 3 ∧ (2 : Fin 4) ≠ 3) := by decide
  let ms := fourPoint R t hR h0 h1
  have d1 : dist (0 : Fin 4) 2 = R + 1 := rfl
  have d2 : dist (0 : Fin 4) 3 = R := rfl
  have d3 : dist (1 : Fin 4) 2 = R + 1 + t := rfl
  have d4 : dist (1 : Fin 4) 3 = R + 1 := rfl
  have d5 : dist (2 : Fin 4) 3 = 1 := rfl
  have d6 : dist (0 : Fin 4) 1 = 1 := rfl
  have h5 : dist (0 : Fin 4) 2 ^ 2 - dist (0 : Fin 4) 3 ^ 2 - dist (1 : Fin 4) 2 ^ 2
      + dist (1 : Fin 4) 3 ^ 2 ≤ 2 * dist (2 : Fin 4) 3 * dist (0 : Fin 4) 1 := by
    rw [d1, d2, d3, d4, d5, d6]
    nlinarith [sq_nonneg (1 - t)]
  have e : 2 * R * (1 - t) = 4 * R / (R + 2) := by rw [ht]; field_simp; ring
  constructor
  · refine ⟨huber R, hS, hne, Fin 4, ms, 0, 1, 2, 3, hdist, h5, ?_⟩
    rw [d1, d2, d3, d4, d5, d6, v1, mul_one, sqrt_one, v2, div_one, e]
  · refine ⟨huber R, hS, hne, Fin 4, ms, 0, 1, 2, 3, hdist, h5, ?_⟩
    rw [d1, d2, d3, d4, d5, d6, v1, v2, e]; ring

theorem KS0_isLUB : IsLUB KS0 4 := by
  constructor
  · rintro r ⟨τ, hτ, -, Q, _, y, z, q, p, -, h, rfl⟩
    have h1 := s0_metric hτ y z q p h
    have h2 := hτ.2.1 (mem_Ici.mpr le_rfl) (mem_Ici.mpr (sqrt_nonneg (dist q p * dist y z)))
      (sqrt_nonneg _)
    rw [hτ.1] at h2
    exact div_le_of_le_mul₀ h2 (by norm_num) h1
  · intro b hb
    refine le_of_forall_pos_le_add fun s hs => ?_
    have h := hb (s0_witness (R := 1 + 8 / s) (by have : 0 < 8 / s := by positivity
                                                  linarith)).1
    refine le_trans ?_ (add_le_add_left h s)
    rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    have : 8 / s * s = 8 := by field_simp
    nlinarith

theorem JS0_isLUB : IsLUB JS0 2 := by
  constructor
  · rintro r ⟨τ, hτ, -, Q, _, y, z, q, p, -, h, rfl⟩
    have h1 := s0_metric hτ y z q p h
    have h2 := hτ.am_gm (u := dist q p) (v := dist y z) dist_nonneg dist_nonneg
    have h3 := hτ.2.1 (mem_Ici.mpr le_rfl) (mem_Ici.mpr (sqrt_nonneg (dist q p * dist y z)))
      (sqrt_nonneg _)
    rw [hτ.1] at h3
    exact div_le_of_le_mul₀ (by linarith) (by norm_num) (by linarith)
  · intro b hb
    refine le_of_forall_pos_le_add fun s hs => ?_
    have h := hb (s0_witness (R := 1 + 4 / s) (by have : 0 < 4 / s := by positivity
                                                  linarith)).2
    refine le_trans ?_ (add_le_add_left h s)
    rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    have : 4 / s * s = 4 := by field_simp
    nlinarith

/-- **The quadruple inequality passes to the power metrics `d^a`, `0 < a ≤ 1`**, one labelled quadruple at a time.
For `1/2 < a < 1` this answers the question after Theorem 3 of arXiv:1812.08037 (Electron. J. Stat. 13 (2019)). -/
theorem snowflake {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) {Q : Type*} [MetricSpace Q] (y z q p : Q)
    (h : dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤ 2 * dist q p * dist y z) :
    (dist y q ^ a) ^ 2 - (dist y p ^ a) ^ 2 - (dist z q ^ a) ^ 2 + (dist z p ^ a) ^ 2 ≤
      2 * dist q p ^ a * dist y z ^ a := by
  have e : ∀ X : ℝ, 0 ≤ X → (X ^ a) ^ 2 = X ^ (2 * a) := by
    intro X hX
    rw [← rpow_natCast (X ^ a) 2, ← rpow_mul hX]; congr 1; push_cast; ring
  rcases le_total (1 / 2) a with ha | ha
  · have := power_metric (a := 2 * a) (by linarith) (by linarith) y z q p h
    rw [sqrt_rpow (by positivity), show 2 * a / 2 = a by ring,
      mul_rpow dist_nonneg dist_nonneg] at this
    rw [e _ dist_nonneg, e _ dist_nonneg, e _ dist_nonneg, e _ dist_nonneg]
    linarith
  · obtain ⟨t1, t2, t3, t4⟩ := tri y z q p
    have hc := concave_rpow (p := 2 * a) (by linarith) (by linarith)
    have h0 : (fun s : ℝ => s ^ (2 * a)) 0 = 0 := zero_rpow (by linarith)
    have sub : ∀ X Y Z : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ Z → X ≤ Y + Z →
        (X ^ a) ^ 2 ≤ (Y ^ a) ^ 2 + (Z ^ a) ^ 2 := by
      intro X Y Z hX hY hZ hXYZ
      rw [e X hX, e Y hY, e Z hZ]
      exact (rpow_le_rpow hX hXYZ (by linarith)).trans (concave_subadd hc h0 hY hZ)
    have s1 := sub _ _ _ dist_nonneg dist_nonneg dist_nonneg t1
    have s2 := sub _ _ _ dist_nonneg dist_nonneg dist_nonneg t2
    have s3 := sub _ _ _ dist_nonneg dist_nonneg dist_nonneg t3
    have s4 := sub _ _ _ dist_nonneg dist_nonneg dist_nonneg t4
    have pu : 0 ≤ dist q p ^ a := rpow_nonneg dist_nonneg _
    have pv : 0 ≤ dist y z ^ a := rpow_nonneg dist_nonneg _
    rcases le_total (dist q p ^ a) (dist y z ^ a) with huv | huv
    · nlinarith [mul_le_mul_of_nonneg_left huv pu]
    · nlinarith [mul_le_mul_of_nonneg_left huv pv]

/-- **Main theorem.** The four constants left open in Section 5.4 of arXiv:2307.01361. -/
theorem quadruple_constants :
    (∀ a : ℝ, 1 ≤ a → a ≤ 2 → IsLUB (KPow a) 2 ∧ IsLUB (JPow a) 1) ∧ IsLUB KS0 4 ∧ IsLUB JS0 2 :=
  ⟨fun _ h1 h2 => ⟨KPow_isLUB h1 h2, JPow_isLUB h1 h2⟩, KS0_isLUB, JS0_isLUB⟩

end OAMD.Quadruple
