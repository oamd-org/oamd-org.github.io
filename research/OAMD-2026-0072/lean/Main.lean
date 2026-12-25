import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
/-!
# Circular means with any exponent in complex `ℓ_p²`

For `q > 0` the quotient is `(mean of ‖x + e^{it} y‖^q) / (‖x‖² + ‖y‖²)^(q/2)`.

* `max_H`, `max_k`: its largest value for `2 ≤ p < ∞`, for `q ≤ p` and for `q ≥ p`.
* `min_H`, `min_k`: its smallest value for `1 ≤ p ≤ 2`, for `q ≥ p` and for `q ≤ p`.

A sign `ε = 1` or `ε = -1` treats the two directions together. Throughout `r = p/2`, `s = q/p`.
-/

open Real MeasureTheory
namespace OAMD.CircularMeans

/-! ## Concavity up to a sign -/
/-- `ε = 1`: `z ↦ z^s` is concave on `[0,∞)`. `ε = -1`: it is convex. -/
def P (ε s : ℝ) : Prop := ∀ a b l : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ l → l ≤ 1 →
  ε * (l * a^s + (1-l) * b^s) ≤ ε * (l*a + (1-l)*b)^s

lemma conc_rpow {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1) : ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ => x^s) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx' : (0:ℝ) ≤ x := hx
  have hy' : (0:ℝ) ≤ y := hy
  have h1 : 1 ≤ 1/s := by rw [le_div_iff₀ hs0]; linarith
  have h := (convexOn_rpow h1).2 (Set.mem_Ici.2 (rpow_nonneg hx' s)) (Set.mem_Ici.2 (rpow_nonneg hy' s))
    ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have back : ∀ z : ℝ, 0 ≤ z → (z^s)^(1/s) = z := by
    intro z hz; rw [← rpow_mul hz, mul_one_div_cancel hs0.ne', rpow_one]
  rw [back x hx', back y hy'] at h
  have p0 : 0 ≤ a * x^s + b * y^s := by positivity
  have h2 := rpow_le_rpow (by positivity) h hs0.le
  rwa [← rpow_mul p0, one_div_mul_cancel hs0.ne', rpow_one] at h2

lemma P_one {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) : P 1 s := by
  intro a b l ha hb hl hl1
  have := (conc_rpow h0 h1).2 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 hb) hl (by linarith : 0 ≤ 1-l) (by ring)
  simp only [smul_eq_mul] at this
  linarith

lemma P_neg {s : ℝ} (h1 : 1 ≤ s) : P (-1) s := by
  intro a b l ha hb hl hl1
  have := (convexOn_rpow h1).2 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 hb) hl (by linarith : 0 ≤ 1-l) (by ring)
  simp only [smul_eq_mul] at this
  linarith

lemma mid {ε s x y : ℝ} (h : P ε s) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ε * (x^s + y^s) ≤ ε * (2 * ((x+y)/2)^s) := by
  have := h x y (1/2) hx hy (by norm_num) (by norm_num)
  rw [show 1/2*x + (1-1/2)*y = (x+y)/2 by ring] at this
  linarith

/-- one exchange: `x' ≤ x`, `y' ≤ y` -/
lemma swap {ε s x x' y y' : ℝ} (hP : P ε s) (hx' : 0 ≤ x') (hy' : 0 ≤ y') (hx : x' ≤ x) (hy : y' ≤ y) :
    ε * ((x+y)^s + (x'+y')^s) ≤ ε * ((x+y')^s + (x'+y)^s) := by
  rcases eq_or_lt_of_le (add_le_add hx hy) with h | h
  · have h1 : x' = x := by linarith
    have h2 : y' = y := by linarith
    subst h1; subst h2; rfl
  · set d := x + y - (x' + y') with hd
    have hdp : 0 < d := by linarith
    set l := (x - x')/d with hl
    have hl0 : 0 ≤ l := div_nonneg (by linarith) hdp.le
    have hl1 : l ≤ 1 := by rw [hl, div_le_one hdp]; linarith
    have hld : l * d = x - x' := div_mul_cancel₀ _ hdp.ne'
    have a1 := hP (x+y) (x'+y') l (by linarith) (by linarith) hl0 hl1
    have a2 := hP (x'+y') (x+y) l (by linarith) (by linarith) hl0 hl1
    have e1 : l * (x+y) + (1-l)*(x'+y') = x + y' := by
      have : l * (x+y) + (1-l)*(x'+y') = l*d + (x'+y') := by rw [hd]; ring
      rw [this, hld]; ring
    have e2 : l * (x'+y') + (1-l)*(x+y) = x' + y := by
      have : l * (x'+y') + (1-l)*(x+y) = (x+y) - l*d := by rw [hd]; ring
      rw [this, hld]; ring
    rw [e1] at a1; rw [e2] at a2
    linarith

/-- the sum of a power at `v` and at `-v` -/
noncomputable def Gu (r v : ℝ) : ℝ := (1+v)^r + (1-v)^r

lemma Gu_nonneg {r v : ℝ} (h1 : -1 ≤ v) (h2 : v ≤ 1) : 0 ≤ Gu r v :=
  add_nonneg (rpow_nonneg (by linarith) _) (rpow_nonneg (by linarith) _)

/-- Lemma A -/
lemma Gu_mono {ε r h v : ℝ} (hP : P (-ε) r) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hv : -1 ≤ v) (hv' : v ≤ 1) :
    ε * Gu r (h*v) ≤ ε * Gu r v := by
  have a1 := hP (1+v) (1-v) ((1+h)/2) (by linarith) (by linarith) (by linarith) (by linarith)
  have a2 := hP (1-v) (1+v) ((1+h)/2) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [show (1+h)/2*(1+v) + (1-(1+h)/2)*(1-v) = 1 + h*v by ring] at a1
  rw [show (1+h)/2*(1-v) + (1-(1+h)/2)*(1+v) = 1 - h*v by ring] at a2
  unfold Gu
  linarith

lemma sgn_rpow {ε s x y : ℝ} (hε : ε = 1 ∨ ε = -1) (hs : 0 ≤ s) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ε * x ≤ ε * y) : ε * x^s ≤ ε * y^s := by
  rcases hε with rfl | rfl
  · have := rpow_le_rpow hx (by linarith : x ≤ y) hs; linarith
  · have := rpow_le_rpow hy (by linarith : y ≤ x) hs; linarith

/-! ## The four-point inequality -/
noncomputable def W (r s A B h k a b : ℝ) : ℝ := (A * (1+h*a)^r + B * (1+k*b)^r)^s

lemma hv_bd {h a : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (ha : |a| ≤ 1) : 0 ≤ 1 + h*a ∧ 0 ≤ 1 - h*a := by
  have : |h*a| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg h0]; nlinarith [abs_nonneg a]
  have := abs_le.1 this
  constructor <;> linarith [this.1, this.2]

lemma half_turn {ε r s A B h k a : ℝ} (hε : ε = 1 ∨ ε = -1) (hs : 0 < s) (hP : P ε s) (hQ : P (-ε) r)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (h0 : 0 ≤ h) (h1 : h ≤ 1) (k0 : 0 ≤ k) (k1 : k ≤ 1) (ha : |a| ≤ 1) :
    ε * ((A * (1+h*a)^r + B * (1-k*a)^r)^s + (A * (1-h*a)^r + B * (1+k*a)^r)^s)
      ≤ ε * (2 * ((A+B)/2 * Gu r a)^s) := by
  obtain ⟨x1, x2⟩ := hv_bd h0 h1 ha
  obtain ⟨y1, y2⟩ := hv_bd k0 k1 ha
  obtain ⟨a0, a1⟩ := abs_le.1 ha
  have p1 := rpow_nonneg x1 r
  have p2 := rpow_nonneg x2 r
  have p3 := rpow_nonneg y1 r
  have p4 := rpow_nonneg y2 r
  have m := mid hP (add_nonneg (mul_nonneg hA p1) (mul_nonneg hB p4))
    (add_nonneg (mul_nonneg hA p2) (mul_nonneg hB p3))
  have g1 := mul_le_mul_of_nonneg_left (Gu_mono hQ h0 h1 a0 a1) hA
  have g2 := mul_le_mul_of_nonneg_left (Gu_mono hQ k0 k1 a0 a1) hB
  have e : (A * (1+h*a)^r + B * (1-k*a)^r + (A * (1-h*a)^r + B * (1+k*a)^r))/2
      = (A * Gu r (h*a) + B * Gu r (k*a))/2 := by unfold Gu; ring
  rw [e] at m
  have q := sgn_rpow (s := s) hε hs.le (x := (A * Gu r (h*a) + B * Gu r (k*a))/2) (y := (A+B)/2 * Gu r a)
    (by rw [← e]; positivity) (mul_nonneg (by positivity) (Gu_nonneg a0 a1)) (by linarith)
  linarith

lemma W_four_aux {ε r s A B h k a b : ℝ} (hε : ε = 1 ∨ ε = -1) (hr : 0 < r) (hs : 0 < s) (hP : P ε s)
    (hQ : P (-ε) r) (hA : 0 ≤ A) (hB : 0 ≤ B) (h0 : 0 ≤ h) (h1 : h ≤ 1) (k0 : 0 ≤ k) (k1 : k ≤ 1)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (i2 : -a ≤ b) :
    ε * (W r s A B h k a b + W r s A B h k (-a) (-b) + W r s A B h k b a + W r s A B h k (-b) (-a))
      ≤ ε * (2 * ((A+B)/2 * Gu r a)^s + 2 * ((A+B)/2 * Gu r b)^s) := by
  obtain ⟨x1, x2⟩ := hv_bd h0 h1 ha
  obtain ⟨y1, y2⟩ := hv_bd k0 k1 ha
  obtain ⟨z1, z2⟩ := hv_bd h0 h1 hb
  obtain ⟨w1, w2⟩ := hv_bd k0 k1 hb
  have mono : ∀ {S c d : ℝ}, 0 ≤ S → 0 ≤ c → c ≤ d → S * c^r ≤ S * d^r :=
    fun hS hc hcd => mul_le_mul_of_nonneg_left (rpow_le_rpow hc hcd hr.le) hS
  have s1 := swap hP (x := A * (1+h*a)^r) (x' := A * (1-h*b)^r) (y := B * (1+k*b)^r) (y' := B * (1-k*a)^r)
    (mul_nonneg hA (rpow_nonneg z2 _)) (mul_nonneg hB (rpow_nonneg y2 _))
    (mono hA z2 (by nlinarith)) (mono hB y2 (by nlinarith))
  have s2 := swap hP (x := A * (1+h*b)^r) (x' := A * (1-h*a)^r) (y := B * (1+k*a)^r) (y' := B * (1-k*b)^r)
    (mul_nonneg hA (rpow_nonneg x2 _)) (mul_nonneg hB (rpow_nonneg w2 _))
    (mono hA x2 (by nlinarith)) (mono hB w2 (by nlinarith))
  have t1 := half_turn hε hs hP hQ hA hB h0 h1 k0 k1 ha
  have t2 := half_turn hε hs hP hQ hA hB h0 h1 k0 k1 hb
  unfold W
  simp only [mul_neg, ← sub_eq_add_neg]
  linarith

/-- Lemma B -/
lemma W_four {ε r s A B h k a b : ℝ} (hε : ε = 1 ∨ ε = -1) (hr : 0 < r) (hs : 0 < s) (hP : P ε s)
    (hQ : P (-ε) r) (hA : 0 ≤ A) (hB : 0 ≤ B) (h0 : 0 ≤ h) (h1 : h ≤ 1) (k0 : 0 ≤ k) (k1 : k ≤ 1)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    ε * (W r s A B h k a b + W r s A B h k (-a) (-b) + W r s A B h k b a + W r s A B h k (-b) (-a))
      ≤ ε * (2 * ((A+B)/2 * Gu r a)^s + 2 * ((A+B)/2 * Gu r b)^s) := by
  have en : ∀ v, Gu r (-v) = Gu r v := by intro v; unfold Gu; rw [sub_neg_eq_add, ← sub_eq_add_neg, add_comm]
  have ha' : |(-a)| ≤ 1 := by rwa [abs_neg]
  have hb' : |(-b)| ≤ 1 := by rwa [abs_neg]
  rcases le_total (-a) b with j | j
  · exact W_four_aux hε hr hs hP hQ hA hB h0 h1 k0 k1 ha hb j
  · have := W_four_aux hε hr hs hP hQ hA hB h0 h1 k0 k1 hb' ha' (by linarith)
    simp only [neg_neg, en] at this
    linarith

/-! ## Periodic integrals -/
lemma int_shift (f : ℝ → ℝ) (hf : Function.Periodic f (2*π)) (c : ℝ) :
    ∫ t in (0:ℝ)..(2*π), f (t + c) = ∫ t in (0:ℝ)..(2*π), f t := by
  rw [intervalIntegral.integral_comp_add_right]
  have := hf.intervalIntegral_add_eq c 0
  simpa [add_comm] using this

lemma int_refl (f : ℝ → ℝ) (hf : Function.Periodic f (2*π)) (c : ℝ) :
    ∫ t in (0:ℝ)..(2*π), f (c - t) = ∫ t in (0:ℝ)..(2*π), f t := by
  rw [intervalIntegral.integral_comp_sub_left]
  have := hf.intervalIntegral_add_eq (c - 2*π) 0
  simpa using this

lemma ii {f : ℝ → ℝ} (h : Continuous f) : IntervalIntegrable f volume 0 (2*π) := h.intervalIntegrable _ _

lemma per_cos (c : ℝ) : Function.Periodic (fun t => cos (t - c)) (2*π) := by
  intro t
  show cos (t + 2*π - c) = cos (t - c)
  rw [show t + 2*π - c = (t - c) + 2*π by ring, cos_add_two_pi]

lemma W_cont {r s A B h k : ℝ} (hr : 0 < r) (hs : 0 < s) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => W r s A B h k (f t) (g t) := by
  unfold W
  refine Continuous.rpow_const ?_ (fun _ => Or.inr hs.le)
  exact ((Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hr.le)).const_mul _).add
    ((Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hr.le)).const_mul _)

lemma Gu_cont {r s K : ℝ} (hr : 0 < r) (hs : 0 < s) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun t => (K * Gu r (f t))^s := by
  unfold Gu
  refine Continuous.rpow_const ?_ (fun _ => Or.inr hs.le)
  exact ((Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hr.le)).add
    (Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hr.le))).const_mul _

lemma sgn_mono {ε : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (h : ∀ t, ε * f t ≤ ε * g t) :
    ε * ∫ t in (0:ℝ)..(2*π), f t ≤ ε * ∫ t in (0:ℝ)..(2*π), g t := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on (by positivity) (ii (by fun_prop)) (ii (by fun_prop)) (fun t _ => h t)

/-- the integral of `G(cos t)^s` -/
noncomputable def IG (r s : ℝ) : ℝ := ∫ t in (0:ℝ)..(2*π), (Gu r (cos t))^s

lemma W_int {ε r s A B h k : ℝ} (hε : ε = 1 ∨ ε = -1) (hr : 0 < r) (hs : 0 < s) (hP : P ε s)
    (hQ : P (-ε) r) (hA : 0 ≤ A) (hB : 0 ≤ B) (h0 : 0 ≤ h) (h1 : h ≤ 1) (k0 : 0 ≤ k) (k1 : k ≤ 1) (c d : ℝ) :
    ε * ∫ t in (0:ℝ)..(2*π), W r s A B h k (cos (t - c)) (cos (t - d))
      ≤ ε * (((A+B)/2)^s * IG r s) := by
  set F : ℝ → ℝ := fun t => W r s A B h k (cos (t - c)) (cos (t - d)) with hF
  have perF : Function.Periodic F (2*π) := by
    intro t; simp only [hF]
    have h1 := per_cos c t; have h2 := per_cos d t; simp only at h1 h2; rw [h1, h2]
  have cF : Continuous F := W_cont hr hs (by fun_prop) (by fun_prop)
  set H : ℝ → ℝ := fun t => ((A+B)/2 * Gu r (cos t))^s with hH
  have perH : Function.Periodic H (2*π) := by intro t; simp only [hH]; rw [cos_add_two_pi]
  have cH : Continuous H := Gu_cont hr hs continuous_cos
  have valH : ∫ t in (0:ℝ)..(2*π), H t = ((A+B)/2)^s * IG r s := by
    unfold IG
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only [hH]
    exact mul_rpow (by positivity) (Gu_nonneg (neg_one_le_cos t) (cos_le_one t))
  have i1 : ∫ t in (0:ℝ)..(2*π), F (t + π) = ∫ t in (0:ℝ)..(2*π), F t := int_shift F perF π
  have i2 : ∫ t in (0:ℝ)..(2*π), F ((c+d) - t) = ∫ t in (0:ℝ)..(2*π), F t := int_refl F perF _
  have i3 : ∫ t in (0:ℝ)..(2*π), F ((c+d+π) - t) = ∫ t in (0:ℝ)..(2*π), F t := int_refl F perF _
  have j1 : ∫ t in (0:ℝ)..(2*π), H (t + (-c)) = ∫ t in (0:ℝ)..(2*π), H t := int_shift H perH _
  have j2 : ∫ t in (0:ℝ)..(2*π), H (t + (-d)) = ∫ t in (0:ℝ)..(2*π), H t := int_shift H perH _
  have pt : ∀ t, ε * (F t + F (t+π) + F ((c+d) - t) + F ((c+d+π) - t))
      ≤ ε * (2 * H (t + (-c)) + 2 * H (t + (-d))) := by
    intro t
    have := W_four hε hr hs hP hQ hA hB h0 h1 k0 k1 (abs_cos_le_one (t - c)) (abs_cos_le_one (t - d))
    simp only [hF, hH]
    rw [show t + π - c = (t - c) + π by ring, show t + π - d = (t - d) + π by ring,
      cos_add_pi, cos_add_pi, show c + d - t - c = -(t - d) by ring,
      show c + d - t - d = -(t - c) by ring, cos_neg, cos_neg,
      show c + d + π - t - c = π - (t - d) by ring, show c + d + π - t - d = π - (t - c) by ring,
      cos_pi_sub, cos_pi_sub]
    simpa [sub_eq_add_neg] using this
  have mono := sgn_mono (ε := ε) (f := fun t => F t + F (t+π) + F ((c+d) - t) + F ((c+d+π) - t))
    (g := fun t => 2 * H (t + (-c)) + 2 * H (t + (-d))) (by fun_prop) (by fun_prop) pt
  rw [intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),
    intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),
    intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),
    intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, i1, i2, i3, j1, j2, valH] at mono
  linarith

/-! ## The other half: one wave at a time -/
/-- the integral of `(1 + cos t)^m` -/
noncomputable def IK (m : ℝ) : ℝ := ∫ t in (0:ℝ)..(2*π), (1 + cos t)^m

lemma pow_cont {m h : ℝ} (hm : 0 < m) {f : ℝ → ℝ} (hf : Continuous f) : Continuous fun t => (1 + h * f t)^m :=
  Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hm.le)

lemma wave_int {ε m h : ℝ} (hm : 0 < m) (hQ : P (-ε) m) (h0 : 0 ≤ h) (h1 : h ≤ 1) (c : ℝ) :
    ε * ∫ t in (0:ℝ)..(2*π), (1 + h * cos (t - c))^m ≤ ε * IK m := by
  have key : ∀ g : ℝ, ∫ t in (0:ℝ)..(2*π), Gu m (g * cos t) = 2 * ∫ t in (0:ℝ)..(2*π), (1 + g * cos t)^m := by
    intro g
    set F : ℝ → ℝ := fun t => (1 + g * cos t)^m with hF
    have cF : Continuous F := pow_cont hm continuous_cos
    have pF : Function.Periodic F (2*π) := by intro t; simp only [hF]; rw [cos_add_two_pi]
    have e : ∀ t, Gu m (g * cos t) = F t + F (t + π) := by
      intro t; simp only [hF]; unfold Gu; rw [cos_add_pi, mul_neg, ← sub_eq_add_neg]
    simp only [e]
    rw [intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)), int_shift F pF π]
    ring
  have sh : ∫ t in (0:ℝ)..(2*π), (1 + h * cos (t - c))^m = ∫ t in (0:ℝ)..(2*π), (1 + h * cos t)^m := by
    have := int_shift (fun t => (1 + h * cos t)^m) (by intro t; simp only; rw [cos_add_two_pi]) (-c)
    simpa only [sub_eq_add_neg] using this
  have cG : ∀ g : ℝ, Continuous fun t => Gu m (g * cos t) := by
    intro g
    exact (Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hm.le)).add
      (Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hm.le))
  have mono := sgn_mono (ε := ε) (cG h) (cG 1) (fun t => by
    rw [one_mul]; exact Gu_mono hQ h0 h1 (neg_one_le_cos t) (cos_le_one t))
  rw [key h, key 1] at mono
  rw [sh]; unfold IK
  simp only [one_mul] at mono
  linarith

lemma W_int_k {ε r s A B h k : ℝ} (hr : 0 < r) (hs : 0 < s) (hP : P (-ε) s)
    (hQ : P (-ε) (r*s)) (hA : 0 ≤ A) (hB : 0 ≤ B) (h0 : 0 ≤ h) (h1 : h ≤ 1) (k0 : 0 ≤ k) (k1 : k ≤ 1) (c d : ℝ) :
    ε * ∫ t in (0:ℝ)..(2*π), W r s A B h k (cos (t - c)) (cos (t - d))
      ≤ ε * ((A+B)^s * IK (r*s)) := by
  have hm : 0 < r*s := mul_pos hr hs
  rcases eq_or_lt_of_le (add_nonneg hA hB) with e | e
  · have a0 : A = 0 := by linarith
    have b0 : B = 0 := by linarith
    subst a0; subst b0
    simp [W, zero_rpow hs.ne']
  set l := A/(A+B) with hl
  have l0 : 0 ≤ l := by positivity
  have l1 : l ≤ 1 := by rw [hl, div_le_one e]; linarith
  have eA : A = (A+B)*l := by rw [hl]; field_simp
  have eB : B = (A+B)*(1-l) := by rw [hl]; field_simp; ring
  set f : ℝ → ℝ := fun t => (1 + h * cos (t - c))^(r*s) with hf
  set g : ℝ → ℝ := fun t => (1 + k * cos (t - d))^(r*s) with hg
  have cf : Continuous f := pow_cont hm (by fun_prop)
  have cg : Continuous g := pow_cont hm (by fun_prop)
  have pt : ∀ t, ε * W r s A B h k (cos (t-c)) (cos (t-d)) ≤ ε * ((A+B)^s * (l * f t + (1-l) * g t)) := by
    intro t
    have x := (hv_bd h0 h1 (abs_cos_le_one (t-c))).1
    have y := (hv_bd k0 k1 (abs_cos_le_one (t-d))).1
    have px := rpow_nonneg x r
    have py := rpow_nonneg y r
    have j := hP _ _ l px py l0 l1
    rw [← rpow_mul x, ← rpow_mul y] at j
    have w : W r s A B h k (cos (t-c)) (cos (t-d)) =
        (A+B)^s * (l * (1 + h * cos (t-c))^r + (1-l) * (1 + k * cos (t-d))^r)^s := by
      unfold W
      rw [← mul_rpow e.le (add_nonneg (mul_nonneg l0 px) (mul_nonneg (by linarith) py))]
      congr 1
      linear_combination (1 + h * cos (t-c))^r * eA + (1 + k * cos (t-d))^r * eB
    rw [w]
    have := mul_le_mul_of_nonneg_left j (rpow_nonneg e.le s)
    simp only [hf, hg]
    linarith
  have mono := sgn_mono (ε := ε) (W_cont hr hs (by fun_prop) (by fun_prop)) (by fun_prop) pt
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at mono
  have w1 := mul_le_mul_of_nonneg_left (wave_int hm hQ h0 h1 c) (mul_nonneg (rpow_nonneg e.le s) l0)
  have w2 := mul_le_mul_of_nonneg_left (wave_int hm hQ k0 k1 d)
    (mul_nonneg (rpow_nonneg e.le s) (by linarith : 0 ≤ 1-l))
  have fin : ε * ((A+B)^s * IK (r*s)) = (A+B)^s * l * (ε * IK (r*s)) + (A+B)^s * (1-l) * (ε * IK (r*s)) := by ring
  rw [fin]
  refine mono.trans ?_
  calc _ = (A+B)^s * l * (ε * ∫ t in (0:ℝ)..(2*π), f t) + (A+B)^s * (1-l) * (ε * ∫ t in (0:ℝ)..(2*π), g t) := by ring
    _ ≤ _ := add_le_add w1 w2

/-! ## The norm of `ℓ_r²` on nonnegative pairs -/
noncomputable def N (r a b : ℝ) : ℝ := (a^r + b^r)^(1/r)

lemma N_nonneg {r a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ N r a b := by unfold N; positivity

lemma N_smul {r t a b : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    N r (t*a) (t*b) = t * N r a b := by
  unfold N
  rw [mul_rpow ht ha, mul_rpow ht hb, ← mul_add, mul_rpow (by positivity) (by positivity),
    ← rpow_mul ht, mul_one_div_cancel hr.ne', rpow_one]

lemma N_add_le {r a b c d : ℝ} (hr : 1 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    N r (a+c) (b+d) ≤ N r a b + N r c d := by
  have := Real.Lp_add_le (Finset.univ : Finset (Fin 2)) ![a,b] ![c,d] hr
  simpa [N, Fin.sum_univ_two, abs_of_nonneg, ha, hb, hc, hd, add_nonneg ha hc, add_nonneg hb hd] using this

/-- reverse Minkowski inequality in the plane -/
lemma N_add_ge {r a b c d : ℝ} (hr0 : 0 < r) (hr : r ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) : N r a b + N r c d ≤ N r (a+c) (b+d) := by
  have mono : ∀ {a b a' b' : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ a' → b ≤ b' → N r a b ≤ N r a' b' := by
    intro a b a' b' h1 h2 h3 h4
    unfold N
    exact rpow_le_rpow (by positivity) (add_le_add (rpow_le_rpow h1 h3 hr0.le) (rpow_le_rpow h2 h4 hr0.le))
      (by positivity)
  have npow : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → (N r a b)^r = a^r + b^r := by
    intro a b h1 h2
    unfold N; rw [← rpow_mul (by positivity), one_div_mul_cancel hr0.ne', rpow_one]
  rcases eq_or_lt_of_le (N_nonneg (r := r) ha hb) with h | h
  · rw [← h, zero_add]; exact mono hc hd (by linarith) (by linarith)
  rcases eq_or_lt_of_le (N_nonneg (r := r) hc hd) with h' | h'
  · rw [← h', add_zero]; exact mono ha hb (by linarith) (by linarith)
  set s := N r a b with hs
  set t := N r c d with ht
  have hst : 0 < s + t := by linarith
  have conc : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v →
      s/(s+t) * (u/s)^r + t/(s+t) * (v/t)^r ≤ ((u+v)/(s+t))^r := by
    intro u v hu hv
    have := (conc_rpow hr0 hr).2 (Set.mem_Ici.2 (by positivity : 0 ≤ u/s))
      (Set.mem_Ici.2 (by positivity : 0 ≤ v/t)) (by positivity : 0 ≤ s/(s+t)) (by positivity : 0 ≤ t/(s+t))
      (by field_simp)
    simp only [smul_eq_mul] at this
    refine this.trans (le_of_eq ?_)
    congr 1; field_simp
  have k1 := conc ha hc
  have k2 := conc hb hd
  have q1 : (a/s)^r + (b/s)^r = 1 := by
    rw [div_rpow ha h.le, div_rpow hb h.le, ← add_div, ← npow ha hb, ← hs, div_self (by positivity)]
  have q2 : (c/t)^r + (d/t)^r = 1 := by
    rw [div_rpow hc h'.le, div_rpow hd h'.le, ← add_div, ← npow hc hd, ← ht, div_self (by positivity)]
  have q3 : 1 ≤ ((a+c)/(s+t))^r + ((b+d)/(s+t))^r := by
    have : s/(s+t) * ((a/s)^r + (b/s)^r) + t/(s+t) * ((c/t)^r + (d/t)^r) = 1 := by
      rw [q1, q2]; field_simp
    nlinarith
  have q4 : 1 ≤ N r ((a+c)/(s+t)) ((b+d)/(s+t)) := by
    unfold N; exact one_le_rpow q3 (by positivity)
  have q5 := N_smul hr0 hst.le (by positivity : 0 ≤ (a+c)/(s+t)) (by positivity : 0 ≤ (b+d)/(s+t))
  rw [mul_div_cancel₀ _ hst.ne', mul_div_cancel₀ _ hst.ne'] at q5
  rw [q5]; nlinarith

/-! ## Complex coordinates -/
lemma coord (z w : ℂ) : ∃ c : ℝ, ∀ t : ℝ,
    ‖z + Complex.exp (t * Complex.I) * w‖^2 = ‖z‖^2 + ‖w‖^2 + 2*‖z‖*‖w‖*cos (t - c) := by
  refine ⟨-Complex.arg ((starRingEnd ℂ) z * w), fun t => ?_⟩
  have h1 : (z * (starRingEnd ℂ) (Complex.exp (t * Complex.I) * w)).re
      = ‖z‖*‖w‖*cos (t + Complex.arg ((starRingEnd ℂ) z * w)) := by
    have e : z * (starRingEnd ℂ) (Complex.exp (t * Complex.I) * w)
        = (starRingEnd ℂ) (Complex.exp (t * Complex.I) * ((starRingEnd ℂ) z * w)) := by
      simp only [map_mul, Complex.conj_conj]; ring
    rw [e, Complex.conj_re]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I ((starRingEnd ℂ) z * w)]
    rw [show Complex.exp (t * Complex.I) * (↑‖(starRingEnd ℂ) z * w‖ *
        Complex.exp (↑(Complex.arg ((starRingEnd ℂ) z * w)) * Complex.I))
        = ↑‖(starRingEnd ℂ) z * w‖ *
        Complex.exp (((t + Complex.arg ((starRingEnd ℂ) z * w) : ℝ) : ℂ) * Complex.I) by
      push_cast; rw [add_mul, Complex.exp_add]; ring]
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, norm_mul, Complex.norm_conj]
  have h2 : ‖Complex.exp (t * Complex.I) * w‖ = ‖w‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [Complex.sq_norm, Complex.normSq_add, ← Complex.sq_norm, ← Complex.sq_norm, h2, h1, sub_neg_eq_add]
  ring

lemma coord_unit (z w : ℂ) : ∃ c h : ℝ, 0 ≤ h ∧ h ≤ 1 ∧ ∀ t : ℝ,
    ‖z + Complex.exp (t * Complex.I) * w‖^2 = (‖z‖^2 + ‖w‖^2) * (1 + h * cos (t - c)) := by
  obtain ⟨c, hc⟩ := coord z w
  have nz := norm_nonneg z
  have nw := norm_nonneg w
  rcases eq_or_lt_of_le (by positivity : 0 ≤ ‖z‖^2 + ‖w‖^2) with e | e
  · have hz : ‖z‖ = 0 := by nlinarith [sq_nonneg ‖z‖, sq_nonneg ‖w‖]
    refine ⟨c, 0, le_rfl, zero_le_one, fun t => ?_⟩
    rw [hc t, hz]; ring
  · refine ⟨c, 2*‖z‖*‖w‖/(‖z‖^2+‖w‖^2), by positivity, ?_, fun t => ?_⟩
    · rw [div_le_one e]; nlinarith [sq_nonneg (‖z‖-‖w‖)]
    · rw [hc t]; field_simp

open scoped ENNReal

lemma pow_half {a P : ℝ} (ha : 0 ≤ a) : a^P = (a^2)^(P/2) := by
  rw [← rpow_natCast, ← rpow_mul ha]; congr 1; push_cast; ring

lemma norm_rpow (p : ℝ≥0∞) (hp : 0 < p.toReal) (q : ℝ) (x : PiLp p (fun _ : Fin 2 => ℂ)) :
    ‖x‖^q = ((‖x 0‖^2)^(p.toReal/2) + (‖x 1‖^2)^(p.toReal/2))^(q/p.toReal) := by
  rw [PiLp.norm_eq_sum hp, Fin.sum_univ_two, ← rpow_mul (by positivity), pow_half (norm_nonneg (x 0)),
    pow_half (norm_nonneg (x 1))]
  congr 1; ring

lemma nsq (p : ℝ≥0∞) (hp : 0 < p.toReal) (x : PiLp p (fun _ : Fin 2 => ℂ)) :
    ‖x‖^2 = N (p.toReal/2) (‖x 0‖^2) (‖x 1‖^2) := by
  rw [← rpow_natCast, norm_rpow p hp]
  unfold N
  congr 1; push_cast; field_simp

lemma add_smul_at (p : ℝ≥0∞) [Fact (1 ≤ p)] (x y : PiLp p (fun _ : Fin 2 => ℂ)) (z : ℂ) (i : Fin 2) :
    (x + z • y) i = x i + z * y i := by simp

/-- the norm of `x + e^{it} y` as two waves -/
lemma waves (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 0 < p.toReal) (q : ℝ) (x y : PiLp p (fun _ : Fin 2 => ℂ)) :
    ∃ c d h k : ℝ, 0 ≤ h ∧ h ≤ 1 ∧ 0 ≤ k ∧ k ≤ 1 ∧ ∀ t : ℝ, ‖x + Complex.exp (t * Complex.I) • y‖^q
      = W (p.toReal/2) (q/p.toReal) ((‖x 0‖^2+‖y 0‖^2)^(p.toReal/2)) ((‖x 1‖^2+‖y 1‖^2)^(p.toReal/2)) h k
        (cos (t-c)) (cos (t-d)) := by
  obtain ⟨c, h, h0, h1, hc⟩ := coord_unit (x 0) (y 0)
  obtain ⟨d, k, k0, k1, hd⟩ := coord_unit (x 1) (y 1)
  refine ⟨c, d, h, k, h0, h1, k0, k1, fun t => ?_⟩
  rw [norm_rpow p hp]
  rw [add_smul_at, add_smul_at, hc, hd, mul_rpow (by positivity) (hv_bd h0 h1 (abs_cos_le_one _)).1,
    mul_rpow (by positivity) (hv_bd k0 k1 (abs_cos_le_one _)).1]
  rfl

/-! ## The quotients -/
/-- mean of `‖x + e^{it} y‖^q` over a full turn -/
noncomputable def circ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (q : ℝ) (x y : X) : ℝ :=
  (∫ t in (0:ℝ)..(2*π), ‖x + Complex.exp (t * Complex.I) • y‖^q) / (2*π)

/-- the set of quotients `V_q(x,y)`, `(x,y) ≠ (0,0)` -/
def vals (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (q : ℝ) : Set ℝ :=
  {v | ∃ x y : X, (x, y) ≠ 0 ∧ v = circ q x y / (‖x‖^2 + ‖y‖^2)^(q/2)}

/-- the value of the pair `(1,1), (1,-1)` -/
noncomputable def H (p q : ℝ) : ℝ :=
  2^(-(q/p)) * ((∫ t in (0:ℝ)..(2*π), ((1 + cos t)^(p/2) + (1 - cos t)^(p/2))^(q/p)) / (2*π))

/-- the value of the pair `(1,0), (1,0)` -/
noncomputable def K (q : ℝ) : ℝ := (∫ t in (0:ℝ)..(2*π), (1 + cos t)^(q/2)) / (2*π)

lemma denom_pos {X : Type*} [NormedAddCommGroup X] {x y : X} (h : (x,y) ≠ 0) : 0 < ‖x‖^2+‖y‖^2 := by
  by_cases hx : x = 0
  · have hy : y ≠ 0 := by rintro rfl; exact h (by simp [hx])
    have := norm_pos_iff.2 hy; positivity
  · have := norm_pos_iff.2 hx; positivity

/-- from a bound for the integral to a bound for the quotient -/
lemma finish (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 0 < p.toReal) {ε q M : ℝ} (hε : ε = 1 ∨ ε = -1) (hq : 0 < q) (hM : 0 ≤ M)
    {x y : PiLp p (fun _ : Fin 2 => ℂ)} (hne : (x,y) ≠ 0)
    (hN : ε * N (p.toReal/2) (‖x 0‖^2+‖y 0‖^2) (‖x 1‖^2+‖y 1‖^2) ≤ ε * (‖x‖^2+‖y‖^2))
    (hI : ε * ∫ t in (0:ℝ)..(2*π), ‖x + Complex.exp (t * Complex.I) • y‖^q ≤
      ε * (((‖x 0‖^2+‖y 0‖^2)^(p.toReal/2) + (‖x 1‖^2+‖y 1‖^2)^(p.toReal/2))^(q/p.toReal) * M)) :
    ε * (circ q x y / (‖x‖^2 + ‖y‖^2)^(q/2)) ≤ ε * (M / (2*π)) := by
  have D := rpow_pos_of_pos (denom_pos hne) (q/2)
  have e : ((‖x 0‖^2+‖y 0‖^2)^(p.toReal/2) + (‖x 1‖^2+‖y 1‖^2)^(p.toReal/2))^(q/p.toReal)
      = (N (p.toReal/2) (‖x 0‖^2+‖y 0‖^2) (‖x 1‖^2+‖y 1‖^2))^(q/2) := by
    unfold N; rw [← rpow_mul (by positivity)]; congr 1; field_simp
  rw [e] at hI
  have m := sgn_rpow hε (by positivity : 0 ≤ q/2) (N_nonneg (by positivity) (by positivity)) (denom_pos hne).le hN
  have m2 := mul_le_mul_of_nonneg_right m hM
  have tot : ε * (∫ t in (0:ℝ)..(2*π), ‖x + Complex.exp (t * Complex.I) • y‖^q)
      ≤ ε * M * (‖x‖^2+‖y‖^2)^(q/2) := by linarith
  have two : 0 < 2*π := by positivity
  unfold circ
  rw [show ε * ((∫ t in (0:ℝ)..(2*π), ‖x + Complex.exp (t * Complex.I) • y‖^q) / (2*π) / (‖x‖^2+‖y‖^2)^(q/2))
      = (ε * ∫ t in (0:ℝ)..(2*π), ‖x + Complex.exp (t * Complex.I) • y‖^q) / (2*π) / (‖x‖^2+‖y‖^2)^(q/2) by ring,
    div_le_iff₀ D, div_le_iff₀ two]
  refine tot.trans (le_of_eq ?_)
  field_simp

lemma IG_nonneg (r s : ℝ) : 0 ≤ IG r s :=
  intervalIntegral.integral_nonneg (by positivity)
    (fun t _ => rpow_nonneg (Gu_nonneg (neg_one_le_cos t) (cos_le_one t)) _)

lemma IK_nonneg (m : ℝ) : 0 ≤ IK m :=
  intervalIntegral.integral_nonneg (by positivity) (fun t _ => rpow_nonneg (by linarith [neg_one_le_cos t]) _)

lemma H_eq (p q : ℝ) : H p q = (2^(-(q/p)) * IG (p/2) (q/p)) / (2*π) := by unfold H IG Gu; ring

lemma K_eq (q : ℝ) : K q = IK (q/2) / (2*π) := rfl

lemma bound_H (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 0 < p.toReal) {ε q : ℝ} (hε : ε = 1 ∨ ε = -1) (hq : 0 < q)
    (hP : P ε (q/p.toReal)) (hQ : P (-ε) (p.toReal/2)) {x y : PiLp p (fun _ : Fin 2 => ℂ)} (hne : (x,y) ≠ 0)
    (hN : ε * N (p.toReal/2) (‖x 0‖^2+‖y 0‖^2) (‖x 1‖^2+‖y 1‖^2) ≤ ε * (‖x‖^2+‖y‖^2)) :
    ε * (circ q x y / (‖x‖^2 + ‖y‖^2)^(q/2)) ≤ ε * H p.toReal q := by
  obtain ⟨c, d, h, k, h0, h1, k0, k1, e⟩ := waves p hp q x y
  have hs : 0 < q/p.toReal := by positivity
  rw [H_eq]
  refine finish p hp hε hq (mul_nonneg (by positivity) (IG_nonneg _ _)) hne hN ?_
  simp only [e]
  have := W_int hε (by positivity : 0 < p.toReal/2) hs hP hQ
    (by positivity : 0 ≤ (‖x 0‖^2+‖y 0‖^2)^(p.toReal/2)) (by positivity : 0 ≤ (‖x 1‖^2+‖y 1‖^2)^(p.toReal/2))
    h0 h1 k0 k1 c d
  refine this.trans (le_of_eq ?_)
  rw [div_rpow (by positivity) (by norm_num), rpow_neg (by norm_num)]
  ring

lemma bound_K (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 0 < p.toReal) {ε q : ℝ} (hε : ε = 1 ∨ ε = -1) (hq : 0 < q)
    (hP : P (-ε) (q/p.toReal)) (hQ : P (-ε) (q/2)) {x y : PiLp p (fun _ : Fin 2 => ℂ)} (hne : (x,y) ≠ 0)
    (hN : ε * N (p.toReal/2) (‖x 0‖^2+‖y 0‖^2) (‖x 1‖^2+‖y 1‖^2) ≤ ε * (‖x‖^2+‖y‖^2)) :
    ε * (circ q x y / (‖x‖^2 + ‖y‖^2)^(q/2)) ≤ ε * K q := by
  obtain ⟨c, d, h, k, h0, h1, k0, k1, e⟩ := waves p hp q x y
  have hs : 0 < q/p.toReal := by positivity
  have em : p.toReal/2 * (q/p.toReal) = q/2 := by field_simp
  rw [K_eq]
  refine finish p hp hε hq (IK_nonneg _) hne hN ?_
  simp only [e]
  have := W_int_k (ε := ε) (by positivity : 0 < p.toReal/2) hs hP (by rwa [em])
    (by positivity : 0 ≤ (‖x 0‖^2+‖y 0‖^2)^(p.toReal/2)) (by positivity : 0 ≤ (‖x 1‖^2+‖y 1‖^2)^(p.toReal/2))
    h0 h1 k0 k1 c d
  rwa [em] at this

/-! ## The two extremal pairs -/
lemma norm_plus (t : ℝ) : ‖(1:ℂ) + Complex.exp (t * Complex.I)‖^2 = 2*(1+cos t) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  nlinarith [sin_sq_add_cos_sq t]

lemma norm_minus (t : ℝ) : ‖(1:ℂ) + -Complex.exp (t * Complex.I)‖^2 = 2*(1 - cos t) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  nlinarith [sin_sq_add_cos_sq t]

lemma mem_H (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 0 < p.toReal) {q : ℝ} (hq : 0 < q) :
    H p.toReal q ∈ vals (PiLp p (fun _ : Fin 2 => ℂ)) q := by
  have hr : 0 < p.toReal/2 := by positivity
  have em : p.toReal/2 * (q/p.toReal) = q/2 := by field_simp
  have hne : ((WithLp.toLp p ![1,1] : PiLp p (fun _ : Fin 2 => ℂ)), (WithLp.toLp p ![1,-1] : PiLp p (fun _ : Fin 2 => ℂ))) ≠ 0 := by
    intro h
    have := congrArg (fun z => z.1 0) h
    simp at this
  refine ⟨_, _, hne, ?_⟩
  have n1 : ‖(WithLp.toLp p ![1,1] : PiLp p (fun _ : Fin 2 => ℂ))‖^2 = 2^(1/(p.toReal/2)) := by
    rw [nsq p hp]; norm_num [N]
  have n2 : ‖(WithLp.toLp p ![1,-1] : PiLp p (fun _ : Fin 2 => ℂ))‖^2 = 2^(1/(p.toReal/2)) := by
    rw [nsq p hp]; norm_num [N]
  have e : ∀ t : ℝ, ‖(WithLp.toLp p ![1,1] : PiLp p (fun _ : Fin 2 => ℂ))
      + Complex.exp (t * Complex.I) • (WithLp.toLp p ![1,-1])‖^q = 2^(q/2) * (Gu (p.toReal/2) (cos t))^(q/p.toReal) := by
    intro t
    have c1 : 0 ≤ 1 + cos t := by linarith [neg_one_le_cos t]
    have c2 : 0 ≤ 1 - cos t := by linarith [cos_le_one t]
    have g := Gu_nonneg (r := p.toReal/2) (neg_one_le_cos t) (cos_le_one t)
    have a0 : (WithLp.toLp p ![1,1] : PiLp p (fun _ : Fin 2 => ℂ)) 0
      + Complex.exp (t * Complex.I) * (WithLp.toLp p ![1,-1] : PiLp p (fun _ : Fin 2 => ℂ)) 0
      = 1 + Complex.exp (t * Complex.I) := by simp
    have a1 : (WithLp.toLp p ![1,1] : PiLp p (fun _ : Fin 2 => ℂ)) 1
      + Complex.exp (t * Complex.I) * (WithLp.toLp p ![1,-1] : PiLp p (fun _ : Fin 2 => ℂ)) 1
      = 1 + -Complex.exp (t * Complex.I) := by simp
    rw [norm_rpow p hp, add_smul_at, add_smul_at, a0, a1, norm_plus, norm_minus, mul_rpow (by norm_num) c1, mul_rpow (by norm_num) c2,
      ← mul_add]
    change (2^(p.toReal/2) * Gu (p.toReal/2) (cos t))^(q/p.toReal) = _
    rw [mul_rpow (by positivity) g, ← rpow_mul (by norm_num), em]
  unfold circ
  simp only [e]
  rw [intervalIntegral.integral_const_mul, n1, n2, H_eq, ← two_mul, mul_rpow (by norm_num) (by positivity),
    ← rpow_mul (by norm_num), show 1/(p.toReal/2) * (q/2) = q/p.toReal by field_simp, rpow_neg (by norm_num)]
  change _ = 2^(q/2) * IG (p.toReal/2) (q/p.toReal) / (2*π) / _
  field_simp

lemma mem_K (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 0 < p.toReal) {q : ℝ} (hq : 0 < q) :
    K q ∈ vals (PiLp p (fun _ : Fin 2 => ℂ)) q := by
  have hr : 0 < p.toReal/2 := by positivity
  have em : p.toReal/2 * (q/p.toReal) = q/2 := by field_simp
  have hne : ((WithLp.toLp p ![1,0] : PiLp p (fun _ : Fin 2 => ℂ)), (WithLp.toLp p ![1,0] : PiLp p (fun _ : Fin 2 => ℂ))) ≠ 0 := by
    intro h
    have := congrArg (fun z => z.1 0) h
    simp at this
  refine ⟨_, _, hne, ?_⟩
  have n1 : ‖(WithLp.toLp p ![1,0] : PiLp p (fun _ : Fin 2 => ℂ))‖^2 = 1 := by
    rw [nsq p hp]; simp [N, zero_rpow hr.ne']
  have e : ∀ t : ℝ, ‖(WithLp.toLp p ![1,0] : PiLp p (fun _ : Fin 2 => ℂ))
      + Complex.exp (t * Complex.I) • (WithLp.toLp p ![1,0])‖^q = 2^(q/2) * (1 + cos t)^(q/2) := by
    intro t
    have c1 : 0 ≤ 1 + cos t := by linarith [neg_one_le_cos t]
    have a0 : (WithLp.toLp p ![1,0] : PiLp p (fun _ : Fin 2 => ℂ)) 0
      + Complex.exp (t * Complex.I) * (WithLp.toLp p ![1,0] : PiLp p (fun _ : Fin 2 => ℂ)) 0
      = 1 + Complex.exp (t * Complex.I) := by simp
    have a1 : (WithLp.toLp p ![1,0] : PiLp p (fun _ : Fin 2 => ℂ)) 1
      + Complex.exp (t * Complex.I) * (WithLp.toLp p ![1,0] : PiLp p (fun _ : Fin 2 => ℂ)) 1 = 0 := by simp
    rw [norm_rpow p hp, add_smul_at, add_smul_at, a0, a1, norm_plus, norm_zero, zero_pow two_ne_zero, zero_rpow hr.ne', add_zero,
      ← rpow_mul (by positivity), em, mul_rpow (by norm_num) c1]
  unfold circ
  simp only [e]
  rw [intervalIntegral.integral_const_mul, n1, one_add_one_eq_two, K_eq]
  change _ = 2^(q/2) * IK (q/2) / (2*π) / _
  field_simp

/-! ## The four theorems -/
lemma toReal_facts_ge (p : ℝ≥0∞) (h2 : 2 ≤ p) (ht : p ≠ ⊤) : 2 ≤ p.toReal := by
  simpa using ENNReal.toReal_mono ht h2

lemma toReal_facts_le (p : ℝ≥0∞) (h1 : 1 ≤ p) (h2 : p ≤ 2) : 0 < p.toReal ∧ p.toReal ≤ 2 :=
  ⟨ENNReal.toReal_pos (by intro h; simp [h] at h1) (ne_top_of_le_ne_top (by norm_num) h2),
    by simpa using ENNReal.toReal_mono (by norm_num) h2⟩

lemma mink_le (p : ℝ≥0∞) (hp : 2 ≤ p.toReal) (x y : PiLp p (fun _ : Fin 2 => ℂ)) :
    1 * N (p.toReal/2) (‖x 0‖^2+‖y 0‖^2) (‖x 1‖^2+‖y 1‖^2) ≤ 1 * (‖x‖^2+‖y‖^2) := by
  have hp0 : 0 < p.toReal := by linarith
  rw [one_mul, one_mul, nsq p hp0, nsq p hp0]
  exact N_add_le (by linarith) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)

lemma mink_ge (p : ℝ≥0∞) (hp0 : 0 < p.toReal) (hp : p.toReal ≤ 2) (x y : PiLp p (fun _ : Fin 2 => ℂ)) :
    (-1) * N (p.toReal/2) (‖x 0‖^2+‖y 0‖^2) (‖x 1‖^2+‖y 1‖^2) ≤ (-1) * (‖x‖^2+‖y‖^2) := by
  rw [nsq p hp0, nsq p hp0]
  have := N_add_ge (r := p.toReal/2) (by linarith) (by linarith) (sq_nonneg ‖x 0‖) (sq_nonneg ‖x 1‖)
    (sq_nonneg ‖y 0‖) (sq_nonneg ‖y 1‖)
  linarith

/-- (a), first half: for `2 ≤ p < ∞` and `0 < q ≤ p` the largest quotient is `H p q`. -/
theorem max_H (p : ℝ≥0∞) [Fact (1 ≤ p)] (h2 : 2 ≤ p) (ht : p ≠ ⊤) {q : ℝ} (hq : 0 < q) (hqp : q ≤ p.toReal) :
    IsGreatest (vals (PiLp p (fun _ : Fin 2 => ℂ)) q) (H p.toReal q) := by
  have hp := toReal_facts_ge p h2 ht
  have hp0 : 0 < p.toReal := by linarith
  refine ⟨mem_H p hp0 hq, ?_⟩
  rintro v ⟨x, y, hne, rfl⟩
  have := bound_H p hp0 (Or.inl rfl) hq (P_one (by positivity) ((div_le_one hp0).2 hqp)) (P_neg (by linarith))
    hne (mink_le p hp x y)
  linarith

/-- (a), second half: for `2 ≤ p < ∞` and `q ≥ p` the largest quotient is `K q`. -/
theorem max_K (p : ℝ≥0∞) [Fact (1 ≤ p)] (h2 : 2 ≤ p) (ht : p ≠ ⊤) {q : ℝ} (hqp : p.toReal ≤ q) :
    IsGreatest (vals (PiLp p (fun _ : Fin 2 => ℂ)) q) (K q) := by
  have hp := toReal_facts_ge p h2 ht
  have hp0 : 0 < p.toReal := by linarith
  have hq : 0 < q := by linarith
  refine ⟨mem_K p hp0 hq, ?_⟩
  rintro v ⟨x, y, hne, rfl⟩
  have := bound_K p hp0 (Or.inl rfl) hq (P_neg ((one_le_div hp0).2 hqp)) (P_neg (by linarith))
    hne (mink_le p hp x y)
  linarith

/-- (b), first half: for `1 ≤ p ≤ 2` and `q ≥ p` the smallest quotient is `H p q`. -/
theorem min_H (p : ℝ≥0∞) [h1 : Fact (1 ≤ p)] (h2 : p ≤ 2) {q : ℝ} (hqp : p.toReal ≤ q) :
    IsLeast (vals (PiLp p (fun _ : Fin 2 => ℂ)) q) (H p.toReal q) := by
  obtain ⟨hp0, hp⟩ := toReal_facts_le p h1.out h2
  have hq : 0 < q := by linarith
  refine ⟨mem_H p hp0 hq, ?_⟩
  rintro v ⟨x, y, hne, rfl⟩
  have := bound_H p hp0 (Or.inr rfl) hq (P_neg ((one_le_div hp0).2 hqp))
    (by rw [neg_neg]; exact P_one (by positivity) (by linarith)) hne (mink_ge p hp0 hp x y)
  linarith

/-- (b), second half: for `1 ≤ p ≤ 2` and `0 < q ≤ p` the smallest quotient is `K q`. -/
theorem min_K (p : ℝ≥0∞) [h1 : Fact (1 ≤ p)] (h2 : p ≤ 2) {q : ℝ} (hq : 0 < q) (hqp : q ≤ p.toReal) :
    IsLeast (vals (PiLp p (fun _ : Fin 2 => ℂ)) q) (K q) := by
  obtain ⟨hp0, hp⟩ := toReal_facts_le p h1.out h2
  refine ⟨mem_K p hp0 hq, ?_⟩
  rintro v ⟨x, y, hne, rfl⟩
  have := bound_K p hp0 (Or.inr rfl) hq (by rw [neg_neg]; exact P_one (by positivity) ((div_le_one hp0).2 hqp))
    (by rw [neg_neg]; exact P_one (by positivity) (by linarith)) hne (mink_ge p hp0 hp x y)
  linarith

end OAMD.CircularMeans
