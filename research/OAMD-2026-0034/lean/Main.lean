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
import Mathlib.Tactic.Choose
/-!
# Circular von Neumann–Jordan constants of the complex plane `ℓ_p²`

Source: H. Li, Y. Zhao, Y. Li, arXiv:2611.29266v1.

* `upper`, `upper_eq`: for `2 ≤ p < ∞` the upper constant of complex `ℓ_p²` is the number `B p` of (7.10).
* `lower`, `lower_eq`: for `1 ≤ p ≤ 2` the lower constant of complex `ℓ_p²` is `B p`.

Throughout `r = p/2`. The convexity or concavity of `t ↦ t^(1/r)` does all the work.
-/

open Real MeasureTheory
namespace OAMD.CircularNJ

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

/-! ## Concavity inequalities for `t ↦ t^s`, `0 < s ≤ 1` -/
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
lemma mid_concave {s x y : ℝ} (hs0 : 0 < s) (hs : s ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^s + y^s ≤ 2 * ((x+y)/2)^s := by
  have h := (conc_rpow hs0 hs).2 (Set.mem_Ici.2 hx) (Set.mem_Ici.2 hy)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at h
  have e : (1/2*x+1/2*y) = (x+y)/2 := by ring
  rw [e] at h; linarith

/-- one exchange: `x' ≤ x`, `y' ≤ y` -/
lemma swap_concave {s x x' y y' : ℝ} (hs0 : 0 < s) (hs : s ≤ 1) (hx' : 0 ≤ x') (hy' : 0 ≤ y')
    (hx : x' ≤ x) (hy : y' ≤ y) :
    (x+y)^s + (x'+y')^s ≤ (x+y')^s + (x'+y)^s := by
  rcases eq_or_lt_of_le (add_le_add hx hy) with h | h
  · have h1 : x' = x := by linarith
    have h2 : y' = y := by linarith
    subst h1; subst h2; rfl
  · set d := x + y - (x' + y') with hd
    have hdp : 0 < d := by linarith
    set l := (x - x')/d with hl
    have hl0 : 0 ≤ l := div_nonneg (by linarith) hdp.le
    have hl1 : 0 ≤ 1 - l := by
      rw [hl, sub_nonneg, div_le_one hdp]; linarith
    have hld : l * d = x - x' := div_mul_cancel₀ _ hdp.ne'
    have hc := conc_rpow hs0 hs
    have m1 : x + y ∈ Set.Ici (0:ℝ) := by simp; linarith
    have m2 : x' + y' ∈ Set.Ici (0:ℝ) := by simp; linarith
    have a1 := hc.2 m1 m2 hl0 hl1 (by ring)
    have a2 := hc.2 m2 m1 hl0 hl1 (by ring)
    simp only [smul_eq_mul] at a1 a2
    have e1 : l * (x+y) + (1-l)*(x'+y') = x + y' := by
      have : l * (x+y) + (1-l)*(x'+y') = l*d + (x'+y') := by rw [hd]; ring
      rw [this, hld]; ring
    have e2 : l * (x'+y') + (1-l)*(x+y) = x' + y := by
      have : l * (x'+y') + (1-l)*(x+y) = (x+y) - l*d := by rw [hd]; ring
      rw [this, hld]; ring
    rw [e1] at a1; rw [e2] at a2
    linarith

/-- `G r a b = ‖(1+a, 1+b)‖_r` -/
noncomputable def G (r a b : ℝ) : ℝ := ((1+a)^r + (1+b)^r)^(1/r)

lemma G_comm (r a b : ℝ) : G r a b = G r b a := by unfold G; rw [add_comm]

/-- The rearrangement step, reduced to `|b| ≤ a`. -/
lemma G_swap_aux {r a b : ℝ} (hr : 1 ≤ r) (ha1 : a ≤ 1) (h1 : b ≤ a) (h2 : -a ≤ b) :
    G r a b + G r (-a) (-b) ≤ G r a (-a) + G r b (-b) := by
  have hr0 : 0 < r := by linarith
  have hs0 : (0:ℝ) < 1/r := by positivity
  have hs : 1/r ≤ 1 := by rw [div_le_one hr0]; exact hr
  have := swap_concave (s := 1/r) (x := (1+a)^r) (x' := (1+ -b)^r) (y := (1+b)^r) (y' := (1+ -a)^r)
    hs0 hs (rpow_nonneg (by linarith) _) (rpow_nonneg (by linarith) _)
    (rpow_le_rpow (by linarith) (by linarith) hr0.le)
    (rpow_le_rpow (by linarith) (by linarith) hr0.le)
  rw [G_comm r (-a) (-b), G_comm r b (-b)]
  exact this

lemma G_swap {r a b : ℝ} (hr : 1 ≤ r) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    G r a b + G r (-a) (-b) ≤ G r a (-a) + G r b (-b) := by
  obtain ⟨ha0, ha1⟩ := abs_le.1 ha
  obtain ⟨hb0, hb1⟩ := abs_le.1 hb
  rcases le_total b a with h | h <;> rcases le_total (-a) b with h' | h'
  · exact G_swap_aux hr ha1 h h'
  · have := G_swap_aux (a := -b) (b := -a) hr (by linarith) (by linarith) (by linarith)
    simp only [neg_neg] at this
    rw [G_comm r (-b) b, G_comm r (-a) a, G_comm r (-b) (-a), G_comm r b a] at this
    linarith
  · have := G_swap_aux (a := b) (b := a) hr hb1 h (by linarith)
    rw [G_comm r b a, G_comm r (-b) (-a)] at this
    linarith
  · have := G_swap_aux (a := -a) (b := -b) hr (by linarith) (by linarith) (by linarith)
    simp only [neg_neg] at this
    rw [G_comm r (-a) a, G_comm r (-b) b] at this
    linarith

/-- weighted version -/
noncomputable def W (r α β a b : ℝ) : ℝ := (α * (1+a)^r + β * (1+b)^r)^(1/r)

lemma W_four {r α β a b : ℝ} (hr : 1 ≤ r) (hα : 0 ≤ α) (hβ : 0 ≤ β) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    W r α β a b + W r α β (-a) (-b) + W r α β b a + W r α β (-b) (-a)
      ≤ 2 * ((α+β)/2)^(1/r) * (G r a (-a) + G r b (-b)) := by
  obtain ⟨ha0, ha1⟩ := abs_le.1 ha
  obtain ⟨hb0, hb1⟩ := abs_le.1 hb
  have hr0 : 0 < r := by linarith
  have hs0 : (0:ℝ) < 1/r := by positivity
  have hs : 1/r ≤ 1 := by rw [div_le_one hr0]; exact hr
  have key : ∀ x y : ℝ, -1 ≤ x → -1 ≤ y →
      W r α β x y + W r α β y x ≤ 2 * ((α+β)/2)^(1/r) * G r x y := by
    intro x y hx hy
    have p1 : 0 ≤ (1+x)^r := rpow_nonneg (by linarith) _
    have p2 : 0 ≤ (1+y)^r := rpow_nonneg (by linarith) _
    have := mid_concave hs0 hs (x := α * (1+x)^r + β * (1+y)^r) (y := α * (1+y)^r + β * (1+x)^r)
      (by positivity) (by positivity)
    have e : (α * (1+x)^r + β * (1+y)^r + (α * (1+y)^r + β * (1+x)^r))/2
        = (α+β)/2 * ((1+x)^r + (1+y)^r) := by ring
    rw [e, mul_rpow (by positivity) (by positivity)] at this
    unfold W G; linarith
  have k1 := key a b ha0 hb0
  have k2 := key (-a) (-b) (by linarith) (by linarith)
  have k3 := G_swap hr ha hb
  have k4 : 0 ≤ 2 * ((α+β)/2)^(1/r) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left k3 k4]

lemma W_cont (r α β : ℝ) (hr : 1 ≤ r) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => W r α β (f t) (g t) := by
  have hr0 : 0 < r := by linarith
  unfold W
  refine Continuous.rpow_const ?_ (fun _ => Or.inr (by positivity))
  exact ((Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hr0.le)).const_mul _).add
    ((Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hr0.le)).const_mul _)

lemma W_int {r α β : ℝ} (hr : 1 ≤ r) (hα : 0 ≤ α) (hβ : 0 ≤ β) (c d : ℝ) :
    ∫ t in (0:ℝ)..(2*π), W r α β (cos (t - c)) (cos (t - d))
      ≤ ((α+β)/2)^(1/r) * ∫ t in (0:ℝ)..(2*π), G r (cos t) (-cos t) := by
  have GW : ∀ a b, G r a b = W r 1 1 a b := by intro a b; simp [G, W]
  have per : ∀ c, Function.Periodic (fun t => cos (t - c)) (2*π) := by
    intro c t
    show cos (t + 2*π - c) = cos (t - c)
    rw [show t + 2*π - c = (t - c) + 2*π by ring, cos_add_two_pi]
  set F : ℝ → ℝ := fun t => W r α β (cos (t - c)) (cos (t - d)) with hF
  have perF : Function.Periodic F (2*π) := by
    intro t; simp only [hF]
    have h1 := per c t; have h2 := per d t; simp only at h1 h2; rw [h1, h2]
  have cF : Continuous F := W_cont r α β hr (by fun_prop) (by fun_prop)
  set H : ℝ → ℝ := fun t => G r (cos t) (-cos t) with hH
  have perH : Function.Periodic H (2*π) := by
    intro t; simp only [hH]; rw [cos_add_two_pi]
  have cH : Continuous H := by
    simp only [hH, GW]; exact W_cont r 1 1 hr (by fun_prop) (by fun_prop)
  have i1 : ∫ t in (0:ℝ)..(2*π), F (t + π) = ∫ t in (0:ℝ)..(2*π), F t := int_shift F perF π
  have i2 : ∫ t in (0:ℝ)..(2*π), F ((c+d) - t) = ∫ t in (0:ℝ)..(2*π), F t := int_refl F perF _
  have i3 : ∫ t in (0:ℝ)..(2*π), F ((c+d+π) - t) = ∫ t in (0:ℝ)..(2*π), F t := int_refl F perF _
  have j1 : ∫ t in (0:ℝ)..(2*π), H (t + (-c)) = ∫ t in (0:ℝ)..(2*π), H t := int_shift H perH _
  have j2 : ∫ t in (0:ℝ)..(2*π), H (t + (-d)) = ∫ t in (0:ℝ)..(2*π), H t := int_shift H perH _
  have pt : ∀ t, F t + F (t+π) + F ((c+d) - t) + F ((c+d+π) - t)
      ≤ 2 * ((α+β)/2)^(1/r) * (H (t + (-c)) + H (t + (-d))) := by
    intro t
    have := W_four hr hα hβ (abs_cos_le_one (t - c)) (abs_cos_le_one (t - d))
    simp only [hF, hH]
    rw [show t + π - c = (t - c) + π by ring, show t + π - d = (t - d) + π by ring,
      cos_add_pi, cos_add_pi, show c + d - t - c = -(t - d) by ring,
      show c + d - t - d = -(t - c) by ring, cos_neg, cos_neg,
      show c + d + π - t - c = π - (t - d) by ring, show c + d + π - t - d = π - (t - c) by ring,
      cos_pi_sub, cos_pi_sub]
    simpa [sub_eq_add_neg] using this
  have hpi : (0:ℝ) ≤ 2*π := by positivity
  have mono := intervalIntegral.integral_mono_on (μ := volume) hpi
    (f := fun t => F t + F (t+π) + F ((c+d) - t) + F ((c+d+π) - t))
    (g := fun t => 2 * ((α+β)/2)^(1/r) * (H (t + (-c)) + H (t + (-d))))
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _) (fun t _ => pt t)
  have ii : ∀ {f : ℝ → ℝ}, Continuous f → IntervalIntegrable f volume 0 (2*π) :=
    fun h => h.intervalIntegrable _ _
  rw [intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),
    intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),
    intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)), i1, i2, i3, j1, j2] at mono
  linarith


/-! ## The norm of `ℓ_r^2` on nonnegative pairs -/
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

lemma N_eq_W {r S T a b : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    N r (S*(1+a)) (T*(1+b)) = W r (S^r) (T^r) a b := by
  unfold N W
  rw [mul_rpow hS (by linarith [(abs_le.1 ha).1]), mul_rpow hT (by linarith [(abs_le.1 hb).1])]

/-- weights that split `S + 2 m c` -/
lemma split_weight {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ ∀ c, a^2 + b^2 + 2*a*b*c
      = ρ * ((a^2+b^2)*(1+c)) + (1-ρ) * ((a^2+b^2)*(1+ -c)) := by
  rcases eq_or_lt_of_le (by positivity : 0 ≤ a^2+b^2) with h | h
  · have h1 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have h2 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    subst h1; subst h2; exact ⟨1, by norm_num, le_rfl, by intro c; ring⟩
  · refine ⟨(a+b)^2/(2*(a^2+b^2)), by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (a-b)]
    · intro c; field_simp; ring

lemma N_split {r : ℝ} (hr : 1 ≤ r) {ρ σ u u' v v' : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (k0 : 0 ≤ σ)
    (k1 : σ ≤ 1) (hu : 0 ≤ u) (hu' : 0 ≤ u') (hv : 0 ≤ v) (hv' : 0 ≤ v') :
    N r (ρ*u + (1-ρ)*u') (σ*v + (1-σ)*v') ≤
      ρ*σ*N r u v + ρ*(1-σ)*N r u v' + ((1-ρ)*σ*N r u' v + (1-ρ)*(1-σ)*N r u' v') := by
  have hr0 : 0 < r := by linarith
  have a1 : 0 ≤ ρ*σ := by positivity
  have a2 : 0 ≤ ρ*(1-σ) := mul_nonneg h0 (by linarith)
  have a3 : 0 ≤ (1-ρ)*σ := mul_nonneg (by linarith) k0
  have a4 : 0 ≤ (1-ρ)*(1-σ) := mul_nonneg (by linarith) (by linarith)
  rw [← N_smul hr0 a1 hu hv, ← N_smul hr0 a2 hu hv', ← N_smul hr0 a3 hu' hv, ← N_smul hr0 a4 hu' hv']
  have e1 : ρ*u + (1-ρ)*u' = (ρ*σ*u + ρ*(1-σ)*u) + ((1-ρ)*σ*u' + (1-ρ)*(1-σ)*u') := by ring
  have e2 : σ*v + (1-σ)*v' = (ρ*σ*v + ρ*(1-σ)*v') + ((1-ρ)*σ*v + (1-ρ)*(1-σ)*v') := by ring
  rw [e1, e2]
  refine (N_add_le hr ?_ ?_ ?_ ?_).trans (add_le_add (N_add_le hr ?_ ?_ ?_ ?_) (N_add_le hr ?_ ?_ ?_ ?_))
  all_goals positivity

/-- the circle integral appearing in the constant -/
noncomputable def I0 (r : ℝ) : ℝ := ∫ t in (0:ℝ)..(2*π), G r (cos t) (-cos t)

/-- integrating a pointwise bound by four functions with a common bound for their integrals -/
lemma mix_le {L g1 g2 g3 g4 : ℝ → ℝ} (cL : Continuous L) (c1 : Continuous g1) (c2 : Continuous g2)
    (c3 : Continuous g3) (c4 : Continuous g4) {a1 a2 a3 a4 C : ℝ} (h1 : 0 ≤ a1) (h2 : 0 ≤ a2)
    (h3 : 0 ≤ a3) (h4 : 0 ≤ a4)
    (pt : ∀ t, L t ≤ a1 * g1 t + a2 * g2 t + (a3 * g3 t + a4 * g4 t))
    (J1 : ∫ t in (0:ℝ)..(2*π), g1 t ≤ C) (J2 : ∫ t in (0:ℝ)..(2*π), g2 t ≤ C)
    (J3 : ∫ t in (0:ℝ)..(2*π), g3 t ≤ C) (J4 : ∫ t in (0:ℝ)..(2*π), g4 t ≤ C) :
    ∫ t in (0:ℝ)..(2*π), L t ≤ a1*C + a2*C + (a3*C + a4*C) := by
  have ii : ∀ {f : ℝ → ℝ}, Continuous f → IntervalIntegrable f volume 0 (2*π) :=
    fun h => h.intervalIntegrable _ _
  have mono := intervalIntegral.integral_mono_on (μ := volume) (by positivity : (0:ℝ) ≤ 2*π)
    (f := L) (g := fun t => a1 * g1 t + a2 * g2 t + (a3 * g3 t + a4 * g4 t))
    (ii cL) (ii (by fun_prop)) (fun t _ => pt t)
  rw [intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),
    intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),
    intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop))] at mono
  simp only [intervalIntegral.integral_const_mul] at mono
  have b1 := mul_le_mul_of_nonneg_left J1 h1
  have b2 := mul_le_mul_of_nonneg_left J2 h2
  have b3 := mul_le_mul_of_nonneg_left J3 h3
  have b4 := mul_le_mul_of_nonneg_left J4 h4
  linarith

lemma N_int {r a b a' b' : ℝ} (hr : 1 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a') (hb' : 0 ≤ b')
    (c d : ℝ) :
    ∫ t in (0:ℝ)..(2*π), N r (a^2+b^2+2*a*b*cos (t-c)) (a'^2+b'^2+2*a'*b'*cos (t-d))
      ≤ (1/2)^(1/r) * I0 r * N r (a^2+b^2) (a'^2+b'^2) := by
  obtain ⟨ρ, h0, h1, h⟩ := split_weight ha hb
  obtain ⟨σ, k0, k1, k⟩ := split_weight ha' hb'
  set S := a^2+b^2 with hS
  set T := a'^2+b'^2 with hT
  have S0 : 0 ≤ S := by positivity
  have T0 : 0 ≤ T := by positivity
  have hr0 : 0 < r := by linarith
  have α0 : 0 ≤ S^r := by positivity
  have β0 : 0 ≤ T^r := by positivity
  set C := (1/2)^(1/r) * I0 r * N r S T with hC
  have hCe : ((S^r+T^r)/2)^(1/r) * I0 r = C := by
    rw [hC, div_eq_mul_one_div, mul_rpow (by positivity) (by norm_num)]; unfold N; ring
  have piS : ∀ t e : ℝ, -cos (t - e) = cos (t - (e + π)) := by
    intro t e; rw [show t - (e+π) = (t - e) - π by ring, cos_sub_pi]
  have J : ∀ e f : ℝ, ∫ t in (0:ℝ)..(2*π), W r (S^r) (T^r) (cos (t-e)) (cos (t-f)) ≤ C := by
    intro e f; rw [← hCe]; exact W_int hr α0 β0 e f
  have cW : ∀ e f : ℝ, Continuous fun t => W r (S^r) (T^r) (cos (t-e)) (cos (t-f)) :=
    fun e f => W_cont r _ _ hr (by fun_prop) (by fun_prop)
  have pt : ∀ t, N r (S+2*a*b*cos (t-c)) (T+2*a'*b'*cos (t-d)) ≤
      ρ*σ*W r (S^r) (T^r) (cos (t-c)) (cos (t-d)) + ρ*(1-σ)*W r (S^r) (T^r) (cos (t-c)) (cos (t-(d+π)))
      + ((1-ρ)*σ*W r (S^r) (T^r) (cos (t-(c+π))) (cos (t-d))
        + (1-ρ)*(1-σ)*W r (S^r) (T^r) (cos (t-(c+π))) (cos (t-(d+π)))) := by
    intro t
    have q := fun e => abs_cos_le_one (t - e)
    have q' : ∀ e, 0 ≤ 1 + cos (t - e) := fun e => by linarith [(abs_le.1 (q e)).1]
    rw [h, k, piS t c, piS t d]
    refine (N_split hr h0 h1 k0 k1 ?_ ?_ ?_ ?_).trans (le_of_eq ?_)
    · exact mul_nonneg S0 (q' _)
    · exact mul_nonneg S0 (q' _)
    · exact mul_nonneg T0 (q' _)
    · exact mul_nonneg T0 (q' _)
    · simp only [N_eq_W S0 T0 (q _) (q _)]
  have cL : Continuous fun t => N r (S+2*a*b*cos (t-c)) (T+2*a'*b'*cos (t-d)) := by
    unfold N
    refine Continuous.rpow_const ?_ (fun _ => Or.inr (by positivity))
    exact (Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hr0.le)).add
      (Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hr0.le))
  have w1 := cW c d; have w2 := cW c (d+π); have w3 := cW (c+π) d; have w4 := cW (c+π) (d+π)
  have a1 : 0 ≤ ρ*σ := by positivity
  have a2 : 0 ≤ ρ*(1-σ) := mul_nonneg h0 (by linarith)
  have a3 : 0 ≤ (1-ρ)*σ := mul_nonneg (by linarith) k0
  have a4 : 0 ≤ (1-ρ)*(1-σ) := mul_nonneg (by linarith) (by linarith)
  have key := mix_le cL w1 w2 w3 w4 a1 a2 a3 a4 pt (J c d) (J c (d+π)) (J (c+π) d) (J (c+π) (d+π))
  have e : ρ*σ*C + ρ*(1-σ)*C + ((1-ρ)*σ*C + (1-ρ)*(1-σ)*C) = C := by ring
  rw [e] at key; exact key

/-! ## Complex coordinates and the `PiLp` norm -/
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

open scoped ENNReal

lemma nsq (p : ℝ≥0∞) (hp : 0 < p.toReal) (x : PiLp p (fun _ : Fin 2 => ℂ)) :
    ‖x‖^2 = N (p.toReal/2) (‖x 0‖^2) (‖x 1‖^2) := by
  rw [PiLp.norm_eq_sum hp, Fin.sum_univ_two]
  unfold N
  have h : ∀ a : ℝ, 0 ≤ a → (a^2)^(p.toReal/2) = a^p.toReal := by
    intro a ha
    rw [← rpow_natCast, ← rpow_mul ha]; congr 1; push_cast; ring
  rw [h _ (norm_nonneg _), h _ (norm_nonneg _), ← rpow_natCast, ← rpow_mul (by positivity)]
  congr 1; push_cast; field_simp

/-- circular mean `∫ ‖x + ζ y‖² dm(ζ)` -/
noncomputable def circ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (x y : X) : ℝ :=
  (∫ t in (0:ℝ)..(2*π), ‖x + Complex.exp (t * Complex.I) • y‖^2) / (2*π)

/-- the Hadamard constant (7.10) -/
noncomputable def B (p : ℝ) : ℝ :=
  2^(1-2/p) * (2/π) * ∫ s in (0:ℝ)..(π/2), (cos s ^ p + sin s ^ p)^(2/p)

lemma I0_eq {p : ℝ} (hp : 0 < p) :
    I0 (p/2) = 8 * ∫ s in (0:ℝ)..(π/2), (cos s ^ p + sin s ^ p)^(2/p) := by
  set K : ℝ → ℝ := fun s => (|cos s|^p + |sin s|^p)^(2/p) with hK
  have cK : Continuous K := by
    refine Continuous.rpow_const ?_ (fun _ => Or.inr (by positivity))
    exact (Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hp.le)).add
      (Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hp.le))
  have pw : ∀ c : ℝ, (2*c^2)^(p/2) = 2^(p/2) * |c|^p := by
    intro c
    rw [mul_rpow (by norm_num) (by positivity), ← sq_abs, ← rpow_natCast, ← rpow_mul (abs_nonneg _)]
    congr 2; push_cast; ring
  have e1 : ∀ t, G (p/2) (cos t) (-cos t) = 2 * K (t/2) := by
    intro t
    have h1 : 1 + cos t = 2 * cos (t/2)^2 := by
      have := cos_sq (t/2); rw [show 2*(t/2) = t by ring] at this; linarith
    have h2 : 1 + -cos t = 2 * sin (t/2)^2 := by
      have := sin_sq_add_cos_sq (t/2); linarith
    simp only [hK]; unfold G
    rw [h1, h2, pw, pw, ← mul_add, mul_rpow (by positivity) (by positivity), ← rpow_mul (by norm_num)]
    rw [show p/2 * (1/(p/2)) = 1 by field_simp, rpow_one, show 1/(p/2) = 2/p by field_simp]
  unfold I0
  simp only [e1]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div K (by norm_num : (2:ℝ) ≠ 0)]
  have ii : ∀ a b, IntervalIntegrable K volume a b := fun a b => cK.intervalIntegrable _ _
  have half : ∫ s in (π/2)..π, K s = ∫ s in (0:ℝ)..(π/2), K s := by
    have h := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := π/2) K π
    have e : ∀ s, K (π - s) = K s := by intro s; simp [hK, cos_pi_sub, sin_pi_sub]
    simp only [e, sub_zero] at h
    rw [show π - π/2 = π/2 by ring] at h
    exact h.symm
  have tot : ∫ s in (0:ℝ)..π, K s = 2 * ∫ s in (0:ℝ)..(π/2), K s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (ii 0 (π/2)) (ii (π/2) π), half]; ring
  have last : ∫ s in (0:ℝ)..(π/2), K s = ∫ s in (0:ℝ)..(π/2), (cos s ^ p + sin s ^ p)^(2/p) := by
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [Set.uIcc_of_le (by positivity)] at hs
    simp only [hK]
    rw [abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [hs.1, pi_pos], hs.2⟩),
      abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2, pi_pos]))]
  rw [show (0:ℝ)/2 = 0 by ring, show 2*π/2 = π by ring, tot, last, smul_eq_mul]
  ring

lemma const_eq {p : ℝ} (hp : 0 < p) : (1/2)^(1/(p/2)) * I0 (p/2) = 2*π * B p := by
  rw [I0_eq hp]; unfold B
  rw [rpow_sub (by norm_num), rpow_one, show 1/(p/2) = 2/p by field_simp, div_rpow (by norm_num) (by norm_num),
    one_rpow]
  field_simp; ring

lemma circ_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 ≤ p.toReal) (x y : PiLp p (fun _ : Fin 2 => ℂ)) :
    circ x y ≤ B p.toReal * (‖x‖^2 + ‖y‖^2) := by
  have hp0 : 0 < p.toReal := by linarith
  have hr : 1 ≤ p.toReal/2 := by linarith
  obtain ⟨c, hc⟩ := coord (x 0) (y 0)
  obtain ⟨d, hd⟩ := coord (x 1) (y 1)
  have e : ∀ t : ℝ, ‖x + Complex.exp (t * Complex.I) • y‖^2 = N (p.toReal/2)
      (‖x 0‖^2+‖y 0‖^2+2*‖x 0‖*‖y 0‖*cos (t-c)) (‖x 1‖^2+‖y 1‖^2+2*‖x 1‖*‖y 1‖*cos (t-d)) := by
    intro t; rw [nsq p hp0, ← hc, ← hd]; simp
  unfold circ
  simp only [e]
  rw [div_le_iff₀ (by positivity)]
  refine (N_int hr (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) c d).trans ?_
  rw [const_eq hp0]
  have hB : 0 ≤ 2*π * B p.toReal := by
    rw [← const_eq hp0]
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) (fun t _ => ?_))
    unfold G
    have := abs_le.1 (abs_cos_le_one t)
    have h1 : 0 ≤ 1 + cos t := by linarith
    have h2 : 0 ≤ 1 + -cos t := by linarith
    positivity
  have m := N_add_le hr (sq_nonneg ‖x 0‖) (sq_nonneg ‖x 1‖) (sq_nonneg ‖y 0‖) (sq_nonneg ‖y 1‖)
  rw [← nsq p hp0, ← nsq p hp0] at m
  calc _ ≤ 2*π * B p.toReal * (‖x‖^2+‖y‖^2) := mul_le_mul_of_nonneg_left m hB
    _ = _ := by ring

lemma circ_hadamard (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp0 : 0 < p.toReal) :
    circ (WithLp.toLp p ![1,1] : PiLp p (fun _ : Fin 2 => ℂ)) (WithLp.toLp p ![1,-1])
      = B p.toReal * (‖(WithLp.toLp p ![1,1] : PiLp p (fun _ : Fin 2 => ℂ))‖^2
        + ‖(WithLp.toLp p ![1,-1] : PiLp p (fun _ : Fin 2 => ℂ))‖^2) := by
  have n1 : ‖(WithLp.toLp p ![1,1] : PiLp p (fun _ : Fin 2 => ℂ))‖^2 = 2^(1/(p.toReal/2)) := by
    rw [nsq p hp0]; norm_num [N]
  have n2 : ‖(WithLp.toLp p ![1,-1] : PiLp p (fun _ : Fin 2 => ℂ))‖^2 = 2^(1/(p.toReal/2)) := by
    rw [nsq p hp0]; norm_num [N]
  have nu : ∀ t : ℝ, ‖(1:ℂ) + Complex.exp (t * Complex.I)‖^2 = 2*(1+cos t) := by
    intro t
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    nlinarith [sin_sq_add_cos_sq t]
  have nv : ∀ t : ℝ, ‖(1:ℂ) + -Complex.exp (t * Complex.I)‖^2 = 2*(1+ -cos t) := by
    intro t
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    nlinarith [sin_sq_add_cos_sq t]
  have e : ∀ t : ℝ, ‖(WithLp.toLp p ![1,1] : PiLp p (fun _ : Fin 2 => ℂ))
      + Complex.exp (t * Complex.I) • (WithLp.toLp p ![1,-1])‖^2 = 2 * G (p.toReal/2) (cos t) (-cos t) := by
    intro t
    have hc := abs_le.1 (abs_cos_le_one t)
    rw [nsq p hp0]
    have : N (p.toReal/2) (2*(1+cos t)) (2*(1+ -cos t)) = 2 * G (p.toReal/2) (cos t) (-cos t) :=
      N_smul (by positivity) (by norm_num) (by linarith) (by linarith)
    rw [← this, ← nu, ← nv]
    simp
  unfold circ
  simp only [e]
  rw [intervalIntegral.integral_const_mul, n1, n2]
  have h := const_eq hp0
  change 2 * I0 (p.toReal/2) / (2*π) = _
  have h2 : (0:ℝ) < 2^(1/(p.toReal/2)) := by positivity
  rw [div_rpow (by norm_num) (by norm_num), one_rpow] at h
  rw [div_eq_iff (by positivity)]
  have : I0 (p.toReal/2) = 2*π*B p.toReal * 2^(1/(p.toReal/2)) := by
    rw [← h]; field_simp
  rw [this]; ring

/-- The set of circular quotients of `X`. -/
def quot (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] : Set ℝ :=
  {q | ∃ x y : X, (x, y) ≠ 0 ∧ q = circ x y / (‖x‖^2 + ‖y‖^2)}

lemma denom_pos {X : Type*} [NormedAddCommGroup X] {x y : X} (h : (x,y) ≠ 0) : 0 < ‖x‖^2+‖y‖^2 := by
  by_cases hx : x = 0
  · have hy : y ≠ 0 := by rintro rfl; exact h (by simp [hx])
    have := norm_pos_iff.2 hy; positivity
  · have := norm_pos_iff.2 hx; positivity

lemma hadamard_mem (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp0 : 0 < p.toReal) :
    B p.toReal ∈ quot (PiLp p (fun _ : Fin 2 => ℂ)) := by
  have hne : ((WithLp.toLp p ![1,1] : PiLp p (fun _ : Fin 2 => ℂ)), (WithLp.toLp p ![1,-1] : PiLp p (fun _ : Fin 2 => ℂ))) ≠ 0 := by
    intro h
    have := congrArg (fun z => z.1 0) h
    simp at this
  refine ⟨_, _, hne, ?_⟩
  rw [circ_hadamard p hp0, mul_div_cancel_right₀ _ (denom_pos hne).ne']

/-- For `2 ≤ p < ∞` the number `B p` is the largest circular quotient of complex `ℓ_p²`. -/
theorem upper (p : ℝ≥0∞) [Fact (1 ≤ p)] (h2 : 2 ≤ p) (ht : p ≠ ⊤) :
    IsGreatest (quot (PiLp p (fun _ : Fin 2 => ℂ))) (B p.toReal) := by
  have hp : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono ht h2
  refine ⟨hadamard_mem p (by linarith), ?_⟩
  rintro q ⟨x, y, hne, rfl⟩
  rw [div_le_iff₀ (denom_pos hne)]
  exact circ_le p hp x y

/-! # The reversed inequalities, `0 < r ≤ 1` -/

lemma mid_convex {s x y : ℝ} (hs : 1 ≤ s) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * ((x+y)/2)^s ≤ x^s + y^s := by
  have h := (convexOn_rpow hs).2 (Set.mem_Ici.2 hx) (Set.mem_Ici.2 hy)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at h
  have e : (1/2*x+1/2*y) = (x+y)/2 := by ring
  rw [e] at h; linarith

lemma swap_convex {s x x' y y' : ℝ} (hs : 1 ≤ s) (hx' : 0 ≤ x') (hy' : 0 ≤ y')
    (hx : x' ≤ x) (hy : y' ≤ y) :
    (x+y')^s + (x'+y)^s ≤ (x+y)^s + (x'+y')^s := by
  rcases eq_or_lt_of_le (add_le_add hx hy) with h | h
  · have h1 : x' = x := by linarith
    have h2 : y' = y := by linarith
    subst h1; subst h2; rfl
  · set d := x + y - (x' + y') with hd
    have hdp : 0 < d := by linarith
    set l := (x - x')/d with hl
    have hl0 : 0 ≤ l := div_nonneg (by linarith) hdp.le
    have hl1 : 0 ≤ 1 - l := by
      rw [hl, sub_nonneg, div_le_one hdp]; linarith
    have hld : l * d = x - x' := div_mul_cancel₀ _ hdp.ne'
    have hc := convexOn_rpow hs
    have m1 : x + y ∈ Set.Ici (0:ℝ) := by simp; linarith
    have m2 : x' + y' ∈ Set.Ici (0:ℝ) := by simp; linarith
    have a1 := hc.2 m1 m2 hl0 hl1 (by ring)
    have a2 := hc.2 m2 m1 hl0 hl1 (by ring)
    simp only [smul_eq_mul] at a1 a2
    have e1 : l * (x+y) + (1-l)*(x'+y') = x + y' := by
      have : l * (x+y) + (1-l)*(x'+y') = l*d + (x'+y') := by rw [hd]; ring
      rw [this, hld]; ring
    have e2 : l * (x'+y') + (1-l)*(x+y) = x' + y := by
      have : l * (x'+y') + (1-l)*(x+y) = (x+y) - l*d := by rw [hd]; ring
      rw [this, hld]; ring
    rw [e1] at a1; rw [e2] at a2
    linarith

lemma G_swap_aux' {r a b : ℝ} (hr0 : 0 < r) (hr : r ≤ 1) (ha1 : a ≤ 1) (h1 : b ≤ a) (h2 : -a ≤ b) :
    G r a (-a) + G r b (-b) ≤ G r a b + G r (-a) (-b) := by
  have hs : 1 ≤ 1/r := by rw [le_div_iff₀ hr0]; linarith
  have := swap_convex (s := 1/r) (x := (1+a)^r) (x' := (1+ -b)^r) (y := (1+b)^r) (y' := (1+ -a)^r)
    hs (rpow_nonneg (by linarith) _) (rpow_nonneg (by linarith) _)
    (rpow_le_rpow (by linarith) (by linarith) hr0.le)
    (rpow_le_rpow (by linarith) (by linarith) hr0.le)
  rw [G_comm r (-a) (-b), G_comm r b (-b)]
  exact this

lemma G_swap' {r a b : ℝ} (hr0 : 0 < r) (hr : r ≤ 1) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    G r a (-a) + G r b (-b) ≤ G r a b + G r (-a) (-b) := by
  obtain ⟨ha0, ha1⟩ := abs_le.1 ha
  obtain ⟨hb0, hb1⟩ := abs_le.1 hb
  rcases le_total b a with h | h <;> rcases le_total (-a) b with h' | h'
  · exact G_swap_aux' hr0 hr ha1 h h'
  · have := G_swap_aux' (a := -b) (b := -a) hr0 hr (by linarith) (by linarith) (by linarith)
    simp only [neg_neg] at this
    rw [G_comm r (-b) b, G_comm r (-a) a, G_comm r (-b) (-a), G_comm r b a] at this
    linarith
  · have := G_swap_aux' (a := b) (b := a) hr0 hr hb1 h (by linarith)
    rw [G_comm r b a, G_comm r (-b) (-a)] at this
    linarith
  · have := G_swap_aux' (a := -a) (b := -b) hr0 hr (by linarith) (by linarith) (by linarith)
    simp only [neg_neg] at this
    rw [G_comm r (-a) a, G_comm r (-b) b] at this
    linarith

lemma W_four' {r α β a b : ℝ} (hr0 : 0 < r) (hr : r ≤ 1) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    2 * ((α+β)/2)^(1/r) * (G r a (-a) + G r b (-b)) ≤
    W r α β a b + W r α β (-a) (-b) + W r α β b a + W r α β (-b) (-a) := by
  obtain ⟨ha0, ha1⟩ := abs_le.1 ha
  obtain ⟨hb0, hb1⟩ := abs_le.1 hb
  have hs : 1 ≤ 1/r := by rw [le_div_iff₀ hr0]; linarith
  have key : ∀ x y : ℝ, -1 ≤ x → -1 ≤ y →
      2 * ((α+β)/2)^(1/r) * G r x y ≤ W r α β x y + W r α β y x := by
    intro x y hx hy
    have p1 : 0 ≤ (1+x)^r := rpow_nonneg (by linarith) _
    have p2 : 0 ≤ (1+y)^r := rpow_nonneg (by linarith) _
    have := mid_convex hs (x := α * (1+x)^r + β * (1+y)^r) (y := α * (1+y)^r + β * (1+x)^r)
      (by positivity) (by positivity)
    have e : (α * (1+x)^r + β * (1+y)^r + (α * (1+y)^r + β * (1+x)^r))/2
        = (α+β)/2 * ((1+x)^r + (1+y)^r) := by ring
    rw [e, mul_rpow (by positivity) (by positivity)] at this
    unfold W G; linarith
  have k1 := key a b ha0 hb0
  have k2 := key (-a) (-b) (by linarith) (by linarith)
  have k3 := G_swap' hr0 hr ha hb
  have k4 : 0 ≤ 2 * ((α+β)/2)^(1/r) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left k3 k4]

lemma W_cont' (r α β : ℝ) (hr0 : 0 < r) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => W r α β (f t) (g t) := by
  unfold W
  refine Continuous.rpow_const ?_ (fun _ => Or.inr (by positivity))
  exact ((Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hr0.le)).const_mul _).add
    ((Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hr0.le)).const_mul _)

lemma W_int' {r α β : ℝ} (hr0 : 0 < r) (hr : r ≤ 1) (hα : 0 ≤ α) (hβ : 0 ≤ β) (c d : ℝ) :
    ((α+β)/2)^(1/r) * ∫ t in (0:ℝ)..(2*π), G r (cos t) (-cos t)
      ≤ ∫ t in (0:ℝ)..(2*π), W r α β (cos (t - c)) (cos (t - d)) := by
  have GW : ∀ a b, G r a b = W r 1 1 a b := by intro a b; simp [G, W]
  have per : ∀ c, Function.Periodic (fun t => cos (t - c)) (2*π) := by
    intro c t
    show cos (t + 2*π - c) = cos (t - c)
    rw [show t + 2*π - c = (t - c) + 2*π by ring, cos_add_two_pi]
  set F : ℝ → ℝ := fun t => W r α β (cos (t - c)) (cos (t - d)) with hF
  have perF : Function.Periodic F (2*π) := by
    intro t; simp only [hF]
    have h1 := per c t; have h2 := per d t; simp only at h1 h2; rw [h1, h2]
  have cF : Continuous F := W_cont' r α β hr0 (by fun_prop) (by fun_prop)
  set H : ℝ → ℝ := fun t => G r (cos t) (-cos t) with hH
  have perH : Function.Periodic H (2*π) := by
    intro t; simp only [hH]; rw [cos_add_two_pi]
  have cH : Continuous H := by
    simp only [hH, GW]; exact W_cont' r 1 1 hr0 (by fun_prop) (by fun_prop)
  have i1 : ∫ t in (0:ℝ)..(2*π), F (t + π) = ∫ t in (0:ℝ)..(2*π), F t := int_shift F perF π
  have i2 : ∫ t in (0:ℝ)..(2*π), F ((c+d) - t) = ∫ t in (0:ℝ)..(2*π), F t := int_refl F perF _
  have i3 : ∫ t in (0:ℝ)..(2*π), F ((c+d+π) - t) = ∫ t in (0:ℝ)..(2*π), F t := int_refl F perF _
  have j1 : ∫ t in (0:ℝ)..(2*π), H (t + (-c)) = ∫ t in (0:ℝ)..(2*π), H t := int_shift H perH _
  have j2 : ∫ t in (0:ℝ)..(2*π), H (t + (-d)) = ∫ t in (0:ℝ)..(2*π), H t := int_shift H perH _
  have pt : ∀ t, 2 * ((α+β)/2)^(1/r) * (H (t + (-c)) + H (t + (-d)))
      ≤ F t + F (t+π) + F ((c+d) - t) + F ((c+d+π) - t) := by
    intro t
    have := W_four' hr0 hr hα hβ (abs_cos_le_one (t - c)) (abs_cos_le_one (t - d))
    simp only [hF, hH]
    rw [show t + π - c = (t - c) + π by ring, show t + π - d = (t - d) + π by ring,
      cos_add_pi, cos_add_pi, show c + d - t - c = -(t - d) by ring,
      show c + d - t - d = -(t - c) by ring, cos_neg, cos_neg,
      show c + d + π - t - c = π - (t - d) by ring, show c + d + π - t - d = π - (t - c) by ring,
      cos_pi_sub, cos_pi_sub]
    simpa [sub_eq_add_neg] using this
  have hpi : (0:ℝ) ≤ 2*π := by positivity
  have mono := intervalIntegral.integral_mono_on (μ := volume) hpi
    (g := fun t => F t + F (t+π) + F ((c+d) - t) + F ((c+d+π) - t))
    (f := fun t => 2 * ((α+β)/2)^(1/r) * (H (t + (-c)) + H (t + (-d))))
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _) (fun t _ => pt t)
  have ii : ∀ {f : ℝ → ℝ}, Continuous f → IntervalIntegrable f volume 0 (2*π) :=
    fun h => h.intervalIntegrable _ _
  rw [intervalIntegral.integral_add (f := fun t => F t + F (t+π) + F ((c+d) - t)) (ii (by fun_prop)) (ii (by fun_prop)),
    intervalIntegral.integral_add (f := fun t => F t + F (t+π)) (ii (by fun_prop)) (ii (by fun_prop)),
    intervalIntegral.integral_add (f := fun t => F t) (ii (by fun_prop)) (ii (by fun_prop)),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)), i1, i2, i3, j1, j2] at mono
  linarith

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

lemma N_split' {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1) {ρ σ u u' v v' : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (k0 : 0 ≤ σ) (k1 : σ ≤ 1) (hu : 0 ≤ u) (hu' : 0 ≤ u') (hv : 0 ≤ v) (hv' : 0 ≤ v') :
    ρ*σ*N r u v + ρ*(1-σ)*N r u v' + ((1-ρ)*σ*N r u' v + (1-ρ)*(1-σ)*N r u' v') ≤
      N r (ρ*u + (1-ρ)*u') (σ*v + (1-σ)*v') := by
  have a1 : 0 ≤ ρ*σ := by positivity
  have a2 : 0 ≤ ρ*(1-σ) := mul_nonneg h0 (by linarith)
  have a3 : 0 ≤ (1-ρ)*σ := mul_nonneg (by linarith) k0
  have a4 : 0 ≤ (1-ρ)*(1-σ) := mul_nonneg (by linarith) (by linarith)
  rw [← N_smul hr0 a1 hu hv, ← N_smul hr0 a2 hu hv', ← N_smul hr0 a3 hu' hv, ← N_smul hr0 a4 hu' hv']
  have e1 : ρ*u + (1-ρ)*u' = (ρ*σ*u + ρ*(1-σ)*u) + ((1-ρ)*σ*u' + (1-ρ)*(1-σ)*u') := by ring
  have e2 : σ*v + (1-σ)*v' = (ρ*σ*v + ρ*(1-σ)*v') + ((1-ρ)*σ*v + (1-ρ)*(1-σ)*v') := by ring
  rw [e1, e2]
  refine le_trans (add_le_add (N_add_ge hr0 hr ?_ ?_ ?_ ?_) (N_add_ge hr0 hr ?_ ?_ ?_ ?_))
    (N_add_ge hr0 hr ?_ ?_ ?_ ?_)
  all_goals positivity

/-- integrating a pointwise bound by four functions with a common bound for their integrals -/
lemma le_mix {L g1 g2 g3 g4 : ℝ → ℝ} (cL : Continuous L) (c1 : Continuous g1) (c2 : Continuous g2)
    (c3 : Continuous g3) (c4 : Continuous g4) {a1 a2 a3 a4 C : ℝ} (h1 : 0 ≤ a1) (h2 : 0 ≤ a2)
    (h3 : 0 ≤ a3) (h4 : 0 ≤ a4)
    (pt : ∀ t, a1 * g1 t + a2 * g2 t + (a3 * g3 t + a4 * g4 t) ≤ L t)
    (J1 : C ≤ ∫ t in (0:ℝ)..(2*π), g1 t) (J2 : C ≤ ∫ t in (0:ℝ)..(2*π), g2 t)
    (J3 : C ≤ ∫ t in (0:ℝ)..(2*π), g3 t) (J4 : C ≤ ∫ t in (0:ℝ)..(2*π), g4 t) :
    a1*C + a2*C + (a3*C + a4*C) ≤ ∫ t in (0:ℝ)..(2*π), L t := by
  have ii : ∀ {f : ℝ → ℝ}, Continuous f → IntervalIntegrable f volume 0 (2*π) :=
    fun h => h.intervalIntegrable _ _
  have mono := intervalIntegral.integral_mono_on (μ := volume) (by positivity : (0:ℝ) ≤ 2*π)
    (g := L) (f := fun t => a1 * g1 t + a2 * g2 t + (a3 * g3 t + a4 * g4 t))
    (ii (by fun_prop)) (ii cL) (fun t _ => pt t)
  rw [intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),
    intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),
    intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop))] at mono
  simp only [intervalIntegral.integral_const_mul] at mono
  have b1 := mul_le_mul_of_nonneg_left J1 h1
  have b2 := mul_le_mul_of_nonneg_left J2 h2
  have b3 := mul_le_mul_of_nonneg_left J3 h3
  have b4 := mul_le_mul_of_nonneg_left J4 h4
  linarith

lemma N_int' {r a b a' b' : ℝ} (hr0 : 0 < r) (hr : r ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a')
    (hb' : 0 ≤ b') (c d : ℝ) :
    (1/2)^(1/r) * I0 r * N r (a^2+b^2) (a'^2+b'^2) ≤
    ∫ t in (0:ℝ)..(2*π), N r (a^2+b^2+2*a*b*cos (t-c)) (a'^2+b'^2+2*a'*b'*cos (t-d)) := by
  obtain ⟨ρ, h0, h1, h⟩ := split_weight ha hb
  obtain ⟨σ, k0, k1, k⟩ := split_weight ha' hb'
  set S := a^2+b^2 with hS
  set T := a'^2+b'^2 with hT
  have S0 : 0 ≤ S := by positivity
  have T0 : 0 ≤ T := by positivity
  have α0 : 0 ≤ S^r := by positivity
  have β0 : 0 ≤ T^r := by positivity
  set C := (1/2)^(1/r) * I0 r * N r S T with hC
  have hCe : ((S^r+T^r)/2)^(1/r) * I0 r = C := by
    rw [hC, div_eq_mul_one_div, mul_rpow (by positivity) (by norm_num)]; unfold N; ring
  have piS : ∀ t e : ℝ, -cos (t - e) = cos (t - (e + π)) := by
    intro t e; rw [show t - (e+π) = (t - e) - π by ring, cos_sub_pi]
  have J : ∀ e f : ℝ, C ≤ ∫ t in (0:ℝ)..(2*π), W r (S^r) (T^r) (cos (t-e)) (cos (t-f)) := by
    intro e f; rw [← hCe]; exact W_int' hr0 hr α0 β0 e f
  have cW : ∀ e f : ℝ, Continuous fun t => W r (S^r) (T^r) (cos (t-e)) (cos (t-f)) :=
    fun e f => W_cont' r _ _ hr0 (by fun_prop) (by fun_prop)
  have pt : ∀ t,
      ρ*σ*W r (S^r) (T^r) (cos (t-c)) (cos (t-d)) + ρ*(1-σ)*W r (S^r) (T^r) (cos (t-c)) (cos (t-(d+π)))
      + ((1-ρ)*σ*W r (S^r) (T^r) (cos (t-(c+π))) (cos (t-d))
        + (1-ρ)*(1-σ)*W r (S^r) (T^r) (cos (t-(c+π))) (cos (t-(d+π))))
      ≤ N r (S+2*a*b*cos (t-c)) (T+2*a'*b'*cos (t-d)) := by
    intro t
    have q := fun e => abs_cos_le_one (t - e)
    have q' : ∀ e, 0 ≤ 1 + cos (t - e) := fun e => by linarith [(abs_le.1 (q e)).1]
    rw [h, k, piS t c, piS t d]
    refine le_trans (le_of_eq ?_) (N_split' hr0 hr h0 h1 k0 k1 ?_ ?_ ?_ ?_)
    · simp only [N_eq_W S0 T0 (q _) (q _)]
    · exact mul_nonneg S0 (q' _)
    · exact mul_nonneg S0 (q' _)
    · exact mul_nonneg T0 (q' _)
    · exact mul_nonneg T0 (q' _)
  have cL : Continuous fun t => N r (S+2*a*b*cos (t-c)) (T+2*a'*b'*cos (t-d)) := by
    unfold N
    refine Continuous.rpow_const ?_ (fun _ => Or.inr (by positivity))
    exact (Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hr0.le)).add
      (Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hr0.le))
  have w1 := cW c d; have w2 := cW c (d+π); have w3 := cW (c+π) d; have w4 := cW (c+π) (d+π)
  have a1 : 0 ≤ ρ*σ := by positivity
  have a2 : 0 ≤ ρ*(1-σ) := mul_nonneg h0 (by linarith)
  have a3 : 0 ≤ (1-ρ)*σ := mul_nonneg (by linarith) k0
  have a4 : 0 ≤ (1-ρ)*(1-σ) := mul_nonneg (by linarith) (by linarith)
  have key := le_mix cL w1 w2 w3 w4 a1 a2 a3 a4 pt (J c d) (J c (d+π)) (J (c+π) d) (J (c+π) (d+π))
  have e : ρ*σ*C + ρ*(1-σ)*C + ((1-ρ)*σ*C + (1-ρ)*(1-σ)*C) = C := by ring
  rw [e] at key; exact key

open scoped ENNReal

lemma B_nonneg {p : ℝ} (hp0 : 0 < p) : 0 ≤ 2*π * B p := by
  rw [← const_eq hp0]
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) (fun t _ => ?_))
  unfold G
  have := abs_le.1 (abs_cos_le_one t)
  have h1 : 0 ≤ 1 + cos t := by linarith
  have h2 : 0 ≤ 1 + -cos t := by linarith
  positivity

lemma circ_ge (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp0 : 0 < p.toReal) (hp : p.toReal ≤ 2)
    (x y : PiLp p (fun _ : Fin 2 => ℂ)) :
    B p.toReal * (‖x‖^2 + ‖y‖^2) ≤ circ x y := by
  have hr0 : 0 < p.toReal/2 := by linarith
  have hr : p.toReal/2 ≤ 1 := by linarith
  obtain ⟨c, hc⟩ := coord (x 0) (y 0)
  obtain ⟨d, hd⟩ := coord (x 1) (y 1)
  have e : ∀ t : ℝ, ‖x + Complex.exp (t * Complex.I) • y‖^2 = N (p.toReal/2)
      (‖x 0‖^2+‖y 0‖^2+2*‖x 0‖*‖y 0‖*cos (t-c)) (‖x 1‖^2+‖y 1‖^2+2*‖x 1‖*‖y 1‖*cos (t-d)) := by
    intro t; rw [nsq p hp0, ← hc, ← hd]; simp
  unfold circ
  simp only [e]
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (N_int' hr0 hr (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) c d)
  rw [const_eq hp0]
  have m := N_add_ge hr0 hr (sq_nonneg ‖x 0‖) (sq_nonneg ‖x 1‖) (sq_nonneg ‖y 0‖) (sq_nonneg ‖y 1‖)
  rw [← nsq p hp0, ← nsq p hp0] at m
  calc _ = 2*π * B p.toReal * (‖x‖^2+‖y‖^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left m (B_nonneg hp0)

/-- For `1 ≤ p ≤ 2` the number `B p` is the smallest circular quotient of complex `ℓ_p²`. -/
theorem lower (p : ℝ≥0∞) [h1 : Fact (1 ≤ p)] (h2 : p ≤ 2) :
    IsLeast (quot (PiLp p (fun _ : Fin 2 => ℂ))) (B p.toReal) := by
  have ht : p ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) h2
  have hp : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono (by norm_num) h2
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (by have := h1.out; intro h; simp [h] at this) ht
  refine ⟨hadamard_mem p hp0, ?_⟩
  rintro q ⟨x, y, hne, rfl⟩
  rw [le_div_iff₀ (denom_pos hne)]
  exact circ_ge p hp0 hp x y

/-! ## The constants as supremum and infimum -/

/-- `U(X)`, the upper circular von Neumann–Jordan constant, (2.2) -/
noncomputable def upperConst (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] : ℝ := sSup (quot X)

/-- `L(X)`, the lower circular von Neumann–Jordan constant, (2.3) -/
noncomputable def lowerConst (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] : ℝ := sInf (quot X)

theorem upper_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] (h2 : 2 ≤ p) (ht : p ≠ ⊤) :
    upperConst (PiLp p (fun _ : Fin 2 => ℂ)) = B p.toReal := (upper p h2 ht).csSup_eq

theorem lower_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] (h2 : p ≤ 2) :
    lowerConst (PiLp p (fun _ : Fin 2 => ℂ)) = B p.toReal := (lower p h2).csInf_eq

end OAMD.CircularNJ
