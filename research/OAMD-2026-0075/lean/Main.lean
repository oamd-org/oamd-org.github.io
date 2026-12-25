import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Two radii in the `ℓ₁`-sum of two complex inner product spaces

`E` and `F` are nonzero complex inner product spaces, `WithLp 1 (E × F)` is the space of pairs with
norm `‖x‖ + ‖y‖`. For unit vectors `u, v` let `M(ρ) = max_{|ζ|=1} ‖u + ρ ζ v‖`. Main results:
* `exists_unique_p`: the number `p` in `(0,1)` with `(1-p²)² = r²(2p²+tp-1)`;
* `two_radii`: for `0 < r < t` the largest value of `M(t)/M(r)` is `((1-p²)/r)√(1+t/p)`;
* `one_and_r`: the case `t = 1`;
* `dwc_sum`, `dwc_sum_eq`: the circular Dunkl-Williams constant of H. Li, Y. Zhao, Y. Li,
  arXiv:2612.38658v1, formula (1), and that it is attained.
-/

open Complex

namespace OAMD.TwoRadii

/-! ### Real-variable core -/

/-- Purely real final step. `P,R` are the two pairings at radius one, `m` bounds radius `s`. -/
lemma real_core {P R s m : ℝ} (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (hR0 : 0 ≤ R) (hR1 : R ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hm : 1 ≤ m) (h1 : P + s * R ≤ m)
    (h2 : s * P ≤ 1 - P ^ 2 → 0 < 1 - P ^ 2 →
      (1 - P ^ 2) + (s * R) ^ 2 ≤ (1 - P ^ 2) * m ^ 2) :
    ((1 + s) * (P + R)) ^ 2 ≤ (1 + P) ^ 2 * (2 - P ^ 2) * m ^ 2 := by
  have hk0 : 0 ≤ 1 - P ^ 2 := by nlinarith
  rcases le_total (1 - P ^ 2) (s * P) with hc | hc
  · -- the pairing itself is enough
    have a1 : (1 + s) * (P + R) * (P + s) ≤ (1 + s) * (1 + P) * (P + s * R) := by
      have : 0 ≤ (1 + s) * (P * ((1 - R) * (1 - s))) := by
        have := sub_nonneg.2 hR1; have := sub_nonneg.2 hs1; positivity
      nlinarith
    have a2 : 1 + s ≤ (1 + P - P ^ 2) * (P + s) := by
      nlinarith [mul_nonneg hP0 (sub_nonneg.2 hP1), mul_nonneg (sub_nonneg.2 hP1) (sub_nonneg.2 hc)]
    have hPs : 0 < P + s := by
      by_contra hcon
      have : P = 0 := by linarith
      subst this; have : s = 0 := by linarith
      subst this; norm_num at hc
    have a3 : (1 + s) * (P + R) ≤ (1 + P) * (1 + P - P ^ 2) * (P + s * R) := by
      have hnn : 0 ≤ (1 + P) * (P + s * R) := by positivity
      have : (1 + s) * (P + R) * (P + s) ≤ (1 + P) * (1 + P - P ^ 2) * (P + s * R) * (P + s) := by
        calc _ ≤ _ := a1
          _ = (1 + s) * ((1 + P) * (P + s * R)) := by ring
          _ ≤ (1 + P - P ^ 2) * (P + s) * ((1 + P) * (P + s * R)) :=
            mul_le_mul_of_nonneg_right a2 hnn
          _ = _ := by ring
      exact le_of_mul_le_mul_right this hPs
    have a4 : (1 + P - P ^ 2) ^ 2 ≤ 2 - P ^ 2 := by
      nlinarith [mul_nonneg hk0 (sq_nonneg (1 - P))]
    have hq : 0 ≤ 1 + P - P ^ 2 := by linarith
    have a5 : (1 + s) * (P + R) ≤ (1 + P) * (1 + P - P ^ 2) * m :=
      a3.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    calc ((1 + s) * (P + R)) ^ 2 ≤ ((1 + P) * (1 + P - P ^ 2) * m) ^ 2 :=
          pow_le_pow_left₀ (by positivity) a5 2
      _ = (1 + P - P ^ 2) ^ 2 * ((1 + P) ^ 2 * m ^ 2) := by ring
      _ ≤ (2 - P ^ 2) * ((1 + P) ^ 2 * m ^ 2) := mul_le_mul_of_nonneg_right a4 (by positivity)
      _ = _ := by ring
  · rcases hk0.eq_or_lt with hk | hk
    · have hP : P = 1 := by nlinarith
      subst hP
      have hs : s = 0 := by nlinarith
      subst hs
      have : (1 + R) ^ 2 ≤ 4 := by nlinarith
      nlinarith
    · have h3 := h2 hc hk
      set k := 1 - P ^ 2 with hkdef
      have b1 : (P + R) ^ 2 * (k + s ^ 2) ≤ (1 + P) ^ 2 * (k + (s * R) ^ 2) := by
        have e : (1 + P) ^ 2 * (k + (s * R) ^ 2) - (P + R) ^ 2 * (k + s ^ 2)
            = (1 - R) * ((k - s ^ 2 * P) * (2 * P + 1 + R) + s ^ 2 * P * ((1 + P) * (1 - R))) := by
          ring
        have c1 : 0 ≤ k - s ^ 2 * P := by nlinarith [mul_nonneg hs0 hP0]
        have c2 := sub_nonneg.2 hR1
        have : 0 ≤ (1 - R) * ((k - s ^ 2 * P) * (2 * P + 1 + R)
            + s ^ 2 * P * ((1 + P) * (1 - R))) := by positivity
        linarith
      have b2 : (1 + s) ^ 2 * k ≤ (1 + k) * (k + s ^ 2) := by nlinarith [sq_nonneg (s - k)]
      have hks : 0 < k * (k + s ^ 2) := by positivity
      have b3 : ((1 + s) * (P + R)) ^ 2 * (k * (k + s ^ 2))
          ≤ (1 + P) ^ 2 * (2 - P ^ 2) * m ^ 2 * (k * (k + s ^ 2)) := by
        calc ((1 + s) * (P + R)) ^ 2 * (k * (k + s ^ 2))
            = ((1 + s) ^ 2 * k) * ((P + R) ^ 2 * (k + s ^ 2)) := by ring
          _ ≤ ((1 + k) * (k + s ^ 2)) * ((1 + P) ^ 2 * (k + (s * R) ^ 2)) :=
              mul_le_mul b2 b1 (by positivity) (by positivity)
          _ ≤ ((1 + k) * (k + s ^ 2)) * ((1 + P) ^ 2 * (k * m ^ 2)) := by gcongr
          _ = _ := by rw [hkdef]; ring
      exact le_of_mul_le_mul_right b3 hks

/-- The maximiser `d = (√17 - 1)/4` and the value. -/
noncomputable def d : ℝ := (Real.sqrt 17 - 1) / 4

lemma d_eq : 2 * d ^ 2 + d - 2 = 0 := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num)
  unfold d; nlinarith

lemma d_lo : 3 / 4 < d := by
  have : (4 : ℝ) < Real.sqrt 17 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  unfold d; linarith

lemma d_hi : d < 4 / 5 := by nlinarith [d_eq, d_lo]

/-- The value `(1+d)√(2-d²)`. -/
noncomputable def val : ℝ := (1 + d) * Real.sqrt (2 - d ^ 2)

lemma val_pos : 0 < val := by
  have := d_lo; have := d_hi
  exact mul_pos (by linarith) (Real.sqrt_pos.2 (by nlinarith))

lemma val_sq : val ^ 2 = (1 + d) ^ 2 * (2 - d ^ 2) := by
  have := d_lo; have := d_hi
  rw [val, mul_pow, Real.sq_sqrt (by nlinarith)]

lemma one_var {P : ℝ} (hP0 : 0 ≤ P) : (1 + P) ^ 2 * (2 - P ^ 2) ≤ val ^ 2 := by
  rw [val_sq]
  have h := d_eq; have := d_lo
  have e : (1 + d) ^ 2 * (2 - d ^ 2) - (1 + P) ^ 2 * (2 - P ^ 2)
      = (P - d) ^ 2 * (P ^ 2 + 2 * (1 + d) * P + 3 * d ^ 2 + 4 * d - 1)
        + 2 * (P - d) * (1 + d) * (2 * d ^ 2 + d - 2) := by ring
  rw [h] at e
  have : 0 ≤ (P - d) ^ 2 * (P ^ 2 + 2 * (1 + d) * P + 3 * d ^ 2 + 4 * d - 1) := by
    apply mul_nonneg (sq_nonneg _); nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 + d) hP0]
  linarith

/-- The number `p`: existence and uniqueness. -/
theorem exists_unique_p {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    ∃! p : ℝ, 0 < p ∧ p < 1 ∧ (1 - p ^ 2) ^ 2 = r ^ 2 * (2 * p ^ 2 + t * p - 1) := by
  have hr2 : 0 < r ^ 2 := by positivity
  have hcont : ContinuousOn (fun x : ℝ => (1 - x ^ 2) ^ 2 - r ^ 2 * (2 * x ^ 2 + t * x - 1))
      (Set.Icc 0 1) := by fun_prop
  have hiv := intermediate_value_Ioo' (zero_le_one' ℝ) hcont
  have hmem : (0 : ℝ) ∈ Set.Ioo ((1 - (1 : ℝ) ^ 2) ^ 2 - r ^ 2 * (2 * (1 : ℝ) ^ 2 + t * 1 - 1))
      ((1 - (0 : ℝ) ^ 2) ^ 2 - r ^ 2 * (2 * (0 : ℝ) ^ 2 + t * 0 - 1)) := by
    constructor
    · nlinarith [mul_pos hr2 ht]
    · nlinarith
  obtain ⟨p, ⟨h0, h1⟩, hp⟩ := hiv hmem
  have hp' : (1 - p ^ 2) ^ 2 = r ^ 2 * (2 * p ^ 2 + t * p - 1) := by
    have : (1 - p ^ 2) ^ 2 - r ^ 2 * (2 * p ^ 2 + t * p - 1) = 0 := hp
    linarith
  have mono : ∀ x y : ℝ, 0 < x → x < y → y < 1 →
      (1 - x ^ 2) ^ 2 = r ^ 2 * (2 * x ^ 2 + t * x - 1) →
      (1 - y ^ 2) ^ 2 = r ^ 2 * (2 * y ^ 2 + t * y - 1) → False := by
    intro x y hx hxy hy ex ey
    have a1 : x ^ 2 < y ^ 2 := by nlinarith
    have a2 : y ^ 2 < 1 := by nlinarith
    have a3 : (1 - y ^ 2) ^ 2 < (1 - x ^ 2) ^ 2 := by nlinarith
    have a4 : 2 * x ^ 2 + t * x - 1 < 2 * y ^ 2 + t * y - 1 := by nlinarith
    have a5 := mul_lt_mul_of_pos_left a4 hr2
    linarith
  refine ⟨p, ⟨h0, h1, hp'⟩, ?_⟩
  rintro q ⟨q0, q1, hq⟩
  rcases lt_trichotomy q p with h | h | h
  · exact (mono q p q0 h h1 hq hp').elim
  · exact h
  · exact (mono p q h0 h q1 hp' hq).elim

/-- The largest quotient `((1-p²)/r)√(1+t/p)`. -/
noncomputable def phi (r t p : ℝ) : ℝ := (1 - p ^ 2) / r * Real.sqrt (1 + t / p)

lemma phi_nonneg {r t p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) : 0 ≤ phi r t p := by
  have : 0 ≤ 1 - p ^ 2 := by nlinarith
  unfold phi; positivity

lemma phi_sq {r t p : ℝ} (hr : 0 < r) (ht : 0 < t) (hp0 : 0 < p) :
    r ^ 2 * p * phi r t p ^ 2 = (1 - p ^ 2) ^ 2 * (p + t) := by
  have h : 0 ≤ 1 + t / p := by positivity
  rw [phi, mul_pow, Real.sq_sqrt h]
  field_simp

/-- One inequality in `P`; the difference of the two sides has the double root `P = p`. -/
lemma one_ineq {r t p P : ℝ} (hr : 0 < r) (ht : 0 < t) (hp0 : 0 < p)
    (hp : (1 - p ^ 2) ^ 2 = r ^ 2 * (2 * p ^ 2 + t * p - 1)) (hP0 : 0 ≤ P) :
    (P + t) ^ 2 * (1 - P ^ 2) ≤ phi r t p ^ 2 * ((1 - P ^ 2) + r ^ 2) := by
  have hs := phi_sq (r := r) hr ht hp0
  have hpos : 0 < r ^ 2 * p := by positivity
  have e : (1 - p ^ 2) ^ 2 * (p + t) * ((1 - P ^ 2) + r ^ 2)
      - r ^ 2 * p * ((P + t) ^ 2 * (1 - P ^ 2))
      = r ^ 2 * ((P - p) ^ 2 * (p * P ^ 2 + 2 * p * (p + t) * P + t + t * p ^ 2 + p ^ 3)) := by
    linear_combination (p + t) * (1 - P ^ 2) * hp
  have g : 0 ≤ r ^ 2 * ((P - p) ^ 2 * (p * P ^ 2 + 2 * p * (p + t) * P + t + t * p ^ 2 + p ^ 3)) := by
    positivity
  refine le_of_mul_le_mul_left ?_ hpos
  calc r ^ 2 * p * ((P + t) ^ 2 * (1 - P ^ 2))
      ≤ (1 - p ^ 2) ^ 2 * (p + t) * ((1 - P ^ 2) + r ^ 2) := by linarith
    _ = r ^ 2 * p * (phi r t p ^ 2 * ((1 - P ^ 2) + r ^ 2)) := by rw [← hs]; ring

lemma one_eq {r t p : ℝ} (hr : 0 < r) (ht : 0 < t) (hp0 : 0 < p)
    (hp : (1 - p ^ 2) ^ 2 = r ^ 2 * (2 * p ^ 2 + t * p - 1)) :
    phi r t p ^ 2 * ((1 - p ^ 2) + r ^ 2) = (p + t) ^ 2 * (1 - p ^ 2) := by
  have hs := phi_sq (r := r) hr ht hp0
  have hpos : r ^ 2 * p ≠ 0 := by positivity
  apply mul_left_cancel₀ hpos
  calc r ^ 2 * p * (phi r t p ^ 2 * ((1 - p ^ 2) + r ^ 2))
      = (r ^ 2 * p * phi r t p ^ 2) * ((1 - p ^ 2) + r ^ 2) := by ring
    _ = (1 - p ^ 2) ^ 2 * (p + t) * ((1 - p ^ 2) + r ^ 2) := by rw [hs]
    _ = r ^ 2 * p * ((p + t) ^ 2 * (1 - p ^ 2)) := by
      linear_combination (p + t) * (1 - p ^ 2) * hp

/-- From the two numbers `P, R` to the bound at two radii. -/
lemma two_radii_core {r t p P R m : ℝ} (hr : 0 < r) (hrt : r < t) (hp0 : 0 < p) (hp1 : p < 1)
    (hp : (1 - p ^ 2) ^ 2 = r ^ 2 * (2 * p ^ 2 + t * p - 1))
    (hP0 : 0 ≤ P) (hR0 : 0 ≤ R) (hR1 : R ≤ 1) (hm : 0 ≤ m) (h1 : P + r * R ≤ m)
    (h2 : r * P ≤ 1 - P ^ 2 → 0 < 1 - P ^ 2 →
      (1 - P ^ 2) + (r * R) ^ 2 ≤ (1 - P ^ 2) * m ^ 2) :
    P + t * R ≤ phi r t p * m := by
  have ht : 0 < t := hr.trans hrt
  have hf0 : 0 ≤ phi r t p := phi_nonneg hr hp0 hp1
  have caseB : 1 - P ^ 2 ≤ r * P → P + t * R ≤ phi r t p * m := by
    intro hc
    -- the root `x` of `x² + r x = 1`
    obtain ⟨x, hx0, hx⟩ : ∃ x : ℝ, 0 < x ∧ x ^ 2 + r * x = 1 := by
      have hq := Real.sq_sqrt (show (0 : ℝ) ≤ r ^ 2 + 4 by positivity)
      have hlt : r < Real.sqrt (r ^ 2 + 4) := Real.lt_sqrt_of_sq_lt (by linarith)
      exact ⟨(Real.sqrt (r ^ 2 + 4) - r) / 2, by linarith, by nlinarith⟩
    have hxP : x ≤ P := by
      by_contra hcon
      have hcon := not_le.1 hcon
      nlinarith [mul_pos hr (sub_pos.2 hcon)]
    have hK := one_ineq (P := x) hr ht hp0 hp hx0.le
    have hk1 : 1 - x ^ 2 = r * x := by linarith
    rw [hk1] at hK
    have hK2 : ((x + t) * x) ^ 2 ≤ phi r t p ^ 2 := by
      have a1 := mul_le_mul_of_nonneg_left hK hx0.le
      have a2 : x * (phi r t p ^ 2 * (r * x + r ^ 2)) = r * phi r t p ^ 2 := by
        linear_combination (r * phi r t p ^ 2) * hx
      have a3 : x * ((x + t) ^ 2 * (r * x)) = r * ((x + t) * x) ^ 2 := by ring
      rw [a2, a3] at a1
      exact le_of_mul_le_mul_left a1 hr
    have hK3 : (x + t) * x ≤ phi r t p := le_of_sq_le_sq hK2 hf0
    have hPr : 0 < P + r := by linarith
    have hS : 0 ≤ P + r * R := by positivity
    have c1 : (P + t * R) * (P + r) ≤ (P + t) * (P + r * R) := by
      nlinarith [mul_nonneg hP0 (mul_nonneg (sub_nonneg.2 hrt.le) (sub_nonneg.2 hR1))]
    have c2 : P + t ≤ (x + t) * x * (P + r) := by
      have : (P + t) * (x + r) ≤ (x + t) * (P + r) := by
        nlinarith [mul_nonneg (sub_nonneg.2 hrt.le) (sub_nonneg.2 hxP)]
      have h3 := mul_le_mul_of_nonneg_left this hx0.le
      have h4 : x * ((P + t) * (x + r)) = P + t := by linear_combination (P + t) * hx
      linarith
    have c3 : (P + t * R) * (P + r) ≤ ((x + t) * x * (P + r * R)) * (P + r) := by
      refine c1.trans ((mul_le_mul_of_nonneg_right c2 hS).trans (le_of_eq ?_)); ring
    have c4 := le_of_mul_le_mul_right c3 hPr
    exact c4.trans (mul_le_mul hK3 h1 hS hf0)
  rcases le_total (1 - P ^ 2) (r * P) with hc | hc
  · exact caseB hc
  have hk0 : 0 ≤ 1 - P ^ 2 := by nlinarith
  rcases hk0.eq_or_lt with hk | hk
  · exact caseB (by rw [← hk]; positivity)
  have h3 := h2 hc hk
  have hK := one_ineq (P := P) hr ht hp0 hp hP0
  set k := 1 - P ^ 2 with hkdef
  have b1 : (P + t * R) ^ 2 * (k + r ^ 2) ≤ (P + t) ^ 2 * (k + (r * R) ^ 2) := by
    have e : (P + t) ^ 2 * (k + (r * R) ^ 2) - (P + t * R) ^ 2 * (k + r ^ 2)
        = (1 - R) * (2 * P * (k * t - r ^ 2 * P) + t * (1 + R) * (k * t - r ^ 2 * P)
          + r ^ 2 * P * (P * (1 - R) + t * (1 - R))) := by ring
    have c1 : 0 ≤ k * t - r ^ 2 * P := by
      nlinarith [mul_le_mul_of_nonneg_right hc hr.le, mul_nonneg hk0 (sub_nonneg.2 hrt.le)]
    have c2 := sub_nonneg.2 hR1
    have : 0 ≤ (1 - R) * (2 * P * (k * t - r ^ 2 * P) + t * (1 + R) * (k * t - r ^ 2 * P)
          + r ^ 2 * P * (P * (1 - R) + t * (1 - R))) := by positivity
    linarith
  have hks : 0 < k * (k + r ^ 2) := by positivity
  have b3 : (P + t * R) ^ 2 * (k * (k + r ^ 2)) ≤ (phi r t p * m) ^ 2 * (k * (k + r ^ 2)) := by
    calc (P + t * R) ^ 2 * (k * (k + r ^ 2)) = k * ((P + t * R) ^ 2 * (k + r ^ 2)) := by ring
      _ ≤ k * ((P + t) ^ 2 * (k + (r * R) ^ 2)) := mul_le_mul_of_nonneg_left b1 hk0
      _ = ((P + t) ^ 2 * k) * (k + (r * R) ^ 2) := by ring
      _ ≤ (phi r t p ^ 2 * (k + r ^ 2)) * (k * m ^ 2) :=
          mul_le_mul hK h3 (by positivity) (by positivity)
      _ = _ := by ring
  exact le_of_sq_le_sq (le_of_mul_le_mul_right b3 hks) (mul_nonneg hf0 hm)

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-! ### Phases and interpolation -/

lemma align (X Y : ℂ) : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ‖X + ζ * Y‖ = ‖X‖ + ‖Y‖ := by
  by_cases hX : X = 0
  · exact ⟨1, by simp, by simp [hX]⟩
  by_cases hY : Y = 0
  · exact ⟨1, by simp, by simp [hY]⟩
  have hx : (‖X‖ : ℂ) ≠ 0 := by simpa using hX
  have hy : (‖Y‖ : ℂ) ≠ 0 := by simpa using hY
  refine ⟨(X / ‖X‖) * (‖Y‖ / Y), by simp [hX, hY], ?_⟩
  have : X + (X / ‖X‖) * (‖Y‖ / Y) * Y = (X / ‖X‖) * ((‖X‖ + ‖Y‖ : ℝ) : ℂ) := by
    push_cast; field_simp
  rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simp [hX]

lemma unphase (z : ℂ) : ∃ η : ℂ, ‖η‖ = 1 ∧ η * z = (‖z‖ : ℂ) := by
  by_cases h : z = 0
  · exact ⟨1, by simp, by simp [h]⟩
  have hz : (‖z‖ : ℂ) ≠ 0 := by simpa using h
  exact ⟨‖z‖ / z, by simp [h], by field_simp⟩

lemma norm_sq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-- One phase makes the real parts of two complex numbers equal and nonnegative. -/
lemma common_phase (z₁ z₂ : ℂ) :
    ∃ μ : ℂ, ‖μ‖ = 1 ∧ (μ * z₁).re = (μ * z₂).re ∧ 0 ≤ (μ * z₁).re := by
  obtain ⟨η, hη, h⟩ := unphase (z₁ - z₂)
  have e : (I * η * z₁).re = (I * η * z₂).re := by
    have : I * η * z₁ - I * η * z₂ = I * (‖z₁ - z₂‖ : ℂ) := by rw [← h]; ring
    have h2 := congrArg Complex.re this
    rw [Complex.sub_re] at h2
    have h3 : (I * (‖z₁ - z₂‖ : ℂ)).re = 0 := by simp
    linarith
  rcases le_total 0 (I * η * z₁).re with h0 | h0
  · exact ⟨I * η, by simp [hη], e, h0⟩
  · refine ⟨-(I * η), by simp [hη], ?_, ?_⟩
    · rw [neg_mul, neg_mul, Complex.neg_re, Complex.neg_re, e]
    · rw [neg_mul, Complex.neg_re]; linarith

/-- Scalar part of the interpolation. -/
lemma scalar_interp (A B : ℂ) {c s : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ∃ α β : ℝ, α ^ 2 + 2 * α * β * c + β ^ 2 = 1 ∧ (α + β * c) ^ 2 = 1 - s ^ 2 * (1 - c ^ 2) ∧
      β ^ 2 = s ^ 2 ∧ (s * ‖B‖) ^ 2 ≤ ‖(α : ℂ) * A + β * B‖ ^ 2 := by
  have hc2 : c ^ 2 ≤ 1 := by nlinarith
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have hS : 0 ≤ 1 - s ^ 2 * (1 - c ^ 2) := by nlinarith [sq_nonneg s, sq_nonneg c]
  set g := Real.sqrt (1 - s ^ 2 * (1 - c ^ 2))
  have hg0 : 0 ≤ g := Real.sqrt_nonneg _
  have hg2 : g ^ 2 = 1 - s ^ 2 * (1 - c ^ 2) := Real.sq_sqrt hS
  have hgc : s * c ≤ g := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  set J := A.re * (B.re - c * A.re) + A.im * (B.im - c * A.im) with hJ
  have main : ∀ σ : ℝ, σ ^ 2 = 1 → J ≤ σ * J → 0 ≤ σ * J →
      ∃ α β : ℝ, α ^ 2 + 2 * α * β * c + β ^ 2 = 1 ∧ (α + β * c) ^ 2 = 1 - s ^ 2 * (1 - c ^ 2) ∧
      β ^ 2 = s ^ 2 ∧ (s * ‖B‖) ^ 2 ≤ ‖(α : ℂ) * A + β * B‖ ^ 2 := by
    intro σ hσ hle hpos
    have hβ : (σ * s) ^ 2 = s ^ 2 := by rw [mul_pow, hσ, one_mul]
    refine ⟨g - σ * s * c, σ * s, ?_, ?_, hβ, ?_⟩
    · linear_combination hg2 + (1 - c ^ 2) * hβ
    · linear_combination hg2
    · rw [mul_pow, norm_sq_re_im, norm_sq_re_im]
      simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]
      have r1 : ((g - σ * s * c) * A.re - 0 * A.im + (σ * s * B.re - 0 * B.im)) ^ 2
          + ((g - σ * s * c) * A.im + 0 * A.re + (σ * s * B.im + 0 * B.re)) ^ 2
          = g ^ 2 * (A.re ^ 2 + A.im ^ 2)
            + (σ * s) ^ 2 * ((B.re - c * A.re) ^ 2 + (B.im - c * A.im) ^ 2)
            + 2 * g * s * (σ * J) := by rw [hJ]; ring
      have r2 : s ^ 2 * (B.re ^ 2 + B.im ^ 2)
          = (s * c) ^ 2 * (A.re ^ 2 + A.im ^ 2)
            + s ^ 2 * ((B.re - c * A.re) ^ 2 + (B.im - c * A.im) ^ 2)
            + 2 * (s * c) * s * J := by rw [hJ]; ring
      rw [r1, r2, hβ]
      have g1 : (s * c) ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ (mul_nonneg h0 hc0) hgc 2
      have g2 := mul_le_mul_of_nonneg_right g1 (show 0 ≤ A.re ^ 2 + A.im ^ 2 by positivity)
      have g3 : (s * c) * J ≤ g * (σ * J) :=
        (mul_le_mul_of_nonneg_left hle (mul_nonneg h0 hc0)).trans
          (mul_le_mul_of_nonneg_right hgc hpos)
      have g4 := mul_le_mul_of_nonneg_left g3 h0
      linarith
  rcases le_total 0 J with h | h
  · exact main 1 (by norm_num) (by linarith) (by linarith)
  · exact main (-1) (by norm_num) (by linarith) (by linarith)

section spaces
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

lemma inner_self_one {e : E} (h : ‖e‖ = 1) : ⟪e, e⟫ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, h]; simp

lemma exists_unit [Nontrivial E] : ∃ e : E, ‖e‖ = 1 := by
  obtain ⟨y, hy⟩ := exists_ne (0 : E)
  have : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  exact ⟨((‖y‖ : ℂ))⁻¹ • y, by rw [norm_smul, norm_inv, Complex.norm_real, norm_norm]; field_simp⟩

/-- Every vector is its norm times a unit vector. -/
lemma unit_dir [Nontrivial E] (x : E) : ∃ e : E, ‖e‖ = 1 ∧ x = (‖x‖ : ℂ) • e := by
  by_cases h : x = 0
  · obtain ⟨e, he⟩ := exists_unit (E := E)
    exact ⟨e, he, by simp [h]⟩
  have hx : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 h
  have hx' : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast hx
  refine ⟨((‖x‖ : ℂ))⁻¹ • x, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm]; field_simp
  · rw [smul_smul, mul_inv_cancel₀ hx', one_smul]

lemma norm_comb {e f : E} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) {c : ℝ} (hc : (⟪f, e⟫).re = c)
    {α β : ℝ} (h : α ^ 2 + 2 * α * β * c + β ^ 2 = 1) : ‖(α : ℂ) • e + (β : ℂ) • f‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, @norm_add_sq ℂ, norm_smul, norm_smul, he, hf,
    Complex.norm_real, Complex.norm_real, inner_smul_left, inner_smul_right]
  have hc' : (⟪e, f⟫).re = c := by
    rw [← hc]; exact inner_re_symm (𝕜 := ℂ) e f
  simp only [mul_one, Real.norm_eq_abs, sq_abs, one_pow, Complex.conj_ofReal]
  have : RCLike.re ((α : ℂ) * ((β : ℂ) * ⟪e, f⟫)) = α * (β * c) := by
    rw [← hc']; simp
  rw [this]; linarith

/-- Interpolation between the directions of `u` and a given pair of unit vectors. -/
lemma interp {e₁ f₁ v₁ : E} {e₂ f₂ v₂ : F} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (hf₁ : ‖f₁‖ = 1) (hf₂ : ‖f₂‖ = 1) {a b : ℝ} (hab : a + b = 1)
    {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : ∃ q₁ : E, ∃ q₂ : F, ‖q₁‖ = 1 ∧ ‖q₂‖ = 1 ∧
      1 - (1 - ‖(a : ℂ) * ⟪f₁, e₁⟫ + b * ⟪f₂, e₂⟫‖ ^ 2) * s ^ 2
        ≤ ‖(a : ℂ) * ⟪q₁, e₁⟫ + b * ⟪q₂, e₂⟫‖ ^ 2 ∧
      (s * ‖⟪f₁, v₁⟫ + ⟪f₂, v₂⟫‖) ^ 2 ≤ ‖⟪q₁, v₁⟫ + ⟪q₂, v₂⟫‖ ^ 2 := by
  obtain ⟨μ, hμ, hre, hpos⟩ := common_phase ⟪f₁, e₁⟫ ⟪f₂, e₂⟫
  set c := (μ * ⟪f₁, e₁⟫).re with hc
  have hc1 : c ≤ 1 := by
    calc c ≤ ‖μ * ⟪f₁, e₁⟫‖ := Complex.re_le_norm _
      _ = ‖⟪f₁, e₁⟫‖ := by rw [norm_mul, hμ, one_mul]
      _ ≤ ‖f₁‖ * ‖e₁‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [hf₁, he₁, one_mul]
  obtain ⟨α, β, i1, i2, i3, i4⟩ := scalar_interp (⟪e₁, v₁⟫ + ⟪e₂, v₂⟫)
    (μ * (⟪f₁, v₁⟫ + ⟪f₂, v₂⟫)) hpos hc1 h0 h1
  have hμ' : ‖(starRingEnd ℂ) μ‖ = 1 := by rw [RCLike.norm_conj, hμ]
  have g₁ : ∀ x : E, ⟪(starRingEnd ℂ) μ • f₁, x⟫ = μ * ⟪f₁, x⟫ := fun x => by
    rw [inner_smul_left, Complex.conj_conj]
  have g₂ : ∀ x : F, ⟪(starRingEnd ℂ) μ • f₂, x⟫ = μ * ⟪f₂, x⟫ := fun x => by
    rw [inner_smul_left, Complex.conj_conj]
  have k₁ : ∀ x : E, ⟪(α : ℂ) • e₁ + (β : ℂ) • ((starRingEnd ℂ) μ • f₁), x⟫
      = α * ⟪e₁, x⟫ + β * (μ * ⟪f₁, x⟫) := fun x => by
    rw [inner_add_left, inner_smul_left, inner_smul_left, g₁, Complex.conj_ofReal,
      Complex.conj_ofReal]
  have k₂ : ∀ x : F, ⟪(α : ℂ) • e₂ + (β : ℂ) • ((starRingEnd ℂ) μ • f₂), x⟫
      = α * ⟪e₂, x⟫ + β * (μ * ⟪f₂, x⟫) := fun x => by
    rw [inner_add_left, inner_smul_left, inner_smul_left, g₂, Complex.conj_ofReal,
      Complex.conj_ofReal]
  refine ⟨(α : ℂ) • e₁ + (β : ℂ) • ((starRingEnd ℂ) μ • f₁),
    (α : ℂ) • e₂ + (β : ℂ) • ((starRingEnd ℂ) μ • f₂), ?_, ?_, ?_, ?_⟩
  · exact norm_comb he₁ (by rw [norm_smul, hμ', hf₁, one_mul]) (by rw [g₁]) i1
  · exact norm_comb he₂ (by rw [norm_smul, hμ', hf₂, one_mul]) (by rw [g₂, ← hre]) i1
  · rw [k₁, k₂, inner_self_one he₁, inner_self_one he₂]
    set z := (a : ℂ) * (μ * ⟪f₁, e₁⟫) + b * (μ * ⟪f₂, e₂⟫) with hz
    have hzP : ‖(a : ℂ) * ⟪f₁, e₁⟫ + b * ⟪f₂, e₂⟫‖ = ‖z‖ := by
      have : z = μ * ((a : ℂ) * ⟪f₁, e₁⟫ + b * ⟪f₂, e₂⟫) := by rw [hz]; ring
      rw [this, norm_mul, hμ, one_mul]
    have hzre : z.re = c := by
      have : z.re = a * (μ * ⟪f₁, e₁⟫).re + b * (μ * ⟪f₂, e₂⟫).re := by
        rw [hz, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      rw [this, ← hre, ← hc, ← add_mul, hab, one_mul]
    have hsum : (a : ℂ) * (α * 1 + β * (μ * ⟪f₁, e₁⟫)) + b * (α * 1 + β * (μ * ⟪f₂, e₂⟫))
        = (α : ℂ) + β * z := by
      have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
      rw [hz]; linear_combination (α : ℂ) * hab'
    rw [hsum, hzP, norm_sq_re_im, norm_sq_re_im, hzre]
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, hzre]
    apply le_of_eq
    linear_combination (-1 : ℝ) * i2 - z.im ^ 2 * i3
  · rw [k₁, k₂]
    have e : (α : ℂ) * ⟪e₁, v₁⟫ + β * (μ * ⟪f₁, v₁⟫) + (α * ⟪e₂, v₂⟫ + β * (μ * ⟪f₂, v₂⟫))
        = α * (⟪e₁, v₁⟫ + ⟪e₂, v₂⟫) + β * (μ * (⟪f₁, v₁⟫ + ⟪f₂, v₂⟫)) := by ring
    rw [e]
    rwa [norm_mul, hμ, one_mul] at i4

/-- Pairing: a bound for all rotations bounds every pair of functionals. -/
lemma pairing {x₁ v₁ : E} {x₂ v₂ : F} {s m : ℝ} (hs : 0 ≤ s)
    (H : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖x₁ + ((s : ℂ) * ζ) • v₁‖ + ‖x₂ + ((s : ℂ) * ζ) • v₂‖ ≤ m)
    {q₁ : E} {q₂ : F} (h₁ : ‖q₁‖ = 1) (h₂ : ‖q₂‖ = 1) :
    ‖⟪q₁, x₁⟫ + ⟪q₂, x₂⟫‖ + s * ‖⟪q₁, v₁⟫ + ⟪q₂, v₂⟫‖ ≤ m := by
  obtain ⟨ζ, hζ, h⟩ := align (⟪q₁, x₁⟫ + ⟪q₂, x₂⟫) (s * (⟪q₁, v₁⟫ + ⟪q₂, v₂⟫))
  have e1 : ‖(s : ℂ) * (⟪q₁, v₁⟫ + ⟪q₂, v₂⟫)‖ = s * ‖⟪q₁, v₁⟫ + ⟪q₂, v₂⟫‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs]
  rw [← e1, ← h]
  calc ‖⟪q₁, x₁⟫ + ⟪q₂, x₂⟫ + ζ * (s * (⟪q₁, v₁⟫ + ⟪q₂, v₂⟫))‖
      = ‖⟪q₁, x₁ + ((s : ℂ) * ζ) • v₁⟫ + ⟪q₂, x₂ + ((s : ℂ) * ζ) • v₂⟫‖ := by
        rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]; congr 1; ring
    _ ≤ ‖q₁‖ * ‖x₁ + ((s : ℂ) * ζ) • v₁‖ + ‖q₂‖ * ‖x₂ + ((s : ℂ) * ζ) • v₂‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
    _ ≤ m := by rw [h₁, h₂, one_mul, one_mul]; exact H ζ hζ

/-- The two numbers `P, R` that belong to a rotation `ζ₀` at radius `T`, and what they satisfy
if `m` bounds the norm on the circle of radius `r`. -/
lemma two_numbers [Nontrivial E] [Nontrivial F] {x₁ v₁ : E} {x₂ v₂ : F}
    (hu : ‖x₁‖ + ‖x₂‖ = 1) (hv : ‖v₁‖ + ‖v₂‖ = 1) {r m T : ℝ} (hr : 0 ≤ r) (hT : 0 ≤ T)
    (H : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖x₁ + ((r : ℂ) * ζ) • v₁‖ + ‖x₂ + ((r : ℂ) * ζ) • v₂‖ ≤ m)
    {ζ₀ : ℂ} (hζ : ‖ζ₀‖ = 1) : ∃ P R : ℝ, 0 ≤ P ∧ P ≤ 1 ∧ 0 ≤ R ∧ R ≤ 1 ∧
      ‖x₁ + ((T : ℂ) * ζ₀) • v₁‖ + ‖x₂ + ((T : ℂ) * ζ₀) • v₂‖ ≤ P + T * R ∧ P + r * R ≤ m ∧
      (r * P ≤ 1 - P ^ 2 → 0 < 1 - P ^ 2 →
        (1 - P ^ 2) + (r * R) ^ 2 ≤ (1 - P ^ 2) * m ^ 2) := by
  obtain ⟨e₁, he₁, hx₁⟩ := unit_dir x₁
  obtain ⟨e₂, he₂, hx₂⟩ := unit_dir x₂
  obtain ⟨f₁, hf₁, hy₁⟩ := unit_dir (x₁ + ((T : ℂ) * ζ₀) • v₁)
  obtain ⟨f₂, hf₂, hy₂⟩ := unit_dir (x₂ + ((T : ℂ) * ζ₀) • v₂)
  have d₁ : ⟪f₁, x₁ + ((T : ℂ) * ζ₀) • v₁⟫ = (‖x₁ + ((T : ℂ) * ζ₀) • v₁‖ : ℂ) := by
    conv_lhs => rw [hy₁]
    rw [inner_smul_right, inner_self_one hf₁, mul_one]
  have d₂ : ⟪f₂, x₂ + ((T : ℂ) * ζ₀) • v₂⟫ = (‖x₂ + ((T : ℂ) * ζ₀) • v₂‖ : ℂ) := by
    conv_lhs => rw [hy₂]
    rw [inner_smul_right, inner_self_one hf₂, mul_one]
  have w₁ : ∀ q : E, ⟪q, x₁⟫ = (‖x₁‖ : ℂ) * ⟪q, e₁⟫ := fun q => by
    conv_lhs => rw [hx₁]
    rw [inner_smul_right]
  have w₂ : ∀ q : F, ⟪q, x₂⟫ = (‖x₂‖ : ℂ) * ⟪q, e₂⟫ := fun q => by
    conv_lhs => rw [hx₂]
    rw [inner_smul_right]
  set P := ‖⟪f₁, x₁⟫ + ⟪f₂, x₂⟫‖ with hP
  set R := ‖⟪f₁, v₁⟫ + ⟪f₂, v₂⟫‖ with hR
  have bd : ∀ (x : E) (y : F), ‖x‖ + ‖y‖ = 1 → ‖⟪f₁, x⟫ + ⟪f₂, y⟫‖ ≤ 1 := fun x y h => by
    refine (norm_add_le _ _).trans ?_
    have a := norm_inner_le_norm (𝕜 := ℂ) f₁ x
    have b := norm_inner_le_norm (𝕜 := ℂ) f₂ y
    rw [hf₁, one_mul] at a; rw [hf₂, one_mul] at b
    linarith
  have hP0 : 0 ≤ P := norm_nonneg _
  have hR0 : 0 ≤ R := norm_nonneg _
  have hP1 : P ≤ 1 := bd _ _ hu
  have hR1 : R ≤ 1 := bd _ _ hv
  refine ⟨P, R, hP0, hP1, hR0, hR1, ?_, pairing hr H hf₁ hf₂, ?_⟩
  · have e : ((‖x₁ + ((T : ℂ) * ζ₀) • v₁‖ + ‖x₂ + ((T : ℂ) * ζ₀) • v₂‖ : ℝ) : ℂ)
        = (⟪f₁, x₁⟫ + ⟪f₂, x₂⟫) + (T * ζ₀) * (⟪f₁, v₁⟫ + ⟪f₂, v₂⟫) := by
      push_cast
      rw [← d₁, ← d₂, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]; ring
    have e' := congrArg norm e
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at e'
    rw [e']
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_of_nonneg hT]
  · intro hc hk
    set k := 1 - P ^ 2 with hkdef
    set c := r * R with hcdef
    have hc0 : 0 ≤ c := mul_nonneg hr hR0
    have hkc : 0 < k * (k + c ^ 2) := by positivity
    set D := Real.sqrt (k * (k + c ^ 2)) with hD
    have hD0 : 0 < D := Real.sqrt_pos.2 hkc
    have hD2 : D ^ 2 = k * (k + c ^ 2) := Real.sq_sqrt hkc.le
    have hcD : c ≤ D := by
      apply Real.le_sqrt_of_sq_le
      have hcP : c * P ≤ k := by
        calc c * P = (r * P) * R := by rw [hcdef]; ring
          _ ≤ (r * P) * 1 := mul_le_mul_of_nonneg_left hR1 (mul_nonneg hr hP0)
          _ ≤ k := by linarith
      have : (c * P) ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ (mul_nonneg hc0 hP0) hcP 2
      have hPk : P ^ 2 = 1 - k := by rw [hkdef]; ring
      rw [mul_pow, hPk] at this
      nlinarith
    have ht0 : 0 ≤ c / D := div_nonneg hc0 hD0.le
    have ht1 : c / D ≤ 1 := (div_le_one hD0).2 hcD
    obtain ⟨q₁, q₂, t₁, t₂, i1, i2⟩ := interp (v₁ := v₁) (v₂ := v₂) he₁ he₂ hf₁ hf₂ hu ht0 ht1
    rw [← w₁, ← w₂, ← w₁, ← w₂] at i1
    have hdual := pairing hr H t₁ t₂
    have j1 : k / D ≤ ‖⟪q₁, x₁⟫ + ⟪q₂, x₂⟫‖ := by
      apply le_of_sq_le_sq ?_ (norm_nonneg _)
      refine le_trans (le_of_eq ?_) i1
      rw [← hP, ← hkdef, div_pow, div_pow]
      field_simp
      rw [hD2]; ring
    have j2 : c / D * R ≤ ‖⟪q₁, v₁⟫ + ⟪q₂, v₂⟫‖ := le_of_sq_le_sq i2 (norm_nonneg _)
    have j3 := mul_le_mul_of_nonneg_left j2 hr
    have j4 : (k + c ^ 2) / D ≤ m := by
      have : (k + c ^ 2) / D = k / D + r * (c / D * R) := by rw [hcdef]; ring
      linarith
    have j5 : k + c ^ 2 ≤ m * D := (div_le_iff₀ hD0).1 j4
    have j6 : (k + c ^ 2) ^ 2 ≤ (m * D) ^ 2 := pow_le_pow_left₀ (by positivity) j5 2
    rw [mul_pow m D, hD2] at j6
    have hpos : 0 < k + c ^ 2 := by positivity
    have : (k + c ^ 2) * (k + c ^ 2) ≤ (k * m ^ 2) * (k + c ^ 2) := by nlinarith
    exact le_of_mul_le_mul_right this hpos

end spaces

/-! ### Definitions and the passage to the `ℓ₁`-sum -/

/-- `max_{|ζ|=1} ‖u + r ζ v‖`, written as a supremum over the unit circle. -/
noncomputable def circMax {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (u v : X) (r : ℝ) : ℝ :=
  ⨆ ζ : {z : ℂ // ‖z‖ = 1}, ‖u + ((r : ℂ) * ζ.1) • v‖

/-- The quotients at the two radii `r` and `t`. -/
def radiiQuotients (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (r t : ℝ) : Set ℝ :=
  {q | ∃ u v : X, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ q = circMax u v t / circMax u v r}

/-- The quotients whose supremum is the circular Dunkl-Williams constant. -/
def quotients (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] : Set ℝ :=
  {q | ∃ u v : X, ∃ r : ℝ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ 0 ≤ r ∧ r ≤ 1 ∧
    q = (1 + r) * (circMax u v 1 / circMax u v r)}

/-- The circular Dunkl-Williams constant, formula (1) of arXiv:2612.38658v1. -/
noncomputable def DWC (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] : ℝ :=
  sSup (quotients X)

section general
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

lemma circ_bdd (u v : X) (r : ℝ) :
    BddAbove (Set.range fun ζ : {z : ℂ // ‖z‖ = 1} => ‖u + ((r : ℂ) * ζ.1) • v‖) := by
  refine ⟨‖u‖ + |r| * ‖v‖, ?_⟩
  rintro _ ⟨ζ, rfl⟩
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_mul, ζ.2, mul_one, Complex.norm_real, Real.norm_eq_abs]

lemma le_circ (u v : X) (r : ℝ) {ζ : ℂ} (h : ‖ζ‖ = 1) :
    ‖u + ((r : ℂ) * ζ) • v‖ ≤ circMax u v r :=
  le_ciSup (circ_bdd u v r) ⟨ζ, h⟩

lemma circ_le (u v : X) (r : ℝ) {M : ℝ} (h : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖u + ((r : ℂ) * ζ) • v‖ ≤ M) :
    circMax u v r ≤ M := by
  have : Nonempty {z : ℂ // ‖z‖ = 1} := ⟨⟨1, by simp⟩⟩
  exact ciSup_le fun ζ => h ζ.1 ζ.2

lemma one_le_circ (u v : X) (r : ℝ) (hu : ‖u‖ = 1) : 1 ≤ circMax u v r := by
  have h1 := le_circ u v r (ζ := 1) (by simp)
  have h2 := le_circ u v r (ζ := -1) (by simp)
  have h3 : ‖(u + ((r : ℂ) * 1) • v) + (u + ((r : ℂ) * (-1)) • v)‖ = 2 := by
    rw [show (u + ((r : ℂ) * 1) • v) + (u + ((r : ℂ) * (-1)) • v) = (2 : ℂ) • u by module,
      norm_smul, hu]; norm_num
  have h4 := norm_add_le (u + ((r : ℂ) * 1) • v) (u + ((r : ℂ) * (-1)) • v)
  linarith

/-- The supremum in `circMax` is attained, so it is a maximum over the unit circle. -/
theorem circMax_attained (u v : X) (r : ℝ) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ circMax u v r = ‖u + ((r : ℂ) * ζ) • v‖ := by
  obtain ⟨z, hz, hmax⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn ⟨1, by simp⟩
    (f := fun ζ : ℂ => ‖u + ((r : ℂ) * ζ) • v‖) (by fun_prop)
  have hz1 : ‖z‖ = 1 := by simpa using hz
  exact ⟨z, hz1, le_antisymm (circ_le u v r fun ζ h => hmax (by simpa using h))
    (le_circ u v r hz1)⟩

end general

lemma norm_sum {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (x : WithLp 1 (E × F)) : ‖x‖ = ‖x.fst‖ + ‖x.snd‖ := WithLp.prod_norm_eq_of_L1 x

section main
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Nontrivial F]

omit [Nontrivial E] [Nontrivial F] in
lemma norm_shift (u v : WithLp 1 (E × F)) (z : ℂ) :
    ‖u + z • v‖ = ‖u.fst + z • v.fst‖ + ‖u.snd + z • v.snd‖ := norm_sum _

/-- The pair that attains the values. -/
lemma extremal_pair {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : ∃ u v : WithLp 1 (E × F),
    ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ (∀ T : ℝ, p + T ≤ circMax u v T) ∧
    ∀ r : ℝ, (1 - p ^ 2) * circMax u v r ^ 2 ≤ (1 - p ^ 2) + r ^ 2 := by
  obtain ⟨e, he⟩ := exists_unit (E := E)
  obtain ⟨f, hf⟩ := exists_unit (E := F)
  set u : WithLp 1 (E × F) :=
    WithLp.toLp 1 ((((1 + p) / 2 : ℝ) : ℂ) • e, ((-((1 - p) / 2) : ℝ) : ℂ) • f) with hu
  set v : WithLp 1 (E × F) :=
    WithLp.toLp 1 (((1 / 2 : ℝ) : ℂ) • e, ((1 / 2 : ℝ) : ℂ) • f) with hv
  have sh : ∀ z : ℂ, ‖u + z • v‖ = ‖(((1 + p) / 2 : ℝ) : ℂ) + z * ((1 / 2 : ℝ) : ℂ)‖
      + ‖((-((1 - p) / 2) : ℝ) : ℂ) + z * ((1 / 2 : ℝ) : ℂ)‖ := fun z => by
    rw [norm_shift]
    change ‖(((1 + p) / 2 : ℝ) : ℂ) • e + z • (((1 / 2 : ℝ) : ℂ) • e)‖
      + ‖((-((1 - p) / 2) : ℝ) : ℂ) • f + z • (((1 / 2 : ℝ) : ℂ) • f)‖ = _
    rw [smul_smul, smul_smul, ← add_smul, ← add_smul, norm_smul, norm_smul, he, hf, mul_one,
      mul_one]
  have hq : 0 < 1 - p ^ 2 := by nlinarith
  have nu : ‖u‖ = 1 := by
    have h := sh 0
    rw [zero_smul, add_zero, zero_mul, add_zero, add_zero, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
      abs_of_nonpos (by linarith)] at h
    rw [h]; ring
  have nv : ‖v‖ = 1 := by
    rw [norm_sum]
    change ‖((1 / 2 : ℝ) : ℂ) • e‖ + ‖((1 / 2 : ℝ) : ℂ) • f‖ = 1
    rw [norm_smul, norm_smul, he, hf, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    norm_num
  refine ⟨u, v, nu, nv, fun T => ?_, fun r => ?_⟩
  · have h := le_circ u v T (ζ := 1) (by simp)
    rw [mul_one, sh] at h
    have a1 := Complex.re_le_norm ((((1 + p) / 2 : ℝ) : ℂ) + (T : ℂ) * ((1 / 2 : ℝ) : ℂ))
    have a2 := Complex.re_le_norm (((-((1 - p) / 2) : ℝ) : ℂ) + (T : ℂ) * ((1 / 2 : ℝ) : ℂ))
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.ofReal_re] at a1 a2
    linarith
  · obtain ⟨ζ, hζ, h⟩ := circMax_attained u v r
    rw [h, sh]
    have hz : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by rw [← norm_sq_re_im, hζ, one_pow]
    set A := ‖(((1 + p) / 2 : ℝ) : ℂ) + (r : ℂ) * ζ * ((1 / 2 : ℝ) : ℂ)‖ with hA
    set B := ‖((-((1 - p) / 2) : ℝ) : ℂ) + (r : ℂ) * ζ * ((1 / 2 : ℝ) : ℂ)‖ with hB
    have e0 : A ^ 2 = ((1 + p) / 2) ^ 2 + r ^ 2 / 4 + (1 + p) / 2 * r * ζ.re := by
      rw [hA, norm_sq_re_im]
      simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]
      linear_combination (r ^ 2 / 4) * hz
    have e1 : B ^ 2 = ((1 - p) / 2) ^ 2 + r ^ 2 / 4 - (1 - p) / 2 * r * ζ.re := by
      rw [hB, norm_sq_re_im]
      simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]
      linear_combination (r ^ 2 / 4) * hz
    have cs : (1 - p ^ 2) * (A + B) ^ 2 ≤ 2 * (1 - p) * A ^ 2 + 2 * (1 + p) * B ^ 2 := by
      nlinarith [sq_nonneg ((1 - p) * A - (1 + p) * B)]
    refine cs.trans (le_of_eq ?_)
    rw [e0, e1]; ring

/-- **Theorem 1.** The largest quotient at the radii `r < t`. -/
theorem two_radii {r t p : ℝ} (hr : 0 < r) (hrt : r < t) (hp0 : 0 < p) (hp1 : p < 1)
    (hp : (1 - p ^ 2) ^ 2 = r ^ 2 * (2 * p ^ 2 + t * p - 1)) :
    IsGreatest (radiiQuotients (WithLp 1 (E × F)) r t)
      ((1 - p ^ 2) / r * Real.sqrt (1 + t / p)) := by
  have ht : 0 < t := hr.trans hrt
  have hf0 : 0 ≤ phi r t p := phi_nonneg hr hp0 hp1
  change IsGreatest _ (phi r t p)
  have upper : ∀ u v : WithLp 1 (E × F), ‖u‖ = 1 → ‖v‖ = 1 →
      circMax u v t / circMax u v r ≤ phi r t p := by
    intro u v hu hv
    have hM := one_le_circ u v r hu
    rw [div_le_iff₀ (by linarith)]
    refine circ_le u v t fun ζ hζ => ?_
    rw [norm_shift]
    obtain ⟨P, R, hP0, -, hR0, hR1, h1, h2, h3⟩ := two_numbers (x₁ := u.fst) (v₁ := v.fst)
      (x₂ := u.snd) (v₂ := v.snd) (m := circMax u v r)
      (by rw [← norm_sum, hu]) (by rw [← norm_sum, hv]) hr.le ht.le
      (fun ζ h => by rw [← norm_shift]; exact le_circ u v r h) hζ
    exact h1.trans (two_radii_core hr hrt hp0 hp1 hp hP0 hR0 hR1 (by linarith) h2 h3)
  refine ⟨?_, ?_⟩
  · obtain ⟨u, v, hu, hv, top, bot⟩ := extremal_pair (E := E) (F := F) hp0 hp1
    refine ⟨u, v, hu, hv, le_antisymm ?_ (upper u v hu hv)⟩
    have hM := one_le_circ u v r hu
    rw [le_div_iff₀ (by linarith)]
    refine le_trans ?_ (top t)
    refine le_of_sq_le_sq ?_ (by linarith)
    have hq : 0 < 1 - p ^ 2 := by nlinarith
    refine le_of_mul_le_mul_right ?_ hq
    calc (phi r t p * circMax u v r) ^ 2 * (1 - p ^ 2)
        = phi r t p ^ 2 * ((1 - p ^ 2) * circMax u v r ^ 2) := by ring
      _ ≤ phi r t p ^ 2 * ((1 - p ^ 2) + r ^ 2) :=
          mul_le_mul_of_nonneg_left (bot r) (sq_nonneg _)
      _ = _ := one_eq hr ht hp0 hp
  · rintro q ⟨u, v, hu, hv, rfl⟩
    exact upper u v hu hv

/-- **Corollary 3.** The case `t = 1`. -/
theorem one_and_r {r p : ℝ} (hr : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hp : r ^ 2 * (2 * p - 1) = (1 - p) ^ 2 * (1 + p)) :
    IsGreatest (radiiQuotients (WithLp 1 (E × F)) r 1) ((1 + p) * Real.sqrt (2 - 1 / p)) := by
  have h := two_radii (E := E) (F := F) hr hr1 hp0 hp1
    (by linear_combination -(1 + p) * hp)
  have hr2 : 0 < r ^ 2 := by positivity
  have hpp : 0 < 2 * p - 1 := by
    have : 0 < r ^ 2 * (2 * p - 1) := by
      rw [hp]; exact mul_pos (pow_pos (by linarith) 2) (by linarith)
    exact (pos_iff_pos_of_mul_pos this).1 hr2
  have e : (1 - p ^ 2) / r * Real.sqrt (1 + 1 / p) = (1 + p) * Real.sqrt (2 - 1 / p) := by
    have h1 : 0 ≤ 1 + 1 / p := by positivity
    have h2 : 0 ≤ 2 - 1 / p := by
      rw [sub_nonneg, div_le_iff₀ hp0]; linarith
    have h3 : 0 ≤ 1 - p ^ 2 := by nlinarith
    rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, mul_pow, Real.sq_sqrt h1,
      Real.sq_sqrt h2]
    field_simp
    linear_combination -(1 + p) ^ 2 * hp
  rwa [e] at h

lemma quotient_le {u v : WithLp 1 (E × F)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {r : ℝ} (h0 : 0 ≤ r)
    (h1 : r ≤ 1) : (1 + r) * (circMax u v 1 / circMax u v r) ≤ val := by
  have hM := one_le_circ u v r hu
  have hr : 0 < 1 + r := by linarith
  have key : circMax u v 1 ≤ val * circMax u v r / (1 + r) := by
    refine circ_le u v 1 fun ζ hζ => ?_
    rw [norm_shift, le_div_iff₀ hr, mul_comm]
    obtain ⟨P, R, hP0, hP1, hR0, hR1, i1, i2, i3⟩ := two_numbers (x₁ := u.fst) (v₁ := v.fst)
      (x₂ := u.snd) (v₂ := v.snd) (m := circMax u v r)
      (by rw [← norm_sum, hu]) (by rw [← norm_sum, hv]) h0 zero_le_one
      (fun ζ h => by rw [← norm_shift]; exact le_circ u v r h) hζ
    rw [one_mul] at i1
    have fin := real_core hP0 hP1 hR0 hR1 h0 h1 hM i2 i3
    have fin2 : ((1 + r) * (P + R)) ^ 2 ≤ (val * circMax u v r) ^ 2 := by
      rw [mul_pow val]
      exact fin.trans (mul_le_mul_of_nonneg_right (one_var hP0) (sq_nonneg _))
    exact (mul_le_mul_of_nonneg_left i1 hr.le).trans
      (le_of_sq_le_sq fin2 (mul_nonneg val_pos.le (by linarith)))
  rw [le_div_iff₀ hr] at key
  rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
  linarith

/-- **Theorem 2.** The circular Dunkl-Williams constant of the `ℓ₁`-sum of two nonzero complex
inner product spaces: the supremum is attained, and it does not depend on the spaces. -/
theorem dwc_sum : IsGreatest (quotients (WithLp 1 (E × F)))
    ((1 + (Real.sqrt 17 - 1) / 4) * Real.sqrt (2 - ((Real.sqrt 17 - 1) / 4) ^ 2)) := by
  change IsGreatest _ val
  refine ⟨?_, ?_⟩
  · have d1 := d_lo
    have d2 := d_hi
    obtain ⟨u, v, hu, hv, top, bot⟩ :=
      extremal_pair (E := E) (F := F) (p := d) (by linarith) (by linarith)
    have hq : 0 < 1 - d ^ 2 := by nlinarith
    have hq1 : 1 - d ^ 2 ≤ 1 := by nlinarith
    refine ⟨u, v, 1 - d ^ 2, hu, hv, hq.le, hq1, le_antisymm ?_ (quotient_le hu hv hq.le hq1)⟩
    have hM := one_le_circ u v (1 - d ^ 2) hu
    have h2 : 0 ≤ 2 - d ^ 2 := by linarith
    have b : circMax u v (1 - d ^ 2) ≤ Real.sqrt (2 - d ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      refine le_of_mul_le_mul_left ((bot (1 - d ^ 2)).trans (le_of_eq ?_)) hq
      ring
    have t1 := top 1
    rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
    have hsq := Real.mul_self_sqrt h2
    calc val * circMax u v (1 - d ^ 2) ≤ val * Real.sqrt (2 - d ^ 2) :=
          mul_le_mul_of_nonneg_left b val_pos.le
      _ = (1 + (1 - d ^ 2)) * (d + 1) := by rw [val, mul_assoc, hsq]; ring
      _ ≤ (1 + (1 - d ^ 2)) * circMax u v 1 := mul_le_mul_of_nonneg_left t1 (by linarith)
  · rintro q ⟨u, v, r, hu, hv, h0, h1, rfl⟩
    exact quotient_le hu hv h0 h1

theorem dwc_sum_eq : DWC (WithLp 1 (E × F)) =
    (1 + (Real.sqrt 17 - 1) / 4) * Real.sqrt (2 - ((Real.sqrt 17 - 1) / 4) ^ 2) :=
  dwc_sum.csSup_eq

end main

end OAMD.TwoRadii
