import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# The circular Dunkl-Williams constant of complex `ℓ₁²`

The constant is defined in formula (1) of H. Li, Y. Zhao, Y. Li, arXiv:2612.38658v1. Main results:
* `dwc_l1_two`, `dwc_l1_two_eq`: its value for complex `ℓ₁²`, and that it is attained;
* `dwc_l1_two_lt_three`: complex `ℓ₁³` has a strictly larger constant.
-/

open Complex

namespace OAMD.CircularDW

/-- `max_{|ζ|=1} ‖u + r ζ v‖`, written as a supremum over the unit circle. -/
noncomputable def circMax {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (u v : X) (r : ℝ) : ℝ :=
  ⨆ ζ : {z : ℂ // ‖z‖ = 1}, ‖u + ((r : ℂ) * ζ.1) • v‖

/-- The quotients whose supremum is the circular Dunkl-Williams constant. -/
def quotients (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] : Set ℝ :=
  {q | ∃ u v : X, ∃ r : ℝ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ 0 ≤ r ∧ r ≤ 1 ∧
    q = (1 + r) * (circMax u v 1 / circMax u v r)}

/-- The circular Dunkl-Williams constant, formula (1) of arXiv:2612.38658v1. The supremum over
rotations in `circMax` is a maximum by `circMax_attained`; the set is bounded by `quotients_bdd`. -/
noncomputable def DWC (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] : ℝ :=
  sSup (quotients X)

/-- Complex `ℓ₁ⁿ`. -/
abbrev L1 (n : ℕ) := PiLp 1 (fun _ : Fin n => ℂ)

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

/-! ### Phases -/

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

/-- Every unit complex number is the square of a unit number with nonnegative real part. -/
lemma half_angle (w : ℂ) (hw : ‖w‖ = 1) : ∃ C S : ℝ, 0 ≤ C ∧ C ^ 2 + S ^ 2 = 1 ∧
    ((C : ℂ) + S * I) ^ 2 = w := by
  have hsq : (w ^ ((2 : ℕ) : ℂ)⁻¹) ^ 2 = w := Complex.cpow_nat_inv_pow w two_ne_zero
  set e := w ^ ((2 : ℕ) : ℂ)⁻¹
  have hn : e.re ^ 2 + e.im ^ 2 = 1 := by
    have h1 : ‖e‖ ^ 2 = 1 := by rw [← norm_pow, hsq, hw]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1; nlinarith
  rcases le_total 0 e.re with h | h
  · exact ⟨e.re, e.im, h, hn, by rw [Complex.re_add_im, hsq]⟩
  · refine ⟨-e.re, -e.im, by linarith, by nlinarith, ?_⟩
    have : ((-e.re : ℝ) : ℂ) + ((-e.im : ℝ) : ℂ) * I = -e := by
      conv_rhs => rw [← Complex.re_add_im e]
      push_cast; ring
    rw [this, neg_sq, hsq]

lemma norm_sq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-- Interpolation between the constant phase and a given pair of phases `(1, w)`. -/
lemma interp {a b : ℝ} (hab : a + b = 1) (v₁ v₂ w : ℂ) (hw : ‖w‖ = 1)
    {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : ∃ θ₁ θ₂ : ℂ, ‖θ₁‖ = 1 ∧ ‖θ₂‖ = 1 ∧
      1 - (1 - ‖(a : ℂ) + w * b‖ ^ 2) * τ ^ 2 ≤ ‖θ₁ * a + θ₂ * b‖ ^ 2 ∧
      (τ * ‖v₁ + w * v₂‖) ^ 2 ≤ ‖θ₁ * v₁ + θ₂ * v₂‖ ^ 2 := by
  obtain ⟨C, S, hC, hCS, hw2⟩ := half_angle w hw
  have hS : τ ^ 2 * S ^ 2 ≤ 1 := by
    have : τ ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg S, sq_nonneg C, sq_nonneg τ]
  set G := Real.sqrt (1 - τ ^ 2 * S ^ 2) with hG
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  have hG2 : G ^ 2 = 1 - τ ^ 2 * S ^ 2 := Real.sq_sqrt (by linarith)
  have hGC : τ * C ≤ G := by
    apply Real.le_sqrt_of_sq_le
    have : τ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  -- squares of the relevant norms, for either sign
  have wre : w.re = C ^ 2 - S ^ 2 := by
    rw [← hw2]; simp [pow_two]
  have wim : w.im = 2 * C * S := by
    rw [← hw2]; simp [pow_two]; ring
  have key : ∀ σ : ℝ, σ ^ 2 = 1 →
      ‖(G : ℂ) - (σ * τ * S : ℝ) * I‖ = 1 ∧ ‖(G : ℂ) + (σ * τ * S : ℝ) * I‖ = 1 ∧
      1 - (1 - ‖(a : ℂ) + w * b‖ ^ 2) * τ ^ 2 ≤
        ‖((G : ℂ) - (σ * τ * S : ℝ) * I) * a + ((G : ℂ) + (σ * τ * S : ℝ) * I) * b‖ ^ 2 := by
    intro σ hσ
    have e : (σ * τ * S) ^ 2 = τ ^ 2 * S ^ 2 := by rw [mul_pow, mul_pow, hσ, one_mul]
    refine ⟨?_, ?_, le_of_eq ?_⟩
    · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_re_im]; simp; nlinarith
    · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_re_im]; simp; nlinarith
    · rw [norm_sq_re_im, norm_sq_re_im]
      have hb : b = 1 - a := by linarith
      have hC2 : C ^ 2 = 1 - S ^ 2 := by linarith
      simp [wre, wim]
      have t1 : (σ * τ * S) ^ 2 = τ ^ 2 * S ^ 2 := e
      have : (a + (C ^ 2 - S ^ 2) * b) ^ 2 + (2 * C * S * b) ^ 2
          = 1 - S ^ 2 * (1 - (b - a) ^ 2) := by
        have : (2 * C * S * b) ^ 2 = 4 * C ^ 2 * (S ^ 2 * b ^ 2) := by ring
        rw [this, hC2, hb]; ring
      rw [this]
      have r : (G * a + G * b) ^ 2 + (-(σ * τ * S * a) + σ * τ * S * b) ^ 2
          = G ^ 2 * (a + b) ^ 2 + (σ * τ * S) ^ 2 * (b - a) ^ 2 := by ring
      rw [r, t1, hG2, hab]; ring
  have vR : ‖v₁ + w * v₂‖ ^ 2 = C ^ 2 * ((v₁.re + v₂.re) ^ 2 + (v₁.im + v₂.im) ^ 2)
      + S ^ 2 * ((v₂.re - v₁.re) ^ 2 + (v₂.im - v₁.im) ^ 2)
      + 2 * C * S * ((v₁.im + v₂.im) * (v₂.re - v₁.re) - (v₁.re + v₂.re) * (v₂.im - v₁.im)) := by
    have hC2 : C ^ 2 = 1 - S ^ 2 := by linarith
    rw [norm_sq_re_im]
    simp only [add_re, mul_re, add_im, mul_im, wre, wim]
    have x : (v₁.re + ((C ^ 2 - S ^ 2) * v₂.re - 2 * C * S * v₂.im)) ^ 2
        + (v₁.im + ((C ^ 2 - S ^ 2) * v₂.im + 2 * C * S * v₂.re)) ^ 2
        = v₁.re ^ 2 + v₁.im ^ 2 + (C ^ 2 + S ^ 2) ^ 2 * (v₂.re ^ 2 + v₂.im ^ 2)
          + 2 * (C ^ 2 - S ^ 2) * (v₁.re * v₂.re + v₁.im * v₂.im)
          + 4 * C * S * (v₁.im * v₂.re - v₁.re * v₂.im) := by ring
    rw [x, hCS, hC2]; ring
  set J := (v₁.im + v₂.im) * (v₂.re - v₁.re) - (v₁.re + v₂.re) * (v₂.im - v₁.im) with hJ
  have key2 : ∀ σ : ℝ, σ ^ 2 = 1 → 0 ≤ σ * (S * J) →
      (τ * ‖v₁ + w * v₂‖) ^ 2 ≤
        ‖((G : ℂ) - (σ * τ * S : ℝ) * I) * v₁ + ((G : ℂ) + (σ * τ * S : ℝ) * I) * v₂‖ ^ 2 := by
    intro σ hσ hpos
    have e : (σ * τ * S) ^ 2 = τ ^ 2 * S ^ 2 := by rw [mul_pow, mul_pow, hσ, one_mul]
    rw [mul_pow, vR, norm_sq_re_im]
    simp only [add_re, sub_re, mul_re, add_im, sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    have r : ∀ t : ℝ, ((G - (t * 0 - 0 * 1)) * v₁.re - (0 - (t * 1 + 0 * 0)) * v₁.im
          + ((G + (t * 0 - 0 * 1)) * v₂.re - (0 + (t * 1 + 0 * 0)) * v₂.im)) ^ 2
        + ((G - (t * 0 - 0 * 1)) * v₁.im + (0 - (t * 1 + 0 * 0)) * v₁.re
          + ((G + (t * 0 - 0 * 1)) * v₂.im + (0 + (t * 1 + 0 * 0)) * v₂.re)) ^ 2
        = G ^ 2 * ((v₁.re + v₂.re) ^ 2 + (v₁.im + v₂.im) ^ 2)
          + t ^ 2 * ((v₂.re - v₁.re) ^ 2 + (v₂.im - v₁.im) ^ 2) + 2 * G * t * J := by
      intro t; rw [hJ]; ring
    rw [r, e]
    have g1 : τ ^ 2 * C ^ 2 ≤ G ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg h0 hC) hGC 2
    have g2 := mul_le_mul_of_nonneg_right g1
      (show 0 ≤ (v₁.re + v₂.re) ^ 2 + (v₁.im + v₂.im) ^ 2 by positivity)
    have g3 : τ * C * (S * J) ≤ G * (σ * (S * J)) := by
      have hle : S * J ≤ σ * (S * J) := by
        rcases sq_eq_one_iff.1 hσ with rfl | rfl
        · simp
        · linarith
      calc τ * C * (S * J) ≤ τ * C * (σ * (S * J)) :=
            mul_le_mul_of_nonneg_left hle (mul_nonneg h0 hC)
        _ ≤ _ := mul_le_mul_of_nonneg_right hGC hpos
    have g4 := mul_le_mul_of_nonneg_left g3 h0
    nlinarith
  rcases le_total 0 (S * J) with h | h
  · obtain ⟨k1, k2, k3⟩ := key 1 (by norm_num)
    exact ⟨_, _, k1, k2, k3, key2 1 (by norm_num) (by linarith)⟩
  · obtain ⟨k1, k2, k3⟩ := key (-1) (by norm_num)
    exact ⟨_, _, k1, k2, k3, key2 (-1) (by norm_num) (by linarith)⟩

/-- Duality: a bound for all rotations bounds every pairing. -/
lemma dual_le {x₁ x₂ v₁ v₂ : ℂ} {s m : ℝ} (hs : 0 ≤ s)
    (H : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖x₁ + s * ζ * v₁‖ + ‖x₂ + s * ζ * v₂‖ ≤ m)
    {θ₁ θ₂ : ℂ} (h₁ : ‖θ₁‖ = 1) (h₂ : ‖θ₂‖ = 1) :
    ‖θ₁ * x₁ + θ₂ * x₂‖ + s * ‖θ₁ * v₁ + θ₂ * v₂‖ ≤ m := by
  obtain ⟨ζ, hζ, h⟩ := align (θ₁ * x₁ + θ₂ * x₂) (s * (θ₁ * v₁ + θ₂ * v₂))
  have e1 : ‖(s : ℂ) * (θ₁ * v₁ + θ₂ * v₂)‖ = s * ‖θ₁ * v₁ + θ₂ * v₂‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs]
  rw [← e1, ← h]
  calc ‖θ₁ * x₁ + θ₂ * x₂ + ζ * (s * (θ₁ * v₁ + θ₂ * v₂))‖
      = ‖θ₁ * (x₁ + s * ζ * v₁) + θ₂ * (x₂ + s * ζ * v₂)‖ := by congr 1; ring
    _ ≤ ‖θ₁ * (x₁ + s * ζ * v₁)‖ + ‖θ₂ * (x₂ + s * ζ * v₂)‖ := norm_add_le _ _
    _ = ‖x₁ + s * ζ * v₁‖ + ‖x₂ + s * ζ * v₂‖ := by simp [h₁, h₂]
    _ ≤ m := H ζ hζ

lemma upper_real {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) {v₁ v₂ : ℂ}
    (hv : ‖v₁‖ + ‖v₂‖ = 1) {s m : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (H : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖(a : ℂ) + s * ζ * v₁‖ + ‖(b : ℂ) + s * ζ * v₂‖ ≤ m)
    {ζ₀ : ℂ} (hζ : ‖ζ₀‖ = 1) :
    (1 + s) * (‖(a : ℂ) + ζ₀ * v₁‖ + ‖(b : ℂ) + ζ₀ * v₂‖) ≤ val * m := by
  obtain ⟨η₁, h₁, e₁⟩ := unphase ((a : ℂ) + ζ₀ * v₁)
  obtain ⟨η₂, h₂, e₂⟩ := unphase ((b : ℂ) + ζ₀ * v₂)
  have hη : η₁ ≠ 0 := by rintro rfl; simp at h₁
  set w := η₂ / η₁ with hw
  have hw1 : ‖w‖ = 1 := by rw [hw, norm_div, h₁, h₂, div_one]
  have hη₂ : η₂ = η₁ * w := by rw [hw]; field_simp
  set P := ‖(a : ℂ) + w * b‖ with hP
  set R := ‖v₁ + w * v₂‖ with hR
  have hab' : ‖(a : ℂ)‖ + ‖(b : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, hab]
  have hP1 : P ≤ 1 := by
    calc P ≤ ‖(a : ℂ)‖ + ‖w * b‖ := norm_add_le _ _
      _ = 1 := by rw [norm_mul, hw1, one_mul, hab']
  have hR1 : R ≤ 1 := by
    calc R ≤ ‖v₁‖ + ‖w * v₂‖ := norm_add_le _ _
      _ = 1 := by rw [norm_mul, hw1, one_mul, hv]
  have hsum : ‖(a : ℂ) + ζ₀ * v₁‖ + ‖(b : ℂ) + ζ₀ * v₂‖ ≤ P + R := by
    have e : ((‖(a : ℂ) + ζ₀ * v₁‖ + ‖(b : ℂ) + ζ₀ * v₂‖ : ℝ) : ℂ)
        = η₁ * (((a : ℂ) + w * b) + ζ₀ * (v₁ + w * v₂)) := by
      push_cast; rw [← e₁, ← e₂, hη₂]; ring
    have e' := congrArg norm e
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, h₁, one_mul] at e'
    rw [e']
    calc _ ≤ P + ‖ζ₀ * (v₁ + w * v₂)‖ := norm_add_le _ _
      _ = P + R := by rw [norm_mul, hζ, one_mul]
  have hP0 : 0 ≤ P := norm_nonneg _
  have hR0 : 0 ≤ R := norm_nonneg _
  have m1 : P + s * R ≤ m := by
    have := dual_le hs0 H (θ₁ := 1) (θ₂ := w) (by simp) hw1
    simpa using this
  have hm : 1 ≤ m := by
    have h := dual_le hs0 H (θ₁ := 1) (θ₂ := 1) (by simp) (by simp)
    have h' : ‖(1 : ℂ) * a + 1 * b‖ = 1 := by
      rw [one_mul, one_mul, ← Complex.ofReal_add, hab]; simp
    rw [h'] at h
    have : 0 ≤ s * ‖(1 : ℂ) * v₁ + 1 * v₂‖ := by positivity
    linarith
  have m2 : s * P ≤ 1 - P ^ 2 → 0 < 1 - P ^ 2 →
      (1 - P ^ 2) + (s * R) ^ 2 ≤ (1 - P ^ 2) * m ^ 2 := by
    intro hc hk
    set k := 1 - P ^ 2 with hkdef
    set c := s * R with hcdef
    have hc0 : 0 ≤ c := mul_nonneg hs0 hR0
    have hkc : 0 < k * (k + c ^ 2) := by positivity
    set D := Real.sqrt (k * (k + c ^ 2)) with hD
    have hD0 : 0 < D := Real.sqrt_pos.2 hkc
    have hD2 : D ^ 2 = k * (k + c ^ 2) := Real.sq_sqrt hkc.le
    have hcD : c ≤ D := by
      apply Real.le_sqrt_of_sq_le
      have hcP : c * P ≤ k := by
        calc c * P = (s * P) * R := by rw [hcdef]; ring
          _ ≤ (s * P) * 1 := mul_le_mul_of_nonneg_left hR1 (mul_nonneg hs0 hP0)
          _ ≤ k := by linarith
      have : (c * P) ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ (mul_nonneg hc0 hP0) hcP 2
      have hPk : P ^ 2 = 1 - k := by rw [hkdef]; ring
      rw [mul_pow, hPk] at this
      nlinarith
    have ht0 : 0 ≤ c / D := div_nonneg hc0 hD0.le
    have ht1 : c / D ≤ 1 := (div_le_one hD0).2 hcD
    obtain ⟨θ₁, θ₂, t₁, t₂, i1, i2⟩ := interp hab v₁ v₂ w hw1 ht0 ht1
    have hdual := dual_le hs0 H t₁ t₂
    have j1 : k / D ≤ ‖θ₁ * a + θ₂ * b‖ := by
      apply le_of_sq_le_sq ?_ (norm_nonneg _)
      refine le_trans (le_of_eq ?_) i1
      rw [← hP, ← hkdef, div_pow, div_pow]
      field_simp
      rw [hD2]; ring
    have j2 : c / D * R ≤ ‖θ₁ * v₁ + θ₂ * v₂‖ := le_of_sq_le_sq i2 (norm_nonneg _)
    have j3 := mul_le_mul_of_nonneg_left j2 hs0
    have j4 : (k + c ^ 2) / D ≤ m := by
      have : (k + c ^ 2) / D = k / D + s * (c / D * R) := by rw [hcdef]; ring
      linarith
    have j5 : k + c ^ 2 ≤ m * D := (div_le_iff₀ hD0).1 j4
    have j6 : (k + c ^ 2) ^ 2 ≤ (m * D) ^ 2 := pow_le_pow_left₀ (by positivity) j5 2
    rw [mul_pow m D, hD2] at j6
    have hpos : 0 < k + c ^ 2 := by positivity
    have : (k + c ^ 2) * (k + c ^ 2) ≤ (k * m ^ 2) * (k + c ^ 2) := by nlinarith
    exact le_of_mul_le_mul_right this hpos
  have fin := real_core hP0 hP1 hR0 hR1 hs0 hs1 hm m1 m2
  have fin2 : ((1 + s) * (P + R)) ^ 2 ≤ (val * m) ^ 2 := by
    rw [mul_pow val]
    exact fin.trans (mul_le_mul_of_nonneg_right (one_var hP0) (sq_nonneg _))
  have fin3 := le_of_sq_le_sq fin2 (mul_nonneg val_pos.le (by linarith))
  exact (mul_le_mul_of_nonneg_left hsum (by linarith)).trans fin3

lemma upper_pair {x₁ x₂ v₁ v₂ : ℂ} (hu : ‖x₁‖ + ‖x₂‖ = 1) (hv : ‖v₁‖ + ‖v₂‖ = 1)
    {s m : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (H : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖x₁ + s * ζ * v₁‖ + ‖x₂ + s * ζ * v₂‖ ≤ m)
    {ζ₀ : ℂ} (hζ : ‖ζ₀‖ = 1) :
    (1 + s) * (‖x₁ + ζ₀ * v₁‖ + ‖x₂ + ζ₀ * v₂‖) ≤ val * m := by
  obtain ⟨η₁, h₁, e₁⟩ := unphase x₁
  obtain ⟨η₂, h₂, e₂⟩ := unphase x₂
  have g₁ : ∀ t : ℂ, ‖(‖x₁‖ : ℂ) + t * (η₁ * v₁)‖ = ‖x₁ + t * v₁‖ := fun t => by
    rw [← e₁, show η₁ * x₁ + t * (η₁ * v₁) = η₁ * (x₁ + t * v₁) by ring, norm_mul, h₁, one_mul]
  have g₂ : ∀ t : ℂ, ‖(‖x₂‖ : ℂ) + t * (η₂ * v₂)‖ = ‖x₂ + t * v₂‖ := fun t => by
    rw [← e₂, show η₂ * x₂ + t * (η₂ * v₂) = η₂ * (x₂ + t * v₂) by ring, norm_mul, h₂, one_mul]
  have := upper_real (norm_nonneg x₁) (norm_nonneg x₂) hu (v₁ := η₁ * v₁) (v₂ := η₂ * v₂)
    (by rw [norm_mul, norm_mul, h₁, h₂, one_mul, one_mul, hv]) hs0 hs1
    (fun ζ h => by rw [g₁, g₂]; exact H ζ h) hζ
  rwa [g₁, g₂] at this

/-! ### Passage to `ℓ₁²` -/

lemma norm_L1_two (x : L1 2) : ‖x‖ = ‖x 0‖ + ‖x 1‖ := by
  rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]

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

lemma quotient_le {u v : L1 2} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (1 + r) * (circMax u v 1 / circMax u v r) ≤ val := by
  have hpos : 0 < circMax u v r := zero_lt_one.trans_le (one_le_circ u v r hu)
  have hr : 0 < 1 + r := by linarith
  have key : circMax u v 1 ≤ val * circMax u v r / (1 + r) := by
    refine circ_le u v 1 fun ζ hζ => ?_
    rw [le_div_iff₀ hr, mul_comm]
    have := upper_pair (x₁ := u 0) (x₂ := u 1) (v₁ := v 0) (v₂ := v 1)
      (by rw [← norm_L1_two, hu]) (by rw [← norm_L1_two, hv]) h0 h1 (m := circMax u v r)
      (fun ζ h => by simpa [norm_L1_two] using le_circ u v r h) hζ
    simpa [norm_L1_two] using this
  rw [le_div_iff₀ hr] at key
  rw [← mul_div_assoc, div_le_iff₀ hpos]
  linarith

lemma val_mem : val ∈ quotients (L1 2) := by
  have d1 := d_lo
  have d2 := d_hi
  set u : L1 2 := WithLp.toLp 1 ![(((1 + d) / 2 : ℝ) : ℂ), ((-((1 - d) / 2) : ℝ) : ℂ)] with hu
  set v : L1 2 := WithLp.toLp 1 ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)] with hv
  have nu : ‖u‖ = 1 := by
    rw [norm_L1_two]
    simp only [hu, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring
  have nv : ‖v‖ = 1 := by
    rw [norm_L1_two]
    simp only [hv, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have r0 : 0 ≤ 1 - d ^ 2 := by nlinarith
  have r1 : 1 - d ^ 2 ≤ 1 := by nlinarith
  refine ⟨u, v, 1 - d ^ 2, nu, nv, r0, r1, le_antisymm ?_ (quotient_le nu nv r0 r1)⟩
  have top : 1 + d ≤ circMax u v 1 := by
    have h := le_circ u v 1 (ζ := 1) (by simp)
    rw [norm_L1_two] at h
    have e0 : (u + (((1 : ℝ) : ℂ) * 1) • v) 0 = (((1 + d) / 2 + 1 / 2 : ℝ) : ℂ) := by
      simp [hu, hv]
    have e1 : (u + (((1 : ℝ) : ℂ) * 1) • v) 1 = ((-((1 - d) / 2) + 1 / 2 : ℝ) : ℂ) := by
      simp [hu, hv]
    rw [e0, e1, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (by linarith)] at h
    linarith
  have h2 : 0 < 2 - d ^ 2 := by nlinarith
  have bot : circMax u v (1 - d ^ 2) ≤ Real.sqrt (2 - d ^ 2) := by
    refine circ_le u v _ fun ζ hζ => ?_
    rw [norm_L1_two]
    have hz : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by rw [← norm_sq_re_im, hζ, one_pow]
    apply Real.le_sqrt_of_sq_le
    have e0 : ‖(u + (((1 - d ^ 2 : ℝ) : ℂ) * ζ) • v) 0‖ ^ 2
        = ((1 + d) / 2) ^ 2 * (2 - d ^ 2 + 2 * (1 - d) * (ζ.re - d)) := by
      rw [norm_sq_re_im]
      simp only [hu, hv, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul,
        add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]
      linear_combination ((1 - d ^ 2) / 2) ^ 2 * hz
    have e1 : ‖(u + (((1 - d ^ 2 : ℝ) : ℂ) * ζ) • v) 1‖ ^ 2
        = ((1 - d) / 2) ^ 2 * (2 - d ^ 2 - 2 * (1 + d) * (ζ.re - d)) := by
      rw [norm_sq_re_im]
      simp only [hu, hv, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, smul_eq_mul,
        add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]
      linear_combination ((1 - d ^ 2) / 2) ^ 2 * hz
    set A := ‖(u + (((1 - d ^ 2 : ℝ) : ℂ) * ζ) • v) 0‖
    set B := ‖(u + (((1 - d ^ 2 : ℝ) : ℂ) * ζ) • v) 1‖
    have hq : 0 < 1 - d ^ 2 := by nlinarith
    -- weighted Cauchy-Schwarz
    have cs : (1 - d ^ 2) * (A + B) ^ 2 ≤ 2 * (1 - d) * A ^ 2 + 2 * (1 + d) * B ^ 2 := by
      nlinarith [sq_nonneg ((1 - d) * A - (1 + d) * B)]
    rw [e0, e1] at cs
    have : (1 - d ^ 2) * (A + B) ^ 2 ≤ (1 - d ^ 2) * (2 - d ^ 2) := by
      refine cs.trans (le_of_eq ?_); ring
    exact le_of_mul_le_mul_left this hq
  have cpos : 0 < circMax u v (1 - d ^ 2) := zero_lt_one.trans_le (one_le_circ u v _ nu)
  rw [← mul_div_assoc, le_div_iff₀ cpos]
  have hsq : Real.sqrt (2 - d ^ 2) * Real.sqrt (2 - d ^ 2) = 2 - d ^ 2 :=
    Real.mul_self_sqrt h2.le
  calc val * circMax u v (1 - d ^ 2) ≤ val * Real.sqrt (2 - d ^ 2) :=
        mul_le_mul_of_nonneg_left bot val_pos.le
    _ = (1 + (1 - d ^ 2)) * (1 + d) := by rw [val, mul_assoc, hsq]; ring
    _ ≤ (1 + (1 - d ^ 2)) * circMax u v 1 := mul_le_mul_of_nonneg_left top (by linarith)

/-- **Main theorem.** The supremum defining the circular Dunkl-Williams constant of complex
`ℓ₁²` is attained and equals `(1+d)√(2-d²)` with `d = (√17-1)/4`. -/
theorem dwc_l1_two :
    IsGreatest (quotients (L1 2)) ((1 + (Real.sqrt 17 - 1) / 4) *
      Real.sqrt (2 - ((Real.sqrt 17 - 1) / 4) ^ 2)) := by
  refine ⟨val_mem, ?_⟩
  rintro q ⟨u, v, r, hu, hv, h0, h1, rfl⟩
  exact quotient_le hu hv h0 h1

theorem dwc_l1_two_eq :
    DWC (L1 2) = (1 + (Real.sqrt 17 - 1) / 4) *
      Real.sqrt (2 - ((Real.sqrt 17 - 1) / 4) ^ 2) :=
  dwc_l1_two.csSup_eq

/-! ### `ℓ₁³` is strictly larger -/

lemma norm_L1_three (x : L1 3) : ‖x‖ = ‖x 0‖ + ‖x 1‖ + ‖x 2‖ := by
  rw [PiLp.norm_eq_of_L1, Fin.sum_univ_three]

lemma tangent_bound (t : ℝ) {c : ℝ} (hc : 0 < c) : t ≤ (t ^ 2 / c + c) / 2 := by
  have : t ^ 2 / c + c - 2 * t = (t - c) ^ 2 / c := by field_simp; ring
  have h2 : 0 ≤ (t - c) ^ 2 / c := by positivity
  linarith

/-- Three tangent certificates cover the upper half circle. -/
lemma three_arcs {x y T₀ T₁ T₂ : ℝ} (hy : 0 ≤ y) (hxy : x ^ 2 + y ^ 2 = 1)
    (h₀ : T₀ ^ 2 = 36 / 49 + 64 / 2025 + 32 / 105 * x)
    (h₁ : T₁ ^ 2 = 1 / 196 + 1 / 81 - 5 / 357 * x - 8 / 1071 * y)
    (h₂ : T₂ ^ 2 = 1 / 196 + 1 / 81 - 5 / 357 * x + 8 / 1071 * y) :
    T₀ + T₁ + T₂ ≤ 1157 / 1000 := by
  have hx1 : x ≤ 1 := by nlinarith
  have hx0 : -1 ≤ x := by nlinarith
  rcases le_total (15 / 17) x with hA | hA
  · have hl : 4 * (1 - x) ≤ y := by
      apply le_of_sq_le_sq ?_ hy
      nlinarith
    have a := tangent_bound T₀ (c := 103 / 100) (by norm_num)
    have b := tangent_bound T₁ (c := 1 / 20) (by norm_num)
    have c := tangent_bound T₂ (c := 7 / 100) (by norm_num)
    rw [h₀] at a; rw [h₁] at b; rw [h₂] at c
    linarith
  rcases le_total (3 / 5) x with hB | hB
  · have hl : 3 / 2 - 7 / 6 * x ≤ y := by
      apply le_of_sq_le_sq ?_ hy
      nlinarith [mul_nonneg (sub_nonneg.2 hA) (sub_nonneg.2 hB)]
    have a := tangent_bound T₀ (c := 99 / 100) (by norm_num)
    have b := tangent_bound T₁ (c := 1 / 20) (by norm_num)
    have c := tangent_bound T₂ (c := 23 / 200) (by norm_num)
    rw [h₀] at a; rw [h₁] at b; rw [h₂] at c
    linarith
  · have hl : (x + 1) / 2 ≤ y := by
      apply le_of_sq_le_sq ?_ hy
      nlinarith
    have a := tangent_bound T₀ (c := 47 / 50) (by norm_num)
    have b := tangent_bound T₁ (c := 9 / 125) (by norm_num)
    have c := tangent_bound T₂ (c := 69 / 500) (by norm_num)
    rw [h₀] at a; rw [h₁] at b; rw [h₂] at c
    linarith

lemma val_lt : val < 21 / 10 := by
  have h := val_sq
  have e := d_eq
  have : d < 79 / 100 := by nlinarith [d_lo]
  have h2 : val ^ 2 = 11 / 4 + 17 / 8 * d := by
    rw [h]; linear_combination (-(1 / 2) * d ^ 2 - (3 / 4) * d + 3 / 8) * e
  nlinarith [val_pos]

lemma exists_three : ∃ q ∈ quotients (L1 3), 21 / 10 < q := by
  set u : L1 3 := WithLp.toLp 1 ![((6 / 7 : ℝ) : ℂ), ((1 / 14 : ℝ) : ℂ), ((1 / 14 : ℝ) : ℂ)] with hu
  set v : L1 3 := WithLp.toLp 1 ![((4 / 9 : ℝ) : ℂ), (⟨-(25 / 102), 20 / 153⟩ : ℂ),
    (⟨-(25 / 102), -(20 / 153)⟩ : ℂ)] with hv
  have nw : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 = (5 / 18) ^ 2 → ‖z‖ = 5 / 18 := fun z h => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), norm_sq_re_im, h]
  have nu : ‖u‖ = 1 := by
    rw [norm_L1_three]
    simp only [hu, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.norm_real,
      Real.norm_eq_abs]
    norm_num
  have nv : ‖v‖ = 1 := by
    rw [norm_L1_three]
    simp only [hv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [Complex.norm_real, Real.norm_eq_abs, nw ⟨-(25 / 102), 20 / 153⟩ (by norm_num),
      nw ⟨-(25 / 102), -(20 / 153)⟩ (by norm_num)]
    norm_num
  refine ⟨_, ⟨u, v, 2 / 5, nu, nv, by norm_num, by norm_num, rfl⟩, ?_⟩
  have top : 1736 / 1000 ≤ circMax u v 1 := by
    have h := le_circ u v 1 (ζ := 1) (by simp)
    rw [norm_L1_three] at h
    have low : ∀ (z : ℂ) (t : ℝ), t ^ 2 ≤ z.re ^ 2 + z.im ^ 2 → t ≤ ‖z‖ := fun z t ht =>
      le_of_sq_le_sq (by rw [norm_sq_re_im]; exact ht) (norm_nonneg _)
    have e0 := low ((u + (((1 : ℝ) : ℂ) * 1) • v) 0) (82 / 63) (by simp [hu, hv]; norm_num)
    have e1 := low ((u + (((1 : ℝ) : ℂ) * 1) • v) 1) (2173 / 10000) (by simp [hu, hv]; norm_num)
    have e2 := low ((u + (((1 : ℝ) : ℂ) * 1) • v) 2) (2173 / 10000) (by simp [hu, hv]; norm_num)
    linarith
  have bot : circMax u v (2 / 5) ≤ 1157 / 1000 := by
    refine circ_le u v _ fun ζ hζ => ?_
    rw [norm_L1_three]
    have hz : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by rw [← norm_sq_re_im, hζ, one_pow]
    have e0 : ‖(u + (((2 / 5 : ℝ) : ℂ) * ζ) • v) 0‖ ^ 2
        = 36 / 49 + 64 / 2025 + 32 / 105 * ζ.re := by
      rw [norm_sq_re_im]
      simp only [hu, hv, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul,
        add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]
      linear_combination (64 / 2025) * hz
    have e1 : ‖(u + (((2 / 5 : ℝ) : ℂ) * ζ) • v) 1‖ ^ 2
        = 1 / 196 + 1 / 81 - 5 / 357 * ζ.re - 8 / 1071 * ζ.im := by
      rw [norm_sq_re_im]
      simp only [hu, hv, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, smul_eq_mul,
        add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]
      linear_combination (1 / 81) * hz
    have e2 : ‖(u + (((2 / 5 : ℝ) : ℂ) * ζ) • v) 2‖ ^ 2
        = 1 / 196 + 1 / 81 - 5 / 357 * ζ.re + 8 / 1071 * ζ.im := by
      rw [norm_sq_re_im]
      simp only [hu, hv, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val, smul_eq_mul,
        add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]
      linear_combination (1 / 81) * hz
    rcases le_total 0 ζ.im with hy | hy
    · exact three_arcs hy hz e0 e1 e2
    · have := three_arcs (y := -ζ.im) (by linarith) (by rw [neg_sq]; exact hz) e0
        (by rw [e2]; ring) (by rw [e1]; ring)
      linarith
  have cpos : 0 < circMax u v (2 / 5) := zero_lt_one.trans_le (one_le_circ u v _ nu)
  rw [← mul_div_assoc, lt_div_iff₀ cpos]
  linarith

/-- All quotients are at most four, so the supremum defining `DWC` is a real supremum. -/
theorem quotients_bdd (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    BddAbove (quotients X) := by
  refine ⟨4, ?_⟩
  rintro q ⟨u, v, r, hu, hv, h0, h1, rfl⟩
  have a : circMax u v 1 ≤ 2 := by
    refine circ_le u v 1 fun ζ hζ => (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_mul, hζ, hu, hv]; norm_num
  have b := one_le_circ u v r hu
  have c := one_le_circ u v 1 hu
  have e : circMax u v 1 / circMax u v r ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have f : 0 ≤ circMax u v 1 / circMax u v r := div_nonneg (by linarith) (by linarith)
  nlinarith

/-- **Second theorem.** The value for `ℓ₁²` is not the value for complex `L₁` in general: already
`ℓ₁³` has a strictly larger constant. -/
theorem dwc_l1_two_lt_three : DWC (L1 2) < 21 / 10 ∧ 21 / 10 < DWC (L1 3) := by
  refine ⟨?_, ?_⟩
  · rw [dwc_l1_two_eq]; exact val_lt
  · obtain ⟨q, hq, h⟩ := exists_three
    exact h.trans_le (le_csSup (quotients_bdd _) hq)

end OAMD.CircularDW
