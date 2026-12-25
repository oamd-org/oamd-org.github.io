/-
The Kreiss matrix theorem for the exponential of a 2 x 2 matrix, with the exact constant.
`sharp_kreiss_two`: the largest value of ‖exp (t A)‖, over all A with half-plane Kreiss constant at
most K and all t ≥ 0, is K + √(K² - 1).
`ratio_two`: the supremum of M(A) / Kr(A) over stable 2 x 2 matrices is 2, and it is not attained.
Here M(A) = sup ‖exp (t A)‖ over t ≥ 0 and Kr(A) = sup Re z ‖(z - A)⁻¹‖ over Re z > 0.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Convex.Deriv

open Complex

namespace OAMD.KreissTwo

/-- `k² |Y v|² - x² |v|²` as a Hermitian form in the two coordinates of `v`. -/
lemma form_identity (Y00 Y01 Y10 Y11 v0 v1 : ℂ) (k x : ℝ) :
    k ^ 2 * (normSq (Y00 * v0 + Y01 * v1) + normSq (Y10 * v0 + Y11 * v1))
      - x ^ 2 * (normSq v0 + normSq v1)
    = (k ^ 2 * (normSq Y00 + normSq Y10) - x ^ 2) * normSq v0
      + (k ^ 2 * (normSq Y01 + normSq Y11) - x ^ 2) * normSq v1
      + 2 * ((((k ^ 2 : ℝ) : ℂ) * (star Y00 * Y01 + star Y10 * Y11)) * (star v0 * v1)).re := by
  simp [normSq_apply, -ofReal_pow]
  ring

/-- Its determinant in terms of the determinant and the Frobenius norm of `Y`. -/
lemma det_identity (Y00 Y01 Y10 Y11 : ℂ) (k x : ℝ) :
    (k ^ 2 * (normSq Y00 + normSq Y10) - x ^ 2) * (k ^ 2 * (normSq Y01 + normSq Y11) - x ^ 2)
      - normSq (((k ^ 2 : ℝ) : ℂ) * (star Y00 * Y01 + star Y10 * Y11))
    = k ^ 4 * normSq (Y00 * Y11 - Y01 * Y10)
      - k ^ 2 * x ^ 2 * (normSq Y00 + normSq Y01 + normSq Y10 + normSq Y11) + x ^ 4 := by
  simp [normSq_apply, -ofReal_pow]
  ring

/-- A nonnegative Hermitian form in two variables has a nonnegative determinant. -/
lemma form_det_nonneg (P R : ℝ) (q : ℂ)
    (h : ∀ v0 v1 : ℂ, 0 ≤ P * normSq v0 + R * normSq v1 + 2 * (q * (star v0 * v1)).re) :
    0 ≤ P * R - normSq q := by
  have hP : 0 ≤ P := by simpa using h 1 0
  have hR : 0 ≤ R := by simpa using h 0 1
  have h1 := h (-q) (P : ℂ)
  have h2 := h (-q) 1
  have e1 : (q * (star (-q) * (P : ℂ))).re = - (P * normSq q) := by
    simp [normSq_apply]; ring
  have e2 : (q * (star (-q) * 1)).re = - normSq q := by
    simp [normSq_apply]
  rw [e1] at h1
  rw [e2] at h2
  simp only [normSq_neg, normSq_ofReal, normSq_one] at h1 h2
  rcases hP.eq_or_lt with h0 | h0
  · have hn := normSq_nonneg q
    subst h0
    rcases hn.eq_or_lt with h4 | h4
    · rw [← h4]; simp
    · exfalso
      have h3 := h (((-((R + 1) / normSq q) : ℝ) : ℂ) * q) 1
      have e3 : (q * (star (((-((R + 1) / normSq q) : ℝ) : ℂ) * q) * 1)).re
          = - ((R + 1) / normSq q) * normSq q := by
        generalize (-((R + 1) / normSq q) : ℝ) = m
        simp [normSq_apply]; ring
      rw [e3] at h3
      simp only [normSq_one] at h3
      have e4 : - ((R + 1) / normSq q) * normSq q = -(R + 1) := by field_simp
      rw [e4] at h3
      linarith
  · have : 0 ≤ P * (P * R - normSq q) := by nlinarith
    exact nonneg_of_mul_nonneg_right this h0

/-- The converse, when the diagonal entries are nonnegative. -/
lemma form_nonneg (P R : ℝ) (q v0 v1 : ℂ) (hP : 0 ≤ P) (hR : 0 ≤ R)
    (h : 0 ≤ P * R - normSq q) :
    0 ≤ P * normSq v0 + R * normSq v1 + 2 * (q * (star v0 * v1)).re := by
  have h1 : |(q * (star v0 * v1)).re| ≤ ‖q‖ * (‖v0‖ * ‖v1‖) := by
    refine (abs_re_le_norm _).trans ?_
    simp
  have h2 := neg_abs_le (q * (star v0 * v1)).re
  rw [normSq_eq_norm_sq] at h ⊢
  rw [normSq_eq_norm_sq]
  set a := ‖v0‖
  set b := ‖v1‖
  set c := ‖q‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hc : 0 ≤ c := norm_nonneg _
  have h3 : 2 * (c * (a * b)) ≤ P * a ^ 2 + R * b ^ 2 := by
    apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
    have : c ^ 2 * (a * b) ^ 2 ≤ P * R * (a * b) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith [sq_nonneg (P * a ^ 2 - R * b ^ 2)]
  linarith

/-- The algebraic heart: the value of the resolvent function at the best point. -/
lemma best_point (K S a b g ν w : ℝ) (h1 : S ^ 2 = K ^ 2 - 1) (h2 : a * b = g ^ 2)
    (h3 : S * w = ν * g) :
    ((K * w) ^ 2 + 2 * a * (K * w) + a ^ 2 * ν ^ 2) * ((K * w) ^ 2 + 2 * b * (K * w) + b ^ 2 * ν ^ 2)
      + w ^ 4
    = w ^ 2 * (((K * w) ^ 2 + 2 * a * (K * w) + a ^ 2 * ν ^ 2)
      + ((K * w) ^ 2 + 2 * b * (K * w) + b ^ 2 * ν ^ 2) + (2 * K * g + S * (ν * (a + b))) ^ 2) := by
  grind

/-- The scalar inequality behind the bound. -/
lemma final_scalar (H G p : ℝ) (hH : 1 ≤ H) (hG : 0 ≤ G) (hp : 0 ≤ p) (hG1 : G ≤ 1 - p) :
    ((H + 1) * G + (H - 1) * (1 + p)) ^ 2 ≤ 4 * ((H - 1) * (H - p ^ 2) + H * G ^ 2) := by
  have key : 4 * ((H - 1) * (H - p ^ 2) + H * G ^ 2) - ((H + 1) * G + (H - 1) * (1 + p)) ^ 2
      = (H - 1) * ((1 - p - G) * ((H - 1) * (1 - p + G) + 2 * (H + 1) * (1 + p))) := by ring
  have : 0 ≤ (H - 1) * ((1 - p - G) * ((H - 1) * (1 - p + G) + 2 * (H + 1) * (1 + p))) := by
    apply mul_nonneg (by linarith)
    apply mul_nonneg (by linarith)
    have h1 : 0 ≤ (H - 1) * (1 - p + G) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (H + 1) * (1 + p) := mul_nonneg (by linarith) (by linarith)
    linarith
  linarith



lemma two_mul_le_exp_sub (x : ℝ) (hx : 0 ≤ x) :
    2 * x * Real.exp (-x) ≤ 1 - Real.exp (-x) ^ 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (-x)
  set E := Real.exp x
  set e := Real.exp (-x)
  have hE : 0 < E := Real.exp_pos _
  have h4 : 2 * x * E ≤ E ^ 2 - 1 := by nlinarith [mul_nonneg hx hx, mul_nonneg hx (mul_nonneg hx hx)]
  have h5 : e ^ 2 * (2 * x * E) ≤ e ^ 2 * (E ^ 2 - 1) := mul_le_mul_of_nonneg_left h4 (by positivity)
  have h6 : e ^ 2 * (2 * x * E) = 2 * x * e := by
    calc e ^ 2 * (2 * x * E) = 2 * x * e * (E * e) := by ring
      _ = _ := by rw [h2]; ring
  have h7 : e ^ 2 * (E ^ 2 - 1) = 1 - e ^ 2 := by
    calc e ^ 2 * (E ^ 2 - 1) = (E * e) ^ 2 - e ^ 2 := by ring
      _ = _ := by rw [h2]; ring
  linarith

lemma convex_expsub : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x => Real.exp x - Real.exp (-x)) := by
  have h1 : ∀ x : ℝ, HasDerivAt (fun x => Real.exp x - Real.exp (-x)) (Real.exp x + Real.exp (-x)) x := by
    intro x
    have := (Real.hasDerivAt_exp x).sub ((hasDerivAt_neg x).exp)
    convert this using 1; ring
  have h2 : ∀ x : ℝ, HasDerivAt (fun x => Real.exp x + Real.exp (-x)) (Real.exp x - Real.exp (-x)) x := by
    intro x
    have := (Real.hasDerivAt_exp x).add ((hasDerivAt_neg x).exp)
    convert this using 1; ring
  have d1 : deriv (fun x => Real.exp x - Real.exp (-x)) = fun x => Real.exp x + Real.exp (-x) :=
    funext fun x => (h1 x).deriv
  have d2 : deriv (fun x => Real.exp x + Real.exp (-x)) = fun x => Real.exp x - Real.exp (-x) :=
    funext fun x => (h2 x).deriv
  apply convexOn_of_deriv2_nonneg' (convex_Ici 0)
  · exact fun x _ => (h1 x).differentiableAt.differentiableWithinAt
  · rw [d1]; exact fun x _ => (h2 x).differentiableAt.differentiableWithinAt
  · intro x hx
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id]
    rw [d1, d2]
    have hx' : (0 : ℝ) ≤ x := hx
    have : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
    simpa using this

lemma sinh_ratio (p q : ℝ) (hq : 0 ≤ q) (hqp : q ≤ p) :
    p * (Real.exp q - Real.exp (-q)) ≤ q * (Real.exp p - Real.exp (-p)) := by
  rcases (hq.trans hqp).eq_or_lt with h0 | h0
  · have : q = 0 := by linarith
    subst this; simp [← h0]
  · have hm0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := by simp
    have hmp : p ∈ Set.Ici (0 : ℝ) := by simpa using h0.le
    have k1 : 0 ≤ 1 - q / p := by rw [sub_nonneg, div_le_one h0]; exact hqp
    have k2 : 0 ≤ q / p := by positivity
    have h := convex_expsub.2 hm0 hmp k1 k2 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, neg_zero, sub_self, Real.exp_zero] at h
    have e : q / p * p = q := by field_simp
    rw [e] at h
    calc p * (Real.exp q - Real.exp (-q)) ≤ p * (q / p * (Real.exp p - Real.exp (-p))) :=
          mul_le_mul_of_nonneg_left h h0.le
      _ = _ := by field_simp

/-- Schwarz-Pick for the exponential on the real axis. -/
lemma sp_real_aux (X Y : ℝ) (hY : 0 ≤ Y) (hXY : Y ≤ X) :
    4 * X * Y * (Real.exp (-X) - Real.exp (-Y)) ^ 2
      ≤ (1 - Real.exp (-X) ^ 2) * (1 - Real.exp (-Y) ^ 2) * (X - Y) ^ 2 := by
  have h := sinh_ratio ((X + Y) / 2) ((X - Y) / 2) (by linarith) (by linarith)
  -- m = exp(-X/2), n = exp(-Y/2)
  set m := Real.exp (-X / 2) with hm
  set n := Real.exp (-Y / 2) with hn
  have hm0 : 0 < m := Real.exp_pos _
  have hn0 : 0 < n := Real.exp_pos _
  have e1 : Real.exp (-X) = m ^ 2 := by rw [hm, sq, ← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-Y) = n ^ 2 := by rw [hn, sq, ← Real.exp_add]; congr 1; ring
  have f1 : Real.exp ((X - Y) / 2) * m = n := by rw [hm, hn, ← Real.exp_add]; congr 1; ring
  have f2 : Real.exp (-((X - Y) / 2)) * n = m := by rw [hm, hn, ← Real.exp_add]; congr 1; ring
  have f3 : Real.exp ((X + Y) / 2) * (m * n) = 1 := by
    rw [hm, hn, ← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]; congr 1; ring
  have f4 : Real.exp (-((X + Y) / 2)) = m * n := by rw [hm, hn, ← Real.exp_add]; congr 1; ring
  rw [e1, e2]
  -- multiply the ratio inequality by m*n
  have h1 : (X + Y) / 2 * (n ^ 2 - m ^ 2) ≤ (X - Y) / 2 * (1 - (m * n) ^ 2) := by
    have := mul_le_mul_of_nonneg_right h (mul_nonneg hm0.le hn0.le)
    have g1 : (X + Y) / 2 * (Real.exp ((X - Y) / 2) - Real.exp (-((X - Y) / 2))) * (m * n)
        = (X + Y) / 2 * (n ^ 2 - m ^ 2) := by
      calc _ = (X + Y) / 2 * ((Real.exp ((X - Y) / 2) * m) * n - (Real.exp (-((X - Y) / 2)) * n) * m) := by ring
        _ = _ := by rw [f1, f2]; ring
    have g2 : (X - Y) / 2 * (Real.exp ((X + Y) / 2) - Real.exp (-((X + Y) / 2))) * (m * n)
        = (X - Y) / 2 * (1 - (m * n) ^ 2) := by
      calc _ = (X - Y) / 2 * ((Real.exp ((X + Y) / 2) * (m * n)) - Real.exp (-((X + Y) / 2)) * (m * n)) := by ring
        _ = _ := by rw [f3, f4]; ring
    rw [g1, g2] at this
    exact this
  have hnm : 0 ≤ n ^ 2 - m ^ 2 := by
    rw [← e1, ← e2, sub_nonneg]; exact Real.exp_le_exp.mpr (by linarith)
  have h2 : ((X + Y) * (n ^ 2 - m ^ 2)) ^ 2 ≤ ((X - Y) * (1 - (m * n) ^ 2)) ^ 2 := by
    apply pow_le_pow_left₀ (mul_nonneg (by linarith) hnm)
    linarith
  nlinarith

lemma sp_real (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    4 * X * Y * (Real.exp (-X) - Real.exp (-Y)) ^ 2
      ≤ (1 - Real.exp (-X) ^ 2) * (1 - Real.exp (-Y) ^ 2) * (X - Y) ^ 2 := by
  rcases le_total Y X with h | h
  · exact sp_real_aux X Y hY h
  · have := sp_real_aux Y X hX h
    calc _ = 4 * Y * X * (Real.exp (-Y) - Real.exp (-X)) ^ 2 := by ring
      _ ≤ _ := this
      _ = _ := by ring

lemma sin_le_self' (x : ℝ) (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have hmono : MonotoneOn (fun x : ℝ => x - Real.sin x) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro y _
      have : HasDerivAt (fun x : ℝ => x - Real.sin x) (1 - Real.cos y) y :=
        (hasDerivAt_id y).sub (Real.hasDerivAt_sin y)
      rw [this.deriv]
      linarith [Real.cos_le_one y]
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp at this
  linarith

lemma cos_lower (θ : ℝ) : 1 - θ ^ 2 / 2 ≤ Real.cos θ := by
  have hmono : MonotoneOn (fun x : ℝ => Real.cos x + x ^ 2 / 2) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro y hy
      have : HasDerivAt (fun x : ℝ => Real.cos x + x ^ 2 / 2) (-Real.sin y + y) y := by
        have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) y y := by
          have h := (hasDerivAt_pow 2 y).div_const 2
          have e : ((2 : ℕ) : ℝ) * y ^ (2 - 1) / 2 = y := by norm_num
          rw [e] at h
          exact h
        exact (Real.hasDerivAt_cos y).add h2
      rw [this.deriv]
      have hy0 : 0 ≤ y := by
        have := interior_subset hy
        exact this
      linarith [sin_le_self' y hy0]
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (abs_nonneg θ)) (abs_nonneg θ)
  simp only [Real.cos_zero, Real.cos_abs, sq_abs] at this
  linarith

/-- Schwarz-Pick for `z ↦ exp (t z)` on the left half-plane, two points, with time absorbed. -/
lemma sp_exp (X Y Z : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    4 * X * Y * (Real.exp (-X) ^ 2 + Real.exp (-Y) ^ 2 - 2 * (Real.exp (-X) * Real.exp (-Y)) * Real.cos Z)
      ≤ (1 - Real.exp (-X) ^ 2) * (1 - Real.exp (-Y) ^ 2) * ((X - Y) ^ 2 + Z ^ 2) := by
  have h1 := sp_real X Y hX hY
  have h2 := two_mul_le_exp_sub X hX
  have h3 := two_mul_le_exp_sub Y hY
  have h4 := cos_lower Z
  have p1 := Real.exp_pos (-X)
  have p2 := Real.exp_pos (-Y)
  set e := Real.exp (-X)
  set f := Real.exp (-Y)
  have h5 : (2 * X * e) * (2 * Y * f) ≤ (1 - e ^ 2) * (1 - f ^ 2) :=
    mul_le_mul h2 h3 (by positivity) ((by positivity : 0 ≤ 2 * X * e).trans h2)
  have h6 : (2 * X * e) * (2 * Y * f) * Z ^ 2 ≤ (1 - e ^ 2) * (1 - f ^ 2) * Z ^ 2 :=
    mul_le_mul_of_nonneg_right h5 (sq_nonneg _)
  have h7 : 4 * X * Y * (2 * (e * f)) * (1 - Z ^ 2 / 2) ≤ 4 * X * Y * (2 * (e * f)) * Real.cos Z :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  nlinarith



/-- The complex plane `ℂ²` with its Euclidean norm. -/
abbrev E := EuclideanSpace ℂ (Fin 2)

lemma norm_sq_E (v : E) : ‖v‖ ^ 2 = normSq (v 0) + normSq (v 1) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, normSq_eq_norm_sq, normSq_eq_norm_sq]

lemma coords (A : E →L[ℂ] E) : ∃ p q r s : ℂ, ∀ v : E,
    A v 0 = p * v 0 + q * v 1 ∧ A v 1 = r * v 0 + s * v 1 := by
  refine ⟨A (EuclideanSpace.single 0 1) 0, A (EuclideanSpace.single 1 1) 0,
    A (EuclideanSpace.single 0 1) 1, A (EuclideanSpace.single 1 1) 1, fun v => ?_⟩
  have hv : v = v 0 • EuclideanSpace.single 0 (1 : ℂ) + v 1 • EuclideanSpace.single 1 (1 : ℂ) := by
    ext i; fin_cases i <;> simp
  have h : A v = v 0 • A (EuclideanSpace.single 0 1) + v 1 • A (EuclideanSpace.single 1 1) := by
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
  constructor <;> rw [h] <;> simp <;> ring

lemma det_of_lower (Y : E →L[ℂ] E) (p q r s : ℂ)
    (hY : ∀ v : E, Y v 0 = p * v 0 + q * v 1 ∧ Y v 1 = r * v 0 + s * v 1)
    (k x : ℝ) (hx : 0 ≤ x) (h : ∀ v : E, x * ‖v‖ ≤ k * ‖Y v‖) :
    0 ≤ k ^ 4 * normSq (p * s - q * r)
      - k ^ 2 * x ^ 2 * (normSq p + normSq q + normSq r + normSq s) + x ^ 4 := by
  rw [← det_identity]
  apply form_det_nonneg
  intro v0 v1
  rw [← form_identity]
  have h1 := h (!₂[v0, v1])
  have h2 : (x * ‖(!₂[v0, v1] : E)‖) ^ 2 ≤ (k * ‖Y (!₂[v0, v1])‖) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, mul_pow, norm_sq_E, norm_sq_E, (hY _).1, (hY _).2] at h2
  simp at h2
  linarith

lemma nonneg_of_sum_mul (P R : ℝ) (h1 : 0 ≤ P + R) (h2 : 0 ≤ P * R) : 0 ≤ P ∧ 0 ≤ R := by
  constructor <;> by_contra hc <;> push Not at hc <;> nlinarith

lemma lower_of_det (Y : E →L[ℂ] E) (p q r s : ℂ)
    (hY : ∀ v : E, Y v 0 = p * v 0 + q * v 1 ∧ Y v 1 = r * v 0 + s * v 1)
    (k x : ℝ)
    (hd : 0 ≤ k ^ 4 * normSq (p * s - q * r)
      - k ^ 2 * x ^ 2 * (normSq p + normSq q + normSq r + normSq s) + x ^ 4)
    (ht : 2 * x ^ 2 ≤ k ^ 2 * (normSq p + normSq q + normSq r + normSq s)) (v : E) :
    x ^ 2 * ‖v‖ ^ 2 ≤ k ^ 2 * ‖Y v‖ ^ 2 := by
  rw [← det_identity] at hd
  have hq := normSq_nonneg (((k ^ 2 : ℝ) : ℂ) * (star p * q + star r * s))
  obtain ⟨hP, hR⟩ := nonneg_of_sum_mul (k ^ 2 * (normSq p + normSq r) - x ^ 2)
    (k ^ 2 * (normSq q + normSq s) - x ^ 2) (by linarith) (by linarith)
  have := form_nonneg _ _ _ (v 0) (v 1) hP hR hd
  rw [← form_identity] at this
  rw [norm_sq_E, norm_sq_E, (hY v).1, (hY v).2]
  linarith

lemma upper_of_det (T : E →L[ℂ] E) (p q r s : ℂ)
    (hT : ∀ v : E, T v 0 = p * v 0 + q * v 1 ∧ T v 1 = r * v 0 + s * v 1)
    (m : ℝ) (hm : 0 < m)
    (hF : m ^ 2 * (normSq p + normSq q + normSq r + normSq s) ≤ m ^ 4 + normSq (p * s - q * r))
    (hd : normSq (p * s - q * r) ≤ m ^ 4) : ‖T‖ ≤ m := by
  have e := det_identity p q r s 1 m
  have hq := normSq_nonneg (((1 ^ 2 : ℝ) : ℂ) * (star p * q + star r * s))
  have hsum : 0 ≤ m ^ 2 * (2 * m ^ 2 - (normSq p + normSq q + normSq r + normSq s)) := by nlinarith
  have hsum' := nonneg_of_mul_nonneg_right hsum (by positivity)
  obtain ⟨hP, hR⟩ := nonneg_of_sum_mul (-(1 ^ 2 * (normSq p + normSq r) - m ^ 2))
    (-(1 ^ 2 * (normSq q + normSq s) - m ^ 2)) (by linarith) (by nlinarith)
  refine ContinuousLinearMap.opNorm_le_bound _ hm.le fun v => ?_
  have h := form_nonneg _ _ (-(((1 ^ 2 : ℝ) : ℂ) * (star p * q + star r * s))) (v 0) (v 1) hP hR
    (by rw [normSq_neg]; linarith)
  have f := form_identity p q r s (v 0) (v 1) 1 m
  simp only [neg_mul, neg_re] at h
  have h2 : ‖T v‖ ^ 2 ≤ (m * ‖v‖) ^ 2 := by
    rw [mul_pow, norm_sq_E, norm_sq_E, (hT v).1, (hT v).2]
    linarith
  exact le_of_sq_le_sq h2 (by positivity)

/-- Step 4 of the proof, for real numbers. -/
lemma final_real (h K S g B M U V c : ℝ) (hh : 1 < h) (hK : 2 * (h * K) = h ^ 2 + 1)
    (hS : 2 * (h * S) = h ^ 2 - 1) (hS0 : 0 ≤ S) (hK0 : 0 ≤ K) (hg : 0 ≤ g) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hU1 : U ≤ 1) (hV1 : V ≤ 1)
    (h1 : (2 * g * B) ^ 2 ≤ (1 - U ^ 2) * (1 - V ^ 2)) (h2 : (B * M) ^ 2 ≤ (1 + U * V) ^ 2)
    (hc : c ≤ (2 * K * g + S * M) ^ 2) :
    h ^ 2 * (U ^ 2 + V ^ 2 + B ^ 2 * c) ≤ h ^ 4 + (U * V) ^ 2 := by
  have hUV : 0 ≤ U * V := mul_nonneg hU hV
  have hn : 0 ≤ (1 - U ^ 2) * (1 - V ^ 2) := mul_nonneg (by nlinarith) (by nlinarith)
  obtain ⟨G, hG0, hG⟩ : ∃ G : ℝ, 0 ≤ G ∧ G ^ 2 = (1 - U ^ 2) * (1 - V ^ 2) :=
    ⟨Real.sqrt _, Real.sqrt_nonneg _, Real.sq_sqrt hn⟩
  have h3 : 2 * g * B ≤ G := le_of_sq_le_sq (by rw [hG]; exact h1) hG0
  have h4 : B * M ≤ 1 + U * V := le_of_sq_le_sq h2 (by linarith)
  have hUV1 : U * V ≤ 1 := by nlinarith
  have hG1 : G ≤ 1 - U * V := by
    apply le_of_sq_le_sq _ (by linarith)
    rw [hG]; nlinarith [sq_nonneg (U - V)]
  have h5 : B ^ 2 * c ≤ (K * G + S * (1 + U * V)) ^ 2 := by
    calc B ^ 2 * c ≤ B ^ 2 * (2 * K * g + S * M) ^ 2 := mul_le_mul_of_nonneg_left hc (sq_nonneg _)
      _ = (K * (2 * g * B) + S * (B * M)) ^ 2 := by ring
      _ ≤ _ := by
        apply pow_le_pow_left₀ (by positivity)
        exact add_le_add (mul_le_mul_of_nonneg_left h3 hK0) (mul_le_mul_of_nonneg_left h4 hS0)
  have h6 := final_scalar (h ^ 2) G (U * V) (by nlinarith) hG0 hUV hG1
  have h7 : ((h ^ 2 + 1) * G + (h ^ 2 - 1) * (1 + U * V)) ^ 2
      = 4 * (h ^ 2 * (K * G + S * (1 + U * V)) ^ 2) := by
    rw [← hK, ← hS]; ring
  have h8 : h ^ 2 * (B ^ 2 * c) ≤ h ^ 2 * (K * G + S * (1 + U * V)) ^ 2 :=
    mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
  have h9 : U ^ 2 + V ^ 2 = 1 + (U * V) ^ 2 - G ^ 2 := by rw [hG]; ring
  have h10 : h ^ 2 * (U ^ 2 + V ^ 2) = h ^ 2 * (1 + (U * V) ^ 2 - G ^ 2) := by rw [h9]
  nlinarith



/-! Module identities for operators, proved pointwise. -/
lemma op_smul_mul (c : ℂ) (X Y : E →L[ℂ] E) : (c • X) * Y = c • (X * Y) :=
  ContinuousLinearMap.ext fun _ => rfl
lemma op_mul_smul (c : ℂ) (X Y : E →L[ℂ] E) : X * (c • Y) = c • (X * Y) :=
  ContinuousLinearMap.ext fun v => X.map_smul c (Y v)
lemma op_zero_smul (X : E →L[ℂ] E) : (0 : ℂ) • X = 0 :=
  ContinuousLinearMap.ext fun v => zero_smul ℂ (X v)
lemma op_smul_zero (c : ℂ) : c • (0 : E →L[ℂ] E) = 0 :=
  ContinuousLinearMap.ext fun _ => smul_zero c
lemma op_add_smul (c d : ℂ) (X : E →L[ℂ] E) : (c + d) • X = c • X + d • X :=
  ContinuousLinearMap.ext fun v => add_smul c d (X v)
lemma op_sub_smul (c d : ℂ) (X : E →L[ℂ] E) : (c - d) • X = c • X - d • X :=
  ContinuousLinearMap.ext fun v => sub_smul c d (X v)
lemma op_neg_smul (c : ℂ) (X : E →L[ℂ] E) : (-c) • X = -(c • X) :=
  ContinuousLinearMap.ext fun v => neg_smul c (X v)
lemma op_smul_pow (c : ℂ) (X : E →L[ℂ] E) (n : ℕ) : (c • X) ^ n = c ^ n • X ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, op_smul_mul, op_mul_smul, smul_smul, pow_succ, pow_succ]

lemma pow_of_mul_self (N : E →L[ℂ] E) (δ : ℂ) (hN : N * N = δ • N) (n : ℕ) :
    N ^ (n + 1) = δ ^ n • N := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, op_smul_mul, hN, smul_smul, pow_succ]

lemma exp_of_mul_self (N : E →L[ℂ] E) (δ t : ℂ) (hN : N * N = δ • N) :
    ∃ g : ℂ, NormedSpace.exp (t • N) = 1 + g • N ∧ g * δ = cexp (t * δ) - 1 ∧ (δ = 0 → g = t) := by
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t • N)
  by_cases hδ : δ = 0
  · refine ⟨t, ?_, by simp [hδ], fun _ => rfl⟩
    have h2 : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (t • N) ^ n)
        (∑ n ∈ Finset.range 2, ((n.factorial : ℂ)⁻¹) • (t • N) ^ n) := by
      apply hasSum_sum_of_ne_finset_zero
      intro n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by simp at hn; omega⟩
      rw [op_smul_pow, pow_of_mul_self N δ hN (m + 1), hδ, zero_pow (Nat.succ_ne_zero m), op_zero_smul,
        op_smul_zero, op_smul_zero]
    rw [hs.unique h2]
    simp [Finset.sum_range_succ]
  · refine ⟨(cexp (t * δ) - 1) * δ⁻¹, ?_, by field_simp, fun h => absurd h hδ⟩
    have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t * δ)
    have h2 := h1.smul_const (δ⁻¹ • N)
    have h3 := (hasSum_ite_eq (0 : ℕ) ((1 : E →L[ℂ] E) - δ⁻¹ • N))
    have h4 := h2.add h3
    have h5 : (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (t • N) ^ n)
        = fun n : ℕ => ((n.factorial : ℂ)⁻¹ • (t * δ) ^ n) • (δ⁻¹ • N)
          + (if n = 0 then ((1 : E →L[ℂ] E) - δ⁻¹ • N) else 0) := by
      funext n
      rcases n with _ | n
      · simp
      · rw [op_smul_pow, pow_of_mul_self N δ hN n]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, add_zero, smul_smul, smul_eq_mul]
        congr 1
        field_simp
        ring
    rw [h5] at hs
    rw [hs.unique h4, ← Complex.exp_eq_exp_ℂ, sub_mul, op_sub_smul, one_mul, smul_smul]
    abel

lemma exp_shift (B : E →L[ℂ] E) (c : ℂ) :
    NormedSpace.exp (c • (1 : E →L[ℂ] E) + B) = cexp c • NormedSpace.exp B := by
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)
  have h1 : Commute (c • (1 : E →L[ℂ] E)) B := by
    change (c • (1 : E →L[ℂ] E)) * B = B * (c • (1 : E →L[ℂ] E))
    rw [op_smul_mul, op_mul_smul, one_mul, mul_one]
  rw [NormedSpace.exp_add_of_commute h1]
  have h2 := NormedSpace.algebraMap_exp_comm (𝕂 := ℂ) (𝔸 := E →L[ℂ] E) c
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h2
  rw [← h2, ← Complex.exp_eq_exp_ℂ, op_smul_mul, one_mul]

lemma normSq_cexp (z : ℂ) : normSq (cexp z) = Real.exp z.re ^ 2 := by
  rw [normSq_eq_norm_sq, Complex.norm_exp]

lemma normSq_cexp_sub (z w : ℂ) : normSq (cexp z - cexp w)
    = Real.exp z.re ^ 2 + Real.exp w.re ^ 2
      - 2 * (Real.exp z.re * Real.exp w.re) * Real.cos (z.im - w.im) := by
  rw [normSq_apply, sub_re, sub_im, exp_re, exp_re, exp_im, exp_im, Real.cos_sub]
  have h1 := Real.sin_sq_add_cos_sq z.im
  have h2 := Real.sin_sq_add_cos_sq w.im
  linear_combination (Real.exp z.re) ^ 2 * h1 + (Real.exp w.re) ^ 2 * h2

/-- The exponential of a two-dimensional operator, with the Schwarz-Pick estimate. -/
lemma exp_two (A : E →L[ℂ] E) (l m : ℂ) (hCH : A * A = (l + m) • A - (l * m) • (1 : E →L[ℂ] E))
    (t : ℝ) (ht : 0 < t) (hl : l.re < 0) (hm : m.re < 0) :
    ∃ α β : ℂ, NormedSpace.exp ((t : ℂ) • A) = α • (1 : E →L[ℂ] E) + β • A
      ∧ α + β * l = cexp (t * l) ∧ α + β * m = cexp (t * m)
      ∧ 4 * (l.re * m.re) * normSq β
          ≤ (1 - normSq (cexp (t * l))) * (1 - normSq (cexp (t * m))) := by
  have hN : (A - m • (1 : E →L[ℂ] E)) * (A - m • (1 : E →L[ℂ] E))
      = (l - m) • (A - m • (1 : E →L[ℂ] E)) := by
    rw [sub_mul, mul_sub, mul_sub, hCH]
    simp only [op_smul_mul, op_mul_smul, one_mul, mul_one, smul_sub, smul_smul, op_sub_smul, op_add_smul,
      sub_mul]
    abel
  obtain ⟨g, hg1, hg2, hg3⟩ := exp_of_mul_self _ (l - m) (t : ℂ) hN
  have hsplit : (t : ℂ) • A = ((t : ℂ) * m) • (1 : E →L[ℂ] E) + (t : ℂ) • (A - m • (1 : E →L[ℂ] E)) := by
    rw [smul_sub, smul_smul]; abel
  have hexp : cexp (t * l) = cexp (t * m) * cexp (t * (l - m)) := by
    rw [← Complex.exp_add]; congr 1; ring
  refine ⟨cexp (t * m) * (1 - g * m), cexp (t * m) * g, ?_, ?_, by ring, ?_⟩
  · rw [hsplit, exp_shift, hg1, smul_add, smul_smul, smul_sub, smul_smul, mul_sub, mul_one, op_sub_smul,
      mul_assoc]
    abel
  · rw [hexp]; linear_combination cexp (t * m) * hg2
  · have hre : ∀ z : ℂ, ((t : ℂ) * z).re = -(-(t * z.re)) := by intro z; simp
    have him : ∀ z : ℂ, ((t : ℂ) * z).im = t * z.im := by intro z; simp
    have hX : 0 ≤ -(t * l.re) := by nlinarith
    have hY : 0 ≤ -(t * m.re) := by nlinarith
    by_cases hδ : l - m = 0
    · have hlm : l = m := sub_eq_zero.mp hδ
      rw [hg3 hδ, normSq_mul, normSq_ofReal, normSq_cexp, normSq_cexp, hlm, hre]
      have h1 := two_mul_le_exp_sub _ hY
      have h2 : 0 ≤ 2 * -(t * m.re) * Real.exp (- -(t * m.re)) := by positivity
      have h3 := mul_le_mul h1 h1 h2 (h2.trans h1)
      calc _ = 2 * -(t * m.re) * Real.exp (- -(t * m.re)) * (2 * -(t * m.re) * Real.exp (- -(t * m.re))) := by
            ring
        _ ≤ _ := h3
    · have h1 := sp_exp _ _ (t * l.im - t * m.im) hX hY
      have h2 : cexp (t * m) * g * (l - m) = cexp (t * l) - cexp (t * m) := by
        rw [hexp]; linear_combination cexp (t * m) * hg2
      have h3 : normSq (cexp (t * m) * g) * normSq (l - m) = normSq (cexp (t * l) - cexp (t * m)) := by
        rw [← normSq_mul, h2]
      rw [normSq_cexp_sub, hre, hre, him, him] at h3
      rw [← h3] at h1
      have h4 : 0 < normSq (l - m) := normSq_pos.mpr hδ
      have h5 : (-(t * l.re) - -(t * m.re)) ^ 2 + (t * l.im - t * m.im) ^ 2 = t ^ 2 * normSq (l - m) := by
        rw [normSq_apply, sub_re, sub_im]; ring
      rw [h5] at h1
      rw [normSq_cexp, normSq_cexp, hre, hre]
      have h6 : 0 < t ^ 2 * normSq (l - m) := by positivity
      apply le_of_mul_le_mul_right _ h6
      linarith



/-- Resolvent hypothesis in lower-bound form. -/
def LB (K : ℝ) (A : E →L[ℂ] E) : Prop :=
  ∀ z : ℂ, 0 < z.re → ∀ v : E, z.re * ‖v‖ ≤ K * ‖z • v - A v‖

lemma entries_sub (A : E →L[ℂ] E) (p q r s : ℂ)
    (hA : ∀ v : E, A v 0 = p * v 0 + q * v 1 ∧ A v 1 = r * v 0 + s * v 1) (z : ℂ) (v : E) :
    (z • (1 : E →L[ℂ] E) - A) v 0 = (z - p) * v 0 + (-q) * v 1
      ∧ (z • (1 : E →L[ℂ] E) - A) v 1 = (-r) * v 0 + (z - s) * v 1 := by
  constructor
  · change z * v 0 - A v 0 = _
    rw [(hA v).1]; ring
  · change z * v 1 - A v 1 = _
    rw [(hA v).2]; ring

lemma entries_comb (A : E →L[ℂ] E) (p q r s : ℂ)
    (hA : ∀ v : E, A v 0 = p * v 0 + q * v 1 ∧ A v 1 = r * v 0 + s * v 1) (α β : ℂ) (v : E) :
    (α • (1 : E →L[ℂ] E) + β • A) v 0 = (α + β * p) * v 0 + (β * q) * v 1
      ∧ (α • (1 : E →L[ℂ] E) + β • A) v 1 = (β * r) * v 0 + (α + β * s) * v 1 := by
  constructor
  · change α * v 0 + β * A v 0 = _
    rw [(hA v).1]; ring
  · change α * v 1 + β * A v 1 = _
    rw [(hA v).2]; ring

lemma cayley (A : E →L[ℂ] E) (p q r s l m : ℂ)
    (hA : ∀ v : E, A v 0 = p * v 0 + q * v 1 ∧ A v 1 = r * v 0 + s * v 1)
    (h1 : l + m = p + s) (h2 : l * m = p * s - q * r) :
    A * A = (l + m) • A - (l * m) • (1 : E →L[ℂ] E) := by
  rw [h1, h2]
  refine ContinuousLinearMap.ext fun v => ?_
  ext i
  fin_cases i
  · change A (A v) 0 = (p + s) * A v 0 - (p * s - q * r) * v 0
    rw [(hA (A v)).1, (hA v).1, (hA v).2]; ring
  · change A (A v) 1 = (p + s) * A v 1 - (p * s - q * r) * v 1
    rw [(hA (A v)).2, (hA v).1, (hA v).2]; ring

/-- Steps 1 and 2: the resolvent bound at one point `z` limits the off-diagonal entry. -/
lemma c2_bound (A : E →L[ℂ] E) (p q r s l m : ℂ)
    (hA : ∀ v : E, A v 0 = p * v 0 + q * v 1 ∧ A v 1 = r * v 0 + s * v 1)
    (h1 : l + m = p + s) (h2 : l * m = p * s - q * r) (hl : l.re < 0) (hm : m.re < 0)
    (K S g M : ℝ) (hS : S ^ 2 = K ^ 2 - 1) (hS0 : 0 < S) (hK0 : 0 < K) (hLB : LB K A)
    (hg0 : 0 < g) (hg : g ^ 2 = l.re * m.re) (hM0 : 0 < M)
    (hM : M ^ 2 = (l.re + m.re) ^ 2 + (l.im - m.im) ^ 2) :
    normSq p + normSq q + normSq r + normSq s - normSq l - normSq m ≤ (2 * K * g + S * M) ^ 2 := by
  obtain ⟨a, ha⟩ : ∃ a, a = -l.re := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = -m.re := ⟨_, rfl⟩
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hab : 0 < a + b := by linarith
  obtain ⟨ν, hν⟩ : ∃ ν, ν = M / (a + b) := ⟨_, rfl⟩
  have hν0 : 0 < ν := by rw [hν]; positivity
  have hνM : ν * (a + b) = M := by rw [hν]; field_simp
  obtain ⟨w, hw⟩ : ∃ w, w = ν * g / S := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  have hSw : S * w = ν * g := by rw [hw]; field_simp
  obtain ⟨y, hy⟩ : ∃ y, y = (b * l.im + a * m.im) / (a + b) := ⟨_, rfl⟩
  have hyab : y * (a + b) = b * l.im + a * m.im := by rw [hy]; field_simp
  have hν2 : ν ^ 2 * (a + b) ^ 2 = (a + b) ^ 2 + (l.im - m.im) ^ 2 := by
    rw [← mul_pow, hνM, hM, ha, hb]; ring
  let z : ℂ := ⟨K * w, y⟩
  have hzre : z.re = K * w := rfl
  have hzim : z.im = y := rfl
  have hzpos : 0 < z.re := by rw [hzre]; positivity
  have hd := det_of_lower (z • (1 : E →L[ℂ] E) - A) (z - p) (-q) (-r) (z - s)
    (entries_sub A p q r s hA z) K (K * w) (by positivity) (fun v => by
      have := hLB z hzpos v
      rw [hzre] at this
      exact this)
  have e1 : (z - p) * (z - s) - (-q) * (-r) = (z - l) * (z - m) := by
    linear_combination z * h1 - h2
  have h1re : l.re + m.re = p.re + s.re := by simpa using congrArg Complex.re h1
  have h1im : l.im + m.im = p.im + s.im := by simpa using congrArg Complex.im h1
  have e2 : normSq (z - p) + normSq (-q) + normSq (-r) + normSq (z - s)
      = normSq (z - l) + normSq (z - m)
        + (normSq p + normSq q + normSq r + normSq s - normSq l - normSq m) := by
    simp only [normSq_apply, sub_re, sub_im, neg_re, neg_im]
    linear_combination 2 * z.re * h1re + 2 * z.im * h1im
  have hl2 : (y - l.im) ^ 2 = a ^ 2 * ν ^ 2 - a ^ 2 := by
    have h3 : (y - l.im) * (a + b) = a * (m.im - l.im) := by linear_combination hyab
    have h4 : (y - l.im) ^ 2 * (a + b) ^ 2 = (a ^ 2 * ν ^ 2 - a ^ 2) * (a + b) ^ 2 := by
      rw [← mul_pow, h3]; linear_combination (-a ^ 2) * hν2
    exact mul_right_cancel₀ (by positivity) h4
  have hm2 : (y - m.im) ^ 2 = b ^ 2 * ν ^ 2 - b ^ 2 := by
    have h3 : (y - m.im) * (a + b) = b * (l.im - m.im) := by linear_combination hyab
    have h4 : (y - m.im) ^ 2 * (a + b) ^ 2 = (b ^ 2 * ν ^ 2 - b ^ 2) * (a + b) ^ 2 := by
      rw [← mul_pow, h3]; linear_combination (-b ^ 2) * hν2
    exact mul_right_cancel₀ (by positivity) h4
  have e3 : normSq (z - l) = (K * w) ^ 2 + 2 * a * (K * w) + a ^ 2 * ν ^ 2 := by
    rw [normSq_apply, sub_re, sub_im, hzre, hzim, ha]
    rw [ha] at hl2
    linear_combination hl2
  have e4 : normSq (z - m) = (K * w) ^ 2 + 2 * b * (K * w) + b ^ 2 * ν ^ 2 := by
    rw [normSq_apply, sub_re, sub_im, hzre, hzim, hb]
    rw [hb] at hm2
    linear_combination hm2
  have bp := best_point K S a b g ν w hS (by rw [hg, ha, hb]; ring) hSw
  rw [hνM] at bp
  rw [e1, e2, normSq_mul, e3, e4] at hd
  generalize (K * w) ^ 2 + 2 * a * (K * w) + a ^ 2 * ν ^ 2 = P at hd bp
  generalize (K * w) ^ 2 + 2 * b * (K * w) + b ^ 2 * ν ^ 2 = Q at hd bp
  generalize normSq p + normSq q + normSq r + normSq s - normSq l - normSq m = c at hd ⊢
  have h5 : 0 ≤ K ^ 4 * w ^ 2 * ((2 * K * g + S * M) ^ 2 - c) := by
    calc 0 ≤ _ := hd
      _ = _ := by linear_combination K ^ 4 * bp
  have h6 := nonneg_of_mul_nonneg_right h5 (by positivity)
  linarith

/-- The upper bound when both eigenvalues are in the open left half-plane. -/
theorem core (A : E →L[ℂ] E) (K h : ℝ) (hh : 1 < h) (hK : 2 * (h * K) = h ^ 2 + 1) (hLB : LB K A)
    (p q r s l m : ℂ)
    (hA : ∀ v : E, A v 0 = p * v 0 + q * v 1 ∧ A v 1 = r * v 0 + s * v 1)
    (h1 : l + m = p + s) (h2 : l * m = p * s - q * r) (hl : l.re < 0) (hm : m.re < 0)
    (t : ℝ) (ht : 0 < t) : ‖NormedSpace.exp ((t : ℂ) • A)‖ ≤ h := by
  have hh0 : 0 < h := by linarith
  have hK0 : 0 < K := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hh0.le (neg_nonneg.mpr hc)]
  obtain ⟨S, hS⟩ : ∃ S, S = (h ^ 2 - 1) / (2 * h) := ⟨_, rfl⟩
  have hS1 : 2 * (h * S) = h ^ 2 - 1 := by rw [hS]; field_simp
  have hS0 : 0 < S := by rw [hS]; apply div_pos <;> nlinarith
  have hS2 : S ^ 2 = K ^ 2 - 1 := by
    have h3 : (4 * h ^ 2) * S ^ 2 = (4 * h ^ 2) * (K ^ 2 - 1) := by
      linear_combination (2 * (h * S) + h ^ 2 - 1) * hS1 - (2 * (h * K) + h ^ 2 + 1) * hK
    exact mul_left_cancel₀ (by positivity) h3
  have hlm : 0 < l.re * m.re := mul_pos_of_neg_of_neg hl hm
  obtain ⟨g, hg0, hg⟩ : ∃ g : ℝ, 0 < g ∧ g ^ 2 = l.re * m.re :=
    ⟨Real.sqrt _, Real.sqrt_pos.mpr hlm, Real.sq_sqrt hlm.le⟩
  have hMp : 0 < (l.re + m.re) ^ 2 + (l.im - m.im) ^ 2 := by
    have : 0 < (l.re + m.re) ^ 2 := by apply sq_pos_of_neg; linarith
    positivity
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ M ^ 2 = (l.re + m.re) ^ 2 + (l.im - m.im) ^ 2 :=
    ⟨Real.sqrt _, Real.sqrt_pos.mpr hMp, Real.sq_sqrt hMp.le⟩
  have hc := c2_bound A p q r s l m hA h1 h2 hl hm K S g M hS2 hS0 hK0 hLB hg0 hg hM0 hM
  obtain ⟨α, β, hexp, hu, hv, hsp⟩ := exp_two A l m (cayley A p q r s l m hA h1 h2) t ht hl hm
  obtain ⟨u, hu'⟩ : ∃ u, u = cexp (t * l) := ⟨_, rfl⟩
  obtain ⟨v, hv'⟩ : ∃ v, v = cexp (t * m) := ⟨_, rfl⟩
  rw [← hu'] at hu hsp
  rw [← hv'] at hv hsp
  have hU1 : ‖u‖ ≤ 1 := by
    rw [hu', Complex.norm_exp]; apply Real.exp_le_one_iff.mpr; simp; nlinarith
  have hV1 : ‖v‖ ≤ 1 := by
    rw [hv', Complex.norm_exp]; apply Real.exp_le_one_iff.mpr; simp; nlinarith
  have h1re : l.re + m.re = p.re + s.re := by simpa using congrArg Complex.re h1
  have h1im : l.im + m.im = p.im + s.im := by simpa using congrArg Complex.im h1
  have hdet : (α + β * p) * (α + β * s) - (β * q) * (β * r) = u * v := by
    rw [← hu, ← hv]; linear_combination (-α * β) * h1 - β ^ 2 * h2
  have hF : normSq (α + β * p) + normSq (β * q) + normSq (β * r) + normSq (α + β * s)
      = ‖u‖ ^ 2 + ‖v‖ ^ 2
        + ‖β‖ ^ 2 * (normSq p + normSq q + normSq r + normSq s - normSq l - normSq m) := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← hu, ← hv]
    simp only [normSq_apply, add_re, add_im, mul_re, mul_im]
    linear_combination (-2 * (α.re * β.re + α.im * β.im)) * h1re
      + (2 * (α.re * β.im - α.im * β.re)) * h1im
  have huv : β * (l - m) = u - v := by rw [← hu, ← hv]; ring
  have huv2 : ‖β‖ ^ 2 * normSq (l - m) ≤ (‖u‖ + ‖v‖) ^ 2 := by
    rw [normSq_eq_norm_sq, ← mul_pow, ← norm_mul, huv]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq, normSq_eq_norm_sq] at hsp
  have hfin := final_real h K S g ‖β‖ M ‖u‖ ‖v‖ _ hh hK hS1 hS0.le hK0.le hg0.le (norm_nonneg _) hM0.le
    (norm_nonneg _) (norm_nonneg _) hU1 hV1
    (by calc (2 * g * ‖β‖) ^ 2 = 4 * g ^ 2 * ‖β‖ ^ 2 := by ring
          _ ≤ _ := by rw [hg]; exact hsp)
    (by
      have h3 : normSq (l - m) = (l.re - m.re) ^ 2 + (l.im - m.im) ^ 2 := by
        rw [normSq_apply, sub_re, sub_im]; ring
      rw [h3] at huv2
      rw [mul_pow, hM]
      nlinarith) hc
  have hUV : normSq (u * v) = (‖u‖ * ‖v‖) ^ 2 := by rw [normSq_eq_norm_sq, norm_mul]
  rw [hexp]
  apply upper_of_det _ _ _ _ _ (entries_comb A p q r s hA α β) h hh0
  · rw [hdet, hF, hUV]; exact hfin
  · rw [hdet, hUV]
    have h4 : ‖u‖ * ‖v‖ ≤ 1 := by
      calc ‖u‖ * ‖v‖ ≤ 1 * 1 := mul_le_mul hU1 hV1 (norm_nonneg _) zero_le_one
        _ = 1 := by ring
    calc (‖u‖ * ‖v‖) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h4
      _ ≤ h ^ 4 := one_le_pow₀ hh.le


lemma root_re (A : E →L[ℂ] E) (p q r s l m : ℂ)
    (hA : ∀ v : E, A v 0 = p * v 0 + q * v 1 ∧ A v 1 = r * v 0 + s * v 1)
    (h1 : l + m = p + s) (h2 : l * m = p * s - q * r) (K : ℝ) (hLB : LB K A) : l.re ≤ 0 := by
  by_contra hc
  push Not at hc
  have hCH := cayley A p q r s l m hA h1 h2
  have hz : ∀ v : E, m • v - A v = 0 := by
    intro v
    have h3 := hLB l hc (m • v - A v)
    have h4 : l • (m • v - A v) - A (m • v - A v) = 0 := by
      have h5 : A (A v) = (l + m) • A v - (l * m) • v := by
        have := congrArg (fun T : E →L[ℂ] E => T v) hCH
        exact this
      rw [map_sub, map_smul, h5, smul_sub, smul_smul, add_smul]
      abel
    rw [h4, norm_zero, mul_zero] at h3
    have h6 : ‖m • v - A v‖ ≤ 0 := by
      by_contra h7
      push Not at h7
      have := mul_pos hc h7
      linarith
    exact norm_le_zero_iff.mp h6
  have e0 := hz (EuclideanSpace.single 0 1)
  have e1 := hz (EuclideanSpace.single 1 1)
  have f0 : m * (EuclideanSpace.single 0 (1 : ℂ) : E) 0 - A (EuclideanSpace.single 0 1) 0 = 0 :=
    congrArg (fun v : E => v 0) e0
  have f1 : m * (EuclideanSpace.single 1 (1 : ℂ) : E) 1 - A (EuclideanSpace.single 1 1) 1 = 0 :=
    congrArg (fun v : E => v 1) e1
  rw [(hA _).1] at f0
  rw [(hA _).2] at f1
  simp at f0 f1
  have hlm : l = m := by linear_combination h1 - f0 - f1
  have h8 := hLB l hc (EuclideanSpace.single 0 1)
  rw [hlm, e0, norm_zero, mul_zero] at h8
  simp at h8
  rw [hlm] at hc
  linarith

lemma exists_roots (T d : ℂ) : ∃ l m : ℂ, l + m = T ∧ l * m = d := by
  obtain ⟨e, he⟩ : ∃ e : ℂ, e ^ 2 = T ^ 2 - 4 * d := by
    by_cases h : T ^ 2 - 4 * d = 0
    · exact ⟨0, by rw [h]; ring⟩
    · refine ⟨cexp (Complex.log (T ^ 2 - 4 * d) / 2), ?_⟩
      rw [← Complex.exp_natCast_mul]
      rw [show ((2 : ℕ) : ℂ) * (Complex.log (T ^ 2 - 4 * d) / 2) = Complex.log (T ^ 2 - 4 * d) by
        push_cast; ring]
      exact Complex.exp_log h
  exact ⟨(T + e) / 2, (T - e) / 2, by ring, by linear_combination (-1 / 4) * he⟩

/-- The upper bound of Theorem 1, from the resolvent bound in the form `LB`. -/
theorem upper (A : E →L[ℂ] E) (K : ℝ) (hK : 1 ≤ K) (hLB : LB K A) (t : ℝ) (ht : 0 ≤ t) :
    ‖NormedSpace.exp ((t : ℂ) • A)‖ ≤ K + Real.sqrt (K ^ 2 - 1) := by
  rcases ht.eq_or_lt with h0 | h0
  · rw [← h0]
    have h1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have h2 := Real.sqrt_nonneg (K ^ 2 - 1)
    rw [ofReal_zero, op_zero_smul, NormedSpace.exp_zero]
    linarith
  · obtain ⟨p, q, r, s, hA⟩ := coords A
    obtain ⟨l, m, h1, h2⟩ := exists_roots (p + s) (p * s - q * r)
    have hl := root_re A p q r s l m hA h1 h2 K hLB
    have hm := root_re A p q r s m l hA (by rw [add_comm]; exact h1) (by rw [mul_comm]; exact h2) K hLB
    have key : ∀ ε : ℝ, 0 < ε → Real.exp (-(t * ε)) * ‖NormedSpace.exp ((t : ℂ) • A)‖
        ≤ (K + ε) + Real.sqrt ((K + ε) ^ 2 - 1) := by
      intro ε hε
      have hK' : 1 < K + ε := by linarith
      have hsq : 0 < (K + ε) ^ 2 - 1 := by nlinarith
      have hs := Real.sq_sqrt hsq.le
      have hs0 := Real.sqrt_pos.mpr hsq
      have hLB' : LB (K + ε) (-(ε : ℂ) • (1 : E →L[ℂ] E) + (1 : ℂ) • A) := by
        intro z hz v
        have hz' : 0 < (z + ε).re := by simp; linarith
        have h3 := hLB (z + ε) hz' v
        have h4 : z • v - (-(ε : ℂ) • (1 : E →L[ℂ] E) + (1 : ℂ) • A) v = (z + ε) • v - A v := by
          change z • v - (-(ε : ℂ) • v + (1 : ℂ) • A v) = _
          rw [one_smul, neg_smul, add_smul]; abel
        rw [h4]
        have h5 : (z + ε).re = z.re + ε := by simp
        rw [h5] at h3
        have h6 := norm_nonneg v
        have h7 := norm_nonneg ((z + ε) • v - A v)
        nlinarith [mul_nonneg hε.le h6, mul_nonneg hε.le h7]
      have h3 := core _ (K + ε) ((K + ε) + Real.sqrt ((K + ε) ^ 2 - 1)) (by linarith)
        (by linear_combination -hs) hLB' _ _ _ _ (l - ε) (m - ε)
        (entries_comb A p q r s hA (-(ε : ℂ)) 1) (by linear_combination h1)
        (by linear_combination h2 - (ε : ℂ) * h1) (by simp; linarith) (by simp; linarith) t h0
      have h4 : (t : ℂ) • (-(ε : ℂ) • (1 : E →L[ℂ] E) + (1 : ℂ) • A)
          = (-(t * ε : ℝ) : ℂ) • (1 : E →L[ℂ] E) + (t : ℂ) • A := by
        rw [one_smul, smul_add, smul_smul]; congr 2; push_cast; ring
      rw [h4, exp_shift, norm_smul, Complex.norm_exp] at h3
      simpa using h3
    have hf : Filter.Tendsto (fun ε : ℝ => Real.exp (-(t * ε)) * ‖NormedSpace.exp ((t : ℂ) • A)‖)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖NormedSpace.exp ((t : ℂ) • A)‖) := by
      have hc : Continuous (fun ε : ℝ => Real.exp (-(t * ε)) * ‖NormedSpace.exp ((t : ℂ) • A)‖) := by
        fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    have hg : Filter.Tendsto (fun ε : ℝ => (K + ε) + Real.sqrt ((K + ε) ^ 2 - 1))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (K + Real.sqrt (K ^ 2 - 1))) := by
      have hc : Continuous (fun ε : ℝ => (K + ε) + Real.sqrt ((K + ε) ^ 2 - 1)) := by fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    exact le_of_tendsto_of_tendsto hf hg (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)

/-- The continuous-time Kreiss condition with constant `K`: the open right half-plane lies in the
resolvent set and `Re z * ‖(z - A)⁻¹‖ ≤ K` there. -/
def KreissBounded (K : ℝ) (A : E →L[ℂ] E) : Prop :=
  ∀ z : ℂ, 0 < z.re → z ∈ resolventSet ℂ A ∧ z.re * ‖resolvent A z‖ ≤ K

lemma lb_of_kreiss (K : ℝ) (A : E →L[ℂ] E) (h : KreissBounded K A) : LB K A := by
  intro z hz v
  obtain ⟨h1, h2⟩ := h z hz
  have h3 : resolvent A z * (algebraMap ℂ (E →L[ℂ] E) z - A) = 1 := Ring.inverse_mul_cancel _ h1
  have h4 : resolvent A z (z • v - A v) = v := by
    have := congrArg (fun T : E →L[ℂ] E => T v) h3
    simpa [Algebra.algebraMap_eq_smul_one] using this
  have h5 := (resolvent A z).le_opNorm (z • v - A v)
  rw [h4] at h5
  calc z.re * ‖v‖ ≤ z.re * (‖resolvent A z‖ * ‖z • v - A v‖) := mul_le_mul_of_nonneg_left h5 hz.le
    _ = (z.re * ‖resolvent A z‖) * ‖z • v - A v‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

/-- The extremal generator `[[0, h], [-1/h, 0]]`. -/
noncomputable def Aex (h : ℝ) : E →L[ℂ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[(h : ℂ) * v 1, -(h : ℂ)⁻¹ * v 0]
      map_add' := by intro v w; ext i; fin_cases i <;> simp <;> ring
      map_smul' := by intro c v; ext i; fin_cases i <;> simp <;> ring }

lemma Aex_apply (h : ℝ) (v : E) : Aex h v 0 = 0 * v 0 + (h : ℂ) * v 1
    ∧ Aex h v 1 = (-(h : ℂ)⁻¹) * v 0 + 0 * v 1 := by
  constructor <;> simp [Aex]

lemma Aex_sq (h : ℝ) (hh : 0 < h) : Aex h * Aex h = -(1 : E →L[ℂ] E) := by
  have hc : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have := cayley (Aex h) 0 h (-(h : ℂ)⁻¹) 0 I (-I) (Aex_apply h) (by simp)
    (by rw [mul_neg, I_mul_I]; field_simp; ring)
  rw [this, add_neg_cancel, op_zero_smul, mul_neg, I_mul_I, neg_neg, one_smul, zero_sub]

/-- The extremal generator satisfies the Kreiss condition with `K = (h + 1/h)/2`. -/
lemma Aex_kreiss (h K : ℝ) (hh : 1 ≤ h) (hK : 2 * (h * K) = h ^ 2 + 1) : KreissBounded K (Aex h) := by
  have hh0 : 0 < h := by linarith
  have hc : (h : ℂ) ≠ 0 := by exact_mod_cast hh0.ne'
  have hK0 : 0 < K := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hh0.le (neg_nonneg.mpr hc)]
  have hK1 : 1 ≤ K := by nlinarith [sq_nonneg (h - 1)]
  have hKh : h ^ 2 + h⁻¹ ^ 2 = 4 * K ^ 2 - 2 := by
    have h3 : h ^ 2 * (h ^ 2 + h⁻¹ ^ 2) = h ^ 2 * (4 * K ^ 2 - 2) := by
      have : h * h⁻¹ = 1 := mul_inv_cancel₀ hh0.ne'
      linear_combination (h * h⁻¹ + 1) * this - (2 * (h * K) + h ^ 2 + 1) * hK
    exact mul_left_cancel₀ (by positivity) h3
  intro z hz
  have hsq := Aex_sq h hh0
  have hne : z ^ 2 + 1 ≠ 0 := by
    intro h0
    have h1 : (z - I) * (z + I) = 0 := by linear_combination h0 - I_sq
    rcases mul_eq_zero.mp h1 with h2 | h2
    · have := congrArg Complex.re h2; simp at this; linarith
    · have := congrArg Complex.re h2; simp at this; linarith
  have hl : (z • (1 : E →L[ℂ] E) - Aex h) * ((z ^ 2 + 1)⁻¹ • (z • (1 : E →L[ℂ] E) + Aex h)) = 1 := by
    rw [op_mul_smul, sub_mul, mul_add, mul_add, hsq]
    simp only [op_smul_mul, op_mul_smul, one_mul, mul_one, smul_smul]
    have : (z * z) • (1 : E →L[ℂ] E) + z • Aex h - (z • Aex h + -1) = (z ^ 2 + 1) • (1 : E →L[ℂ] E) := by
      rw [op_add_smul, one_smul, sq]; abel
    rw [this, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hr : ((z ^ 2 + 1)⁻¹ • (z • (1 : E →L[ℂ] E) + Aex h)) * (z • (1 : E →L[ℂ] E) - Aex h) = 1 := by
    rw [op_smul_mul, add_mul, mul_sub, mul_sub, hsq]
    simp only [op_smul_mul, op_mul_smul, one_mul, mul_one, smul_smul]
    have : (z * z) • (1 : E →L[ℂ] E) - z • Aex h + (z • Aex h - -1) = (z ^ 2 + 1) • (1 : E →L[ℂ] E) := by
      rw [op_add_smul, one_smul, sq]; abel
    rw [this, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hmem : z ∈ resolventSet ℂ (Aex h) :=
    spectrum.mem_resolventSet_of_left_right_inverse
      (by rw [Algebra.algebraMap_eq_smul_one]; exact hl) (by rw [Algebra.algebraMap_eq_smul_one]; exact hr)
  refine ⟨hmem, ?_⟩
  have h3 : (z • (1 : E →L[ℂ] E) - Aex h) * resolvent (Aex h) z = 1 := by
    rw [← Algebra.algebraMap_eq_smul_one]; exact Ring.mul_inverse_cancel _ hmem
  have hlow : ∀ v : E, z.re ^ 2 * ‖v‖ ^ 2 ≤ K ^ 2 * ‖(z • (1 : E →L[ℂ] E) - Aex h) v‖ ^ 2 := by
    refine lower_of_det _ _ _ _ _ (entries_sub (Aex h) _ _ _ _ (Aex_apply h) z) K z.re ?_ ?_
    · have e1 : (z - 0) * (z - 0) - -(h : ℂ) * - -(h : ℂ)⁻¹ = z ^ 2 + 1 := by
        field_simp; ring
      have e2 : normSq (z - 0) + normSq (-(h : ℂ)) + normSq (- -(h : ℂ)⁻¹) + normSq (z - 0)
          = 2 * (z.re ^ 2 + z.im ^ 2) + (h ^ 2 + h⁻¹ ^ 2) := by
        rw [← ofReal_inv]; simp only [normSq_neg, normSq_ofReal, sub_zero, normSq_apply z]; ring
      have e3 : normSq (z ^ 2 + 1) = (z.re ^ 2 + z.im ^ 2 - 1) ^ 2 + 4 * z.re ^ 2 := by
        simp [normSq_apply, sq]; ring
      rw [e1, e2, e3, hKh]
      have : K ^ 4 * ((z.re ^ 2 + z.im ^ 2 - 1) ^ 2 + 4 * z.re ^ 2)
          - K ^ 2 * z.re ^ 2 * (2 * (z.re ^ 2 + z.im ^ 2) + (4 * K ^ 2 - 2)) + z.re ^ 4
          = (K ^ 2 * (z.re ^ 2 + z.im ^ 2 - 1) - z.re ^ 2) ^ 2 := by ring
      rw [this]; positivity
    · have e2 : normSq (z - 0) + normSq (-(h : ℂ)) + normSq (- -(h : ℂ)⁻¹) + normSq (z - 0)
          = 2 * (z.re ^ 2 + z.im ^ 2) + (h ^ 2 + h⁻¹ ^ 2) := by
        rw [← ofReal_inv]; simp only [normSq_neg, normSq_ofReal, sub_zero, normSq_apply z]; ring
      rw [e2]
      have h4 : 1 ≤ K ^ 2 := one_le_pow₀ hK1
      have h5 : 0 ≤ h ^ 2 + h⁻¹ ^ 2 := by positivity
      have h6 : 2 * z.re ^ 2 ≤ 2 * (z.re ^ 2 + z.im ^ 2) + (h ^ 2 + h⁻¹ ^ 2) := by
        nlinarith [sq_nonneg z.im]
      calc 2 * z.re ^ 2 ≤ 1 * (2 * (z.re ^ 2 + z.im ^ 2) + (h ^ 2 + h⁻¹ ^ 2)) := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by positivity)
  have h7 : ‖resolvent (Aex h) z‖ ≤ K / z.re := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have h8 := hlow (resolvent (Aex h) z v)
    have h9 : (z • (1 : E →L[ℂ] E) - Aex h) (resolvent (Aex h) z v) = v := by
      have := congrArg (fun T : E →L[ℂ] E => T v) h3
      exact this
    rw [h9, ← mul_pow, ← mul_pow] at h8
    have h10 := le_of_sq_le_sq h8 (by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ hz]
    linarith
  calc z.re * ‖resolvent (Aex h) z‖ ≤ z.re * (K / z.re) := mul_le_mul_of_nonneg_left h7 hz.le
    _ = K := by field_simp

/-- Its exponential at time `π/2` is the generator itself. -/
lemma Aex_exp (h : ℝ) (hh : 0 < h) :
    NormedSpace.exp (((Real.pi / 2 : ℝ) : ℂ) • Aex h) = Aex h := by
  have hsq := Aex_sq h hh
  have hN : (Aex h - (-I) • (1 : E →L[ℂ] E)) * (Aex h - (-I) • (1 : E →L[ℂ] E))
      = (2 * I) • (Aex h - (-I) • (1 : E →L[ℂ] E)) := by
    rw [sub_mul, mul_sub, mul_sub, hsq]
    simp only [op_smul_mul, op_mul_smul, one_mul, mul_one, smul_sub, smul_smul]
    have h1 : (-I) * (-I) = -1 := by rw [neg_mul_neg, I_mul_I]
    have h2 : 2 * I * -I = 2 := by linear_combination (-2) * I_mul_I
    rw [h1, h2, op_neg_smul, op_neg_smul, one_smul, two_mul, op_add_smul,
      show (2 : ℂ) = 1 + 1 by norm_num, op_add_smul, one_smul]
    abel
  obtain ⟨g, hg1, hg2, -⟩ := exp_of_mul_self _ (2 * I) ((Real.pi / 2 : ℝ) : ℂ) hN
  have h3 : ((Real.pi / 2 : ℝ) : ℂ) * (2 * I) = Real.pi * I := by push_cast; ring
  rw [h3, exp_pi_mul_I] at hg2
  have hgI : g = I := by
    have h4 : (2 * I) * (g - I) = 0 := by linear_combination hg2 - 2 * I_mul_I
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact absurd h5 (by simp)
    · exact sub_eq_zero.mp h5
  have hsplit : ((Real.pi / 2 : ℝ) : ℂ) • Aex h
      = (((Real.pi / 2 : ℝ) : ℂ) * (-I)) • (1 : E →L[ℂ] E)
        + ((Real.pi / 2 : ℝ) : ℂ) • (Aex h - (-I) • (1 : E →L[ℂ] E)) := by
    rw [smul_sub, smul_smul]; abel
  have he : cexp (((Real.pi / 2 : ℝ) : ℂ) * (-I)) = -I := by
    rw [show ((Real.pi / 2 : ℝ) : ℂ) * (-I) = -(Real.pi / 2 * I) by push_cast; ring,
      Complex.exp_neg, exp_pi_div_two_mul_I, inv_I]
  rw [hsplit, exp_shift, hg1, he, hgI, smul_add, smul_smul, smul_sub, smul_smul]
  have h6 : -I * I = 1 := by rw [neg_mul, I_mul_I, neg_neg]
  have h7 : -I * I * -I = -I := by rw [h6, one_mul]
  rw [h7, h6, one_smul]
  abel

lemma Aex_norm (h : ℝ) (hh : 0 < h) : h ≤ ‖Aex h‖ := by
  have h1 := (Aex h).le_opNorm (EuclideanSpace.single 1 1)
  have h2 : ‖Aex h (EuclideanSpace.single 1 1)‖ = h := by
    have h3 : ‖Aex h (EuclideanSpace.single 1 1)‖ ^ 2 = h ^ 2 := by
      rw [norm_sq_E, (Aex_apply h _).1, (Aex_apply h _).2]
      simp [normSq_ofReal]; ring
    exact (pow_left_inj₀ (norm_nonneg _) hh.le two_ne_zero).mp h3
  rw [h2] at h1
  simpa using h1

/-- **Sharp Kreiss matrix theorem for the exponential in dimension two.**  Among all operators `A`
on Euclidean `ℂ²` whose half-plane Kreiss constant is at most `K`, the largest value of
`‖exp (t A)‖`, `t ≥ 0`, is exactly `K + √(K² - 1)`. -/
theorem sharp_kreiss_two (K : ℝ) (hK : 1 ≤ K) :
    IsGreatest {x : ℝ | ∃ A : E →L[ℂ] E, KreissBounded K A ∧
      ∃ t : ℝ, 0 ≤ t ∧ x = ‖NormedSpace.exp ((t : ℂ) • A)‖} (K + Real.sqrt (K ^ 2 - 1)) := by
  have hup : ∀ A : E →L[ℂ] E, KreissBounded K A → ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp ((t : ℂ) • A)‖ ≤ K + Real.sqrt (K ^ 2 - 1) :=
    fun A hA t ht => upper A K hK (lb_of_kreiss K A hA) t ht
  have hsq : 0 ≤ K ^ 2 - 1 := by nlinarith
  have hs := Real.sq_sqrt hsq
  have hs0 := Real.sqrt_nonneg (K ^ 2 - 1)
  constructor
  · have hh : 1 ≤ K + Real.sqrt (K ^ 2 - 1) := by linarith
    have hkb := Aex_kreiss (K + Real.sqrt (K ^ 2 - 1)) K hh (by linear_combination -hs)
    refine ⟨Aex (K + Real.sqrt (K ^ 2 - 1)), hkb, Real.pi / 2, by positivity, ?_⟩
    apply le_antisymm
    · rw [Aex_exp _ (by linarith)]
      exact Aex_norm _ (by linarith)
    · exact hup _ hkb _ (by positivity)
  · rintro x ⟨A, hA, t, ht, rfl⟩
    exact hup A hA t ht


/-- All eigenvalues lie in the open left half-plane. -/
def Stable (A : E →L[ℂ] E) : Prop := ∀ z ∈ spectrum ℂ A, z.re < 0

/-- A Kreiss constant is at least `1`. -/
lemma one_le_of_kreiss (K : ℝ) (A : E →L[ℂ] E) (h : KreissBounded K A) : 1 ≤ K := by
  have hLB := lb_of_kreiss K A h
  have key : ∀ x : ℝ, 0 < x → x ≤ K * (x + ‖A‖) := by
    intro x hx
    have h1 := hLB (x : ℂ) (by simpa using hx) (EuclideanSpace.single 0 1)
    have h2 : ‖(EuclideanSpace.single 0 (1 : ℂ) : E)‖ = 1 := by simp
    have h3 : ‖(x : ℂ) • (EuclideanSpace.single 0 (1 : ℂ) : E) - A (EuclideanSpace.single 0 1)‖ ≤ x + ‖A‖ := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, h2, mul_one, Complex.norm_real, Real.norm_of_nonneg hx.le]
      · have := A.le_opNorm (EuclideanSpace.single 0 1)
        rwa [h2, mul_one] at this
    rw [h2, mul_one, ofReal_re] at h1
    have hK : 0 ≤ K := by
      by_contra hc
      push Not at hc
      have := mul_nonneg (neg_nonneg.mpr hc.le) (norm_nonneg ((x : ℂ) • (EuclideanSpace.single 0 (1 : ℂ) : E) - A (EuclideanSpace.single 0 1)))
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left h3 hK)
  by_contra hc
  push Not at hc
  have hA := norm_nonneg A
  have h1 := key 1 one_pos
  have hK0 : 0 < K := by
    by_contra h0
    push Not at h0
    have := mul_nonneg (neg_nonneg.mpr h0) (by linarith : (0 : ℝ) ≤ 1 + ‖A‖)
    linarith
  have h1K : 0 < 1 - K := by linarith
  have h2 := key ((K * ‖A‖ + 1) / (1 - K)) (by positivity)
  have h3 : (K * ‖A‖ + 1) / (1 - K) * (1 - K) = K * ‖A‖ + 1 := by field_simp
  nlinarith

/-- The shifted extremal generator `Aex h - ε`. -/
noncomputable def Ash (h ε : ℝ) : E →L[ℂ] E := (-(ε : ℂ)) • (1 : E →L[ℂ] E) + Aex h

lemma Ash_sub (h ε : ℝ) (z : ℂ) :
    algebraMap ℂ (E →L[ℂ] E) z - Ash h ε = algebraMap ℂ (E →L[ℂ] E) (z + ε) - Aex h := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Ash, op_add_smul, op_neg_smul]
  abel

lemma Ash_mem (h K ε : ℝ) (hh : 1 ≤ h) (hK : 2 * (h * K) = h ^ 2 + 1) (z : ℂ) (hz : 0 < z.re + ε) :
    z ∈ resolventSet ℂ (Ash h ε) ∧ (z.re + ε) * ‖resolvent (Ash h ε) z‖ ≤ K := by
  have h1 := Aex_kreiss h K hh hK (z + ε) (by simpa using hz)
  have h2 : resolvent (Ash h ε) z = resolvent (Aex h) (z + ε) := by
    unfold resolvent; rw [Ash_sub]
  refine ⟨?_, ?_⟩
  · rw [spectrum.mem_resolventSet_iff, Ash_sub]; exact h1.1
  · rw [h2]; simpa using h1.2

lemma Ash_exp (h ε : ℝ) (hh : 0 < h) :
    ‖NormedSpace.exp (((Real.pi / 2 : ℝ) : ℂ) • Ash h ε)‖ = Real.exp (-(Real.pi / 2 * ε)) * ‖Aex h‖ := by
  have h1 : ((Real.pi / 2 : ℝ) : ℂ) • Ash h ε
      = (((-(Real.pi / 2 * ε) : ℝ)) : ℂ) • (1 : E →L[ℂ] E) + ((Real.pi / 2 : ℝ) : ℂ) • Aex h := by
    rw [Ash, smul_add, smul_smul]; congr 2; push_cast; ring
  rw [h1, exp_shift, Aex_exp h hh, norm_smul, Complex.norm_exp, ofReal_re]

/-- `K` is the Kreiss constant `Kr(A)`: the least upper bound of `Re z ‖(z - A)⁻¹‖` over `Re z > 0`. -/
def IsKr (A : E →L[ℂ] E) (K : ℝ) : Prop := IsLUB {x : ℝ | ∃ z : ℂ, 0 < z.re ∧ x = z.re * ‖resolvent A z‖} K
/-- `M` is the transient peak `M(A)`: the least upper bound of `‖exp (t A)‖` over `t ≥ 0`. -/
def IsM (A : E →L[ℂ] E) (M : ℝ) : Prop := IsLUB {x : ℝ | ∃ t : ℝ, 0 ≤ t ∧ x = ‖NormedSpace.exp ((t : ℂ) • A)‖} M

lemma kreiss_of_isKr (A : E →L[ℂ] E) (hA : Stable A) (K : ℝ) (hK : IsKr A K) : KreissBounded K A := by
  intro z hz
  refine ⟨?_, hK.1 ⟨z, hz, rfl⟩⟩
  by_contra hc
  have := hA z hc
  linarith

/-- **The supremum of `M(A) / Kr(A)` over stable `2 × 2` matrices is `2`, and it is not attained.** -/
theorem ratio_two :
    IsLUB {ρ : ℝ | ∃ A : E →L[ℂ] E, Stable A ∧ ∃ K M : ℝ, IsKr A K ∧ IsM A M ∧ ρ = M / K} 2
      ∧ ∀ A : E →L[ℂ] E, Stable A → ∀ K M : ℝ, IsKr A K → IsM A M → M / K < 2 := by
  have hlt : ∀ A : E →L[ℂ] E, Stable A → ∀ K M : ℝ, IsKr A K → IsM A M → M / K < 2 := by
    intro A hA K M hK hM
    have hkb := kreiss_of_isKr A hA K hK
    have h1 := one_le_of_kreiss K A hkb
    have h2 : M ≤ K + Real.sqrt (K ^ 2 - 1) := by
      apply hM.2
      rintro x ⟨t, ht, rfl⟩
      exact upper A K h1 (lb_of_kreiss K A hkb) t ht
    have h3 : Real.sqrt (K ^ 2 - 1) < K := by
      rw [Real.sqrt_lt' (by linarith)]; linarith
    rw [div_lt_iff₀ (by linarith)]
    linarith
  refine ⟨⟨?_, ?_⟩, hlt⟩
  · rintro ρ ⟨A, hA, K, M, hK, hM, rfl⟩
    exact (hlt A hA K M hK hM).le
  · intro r hr
    by_contra hc
    push Not at hc
    -- choose h with h² + 1 > 6 / (2 - r)
    obtain ⟨n, hn⟩ := exists_nat_gt (6 / (2 - r))
    have h2r : 0 < 2 - r := by linarith
    obtain ⟨h, hh⟩ : ∃ h : ℝ, h = (n : ℝ) + 1 := ⟨_, rfl⟩
    have hh1 : 1 ≤ h := by rw [hh]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hh0 : 0 < h := by linarith
    have hhn : 6 < (2 - r) * (h ^ 2 + 1) := by
      rw [div_lt_iff₀ h2r] at hn
      have : (n : ℝ) ≤ h ^ 2 + 1 := by rw [hh]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      nlinarith
    obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (h ^ 2 + 1) / (2 * h) := ⟨_, rfl⟩
    have hκ1 : 2 * (h * κ) = h ^ 2 + 1 := by rw [hκ]; field_simp
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / h ^ 2 := ⟨_, rfl⟩
    have hε0 : 0 < ε := by rw [hε]; positivity
    have hst : Stable (Ash h ε) := by
      intro z hz
      by_contra hc
      push Not at hc
      exact hz (Ash_mem h κ ε hh1 hκ1 z (by linarith)).1
    have hkb : KreissBounded κ (Ash h ε) := by
      intro z hz
      have h1 := Ash_mem h κ ε hh1 hκ1 z (by linarith)
      refine ⟨h1.1, le_trans ?_ h1.2⟩
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hκ' := one_le_of_kreiss κ _ hkb
    obtain ⟨K, hK⟩ : ∃ K, IsKr (Ash h ε) K := by
      apply Real.exists_isLUB
      · exact ⟨_, 1, by simp, rfl⟩
      · exact ⟨κ, by rintro x ⟨z, hz, rfl⟩; exact (hkb z hz).2⟩
    obtain ⟨M, hM⟩ : ∃ M, IsM (Ash h ε) M := by
      apply Real.exists_isLUB
      · exact ⟨_, 0, le_rfl, rfl⟩
      · exact ⟨κ + Real.sqrt (κ ^ 2 - 1), by
          rintro x ⟨t, ht, rfl⟩
          exact upper _ κ hκ' (lb_of_kreiss κ _ hkb) t ht⟩
    have hKκ : K ≤ κ := hK.2 (by rintro x ⟨z, hz, rfl⟩; exact (hkb z hz).2)
    have hK1 : 1 ≤ K := one_le_of_kreiss K _ (kreiss_of_isKr _ hst K hK)
    have hM1 : (1 - 2 * ε) * h ≤ M := by
      have h1 : ‖NormedSpace.exp (((Real.pi / 2 : ℝ) : ℂ) • Ash h ε)‖ ≤ M :=
        hM.1 ⟨Real.pi / 2, by positivity, rfl⟩
      rw [Ash_exp h ε hh0] at h1
      have h2 := Real.add_one_le_exp (-(Real.pi / 2 * ε))
      have h3 := Real.pi_le_four
      have h4 : 1 - 2 * ε ≤ Real.exp (-(Real.pi / 2 * ε)) := by nlinarith
      calc (1 - 2 * ε) * h ≤ Real.exp (-(Real.pi / 2 * ε)) * ‖Aex h‖ :=
            mul_le_mul h4 (Aex_norm h hh0) hh0.le (Real.exp_pos _).le
        _ ≤ M := h1
    have hρ := hr ⟨Ash h ε, hst, K, M, hK, hM, rfl⟩
    rw [div_le_iff₀ (by linarith)] at hρ
    have hr0 : 0 ≤ r := by
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM.1 ⟨0, le_rfl, rfl⟩)
      by_contra hr0
      push Not at hr0
      nlinarith
    have h5 : (1 - 2 * ε) * h ≤ r * κ := hM1.trans (hρ.trans (mul_le_mul_of_nonneg_left hKκ hr0))
    have h6 : 2 * h * ((1 - 2 * ε) * h) = 2 * h ^ 2 - 4 := by rw [hε]; field_simp; ring
    have h7 : 2 * h * (r * κ) = r * (h ^ 2 + 1) := by rw [← hκ1]; ring
    have h8 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 2 * h)
    rw [h6, h7] at h8
    nlinarith

end OAMD.KreissTwo
