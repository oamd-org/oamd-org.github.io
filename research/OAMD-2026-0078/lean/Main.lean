import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Isosceles orthogonal vectors and the constant `c_B` of normed planes

Let `‖x‖ = 1`, `‖z‖ = r` and `‖z - x‖ = ‖z + x‖` in a real normed space.
* `profile_isLeast`: over all normed planes, the least value of `‖z + t x‖` is `φ(r)`, where
  `φ(r) = r / (2 - r)` for `r ≤ 2 - √2` and `φ(r) = r - (3 - 2√2)` for `r ≥ 2 - √2`.
  For every `r > 0` the plane `ℝ²` with the maximum norm attains it (`profile_sharp`).
* `cB_isLeast`, `cB_eq_half_iff`: the constant `c_B` of V. Balestro, H. Martini, R. Teixeira
  (arXiv:1602.01879, Section 4) has the sharp lower bound `1/2`. It is attained exactly by the
  planes whose unit circle is a parallelogram.
* `dunkl_williams_phi`, `dunkl_williams_linear`: consequences for angular distances.
-/

open Real

namespace OAMD.IsoscelesSine

section Lower
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The three triangle inequalities, for `‖x‖ = 1` and `t ≥ 0`. -/
theorem basic_ineq {x z : E} {t : ℝ} (hx : ‖x‖ = 1) (h : ‖z - x‖ = ‖z + x‖) (ht : 0 ≤ t) :
    1 ≤ ‖z + x‖ ∧ ‖z‖ ≤ ‖z + x‖ ∧ (1 + t) * ‖z‖ ≤ ‖z + t • x‖ + t * ‖z + x‖ ∧
      (‖z‖ ≤ ‖z + t • x‖ ∨ (t ≤ 1 ∧ ‖z + x‖ - 1 + t ≤ ‖z + t • x‖)) := by
  have h1 : 1 ≤ ‖z + x‖ := by
    have e : (2 : ℝ) • x = (z + x) - (z - x) := by module
    have := norm_sub_le (z + x) (z - x)
    rw [← e, norm_smul, hx, h] at this
    norm_num at this; linarith
  have h2 : ‖z‖ ≤ ‖z + x‖ := by
    have e : (2 : ℝ) • z = (z + x) + (z - x) := by module
    have := norm_add_le (z + x) (z - x)
    rw [← e, norm_smul, h] at this
    norm_num at this; linarith
  have h3 : (1 + t) * ‖z‖ ≤ ‖z + t • x‖ + t * ‖z + x‖ := by
    have e : (1 + t) • z = (z + t • x) + t • (z - x) := by module
    have := norm_add_le (z + t • x) (t • (z - x))
    rw [← e, norm_smul, norm_smul, h, Real.norm_of_nonneg ht,
      Real.norm_of_nonneg (by linarith)] at this
    exact this
  refine ⟨h1, h2, h3, ?_⟩
  rcases le_total t 1 with h4 | h4
  · right
    refine ⟨h4, ?_⟩
    have e : z + x = (z + t • x) + (1 - t) • x := by module
    have := norm_add_le (z + t • x) ((1 - t) • x)
    rw [← e, norm_smul, hx, Real.norm_of_nonneg (by linarith)] at this
    linarith
  · left
    have e : t • (z + x) = (z + t • x) + (t - 1) • z := by module
    have := norm_add_le (z + t • x) ((t - 1) • z)
    rw [← e, norm_smul, norm_smul, Real.norm_of_nonneg ht,
      Real.norm_of_nonneg (by linarith)] at this
    nlinarith

theorem sqrt_two_facts : √2 * √2 = 2 ∧ 1.4 < √2 ∧ √2 < 1.5 := by
  refine ⟨Real.mul_self_sqrt (by norm_num), ?_, ?_⟩
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem unit_lower {x z : E} {t : ℝ} (hx : ‖x‖ = 1) (h : ‖z - x‖ = ‖z + x‖) (ht : 0 ≤ t) :
    ‖z‖ - (3 - 2 * √2) ≤ ‖z + t • x‖ := by
  obtain ⟨hs, hs1, hs2⟩ := sqrt_two_facts
  obtain ⟨h1, h2, h3, h4 | ⟨h4, h5⟩⟩ := basic_ineq hx h ht
  · linarith
  · set m := ‖z + x‖
    set N := ‖z + t • x‖
    set r := ‖z‖
    have hA : 0 ≤ m - r := by linarith
    have key : r + (m - r) * (m - 1) ≤ N * (1 + (m - r)) := by nlinarith
    have sq := sq_nonneg (m - r - (√2 - 1))
    by_contra hc
    push Not at hc
    have : N * (1 + (m - r)) < (r - (3 - 2 * √2)) * (1 + (m - r)) :=
      mul_lt_mul_of_pos_right hc (by linarith)
    nlinarith

theorem unit_lower_small {x z : E} {t : ℝ} (hx : ‖x‖ = 1) (h : ‖z - x‖ = ‖z + x‖) (ht : 0 ≤ t)
    (hr : ‖z‖ ≤ 2 - √2) : ‖z‖ / (2 - ‖z‖) ≤ ‖z + t • x‖ := by
  obtain ⟨hs, hs1, hs2⟩ := sqrt_two_facts
  have h0 := norm_nonneg z
  obtain ⟨h1, h2, h3, h4 | ⟨h4, h5⟩⟩ := basic_ineq hx h ht
  · refine le_trans ?_ h4
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  · set m := ‖z + x‖
    set N := ‖z + t • x‖
    set r := ‖z‖
    have hA : 0 ≤ m - r := by linarith
    have key : r + (m - r) * (m - 1) ≤ N * (1 + (m - r)) := by nlinarith
    have hq : 0 ≤ r ^ 2 - 4 * r + 2 := by nlinarith
    rw [div_le_iff₀ (by linarith)]
    by_contra hc
    push Not at hc
    have h6 : N * (2 - r) * (1 + (m - r)) < r * (1 + (m - r)) :=
      mul_lt_mul_of_pos_right hc (by linarith)
    have h7 : (r + (m - r) * (m - 1)) * (2 - r) ≤ N * (1 + (m - r)) * (2 - r) :=
      mul_le_mul_of_nonneg_right key (by linarith)
    have h8 : 0 ≤ (m - 1) * (r ^ 2 - 4 * r + 2 + (m - 1) * (2 - r)) :=
      mul_nonneg (by linarith) (add_nonneg hq (mul_nonneg (by linarith) (by linarith)))
    nlinarith

end Lower

/-! ### The profile -/

/-- The sharp lower bound of `‖z + t x‖` when `‖x‖ = 1`, `‖z‖ = r` and `‖z - x‖ = ‖z + x‖`. -/
noncomputable def phi (r : ℝ) : ℝ := if r ≤ 2 - √2 then r / (2 - r) else r - (3 - 2 * √2)

section Profile
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lower bound, in every real normed space. -/
theorem profile_lower {x z : E} (hx : ‖x‖ = 1) (h : ‖z - x‖ = ‖z + x‖) (t : ℝ) :
    phi ‖z‖ ≤ ‖z + t • x‖ := by
  have aux : ∀ (y : E) (s : ℝ), ‖y‖ = 1 → ‖z - y‖ = ‖z + y‖ → 0 ≤ s → phi ‖z‖ ≤ ‖z + s • y‖ := by
    intro y s hy hzy hs
    unfold phi
    split_ifs with hr
    · exact unit_lower_small hy hzy hs hr
    · exact unit_lower hy hzy hs
  rcases le_total 0 t with ht | ht
  · exact aux x t hx h ht
  · have := aux (-x) (-t) (by rw [norm_neg, hx]) (by rw [sub_neg_eq_add, ← sub_eq_add_neg, h])
      (by linarith)
    rwa [neg_smul_neg] at this

/-- A linear bound, weaker than the one with `φ` if `‖z‖ < (2 - √2) * ‖x‖`. It implies a bound of James. -/
theorem iso_lower {x z : E} (h : ‖z - x‖ = ‖z + x‖) (t : ℝ) :
    ‖z‖ - (3 - 2 * √2) * ‖x‖ ≤ ‖z + t • x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hp' := hp.ne'
  have e0 : ‖(‖x‖⁻¹ • x)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp']
  have e1 : ‖(‖x‖⁻¹ • z) - (‖x‖⁻¹ • x)‖ = ‖(‖x‖⁻¹ • z) + (‖x‖⁻¹ • x)‖ := by
    rw [← smul_sub, ← smul_add, norm_smul, norm_smul, h]
  have aux : ∀ (y : E) (s : ℝ), ‖y‖ = 1 → ‖(‖x‖⁻¹ • z) - y‖ = ‖(‖x‖⁻¹ • z) + y‖ → 0 ≤ s →
      ‖(‖x‖⁻¹ • z)‖ - (3 - 2 * √2) ≤ ‖(‖x‖⁻¹ • z) + s • y‖ := fun y s => unit_lower
  have e2 : ‖(‖x‖⁻¹ • z)‖ - (3 - 2 * √2) ≤ ‖(‖x‖⁻¹ • z) + t • (‖x‖⁻¹ • x)‖ := by
    rcases le_total 0 t with ht | ht
    · exact aux _ t e0 e1 ht
    · have := aux (-(‖x‖⁻¹ • x)) (-t) (by rw [norm_neg, e0])
        (by rw [sub_neg_eq_add, ← sub_eq_add_neg, e1]) (by linarith)
      rwa [neg_smul_neg] at this
  have e3 : (‖x‖⁻¹ • z) + t • (‖x‖⁻¹ • x) = ‖x‖⁻¹ • (z + t • x) := by module
  rw [e3, norm_smul, norm_smul, norm_inv, norm_norm] at e2
  have e4 := mul_le_mul_of_nonneg_left e2 hp.le
  rw [mul_sub, mul_inv_cancel_left₀ hp', mul_inv_cancel_left₀ hp'] at e4
  linarith

/-- The bound with `φ` without normalisation. -/
theorem iso_lower_phi {x z : E} (hx : x ≠ 0) (h : ‖z - x‖ = ‖z + x‖) (t : ℝ) :
    ‖x‖ * phi (‖z‖ / ‖x‖) ≤ ‖z + t • x‖ := by
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hp' := hp.ne'
  have e0 : ‖(‖x‖⁻¹ • x)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp']
  have e1 : ‖(‖x‖⁻¹ • z) - (‖x‖⁻¹ • x)‖ = ‖(‖x‖⁻¹ • z) + (‖x‖⁻¹ • x)‖ := by
    rw [← smul_sub, ← smul_add, norm_smul, norm_smul, h]
  have e2 := profile_lower e0 e1 t
  have e3 : (‖x‖⁻¹ • z) + t • (‖x‖⁻¹ • x) = ‖x‖⁻¹ • (z + t • x) := by module
  rw [e3, norm_smul, norm_smul, norm_inv, norm_norm, ← div_eq_inv_mul] at e2
  have e4 := mul_le_mul_of_nonneg_left e2 hp.le
  rwa [mul_inv_cancel_left₀ hp'] at e4

/-- The identity behind the two corollaries. -/
theorem angular_identity {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {a b : ℝ} (h0 : 0 < a + b) :
    ‖(u - v) - (u + v)‖ = ‖(u - v) + (u + v)‖ ∧
      ‖a • u - b • v‖ = (a + b) / 2 * ‖(u - v) + ((a - b) / (a + b)) • (u + v)‖ := by
  constructor
  · rw [show (u - v) - (u + v) = (-2 : ℝ) • v by module,
      show (u - v) + (u + v) = (2 : ℝ) • u by module, norm_smul, norm_smul, hu, hv]
    norm_num
  · have e : a • u - b • v = ((a + b) / 2) • ((u - v) + ((a - b) / (a + b)) • (u + v)) := by
      have : (a + b) / 2 * ((a - b) / (a + b)) = (a - b) / 2 := by field_simp
      rw [smul_add, smul_smul, this]; module
    rw [e, norm_smul, Real.norm_of_nonneg (by linarith)]

/-- A sharper form of the Dunkl-Williams inequality, for unit vectors `u`, `v` and `a, b ≥ 0`. -/
theorem dunkl_williams_phi {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u + v ≠ 0) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) / 2 * (‖u + v‖ * phi (‖u - v‖ / ‖u + v‖)) ≤ ‖a • u - b • v‖ := by
  rcases (add_nonneg ha hb).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  obtain ⟨h1, h2⟩ := angular_identity hu hv h0
  rw [h2]
  exact mul_le_mul_of_nonneg_left (iso_lower_phi huv h1 _) (by linarith)

/-- A linear bound. It is weaker than the one above if `‖u - v‖ < (2 - √2) * ‖u + v‖`. -/
theorem dunkl_williams_linear {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    (a + b) / 2 * (‖u - v‖ - (3 - 2 * √2) * ‖u + v‖) ≤ ‖a • u - b • v‖ := by
  rcases (add_nonneg ha hb).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  obtain ⟨h1, h2⟩ := angular_identity hu hv h0
  rw [h2]
  exact mul_le_mul_of_nonneg_left (iso_lower h1 _) (by linarith)

end Profile

/-- Sharpness: for every `r > 0` the bound is attained in `ℝ²` with the maximum norm. -/
theorem profile_sharp {r : ℝ} (hr : 0 < r) :
    ∃ (x z : ℝ × ℝ) (t : ℝ), ‖x‖ = 1 ∧ ‖z‖ = r ∧ ‖z - x‖ = ‖z + x‖ ∧ ‖z + t • x‖ = phi r := by
  obtain ⟨hs, hs1, hs2⟩ := sqrt_two_facts
  by_cases hc : r ≤ 2 - √2
  · refine ⟨(1, -(1 - r)), (0, r), r / (2 - r), ?_, ?_, ?_, ?_⟩
    · simp only [Prod.norm_def, Real.norm_eq_abs, abs_neg, abs_one]
      rw [abs_of_nonneg (by linarith)]; exact max_eq_left (by linarith)
    · simp only [Prod.norm_def, Real.norm_eq_abs, abs_zero]
      rw [abs_of_pos hr]; exact max_eq_right hr.le
    · have a1 : |r - -(1 - r)| = 1 := by rw [show r - -(1 - r) = 1 by ring]; simp
      have a2 : |r + (r - 1)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      simp only [Prod.mk_sub_mk, Prod.mk_add_mk, Prod.norm_def, Real.norm_eq_abs, a1]
      simp [a2]
    · have h2 : 0 < 2 - r := by linarith
      have a1 : r + r / (2 - r) * -(1 - r) = r / (2 - r) := by field_simp; ring
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.norm_def, Real.norm_eq_abs, a1,
        mul_one, zero_add, max_self, phi, ite_eq_left hc]
      exact abs_of_pos (by positivity)
  · have hc' : 2 - √2 < r := not_le.mp hc
    refine ⟨(1, -(√2 - 1)), (r - 2 + √2, r), √2 - 1, ?_, ?_, ?_, ?_⟩
    · simp only [Prod.norm_def, Real.norm_eq_abs, abs_neg, abs_one]
      rw [abs_of_nonneg (by linarith)]; exact max_eq_left (by linarith)
    · simp only [Prod.norm_def, Real.norm_eq_abs]
      rw [abs_of_pos hr, abs_of_nonneg (by linarith)]; exact max_eq_right (by linarith)
    · simp only [Prod.mk_sub_mk, Prod.mk_add_mk, Prod.norm_def, Real.norm_eq_abs]
      have a1 : |r - -(√2 - 1)| = r - 1 + √2 := by rw [abs_of_nonneg (by linarith)]; ring
      have a2 : |r + -(√2 - 1)| ≤ r - 1 + √2 := by rw [abs_le]; constructor <;> linarith
      have a3 : |r - 2 + √2 - 1| ≤ r - 1 + √2 := by rw [abs_le]; constructor <;> linarith
      have a5 : |r - 2 + √2 + 1| = r - 1 + √2 := by rw [abs_of_nonneg (by linarith)]; ring
      rw [a1, a5, max_eq_right a3, max_eq_left a2]
    · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.norm_def, Real.norm_eq_abs]
      have b1 : |r - 2 + √2 + (√2 - 1) * 1| = r - (3 - 2 * √2) := by
        rw [abs_of_nonneg (by linarith)]; ring
      have b3 : |r + (√2 - 1) * -(√2 - 1)| = r - (3 - 2 * √2) := by
        rw [show r + (√2 - 1) * -(√2 - 1) = r - (3 - 2 * √2) by linear_combination -hs]
        exact abs_of_nonneg (by linarith)
      rw [b1, b3, max_self, phi, ite_eq_right hc]

theorem finrank_max_plane : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp

/-- **Theorem 1.** The least value of `‖z + t x‖` over all normed planes, all `x`, `z` with
`‖x‖ = 1`, `‖z‖ = r`, `‖z - x‖ = ‖z + x‖`, and all real `t`. -/
theorem profile_isLeast {r : ℝ} (hr : 0 < r) :
    IsLeast {c : ℝ | ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
      Module.finrank ℝ E = 2 ∧ ∃ (x z : E) (t : ℝ), ‖x‖ = 1 ∧ ‖z‖ = r ∧ ‖z - x‖ = ‖z + x‖ ∧
        c = ‖z + t • x‖} (phi r) := by
  constructor
  · obtain ⟨x, z, t, hx, hz, h, ht⟩ := profile_sharp hr
    exact ⟨ℝ × ℝ, inferInstance, inferInstance, finrank_max_plane, x, z, t, hx, hz, h, ht.symm⟩
  · rintro c ⟨E, _, _, -, x, z, t, hx, rfl, h, rfl⟩
    exact profile_lower hx h t

/-! ### The constant `c_B` of Balestro, Martini and Teixeira -/

section CB
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The generalised sine `s(w, x) = inf_t ‖w + t x‖`. -/
noncomputable def sine (w x : E) : ℝ := ⨅ t : ℝ, ‖w + t • x‖

/-- The inner projection `P_I(x)`: the points `z / ‖z‖` with `z ≠ 0` in the unit ball and
`‖z - x‖ = ‖z + x‖`. -/
def innerProjection (x : E) : Set E :=
  {w | ∃ z : E, z ≠ 0 ∧ ‖z‖ ≤ 1 ∧ ‖z - x‖ = ‖z + x‖ ∧ w = ‖z‖⁻¹ • z}

variable (E) in
/-- The constant `c_B` as in the source: an infimum over unit vectors `x` of an infimum over
`P_I(x)`. -/
noncomputable def cBSource : ℝ :=
  ⨅ x : {x : E // ‖x‖ = 1}, ⨅ w : innerProjection x.1, sine w.1 x.1

variable (E) in
/-- All values `s(z / ‖z‖, x)` with `‖x‖ = 1` and `z ≠ 0` in the inner bisector of `[-x, x]`. -/
def cBValues : Set ℝ :=
  {c | ∃ x z : E, ‖x‖ = 1 ∧ z ≠ 0 ∧ ‖z‖ ≤ 1 ∧ ‖z - x‖ = ‖z + x‖ ∧ c = sine (‖z‖⁻¹ • z) x}

variable (E) in
/-- The same constant as one infimum, see `cBSource_eq`. -/
noncomputable def cB : ℝ := sInf (cBValues E)

theorem half_lt_phi_div {r : ℝ} (hr : 0 < r) : 1 / 2 < phi r / r := by
  obtain ⟨hs, hs1, hs2⟩ := sqrt_two_facts
  rw [lt_div_iff₀ hr]
  unfold phi
  split_ifs with h
  · rw [lt_div_iff₀ (by linarith)]
    nlinarith
  · nlinarith

theorem phi_div_le_sine {x z : E} (hx : ‖x‖ = 1) (hz : z ≠ 0) (h : ‖z - x‖ = ‖z + x‖) :
    phi ‖z‖ / ‖z‖ ≤ sine (‖z‖⁻¹ • z) x := by
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  refine le_ciInf fun t => ?_
  have e : ‖z‖⁻¹ • z + t • x = ‖z‖⁻¹ • (z + (‖z‖ * t) • x) := by
    rw [smul_add, smul_smul, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
  rw [e, norm_smul, norm_inv, norm_norm, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (profile_lower hx h _) (inv_nonneg.mpr hp.le)

/-- Every value in the definition of `c_B` is larger than `1/2`. -/
theorem half_lt_of_mem {c : ℝ} (hc : c ∈ cBValues E) : 1 / 2 < c := by
  obtain ⟨x, z, hx, hz, -, h, rfl⟩ := hc
  exact (half_lt_phi_div (norm_pos_iff.mpr hz)).trans_le (phi_div_le_sine hx hz h)

theorem bddBelow_cBValues : BddBelow (cBValues E) := ⟨1 / 2, fun _ h => (half_lt_of_mem h).le⟩

theorem exists_isosceles (h2 : 1 < Module.finrank ℝ E) {x : E} (hx : ‖x‖ = 1) :
    ∃ z : E, z ≠ 0 ∧ ‖z‖ ≤ 1 ∧ ‖z - x‖ = ‖z + x‖ := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  obtain ⟨y, hli⟩ := exists_linearIndependent_pair_of_one_lt_finrank h2 hx0
  rw [LinearIndependent.pair_iff] at hli
  have hy0 : y ≠ 0 := by
    rintro rfl
    simpa using (hli 0 1 (by simp)).2
  have hyp : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  set v : E := ((1 / 2) * ‖y‖⁻¹) • y with hv
  have hvn : ‖v‖ = 1 / 2 := by
    rw [hv, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ hyp.ne',
      mul_one]
  let g : ℝ → ℝ := fun s => ‖(v + s • x) + x‖ - ‖(v + s • x) - x‖
  have hg : Continuous g := by fun_prop
  have hn : ∀ s : ℝ, ‖s • x‖ = |s| := fun s => by rw [norm_smul, hx, mul_one, Real.norm_eq_abs]
  have tri : ∀ s : ℝ, |s| - 1 / 2 ≤ ‖v + s • x‖ ∧ ‖v + s • x‖ ≤ 1 / 2 + |s| := by
    intro s
    refine ⟨?_, ?_⟩
    · have e : s • x = (v + s • x) - v := by abel
      have := norm_sub_le (v + s • x) v
      rw [← e, hn, hvn] at this; linarith
    · have := norm_add_le v (s • x)
      rw [hn, hvn] at this; exact this
  have e1 : ∀ s : ℝ, (v + s • x) + x = v + (s + 1) • x := fun s => by module
  have e2 : ∀ s : ℝ, (v + s • x) - x = v + (s - 1) • x := fun s => by module
  have g1 : 0 ≤ g (1 / 2) := by
    have a := (tri (1 / 2 + 1)).1
    have b := (tri (1 / 2 - 1)).2
    simp only [g, e1, e2]
    norm_num [abs_of_nonneg, abs_of_nonpos] at a b ⊢
    linarith
  have g2 : g (-(1 / 2)) ≤ 0 := by
    have a := (tri (-(1 / 2) - 1)).1
    have b := (tri (-(1 / 2) + 1)).2
    simp only [g, e1, e2]
    norm_num [abs_of_nonneg, abs_of_nonpos] at a b ⊢
    linarith
  obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ :=
    intermediate_value_Icc (by norm_num : (-(1 / 2) : ℝ) ≤ 1 / 2) hg.continuousOn ⟨g2, g1⟩
  refine ⟨v + s • x, ?_, ?_, ?_⟩
  · intro h0
    have := (hli s ((1 / 2) * ‖y‖⁻¹) (by rw [add_comm]; exact h0)).2
    have : 0 < (1 / 2) * ‖y‖⁻¹ := by positivity
    linarith
  · have := (tri s).2
    have : |s| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, hs2⟩
    linarith
  · simp only [g] at hs; linarith

theorem exists_unit (h2 : 1 < Module.finrank ℝ E) : ∃ x : E, ‖x‖ = 1 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact exists_norm_eq E zero_le_one

theorem cBValues_nonempty (h2 : 1 < Module.finrank ℝ E) : (cBValues E).Nonempty := by
  obtain ⟨x, hx⟩ := exists_unit h2
  obtain ⟨z, hz, hz1, h⟩ := exists_isosceles h2 hx
  exact ⟨_, x, z, hx, hz, hz1, h, rfl⟩

theorem sine_nonneg (w x : E) : 0 ≤ sine w x := Real.iInf_nonneg fun _ => norm_nonneg _

/-- The iterated infimum of the source equals the single infimum. -/
theorem cBSource_eq (h2 : 1 < Module.finrank ℝ E) : cBSource E = cB E := by
  apply le_antisymm
  · refine le_csInf (cBValues_nonempty h2) ?_
    rintro _ ⟨x, z, hx, hz, hz1, h, rfl⟩
    refine (ciInf_le ⟨0, ?_⟩ (⟨x, hx⟩ : {x : E // ‖x‖ = 1})).trans
      (ciInf_le ⟨0, ?_⟩ (⟨_, z, hz, hz1, h, rfl⟩ : innerProjection x))
    · rintro _ ⟨y, rfl⟩
      exact Real.iInf_nonneg fun _ => sine_nonneg _ _
    · rintro _ ⟨y, rfl⟩
      exact sine_nonneg _ _
  · obtain ⟨x₀, hx₀⟩ := exists_unit h2
    have : Nonempty {x : E // ‖x‖ = 1} := ⟨⟨x₀, hx₀⟩⟩
    refine le_ciInf fun x => ?_
    obtain ⟨z₀, hz₀, hz₁, h₀⟩ := exists_isosceles h2 x.2
    have : Nonempty (innerProjection x.1) := ⟨⟨_, z₀, hz₀, hz₁, h₀, rfl⟩⟩
    refine le_ciInf fun w => ?_
    obtain ⟨w, z, hz, hz1, h, rfl⟩ := w
    exact csInf_le bddBelow_cBValues ⟨x.1, z, x.2, hz, hz1, h, rfl⟩

/-- The sharp lower bound: `1/2 ≤ c_B`. -/
theorem half_le_cB (h2 : 1 < Module.finrank ℝ E) : 1 / 2 ≤ cB E :=
  le_csInf (cBValues_nonempty h2) fun _ h => (half_lt_of_mem h).le

/-- In a plane whose unit circle is a parallelogram, `c_B ≤ 1/2`. -/
theorem cB_le_of_isometry (e : E ≃ₗᵢ[ℝ] ℝ × ℝ) : cB E ≤ 1 / 2 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨r, hr0, hr1, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧ r ≤ ε :=
    ⟨min (1 / 2) ε, lt_min (by norm_num) hε, min_le_left _ _, min_le_right _ _⟩
  have h2r : 0 < 2 - r := by linarith
  let x : E := e.symm (1, -(1 - r))
  let z : E := e.symm (0, r)
  have hx : ‖x‖ = 1 := by
    simp only [x, e.symm.norm_map, Prod.norm_def, Real.norm_eq_abs, abs_neg, abs_one]
    rw [abs_of_nonneg (by linarith)]; exact max_eq_left (by linarith)
  have hz : ‖z‖ = r := by
    simp only [z, e.symm.norm_map, Prod.norm_def, Real.norm_eq_abs, abs_zero]
    rw [abs_of_pos hr0]; exact max_eq_right hr0.le
  have hz0 : z ≠ 0 := by rw [← norm_pos_iff, hz]; exact hr0
  have hiso : ‖z - x‖ = ‖z + x‖ := by
    have a1 : |r - -(1 - r)| = 1 := by rw [show r - -(1 - r) = 1 by ring]; simp
    have a2 : |r + (r - 1)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    simp only [x, z, ← map_sub, ← map_add, e.symm.norm_map, Prod.mk_sub_mk, Prod.mk_add_mk,
      Prod.norm_def, Real.norm_eq_abs, a1]
    simp [a2]
  have hval : ‖‖z‖⁻¹ • z + (1 / (2 - r)) • x‖ = 1 / (2 - r) := by
    have a1 : r⁻¹ * r + 1 / (2 - r) * -(1 - r) = 1 / (2 - r) := by field_simp; ring
    rw [hz]
    simp only [x, z, ← map_smul, ← map_add, e.symm.norm_map, Prod.smul_mk, Prod.mk_add_mk,
      smul_eq_mul, Prod.norm_def, Real.norm_eq_abs, a1, mul_zero, mul_one, zero_add, max_self]
    exact abs_of_pos (by positivity)
  have h1 : cB E ≤ sine (‖z‖⁻¹ • z) x :=
    csInf_le bddBelow_cBValues ⟨x, z, hx, hz0, by rw [hz]; linarith, hiso, rfl⟩
  have h3 : sine (‖z‖⁻¹ • z) x ≤ 1 / (2 - r) := by
    rw [← hval]
    exact ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact norm_nonneg _⟩ (1 / (2 - r))
  have h4 : 1 / (2 - r) ≤ 1 / 2 + r := by
    rw [div_le_iff₀ h2r]; nlinarith
  linarith

end CB

/-! ### The equality case -/

section Equality
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pairs whose sine is close to `1/2` nearly span a parallelogram. -/
theorem near_half {x z : E} {ε t : ℝ} (hx : ‖x‖ = 1) (hz : z ≠ 0)
    (h : ‖z - x‖ = ‖z + x‖) (hε : ε ≤ 1 / 4) (ht : 0 ≤ t)
    (hn : ‖‖z‖⁻¹ • z + t • x‖ ≤ 1 / 2 + ε) :
    ‖x + (2 : ℝ) • (‖z‖⁻¹ • z)‖ ≤ 1 + 4 * ε ∧
      ∀ τ : ℝ, 1 - 16 * ε ≤ ‖x + τ • (‖z‖⁻¹ • z)‖ := by
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hw : ‖‖z‖⁻¹ • z‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp.ne']
  have hzw : z = ‖z‖ • (‖z‖⁻¹ • z) := by rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  obtain ⟨h1, h2, h3, h4⟩ := basic_ineq hx h (mul_nonneg hp.le ht)
  have h5 : ‖z + (‖z‖ * t) • x‖ = ‖z‖ * ‖‖z‖⁻¹ • z + t • x‖ := by
    have e : z + (‖z‖ * t) • x = ‖z‖ • (‖z‖⁻¹ • z + t • x) := by
      rw [smul_add, ← hzw, smul_smul]
    rw [e, norm_smul, norm_norm]
  have h6 : ‖z + x‖ ≤ ‖z‖ + 1 := hx ▸ norm_add_le z x
  rw [h5] at h3 h4
  set w := ‖z‖⁻¹ • z
  set r := ‖z‖
  set m := ‖z + x‖
  set n := ‖w + t • x‖
  have k1 : 1 + r * t ≤ n + t * m := by
    have : r * (1 + r * t) ≤ r * (n + t * m) := by nlinarith
    exact le_of_mul_le_mul_left this hp
  have k2 : m - 1 + r * t ≤ r * n := by
    rcases h4 with h4 | h4
    · have : r * 1 ≤ r * n := by linarith
      have := le_of_mul_le_mul_left this hp
      linarith
    · exact h4.2
  have k3 : t ≤ n := by
    have : r * t ≤ r * n := by linarith
    exact le_of_mul_le_mul_left this hp
  have k4 : 1 ≤ n + t := by nlinarith
  have k5 : r ≤ 16 * ε := by
    have a1 : 1 + r * t ≤ n + t * (1 + r * (n - t)) := by nlinarith
    have a2 : (r * t) * (1 - (n - t)) ≤ 2 * ε := by nlinarith
    have a3 : 1 / 2 ≤ 1 - (n - t) := by linarith
    have a4 : (r * t) * (1 / 2) ≤ (r * t) * (1 - (n - t)) :=
      mul_le_mul_of_nonneg_left a3 (by positivity)
    have a5 : r * (1 / 4) ≤ r * t := mul_le_mul_of_nonneg_left (by linarith) hp.le
    linarith
  refine ⟨?_, fun τ => ?_⟩
  · have e : x + (2 : ℝ) • w = (2 : ℝ) • (w + t • x) + (1 - 2 * t) • x := by module
    have a1 := norm_add_le ((2 : ℝ) • (w + t • x)) ((1 - 2 * t) • x)
    rw [← e, norm_smul, norm_smul, hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_two, mul_one] at a1
    have a2 : |1 - 2 * t| ≤ 2 * ε := by rw [abs_le]; constructor <;> linarith
    linarith
  · have key : r * (1 - r) ≤ r * ‖x + τ • w‖ := by
      rcases le_total r |τ| with hτ | hτ
      · have : r ≤ r * ‖x + τ • w‖ := by
          rcases le_total 0 τ with h0 | h0
          · rw [abs_of_nonneg h0] at hτ
            have e : τ • (z + x) = r • (x + τ • w) + (τ - r) • x := by
              rw [show z = r • w from hzw]; module
            have a1 := norm_add_le (r • (x + τ • w)) ((τ - r) • x)
            rw [← e, norm_smul, norm_smul, norm_smul, hx, Real.norm_of_nonneg h0,
              Real.norm_of_nonneg hp.le, Real.norm_of_nonneg (by linarith)] at a1
            nlinarith
          · rw [abs_of_nonpos h0] at hτ
            have e : τ • (z - x) = r • (x + τ • w) + (-τ - r) • x := by
              rw [show z = r • w from hzw]; module
            have a1 := norm_add_le (r • (x + τ • w)) ((-τ - r) • x)
            rw [← e, norm_smul, norm_smul, norm_smul, hx, h, Real.norm_of_nonpos h0,
              Real.norm_of_nonneg hp.le, Real.norm_of_nonneg (by linarith)] at a1
            nlinarith
        nlinarith
      · refine mul_le_mul_of_nonneg_left ?_ hp.le
        have e : x = (x + τ • w) - τ • w := by abel
        have a1 := norm_sub_le (x + τ • w) (τ • w)
        rw [← e, hx, norm_smul, hw, Real.norm_eq_abs, mul_one] at a1
        linarith
    have := le_of_mul_le_mul_left key hp
    linarith

/-- Two such vectors in the limit span a plane with the maximum norm. -/
theorem norm_of_limit {x w : E} (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (h2 : ‖x + (2 : ℝ) • w‖ ≤ 1)
    (h : ∀ τ : ℝ, 1 ≤ ‖x + τ • w‖) (α β : ℝ) : ‖α • (x + w) + β • w‖ = max |α| |β| := by
  apply le_antisymm
  · have e : α • (x + w) + β • w = ((α + β) / 2) • (x + (2 : ℝ) • w) + ((α - β) / 2) • x := by
      module
    have a1 := norm_add_le (((α + β) / 2) • (x + (2 : ℝ) • w)) (((α - β) / 2) • x)
    rw [← e, norm_smul, norm_smul, hx, Real.norm_eq_abs, Real.norm_eq_abs, mul_one] at a1
    have a2 : |(α + β) / 2| * ‖x + (2 : ℝ) • w‖ ≤ |(α + β) / 2| * 1 :=
      mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    have a3 : |(α + β) / 2| + |(α - β) / 2| ≤ max |α| |β| := by
      rcases abs_cases α with ⟨p1, _⟩ | ⟨p1, _⟩ <;> rcases abs_cases β with ⟨p2, _⟩ | ⟨p2, _⟩ <;>
      rcases abs_cases ((α + β) / 2) with ⟨p3, _⟩ | ⟨p3, _⟩ <;>
      rcases abs_cases ((α - β) / 2) with ⟨p4, _⟩ | ⟨p4, _⟩ <;>
      rw [p1, p2, p3, p4] <;> first
        | exact le_max_of_le_left (by linarith)
        | exact le_max_of_le_right (by linarith)
    linarith
  · refine max_le ?_ ?_
    · rcases eq_or_ne α 0 with rfl | hα
      · simp
      · have e : α • (x + w) + β • w = α • (x + ((α + β) / α) • w) := by
          rw [smul_add α x (((α + β) / α) • w), smul_smul, mul_div_cancel₀ _ hα]; module
        rw [e, norm_smul, Real.norm_eq_abs]
        exact le_mul_of_one_le_right (abs_nonneg _) (h _)
    · obtain ⟨f, hf, hfw⟩ := exists_dual_vector ℝ w (by rw [hw]; exact one_ne_zero)
      have hfw' : f w = 1 := by simpa [hw] using hfw
      have b1 : ∀ v : E, |f v| ≤ ‖v‖ := fun v => by
        have := f.le_opNorm v
        rwa [hf, one_mul, Real.norm_eq_abs] at this
      have b2 := (abs_le.mp ((b1 x).trans hx.le)).1
      have b3 := (abs_le.mp ((b1 (x + (2 : ℝ) • w)).trans h2)).2
      rw [map_add, map_smul, hfw', smul_eq_mul] at b3
      have b4 : f x = -1 := by linarith
      have b5 := b1 (α • (x + w) + β • w)
      rw [map_add, map_smul, map_smul, map_add, hfw', b4] at b5
      simpa using b5

/-- If `c_B = 1/2`, compactness gives a limiting pair. -/
theorem exists_limit [FiniteDimensional ℝ E] (h2 : 1 < Module.finrank ℝ E) (h : cB E = 1 / 2) :
    ∃ x w : E, ‖x‖ = 1 ∧ ‖w‖ = 1 ∧ ‖x + (2 : ℝ) • w‖ ≤ 1 ∧ ∀ τ : ℝ, 1 ≤ ‖x + τ • w‖ := by
  have step : ∀ k : ℕ, ∃ p : E × E, p ∈ Metric.sphere (0 : E) 1 ×ˢ Metric.sphere (0 : E) 1 ∧
      ‖p.1 + (2 : ℝ) • p.2‖ ≤ 1 + 1 / ((k : ℝ) + 1) ∧
      ∀ τ : ℝ, 1 - 4 * (1 / ((k : ℝ) + 1)) ≤ ‖p.1 + τ • p.2‖ := by
    intro k
    have hk : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have hk1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      linarith
    obtain ⟨c, ⟨x, z, hx, hz, -, hiso, rfl⟩, hc⟩ :=
      exists_lt_of_csInf_lt (cBValues_nonempty h2)
        (show sInf (cBValues E) < 1 / 2 + (1 / 4) * (1 / ((k : ℝ) + 1)) by
          rw [show sInf (cBValues E) = 1 / 2 from h]; linarith)
    obtain ⟨t, ht⟩ := exists_lt_of_ciInf_lt hc
    have hw : ‖‖z‖⁻¹ • z‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hz).ne']
    rcases le_total 0 t with h0 | h0
    · obtain ⟨a, b⟩ := near_half hx hz hiso (by linarith) h0 ht.le
      refine ⟨(x, ‖z‖⁻¹ • z), ⟨by simpa using hx, by simpa using hw⟩, ?_, fun τ => ?_⟩
      · refine a.trans (le_of_eq ?_); ring
      · refine le_trans (le_of_eq ?_) (b τ); ring
    · obtain ⟨a, b⟩ := near_half (x := -x) (t := -t) (by rw [norm_neg, hx]) hz
        (by rw [sub_neg_eq_add, ← sub_eq_add_neg, hiso])
        (show (1 / 4) * (1 / ((k : ℝ) + 1)) ≤ 1 / 4 by linarith) (by linarith)
        (by rw [neg_smul_neg]; exact ht.le)
      refine ⟨(-x, ‖z‖⁻¹ • z), ⟨by simpa using hx, by simpa using hw⟩, ?_, fun τ => ?_⟩
      · refine a.trans (le_of_eq ?_); ring
      · refine le_trans (le_of_eq ?_) (b τ); ring
  choose p hp1 hp2 hp3 using step
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨q, hq, φ, hφ, hlim⟩ :=
    ((isCompact_sphere (0 : E) 1).prod (isCompact_sphere (0 : E) 1)).tendsto_subseq hp1
  have l0 : Filter.Tendsto (fun k => 1 / (((φ k : ℕ) : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have l1 : Filter.Tendsto (fun k => (p (φ k)).1) Filter.atTop (nhds q.1) :=
    (continuous_fst.tendsto q).comp hlim
  have l2 : Filter.Tendsto (fun k => (p (φ k)).2) Filter.atTop (nhds q.2) :=
    (continuous_snd.tendsto q).comp hlim
  refine ⟨q.1, q.2, by simpa using hq.1, by simpa using hq.2, ?_, fun τ => ?_⟩
  · have a := (l1.add (l2.const_smul (2 : ℝ))).norm
    have b := l0.const_add 1
    rw [add_zero] at b
    exact le_of_tendsto_of_tendsto' a b fun k => hp2 (φ k)
  · have a := (l1.add (l2.const_smul τ)).norm
    have b := (l0.const_mul 4).const_sub 1
    rw [mul_zero, sub_zero] at b
    exact le_of_tendsto_of_tendsto' b a fun k => hp3 (φ k) τ

/-- `c_B = 1/2` exactly for the planes whose unit circle is a parallelogram. -/
theorem cB_eq_half_iff (h2 : Module.finrank ℝ E = 2) :
    cBSource E = 1 / 2 ↔ Nonempty (E ≃ₗᵢ[ℝ] ℝ × ℝ) := by
  rw [cBSource_eq (by omega)]
  constructor
  · intro h
    have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
    obtain ⟨x, w, hx, hw, h3, h4⟩ := exists_limit (by omega) h
    let L : ℝ × ℝ →ₗ[ℝ] E :=
      (LinearMap.fst ℝ ℝ ℝ).smulRight (x + w) + (LinearMap.snd ℝ ℝ ℝ).smulRight w
    let li : ℝ × ℝ →ₗᵢ[ℝ] E := ⟨L, fun v => by
      simpa [L, Prod.norm_def, Real.norm_eq_abs] using norm_of_limit hx hw h3 h4 v.1 v.2⟩
    exact ⟨(li.toLinearIsometryEquiv (by rw [h2]; simp)).symm⟩
  · rintro ⟨e⟩
    exact le_antisymm (cB_le_of_isometry e) (half_le_cB (by omega))

end Equality

/-- **Theorem 2.** `1/2` is the least value of `c_B` over all normed planes. -/
theorem cB_isLeast :
    IsLeast {c : ℝ | ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
      Module.finrank ℝ E = 2 ∧ c = cBSource E} (1 / 2) := by
  constructor
  · exact ⟨ℝ × ℝ, inferInstance, inferInstance, finrank_max_plane,
      ((cB_eq_half_iff finrank_max_plane).mpr ⟨LinearIsometryEquiv.refl ℝ _⟩).symm⟩
  · rintro c ⟨E, _, _, h, rfl⟩
    rw [cBSource_eq (by omega)]
    exact half_le_cB (by omega)

end OAMD.IsoscelesSine
