import Main
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
The statements again, for vectors in Euclidean space, with the norms and Lipschitz constants of the
source, and with no definition from Main.lean.

`gap a x y` is `‖ |Ax| - |Ay| ‖₂`, where the rows of `A` are the vectors `a i`.
`sdist x y` is the distance of `x` and `y` up to a global sign.
`Optimal a` : some Lipschitz bounds `L > 0`, `U` of `x ↦ |Ax|` have the least quotient `U / L` that any
bounds of any system of `m` vectors can have. This is the same as `β_A = min_M β_M`.
`Tight a` : `∑ i, ⟨a i, x⟩² = c ‖x‖²` for a constant `c`.
-/

open Finset

namespace Audit

/-- Distance up to a global sign. -/
noncomputable def sdist {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : ℝ := min ‖x - y‖ ‖x + y‖

/-- `‖ |Ax| - |Ay| ‖₂` for the measurement vectors `a i`. -/
noncomputable def gap {m d : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  √(∑ i, (|inner ℝ (a i) x| - |inner ℝ (a i) y|) ^ 2)

/-- `L > 0` and `U` are Lipschitz bounds with `U / L` least possible among all systems of `m` vectors. -/
def Optimal {m d : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ L U : ℝ, 0 < L ∧ 0 ≤ U ∧ (∀ x y, L * sdist x y ≤ gap a x y) ∧ (∀ x y, gap a x y ≤ U * sdist x y) ∧
    ∀ (b : Fin m → EuclideanSpace ℝ (Fin d)) (L' U' : ℝ), 0 < L' → 0 ≤ U' →
      (∀ x y, L' * sdist x y ≤ gap b x y) → (∀ x y, gap b x y ≤ U' * sdist x y) → U / L ≤ U' / L'

def Tight {m d : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ c : ℝ, ∀ x, ∑ i, inner ℝ (a i) x ^ 2 = c * ‖x‖ ^ 2

lemma inner_coord {d : ℕ} (a x : EuclideanSpace ℝ (Fin d)) : inner ℝ a x = ∑ k, a k * x k := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]

lemma sdist_sq {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    sdist x y ^ 2 = min (∑ k, (x k - y k) ^ 2) (∑ k, (x k + y k) ^ 2) := by
  have h1 : ‖x - y‖ ^ 2 = ∑ k, (x k - y k) ^ 2 := by simp [EuclideanSpace.real_norm_sq_eq]
  have h2 : ‖x + y‖ ^ 2 = ∑ k, (x k + y k) ^ 2 := by simp [EuclideanSpace.real_norm_sq_eq]
  rw [← h1, ← h2, sdist]
  rcases le_total ‖x - y‖ ‖x + y‖ with h | h
  · rw [min_eq_left h, min_eq_left (pow_le_pow_left₀ (norm_nonneg _) h 2)]
  · rw [min_eq_right h, min_eq_right (pow_le_pow_left₀ (norm_nonneg _) h 2)]

lemma sdist_nonneg {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : 0 ≤ sdist x y :=
  le_min (norm_nonneg _) (norm_nonneg _)

lemma lower_iff {m d : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin d)) (L : ℝ) (hL : 0 ≤ L) :
    (∀ x y, L * sdist x y ≤ gap a x y) ↔ OAMD.PhaseFrames.IsLower (fun i k => a i k) (L ^ 2) := by
  have key : ∀ x y, L * sdist x y ≤ gap a x y ↔
      L ^ 2 * min (∑ k, (x k - y k) ^ 2) (∑ k, (x k + y k) ^ 2) ≤
        ∑ i, (|∑ k, a i k * x k| - |∑ k, a i k * y k|) ^ 2 := by
    intro x y
    have h0 : 0 ≤ ∑ i, (|inner ℝ (a i) x| - |inner ℝ (a i) y|) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 := mul_nonneg hL (sdist_nonneg x y)
    simp only [inner_coord] at h0
    rw [gap, ← sdist_sq, ← mul_pow]
    simp only [inner_coord]
    exact ⟨fun h => by have := pow_le_pow_left₀ h1 h 2; rwa [Real.sq_sqrt h0] at this,
      fun h => Real.le_sqrt_of_sq_le h⟩
  exact ⟨fun h x y => (key (WithLp.toLp 2 x) (WithLp.toLp 2 y)).mp (h _ _),
    fun h x y => (key x y).mpr (h x y)⟩

lemma upper_iff {m d : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin d)) (U : ℝ) (hU : 0 ≤ U) :
    (∀ x y, gap a x y ≤ U * sdist x y) ↔ OAMD.PhaseFrames.IsUpper (fun i k => a i k) (U ^ 2) := by
  have key : ∀ x y, gap a x y ≤ U * sdist x y ↔
      ∑ i, (|∑ k, a i k * x k| - |∑ k, a i k * y k|) ^ 2 ≤
      U ^ 2 * min (∑ k, (x k - y k) ^ 2) (∑ k, (x k + y k) ^ 2) := by
    intro x y
    rw [gap, Real.sqrt_le_left (mul_nonneg hU (sdist_nonneg x y)), mul_pow, sdist_sq]
    simp only [inner_coord]
  exact ⟨fun h x y => (key (WithLp.toLp 2 x) (WithLp.toLp 2 y)).mp (h _ _),
    fun h x y => (key x y).mpr (h x y)⟩

lemma optimal_to {m d : ℕ} (hd : 0 < d) (a : Fin m → EuclideanSpace ℝ (Fin d)) (h : Optimal a) :
    OAMD.PhaseFrames.IsOptimal (fun i k => a i k) := by
  obtain ⟨L, U, hL, hU, h1, h2, h3⟩ := h
  refine ⟨L ^ 2, U ^ 2, by positivity, (lower_iff a L hL.le).mp h1, (upper_iff a U hU).mp h2, ?_⟩
  intro B l u hl hu
  have hu0 : 0 ≤ u := by
    have := (OAMD.PhaseFrames.isUpper_iff B u).mp hu (fun _ => 1)
    have h0 : 0 ≤ ∑ i, (∑ k, B i k * (1 : ℝ)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h4 := h0.trans this
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at h4
    exact nonneg_of_mul_nonneg_left h4 (by exact_mod_cast hd)
  rcases le_or_gt l 0 with hl0 | hl0
  · have := mul_nonneg (sq_nonneg L) hu0
    nlinarith [mul_nonneg (neg_nonneg.mpr hl0) (sq_nonneg U)]
  · have hs : 0 < √l := Real.sqrt_pos.mpr hl0
    have e1 : √l ^ 2 = l := Real.sq_sqrt hl0.le
    have e2 : √u ^ 2 = u := Real.sq_sqrt hu0
    have h4 := h3 (fun i => WithLp.toLp 2 (B i)) (√l) (√u) hs (Real.sqrt_nonneg _)
      ((lower_iff _ _ hs.le).mpr (by rw [e1]; exact hl))
      ((upper_iff _ _ (Real.sqrt_nonneg _)).mpr (by rw [e2]; exact hu))
    rw [div_le_div_iff₀ hL hs] at h4
    have h5 := pow_le_pow_left₀ (mul_nonneg hU hs.le) h4 2
    rw [mul_pow, mul_pow, e1, e2] at h5
    linarith

lemma tight_from {m d : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin d))
    (h : OAMD.PhaseFrames.IsTight (fun i k => a i k)) : Tight a := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun x => ?_⟩
  rw [EuclideanSpace.real_norm_sq_eq]
  simpa only [inner_coord] using hc x

/-- In the plane every optimal frame is tight, for every number `m` of vectors. -/
theorem plane (m : ℕ) (a : Fin m → EuclideanSpace ℝ (Fin 2)) (h : Optimal a) : Tight a :=
  tight_from a (OAMD.PhaseFrames.planar_tight _ (optimal_to (by norm_num) a h))

/-- Every optimal frame of six vectors in space is tight. -/
theorem six (a : Fin 6 → EuclideanSpace ℝ (Fin 3)) (h : Optimal a) : Tight a :=
  tight_from a (OAMD.PhaseFrames.six_optimal_tight _ (optimal_to (by norm_num) a h))

/-- The least condition number of six vectors in space is `√((5+√5)/2)`: lower bound. -/
theorem six_value (a : Fin 6 → EuclideanSpace ℝ (Fin 3)) (L U : ℝ) (hL : 0 < L) (hU : 0 ≤ U)
    (h1 : ∀ x y, L * sdist x y ≤ gap a x y) (h2 : ∀ x y, gap a x y ≤ U * sdist x y) :
    √((5 + √5) / 2) ≤ U / L := by
  have h := OAMD.PhaseFrames.six_bound _ (L ^ 2) (U ^ 2) (by positivity)
    ((lower_iff a L hL.le).mp h1) ((upper_iff a U hU).mp h2)
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hp : 0 < 5 + √5 := by positivity
  rw [Real.sqrt_le_left (by positivity), div_pow, le_div_iff₀ (by positivity)]
  have h6 := mul_le_mul_of_nonneg_left h hp.le
  have h7 : (5 + √5) * ((5 - √5) / 10 * U ^ 2) = 2 * U ^ 2 := by
    linear_combination (-(1 / 10)) * U ^ 2 * h5
  linarith

/-- The icosahedral system attains the value. -/
theorem six_attained : ∃ (a : Fin 6 → EuclideanSpace ℝ (Fin 3)) (L U : ℝ), 0 < L ∧ 0 ≤ U ∧
    (∀ x y, L * sdist x y ≤ gap a x y) ∧ (∀ x y, gap a x y ≤ U * sdist x y) ∧
    U / L = √((5 + √5) / 2) := by
  have hp : 0 ≤ 5 + √5 := by positivity
  refine ⟨fun i => WithLp.toLp 2 (OAMD.PhaseFrames.icosa i), √2, √(5 + √5), by positivity,
    Real.sqrt_nonneg _, ?_, ?_, (Real.sqrt_div hp 2).symm⟩
  · rw [lower_iff _ _ (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
    exact OAMD.PhaseFrames.icosa_lower
  · rw [upper_iff _ _ (Real.sqrt_nonneg _), Real.sq_sqrt hp]
    exact OAMD.PhaseFrames.icosa_upper

/-- Six vectors in space do have an optimal frame, so `six` is not an empty statement. -/
theorem six_exists : ∃ a : Fin 6 → EuclideanSpace ℝ (Fin 3), Optimal a ∧ Tight a := by
  obtain ⟨a, L, U, hL, hU, h1, h2, h3⟩ := six_attained
  have h : Optimal a := ⟨L, U, hL, hU, h1, h2, fun b L' U' hL' hU' g1 g2 => by
    rw [h3]; exact six_value b L' U' hL' hU' g1 g2⟩
  exact ⟨a, h, six a h⟩

end Audit

#print axioms Audit.plane
#print axioms Audit.six
#print axioms Audit.six_value
#print axioms Audit.six_attained
#print axioms Audit.six_exists
