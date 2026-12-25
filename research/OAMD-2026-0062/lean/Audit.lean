import Main
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Independent restatement. Nothing here uses a definition from `Main.lean`. -/

open Matrix

namespace OAMD.SSPGLMAudit

/-- One step of an `s`-stage general linear method with `k` external values:
`Y = U x + h A F(Y)`, `x⁺ = V x + h B F(Y)`. All rows of `U` and `V` sum to one, so every
stage and every external value approximates the solution at some time. -/
structure GLM (s k : ℕ) where
  A : Matrix (Fin s) (Fin s) ℝ
  U : Matrix (Fin s) (Fin k) ℝ
  B : Matrix (Fin k) (Fin s) ℝ
  V : Matrix (Fin k) (Fin k) ℝ
  U_sum : ∀ i, ∑ l, U i l = 1
  V_sum : ∀ i, ∑ l, V i l = 1

variable {s k : ℕ}

/-- `r` is admissible: with `N = 1 + r A` invertible, the method is the convex combination
`Y = N⁻¹U x + r N⁻¹A (Y + (h/r) F(Y))`, `x⁺ = (V - r B N⁻¹ U) x + r B N⁻¹ (Y + (h/r) F(Y))`
of forward Euler steps of size `h / r`. The SSP coefficient is the supremum of such `r`. -/
def GLM.Admissible (M : GLM s k) (r : ℝ) : Prop :=
  IsUnit (1 + r • M.A).det ∧
  (∀ i j, 0 ≤ (r • ((1 + r • M.A)⁻¹ * M.A)) i j) ∧
  (∀ i l, 0 ≤ ((1 + r • M.A)⁻¹ * M.U) i l) ∧
  (∀ l j, 0 ≤ (r • (M.B * (1 + r • M.A)⁻¹)) l j) ∧
  (∀ l l', 0 ≤ (M.V - r • (M.B * (1 + r • M.A)⁻¹ * M.U)) l l')

/-- Abscissae of the stages when the external values sit at times `T`. -/
def GLM.stageTime (M : GLM s k) (T : Fin k → ℝ) (i : Fin s) : ℝ :=
  ∑ l, M.U i l * T l + ∑ j, M.A i j

/-- Order at least two, for some starting procedure: there are times `T` and second moments `σ`
such that a step of size one from `t = 0` turns the external values `T` of `u' = 1` into `T + 1`
and the external values `σ` of `u' = 2 t` into `σ + 2 T + 1` (the same data one unit later). -/
def GLM.OrderTwo (M : GLM s k) : Prop :=
  ∃ T σ : Fin k → ℝ,
    (∀ l, ∑ l', M.V l l' * T l' + ∑ j, M.B l j = T l + 1) ∧
    (∀ l, ∑ l', M.V l l' * σ l' + ∑ j, M.B l j * (2 * M.stageTime T j) = σ l + 2 * T l + 1)

/-- No general linear method of order two has SSP coefficient above twice its number of stages. -/
theorem ssp_le_two_mul_stages (M : GLM s k) (hk : 0 < k) (h2 : M.OrderTwo) (r : ℝ) (hr : 0 < r)
    (h : M.Admissible r) : r ≤ 2 * s := by
  obtain ⟨T, σ, h1, h2⟩ := h2
  obtain ⟨a, b, c, d, e⟩ := h
  have : NeZero k := ⟨hk.ne'⟩
  refine OAMD.SSPGLM.glm_ssp_bound M.A M.U M.B M.V r hr ?_ ?_ a b c d e T σ ?_ ?_
  · ext i; simpa [mulVec, dotProduct] using M.U_sum i
  · ext i; simpa [mulVec, dotProduct] using M.V_sum i
  · ext l; simpa [mulVec, dotProduct] using h1 l
  · ext l
    have := h2 l
    simp only [GLM.stageTime] at this
    simp only [mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← this, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

/-- The bound is attained for every `s ≥ 1` (by a one-step method). -/
theorem attained (n : ℕ) : ∃ M : GLM (n + 1) 1, M.OrderTwo ∧ M.Admissible (2 * ((n + 1 : ℕ) : ℝ)) := by
  obtain ⟨hr, h1, h2, h3, h4, h5, h6, h7⟩ := OAMD.SSPGLM.midpoint_sharp n
  refine ⟨⟨OAMD.SSPGLM.midA (n + 1), Matrix.of fun _ _ => 1, Matrix.of fun _ _ => 1 / ((n + 1 : ℕ) : ℝ),
    Matrix.of fun _ _ => 1, by simp, by simp⟩, ⟨0, 0, ?_, ?_⟩, h1, h2, ?_, ?_, ?_⟩
  · intro l
    simpa [dotProduct] using h6
  · intro l
    simp only [dotProduct, mulVec, Pi.one_apply, mul_one] at h7
    simp only [GLM.stageTime, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
      Matrix.of_apply]
    simp_rw [mul_left_comm _ (2 : ℝ)]
    rw [← Finset.mul_sum, h7]; norm_num
  · intro i l
    have := h3 i
    simp only [mulVec, dotProduct, Pi.one_apply] at this
    simpa only [Matrix.mul_apply, Matrix.of_apply] using this
  · intro l j
    have := h4 j
    simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    simpa only [Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, smul_eq_mul] using this
  · intro l l'
    have := h5
    simp only [vecMul, dotProduct, Pi.one_apply] at this
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, smul_eq_mul]
    linarith

/-- The two-step method `u₊ = (4 u + u₋)/5 + h (2 f(u₊) + 4 f(u))/5` with the external values
`u`, `u + h f(u)`, `u₋` and one stage `Y = u₊`. -/
noncomputable def twoStep : GLM 1 3 where
  A := !![2/5]
  U := !![0, 4/5, 1/5]
  B := !![2/5; 7/5; 0]
  V := !![0, 4/5, 1/5; 0, 4/5, 1/5; 1, 0, 0]
  U_sum := by intro i; fin_cases i; simp [Fin.sum_univ_three]; norm_num
  V_sum := by intro i; fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num

/-- Sanity check: a method that really uses two steps meets the hypotheses, with `r = 1`. -/
theorem twoStep_ok : twoStep.OrderTwo ∧ twoStep.Admissible 1 := by
  have hN : (1 + (1 : ℝ) • twoStep.A) * !![5/7] = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [twoStep, Matrix.mul_apply]; norm_num
  have hinv : (1 + (1 : ℝ) • twoStep.A)⁻¹ = !![5/7] := inv_eq_right_inv hN
  refine ⟨⟨![0, 1, -1], ![0, 0, 1], ?_, ?_⟩, isUnit_det_of_right_inverse hN, ?_, ?_, ?_, ?_⟩
  · intro l; fin_cases l <;> simp [twoStep, Fin.sum_univ_three] <;> norm_num
  · intro l; fin_cases l <;> simp [twoStep, GLM.stageTime, Fin.sum_univ_three] <;> norm_num
  · rw [hinv]; intro i j; fin_cases i; fin_cases j
    simp [twoStep]; norm_num
  · rw [hinv]; intro i j; fin_cases i; fin_cases j <;> simp [twoStep, Matrix.mul_apply]; norm_num
  · rw [hinv]; intro i j; fin_cases j; fin_cases i <;> simp [twoStep]; norm_num
  · rw [hinv]; intro i j
    fin_cases i <;> fin_cases j <;> simp [twoStep, Matrix.mul_apply] <;> norm_num

end OAMD.SSPGLMAudit

#print axioms OAMD.SSPGLMAudit.ssp_le_two_mul_stages
#print axioms OAMD.SSPGLMAudit.attained
#print axioms OAMD.SSPGLMAudit.twoStep_ok
