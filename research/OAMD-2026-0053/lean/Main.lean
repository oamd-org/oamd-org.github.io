import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Reflection
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-!
# The sharp block coefficient for the quadratic symmetric modulus of a sectorial matrix

The general lemmas on forms, negative eigenvectors and block matrices are shared with study OAMD-2026-0042.
-/

open Matrix ComplexConjugate
open scoped ComplexOrder

namespace OAMD.SectorialQuadratic

variable {n : Type*} [Fintype n]

/-- The numerical range of `T` lies in `{z : 0 < Re z, |Im z| ≤ tan α · Re z}`. -/
def Sectorial (α : ℝ) (T : Matrix n n ℂ) : Prop :=
  ∀ x : n → ℂ, star x ⬝ᵥ x = 1 →
    0 < (star x ⬝ᵥ (T *ᵥ x)).re ∧
      |(star x ⬝ᵥ (T *ᵥ x)).im| ≤ Real.tan α * (star x ⬝ᵥ (T *ᵥ x)).re

/-- The admissible set `D(T)`: positive semidefinite `P` with `[[P, T], [Tᴴ, P]] ≥ 0`. -/
def Admissible (P T : Matrix n n ℂ) : Prop :=
  P.PosSemidef ∧ (fromBlocks P T Tᴴ P).PosSemidef

/-- The form `x* A y`. -/
def q (A : Matrix n n ℂ) (x y : n → ℂ) : ℂ := star x ⬝ᵥ (A *ᵥ y)

lemma q_add_left (A : Matrix n n ℂ) (x y z : n → ℂ) : q A (x + y) z = q A x z + q A y z := by
  simp [q, add_dotProduct]
lemma q_add_right (A : Matrix n n ℂ) (x y z : n → ℂ) : q A x (y + z) = q A x y + q A x z := by
  simp [q, mulVec_add, dotProduct_add]
lemma q_smul_left (A : Matrix n n ℂ) (a : ℂ) (x y : n → ℂ) : q A (a • x) y = conj a * q A x y := by
  simp [q, smul_dotProduct]
lemma q_smul_right (A : Matrix n n ℂ) (a : ℂ) (x y : n → ℂ) : q A x (a • y) = a * q A x y := by
  simp [q, mulVec_smul, dotProduct_smul]
lemma q_add_mat (A B : Matrix n n ℂ) (x y : n → ℂ) : q (A + B) x y = q A x y + q B x y := by
  simp [q, add_mulVec, dotProduct_add]
lemma q_sub_mat (A B : Matrix n n ℂ) (x y : n → ℂ) : q (A - B) x y = q A x y - q B x y := by
  simp [q, sub_mulVec, dotProduct_sub]
lemma q_smul_mat (a : ℂ) (A : Matrix n n ℂ) (x y : n → ℂ) : q (a • A) x y = a * q A x y := by
  simp [q, smul_mulVec, dotProduct_smul]

lemma q_conjTranspose (A : Matrix n n ℂ) (x y : n → ℂ) : q Aᴴ x y = conj (q A y x) := by
  unfold q
  rw [← Complex.star_def, ← star_dotProduct, star_mulVec, dotProduct_mulVec]

lemma q_hermitian {A : Matrix n n ℂ} (h : A.IsHermitian) (x y : n → ℂ) :
    q A x y = conj (q A y x) := by
  rw [← q_conjTranspose, h.eq]

lemma q_im_zero {A : Matrix n n ℂ} (h : A.IsHermitian) (x : n → ℂ) : (q A x x).im = 0 := by
  have := congrArg Complex.im (q_hermitian h x x)
  simp at this
  linarith

lemma posSemidef_of_re {A : Matrix n n ℂ} (h : A.IsHermitian) (hp : ∀ x, 0 ≤ (q A x x).re) :
    A.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg h fun x =>
    Complex.le_def.mpr ⟨by simpa [q] using hp x, by simpa [q] using (q_im_zero h x).symm⟩

lemma re_nonneg {A : Matrix n n ℂ} (h : A.PosSemidef) (x : n → ℂ) : 0 ≤ (q A x x).re := by
  simpa [q] using (Complex.le_def.mp (h.dotProduct_mulVec_nonneg x)).1

lemma q_mul (A B : Matrix n n ℂ) (hA : A.IsHermitian) (x y : n → ℂ) :
    q (A * B) x y = star (A *ᵥ x) ⬝ᵥ (B *ᵥ y) := by
  unfold q
  rw [star_mulVec, hA.eq, ← mulVec_mulVec, dotProduct_mulVec]

lemma self_dot (x : n → ℂ) : star x ⬝ᵥ x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma self_pos {x : n → ℂ} (hx : x ≠ 0) : 0 < ∑ i, ‖x i‖ ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨i, Finset.mem_univ i, by
    have : 0 < ‖x i‖ := norm_pos_iff.mpr hi
    positivity⟩

/-- Normalising a nonzero vector. -/
lemma normalise {x : n → ℂ} (hx : x ≠ 0) :
    ∃ y : n → ℂ, star y ⬝ᵥ y = 1 ∧
      ∀ A : Matrix n n ℂ, q A x x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) * q A y y := by
  have hr := self_pos hx
  set r := ∑ i, ‖x i‖ ^ 2 with hrdef
  have h1 : (Real.sqrt r)⁻¹ * (Real.sqrt r)⁻¹ = r⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hr.le]
  have hc : ((((Real.sqrt r)⁻¹ : ℝ) : ℂ)) * (((Real.sqrt r)⁻¹ : ℝ) : ℂ) = ((r⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, h1]
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨(((Real.sqrt r)⁻¹ : ℝ) : ℂ) • x, ?_, fun A => ?_⟩
  · rw [star_smul, smul_dotProduct, dotProduct_smul, self_dot, ← hrdef, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, Complex.star_def, Complex.conj_ofReal, hc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hr.ne', Complex.ofReal_one]
  · rw [q_smul_left, q_smul_right, Complex.conj_ofReal, ← mul_assoc, ← mul_assoc, mul_assoc (r : ℂ),
      hc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_mul]

/-- A Hermitian matrix that is not positive semidefinite has a negative eigenvalue. -/
lemma exists_neg_eigen {A : Matrix n n ℂ} (h : A.IsHermitian) (hn : ¬ A.PosSemidef) :
    ∃ (x : n → ℂ) (l : ℝ), l < 0 ∧ x ≠ 0 ∧ A *ᵥ x = (l : ℂ) • x := by
  classical
  have hz : ∃ z, (q A z z).re < 0 := by
    by_contra hcon
    push Not at hcon
    exact hn (posSemidef_of_re h hcon)
  obtain ⟨z, hz⟩ := hz
  have hz0 : z ≠ 0 := by rintro rfl; simp [q] at hz
  let S : Set (n → ℂ) := {x | star x ⬝ᵥ x = 1}
  have hcont : Continuous fun x : n → ℂ => (q A x x).re := by unfold q; fun_prop
  have hclosed : IsClosed S := isClosed_eq (by fun_prop) continuous_const
  have hsub : S ⊆ Metric.closedBall 0 1 := by
    intro x hx
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hx' : ∑ i, ‖x i‖ ^ 2 = 1 := by
      have : star x ⬝ᵥ x = 1 := hx
      rw [self_dot] at this
      exact_mod_cast this
    have : ‖x i‖ ^ 2 ≤ 1 := hx' ▸ Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ i)
    nlinarith [norm_nonneg (x i)]
  have hcomp : IsCompact S := (isCompact_closedBall 0 1).of_isClosed_subset hclosed hsub
  obtain ⟨w, hw, hwz⟩ := normalise hz0
  obtain ⟨x, hx, hmin⟩ := hcomp.exists_isMinOn ⟨w, hw⟩ hcont.continuousOn
  set l := (q A x x).re with hl
  have hlneg : l < 0 := by
    have h1 : l ≤ (q A w w).re := hmin hw
    have h2 := hwz A
    rw [h2, Complex.re_ofReal_mul] at hz
    have := self_pos hz0
    by_contra hcon
    push Not at hcon
    nlinarith
  have hx1 : star x ⬝ᵥ x = 1 := hx
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx1
  have hone : ∀ y : n → ℂ, q (1 : Matrix n n ℂ) y y = star y ⬝ᵥ y := fun y => by simp [q]
  have hB : (A - (l : ℂ) • (1 : Matrix n n ℂ)).PosSemidef := by
    refine posSemidef_of_re ?_ fun y => ?_
    · refine h.sub ?_
      unfold IsHermitian
      rw [conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
    · by_cases hy : y = 0
      · simp [hy, q]
      obtain ⟨u, hu, huy⟩ := normalise hy
      rw [huy, Complex.re_ofReal_mul]
      refine mul_nonneg (self_pos hy).le ?_
      rw [q_sub_mat, q_smul_mat, hone, hu, mul_one, Complex.sub_re, Complex.ofReal_re]
      have : l ≤ (q A u u).re := hmin hu
      linarith
  have hzero : star x ⬝ᵥ ((A - (l : ℂ) • (1 : Matrix n n ℂ)) *ᵥ x) = 0 := by
    change q (A - (l : ℂ) • (1 : Matrix n n ℂ)) x x = 0
    rw [q_sub_mat, q_smul_mat, hone, hx1, mul_one]
    apply Complex.ext
    · simp [hl]
    · simp [q_im_zero h x]
  have := hB.dotProduct_mulVec_zero_iff.mp hzero
  refine ⟨x, l, hlneg, hx0, ?_⟩
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at this
  exact this

lemma q_sub_left (A : Matrix n n ℂ) (x y z : n → ℂ) : q A (x - y) z = q A x z - q A y z := by
  simp [q, sub_dotProduct]
lemma q_sub_right (A : Matrix n n ℂ) (x y z : n → ℂ) : q A x (y - z) = q A x y - q A x z := by
  simp [q, mulVec_sub, dotProduct_sub]

/-! ### Block matrices -/

lemma q_block (A B C D : Matrix n n ℂ) (u v : n → ℂ) :
    q (fromBlocks A B C D) (Sum.elim u v) (Sum.elim u v) =
      q A u u + q B u v + q C v u + q D v v := by
  have h : star (Sum.elim u v) = Sum.elim (star u) (star v) := by
    ext i; cases i <;> rfl
  unfold q
  rw [h, fromBlocks_mulVec, sumElim_dotProduct_sumElim, Sum.elim_comp_inl, Sum.elim_comp_inr,
    dotProduct_add, dotProduct_add]
  ring

omit [Fintype n] in
lemma exists_elim (x : n ⊕ n → ℂ) : ∃ u v : n → ℂ, x = Sum.elim u v :=
  ⟨x ∘ Sum.inl, x ∘ Sum.inr, (Sum.elim_comp_inl_inr x).symm⟩

lemma block_psd {P T : Matrix n n ℂ} (hP : P.PosSemidef)
    (h : ∀ u v, 0 ≤ (q P u u).re + (q P v v).re + 2 * (q T u v).re) :
    (fromBlocks P T Tᴴ P).PosSemidef := by
  refine posSemidef_of_re (IsHermitian.fromBlocks hP.1 rfl hP.1) fun x => ?_
  obtain ⟨u, v, rfl⟩ := exists_elim x
  have := h u v
  rw [q_block, q_conjTranspose]
  simp only [Complex.add_re, Complex.conj_re]
  linarith

lemma block_form {P T : Matrix n n ℂ} (h : (fromBlocks P T Tᴴ P).PosSemidef) (u v : n → ℂ) :
    0 ≤ (q P u u).re + (q P v v).re + 2 * (q T u v).re := by
  have := re_nonneg h (Sum.elim u v)
  rw [q_block, q_conjTranspose] at this
  simp only [Complex.add_re, Complex.conj_re] at this
  linarith

/-! ### The sector condition -/

lemma sector_all {α : ℝ} {T : Matrix n n ℂ} (hT : Sectorial α T) (x : n → ℂ) :
    |(q T x x).im| ≤ Real.tan α * (q T x x).re := by
  by_cases hx : x = 0
  · simp [hx, q]
  obtain ⟨y, hy, h⟩ := normalise hx
  have hr := self_pos hx
  rw [h, Complex.im_ofReal_mul, Complex.re_ofReal_mul, abs_mul, abs_of_pos hr]
  have h2 : |(q T y y).im| ≤ Real.tan α * (q T y y).re := (hT y hy).2
  calc _ ≤ (∑ i, ‖x i‖ ^ 2) * (Real.tan α * (q T y y).re) := mul_le_mul_of_nonneg_left h2 hr.le
    _ = _ := by ring

/-! ### Real inequalities -/

/-- The choice of the test matrix `A - δ adj A` in the two-dimensional inequality. Here `U = |tr M/2|²` and
`W = |m|²` for the vector `m` obtained by turning the phase of `M` until its trace is real. -/
lemma key_test {a0 a1 a2 a3 b0 b1 b2 b3 d U W m1 m2 m3 : ℝ}
    (hC : ∀ y0 y1 y2 y3 : ℝ,
      2 * (a0 * y0 + a1 * y1 + a2 * y2 + a3 * y3) ^ 2 + 2 * (b0 * y0 + b1 * y1 + b2 * y2 + b3 * y3) ^ 2
      ≤ (1 + d) * y0 ^ 2 + (1 - d) * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2))
    (d1 : 0 ≤ 1 + d) (d2 : 0 ≤ 1 - d) (hU : U = a0 ^ 2 + b0 ^ 2)
    (hm1 : m1 = a0 * a1 + b0 * b1) (hm2 : m2 = a0 * a2 + b0 * b2) (hm3 : m3 = a0 * a3 + b0 * b3)
    (hW : W = m1 ^ 2 + m2 ^ 2 + m3 ^ 2) :
    2 * ((1 - d) * U ^ 2 + (1 + d) * W) ≤ U * ((1 - d) * (1 + d)) := by
  have hU0 : 0 ≤ U := by rw [hU]; positivity
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hc := hC ((1 - d) * U) ((1 + d) * m1) ((1 + d) * m2) ((1 + d) * m3)
  obtain ⟨E, hE⟩ : ∃ E, E = (1 - d) * U ^ 2 + (1 + d) * W := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  obtain ⟨p, hp⟩ : ∃ p, p = a0 * ((1 - d) * U) + a1 * ((1 + d) * m1) + a2 * ((1 + d) * m2)
    + a3 * ((1 + d) * m3) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = b0 * ((1 - d) * U) + b1 * ((1 + d) * m1) + b2 * ((1 + d) * m2)
    + b3 * ((1 + d) * m3) := ⟨_, rfl⟩
  rw [← hp, ← hr] at hc
  have e1 : a0 * p + b0 * r = E := by
    rw [hp, hr, hE, hW, hU, hm1, hm2, hm3]; ring
  have e2 : E ^ 2 ≤ U * (p ^ 2 + r ^ 2) := by
    have : U * (p ^ 2 + r ^ 2) = E ^ 2 + (b0 * p - a0 * r) ^ 2 := by rw [← e1, hU]; ring
    rw [this]
    linarith [sq_nonneg (b0 * p - a0 * r)]
  have e3 : (1 + d) * ((1 - d) * U) ^ 2 + (1 - d) * (((1 + d) * m1) ^ 2 + ((1 + d) * m2) ^ 2
      + ((1 + d) * m3) ^ 2) = (1 - d) * (1 + d) * E := by
    rw [hE, hW]; ring
  rw [e3] at hc
  have e4 : 2 * E * E ≤ U * ((1 - d) * (1 + d)) * E := by
    have := mul_le_mul_of_nonneg_left hc hU0
    linarith
  rw [← hE]
  rcases hE0.eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact mul_nonneg hU0 (mul_nonneg d2 d1)
  · exact le_of_mul_le_mul_right e4 h

/-- `U Re(e^{-2iθ} det M) ≤ U |det M|`, written without phases. -/
lemma phase_det {a b p w D : ℝ} (hD0 : 0 ≤ D) (hD : D ^ 2 = p ^ 2 + 4 * w ^ 2) :
    (a ^ 2 - b ^ 2) * p + 4 * (a * b) * w ≤ (a ^ 2 + b ^ 2) * D := by
  apply le_of_sq_le_sq _ (by positivity)
  have : ((a ^ 2 + b ^ 2) * D) ^ 2 - ((a ^ 2 - b ^ 2) * p + 4 * (a * b) * w) ^ 2
      = 4 * ((a ^ 2 - b ^ 2) * w - a * b * p) ^ 2 := by
    rw [mul_pow, hD]; ring
  linarith [sq_nonneg ((a ^ 2 - b ^ 2) * w - a * b * p)]

/-- Step 3: `tr M*M ≤ 1 - δ + |det M| (1 + δ)`. -/
lemma key_real {a0 a1 a2 a3 b0 b1 b2 b3 D d : ℝ} (h0 : 0 < a0)
    (hd : d = a0 ^ 2 + b0 ^ 2 - (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) - (b1 ^ 2 + b2 ^ 2 + b3 ^ 2))
    (hC : ∀ y0 y1 y2 y3 : ℝ,
      2 * (a0 * y0 + a1 * y1 + a2 * y2 + a3 * y3) ^ 2 + 2 * (b0 * y0 + b1 * y1 + b2 * y2 + b3 * y3) ^ 2
      ≤ (1 + d) * y0 ^ 2 + (1 - d) * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2))
    (hD0 : 0 ≤ D)
    (hD : D ^ 2 = (a0 ^ 2 - (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) - (b0 ^ 2 - (b1 ^ 2 + b2 ^ 2 + b3 ^ 2))) ^ 2
      + 4 * (a0 * b0 - (a1 * b1 + a2 * b2 + a3 * b3)) ^ 2) :
    2 * (a0 ^ 2 + b0 ^ 2 + (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) + (b1 ^ 2 + b2 ^ 2 + b3 ^ 2)) ≤
      1 - d + D * (1 + d) := by
  have d1 : 0 ≤ 1 + d := by
    have := hC 1 0 0 0
    linarith [sq_nonneg a0, sq_nonneg b0, sq_nonneg (a0 * 1 + a1 * 0 + a2 * 0 + a3 * 0),
      sq_nonneg (b0 * 1 + b1 * 0 + b2 * 0 + b3 * 0)]
  have d2 : 0 ≤ 1 - d := by
    have := hC 0 1 0 0
    linarith [sq_nonneg (a0 * 0 + a1 * 1 + a2 * 0 + a3 * 0), sq_nonneg (b0 * 0 + b1 * 1 + b2 * 0 + b3 * 0)]
  obtain ⟨U, hU⟩ : ∃ U, U = a0 ^ 2 + b0 ^ 2 := ⟨_, rfl⟩
  obtain ⟨m1, hm1⟩ : ∃ m, m = a0 * a1 + b0 * b1 := ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ m, m = a0 * a2 + b0 * b2 := ⟨_, rfl⟩
  obtain ⟨m3, hm3⟩ : ∃ m, m = a0 * a3 + b0 * b3 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = m1 ^ 2 + m2 ^ 2 + m3 ^ 2 := ⟨_, rfl⟩
  have hUp : 0 < U := by rw [hU]; positivity
  have e5 := key_test hC d1 d2 hU hm1 hm2 hm3 hW
  have f1 := phase_det (a := a0) (b := b0) hD0 hD
  have f2 : (a0 ^ 2 - b0 ^ 2) * (a0 ^ 2 - (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) - (b0 ^ 2 - (b1 ^ 2 + b2 ^ 2 + b3 ^ 2)))
      + 4 * (a0 * b0) * (a0 * b0 - (a1 * b1 + a2 * b2 + a3 * b3)) = U * (2 * U - d) - 2 * W := by
    rw [hW, hU, hd, hm1, hm2, hm3]; ring
  rw [f2, ← hU] at f1
  have f3 := mul_le_mul_of_nonneg_right f1 d1
  have f4 : U * (2 * (2 * U - d)) ≤ U * (1 - d + D * (1 + d)) := by linarith
  have f5 := le_of_mul_le_mul_left f4 hUp
  have f6 : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) = U - d := by rw [hU, hd]; ring
  linarith

/-- sector inequality in terms of determinants -/
lemma sector_real {t x y w D k : ℝ} (ht : 0 < t) (hD0 : 0 ≤ D) (hD : D ^ 2 = (x - y) ^ 2 + 4 * w ^ 2)
    (h1 : 2 * t * w ≤ t ^ 2 * x + y) (h2 : -(2 * t * w) ≤ t ^ 2 * x + y) (h3 : y ≤ t ^ 2 * x)
    (hx : 0 ≤ x) (hk : k * (1 + t ^ 2) = 1 - t ^ 2) : k * D ≤ x + y := by
  have hK : 0 < 1 + t ^ 2 := by positivity
  suffices h : (1 - t ^ 2) * D ≤ (1 + t ^ 2) * (x + y) by
    have : (1 + t ^ 2) * (k * D) ≤ (1 + t ^ 2) * (x + y) := by
      calc _ = k * (1 + t ^ 2) * D := by ring
        _ = (1 - t ^ 2) * D := by rw [hk]
        _ ≤ _ := h
    exact le_of_mul_le_mul_left this hK
  have hy : 0 ≤ t ^ 2 * x + y := by linarith
  have hw : 4 * t ^ 2 * w ^ 2 ≤ (t ^ 2 * x + y) ^ 2 := by nlinarith
  rcases le_total 0 (1 - t ^ 2) with hj | hj
  · have hs : 0 ≤ x + y := by nlinarith
    apply le_of_sq_le_sq _ (by positivity)
    have g1 : t ^ 2 * D ^ 2 ≤ (1 + t ^ 2) * (t ^ 2 * x ^ 2 + y ^ 2) := by rw [hD]; nlinarith
    have g2 : (1 - t ^ 2) ^ 2 * (t ^ 2 * x ^ 2 + y ^ 2) ≤ t ^ 2 * (1 + t ^ 2) * (x + y) ^ 2 := by
      have e : t ^ 2 * (1 + t ^ 2) * (x + y) ^ 2 - (1 - t ^ 2) ^ 2 * (t ^ 2 * x ^ 2 + y ^ 2) =
          (t ^ 2 * x + y) * (2 * (1 - t ^ 2) * (t ^ 2 * x - y) + (1 + t ^ 2) * (t ^ 2 * x + y)
            ) + (0 : ℝ) := by
        ring
      nlinarith [mul_nonneg hy (mul_nonneg hj (sub_nonneg.mpr h3)), mul_nonneg hK.le (mul_nonneg hy hy)]
    have g3 : t ^ 2 * ((1 - t ^ 2) * D) ^ 2 ≤ t ^ 2 * ((1 + t ^ 2) * (x + y)) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left g1 (sq_nonneg (1 - t ^ 2)),
        mul_le_mul_of_nonneg_left g2 hK.le]
    exact le_of_mul_le_mul_left g3 (by positivity)
  · have : x - y ≤ D := by
      apply le_of_sq_le_sq _ hD0
      nlinarith [sq_nonneg w]
    nlinarith [mul_le_mul_of_nonpos_left this hj]

/-- last scalar step -/
lemma final_real {s C X Y D d : ℝ} (hC1 : 1 < C)
    (hC : (C - 1) * (1 - C + 2 * s ^ 2 * C) = s ^ 4 * C) (hX : 0 ≤ X) (hY : D ^ 2 ≤ X * Y)
    (hD0 : 0 ≤ D) (hD1 : D ≤ 1) (h : X + Y ≤ 1 - d + D * (1 + d)) (hd : (1 - 2 * s ^ 2) * D ≤ d) :
    X ≤ C := by
  by_contra hcon
  push Not at hcon
  set N := 1 + 2 * s ^ 2 * D + (1 - 2 * s ^ 2) * D ^ 2 with hN
  have h1 : X + Y ≤ N := by rw [hN]; nlinarith [mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hD1)]
  have h2 : X ^ 2 + D ^ 2 ≤ X * N := by nlinarith
  have h3 : C * N ≤ C ^ 2 + D ^ 2 := by
    have : (C - 1) * (C ^ 2 + D ^ 2 - C * N) = C * (C - 1 - s ^ 2 * D) ^ 2 := by
      rw [hN]; linear_combination (D ^ 2) * hC
    have h4 : 0 ≤ (C - 1) * (C ^ 2 + D ^ 2 - C * N) := by rw [this]; positivity
    linarith [nonneg_of_mul_nonneg_right h4 (by linarith)]
  have h5 : (X - C) * (C * X - D ^ 2) ≤ 0 := by nlinarith
  have h6 : 0 < C * X - D ^ 2 := by nlinarith
  nlinarith [mul_pos (sub_pos.mpr hcon) h6]

/-- Two vectors in the forward light cone have nonnegative Lorentz product. -/
lemma mixed_nonneg {p0 p1 p2 p3 r0 r1 r2 r3 : ℝ} (hp : 0 ≤ p0) (hr : 0 ≤ r0)
    (h1 : p1 ^ 2 + p2 ^ 2 + p3 ^ 2 ≤ p0 ^ 2) (h2 : r1 ^ 2 + r2 ^ 2 + r3 ^ 2 ≤ r0 ^ 2) :
    p1 * r1 + p2 * r2 + p3 * r3 ≤ p0 * r0 := by
  apply le_of_sq_le_sq _ (mul_nonneg hp hr)
  have h3 : (p1 * r1 + p2 * r2 + p3 * r3) ^ 2 ≤ (p1 ^ 2 + p2 ^ 2 + p3 ^ 2) * (r1 ^ 2 + r2 ^ 2 + r3 ^ 2) := by
    linarith [sq_nonneg (p1 * r2 - p2 * r1), sq_nonneg (p1 * r3 - p3 * r1), sq_nonneg (p2 * r3 - p3 * r2)]
  have h4 := mul_le_mul h1 h2 (by positivity) (by positivity)
  rw [mul_pow]
  linarith

/-- The real inequality behind `plane`. -/
lemma plane_real {t s C a0 a1 a2 a3 b0 b1 b2 b3 : ℝ} (ht : 0 < t)
    (hts : (1 - 2 * s ^ 2) * (1 + t ^ 2) = 1 - t ^ 2) (hC1 : 1 < C)
    (hC : (C - 1) * (1 - C + 2 * s ^ 2 * C) = s ^ 4 * C) (ha0 : 0 < a0)
    (hCC : ∀ y0 y1 y2 y3 : ℝ,
      2 * (a0 * y0 + a1 * y1 + a2 * y2 + a3 * y3) ^ 2 + 2 * (b0 * y0 + b1 * y1 + b2 * y2 + b3 * y3) ^ 2
      ≤ (1 + (a0 ^ 2 + b0 ^ 2 - (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) - (b1 ^ 2 + b2 ^ 2 + b3 ^ 2))) * y0 ^ 2
        + (1 - (a0 ^ 2 + b0 ^ 2 - (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) - (b1 ^ 2 + b2 ^ 2 + b3 ^ 2)))
          * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2))
    (h1 : 2 * t * (a0 * b0 - (a1 * b1 + a2 * b2 + a3 * b3)) ≤
      t ^ 2 * (a0 ^ 2 - (a1 ^ 2 + a2 ^ 2 + a3 ^ 2)) + (b0 ^ 2 - (b1 ^ 2 + b2 ^ 2 + b3 ^ 2)))
    (h2 : -(2 * t * (a0 * b0 - (a1 * b1 + a2 * b2 + a3 * b3))) ≤
      t ^ 2 * (a0 ^ 2 - (a1 ^ 2 + a2 ^ 2 + a3 ^ 2)) + (b0 ^ 2 - (b1 ^ 2 + b2 ^ 2 + b3 ^ 2)))
    (h3 : b0 ^ 2 - (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) ≤ t ^ 2 * (a0 ^ 2 - (a1 ^ 2 + a2 ^ 2 + a3 ^ 2)))
    (hx : 0 ≤ a0 ^ 2 - (a1 ^ 2 + a2 ^ 2 + a3 ^ 2)) :
    (a0 + a3) ^ 2 + (b0 + b3) ^ 2 + ((a1 - b2) ^ 2 + (a2 + b1) ^ 2) ≤ C := by
  obtain ⟨D, hD0, hD⟩ : ∃ D : ℝ, 0 ≤ D ∧ D ^ 2 =
      (a0 ^ 2 - (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) - (b0 ^ 2 - (b1 ^ 2 + b2 ^ 2 + b3 ^ 2))) ^ 2
      + 4 * (a0 * b0 - (a1 * b1 + a2 * b2 + a3 * b3)) ^ 2 :=
    ⟨Real.sqrt _, Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  have hkey := key_real ha0 rfl hCC hD0 hD
  have hsec := sector_real ht hD0 hD h1 h2 h3 hx hts
  have hXY : D ^ 2 ≤ ((a0 + a3) ^ 2 + (b0 + b3) ^ 2 + ((a1 - b2) ^ 2 + (a2 + b1) ^ 2))
      * ((a0 - a3) ^ 2 + (b0 - b3) ^ 2 + ((a1 + b2) ^ 2 + (b1 - a2) ^ 2)) := by
    have : ((a0 + a3) ^ 2 + (b0 + b3) ^ 2 + ((a1 - b2) ^ 2 + (a2 + b1) ^ 2))
      * ((a0 - a3) ^ 2 + (b0 - b3) ^ 2 + ((a1 + b2) ^ 2 + (b1 - a2) ^ 2)) = D ^ 2
      + ((a0 + a3) * (a1 + b2) + (b0 + b3) * (b1 - a2) + (a1 - b2) * (a0 - a3) + (a2 + b1) * (b0 - b3)) ^ 2
      + ((a0 + a3) * (b1 - a2) - (b0 + b3) * (a1 + b2) + (a1 - b2) * (b0 - b3) - (a2 + b1) * (a0 - a3)) ^ 2
      := by rw [hD]; ring
    rw [this]
    linarith [sq_nonneg ((a0 + a3) * (a1 + b2) + (b0 + b3) * (b1 - a2) + (a1 - b2) * (a0 - a3)
      + (a2 + b1) * (b0 - b3)), sq_nonneg ((a0 + a3) * (b1 - a2) - (b0 + b3) * (a1 + b2)
      + (a1 - b2) * (b0 - b3) - (a2 + b1) * (a0 - a3))]
  have hD1 : D ≤ 1 := by
    have hF := hCC 1 0 0 0
    have hF' : a0 ^ 2 + b0 ^ 2 + (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) + (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) ≤ 1 := by linarith
    apply le_of_sq_le_sq _ zero_le_one
    have e : ((a0 + a3) ^ 2 + (b0 + b3) ^ 2 + ((a1 - b2) ^ 2 + (a2 + b1) ^ 2))
      * ((a0 - a3) ^ 2 + (b0 - b3) ^ 2 + ((a1 + b2) ^ 2 + (b1 - a2) ^ 2)) ≤
      (a0 ^ 2 + b0 ^ 2 + (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) + (b1 ^ 2 + b2 ^ 2 + b3 ^ 2)) ^ 2 := by
      have := sq_nonneg (((a0 + a3) ^ 2 + (b0 + b3) ^ 2 + ((a1 - b2) ^ 2 + (a2 + b1) ^ 2))
        - ((a0 - a3) ^ 2 + (b0 - b3) ^ 2 + ((a1 + b2) ^ 2 + (b1 - a2) ^ 2)))
      linarith
    have := pow_le_one₀ (n := 2) (by positivity) hF'
    linarith
  refine final_real hC1 hC (by positivity) hXY hD0 hD1 (d := a0 ^ 2 + b0 ^ 2 - (a1 ^ 2 + a2 ^ 2 + a3 ^ 2)
    - (b1 ^ 2 + b2 ^ 2 + b3 ^ 2)) (by linarith) (by linarith)

/-! ### The tensor inequality `(T ⊗ T* + T* ⊗ T)/2 ≤ S ⊗ S` -/

/-- The matrix of `Z ↦ P Z Q` on `n × n` matrices. -/
def sand (P Q : Matrix n n ℂ) : Matrix (n × n) (n × n) ℂ :=
  Matrix.of fun x y => P x.1 y.1 * Q y.2 x.2

/-- A vector on `n × n` read as a matrix. -/
def toMat (z : n × n → ℂ) : Matrix n n ℂ := Matrix.of fun i j => z (i, j)

lemma sand_mulVec (P Q : Matrix n n ℂ) (z : n × n → ℂ) :
    sand P Q *ᵥ z = fun x => (P * toMat z * Q) x.1 x.2 := by
  ext x
  simp only [sand, toMat, mulVec, dotProduct, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma dot_eq_trace (z : n × n → ℂ) (Y : Matrix n n ℂ) :
    star z ⬝ᵥ (fun x : n × n => Y x.1 x.2) = trace ((toMat z)ᴴ * Y) := by
  simp only [toMat, trace, dotProduct, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
    Pi.star_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

lemma q_sand (P Q : Matrix n n ℂ) (z : n × n → ℂ) :
    q (sand P Q) z z = trace ((toMat z)ᴴ * (P * toMat z * Q)) := by
  unfold q; rw [sand_mulVec, dot_eq_trace]

omit [Fintype n] in
lemma sand_hermitian {P Q : Matrix n n ℂ} (hP : P.IsHermitian) (hQ : Q.IsHermitian) :
    (sand P Q).IsHermitian := by
  ext x y
  simp only [sand, conjTranspose_apply, Matrix.of_apply, star_mul']
  rw [hP.apply, hQ.apply]

omit [Fintype n] in
lemma toMat_ne_zero {z : n × n → ℂ} (hz : z ≠ 0) : toMat z ≠ 0 := by
  intro h
  apply hz
  ext x
  exact congrFun (congrFun h x.1) x.2

lemma trace_gram_re (Z : Matrix n n ℂ) : (trace (Zᴴ * Z)).re = ∑ j, ∑ i, ‖Z i j‖ ^ 2 := by
  simp only [trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

lemma trace_gram_nonneg (Z : Matrix n n ℂ) : 0 ≤ (trace (Zᴴ * Z)).re := by
  rw [trace_gram_re]; positivity

lemma trace_form (P Z : Matrix n n ℂ) : trace (Zᴴ * P * Z) = ∑ j, q P (fun i => Z i j) (fun i => Z i j) := by
  simp only [trace, Matrix.diag, q]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, dotProduct, mulVec, conjTranspose_apply, Pi.star_apply]

lemma trace_form_nonneg {P : Matrix n n ℂ} (hP : P.PosSemidef) (Z : Matrix n n ℂ) :
    0 ≤ (trace (Zᴴ * P * Z)).re := by
  rw [trace_form, Complex.re_sum]
  exact Finset.sum_nonneg fun j _ => re_nonneg hP _

lemma trace_form_pos {P : Matrix n n ℂ} (hP : P.PosDef) {Z : Matrix n n ℂ} (hZ : Z ≠ 0) :
    0 < (trace (Zᴴ * P * Z)).re := by
  rw [trace_form, Complex.re_sum]
  obtain ⟨j, hj⟩ : ∃ j, (fun i => Z i j) ≠ 0 := by
    by_contra h
    push Not at h
    exact hZ (by ext i j; exact congrFun (h j) i)
  refine Finset.sum_pos' (fun j _ => re_nonneg hP.posSemidef _) ⟨j, Finset.mem_univ j, ?_⟩
  have := hP.dotProduct_mulVec_pos hj
  exact (Complex.lt_def.mp this).1

/-- `tr Z* P Z Q > 0` for positive definite `P`, `Q` and `Z ≠ 0`. -/
lemma trace_sand_pos [DecidableEq n] {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) {Z : Matrix n n ℂ}
    (hZ : Z ≠ 0) : 0 < (trace (Zᴴ * (P * Z * Q))).re := by
  have hH := sand_hermitian hP.1 hQ.1
  have hpsd : (sand P Q).PosSemidef := by
    by_contra hn
    obtain ⟨x, l, hl, hx, he⟩ := exists_neg_eigen hH hn
    set X := toMat x with hXdef
    have hX : X ≠ 0 := toMat_ne_zero hx
    have h1 : P * X * Q = (l : ℂ) • X := by
      ext i j
      have := congrFun he (i, j)
      rw [sand_mulVec] at this
      simpa [toMat, hXdef] using this
    have h2 : trace ((X * Q)ᴴ * P * (X * Q)) = (l : ℂ) * trace ((Xᴴ)ᴴ * Q * Xᴴ) := by
      calc _ = trace (Qᴴ * Xᴴ * (P * X * Q)) := by
            rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [h1, hQ.1.eq, Matrix.mul_smul, trace_smul, smul_eq_mul, conjTranspose_conjTranspose,
              Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm X, Matrix.mul_assoc]
    have h3 := trace_form_nonneg hP.posSemidef (X * Q)
    have h4 := trace_form_pos hQ (Z := Xᴴ) (by simpa using hX)
    rw [h2, Complex.re_ofReal_mul] at h3
    nlinarith
  let z : n × n → ℂ := fun x => Z x.1 x.2
  have hzZ : toMat z = Z := rfl
  have h5 := re_nonneg hpsd z
  rw [q_sand, hzZ] at h5
  refine lt_of_le_of_ne h5 fun h6 => hZ ?_
  have h7 : star z ⬝ᵥ (sand P Q *ᵥ z) = 0 := by
    apply Complex.ext
    · have := q_sand P Q z
      unfold q at this
      rw [this, hzZ, ← h6]; rfl
    · exact q_im_zero hH z
  have h8 := hpsd.dotProduct_mulVec_zero_iff.mp h7
  have h9 : P * Z * Q = 0 := by
    ext i j
    have := congrFun h8 (i, j)
    rw [sand_mulVec] at this
    simpa [hzZ] using this
  have hPu := hP.isUnit
  have hQu := hQ.isUnit
  have h10 : Z * Q = 0 := by
    apply hPu.mul_left_cancel
    rw [← Matrix.mul_assoc, h9, Matrix.mul_zero]
  apply hQu.mul_right_cancel
  rw [h10, Matrix.zero_mul]

lemma re_trace_cross_le (X Y : Matrix n n ℂ) :
    2 * (trace (Xᴴ * Y)).re ≤ (trace (Xᴴ * X)).re + (trace (Yᴴ * Y)).re := by
  have h := trace_gram_nonneg (X - Y)
  have e : trace (Yᴴ * X) = conj (trace (Xᴴ * Y)) := by
    rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub, e]
    at h
  simp only [Complex.sub_re, Complex.conj_re] at h
  linarith

/-- **Tensor inequality.** If `S > 0` and `S² = R² + J²` with `R`, `J` Hermitian, then
`tr Z* R Z R + tr Z* J Z J ≤ tr Z* S Z S` for every matrix `Z`. -/
theorem tensor_ineq [DecidableEq n] {S R J : Matrix n n ℂ} (hS : S.PosDef) (hR : R.IsHermitian)
    (hJ : J.IsHermitian) (hs : S * S = R * R + J * J) (Z : Matrix n n ℂ) :
    (trace (Zᴴ * (R * Z * R))).re + (trace (Zᴴ * (J * Z * J))).re ≤ (trace (Zᴴ * (S * Z * S))).re := by
  have hW : (sand S S - sand R R - sand J J).IsHermitian :=
    ((sand_hermitian hS.1 hS.1).sub (sand_hermitian hR hR)).sub (sand_hermitian hJ hJ)
  have hpsd : (sand S S - sand R R - sand J J).PosSemidef := by
    by_contra hn
    obtain ⟨x, l, hl, hx, he⟩ := exists_neg_eigen hW hn
    set X := toMat x with hXdef
    have hX : X ≠ 0 := toMat_ne_zero hx
    have h1 : S * X * S - R * X * R - J * X * J = (l : ℂ) • X := by
      ext i j
      have := congrFun he (i, j)
      rw [sub_mulVec, sub_mulVec, sand_mulVec, sand_mulVec, sand_mulVec] at this
      simpa [toMat, hXdef] using this
    have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
    obtain ⟨Y, hY⟩ : ∃ Y, Y = S⁻¹ * X * S := ⟨_, rfl⟩
    have hSY : S * Y = X * S := by
      rw [hY, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
    -- the eigenvalue equation paired with `Y`
    have hpos := trace_sand_pos hS.inv hS hX
    have h2 : (trace (Yᴴ * X)).re = (trace (Xᴴ * (S⁻¹ * X * S))).re := by
      have : trace (Yᴴ * X) = conj (trace (Xᴴ * Y)) := by
        rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
      rw [this, Complex.conj_re, hY]
    have h3 : trace (Yᴴ * (S * X * S)) = trace ((X * S)ᴴ * (X * S)) := by
      rw [← hSY, conjTranspose_mul, hS.1.eq, hSY]
      simp only [Matrix.mul_assoc]
    have split : ∀ A : Matrix n n ℂ, A.IsHermitian →
        2 * (trace (Yᴴ * (A * X * A))).re ≤ (trace (Yᴴ * (A * A) * Y)).re + (trace (X * (A * A) * Xᴴ)).re := by
      intro A hA
      have := re_trace_cross_le (A * Y) (X * A)
      rw [conjTranspose_mul, conjTranspose_mul, hA.eq] at this
      have e1 : Yᴴ * A * (X * A) = Yᴴ * (A * X * A) := by simp only [Matrix.mul_assoc]
      have e2 : Yᴴ * A * (A * Y) = Yᴴ * (A * A) * Y := by simp only [Matrix.mul_assoc]
      have e3 : trace (A * Xᴴ * (X * A)) = trace (X * (A * A) * Xᴴ) := by
        rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      rwa [e1, e2, e3] at this
    have hR2 := split R hR
    have hJ2 := split J hJ
    have a1 : trace (Yᴴ * (R * R) * Y) + trace (Yᴴ * (J * J) * Y) = trace ((X * S)ᴴ * (X * S)) := by
      rw [← trace_add, ← Matrix.add_mul, ← Matrix.mul_add, ← hs, ← hSY, conjTranspose_mul, hS.1.eq]
      simp only [Matrix.mul_assoc]
    have a2 : trace (X * (R * R) * Xᴴ) + trace (X * (J * J) * Xᴴ) = trace ((X * S)ᴴ * (X * S)) := by
      rw [← trace_add, ← Matrix.add_mul, ← Matrix.mul_add, ← hs, Matrix.trace_mul_comm ((X * S)ᴴ),
        conjTranspose_mul, hS.1.eq]
      simp only [Matrix.mul_assoc]
    have h4 : trace (Yᴴ * (S * X * S)) - trace (Yᴴ * (R * X * R)) - trace (Yᴴ * (J * X * J)) =
        (l : ℂ) * trace (Yᴴ * X) := by
      rw [← trace_sub, ← trace_sub, ← Matrix.mul_sub, ← Matrix.mul_sub, h1, Matrix.mul_smul, trace_smul,
        smul_eq_mul]
    have r1 := congrArg Complex.re a1
    have r2 := congrArg Complex.re a2
    have r4 := congrArg Complex.re h4
    rw [h3] at r4
    simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul] at r1 r2 r4
    rw [h2] at r4
    nlinarith
  let z : n × n → ℂ := fun x => Z x.1 x.2
  have hzZ : toMat z = Z := rfl
  have h5 := re_nonneg hpsd z
  rw [q_sub_mat, q_sub_mat, q_sand, q_sand, q_sand, hzZ] at h5
  simp only [Complex.sub_re] at h5
  linarith

/-! ### Compression to two dimensions -/

/-- The Hermitian matrix `y₀ + y₁ σ₁ + y₂ σ₂ + y₃ σ₃`. -/
def pauli (y0 y1 y2 y3 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨y0 + y3, 0⟩, ⟨y1, -y2⟩; ⟨y1, y2⟩, ⟨y0 - y3, 0⟩]

lemma exists_pauli {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    ∃ a0 a1 a2 a3 : ℝ, A = pauli a0 a1 a2 a3 := by
  have h00 := congrArg Complex.im (hA.apply 0 0)
  have h11 := congrArg Complex.im (hA.apply 1 1)
  have h01r := congrArg Complex.re (hA.apply 0 1)
  have h01i := congrArg Complex.im (hA.apply 0 1)
  simp at h00 h11 h01r h01i
  refine ⟨((A 0 0).re + (A 1 1).re) / 2, (A 1 0).re, (A 1 0).im, ((A 0 0).re - (A 1 1).re) / 2, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli, Complex.ext_iff] <;> constructor <;> linarith

lemma trace_pauli (y0 y1 y2 y3 a0 a1 a2 a3 : ℝ) :
    (trace ((pauli y0 y1 y2 y3)ᴴ * (pauli a0 a1 a2 a3 * pauli y0 y1 y2 y3 * pauli a0 a1 a2 a3))).re =
      4 * (a0 * y0 + a1 * y1 + a2 * y2 + a3 * y3) ^ 2
        - 2 * (a0 ^ 2 - a1 ^ 2 - a2 ^ 2 - a3 ^ 2) * (y0 ^ 2 - y1 ^ 2 - y2 ^ 2 - y3 ^ 2) := by
  simp [pauli, trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma trace_pauli_one (y0 y1 y2 y3 : ℝ) :
    (trace ((pauli y0 y1 y2 y3)ᴴ * (1 * pauli y0 y1 y2 y3 * 1))).re =
      2 * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2) := by
  simp [pauli, trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma pauli_form (p0 p1 p2 p3 : ℝ) (u : Fin 2 → ℂ) :
    (q (pauli p0 p1 p2 p3) u u).re = (p0 + p3) * ((u 0).re ^ 2 + (u 0).im ^ 2)
      + (p0 - p3) * ((u 1).re ^ 2 + (u 1).im ^ 2)
      + 2 * p1 * ((u 0).re * (u 1).re + (u 0).im * (u 1).im)
      + 2 * p2 * ((u 0).re * (u 1).im - (u 0).im * (u 1).re) := by
  simp [q, pauli, dotProduct, mulVec, Fin.sum_univ_two]
  ring

/-- A positive semidefinite `2 × 2` matrix has nonnegative trace and determinant. -/
lemma pauli_cone {p0 p1 p2 p3 : ℝ} (h : ∀ u, 0 ≤ (q (pauli p0 p1 p2 p3) u u).re) :
    0 ≤ p0 ∧ p1 ^ 2 + p2 ^ 2 + p3 ^ 2 ≤ p0 ^ 2 := by
  have k1 := h ![1, 0]
  have k2 := h ![0, 1]
  have k3 := h ![⟨-p1, p2⟩, ⟨p0 + p3, 0⟩]
  have k4 := h ![⟨p0 - p3, 0⟩, ⟨-p1, -p2⟩]
  have k5 := h ![1, ⟨-p1, -p2⟩]
  rw [pauli_form] at k1 k2 k3 k4 k5
  simp at k1 k2 k3 k4 k5
  have hp : 0 ≤ p0 := by linarith
  refine ⟨hp, ?_⟩
  have k3' : 0 ≤ (p0 + p3) * (p0 ^ 2 - (p1 ^ 2 + p2 ^ 2 + p3 ^ 2)) := by linarith
  have k4' : 0 ≤ (p0 - p3) * (p0 ^ 2 - (p1 ^ 2 + p2 ^ 2 + p3 ^ 2)) := by linarith
  rcases (show 0 ≤ p0 + p3 by linarith).eq_or_lt with e | e
  · rcases (show 0 ≤ p0 - p3 by linarith).eq_or_lt with e' | e'
    · have h0 : p0 = 0 := by linarith
      have h3 : p3 = 0 := by linarith
      subst h0 h3
      linarith [sq_nonneg p1, sq_nonneg p2]
    · linarith [nonneg_of_mul_nonneg_right k4' e']
  · linarith [nonneg_of_mul_nonneg_right k3' e]

lemma compress {m : Type*} [Fintype m] (V : Matrix n m ℂ) (z : Matrix m m ℂ) (A : Matrix n n ℂ) :
    trace ((V * z * Vᴴ)ᴴ * (A * (V * z * Vᴴ) * A)) =
      trace (zᴴ * ((Vᴴ * A * V) * z * (Vᴴ * A * V))) := by
  have e : (V * z * Vᴴ)ᴴ * (A * (V * z * Vᴴ) * A) = V * (zᴴ * Vᴴ * A * V * z * Vᴴ * A) := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

lemma compress_apply {m : Type*} (V : Matrix n m ℂ) (A : Matrix n n ℂ) (k l : m) :
    (Vᴴ * A * V) k l = q A (fun i => V i k) (fun i => V i l) := by
  rw [Matrix.mul_assoc]
  simp only [q, Matrix.mul_apply, dotProduct, mulVec, conjTranspose_apply, Pi.star_apply]

lemma compress_q {m : Type*} [Fintype m] (V : Matrix n m ℂ) (A : Matrix n n ℂ) (u : m → ℂ) :
    q (Vᴴ * A * V) u u = q A (V *ᵥ u) (V *ᵥ u) := by
  unfold q
  rw [star_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, dotProduct_mulVec, dotProduct_mulVec]

/-- The two-dimensional statement: Steps 2 to 5 of the written proof. -/
lemma plane [DecidableEq n] {S R J : Matrix n n ℂ} {t s C : ℝ} (hS : S.PosDef) (hR : R.IsHermitian)
    (hJ : J.IsHermitian) (hs : S * S = R * R + J * J) (ht : 0 < t)
    (hts : (1 - 2 * s ^ 2) * (1 + t ^ 2) = 1 - t ^ 2)
    (sec : ∀ u, |(q J u u).re| ≤ t * (q R u u).re) (hC1 : 1 < C)
    (hC : (C - 1) * (1 - C + 2 * s ^ 2 * C) = s ^ 4 * C)
    {x y : n → ℂ} (hxx : q S x x = 1) (hyy : q S y y = 1) (hxy : q S x y = 0) (hx : 0 < (q R x x).re) :
    Complex.normSq (q R x x + Complex.I * q J x x) + Complex.normSq (q R y x + Complex.I * q J y x) ≤ C := by
  obtain ⟨V, hV⟩ : ∃ V : Matrix n (Fin 2) ℂ, V = Matrix.of fun i k => (![x, y] k) i := ⟨_, rfl⟩
  have c0 : (fun i => V i 0) = x := by rw [hV]; rfl
  have c1 : (fun i => V i 1) = y := by rw [hV]; rfl
  have hVS : Vᴴ * S * V = 1 := by
    have hyx : q S y x = 0 := by rw [q_hermitian hS.1, hxy, map_zero]
    ext k l
    rw [compress_apply]
    fin_cases k <;> fin_cases l <;> simp [c0, c1, hxx, hyy, hxy, hyx]
  have herm : ∀ A : Matrix n n ℂ, A.IsHermitian → (Vᴴ * A * V).IsHermitian := fun A hA => by
    unfold IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
  obtain ⟨a0, a1, a2, a3, ha⟩ := exists_pauli (herm R hR)
  obtain ⟨b0, b1, b2, b3, hb⟩ := exists_pauli (herm J hJ)
  -- (C)
  have hCC : ∀ y0 y1 y2 y3 : ℝ,
      2 * (a0 * y0 + a1 * y1 + a2 * y2 + a3 * y3) ^ 2 + 2 * (b0 * y0 + b1 * y1 + b2 * y2 + b3 * y3) ^ 2
      ≤ (1 + (a0 ^ 2 + b0 ^ 2 - (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) - (b1 ^ 2 + b2 ^ 2 + b3 ^ 2))) * y0 ^ 2
        + (1 - (a0 ^ 2 + b0 ^ 2 - (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) - (b1 ^ 2 + b2 ^ 2 + b3 ^ 2)))
          * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) := by
    intro y0 y1 y2 y3
    have h := tensor_ineq hS hR hJ hs (V * pauli y0 y1 y2 y3 * Vᴴ)
    rw [compress, compress, compress, hVS, ha, hb, trace_pauli, trace_pauli, trace_pauli_one] at h
    linarith
  -- sector
  have cone : ∀ e : ℝ, (e = 1 ∨ e = -1) → 0 ≤ t * a0 + e * b0 ∧
      (t * a1 + e * b1) ^ 2 + (t * a2 + e * b2) ^ 2 + (t * a3 + e * b3) ^ 2 ≤ (t * a0 + e * b0) ^ 2 := by
    intro e he
    refine pauli_cone fun u => ?_
    have h := sec (V *ᵥ u)
    rw [← compress_q, ← compress_q, ha, hb, pauli_form, pauli_form] at h
    rw [pauli_form]
    have := abs_le.mp h
    rcases he with rfl | rfl
    · linarith [this.1]
    · linarith [this.2]
  obtain ⟨p1, p2⟩ := cone 1 (Or.inl rfl)
  obtain ⟨m1, m2⟩ := cone (-1) (Or.inr rfl)
  have h3 : b0 ^ 2 - (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) ≤ t ^ 2 * (a0 ^ 2 - (a1 ^ 2 + a2 ^ 2 + a3 ^ 2)) := by
    have := mixed_nonneg p1 m1 p2 m2
    linarith
  have h1 : 2 * t * (a0 * b0 - (a1 * b1 + a2 * b2 + a3 * b3)) ≤
      t ^ 2 * (a0 ^ 2 - (a1 ^ 2 + a2 ^ 2 + a3 ^ 2)) + (b0 ^ 2 - (b1 ^ 2 + b2 ^ 2 + b3 ^ 2)) := by linarith
  have h2 : -(2 * t * (a0 * b0 - (a1 * b1 + a2 * b2 + a3 * b3))) ≤
      t ^ 2 * (a0 ^ 2 - (a1 ^ 2 + a2 ^ 2 + a3 ^ 2)) + (b0 ^ 2 - (b1 ^ 2 + b2 ^ 2 + b3 ^ 2)) := by linarith
  have hx0 : 0 ≤ a0 ^ 2 - (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) := by
    have : 0 ≤ t ^ 2 * (a0 ^ 2 - (a1 ^ 2 + a2 ^ 2 + a3 ^ 2)) := by linarith
    exact nonneg_of_mul_nonneg_right this (by positivity)
  -- entries
  have eR0 : q R x x = pauli a0 a1 a2 a3 0 0 := by rw [← ha, compress_apply, c0]
  have eR1 : q R y x = pauli a0 a1 a2 a3 1 0 := by rw [← ha, compress_apply, c0, c1]
  have eJ0 : q J x x = pauli b0 b1 b2 b3 0 0 := by rw [← hb, compress_apply, c0]
  have eJ1 : q J y x = pauli b0 b1 b2 b3 1 0 := by rw [← hb, compress_apply, c0, c1]
  have ha0 : 0 < a0 := by
    have e1 : 0 < a0 + a3 := by rw [eR0] at hx; simpa [pauli] using hx
    have e2 : 0 ≤ t * (a0 - a3) := by
      have h := sec (V *ᵥ ![0, 1])
      rw [← compress_q, ← compress_q, ha, hb, pauli_form, pauli_form] at h
      have := (abs_nonneg _).trans h
      simp at this
      linarith
    have := nonneg_of_mul_nonneg_right e2 ht
    linarith
  rw [eR0, eR1, eJ0, eJ1]
  have hval : Complex.normSq (pauli a0 a1 a2 a3 0 0 + Complex.I * pauli b0 b1 b2 b3 0 0)
      + Complex.normSq (pauli a0 a1 a2 a3 1 0 + Complex.I * pauli b0 b1 b2 b3 1 0) =
      (a0 + a3) ^ 2 + (b0 + b3) ^ 2 + ((a1 - b2) ^ 2 + (a2 + b1) ^ 2) := by
    simp [pauli, Complex.normSq_apply]
    ring
  rw [hval]
  exact plane_real ht hts hC1 hC ha0 hCC h1 h2 h3 hx0

/-! ### The upper bound for all sizes -/

/-- The sharp coefficient for the quadratic symmetric modulus. -/
noncomputable def coeff (α : ℝ) : ℝ :=
  Real.sqrt (1 + 2 * Real.sin α ^ 2 /
    (2 - Real.sin α ^ 2 + Real.sin α * Real.sqrt (4 + Real.sin α ^ 2)))

/-- The two facts about `C = coeff²` used in the proof, with `s = sin α`. -/
lemma coeff_facts {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    0 < 2 * s ^ 2 / (2 - s ^ 2 + s * Real.sqrt (4 + s ^ 2)) ∧
    ∀ C, C = 1 + 2 * s ^ 2 / (2 - s ^ 2 + s * Real.sqrt (4 + s ^ 2)) →
      (C - 1) * (1 - C + 2 * s ^ 2 * C) = s ^ 4 * C := by
  have hr0 : 0 ≤ Real.sqrt (4 + s ^ 2) := Real.sqrt_nonneg _
  have hr : Real.sqrt (4 + s ^ 2) ^ 2 = 4 + s ^ 2 := Real.sq_sqrt (by positivity)
  set r := Real.sqrt (4 + s ^ 2)
  obtain ⟨w, hw⟩ : ∃ w, w = 2 - s ^ 2 + s * r := ⟨_, rfl⟩
  have hs2 : s ^ 2 < 1 := by nlinarith
  have hw0 : 0 < w := by rw [hw]; nlinarith [mul_nonneg h0.le hr0]
  have hw2 : w ^ 2 + 2 * s ^ 2 * w = 4 * w - 4 + 8 * s ^ 2 := by
    rw [hw]; linear_combination (s ^ 2) * hr
  rw [← hw]
  refine ⟨by positivity, fun C hC => ?_⟩
  have hC' : (C - 1) * w = 2 * s ^ 2 := by rw [hC]; field_simp; ring
  have : w ^ 2 * ((C - 1) * (1 - C + 2 * s ^ 2 * C) - s ^ 4 * C) = 0 := by
    have hCw : C * w = 2 * s ^ 2 + w := by linear_combination hC'
    have e : w ^ 2 * ((C - 1) * (1 - C + 2 * s ^ 2 * C) - s ^ 4 * C) =
      ((C - 1) * w) * (-((C - 1) * w) + 2 * s ^ 2 * (C * w)) - s ^ 4 * (C * w) * w := by ring
    rw [e, hC', hCw]
    linear_combination (-s ^ 4) * hw2
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (by positivity)
  · linarith

lemma coeff_pos {α : ℝ} (h0 : 0 < Real.sin α) (h1 : Real.sin α < 1) : 0 < coeff α :=
  Real.sqrt_pos.mpr (by linarith [(coeff_facts h0 h1).1])

lemma coeff_sq {α : ℝ} (h0 : 0 < Real.sin α) (h1 : Real.sin α < 1) :
    coeff α ^ 2 = 1 + 2 * Real.sin α ^ 2 /
      (2 - Real.sin α ^ 2 + Real.sin α * Real.sqrt (4 + Real.sin α ^ 2)) :=
  Real.sq_sqrt (by linarith [(coeff_facts h0 h1).1])

/-- Real and imaginary part of a matrix. -/
noncomputable def reM (T : Matrix n n ℂ) : Matrix n n ℂ := (1 / 2 : ℂ) • (T + Tᴴ)
noncomputable def imM (T : Matrix n n ℂ) : Matrix n n ℂ := (-Complex.I / 2 : ℂ) • (T - Tᴴ)

omit [Fintype n] in
lemma reM_herm (T : Matrix n n ℂ) : (reM T).IsHermitian := by
  ext i j
  simp [reM, Complex.ext_iff]
  constructor <;> ring

omit [Fintype n] in
lemma imM_herm (T : Matrix n n ℂ) : (imM T).IsHermitian := by
  ext i j
  simp [imM, Complex.ext_iff]
  constructor <;> ring

lemma q_split (T : Matrix n n ℂ) (x y : n → ℂ) : q T x y = q (reM T) x y + Complex.I * q (imM T) x y := by
  unfold reM imM
  rw [q_smul_mat, q_smul_mat, q_add_mat, q_sub_mat]
  linear_combination ((q T x y - q Tᴴ x y) / 2) * Complex.I_mul_I

lemma q_reM (T : Matrix n n ℂ) (x : n → ℂ) : (q (reM T) x x).re = (q T x x).re := by
  have h := congrArg Complex.re (q_split T x x)
  have h' := q_im_zero (imM_herm T) x
  simp [h'] at h
  exact h.symm

lemma q_imM (T : Matrix n n ℂ) (x : n → ℂ) : (q (imM T) x x).re = (q T x x).im := by
  have h := congrArg Complex.im (q_split T x x)
  have h' := q_im_zero (reM_herm T) x
  simp [h'] at h
  exact h.symm

lemma parts_sq (T : Matrix n n ℂ) :
    reM T * reM T + imM T * imM T = (1 / 2 : ℂ) • (Tᴴ * T + T * Tᴴ) := by
  have hI : (-Complex.I / 2) * (-Complex.I / 2) = (-1 / 4 : ℂ) := by
    linear_combination (1 / 4 : ℂ) * Complex.I_mul_I
  unfold reM imM
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hI]
  simp only [add_mul, mul_add, sub_mul, mul_sub]
  module

lemma sectorial_re_pos {α : ℝ} {T : Matrix n n ℂ} (hT : Sectorial α T) {x : n → ℂ} (hx : x ≠ 0) :
    0 < (q T x x).re := by
  obtain ⟨y, hy, h⟩ := normalise hx
  rw [h, Complex.re_ofReal_mul]
  exact mul_pos (self_pos hx) (hT y hy).1

lemma modulus_posDef {α : ℝ} {T S : Matrix n n ℂ} (hT : Sectorial α T) (hS : S.PosSemidef)
    (hS2 : S * S = (1 / 2 : ℂ) • (Tᴴ * T + T * Tᴴ)) : S.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos hS.1 fun x hx => ?_
  refine lt_of_le_of_ne (hS.dotProduct_mulVec_nonneg x) fun h => ?_
  have h0 : S *ᵥ x = 0 := hS.dotProduct_mulVec_zero_iff.mp h.symm
  have h1 : q (reM T * reM T + imM T * imM T) x x = 0 := by
    rw [parts_sq, ← hS2, q_mul _ _ hS.1, h0]; simp
  rw [q_add_mat, q_mul _ _ (reM_herm T), q_mul _ _ (imM_herm T), self_dot, self_dot] at h1
  have h2 : (∑ i, ‖(reM T *ᵥ x) i‖ ^ 2 : ℝ) + ∑ i, ‖(imM T *ᵥ x) i‖ ^ 2 = 0 := by exact_mod_cast h1
  have h3 : reM T *ᵥ x = 0 := by
    by_contra hne
    have := self_pos hne
    have h4 : 0 ≤ ∑ i, ‖(imM T *ᵥ x) i‖ ^ 2 := by positivity
    linarith
  have h5 := sectorial_re_pos hT hx
  rw [← q_reM] at h5
  unfold q at h5
  rw [h3] at h5
  simp at h5

/-- `|⟨Tx, x⟩| ≤ ⟨Sx, x⟩`, normalised. -/
lemma diag_bound [DecidableEq n] {S R J : Matrix n n ℂ} (hS : S.PosDef) (hR : R.IsHermitian)
    (hJ : J.IsHermitian) (hs : S * S = R * R + J * J) {x : n → ℂ} (hxx : q S x x = 1) :
    Complex.normSq (q R x x + Complex.I * q J x x) ≤ 1 := by
  have h := tensor_ineq hS hR hJ hs
    ((Matrix.of fun i (_ : Fin 1) => x i) * (1 : Matrix (Fin 1) (Fin 1) ℂ) * (Matrix.of fun i (_ : Fin 1) => x i)ᴴ)
  have e : ∀ A : Matrix n n ℂ, ((Matrix.of fun i (_ : Fin 1) => x i)ᴴ * A * (Matrix.of fun i (_ : Fin 1) => x i))
      = Matrix.of fun _ _ => q A x x := fun A => by
    ext k l; rw [compress_apply]; rfl
  rw [compress, compress, compress, e, e, e, hxx] at h
  have r1 := q_im_zero hR x
  have r2 := q_im_zero hJ x
  simp [trace, Matrix.diag, Matrix.mul_apply, r1, r2] at h
  simp [Complex.normSq_apply, r1, r2]
  linarith

lemma amgm {c k L K : ℝ} (hc : 0 < c) (h : L ^ 2 ≤ c ^ 2 * K) : 2 * (k * L) ≤ c * (k ^ 2 + K) := by
  have : c * (2 * (k * L)) ≤ c * (c * (k ^ 2 + K)) := by linarith [sq_nonneg (c * k - L)]
  exact le_of_mul_le_mul_left this hc

/-- The form version of the upper bound. -/
lemma form_bound [DecidableEq n] {α : ℝ} (h0 : 0 < α) (h1 : α < Real.pi / 2) {T S : Matrix n n ℂ}
    (hT : Sectorial α T) (hS : S.PosSemidef) (hS2 : S * S = (1 / 2 : ℂ) • (Tᴴ * T + T * Tᴴ))
    (x w : n → ℂ) : 2 * (q T w x).re ≤ coeff α * ((q S x x).re + (q S w w).re) := by
  have hs0 : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have ho : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hsc := Real.sin_sq_add_cos_sq α
  have hs1 : Real.sin α < 1 := by nlinarith
  have htan : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two h0 h1
  have hts : (1 - 2 * Real.sin α ^ 2) * (1 + Real.tan α ^ 2) = 1 - Real.tan α ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
    linear_combination (-(2 * Real.sin α ^ 2)) * hsc
  obtain ⟨f1, f2⟩ := coeff_facts hs0 hs1
  have hCs := coeff_sq hs0 hs1
  have hcp := coeff_pos hs0 hs1
  have f3 := f2 _ hCs
  have hC1 : 1 < coeff α ^ 2 := by linarith
  set c := coeff α
  have hSd := modulus_posDef hT hS hS2
  have hsq : S * S = reM T * reM T + imM T * imM T := by rw [hS2, parts_sq]
  have sec : ∀ u, |(q (imM T) u u).re| ≤ Real.tan α * (q (reM T) u u).re := fun u => by
    rw [q_imM, q_reM]; exact sector_all hT u
  by_cases hx : x = 0
  · subst hx
    have := re_nonneg hS w
    have e1 : q T w 0 = 0 := by simp [q]
    have e2 : q S 0 0 = 0 := by simp [q]
    rw [e1, e2]
    simp
    exact mul_nonneg hcp.le this
  -- normalise `x`
  have npos : ∀ v : n → ℂ, v ≠ 0 → 0 < (q S v v).re := fun v hv =>
    (Complex.lt_def.mp (hSd.dotProduct_mulVec_pos hv)).1
  have unit : ∀ v : n → ℂ, v ≠ 0 → ∃ (k : ℝ) (y : n → ℂ), v = (k : ℂ) • y ∧ q S y y = 1 := by
    intro v hv
    have hp := npos v hv
    have hk : Real.sqrt (q S v v).re ^ 2 = (q S v v).re := Real.sq_sqrt hp.le
    have hk0 : 0 < Real.sqrt (q S v v).re := Real.sqrt_pos.mpr hp
    set k := Real.sqrt (q S v v).re
    have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
    refine ⟨k, (k : ℂ)⁻¹ • v, by rw [smul_smul, mul_inv_cancel₀ hkc, one_smul], ?_⟩
    have hv' : q S v v = (k : ℂ) ^ 2 := by
      apply Complex.ext
      · rw [← Complex.ofReal_pow, Complex.ofReal_re, hk]
      · rw [← Complex.ofReal_pow, Complex.ofReal_im, q_im_zero hS.1]
    rw [q_smul_left, q_smul_right, hv', map_inv₀, Complex.conj_ofReal]
    field_simp
  obtain ⟨k, x1, hxk, hx1⟩ := unit x hx
  have hx10 : x1 ≠ 0 := by rintro rfl; simp [q] at hx1
  have hA1 := diag_bound hSd (reM_herm T) (imM_herm T) hsq hx1
  rw [← q_split] at hA1
  have hSx : (q S x x).re = k ^ 2 := by
    rw [hxk, q_smul_left, q_smul_right, hx1, Complex.conj_ofReal, mul_one, ← Complex.ofReal_mul,
      Complex.ofReal_re, sq]
  obtain ⟨N, hN⟩ : ∃ N, N = q S x1 w := ⟨_, rfl⟩
  by_cases hw : w - N • x1 = 0
  · have hw' : w = N • x1 := sub_eq_zero.mp hw
    have hSw : (q S w w).re = Complex.normSq N := by
      rw [hw', q_smul_left, q_smul_right, hx1, mul_one, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    have hTw : (q T w x).re = k * (N.re * (q T x1 x1).re + N.im * (q T x1 x1).im) := by
      rw [hw', hxk, q_smul_left, q_smul_right, ← mul_assoc, mul_comm (conj N), mul_assoc,
        Complex.re_ofReal_mul]
      simp
    rw [hTw, hSx, hSw]
    refine amgm hcp ?_
    rw [Complex.normSq_apply] at hA1 ⊢
    set p := (q T x1 x1).re
    set r := (q T x1 x1).im
    have e : (N.re * p + N.im * r) ^ 2 + (N.re * r - N.im * p) ^ 2 =
      (p * p + r * r) * (N.re * N.re + N.im * N.im) := by ring
    have e2 : (p * p + r * r) * (N.re * N.re + N.im * N.im) ≤ c ^ 2 * (N.re * N.re + N.im * N.im) :=
      mul_le_mul_of_nonneg_right (by linarith) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    linarith [sq_nonneg (N.re * r - N.im * p)]
  · obtain ⟨m, x2, hwm, hx2⟩ := unit _ hw
    have hm0 : (m : ℂ) ≠ 0 := by
      intro h
      rw [h, zero_smul] at hwm
      exact hw hwm
    have h12 : q S x1 x2 = 0 := by
      have : (m : ℂ) * q S x1 x2 = 0 := by
        rw [← q_smul_right, ← hwm, q_sub_right, q_smul_right, hx1, ← hN]; ring
      exact (mul_eq_zero.mp this).resolve_left hm0
    have h21 : q S x2 x1 = 0 := by rw [q_hermitian hS.1, h12, map_zero]
    have hw' : w = N • x1 + (m : ℂ) • x2 := by rw [← hwm]; abel
    have hSw : (q S w w).re = Complex.normSq N + m ^ 2 := by
      rw [hw']
      simp only [q_add_left, q_add_right, q_smul_left, q_smul_right, hx1, hx2, h12, h21, Complex.conj_ofReal]
      rw [Complex.normSq_apply]
      simp
      ring
    have hTw : (q T w x).re = k * (N.re * (q T x1 x1).re + N.im * (q T x1 x1).im + m * (q T x2 x1).re) := by
      rw [hw', hxk]
      simp only [q_add_left, q_smul_left, q_smul_right, Complex.conj_ofReal]
      simp
    have hP := plane hSd (reM_herm T) (imM_herm T) hsq htan hts sec hC1 f3 hx1 hx2 h12
      (by rw [q_reM]; exact sectorial_re_pos hT hx10)
    rw [← q_split, ← q_split] at hP
    rw [hTw, hSx, hSw]
    refine amgm hcp ?_
    rw [Complex.normSq_apply] at hP ⊢
    rw [Complex.normSq_apply] at hP
    set p := (q T x1 x1).re
    set r := (q T x1 x1).im
    set p' := (q T x2 x1).re
    set r' := (q T x2 x1).im
    have e : (N.re * p + N.im * r + m * p') ^ 2 ≤ (p * p + r * r + p' * p') * (N.re * N.re + N.im * N.im + m ^ 2) := by
      linarith [sq_nonneg (N.re * r - N.im * p), sq_nonneg (N.re * p' - m * p), sq_nonneg (N.im * p' - m * r)]
    have e2 : (p * p + r * r + p' * p') * (N.re * N.re + N.im * N.im + m ^ 2) ≤
        c ^ 2 * (N.re * N.re + N.im * N.im + m ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith [mul_self_nonneg r'])
        (add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (sq_nonneg _))
    linarith

/-- **Upper bound.** If `T` is sectorial with angle `α`, `S = ((|T|² + |T*|²)/2)^{1/2}` and `P ≥ S`, then
`coeff α • P` is admissible for `T`. -/
theorem upper {α : ℝ} (h0 : 0 < α) (h1 : α < Real.pi / 2) {T S P : Matrix n n ℂ}
    (hT : Sectorial α T) (hS : S.PosSemidef) (hS2 : S * S = (1 / 2 : ℂ) • (Tᴴ * T + T * Tᴴ))
    (hP : P.PosSemidef) (hle : (P - S).PosSemidef) : Admissible ((coeff α : ℂ) • P) T := by
  classical
  have hc : 0 ≤ coeff α := Real.sqrt_nonneg _
  have hcP : ((coeff α : ℂ) • P).PosSemidef := hP.smul (by exact_mod_cast hc)
  refine ⟨hcP, block_psd hcP fun u v => ?_⟩
  have h := form_bound h0 h1 hT hS hS2 v ((-1 : ℂ) • u)
  have low : ∀ x : n → ℂ, (q S x x).re ≤ (q P x x).re := fun x => by
    have := re_nonneg hle x
    rw [q_sub_mat, Complex.sub_re] at this
    linarith
  rw [q_smul_left, q_smul_left, q_smul_right] at h
  simp at h
  rw [q_smul_mat, q_smul_mat, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have k1 := mul_le_mul_of_nonneg_left (low u) hc
  have k2 := mul_le_mul_of_nonneg_left (low v) hc
  linarith

/-! ### The extremal `2 × 2` matrix -/

/-- `T0`, with quadratic modulus `S0`. -/
def T0 (A B C : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(A : ℂ), ⟨0, B⟩; ⟨0, B⟩, (C : ℂ)]
def S0 (s1 s2 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(s1 : ℂ), 0; 0, (s2 : ℂ)]

lemma S0_psd {s1 s2 : ℝ} (h1 : 0 ≤ s1) (h2 : 0 ≤ s2) : (S0 s1 s2).PosSemidef := by
  refine posSemidef_of_re ?_ fun x => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [S0]
  · have e : (q (S0 s1 s2) x x).re = s1 * ((x 0).re ^ 2 + (x 0).im ^ 2) + s2 * ((x 1).re ^ 2 + (x 1).im ^ 2) := by
      simp [q, S0, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [e]; positivity

lemma T0_star (A B C : ℝ) : (T0 A B C)ᴴ = T0 A (-B) C := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T0, Complex.ext_iff]

lemma S0_sq {A B C s1 s2 : ℝ} (h1 : s1 ^ 2 = A ^ 2 + B ^ 2) (h2 : s2 ^ 2 = C ^ 2 + B ^ 2) :
    S0 s1 s2 * S0 s1 s2 = (1 / 2 : ℂ) • ((T0 A B C)ᴴ * T0 A B C + T0 A B C * (T0 A B C)ᴴ) := by
  rw [T0_star]
  ext i j
  fin_cases i <;> fin_cases j <;> refine Complex.ext ?_ ?_ <;>
    simp [S0, T0, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

lemma T0_sectorial {α A B C : ℝ} (ht : 0 < Real.tan α) (hA : 0 < A) (hC : 0 < C)
    (hB : B ^ 2 = Real.tan α ^ 2 * (A * C)) : Sectorial α (T0 A B C) := by
  intro x hx
  set t := Real.tan α
  set a := (x 0).re
  set a' := (x 0).im
  set b := (x 1).re
  set b' := (x 1).im
  have hN : a ^ 2 + a' ^ 2 + (b ^ 2 + b' ^ 2) = 1 := by
    have := congrArg Complex.re hx
    simp [dotProduct, Fin.sum_univ_two] at this
    linarith
  have hre : (star x ⬝ᵥ (T0 A B C *ᵥ x)).re = A * (a ^ 2 + a' ^ 2) + C * (b ^ 2 + b' ^ 2) := by
    simp [T0, dotProduct, mulVec, Fin.sum_univ_two]
    ring
  have him : (star x ⬝ᵥ (T0 A B C *ᵥ x)).im = 2 * B * (a * b + a' * b') := by
    simp [T0, dotProduct, mulVec, Fin.sum_univ_two]
    ring
  rw [hre, him]
  have hX : 0 ≤ a ^ 2 + a' ^ 2 := by positivity
  have hY : 0 ≤ b ^ 2 + b' ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · rcases hX.eq_or_lt with h | h
    · have : b ^ 2 + b' ^ 2 = 1 := by linarith
      rw [← h, this]; linarith
    · have := mul_pos hA h
      have := mul_nonneg hC.le hY
      linarith
  · have k : ∀ e : ℝ, e ^ 2 = 1 → 0 ≤ t * (A * (a ^ 2 + a' ^ 2) + C * (b ^ 2 + b' ^ 2))
        - e * (2 * B * (a * b + a' * b')) := by
      intro e he
      have : 0 ≤ (t * A) * (t * (A * (a ^ 2 + a' ^ 2) + C * (b ^ 2 + b' ^ 2))
        - e * (2 * B * (a * b + a' * b'))) := by
        have e2 : (t * A) * (t * (A * (a ^ 2 + a' ^ 2) + C * (b ^ 2 + b' ^ 2))
          - e * (2 * B * (a * b + a' * b'))) = (t * A * a - e * B * b) ^ 2 + (t * A * a' - e * B * b') ^ 2 := by
          linear_combination (-(b ^ 2 + b' ^ 2)) * hB - B ^ 2 * (b ^ 2 + b' ^ 2) * he
        rw [e2]; positivity
      exact nonneg_of_mul_nonneg_right this (mul_pos ht hA)
    have k1 := k 1 (by norm_num)
    have k2 := k (-1) (by norm_num)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma T0_lower {A B C s1 s2 c γ : ℝ} (h1 : 0 < s1) (h2 : 0 < s2) (hk : 0 < c * s1 - A)
    (hB : (c * s1 - A) * (c * s2 + C) = B ^ 2)
    (h : Admissible ((γ : ℂ) • S0 s1 s2) (T0 A B C)) : c ≤ γ := by
  obtain ⟨k, hkd⟩ : ∃ k, k = c * s1 - A := ⟨_, rfl⟩
  have := block_form h.2 ![⟨-B, 0⟩, ⟨0, -k⟩] ![⟨B, 0⟩, ⟨0, -k⟩]
  simp [q, T0, S0, dotProduct, mulVec, Fin.sum_univ_two] at this
  have e : 0 ≤ (γ - c) * (s1 * B ^ 2 + s2 * k ^ 2) := by
    have e1 : c * (s1 * B ^ 2 + s2 * k ^ 2) = A * B ^ 2 - C * k ^ 2 + 2 * B ^ 2 * k := by
      rw [← hkd] at hB
      have : c * s1 = k + A := by rw [hkd]; ring
      linear_combination B ^ 2 * this + k * hB
    rw [sub_mul, e1]
    linarith
  have hp : 0 < s1 * B ^ 2 + s2 * k ^ 2 := by
    have : 0 < k ^ 2 := by rw [hkd]; positivity
    positivity
  have := nonneg_of_mul_nonneg_left e hp
  linarith

/-- The numbers of the extremal matrix. -/
lemma witness {α : ℝ} (h0 : 0 < α) (h1 : α < Real.pi / 2) :
    ∃ A B C s1 s2 : ℝ, 0 < A ∧ 0 < C ∧ B ^ 2 = Real.tan α ^ 2 * (A * C) ∧ 0 < s1 ∧ 0 < s2 ∧
      s1 ^ 2 = A ^ 2 + B ^ 2 ∧ s2 ^ 2 = C ^ 2 + B ^ 2 ∧ 0 < coeff α * s1 - A ∧
      (coeff α * s1 - A) * (coeff α * s2 + C) = B ^ 2 := by
  have hs0 : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have ho : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hsc := Real.sin_sq_add_cos_sq α
  have hs1 : Real.sin α < 1 := by nlinarith
  have hCs := coeff_sq hs0 hs1
  have hcp := coeff_pos hs0 hs1
  have htan := Real.tan_eq_sin_div_cos α
  have hr0 : 0 ≤ Real.sqrt (4 + Real.sin α ^ 2) := Real.sqrt_nonneg _
  have hr : Real.sqrt (4 + Real.sin α ^ 2) ^ 2 = 4 + Real.sin α ^ 2 := Real.sq_sqrt (by positivity)
  set c := coeff α
  set s := Real.sin α
  set o := Real.cos α
  set r := Real.sqrt (4 + s ^ 2)
  obtain ⟨g, hg⟩ : ∃ g, g = (2 + s ^ 2 + s * r) / 2 := ⟨_, rfl⟩
  have hg1 : 1 < g := by rw [hg]; nlinarith [mul_nonneg hs0.le hr0, pow_pos hs0 2]
  have hgs : s ^ 2 * g = (g - 1) ^ 2 := by rw [hg]; linear_combination (-(s ^ 2) / 4) * hr
  have hs2 : s ^ 2 < 1 := by nlinarith
  have hg3 : g < 3 := by nlinarith
  have hgo : o ^ 2 * g = 3 * g - 1 - g ^ 2 := by linear_combination g * hsc - hgs
  have hz : Real.sqrt (2 * g - 1) ^ 2 = 2 * g - 1 := Real.sq_sqrt (by linarith)
  have ha : Real.sqrt (3 * g - 1) ^ 2 = 3 * g - 1 := Real.sq_sqrt (by linarith)
  have hb : Real.sqrt (3 - g) ^ 2 = 3 - g := Real.sq_sqrt (by linarith)
  have hh : Real.sqrt (g - 1) ^ 2 = g - 1 := Real.sq_sqrt (by linarith)
  have hz0 : 0 < Real.sqrt (2 * g - 1) := Real.sqrt_pos.mpr (by linarith)
  have hb0 : 0 < Real.sqrt (3 - g) := Real.sqrt_pos.mpr (by linarith)
  have hab : Real.sqrt (3 - g) < Real.sqrt (3 * g - 1) := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  set z := Real.sqrt (2 * g - 1)
  set a := Real.sqrt (3 * g - 1)
  set b := Real.sqrt (3 - g)
  set h := Real.sqrt (g - 1)
  have hcz : c * z = g := by
    have e : (c * z) ^ 2 = g ^ 2 := by
      rw [mul_pow, hCs, hz]
      have hw : 2 - s ^ 2 + s * r = 2 * (g - s ^ 2) := by rw [hg]; ring
      have hw0 : 0 < g - s ^ 2 := by linarith
      rw [hw]
      field_simp
      nlinarith [hgs]
    have := (sq_eq_sq₀ (by positivity) (by linarith)).mp e
    exact this
  have hAC : (z ^ 2 * b + a) / 2 * ((z ^ 2 * b - a) / 2) = (g - 1) * (3 * g - 1 - g ^ 2) := by
    rw [hz]; linear_combination ((2 * g - 1) ^ 2 / 4) * hb - (1 / 4) * ha
  have hgp : 0 < 3 * g - 1 - g ^ 2 := by rw [← hgo]; positivity
  have hA0 : 0 < (z ^ 2 * b + a) / 2 := by positivity
  have hB2 : ((g - 1) * h) ^ 2 = (g - 1) ^ 3 := by rw [mul_pow, hh]; ring
  have e1 : c * (z * (a + b) / 2) - (z ^ 2 * b + a) / 2 = (g - 1) * (a - b) / 2 := by
    rw [hz]; linear_combination ((a + b) / 2) * hcz
  have e2 : c * (z * (a - b) / 2) + (z ^ 2 * b - a) / 2 = (g - 1) * (a + b) / 2 := by
    rw [hz]; linear_combination ((a - b) / 2) * hcz
  refine ⟨(z ^ 2 * b + a) / 2, (g - 1) * h, (z ^ 2 * b - a) / 2, z * (a + b) / 2, z * (a - b) / 2,
    hA0, ?_, ?_, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · refine (mul_pos_iff_of_pos_left hA0).mp ?_
    rw [hAC]; exact mul_pos (by linarith) hgp
  · rw [hAC, hB2, htan, div_pow]
    have ho2 : o ^ 2 ≠ 0 := by positivity
    have hg0 : g ≠ 0 := by linarith
    have h2 : o ^ 2 * g * (g - 1) ^ 2 = s ^ 2 * g * (3 * g - 1 - g ^ 2) := by rw [hgo, hgs]; ring
    have h3 : o ^ 2 * (g - 1) ^ 2 = s ^ 2 * (3 * g - 1 - g ^ 2) := by
      apply mul_right_cancel₀ hg0; linarith
    rw [div_mul_eq_mul_div, eq_div_iff ho2]
    linear_combination (g - 1) * h3
  · have : 0 < a - b := by linarith
    positivity
  · rw [hB2, div_pow, mul_pow, hz]
    linear_combination ((2 * g - 1) / 4 - 1 / 4) * ha + ((2 * g - 1) / 4 - (2 * g - 1) ^ 2 / 4) * hb
  · rw [hB2, div_pow, mul_pow, hz]
    linear_combination ((2 * g - 1) / 4 - 1 / 4) * ha + ((2 * g - 1) / 4 - (2 * g - 1) ^ 2 / 4) * hb
  · rw [e1]
    have : 0 < a - b := by linarith
    have : 0 < g - 1 := by linarith
    positivity
  · rw [e1, e2, hB2]; linear_combination ((g - 1) ^ 2 / 4) * ha - ((g - 1) ^ 2 / 4) * hb

/-! ### Main results -/

/-- The coefficient lies strictly below `√(1 + sin² α)`, `√2` and `sec α`. -/
theorem coeff_lt {α : ℝ} (h0 : 0 < α) (h1 : α < Real.pi / 2) :
    1 < coeff α ∧ coeff α < Real.sqrt (1 + Real.sin α ^ 2) ∧ coeff α < min (Real.sqrt 2) (1 / Real.cos α) := by
  have hs0 : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have ho : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hsc := Real.sin_sq_add_cos_sq α
  have hs1 : Real.sin α < 1 := by nlinarith
  have hs2 : Real.sin α ^ 2 < 1 := by nlinarith
  have hC := coeff_sq hs0 hs1
  have hcp := coeff_pos hs0 hs1
  obtain ⟨f1, -⟩ := coeff_facts hs0 hs1
  have hr : Real.sin α < Real.sqrt (4 + Real.sin α ^ 2) := Real.lt_sqrt_of_sq_lt (by linarith)
  have hlt : coeff α ^ 2 < 1 + Real.sin α ^ 2 := by
    rw [hC]
    have hw : 2 < 2 - Real.sin α ^ 2 + Real.sin α * Real.sqrt (4 + Real.sin α ^ 2) := by nlinarith
    have : 2 * Real.sin α ^ 2 / (2 - Real.sin α ^ 2 + Real.sin α * Real.sqrt (4 + Real.sin α ^ 2))
        < Real.sin α ^ 2 := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith [pow_pos hs0 2]
    linarith
  refine ⟨by nlinarith, Real.lt_sqrt_of_sq_lt hlt, lt_min (Real.lt_sqrt_of_sq_lt (by linarith)) ?_⟩
  rw [lt_div_iff₀ ho]
  have : (coeff α * Real.cos α) ^ 2 < 1 := by
    rw [mul_pow, show Real.cos α ^ 2 = 1 - Real.sin α ^ 2 by linarith]
    nlinarith [pow_pos hs0 2, pow_pos hs0 4]
  nlinarith [mul_pos hcp ho]

/-- The closed form `g / √(2g - 1)`, where `g > 1` and `g + 1/g = 2 + sin² α`. -/
theorem coeff_closed_form {α : ℝ} (h0 : 0 < α) (h1 : α < Real.pi / 2) :
    ∃ g : ℝ, 1 < g ∧ g + 1 / g = 2 + Real.sin α ^ 2 ∧ coeff α = g / Real.sqrt (2 * g - 1) := by
  have hs0 : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have ho : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hs1 : Real.sin α < 1 := by nlinarith [Real.sin_sq_add_cos_sq α]
  have hr0 : 0 ≤ Real.sqrt (4 + Real.sin α ^ 2) := Real.sqrt_nonneg _
  have hr : Real.sqrt (4 + Real.sin α ^ 2) ^ 2 = 4 + Real.sin α ^ 2 := Real.sq_sqrt (by positivity)
  have hCs := coeff_sq hs0 hs1
  have hcp := coeff_pos hs0 hs1
  set s := Real.sin α
  set r := Real.sqrt (4 + s ^ 2)
  obtain ⟨g, hg⟩ : ∃ g, g = (2 + s ^ 2 + s * r) / 2 := ⟨_, rfl⟩
  have hg1 : 1 < g := by rw [hg]; nlinarith [mul_nonneg hs0.le hr0, pow_pos hs0 2]
  have hgs : s ^ 2 * g = (g - 1) ^ 2 := by rw [hg]; linear_combination (-(s ^ 2) / 4) * hr
  have hs2 : s ^ 2 < 1 := by nlinarith
  have hz : Real.sqrt (2 * g - 1) ^ 2 = 2 * g - 1 := Real.sq_sqrt (by linarith)
  have hz0 : 0 < Real.sqrt (2 * g - 1) := Real.sqrt_pos.mpr (by linarith)
  refine ⟨g, hg1, ?_, ?_⟩
  · have : g ≠ 0 := by linarith
    field_simp
    linarith
  · rw [eq_div_iff hz0.ne']
    refine (sq_eq_sq₀ (by positivity) (by linarith)).mp ?_
    rw [mul_pow, hCs, hz]
    have hw : 2 - s ^ 2 + s * r = 2 * (g - s ^ 2) := by rw [hg]; ring
    have hw0 : 0 < g - s ^ 2 := by linarith
    rw [hw]
    field_simp
    nlinarith [hgs]

/-- The coefficient is below the value `d₂(α) = (2 / (1 + cos⁴ α))^{1/2}` proposed earlier. -/
theorem below_earlier_value {α : ℝ} (h0 : 0 < α) (h1 : α < Real.pi / 2) :
    coeff α < Real.sqrt (2 / (1 + Real.cos α ^ 4)) := by
  refine (coeff_lt h0 h1).2.1.trans (Real.sqrt_lt_sqrt (by positivity) ?_)
  have hs0 : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have ho : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hsc := Real.sin_sq_add_cos_sq α
  rw [lt_div_iff₀ (by positivity)]
  have e : Real.sin α ^ 2 = 1 - Real.cos α ^ 2 := by linarith
  have e2 : 2 - (1 + Real.sin α ^ 2) * (1 + Real.cos α ^ 4) = (Real.sin α ^ 2) ^ 2 * Real.cos α ^ 2 := by
    rw [e]; ring
  have : 0 < (Real.sin α ^ 2) ^ 2 * Real.cos α ^ 2 := by positivity
  linarith

/-- **Sharp coefficient, `p = 2`.** For `0 < α < π/2`:
(1) `coeff α • |T|₂` is admissible for every sectorial matrix `T` of angle `α`, of every size;
(2) some `2 × 2` sectorial matrix of angle `α` admits no smaller coefficient. -/
theorem sharp_coefficient {α : ℝ} (h0 : 0 < α) (h1 : α < Real.pi / 2) :
    (∀ (m : ℕ) (T S : Matrix (Fin m) (Fin m) ℂ), Sectorial α T → S.PosSemidef →
      S * S = (1 / 2 : ℂ) • (Tᴴ * T + T * Tᴴ) → Admissible ((coeff α : ℂ) • S) T) ∧
    ∃ T S : Matrix (Fin 2) (Fin 2) ℂ, Sectorial α T ∧ S.PosSemidef ∧
      S * S = (1 / 2 : ℂ) • (Tᴴ * T + T * Tᴴ) ∧
      ∀ γ : ℝ, Admissible ((γ : ℂ) • S) T → coeff α ≤ γ := by
  refine ⟨fun m T S hT hS hS2 => upper h0 h1 hT hS hS2 hS (by rw [sub_self]; exact PosSemidef.zero), ?_⟩
  obtain ⟨A, B, C, s1, s2, hA, hC, hB, hs1, hs2, e1, e2, hk, hw⟩ := witness h0 h1
  exact ⟨T0 A B C, S0 s1 s2, T0_sectorial (Real.tan_pos_of_pos_of_lt_pi_div_two h0 h1) hA hC hB,
    S0_psd hs1.le hs2.le, S0_sq e1 e2, fun γ hγ => T0_lower hs1 hs2 hk hw hγ⟩

/-- The least coefficient valid for all sizes together. -/
theorem least_coefficient {α : ℝ} (h0 : 0 < α) (h1 : α < Real.pi / 2) :
    IsLeast {γ : ℝ | ∀ (m : ℕ) (T S : Matrix (Fin m) (Fin m) ℂ), Sectorial α T → S.PosSemidef →
      S * S = (1 / 2 : ℂ) • (Tᴴ * T + T * Tᴴ) → Admissible ((γ : ℂ) • S) T}
      (Real.sqrt (1 + 2 * Real.sin α ^ 2 /
        (2 - Real.sin α ^ 2 + Real.sin α * Real.sqrt (4 + Real.sin α ^ 2)))) := by
  obtain ⟨a, ⟨T, S, hT, hS, hS2, b⟩⟩ := sharp_coefficient h0 h1
  exact ⟨a, fun γ hγ => b γ (hγ 2 T S hT hS hS2)⟩

end OAMD.SectorialQuadratic
