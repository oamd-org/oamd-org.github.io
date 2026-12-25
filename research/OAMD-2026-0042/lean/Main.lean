import Mathlib.LinearAlgebra.Matrix.PosDef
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

open Matrix ComplexConjugate
open scoped ComplexOrder

namespace OAMD.SectorialModulus

variable {n : Type*} [Fintype n]

/-- `P` is the modulus `|T|`: the positive semidefinite square root of `Tᴴ T`. -/
def IsModulus (P T : Matrix n n ℂ) : Prop := P.PosSemidef ∧ P * P = Tᴴ * T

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

/-! ### Two order facts proved through a negative eigenvector -/

/-- If `P ≥ 0`, `W` is Hermitian and `P² = W²`, then `P + W ≥ 0`. -/
lemma add_psd_of_sq {P W : Matrix n n ℂ} (hP : P.PosSemidef) (hW : W.IsHermitian)
    (hs : P * P = W * W) : (P + W).PosSemidef := by
  have hM : (P + W).IsHermitian := hP.1.add hW
  by_contra hn
  obtain ⟨x, l, hl, hx, he⟩ := exists_neg_eigen hM hn
  have h1 : (P + W) * (P + W) = P * (P + W) + (P + W) * P := by
    have : (P + W) * (P + W) = P * P + P * W + W * P + W * W := by noncomm_ring
    rw [this, ← hs]; noncomm_ring
  have h2 : q ((P + W) * (P + W)) x x = q (P * (P + W)) x x + q ((P + W) * P) x x := by
    rw [← q_add_mat, ← h1]
  have h3 : star (P *ᵥ x) ⬝ᵥ x = q P x x := by
    rw [star_mulVec, hP.1.eq, ← dotProduct_mulVec]; rfl
  have h4 : star x ⬝ᵥ (P *ᵥ x) = q P x x := rfl
  rw [q_mul _ _ hM, q_mul _ _ hP.1, q_mul _ _ hM, he, star_smul, smul_dotProduct, dotProduct_smul,
    dotProduct_smul, smul_dotProduct, h3, h4, self_dot, Complex.star_def, Complex.conj_ofReal] at h2
  simp only [smul_eq_mul] at h2
  have h5 := congrArg Complex.re h2
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re] at h5
  have hN := self_pos hx
  have hp := re_nonneg hP x
  have h6 : l * (l * ∑ i, ‖x i‖ ^ 2) > 0 := mul_pos_of_neg_of_neg hl (mul_neg_of_neg_of_pos hl hN)
  have h7 : l * (q P x x).re ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hl.le hp
  linarith

/-- The square root is monotone: `G, S ≥ 0` and `S² ≤ G²` give `S ≤ G`. -/
lemma sub_psd_of_sq {G S : Matrix n n ℂ} (hG : G.PosSemidef) (hS : S.PosSemidef)
    (h : (G * G - S * S).PosSemidef) : (G - S).PosSemidef := by
  have hM : (G - S).IsHermitian := hG.1.sub hS.1
  by_contra hn
  obtain ⟨x, l, hl, hx, he⟩ := exists_neg_eigen hM hn
  have h1 : G * G - S * S = G * (G - S) + (G - S) * S := by noncomm_ring
  have h2 := re_nonneg h x
  have h3 : star (G *ᵥ x) ⬝ᵥ x = q G x x := by
    rw [star_mulVec, hG.1.eq, ← dotProduct_mulVec]; rfl
  have h4 : star x ⬝ᵥ (S *ᵥ x) = q S x x := rfl
  rw [h1, q_add_mat, q_mul _ _ hG.1, q_mul _ _ hM, he, star_smul, dotProduct_smul,
    smul_dotProduct, h3, h4, Complex.star_def, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul,
    Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h2
  have hg := re_nonneg hG x
  have hs := re_nonneg hS x
  have h5 : (q (G - S) x x).re = l * ∑ i, ‖x i‖ ^ 2 := by
    unfold q
    rw [he, dotProduct_smul, self_dot, smul_eq_mul, Complex.re_ofReal_mul, Complex.ofReal_re]
  rw [q_sub_mat, Complex.sub_re] at h5
  have hN := self_pos hx
  have h6 : l * ∑ i, ‖x i‖ ^ 2 < 0 := mul_neg_of_neg_of_pos hl hN
  have h7 : 0 ≤ l * ((q G x x).re + (q S x x).re) := by linarith
  have h8 : (q G x x).re + (q S x x).re ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have := mul_neg_of_neg_of_pos hl hcon
    linarith
  linarith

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

/-- `[[|T*|, T], [T*, |T|]] ≥ 0`, as an inequality between forms. -/
lemma modulus_block {T H K : Matrix n n ℂ} (hH : IsModulus H T) (hK : IsModulus K Tᴴ)
    (u v : n → ℂ) : 0 ≤ (q K u u).re + (q H v v).re + 2 * (q T u v).re := by
  have z : ∀ a b : n → ℂ, q (0 : Matrix n n ℂ) a b = 0 := fun a b => by simp [q]
  have hP : (fromBlocks K 0 0 H).PosSemidef := by
    refine posSemidef_of_re (IsHermitian.fromBlocks hK.1.1 (by simp) hH.1.1) fun x => ?_
    obtain ⟨u, v, rfl⟩ := exists_elim x
    have a := re_nonneg hK.1 u
    have b := re_nonneg hH.1 v
    rw [q_block, z, z]
    simp only [add_zero, Complex.add_re]
    linarith
  have hW : (fromBlocks 0 T Tᴴ 0).IsHermitian :=
    IsHermitian.fromBlocks isHermitian_zero rfl isHermitian_zero
  have hs : fromBlocks K 0 0 H * fromBlocks K 0 0 H =
      fromBlocks 0 T Tᴴ 0 * fromBlocks 0 T Tᴴ 0 := by
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp [hH.2, hK.2]
  have := re_nonneg (add_psd_of_sq hP hW hs) (Sum.elim u v)
  rw [fromBlocks_add, add_zero, zero_add, zero_add, add_zero, q_block, q_conjTranspose] at this
  simp only [Complex.add_re, Complex.conj_re] at this
  linarith

/-- The previous lemma at `u = a g`, `v = b e + d f` with real scalars. -/
lemma modulus_block_real {T H K : Matrix n n ℂ} (hH : IsModulus H T) (hK : IsModulus K Tᴴ)
    (a b d : ℝ) (g e f : n → ℂ) :
    0 ≤ a ^ 2 * (q K g g).re + b ^ 2 * (q H e e).re + d ^ 2 * (q H f f).re
      + b * d * ((q H e f).re + (q H f e).re)
      + 2 * a * (b * (q T g e).re + d * (q T g f).re) := by
  have h := modulus_block hH hK ((a : ℂ) • g) ((b : ℂ) • e + (d : ℂ) • f)
  simp only [q_add_left, q_add_right, q_smul_left, q_smul_right, Complex.conj_ofReal,
    Complex.add_re, Complex.re_ofReal_mul] at h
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

lemma sector_cross {α : ℝ} {T : Matrix n n ℂ} (hT : Sectorial α T) (e f : n → ℂ) (p r : ℝ) :
    p * r * ((q T e f).re - (q T f e).re) ≤
      Real.tan α * (p ^ 2 * (q T e e).re + r ^ 2 * (q T f f).re) := by
  have ex : ∀ w : ℝ, q T ((p : ℂ) • e + ((w : ℂ) * Complex.I) • f)
      ((p : ℂ) • e + ((w : ℂ) * Complex.I) • f) =
      (p : ℂ) * ((p : ℂ) * q T e e) + (p : ℂ) * ((w : ℂ) * (Complex.I * (q T e f - q T f e)))
        + (w : ℂ) * ((w : ℂ) * q T f f) := by
    intro w
    simp only [q_add_left, q_add_right, q_smul_left, q_smul_right, Complex.conj_ofReal, map_mul,
      Complex.conj_I]
    linear_combination (-(w : ℂ) * w * q T f f) * Complex.I_mul_I
  have h1 := sector_all hT ((p : ℂ) • e + ((r : ℂ) * Complex.I) • f)
  have h2 := sector_all hT ((p : ℂ) • e + (((-r : ℝ) : ℂ) * Complex.I) • f)
  rw [ex] at h1 h2
  simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.I_mul_re, Complex.I_mul_im, Complex.sub_re, Complex.sub_im] at h1 h2
  have h3 := (abs_le.mp h1).2
  have h4 := (abs_le.mp h2).1
  nlinarith [h3, h4]

/-! ### The upper bound -/

lemma parallelogram (A : Matrix n n ℂ) (u v : n → ℂ) :
    (q A (u + v) (u + v)).re + (q A (u - v) (u - v)).re = 2 * ((q A u u).re + (q A v v).re) := by
  simp only [q_add_left, q_add_right, q_sub_left, q_sub_right, Complex.add_re, Complex.sub_re]
  ring

lemma cross_expand (A : Matrix n n ℂ) (u v : n → ℂ) :
    (q A (u + v) (u + v)).re - (q A (u + v) (u - v)).re + (q A (u - v) (u + v)).re
      - (q A (u - v) (u - v)).re = 4 * (q A u v).re := by
  simp only [q_add_left, q_add_right, q_sub_left, q_sub_right, Complex.add_re, Complex.sub_re]
  ring

/-- The sharp coefficient `√(1 + sin² α)`. -/
noncomputable def coeff (α : ℝ) : ℝ := Real.sqrt (1 + Real.sin α ^ 2)

lemma coeff_sq (α : ℝ) : coeff α ^ 2 = 1 + Real.sin α ^ 2 := Real.sq_sqrt (by positivity)
lemma coeff_pos (α : ℝ) : 0 < coeff α := Real.sqrt_pos.mpr (by positivity)

/-- Core inequality in the rotated coordinates `e = u + v`, `f = u - v`. -/
lemma core {α : ℝ} (h0 : 0 < α) (h1 : α < Real.pi / 2) {T H K : Matrix n n ℂ}
    (hT : Sectorial α T) (hH : IsModulus H T) (hK : IsModulus K Tᴴ) (e f : n → ℂ) :
    0 ≤ coeff α * ((q K e e).re + (q K f f).re + (q H e e).re + (q H f f).re)
      + 2 * ((q T e e).re - (q T e f).re + (q T f e).re - (q T f f).re) := by
  have hs : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hsc := Real.sin_sq_add_cos_sq α
  have htan := Real.tan_eq_sin_div_cos α
  have hC := coeff_sq α
  have hCp := coeff_pos α
  set s := Real.sin α
  set o := Real.cos α
  set c := coeff α
  obtain ⟨y, hy0, hy⟩ : ∃ y : ℝ, 1 ≤ y ∧ y ^ 2 = 1 + s ^ 2 * o ^ 2 :=
    ⟨Real.sqrt (1 + s ^ 2 * o ^ 2), by
      rw [Real.one_le_sqrt]; nlinarith [sq_nonneg (s * o)], Real.sq_sqrt (by positivity)⟩
  have hp : Real.sqrt (1 + y) ^ 2 = 1 + y := Real.sq_sqrt (by linarith)
  have hr : Real.sqrt (y - 1) ^ 2 = y - 1 := Real.sq_sqrt (by linarith)
  have hpr : Real.sqrt (1 + y) * Real.sqrt (y - 1) = s * o := by
    rw [← Real.sqrt_mul (by linarith), show (1 + y) * (y - 1) = (s * o) ^ 2 by nlinarith,
      Real.sqrt_sq (by positivity)]
  have hx := sector_cross hT e f (Real.sqrt (1 + y)) (Real.sqrt (y - 1))
  rw [hp, hr, hpr, htan] at hx
  have m1 := modulus_block_real hH hK c (-y) (-s ^ 2) e e f
  have m2 := modulus_block_real hH hK c (s ^ 2) (-y) f e f
  set A := (q T e e).re
  set B := (q T f f).re
  set D1 := (q T e f).re
  set D2 := (q T f e).re
  have hx2 : o ^ 2 * (D1 - D2) ≤ (1 + y) * A + (y - 1) * B := by
    calc o ^ 2 * (D1 - D2) = o / s * (s * o * (D1 - D2)) := by field_simp
      _ ≤ o / s * (s / o * ((1 + y) * A + (y - 1) * B)) :=
        mul_le_mul_of_nonneg_left hx (div_pos hc hs).le
      _ = (1 + y) * A + (y - 1) * B := by field_simp
  have hys : y ^ 2 + (s ^ 2) ^ 2 = c ^ 2 := by
    rw [hy, hC]; linear_combination (s ^ 2) * hsc
  have m3 : 0 ≤ c * (c * ((q K e e).re + (q K f f).re + (q H e e).re + (q H f f).re)
      - 2 * (y * A + y * B + s ^ 2 * (D1 - D2))) := by
    have : c * (c * ((q K e e).re + (q K f f).re + (q H e e).re + (q H f f).re)
      - 2 * (y * A + y * B + s ^ 2 * (D1 - D2))) =
      c ^ 2 * ((q K e e).re + (q K f f).re) + (y ^ 2 + (s ^ 2) ^ 2) * ((q H e e).re + (q H f f).re)
      - 2 * c * (y * A + y * B + s ^ 2 * (D1 - D2)) := by rw [hys]; ring
    rw [this]
    linarith [m1, m2]
  have m4 := nonneg_of_mul_nonneg_right m3 hCp
  have ho : o ^ 2 = 1 - s ^ 2 := by linarith
  rw [ho] at hx2
  linarith

/-- **Upper bound.** If `T` is sectorial with angle `α` and `P ≥ (|T| + |T*|)/2`, then
`√(1 + sin² α) P` is admissible for `T`. -/
theorem upper {α : ℝ} (h0 : 0 < α) (h1 : α < Real.pi / 2) {T H K P : Matrix n n ℂ}
    (hT : Sectorial α T) (hH : IsModulus H T) (hK : IsModulus K Tᴴ) (hP : P.PosSemidef)
    (hle : (P - (1 / 2 : ℂ) • (H + K)).PosSemidef) :
    Admissible ((coeff α : ℂ) • P) T := by
  have hc := coeff_pos α
  have hcP : ((coeff α : ℂ) • P).PosSemidef := hP.smul (by exact_mod_cast hc.le)
  refine ⟨hcP, block_psd hcP fun u v => ?_⟩
  have h := core h0 h1 hT hH hK (u + v) (u - v)
  have e1 := parallelogram K u v
  have e2 := parallelogram H u v
  have e3 := cross_expand T u v
  have low : ∀ x : n → ℂ, ((q H x x).re + (q K x x).re) / 2 ≤ (q P x x).re := by
    intro x
    have := re_nonneg hle x
    rw [q_sub_mat, q_smul_mat, q_add_mat, Complex.sub_re,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
      Complex.add_re] at this
    linarith
  rw [q_smul_mat, q_smul_mat, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have k1 := mul_le_mul_of_nonneg_left (low u) hc.le
  have k2 := mul_le_mul_of_nonneg_left (low v) hc.le
  have k3 : coeff α * ((q K (u + v) (u + v)).re + (q K (u - v) (u - v)).re
      + (q H (u + v) (u + v)).re + (q H (u - v) (u - v)).re) =
      coeff α * (2 * ((q K u u).re + (q K v v).re) + 2 * ((q H u u).re + (q H v v).re)) := by
    rw [← e1, ← e2]; ring
  rw [k3] at h
  linarith

/-! ### The extremal `2 × 2` matrix -/

/-- `T`, with `|T|` and `|T*|`; here `Y² + W² = 1`. -/
def T0 (c Y W : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![⟨c * Y, c * W⟩, 1; 1, ⟨c * Y, -(c * W)⟩]
def H0 (c Y W : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(c : ℂ), ⟨Y, -W⟩; ⟨Y, W⟩, (c : ℂ)]

lemma H0_psd {c Y W : ℝ} (hc : 1 ≤ c) (h : Y ^ 2 + W ^ 2 = 1) : (H0 c Y W).PosSemidef := by
  refine posSemidef_of_re ?_ fun x => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [H0, Complex.ext_iff]
  · have e : (q (H0 c Y W) x x).re = (c - 1) * ((x 0).re ^ 2 + (x 0).im ^ 2 + (x 1).re ^ 2
        + (x 1).im ^ 2) + ((x 0).re + Y * (x 1).re + W * (x 1).im) ^ 2
        + ((x 0).im + Y * (x 1).im - W * (x 1).re) ^ 2 := by
      simp [q, H0, dotProduct, mulVec, Fin.sum_univ_two]
      linear_combination (-(x 1).re ^ 2 - (x 1).im ^ 2) * h
    rw [e]
    have : 0 ≤ c - 1 := by linarith
    positivity

lemma H0_modulus {c Y W : ℝ} (hc : 1 ≤ c) (h : Y ^ 2 + W ^ 2 = 1) :
    IsModulus (H0 c Y W) (T0 c Y W) := by
  refine ⟨H0_psd hc h, ?_⟩
  have h' : c ^ 2 * Y ^ 2 + c ^ 2 * W ^ 2 = c ^ 2 := by rw [← mul_add, h, mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H0, T0, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;>
    constructor <;> nlinarith [h, h']

lemma T0_star (c Y W : ℝ) : (T0 c Y W)ᴴ = T0 c Y (-W) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T0, Complex.ext_iff]

lemma K0_modulus {c Y W : ℝ} (hc : 1 ≤ c) (h : Y ^ 2 + W ^ 2 = 1) :
    IsModulus (H0 c Y (-W)) (T0 c Y W)ᴴ := by
  rw [T0_star]
  exact H0_modulus hc (by rw [neg_sq, h])

/-- `T0` is sectorial with `tan α = s / o` when `c W = s²` and `(c Y)² = 1 + (s o)²`. -/
lemma T0_sectorial {α c Y W : ℝ} (hs : 0 < Real.sin α) (ho : 0 < Real.cos α)
    (hW : c * W = Real.sin α ^ 2) (hY : (c * Y) ^ 2 = 1 + (Real.sin α * Real.cos α) ^ 2)
    (hYp : 0 < c * Y) : Sectorial α (T0 c Y W) := by
  intro x hx
  have htan := Real.tan_eq_sin_div_cos α
  set s := Real.sin α
  set o := Real.cos α
  set y := c * Y with hy
  have hm : 0 < s * o := mul_pos hs ho
  set m := s * o with hmdef
  have hym : m < y := by nlinarith
  have hy1 : 1 < y := by nlinarith
  set a := (x 0).re
  set a' := (x 0).im
  set b := (x 1).re
  set b' := (x 1).im
  have hN : a ^ 2 + a' ^ 2 + (b ^ 2 + b' ^ 2) = 1 := by
    have := congrArg Complex.re hx
    simp [dotProduct, Fin.sum_univ_two] at this
    linarith
  have hre : (star x ⬝ᵥ (T0 c Y W *ᵥ x)).re =
      y * (a ^ 2 + a' ^ 2 + (b ^ 2 + b' ^ 2)) + 2 * (a * b + a' * b') := by
    simp [T0, dotProduct, mulVec, Fin.sum_univ_two]
    ring
  have him : (star x ⬝ᵥ (T0 c Y W *ᵥ x)).im = s ^ 2 * (a ^ 2 + a' ^ 2 - (b ^ 2 + b' ^ 2)) := by
    rw [← hW]
    simp [T0, dotProduct, mulVec, Fin.sum_univ_two]
    ring
  rw [hre, him, htan]
  have hR : 0 < y * (a ^ 2 + a' ^ 2 + (b ^ 2 + b' ^ 2)) + 2 * (a * b + a' * b') := by
    nlinarith [sq_nonneg (a + b), sq_nonneg (a' + b')]
  refine ⟨hR, ?_⟩
  have k1 : 0 ≤ (y - m) * (y * (a ^ 2 + a' ^ 2 + (b ^ 2 + b' ^ 2)) + 2 * (a * b + a' * b')
      - m * (a ^ 2 + a' ^ 2 - (b ^ 2 + b' ^ 2))) := by
    have : (y - m) * (y * (a ^ 2 + a' ^ 2 + (b ^ 2 + b' ^ 2)) + 2 * (a * b + a' * b')
      - m * (a ^ 2 + a' ^ 2 - (b ^ 2 + b' ^ 2))) =
      ((y - m) * a + b) ^ 2 + ((y - m) * a' + b') ^ 2 := by
      linear_combination (b ^ 2 + b' ^ 2) * hY
    rw [this]; positivity
  have k2 : 0 ≤ (y - m) * (y * (a ^ 2 + a' ^ 2 + (b ^ 2 + b' ^ 2)) + 2 * (a * b + a' * b')
      + m * (a ^ 2 + a' ^ 2 - (b ^ 2 + b' ^ 2))) := by
    have : (y - m) * (y * (a ^ 2 + a' ^ 2 + (b ^ 2 + b' ^ 2)) + 2 * (a * b + a' * b')
      + m * (a ^ 2 + a' ^ 2 - (b ^ 2 + b' ^ 2))) =
      ((y - m) * b + a) ^ 2 + ((y - m) * b' + a') ^ 2 := by
      linear_combination (a ^ 2 + a' ^ 2) * hY
    rw [this]; positivity
  have l1 := nonneg_of_mul_nonneg_right k1 (sub_pos.mpr hym)
  have l2 := nonneg_of_mul_nonneg_right k2 (sub_pos.mpr hym)
  set R := y * (a ^ 2 + a' ^ 2 + (b ^ 2 + b' ^ 2)) + 2 * (a * b + a' * b')
  set d := a ^ 2 + a' ^ 2 - (b ^ 2 + b' ^ 2)
  have hso : 0 < s / o := div_pos hs ho
  have e1 : s ^ 2 * d = s / o * (m * d) := by rw [hmdef]; field_simp
  rw [e1, abs_mul, abs_of_pos hso]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) hso.le

lemma T0_lower {c Y W γ : ℝ} (hc : 0 < c) (hW : 1 + c * W = c ^ 2)
    (h : Admissible (((γ / 2 : ℝ) : ℂ) • (H0 c Y W + H0 c Y (-W))) (T0 c Y W)) : c ≤ γ := by
  have := block_form h.2 ![⟨1, -1⟩, ⟨-1, -1⟩] ![⟨1, 1⟩, ⟨-1, 1⟩]
  simp [q, T0, H0, dotProduct, mulVec, Fin.sum_univ_two] at this
  have h2 : 0 ≤ c * (γ - c) := by nlinarith
  have := nonneg_of_mul_nonneg_right h2 hc
  linarith

/-! ### Main results -/

/-- **Sharp coefficient.** For `0 < α < π/2` and `c = √(1 + sin² α)`:
(1) `c (|T| + |T*|)/2` is admissible for every matrix `T` of every size with sectorial angle `α`;
(2) some `2 × 2` matrix with sectorial angle `α` admits no smaller coefficient;
(3) `c` is strictly below `min (2, sec α)` and strictly below `min (√2, sec α)`. -/
theorem sharp_coefficient {α : ℝ} (h0 : 0 < α) (h1 : α < Real.pi / 2) :
    (∀ (m : ℕ) (T H K : Matrix (Fin m) (Fin m) ℂ), Sectorial α T → IsModulus H T →
      IsModulus K Tᴴ → Admissible (((coeff α / 2 : ℝ) : ℂ) • (H + K)) T) ∧
    (∃ T H K : Matrix (Fin 2) (Fin 2) ℂ, Sectorial α T ∧ IsModulus H T ∧ IsModulus K Tᴴ ∧
      ∀ γ : ℝ, Admissible (((γ / 2 : ℝ) : ℂ) • (H + K)) T → coeff α ≤ γ) ∧
    coeff α < min 2 (1 / Real.cos α) ∧ coeff α < min (Real.sqrt 2) (1 / Real.cos α) := by
  have hs : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have ho : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hsc := Real.sin_sq_add_cos_sq α
  have hC := coeff_sq α
  have hCp := coeff_pos α
  have hC1 : 1 ≤ coeff α := by nlinarith [sq_nonneg (Real.sin α)]
  have hs1 : Real.sin α ^ 2 < 1 := by nlinarith
  have hlt : coeff α < 1 / Real.cos α := by
    rw [lt_div_iff₀ ho]
    have : (coeff α * Real.cos α) ^ 2 < 1 := by
      rw [mul_pow, hC]
      have : Real.cos α ^ 2 = 1 - Real.sin α ^ 2 := by linarith
      rw [this]
      nlinarith [pow_pos hs 4, pow_pos hs 2]
    nlinarith [mul_pos hCp ho]
  have hlt2 : coeff α < Real.sqrt 2 := Real.sqrt_lt_sqrt (by positivity) (by linarith)
  refine ⟨fun m T H K hT hH hK => ?_, ?_, lt_min ?_ hlt, lt_min hlt2 hlt⟩
  · have hP : ((1 / 2 : ℂ) • (H + K)).PosSemidef :=
      (hH.1.add hK.1).smul (by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl]
        exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2))
    have := upper h0 h1 hT hH hK hP (by rw [sub_self]; exact PosSemidef.zero)
    rw [smul_smul] at this
    convert this using 2
    push_cast
    ring
  · set c := coeff α
    set s := Real.sin α
    set o := Real.cos α
    obtain ⟨y, hy0, hy⟩ : ∃ y : ℝ, 0 < y ∧ y ^ 2 = 1 + (s * o) ^ 2 :=
      ⟨Real.sqrt (1 + (s * o) ^ 2), Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity)⟩
    have eY : c * (y / c) = y := by field_simp
    have eW : c * (s ^ 2 / c) = s ^ 2 := by field_simp
    have hYW : (y / c) ^ 2 + (s ^ 2 / c) ^ 2 = 1 := by
      have : y ^ 2 + (s ^ 2) ^ 2 = c ^ 2 := by
        rw [hy, hC]; linear_combination (s ^ 2) * hsc
      rw [div_pow, div_pow, ← add_div, this, div_self (by positivity)]
    refine ⟨T0 c (y / c) (s ^ 2 / c), H0 c (y / c) (s ^ 2 / c), H0 c (y / c) (-(s ^ 2 / c)),
      T0_sectorial hs ho eW (by rw [eY, hy]) (by rw [eY]; exact hy0), H0_modulus hC1 hYW,
      K0_modulus hC1 hYW, fun γ hγ => T0_lower hCp (by rw [eW, hC]) hγ⟩
  · nlinarith

/-- For orders `1` and `2` the coefficient is also strictly below the earlier public value
`(2 / (1 + cos^(2p) α))^(1/p)`. -/
theorem below_earlier_value {α : ℝ} (h0 : 0 < α) (h1 : α < Real.pi / 2) :
    coeff α < 2 / (1 + Real.cos α ^ 2) ∧ coeff α < Real.sqrt (2 / (1 + Real.cos α ^ 4)) := by
  have hs : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have ho : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hsc := Real.sin_sq_add_cos_sq α
  have ho2 : Real.cos α ^ 2 = 1 - Real.sin α ^ 2 := by linarith
  have ho4 : Real.cos α ^ 4 = (1 - Real.sin α ^ 2) ^ 2 := by rw [← ho2]; ring
  have hu : 0 < Real.sin α ^ 2 := pow_pos hs 2
  have hu1 : 0 < 1 - Real.sin α ^ 2 := by rw [← ho2]; exact pow_pos ho 2
  unfold coeff
  constructor
  · rw [Real.sqrt_lt' (by positivity), div_pow, lt_div_iff₀ (by positivity), ho2]
    nlinarith [mul_pos (mul_pos hu hu) (by linarith : (0 : ℝ) < 3 - Real.sin α ^ 2)]
  · refine Real.sqrt_lt_sqrt (by positivity) ?_
    rw [lt_div_iff₀ (by positivity), ho4]
    nlinarith [mul_pos (mul_pos hu hu) hu1]

/-- The least coefficient valid for all sizes is exactly `√(1 + sin² α)`. -/
theorem least_coefficient {α : ℝ} (h0 : 0 < α) (h1 : α < Real.pi / 2) :
    IsLeast {γ : ℝ | ∀ (m : ℕ) (T H K : Matrix (Fin m) (Fin m) ℂ), Sectorial α T →
      IsModulus H T → IsModulus K Tᴴ → Admissible (((γ / 2 : ℝ) : ℂ) • (H + K)) T}
      (Real.sqrt (1 + Real.sin α ^ 2)) := by
  obtain ⟨a, ⟨T, H, K, hT, hH, hK, b⟩, -⟩ := sharp_coefficient h0 h1
  exact ⟨a, fun γ hγ => b γ (hγ 2 T H K hT hH hK)⟩

/-- The quadratic symmetric modulus `G = ((|T|² + |T*|²)/2)^{1/2}`: the same coefficient is
admissible, and it is strictly below `min (√2, sec α)`. -/
theorem quadratic_modulus {α : ℝ} (h0 : 0 < α) (h1 : α < Real.pi / 2) {T H K G : Matrix n n ℂ}
    (hT : Sectorial α T) (hH : IsModulus H T) (hK : IsModulus K Tᴴ) (hG : G.PosSemidef)
    (hG2 : G * G = (1 / 2 : ℂ) • (Tᴴ * T + T * Tᴴ)) :
    Admissible ((Real.sqrt (1 + Real.sin α ^ 2) : ℂ) • G) T := by
  have hK2 : K * K = T * Tᴴ := by rw [hK.2, conjTranspose_conjTranspose]
  have hS : ((1 / 2 : ℂ) • (H + K)).PosSemidef :=
    (hH.1.add hK.1).smul (by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl]
      exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2))
  refine upper h0 h1 hT hH hK hG (sub_psd_of_sq hG hS ?_)
  have hD : ((1 / 2 : ℂ) • (H - K))ᴴ = (1 / 2 : ℂ) • (H - K) := by
    rw [conjTranspose_smul, (hH.1.1.sub hK.1.1).eq]
    congr 1
    simp
  have e : G * G - ((1 / 2 : ℂ) • (H + K)) * ((1 / 2 : ℂ) • (H + K)) =
      ((1 / 2 : ℂ) • (H - K))ᴴ * ((1 / 2 : ℂ) • (H - K)) := by
    rw [hD, hG2, ← hH.2, ← hK2]
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub]
    module
  rw [e]
  exact posSemidef_conjTranspose_mul_self _

end OAMD.SectorialModulus
