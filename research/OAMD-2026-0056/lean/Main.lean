import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The sharp constants in the operator Wielandt norm inequality

Let `0 < m ≤ A ≤ M`, let `X, Y` be isometries with `X* Y = 0`, let `Φ` be unital and 2-positive, and put
`Γ = Φ(X*AY) Φ(Y*AY)⁻¹ Φ(Y*AX) Φ(X*AX)⁻¹`. M. Lin (J. Math. Anal. Appl. 402 (2013), Conjecture 3.4) asked whether
`‖Γ‖ ≤ ((M-m)/(M+m))²`. For complex matrices of all finite sizes this file proves:

* `norm_sharp`: the largest value of `‖Γ‖`, for every `m < M`;
* `lin_norm_iff`: the conjectured constant is right exactly when `M + m ≤ (1 + √5) √(mM)`;
* `radius_sharp`: the largest value of `|⟨u, Γ u⟩|` over unit vectors `u`;
* `real_part_bound`: the same number bounds `½(Γ + Γ*)` from above and its negative from below;
* `lin_real_part_iff`: `½(Γ + Γ*) ≤ ((M-m)/(M+m))²` holds for all data exactly when `M + m ≤ 4 √(mM)`;
* `partial_isometries_unbounded`: if `X, Y` may be partial isometries, `‖Γ‖` has no bound in terms of `m, M`;
* `example_integer`: the integer example with `m, M = 3 ∓ 2√2`, its `Γ`, and `Γ (2, -1) = (5/2, 5/4)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

open Matrix
open scoped ComplexOrder

namespace OAMD.Wielandt
noncomputable section

variable {k l : Type*} [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]

/-- expand products of matrices and compare coefficients -/
macro "mx" : tactic => `(tactic| (
  simp only [mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
    smul_sub, smul_add, smul_smul, ← mul_assoc, neg_mul, mul_neg, Matrix.mul_one, Matrix.one_mul]
  try module))

lemma real_smul_psd {n : Type*} [Fintype n] {A : Matrix n n ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • A).PosSemidef := hA.smul (by exact_mod_cast hc)

lemma psd_of_smul {n : Type*} [Fintype n] {A : Matrix n n ℂ} {c : ℝ} (hc : 0 < c)
    (hA : ((c : ℂ) • A).PosSemidef) : A.PosSemidef := by
  have h := real_smul_psd hA (inv_nonneg.2 hc.le)
  rwa [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one, one_smul] at h

/-- `B⁻¹ ≤ (m + M - B)/(mM)` for `m ≤ B ≤ M`. -/
lemma inv_le {n : Type*} [Fintype n] [DecidableEq n] {B : Matrix n n ℂ} {m M : ℝ} (hm : 0 < m) (hmM : m < M)
    (h1 : (B - (m : ℂ) • 1).PosSemidef) (h2 : ((M : ℂ) • 1 - B).PosSemidef) (hB : B.PosDef) :
    (((m + M : ℝ) : ℂ) • 1 - B - ((m * M : ℝ) : ℂ) • B⁻¹).PosSemidef := by
  have hu : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).1 hB.isUnit
  have e1 : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have e2 : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul _ hu
  have hJ : B⁻¹ᴴ = B⁻¹ := hB.inv.isHermitian
  have k1 := real_smul_psd (h2.mul_mul_conjTranspose_same (B - (m : ℂ) • 1)) (hm.trans hmM).le
  have k2 := real_smul_psd (h1.mul_mul_conjTranspose_same ((M : ℂ) • 1 - B)) hm.le
  have k3 := (k1.add k2).mul_mul_conjTranspose_same B⁻¹
  rw [h1.isHermitian, h2.isHermitian, hJ] at k3
  apply psd_of_smul (sub_pos.2 hmM)
  have e3 : ∀ Z : Matrix n n ℂ, Z * B * B⁻¹ = Z := fun Z => by rw [Matrix.mul_assoc, e1, Matrix.mul_one]
  convert k3 using 1
  simp only [mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
    smul_sub, smul_add, smul_smul, ← mul_assoc, e1, e2, e3]
  push_cast
  module


/-- the Schur term of a block matrix `m ≤ [P Q; Qᴴ R] ≤ M` with `mM = 1`, `m + M = 2q` -/
lemma schur_bound {P : Matrix k k ℂ} {Q : Matrix k l ℂ} {R : Matrix l l ℂ} {m M q : ℝ}
    (hm : 0 < m) (hmM : m < M) (h : m * M = 1) (hq : m + M = 2 * q)
    (h1 : (fromBlocks P Q Qᴴ R - (m : ℂ) • 1).PosSemidef)
    (h2 : ((M : ℂ) • 1 - fromBlocks P Q Qᴴ R).PosSemidef) (hB : (fromBlocks P Q Qᴴ R).PosDef)
    (hP : P.IsHermitian) (hR : R.PosDef) :
    ((((2 * q : ℝ) : ℂ) • 1 - P) * P * (((2 * q : ℝ) : ℂ) • 1 - P) - (((2 * q : ℝ) : ℂ) • 1 - P)
      - (((2 * q : ℝ) : ℂ) • 1 - P) * (Q * R⁻¹ * Qᴴ) * (((2 * q : ℝ) : ℂ) • 1 - P)).PosSemidef := by
  have hG := inv_le hm hmM h1 h2 hB
  rw [h, hq] at hG
  set c : ℂ := ((2 * q : ℝ) : ℂ) with hc
  have hcs : star c = c := by rw [hc]; simp
  set D := c • (1 : Matrix k k ℂ) - P with hD
  have hDh : Dᴴ = D := by rw [hD, conjTranspose_sub, conjTranspose_smul, hcs, hP.eq, conjTranspose_one]
  set B := fromBlocks P Q Qᴴ R with hBdef
  have hu : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).1 hB.isUnit
  have e1 : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have e2 : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul _ hu
  have hJ : B⁻¹ᴴ = B⁻¹ := hB.inv.isHermitian
  have r1 : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hR.isUnit)
  set x : Matrix (k ⊕ l) k ℂ := fromRows 1 0 with hx
  set z : Matrix (k ⊕ l) k ℂ := fromRows D (-(R⁻¹ * Qᴴ * D)) with hz
  have k1 := hG.conjTranspose_mul_mul_same x
  have k2 := hB.posSemidef.conjTranspose_mul_mul_same (z - B⁻¹ * x)
  have k3 := k1.add k2
  have key : xᴴ * (c • 1 - B - ((1 : ℝ) : ℂ) • B⁻¹) * x + (z - B⁻¹ * x)ᴴ * B * (z - B⁻¹ * x)
      = xᴴ * (c • 1 - B) * x - zᴴ * x - xᴴ * z + zᴴ * (B * z) := by
    rw [conjTranspose_sub, conjTranspose_mul, hJ]
    have e3 : ∀ Z : Matrix k (k ⊕ l) ℂ, Z * B * B⁻¹ = Z := fun Z => by rw [Matrix.mul_assoc, e1, Matrix.mul_one]
    have e4 : ∀ Z : Matrix k (k ⊕ l) ℂ, Z * B⁻¹ * B = Z := fun Z => by rw [Matrix.mul_assoc, e2, Matrix.mul_one]
    simp only [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, e3, e4, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Complex.ofReal_one, one_smul]
    abel
  rw [key] at k3
  convert k3 using 1
  have hBz : B * z = fromRows (P * D - Q * R⁻¹ * Qᴴ * D) 0 := by
    rw [hBdef, hz, fromBlocks_mul_fromRows]
    congr 1
    · simp only [Matrix.mul_neg, ← Matrix.mul_assoc, sub_eq_add_neg]
    · simp only [Matrix.mul_neg, ← Matrix.mul_assoc, r1, Matrix.one_mul, add_neg_cancel]
  have hBx : (c • 1 - B) * x = fromRows D (-Qᴴ) := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hBdef, hx, fromBlocks_mul_fromRows]
    ext i j
    rcases i with i | i <;> simp [hD]
  rw [Matrix.mul_assoc xᴴ, hBx, hBz, hz, hx]
  simp only [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows, conjTranspose_one,
    conjTranspose_zero, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, hDh]
  simp only [Matrix.mul_sub, ← Matrix.mul_assoc]
  abel

/-- sum of squares behind the norm bound -/
lemma norm_identity (P S a b a' b' : Matrix k k ℂ) (q ρ C : ℂ) :
    (2 * C * ρ) • (a' * P * ((2 * q) • 1 - P) * (((2 * q) • 1 - P) * P * a)
        + b' * P * ((2 * q) • 1 - P) * (((2 * q) • 1 - P) * P * b))
      - (2 * ρ) • (a' * ((2 * q) • 1 - P) * S * (((2 * q) • 1 - P) * P * b)
        + b' * P * ((2 * q) • 1 - P) * S * (((2 * q) • 1 - P) * a))
    = (ρ • a' + b' * P) * (((2 * q) • 1 - P) * P * ((2 * q) • 1 - P) - ((2 * q) • 1 - P)
          - ((2 * q) • 1 - P) * S * ((2 * q) • 1 - P)) * (ρ • a + P * b)
      + (ρ • (a' * ((2 * q) • 1 - P)) - b' * P * ((2 * q) • 1 - P)) * S
          * (ρ • (((2 * q) • 1 - P) * a) - ((2 * q) • 1 - P) * P * b)
      + (a' * (((2 * q) • 1 - P) * ((2 * C * ρ) • (((2 * q) • 1 - P) * P * P)
            + (P * P - (2 * q) • P + 1) * (P * P + (ρ * ρ) • 1))) * a
        + b' * (((2 * q) • 1 - P) * ((2 * C * ρ) • (((2 * q) • 1 - P) * P * P)
            + (P * P - (2 * q) • P + 1) * (P * P + (ρ * ρ) • 1))) * b)
      + (a' * P - ρ • b') * (((2 * q) • 1 - P) * P * ((2 * q) • 1 - P) - ((2 * q) • 1 - P)) * (P * a - ρ • b) := by
  mx

/-- sum of squares behind the numerical radius bound -/
lemma num_identity (P S a a' : Matrix k k ℂ) (q ρ C w w' : ℂ) :
    (4 * C * ρ) • (a' * P * ((2 * q) • 1 - P) * (((2 * q) • 1 - P) * P * a))
      - (2 * ρ) • (w • (a' * ((2 * q) • 1 - P) * S * (((2 * q) • 1 - P) * P * a))
        + w' • (a' * P * ((2 * q) • 1 - P) * S * (((2 * q) • 1 - P) * a)))
    = (ρ • a' + w' • (a' * P)) * (((2 * q) • 1 - P) * P * ((2 * q) • 1 - P) - ((2 * q) • 1 - P)
          - ((2 * q) • 1 - P) * S * ((2 * q) • 1 - P)) * (ρ • a + w • (P * a))
      + (ρ • (a' * ((2 * q) • 1 - P)) - w' • (a' * P * ((2 * q) • 1 - P))) * S
          * (ρ • (((2 * q) • 1 - P) * a) - w • (((2 * q) • 1 - P) * P * a))
      + a' * (((2 * q) • 1 - P) * ((4 * C * ρ) • (((2 * q) • 1 - P) * P * P)
            + (P * P - (2 * q) • P + 1) * ((P + ρ • 1) * (P + ρ • 1)))) * a
      + (ρ * (2 - w - w')) • (a' * (((2 * q) • 1 - P) * P * ((2 * q) • 1 - P) - ((2 * q) • 1 - P)) * P * a)
      + (1 - w' * w) • (a' * P * (((2 * q) • 1 - P) * P * ((2 * q) • 1 - P) - ((2 * q) • 1 - P)) * P * a) := by
  mx

/-- the polynomial whose positivity gives the norm bound -/
def Npoly (P : Matrix k k ℂ) (q ρ C : ℂ) : Matrix k k ℂ :=
  ((2 * q) • 1 - P) * ((2 * C * ρ) • (((2 * q) • 1 - P) * P * P) + (P * P - (2 * q) • P + 1) * (P * P + (ρ * ρ) • 1))

/-- the polynomial whose positivity gives the numerical radius bound -/
def Kpoly (P : Matrix k k ℂ) (q ρ C : ℂ) : Matrix k k ℂ :=
  ((2 * q) • 1 - P) * ((4 * C * ρ) • (((2 * q) • 1 - P) * P * P)
    + (P * P - (2 * q) • P + 1) * ((P + ρ • 1) * (P + ρ • 1)))

lemma D_inv {P : Matrix k k ℂ} {q : ℂ} (hP : IsUnit P.det) (hD : IsUnit ((2 * q) • 1 - P).det) :
    ((2 * q) • 1 - P) * (((2 * q) • 1 - P) * P)⁻¹ = P⁻¹ := by
  rw [Matrix.mul_inv_rev]
  have h1 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul _ hP
  have h2 : ((2 * q) • 1 - P) * ((2 * q) • 1 - P)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hD
  have h3 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv _ hP
  have h4 : ((2 * q) • 1 - P) * P⁻¹ = P⁻¹ * ((2 * q) • 1 - P) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, h1, h3, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  rw [← Matrix.mul_assoc, h4, Matrix.mul_assoc, h2, Matrix.mul_one]

lemma key_norm {P S : Matrix k k ℂ} {q ρ C : ℝ} (hPh : P.IsHermitian) (hP : IsUnit P.det)
    (hD : IsUnit (((2 * q : ℝ) : ℂ) • 1 - P).det) (hS : S.PosSemidef)
    (h1 : ((((2 * q : ℝ) : ℂ) • 1 - P) * P * (((2 * q : ℝ) : ℂ) • 1 - P) - (((2 * q : ℝ) : ℂ) • 1 - P)
      - (((2 * q : ℝ) : ℂ) • 1 - P) * S * (((2 * q : ℝ) : ℂ) • 1 - P)).PosSemidef)
    (hN : (Npoly P q ρ C).PosSemidef) (y : Matrix k k ℂ) :
    (((2 * C * ρ : ℝ) : ℂ) • (1 + yᴴ * y) - ((2 * ρ : ℝ) : ℂ) • (P⁻¹ * S * y + yᴴ * S * P⁻¹)).PosSemidef := by
  push_cast at h1 hD ⊢
  set D := (2 * (q : ℂ)) • 1 - P with hDd
  have hDh : Dᴴ = D := by
    rw [hDd, conjTranspose_sub, conjTranspose_smul, hPh.eq, conjTranspose_one]; simp
  have hX : IsUnit (D * P).det := by rw [Matrix.det_mul]; exact hD.mul hP
  set a := (D * P)⁻¹ with ha
  have hXh : (D * P)ᴴ = D * P := by
    rw [conjTranspose_mul, hDh, hPh.eq, hDd, Matrix.mul_sub, Matrix.sub_mul]; simp
  have hah : aᴴ = a := by rw [ha, conjTranspose_nonsing_inv, hXh]
  have hPD : P * D = D * P := by rw [← hXh, conjTranspose_mul, hDh, hPh.eq]
  have hXa : D * P * a = 1 := Matrix.mul_nonsing_inv _ hX
  have haX : a * P * D = 1 := by rw [Matrix.mul_assoc, hPD]; exact Matrix.nonsing_inv_mul _ hX
  have hDa : D * a = P⁻¹ := D_inv hP hD
  have haD : a * D = P⁻¹ := by
    have := congrArg conjTranspose hDa
    rwa [conjTranspose_mul, hDh, hah, conjTranspose_nonsing_inv, hPh.eq] at this
  have hDS : (D * S * D).PosSemidef := by
    have := hS.mul_mul_conjTranspose_same D; rwa [hDh] at this
  have h2 : (D * P * D - D).PosSemidef := by
    have := h1.add hDS; rwa [sub_add_cancel] at this
  have p1 := h1.conjTranspose_mul_mul_same ((ρ : ℂ) • a + P * (a * y))
  have p2 := hS.conjTranspose_mul_mul_same ((ρ : ℂ) • (D * a) - D * P * (a * y))
  have p3 := hN.conjTranspose_mul_mul_same a
  have p4 := hN.conjTranspose_mul_mul_same (a * y)
  have p5 := h2.conjTranspose_mul_mul_same (P * a - (ρ : ℂ) • (a * y))
  have p := (((p1.add p2).add (p3.add p4)).add p5)
  have e := norm_identity P S a (a * y) a (yᴴ * a) (q : ℂ) ρ C
  rw [← hDd] at e
  convert p using 1
  have e1 : ((ρ : ℂ) • a + P * (a * y))ᴴ = (ρ : ℂ) • a + yᴴ * a * P := by
    simp [conjTranspose_mul, hah, hPh.eq, Matrix.mul_assoc]
  have e2 : ((ρ : ℂ) • (D * a) - D * P * (a * y))ᴴ = (ρ : ℂ) • (a * D) - yᴴ * a * P * D := by
    simp [conjTranspose_mul, hah, hPh.eq, hDh, Matrix.mul_assoc]
  have e3 : (a * y)ᴴ = yᴴ * a := by simp [conjTranspose_mul, hah]
  have e4 : (P * a - (ρ : ℂ) • (a * y))ᴴ = a * P - (ρ : ℂ) • (yᴴ * a) := by
    simp [conjTranspose_mul, hah, hPh.eq]
  rw [e1, e2, e3, e4, hah]
  unfold Npoly
  rw [← hDd, ← e]
  have f1 : D * P * (a * y) = y := by rw [← Matrix.mul_assoc, hXa, Matrix.one_mul]
  have f2 : yᴴ * a * P * D = yᴴ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc a, haX, Matrix.mul_one]
  rw [f1, f2, hXa, haX, haD, hDa, Matrix.one_mul]

lemma key_num {P S : Matrix k k ℂ} {q ρ C : ℝ} (hρ : 0 ≤ ρ) (hPh : P.IsHermitian) (hP : IsUnit P.det)
    (hD : IsUnit (((2 * q : ℝ) : ℂ) • 1 - P).det) (hS : S.PosSemidef)
    (h1 : ((((2 * q : ℝ) : ℂ) • 1 - P) * P * (((2 * q : ℝ) : ℂ) • 1 - P) - (((2 * q : ℝ) : ℂ) • 1 - P)
      - (((2 * q : ℝ) : ℂ) • 1 - P) * S * (((2 * q : ℝ) : ℂ) • 1 - P)).PosSemidef)
    (hW : (((2 * q : ℝ) : ℂ) • P - P * P - 1).PosSemidef)
    (hN : (Kpoly P q ρ C).PosSemidef) (w : ℂ) (hw : star w * w = 1) :
    (((4 * C * ρ : ℝ) : ℂ) • (1 : Matrix k k ℂ)
      - ((2 * ρ : ℝ) : ℂ) • (w • (P⁻¹ * S) + star w • (S * P⁻¹))).PosSemidef := by
  push_cast at h1 hD hW ⊢
  set D := (2 * (q : ℂ)) • 1 - P with hDd
  have hDh : Dᴴ = D := by
    rw [hDd, conjTranspose_sub, conjTranspose_smul, hPh.eq, conjTranspose_one]; simp
  have hX : IsUnit (D * P).det := by rw [Matrix.det_mul]; exact hD.mul hP
  set a := (D * P)⁻¹ with ha
  have hXh : (D * P)ᴴ = D * P := by
    rw [conjTranspose_mul, hDh, hPh.eq, hDd, Matrix.mul_sub, Matrix.sub_mul]; simp
  have hah : aᴴ = a := by rw [ha, conjTranspose_nonsing_inv, hXh]
  have hPD : P * D = D * P := by rw [← hXh, conjTranspose_mul, hDh, hPh.eq]
  have hXa : D * P * a = 1 := Matrix.mul_nonsing_inv _ hX
  have haX : a * P * D = 1 := by rw [Matrix.mul_assoc, hPD]; exact Matrix.nonsing_inv_mul _ hX
  have hDa : D * a = P⁻¹ := D_inv hP hD
  have haD : a * D = P⁻¹ := by
    have := congrArg conjTranspose hDa
    rwa [conjTranspose_mul, hDh, hah, conjTranspose_nonsing_inv, hPh.eq] at this
  have h3 : ((D * P * D - D) * P).PosSemidef := by
    have hWh := hW.isHermitian
    have := (hW.conjTranspose_mul_mul_same 1).add (posSemidef_conjTranspose_mul_self ((2 * (q : ℂ)) • P - P * P - 1))
    convert this using 1
    rw [hWh.eq, hDd, conjTranspose_one]
    mx
  have h4 : 0 ≤ 2 - w - star w := by
    have hn : w.re ^ 2 + w.im ^ 2 = 1 := by
      have := congrArg Complex.re hw
      simp at this; nlinarith
    rw [Complex.le_def]
    constructor
    · simp; nlinarith [sq_nonneg w.im, sq_nonneg (w.re - 1)]
    · simp
  have p1 := h1.conjTranspose_mul_mul_same ((ρ : ℂ) • a + w • (P * a))
  have p2 := hS.conjTranspose_mul_mul_same ((ρ : ℂ) • (D * a) - w • (D * P * a))
  have p3 := hN.conjTranspose_mul_mul_same a
  have p4 := (h3.conjTranspose_mul_mul_same a).smul
    (show (0 : ℂ) ≤ (ρ : ℂ) * (2 - w - star w) from mul_nonneg (by exact_mod_cast hρ) h4)
  have p := ((p1.add p2).add p3).add p4
  have e := num_identity P S a a (q : ℂ) ρ C w (star w)
  rw [← hDd, hw, sub_self, zero_smul, add_zero] at e
  convert p using 1
  have e1 : ((ρ : ℂ) • a + w • (P * a))ᴴ = (ρ : ℂ) • a + star w • (a * P) := by
    simp [conjTranspose_mul, hah, hPh.eq]
  have e2 : ((ρ : ℂ) • (D * a) - w • (D * P * a))ᴴ = (ρ : ℂ) • (a * D) - star w • (a * P * D) := by
    simp [conjTranspose_mul, hah, hPh.eq, hDh, Matrix.mul_assoc]
  rw [e1, e2, hah]
  unfold Kpoly
  rw [← hDd]
  simp only [Matrix.mul_assoc] at e ⊢
  rw [← e]
  simp only [← Matrix.mul_assoc]
  have g1 : a * P * D * D * P * a = 1 := by
    rw [haX, Matrix.one_mul, hXa]
  have g2 : a * D * S * D * P * a = P⁻¹ * S := by
    rw [haD, Matrix.mul_assoc _ D P, Matrix.mul_assoc _ (D * P) a, hXa, Matrix.mul_one]
  have g3 : a * P * D * S * D * a = S * P⁻¹ := by
    rw [haX, Matrix.one_mul, Matrix.mul_assoc, hDa]
  rw [g1, g2, g3]

/-- `(P - m)(M - P) ≥ 0` -/
lemma W_nonneg {P : Matrix k k ℂ} {m M : ℝ} (hmM : m < M)
    (h1 : (P - (m : ℂ) • 1).PosSemidef) (h2 : ((M : ℂ) • 1 - P).PosSemidef) :
    (((m + M : ℝ) : ℂ) • P - P * P - ((m * M : ℝ) : ℂ) • 1).PosSemidef := by
  have k1 := h2.mul_mul_conjTranspose_same (P - (m : ℂ) • 1)
  have k2 := h1.mul_mul_conjTranspose_same ((M : ℂ) • 1 - P)
  have k3 := k1.add k2
  rw [h1.isHermitian, h2.isHermitian] at k3
  apply psd_of_smul (sub_pos.2 hmM)
  convert k3 using 1
  push_cast
  mx

/-- converse: a quadratic inequality gives both bounds -/
lemma bounds_of_W {P : Matrix k k ℂ} {m M : ℝ} (hmM : m < M) (hP : P.IsHermitian)
    (h : (((m + M : ℝ) : ℂ) • P - P * P - ((m * M : ℝ) : ℂ) • 1).PosSemidef) :
    (P - (m : ℂ) • 1).PosSemidef ∧ ((M : ℂ) • 1 - P).PosSemidef := by
  have g1 : (P - (m : ℂ) • 1)ᴴ = P - (m : ℂ) • 1 := by simp [hP.eq]
  have g2 : ((M : ℂ) • 1 - P)ᴴ = (M : ℂ) • 1 - P := by simp [hP.eq]
  have k1 := h.add (posSemidef_conjTranspose_mul_self (P - (m : ℂ) • 1))
  have k2 := h.add (posSemidef_conjTranspose_mul_self ((M : ℂ) • 1 - P))
  rw [g1] at k1
  rw [g2] at k2
  constructor
  · apply psd_of_smul (sub_pos.2 hmM)
    convert k1 using 1
    push_cast
    mx
  · apply psd_of_smul (sub_pos.2 hmM)
    convert k2 using 1
    push_cast
    mx

omit [DecidableEq k] in
lemma mul_self_psd {D G : Matrix k k ℂ} (hD : D.PosSemidef) (hG : Gᴴ = G) : (G * D * G).PosSemidef := by
  have := hD.conjTranspose_mul_mul_same G; rwa [hG] at this

section polys
variable {P : Matrix k k ℂ} {q : ℝ}

lemma Npoly_small (hP : P.IsHermitian) (hD : ((2 * (q : ℂ)) • 1 - P).PosSemidef) (hq : 0 < q)
    (h : (q - 1 / q) ^ 2 ≤ 1) : (Npoly P q q (1 - 1 / q ^ 2 : ℝ)).PosSemidef := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have g1 : (P * P - ((q + (q - 1 / q) : ℝ) : ℂ) • P + ((q * (q - 1 / q) : ℝ) : ℂ) • 1)ᴴ
      = P * P - ((q + (q - 1 / q) : ℝ) : ℂ) • P + ((q * (q - 1 / q) : ℝ) : ℂ) • 1 := by
    simp only [conjTranspose_add, conjTranspose_sub, conjTranspose_mul, conjTranspose_smul, hP.eq,
      conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  have g2 : (P - (q : ℂ) • 1)ᴴ = P - (q : ℂ) • 1 := by simp [hP.eq]
  have k := (mul_self_psd hD g1).add (real_smul_psd (mul_self_psd hD g2) (sub_nonneg.2 h))
  convert k using 1
  unfold Npoly
  push_cast
  simp only [mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
    smul_sub, smul_add, smul_smul, ← mul_assoc]
  match_scalars <;> field_simp <;> ring

lemma Npoly_large (hP : P.IsHermitian) (hD : ((2 * (q : ℂ)) • 1 - P).PosSemidef) (hq : 0 < q) :
    (Npoly P q ((2 * q + 1) / (q + 1) : ℝ) (q ^ 2 / (2 * q + 1) : ℝ)).PosSemidef := by
  have h1 : (q : ℂ) + 1 ≠ 0 := by exact_mod_cast (by positivity : q + 1 ≠ 0)
  have h2 : 2 * (q : ℂ) + 1 ≠ 0 := by exact_mod_cast (by positivity : 2 * q + 1 ≠ 0)
  have g1 : (P * P - ((q * ((2 * q + 1) / (q + 1)) : ℝ) : ℂ) • P + (((2 * q + 1) / (q + 1) : ℝ) : ℂ) • 1)ᴴ
      = P * P - ((q * ((2 * q + 1) / (q + 1)) : ℝ) : ℂ) • P + (((2 * q + 1) / (q + 1) : ℝ) : ℂ) • 1 := by
    simp only [conjTranspose_add, conjTranspose_sub, conjTranspose_mul, conjTranspose_smul, hP.eq,
      conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  have k := mul_self_psd hD g1
  convert k using 1
  unfold Npoly
  push_cast
  simp only [mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
    smul_sub, smul_add, smul_smul, ← mul_assoc]
  match_scalars <;> field_simp <;> ring

lemma Kpoly_small (hP : P.IsHermitian) (hD : ((2 * (q : ℂ)) • 1 - P).PosSemidef) (hq : 0 < q)
    (h : (q - 2 / q) ^ 2 ≤ 1) : (Kpoly P q q (1 - 1 / q ^ 2 : ℝ)).PosSemidef := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have g1 : (P * P - ((q + (q - 2 / q) : ℝ) : ℂ) • P + ((q * (q - 2 / q) : ℝ) : ℂ) • 1)ᴴ
      = P * P - ((q + (q - 2 / q) : ℝ) : ℂ) • P + ((q * (q - 2 / q) : ℝ) : ℂ) • 1 := by
    simp only [conjTranspose_add, conjTranspose_sub, conjTranspose_mul, conjTranspose_smul, hP.eq,
      conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  have g2 : (P - (q : ℂ) • 1)ᴴ = P - (q : ℂ) • 1 := by simp [hP.eq]
  have k := (mul_self_psd hD g1).add (real_smul_psd (mul_self_psd hD g2) (sub_nonneg.2 h))
  convert k using 1
  unfold Kpoly
  push_cast
  simp only [mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
    smul_sub, smul_add, smul_smul, ← mul_assoc]
  match_scalars <;> field_simp <;> ring

lemma Kpoly_large (hP : P.IsHermitian) (hD : ((2 * (q : ℂ)) • 1 - P).PosSemidef) :
    (Kpoly P q (2 : ℝ) ((q + 1) / 4 : ℝ)).PosSemidef := by
  have g1 : (P * P - ((2 * q - 1 : ℝ) : ℂ) • P + ((2 : ℝ) : ℂ) • 1)ᴴ
      = P * P - ((2 * q - 1 : ℝ) : ℂ) • P + ((2 : ℝ) : ℂ) • 1 := by
    simp only [conjTranspose_add, conjTranspose_sub, conjTranspose_mul, conjTranspose_smul, hP.eq,
      conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  have k := mul_self_psd hD g1
  convert k using 1
  unfold Kpoly
  push_cast
  mx

end polys

/-- the sharp norm constant as a function of `q = (m + M) / (2 √(mM))` -/
def cN (q : ℝ) : ℝ := if q ≤ (1 + √5) / 2 then 1 - 1 / q ^ 2 else q ^ 2 / (2 * q + 1)

/-- the sharp numerical radius constant as a function of `q = (m + M) / (2 √(mM))` -/
def cK (q : ℝ) : ℝ := if q ≤ 2 then 1 - 1 / q ^ 2 else (q + 1) / 4

lemma small_cond {q : ℝ} (h1 : 1 < q) (h : q ≤ (1 + √5) / 2) : (q - 1 / q) ^ 2 ≤ 1 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h6 := Real.sqrt_nonneg 5
  have h0 : 0 < q := by linarith
  have a : q - 1 / q = (q ^ 2 - 1) / q := by field_simp
  have b : q ^ 2 - 1 ≤ q := by nlinarith
  rw [sq_le_one_iff_abs_le_one, abs_le, a]
  constructor
  · have : 0 ≤ (q ^ 2 - 1) / q := div_nonneg (by nlinarith) h0.le
    linarith
  · rw [div_le_one h0]; exact b

lemma small_cond' {q : ℝ} (h1 : 1 < q) (h : q ≤ 2) : (q - 2 / q) ^ 2 ≤ 1 := by
  have h0 : 0 < q := by linarith
  have a : q - 2 / q = (q ^ 2 - 2) / q := by field_simp
  rw [sq_le_one_iff_abs_le_one, abs_le, a, le_div_iff₀ h0, div_le_iff₀ h0]
  constructor <;> nlinarith

lemma mpos {n : Type*} [Fintype n] [DecidableEq n] {m : ℝ} (hm : 0 < m) :
    ((m : ℂ) • (1 : Matrix n n ℂ)).PosDef := Matrix.PosDef.one.smul (by exact_mod_cast hm)

/-- both bounds for blocks, normalised to `mM = 1` -/
lemma blocks_normalised {P : Matrix k k ℂ} {Q : Matrix k l ℂ} {Q' : Matrix l k ℂ} {R : Matrix l l ℂ} {m M q : ℝ}
    (hm : 0 < m) (hmM : m < M) (h : m * M = 1) (hq : m + M = 2 * q)
    (h1 : (fromBlocks P Q Q' R - (m : ℂ) • 1).PosSemidef)
    (h2 : ((M : ℂ) • 1 - fromBlocks P Q Q' R).PosSemidef) :
    (((cN q ^ 2 : ℝ) : ℂ) • 1 - (Q * R⁻¹ * Q' * P⁻¹)ᴴ * (Q * R⁻¹ * Q' * P⁻¹)).PosSemidef ∧
    ∀ w : ℂ, star w * w = 1 → (((2 * cK q : ℝ) : ℂ) • (1 : Matrix k k ℂ)
      - (w • (Q * R⁻¹ * Q' * P⁻¹)ᴴ + star w • (Q * R⁻¹ * Q' * P⁻¹))).PosSemidef := by
  have hq1 : 1 < q := by nlinarith [mul_pos (sub_pos.2 hmM) (sub_pos.2 hmM)]
  have hq0 : 0 < q := by linarith
  have hB : (fromBlocks P Q Q' R).PosDef := by
    have := (mpos (n := k ⊕ l) hm).add_posSemidef h1
    rwa [add_sub_cancel] at this
  obtain ⟨hPh, hQ, -, hRh⟩ := isHermitian_fromBlocks_iff.1 hB.isHermitian
  subst hQ
  have p1 : (P - (m : ℂ) • 1).PosSemidef := by
    have := h1.submatrix (Sum.inl : k → k ⊕ l)
    convert this using 1
    ext i j; simp [Matrix.one_apply]
  have p2 : ((M : ℂ) • 1 - P).PosSemidef := by
    have := h2.submatrix (Sum.inl : k → k ⊕ l)
    convert this using 1
    ext i j; simp [Matrix.one_apply]
  have r1 : (R - (m : ℂ) • 1).PosSemidef := by
    have := h1.submatrix (Sum.inr : l → k ⊕ l)
    convert this using 1
    ext i j; simp [Matrix.one_apply]
  have hP : P.PosDef := by have := (mpos hm).add_posSemidef p1; rwa [add_sub_cancel] at this
  have hR : R.PosDef := by have := (mpos hm).add_posSemidef r1; rwa [add_sub_cancel] at this
  have hPu : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).1 hP.isUnit
  have hDp : (((2 * q : ℝ) : ℂ) • 1 - P).PosDef := by
    have := (mpos (n := k) hm).add_posSemidef p2
    convert this using 1
    rw [← hq]; push_cast; module
  have hDu : IsUnit (((2 * q : ℝ) : ℂ) • 1 - P).det := (Matrix.isUnit_iff_isUnit_det _).1 hDp.isUnit
  have hS : (Q * R⁻¹ * Qᴴ).PosSemidef := hR.inv.posSemidef.mul_mul_conjTranspose_same Q
  have hb := schur_bound hm hmM h hq h1 h2 hB hPh hR
  have hW := W_nonneg hmM p1 p2
  rw [h, hq, Complex.ofReal_one, one_smul] at hW
  have hD' : ((2 * (q : ℂ)) • 1 - P).PosSemidef := by
    have := hDp.posSemidef; push_cast at this; exact this
  set S := Q * R⁻¹ * Qᴴ with hSdef
  have hT : (S * P⁻¹)ᴴ = P⁻¹ * S := by
    rw [conjTranspose_mul, conjTranspose_nonsing_inv, hPh.eq, hS.isHermitian]
  constructor
  · obtain ⟨ρ, hρ, hC, hN⟩ : ∃ ρ : ℝ, 0 < ρ ∧ 0 < cN q ∧ (Npoly P q ρ (cN q)).PosSemidef := by
      unfold cN
      split_ifs with hc
      · refine ⟨q, hq0, ?_, ?_⟩
        · rw [sub_pos, div_lt_one (by positivity)]; nlinarith
        · exact Npoly_small hPh hD' hq0 (small_cond hq1 hc)
      · exact ⟨_, by positivity, by positivity, Npoly_large hPh hD' hq0⟩
    have hk := key_norm hPh hPu hDu hS hb hN ((((cN q)⁻¹ : ℝ) : ℂ) • (S * P⁻¹))
    set C := cN q
    apply psd_of_smul (show 0 < 2 * ρ / C by positivity)
    convert hk using 1
    have hC' : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
    rw [conjTranspose_smul, hT]
    simp only [Complex.star_def, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm, Matrix.smul_mul, Matrix.mul_smul,
      ← Matrix.mul_assoc]
    push_cast
    match_scalars <;> field_simp <;> ring
  · intro w hw
    obtain ⟨ρ, hρ, hN⟩ : ∃ ρ : ℝ, 0 < ρ ∧ (Kpoly P q ρ (cK q)).PosSemidef := by
      unfold cK
      split_ifs with hc
      · exact ⟨q, hq0, Kpoly_small hPh hD' hq0 (small_cond' hq1 hc)⟩
      · exact ⟨2, by norm_num, Kpoly_large hPh hD'⟩
    have hk := key_num hρ.le hPh hPu hDu hS hb hW hN w hw
    apply psd_of_smul (show 0 < 2 * ρ by positivity)
    convert hk using 1
    rw [hT]
    push_cast
    module

/-- both bounds for blocks -/
lemma blocks_bound {P : Matrix k k ℂ} {Q : Matrix k l ℂ} {Q' : Matrix l k ℂ} {R : Matrix l l ℂ} {m M : ℝ}
    (hm : 0 < m) (hmM : m < M)
    (h1 : (fromBlocks P Q Q' R - (m : ℂ) • 1).PosSemidef)
    (h2 : ((M : ℂ) • 1 - fromBlocks P Q Q' R).PosSemidef) :
    (((cN ((m + M) / (2 * √(m * M))) ^ 2 : ℝ) : ℂ) • 1
      - (Q * R⁻¹ * Q' * P⁻¹)ᴴ * (Q * R⁻¹ * Q' * P⁻¹)).PosSemidef ∧
    ∀ w : ℂ, star w * w = 1 → (((2 * cK ((m + M) / (2 * √(m * M))) : ℝ) : ℂ) • (1 : Matrix k k ℂ)
      - (w • (Q * R⁻¹ * Q' * P⁻¹)ᴴ + star w • (Q * R⁻¹ * Q' * P⁻¹))).PosSemidef := by
  have hM : 0 < M := hm.trans hmM
  set s := √(m * M) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (mul_pos hm hM)
  have hs2 : s * s = m * M := Real.mul_self_sqrt (mul_pos hm hM).le
  have p1 : (P - (m : ℂ) • 1).PosSemidef := by
    have := h1.submatrix (Sum.inl : k → k ⊕ l)
    convert this using 1
    ext i j; simp [Matrix.one_apply]
  have r1 : (R - (m : ℂ) • 1).PosSemidef := by
    have := h1.submatrix (Sum.inr : l → k ⊕ l)
    convert this using 1
    ext i j; simp [Matrix.one_apply]
  have hP : P.PosDef := by have := (mpos hm).add_posSemidef p1; rwa [add_sub_cancel] at this
  have hR : R.PosDef := by have := (mpos hm).add_posSemidef r1; rwa [add_sub_cancel] at this
  have hPu : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).1 hP.isUnit
  have hRu : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det _).1 hR.isUnit
  set t : ℂ := ((s⁻¹ : ℝ) : ℂ) with ht
  have ht0 : t ≠ 0 := by rw [ht]; exact_mod_cast (inv_pos.2 hs0).ne'
  let _ : Invertible t := invertibleOfNonzero ht0
  have h1' : (fromBlocks (t • P) (t • Q) (t • Q') (t • R) - ((m / s : ℝ) : ℂ) • 1).PosSemidef := by
    have := real_smul_psd h1 (inv_nonneg.2 hs0.le)
    convert this using 1
    rw [← fromBlocks_smul, smul_sub, smul_smul, ht]
    congr 2; push_cast; ring
  have h2' : (((M / s : ℝ) : ℂ) • 1 - fromBlocks (t • P) (t • Q) (t • Q') (t • R)).PosSemidef := by
    have := real_smul_psd h2 (inv_nonneg.2 hs0.le)
    convert this using 1
    rw [← fromBlocks_smul, smul_sub, smul_smul, ht]
    congr 2; push_cast; ring
  have hk := blocks_normalised (q := (m + M) / (2 * s)) (div_pos hm hs0) (div_lt_div_of_pos_right hmM hs0)
    (by rw [div_mul_div_comm, hs2, div_self (mul_pos hm hM).ne']) (by field_simp) h1' h2'
  have hT : (t • Q) * (t • R)⁻¹ * (t • Q') * (t • P)⁻¹ = Q * R⁻¹ * Q' * P⁻¹ := by
    rw [Matrix.inv_smul _ t hRu, Matrix.inv_smul _ t hPu]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, invOf_eq_inv]
    rw [show t⁻¹ * (t * (t⁻¹ * t)) = 1 by field_simp, one_smul]
  rwa [hT] at hk

/-! ### Statement -/

variable {h d : Type*} [Fintype h] [DecidableEq h] [Fintype d] [DecidableEq d]

/-- the operator norm of a matrix acting on the Euclidean space -/
def opNorm (T : Matrix k k ℂ) : ℝ := ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin T)‖

/-- unital 2-positive linear maps between matrix algebras -/
structure IsUnitalTwoPositive (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix k k ℂ) : Prop where
  map_one : Φ 1 = 1
  two_pos : ∀ A B C D : Matrix d d ℂ, (fromBlocks A B C D).PosSemidef →
    (fromBlocks (Φ A) (Φ B) (Φ C) (Φ D)).PosSemidef

/-- `Φ(X*AY) Φ(Y*AY)⁻¹ Φ(Y*AX) Φ(X*AX)⁻¹` -/
def Gam (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix k k ℂ) (A : Matrix h h ℂ) (X Y : Matrix h d ℂ) : Matrix k k ℂ :=
  Φ (Xᴴ * A * Y) * (Φ (Yᴴ * A * Y))⁻¹ * Φ (Yᴴ * A * X) * (Φ (Xᴴ * A * X))⁻¹

/-- `m ≤ A ≤ M`, `X` and `Y` are isometries with orthogonal ranges, `Φ` is unital and 2-positive -/
structure Admissible (m M : ℝ) (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix k k ℂ) (A : Matrix h h ℂ) (X Y : Matrix h d ℂ) :
    Prop where
  lower : (A - (m : ℂ) • 1).PosSemidef
  upper : ((M : ℂ) • 1 - A).PosSemidef
  isoX : Xᴴ * X = 1
  isoY : Yᴴ * Y = 1
  orth : Xᴴ * Y = 0
  phi : IsUnitalTwoPositive Φ

lemma two_pos_apply {Φ : Matrix d d ℂ →ₗ[ℂ] Matrix k k ℂ} (hΦ : IsUnitalTwoPositive Φ) {Z : Matrix h h ℂ}
    (hZ : Z.PosSemidef) (X Y : Matrix h d ℂ) :
    (fromBlocks (Φ (Xᴴ * Z * X)) (Φ (Xᴴ * Z * Y)) (Φ (Yᴴ * Z * X)) (Φ (Yᴴ * Z * Y))).PosSemidef := by
  apply hΦ.two_pos
  have := hZ.conjTranspose_mul_mul_same (fromCols X Y)
  rwa [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mul_fromCols] at this

lemma admissible_blocks {m M : ℝ} {Φ : Matrix d d ℂ →ₗ[ℂ] Matrix k k ℂ} {A : Matrix h h ℂ} {X Y : Matrix h d ℂ}
    (H : Admissible m M Φ A X Y) :
    (fromBlocks (Φ (Xᴴ * A * X)) (Φ (Xᴴ * A * Y)) (Φ (Yᴴ * A * X)) (Φ (Yᴴ * A * Y)) - (m : ℂ) • 1).PosSemidef ∧
    ((M : ℂ) • 1 - fromBlocks (Φ (Xᴴ * A * X)) (Φ (Xᴴ * A * Y)) (Φ (Yᴴ * A * X)) (Φ (Yᴴ * A * Y))).PosSemidef := by
  have orth' : Yᴴ * X = 0 := by
    have := congrArg conjTranspose H.orth; simpa using this
  constructor
  · convert two_pos_apply H.phi H.lower X Y using 1
    rw [← fromBlocks_one, fromBlocks_smul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, H.isoX, H.isoY,
      H.orth, orth', map_sub, map_smul, H.phi.map_one, smul_zero, map_zero, sub_zero]
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp
  · convert two_pos_apply H.phi H.upper X Y using 1
    rw [← fromBlocks_one, fromBlocks_smul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, H.isoX, H.isoY,
      H.orth, orth', map_sub, map_smul, H.phi.map_one, smul_zero, map_zero, zero_sub]
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp

omit [DecidableEq k] in
lemma norm_sq_dot (v : EuclideanSpace ℂ k) : ((‖v‖ ^ 2 : ℝ) : ℂ) = star (v.ofLp) ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  push_cast; rfl

lemma opNorm_le {T : Matrix k k ℂ} {C : ℝ} (hC : 0 ≤ C) (hT : (((C ^ 2 : ℝ) : ℂ) • 1 - Tᴴ * T).PosSemidef) :
    opNorm T ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  have h1 := hT.dotProduct_mulVec_nonneg x.ofLp
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, ← norm_sq_dot,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec] at h1
  have h2 := norm_sq_dot (Matrix.toEuclideanLin T x)
  have h3 : (Matrix.toEuclideanLin T x).ofLp = T *ᵥ x.ofLp := rfl
  rw [h3] at h2
  rw [← h2, smul_eq_mul, sub_nonneg] at h1
  have h4 : ‖Matrix.toEuclideanLin T x‖ ^ 2 ≤ C ^ 2 * ‖x‖ ^ 2 := by exact_mod_cast h1
  rw [mul_pow]; exact h4

lemma le_opNorm (T : Matrix k k ℂ) (x : k → ℂ) (hx : star x ⬝ᵥ x = 1) {c : ℝ} (hc : 0 ≤ c)
    (h : star (T *ᵥ x) ⬝ᵥ (T *ᵥ x) = ((c ^ 2 : ℝ) : ℂ)) : c ≤ opNorm T := by
  have h1 := (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin T)).le_opNorm (WithLp.toLp 2 x)
  have h2 : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ k)‖ = 1 := by
    have := norm_sq_dot (WithLp.toLp 2 x : EuclideanSpace ℂ k)
    rw [show (WithLp.toLp 2 x : EuclideanSpace ℂ k).ofLp = x from rfl, hx] at this
    have h3 : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ k)‖ ^ 2 = 1 := by exact_mod_cast this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3
  have h4 : ‖Matrix.toEuclideanLin T (WithLp.toLp 2 x)‖ = c := by
    have := norm_sq_dot (Matrix.toEuclideanLin T (WithLp.toLp 2 x))
    rw [show (Matrix.toEuclideanLin T (WithLp.toLp 2 x)).ofLp = T *ᵥ x from rfl, h] at this
    have h5 : ‖Matrix.toEuclideanLin T (WithLp.toLp 2 x)‖ ^ 2 = c ^ 2 := by exact_mod_cast this
    exact (pow_left_inj₀ (norm_nonneg _) hc two_ne_zero).1 h5
  rw [h2, mul_one] at h1
  exact h4 ▸ h1

lemma num_le {T : Matrix k k ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ w : ℂ, star w * w = 1 → (((2 * C : ℝ) : ℂ) • (1 : Matrix k k ℂ) - (w • Tᴴ + star w • T)).PosSemidef)
    (u : k → ℂ) (hu : star u ⬝ᵥ u = 1) : ‖star u ⬝ᵥ (T *ᵥ u)‖ ≤ C := by
  set z := star u ⬝ᵥ (T *ᵥ u) with hz
  by_cases h0 : z = 0
  · rw [h0, norm_zero]; exact hC
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 h0)
  have hzz : star z * z = (‖z‖ : ℂ) ^ 2 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have hsn : star (‖z‖ : ℂ) = ‖z‖ := Complex.conj_ofReal _
  have hw : star (z / ‖z‖) * (z / ‖z‖) = 1 := by
    rw [star_div₀, hsn, div_mul_div_comm, hzz]
    field_simp
  have h1 := (hT _ hw).dotProduct_mulVec_nonneg u
  have hz' : star u ⬝ᵥ (Tᴴ *ᵥ u) = star z := by
    rw [hz, Matrix.star_dotProduct, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, conjTranspose_conjTranspose]
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul, hu, hz', ← hz]
    at h1
  have h2 : (z / ‖z‖) • star z + star (z / ‖z‖) • z = 2 * (‖z‖ : ℂ) := by
    rw [star_div₀, hsn, smul_eq_mul, smul_eq_mul]
    field_simp
    linear_combination 2 * hzz
  rw [h2, smul_eq_mul, mul_one, sub_nonneg] at h1
  have h3 : 2 * ‖z‖ ≤ 2 * C := by exact_mod_cast h1
  linarith

lemma q_gt_one {m M : ℝ} (hm : 0 < m) (hmM : m < M) : 1 < (m + M) / (2 * √(m * M)) := by
  have hM : 0 < M := hm.trans hmM
  rw [one_lt_div (by positivity)]
  have h1 := Real.sq_sqrt hm.le
  have h2 := Real.sq_sqrt hM.le
  have h3 : √m < √M := Real.sqrt_lt_sqrt hm.le hmM
  rw [Real.sqrt_mul hm.le]
  nlinarith [mul_pos (sub_pos.2 h3) (sub_pos.2 h3)]

lemma cN_pos {q : ℝ} (hq : 1 < q) : 0 < cN q := by
  unfold cN; split_ifs
  · rw [sub_pos, div_lt_one (by positivity)]; nlinarith
  · positivity

lemma cK_pos {q : ℝ} (hq : 1 < q) : 0 < cK q := by
  unfold cK; split_ifs
  · rw [sub_pos, div_lt_one (by positivity)]; nlinarith
  · positivity

theorem norm_upper {m M : ℝ} (hm : 0 < m) (hmM : m < M) {Φ : Matrix d d ℂ →ₗ[ℂ] Matrix k k ℂ} {A : Matrix h h ℂ}
    {X Y : Matrix h d ℂ} (H : Admissible m M Φ A X Y) :
    opNorm (Gam Φ A X Y) ≤ cN ((m + M) / (2 * √(m * M))) := by
  obtain ⟨h1, h2⟩ := admissible_blocks H
  exact opNorm_le (cN_pos (q_gt_one hm hmM)).le (blocks_bound hm hmM h1 h2).1

theorem num_upper {m M : ℝ} (hm : 0 < m) (hmM : m < M) {Φ : Matrix d d ℂ →ₗ[ℂ] Matrix k k ℂ} {A : Matrix h h ℂ}
    {X Y : Matrix h d ℂ} (H : Admissible m M Φ A X Y) (u : k → ℂ) (hu : star u ⬝ᵥ u = 1) :
    ‖star u ⬝ᵥ (Gam Φ A X Y *ᵥ u)‖ ≤ cK ((m + M) / (2 * √(m * M))) := by
  obtain ⟨h1, h2⟩ := admissible_blocks H
  exact num_le (cK_pos (q_gt_one hm hmM)).le (blocks_bound hm hmM h1 h2).2 u hu

/-! ### Extremal examples -/

lemma id_two_pos : IsUnitalTwoPositive (LinearMap.id : Matrix k k ℂ →ₗ[ℂ] Matrix k k ℂ) :=
  ⟨rfl, fun _ _ _ _ h => h⟩

lemma example_config {P Q R P' R' : Matrix k k ℂ} {m M q : ℝ} (hm : 0 < m) (hmM : m < M)
    (hq : q = (m + M) / (2 * √(m * M))) (hPP : P * P' = 1) (hRR : R * R' = 1)
    (hB : (fromBlocks P Q Qᴴ R).IsHermitian)
    (hW : (((2 * q : ℝ) : ℂ) • fromBlocks P Q Qᴴ R - fromBlocks P Q Qᴴ R * fromBlocks P Q Qᴴ R - 1).PosSemidef) :
    ∃ (A : Matrix (k ⊕ k) (k ⊕ k) ℂ) (X Y : Matrix (k ⊕ k) k ℂ),
      Admissible m M LinearMap.id A X Y ∧ Gam LinearMap.id A X Y = Q * R' * Qᴴ * P' := by
  have hM : 0 < M := hm.trans hmM
  set s := √(m * M) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (mul_pos hm hM)
  have hs2 : s * s = m * M := Real.mul_self_sqrt (mul_pos hm hM).le
  have hs3 : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have hq2 : m + M = 2 * q * s := by rw [hq]; field_simp
  set B := fromBlocks P Q Qᴴ R with hBd
  have hA : ((s : ℂ) • B).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_smul, hB, Complex.star_def, Complex.conj_ofReal]
  have hW' := real_smul_psd hW (mul_pos hs0 hs0).le
  obtain ⟨b1, b2⟩ := bounds_of_W hmM hA (by
    convert hW' using 1
    rw [hq2, ← hs2]; push_cast
    simp only [Matrix.smul_mul, Matrix.mul_smul]
    module)
  refine ⟨(s : ℂ) • B, fromRows 1 0, fromRows 0 1, ⟨b1, b2, ?_, ?_, ?_, id_two_pos⟩, ?_⟩
  · simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  · simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  · simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  · have hP1 : ((s : ℂ) • P)⁻¹ = (s : ℂ)⁻¹ • P' := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hPP, mul_inv_cancel₀ hs3, one_smul]
    have hR1 : ((s : ℂ) • R)⁻¹ = (s : ℂ)⁻¹ • R' := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hRR, mul_inv_cancel₀ hs3, one_smul]
    simp only [Gam, hBd, LinearMap.id_apply, fromBlocks_smul, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.mul_assoc, fromBlocks_mul_fromRows, fromCols_mul_fromRows, conjTranspose_one, conjTranspose_zero,
      Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hP1, hR1]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [show (s : ℂ)⁻¹ * s * (s : ℂ)⁻¹ * s = 1 by field_simp, one_smul]

/-- one quadratic form plus one diagonal entry -/
lemma psd_two {n : Type*} [Fintype n] {W : Matrix n n ℂ} (v e : n → ℂ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : W = (a : ℂ) • vecMulVec v (star v) + (b : ℂ) • vecMulVec e (star e)) : W.PosSemidef := by
  rw [h]
  exact (real_smul_psd (posSemidef_vecMulVec_self_star v) ha).add (real_smul_psd (posSemidef_vecMulVec_self_star e) hb)

/-- small `q`: a two-dimensional matrix, padded -/
lemma ex_small {m M q : ℝ} (hm : 0 < m) (hmM : m < M) (hq : q = (m + M) / (2 * √(m * M))) (hq1 : 1 < q) :
    ∃ (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (X Y : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℂ),
      Admissible m M LinearMap.id A X Y ∧
      Gam LinearMap.id A X Y = !![((1 - 1 / q ^ 2 : ℝ) : ℂ), 0; 0, 0] := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t ^ 2 = q ^ 2 - 1 := ⟨√(q ^ 2 - 1), Real.sq_sqrt (by nlinarith)⟩
  have ht' : (t : ℂ) ^ 2 = (q : ℂ) ^ 2 - 1 := by exact_mod_cast ht
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by linarith : q ≠ 0)
  obtain ⟨A, X, Y, h1, h2⟩ := example_config (P := !![(q : ℂ), 0; 0, 1]) (Q := !![(t : ℂ), 0; 0, 0])
    (R := !![(q : ℂ), 0; 0, 1]) (P' := !![(q : ℂ)⁻¹, 0; 0, 1]) (R' := !![(q : ℂ)⁻¹, 0; 0, 1]) hm hmM hq
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [hq0])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [hq0])
    (by
      rw [isHermitian_fromBlocks_iff]
      refine ⟨?_, rfl, by simp, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp)
    (by
      refine psd_two (a := 2 * q - 2) (b := 2 * q - 2) (Sum.elim ![0, 1] ![0, 0]) (Sum.elim ![0, 0] ![0, 1])
        (by linarith) (by linarith) ?_
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, fromBlocks, vecMulVec_apply, Matrix.one_apply] <;> grind)
  refine ⟨A, X, Y, h1, h2.trans ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> grind

lemma ex_norm_large {m M q : ℝ} (hm : 0 < m) (hmM : m < M) (hq : q = (m + M) / (2 * √(m * M))) (hq1 : 1 < q)
    (hq2 : 0 ≤ q ^ 2 - q - 1) :
    ∃ (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (X Y : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℂ) (x y : ℝ),
      Admissible m M LinearMap.id A X Y ∧ x ^ 2 + y ^ 2 = 1 ∧
      Gam LinearMap.id A X Y = ((q ^ 2 / (2 * q + 1) : ℝ) : ℂ) • !![(x : ℂ), y; 0, 0] := by
  obtain ⟨κ, hκ⟩ : ∃ t : ℝ, t ^ 2 = q ^ 2 - q - 1 := ⟨_, Real.sq_sqrt hq2⟩
  obtain ⟨g, hg⟩ : ∃ t : ℝ, t ^ 2 = 2 * q + 1 := ⟨√(2 * q + 1), Real.sq_sqrt (by linarith)⟩
  have hκ' : (κ : ℂ) ^ 2 = (q : ℂ) ^ 2 - q - 1 := by exact_mod_cast hκ
  have hg' : (g : ℂ) ^ 2 = 2 * (q : ℂ) + 1 := by exact_mod_cast hg
  have q0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by linarith : q ≠ 0)
  have q1 : (q : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : q + 1 ≠ 0)
  have q2 : 2 * (q : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : 2 * q + 1 ≠ 0)
  have r0 : q ≠ 0 := by linarith
  have r1 : q + 1 ≠ 0 := by linarith
  have r2 : 2 * q + 1 ≠ 0 := by linarith
  set δ : ℝ := (3 * q + 2) / (q * (2 * q + 1)) with hδ
  set c : ℝ := 2 * (q + 1) * κ / (q * (2 * q + 1)) with hc
  set β : ℝ := (2 * q + 1) / (q + 1) with hβ
  set a : ℝ := q * β - δ with ha
  set t : ℝ := q * g / (q + 1) with ht
  have f1 : δ ^ 2 + c ^ 2 = 1 := by rw [hδ, hc]; field_simp; grind
  have f2 : a * δ - c ^ 2 = β := by rw [ha, hδ, hc, hβ]; field_simp; grind
  have f3 : t ^ 2 / β = q ^ 2 / (2 * q + 1) * β := by rw [ht, hβ]; field_simp; grind
  have hβ0 : β ≠ 0 := div_ne_zero r2 r1
  have hβ' : (β : ℂ) ≠ 0 := by exact_mod_cast hβ0
  have f2' : (a : ℂ) * δ - (c : ℂ) ^ 2 = β := by exact_mod_cast f2
  obtain ⟨A, X, Y, h1, h2⟩ := example_config (P := !![(a : ℂ), c; c, δ]) (Q := !![(t : ℂ), 0; 0, 0])
    (R := !![(β : ℂ), 0; 0, 1]) (P' := !![(δ / β : ℂ), -c / β; -c / β, a / β])
    (R' := !![(β : ℂ)⁻¹, 0; 0, 1]) hm hmM hq
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> grind)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [hβ'])
    (by
      rw [isHermitian_fromBlocks_iff]
      refine ⟨?_, rfl, by simp, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp)
    (by
      refine psd_two (a := 2 / ((2 * q + 1) * (q + 1))) (b := 2 * q - 2)
        (Sum.elim ![(κ : ℂ), (q : ℂ) + 1] ![-(g : ℂ) * κ, 0]) (Sum.elim ![0, 0] ![0, 1])
        (by positivity) (by linarith) ?_
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, fromBlocks, vecMulVec_apply, Matrix.one_apply, ha, hδ, hc, hβ, ht] <;>
        field_simp <;> grind)
  refine ⟨A, X, Y, δ, -c, h1, by linarith [neg_sq c], h2.trans ?_⟩
  have f3' : (t : ℂ) ^ 2 / β = (q : ℂ) ^ 2 / (2 * q + 1) * β := by exact_mod_cast f3
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> field_simp at f3' ⊢ <;> grind

lemma ex_num_large {m M q : ℝ} (hm : 0 < m) (hmM : m < M) (hq : q = (m + M) / (2 * √(m * M))) (hq2 : 2 ≤ q) :
    ∃ (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (X Y : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℂ),
      Admissible m M LinearMap.id A X Y ∧ (Gam LinearMap.id A X Y) 0 0 = ((q + 1) / 4 : ℝ) := by
  obtain ⟨e, he⟩ : ∃ t : ℝ, t ^ 2 = q + 1 := ⟨√(q + 1), Real.sq_sqrt (by linarith)⟩
  obtain ⟨f, hf⟩ : ∃ t : ℝ, t ^ 2 = q - 2 := ⟨√(q - 2), Real.sq_sqrt (by linarith)⟩
  have he' : (e : ℂ) ^ 2 = (q : ℂ) + 1 := by exact_mod_cast he
  have hf' : (f : ℂ) ^ 2 = (q : ℂ) - 2 := by exact_mod_cast hf
  obtain ⟨A, X, Y, h1, h2⟩ := example_config (P := !![(q : ℂ), e * f; e * f, q - 1]) (Q := !![(e : ℂ), 0; (f : ℂ), 0])
    (R := !![2, 0; 0, 1]) (P' := !![((q : ℂ) - 1) / 2, -(e * f) / 2; -(e * f) / 2, q / 2])
    (R' := !![1 / 2, 0; 0, 1]) hm hmM hq
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> grind)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    (by
      rw [isHermitian_fromBlocks_iff]
      refine ⟨?_, rfl, by simp, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp)
    (by
      refine psd_two (a := 2) (b := 2 * q - 2)
        (Sum.elim ![0, 1] ![-(f : ℂ), 0]) (Sum.elim ![0, 0] ![0, 1]) (by norm_num) (by linarith) ?_
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, fromBlocks, vecMulVec_apply, Matrix.one_apply] <;> grind)
  refine ⟨A, X, Y, h1, ?_⟩
  rw [h2]
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  grind

/-! ### Main theorems -/

/-- all norms `‖Φ(X*AY) Φ(Y*AY)⁻¹ Φ(Y*AX) Φ(X*AX)⁻¹‖` for `m ≤ A ≤ M`, isometries `X, Y` with orthogonal
ranges and unital 2-positive `Φ`, in all finite dimensions -/
def normValues (m M : ℝ) : Set ℝ :=
  {c | ∃ (h d k : Type) (_ : Fintype h) (_ : DecidableEq h) (_ : Fintype d) (_ : DecidableEq d)
    (_ : Fintype k) (_ : DecidableEq k) (A : Matrix h h ℂ) (X Y : Matrix h d ℂ)
    (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix k k ℂ), Admissible m M Φ A X Y ∧ c = opNorm (Gam Φ A X Y)}

/-- all numbers `|⟨u, Γ u⟩|` with `u` a unit vector, for the same matrices `Γ` -/
def radiusValues (m M : ℝ) : Set ℝ :=
  {c | ∃ (h d k : Type) (_ : Fintype h) (_ : DecidableEq h) (_ : Fintype d) (_ : DecidableEq d)
    (_ : Fintype k) (_ : DecidableEq k) (A : Matrix h h ℂ) (X Y : Matrix h d ℂ)
    (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix k k ℂ) (u : k → ℂ), Admissible m M Φ A X Y ∧ star u ⬝ᵥ u = 1 ∧
      c = ‖star u ⬝ᵥ (Gam Φ A X Y *ᵥ u)‖}

/-- the sharp constant for the norm -/
def sharpNorm (m M : ℝ) : ℝ :=
  if M + m ≤ (1 + √5) * √(m * M) then ((M - m) / (M + m)) ^ 2
  else (M + m) ^ 2 / (4 * √(m * M) * (M + m + √(m * M)))

/-- the sharp constant for the numerical radius -/
def sharpRadius (m M : ℝ) : ℝ :=
  if M + m ≤ 4 * √(m * M) then ((M - m) / (M + m)) ^ 2 else (M + m + 2 * √(m * M)) / (8 * √(m * M))

lemma cN_eq {m M : ℝ} (hm : 0 < m) (hmM : m < M) : cN ((m + M) / (2 * √(m * M))) = sharpNorm m M := by
  have hM : 0 < M := hm.trans hmM
  have hs0 : 0 < √(m * M) := Real.sqrt_pos.2 (mul_pos hm hM)
  have hs2 : √(m * M) ^ 2 = m * M := Real.sq_sqrt (mul_pos hm hM).le
  unfold cN sharpNorm
  set s := √(m * M)
  have hiff : (m + M) / (2 * s) ≤ (1 + √5) / 2 ↔ M + m ≤ (1 + √5) * s := by
    rw [div_le_iff₀ (by positivity)]; constructor <;> intro h <;> linarith
  by_cases h : M + m ≤ (1 + √5) * s
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h]; field_simp; rw [hs2]; ring
  · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h]; field_simp; ring

lemma cK_eq {m M : ℝ} (hm : 0 < m) (hmM : m < M) : cK ((m + M) / (2 * √(m * M))) = sharpRadius m M := by
  have hM : 0 < M := hm.trans hmM
  have hs0 : 0 < √(m * M) := Real.sqrt_pos.2 (mul_pos hm hM)
  have hs2 : √(m * M) ^ 2 = m * M := Real.sq_sqrt (mul_pos hm hM).le
  unfold cK sharpRadius
  set s := √(m * M)
  have hiff : (m + M) / (2 * s) ≤ 2 ↔ M + m ≤ 4 * s := by
    rw [div_le_iff₀ (by positivity)]; constructor <;> intro h <;> linarith
  by_cases h : M + m ≤ 4 * s
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h]; field_simp; rw [hs2]; ring
  · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h]; field_simp; ring

/-- **Sharp constant for the operator norm.** -/
theorem norm_sharp {m M : ℝ} (hm : 0 < m) (hmM : m < M) : IsGreatest (normValues m M) (sharpNorm m M) := by
  have hq1 := q_gt_one hm hmM
  constructor
  · rw [← cN_eq hm hmM]
    set q := (m + M) / (2 * √(m * M)) with hq
    have hpos := cN_pos hq1
    obtain ⟨A, X, Y, H, x, hx, hv⟩ : ∃ (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
        (X Y : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℂ), Admissible m M LinearMap.id A X Y ∧
        ∃ x : Fin 2 → ℂ, star x ⬝ᵥ x = 1 ∧ star (Gam LinearMap.id A X Y *ᵥ x) ⬝ᵥ (Gam LinearMap.id A X Y *ᵥ x)
          = ((cN q ^ 2 : ℝ) : ℂ) := by
      by_cases hc : q ≤ (1 + √5) / 2
      · obtain ⟨A, X, Y, H, hG⟩ := ex_small hm hmM hq hq1
        refine ⟨A, X, Y, H, ![1, 0], by simp [dotProduct, Fin.sum_univ_two], ?_⟩
        rw [hG, cN, ite_eq_left hc]
        simp [dotProduct, Fin.sum_univ_two, Matrix.mulVec]
        ring
      · have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
        have h6 := Real.sqrt_nonneg 5
        push Not at hc
        obtain ⟨A, X, Y, x, y, H, hxy, hG⟩ := ex_norm_large hm hmM hq hq1 (by nlinarith)
        have hxy' : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 = 1 := by exact_mod_cast hxy
        refine ⟨A, X, Y, H, ![(x : ℂ), y], ?_, ?_⟩
        · simp [dotProduct, Fin.sum_univ_two]; linear_combination hxy'
        · rw [hG, cN, ite_eq_right (not_le.2 hc)]
          generalize q ^ 2 / (2 * q + 1) = C
          simp [dotProduct, Fin.sum_univ_two, Matrix.mulVec, Matrix.smul_apply]
          linear_combination (C : ℂ) ^ 2 * ((x : ℂ) ^ 2 + y ^ 2 + 1) * hxy'
    exact ⟨_, _, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      A, X, Y, LinearMap.id, H, le_antisymm (le_opNorm _ x hx hpos.le hv) (norm_upper hm hmM H)⟩
  · rintro c ⟨h, d, k, _, _, _, _, _, _, A, X, Y, Φ, H, rfl⟩
    rw [← cN_eq hm hmM]
    exact norm_upper hm hmM H

/-- an extremal example for the numerical radius with a positive diagonal entry -/
lemma ex_radius {m M : ℝ} (hm : 0 < m) (hmM : m < M) :
    ∃ (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (X Y : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℂ),
      Admissible m M LinearMap.id A X Y ∧ (Gam LinearMap.id A X Y) 0 0 = (sharpRadius m M : ℂ) := by
  rw [← cK_eq hm hmM]
  have hq1 := q_gt_one hm hmM
  by_cases hc : (m + M) / (2 * √(m * M)) ≤ 2
  · obtain ⟨A, X, Y, H, hG⟩ := ex_small hm hmM rfl hq1
    exact ⟨A, X, Y, H, by rw [hG, cK, ite_eq_left hc]; simp⟩
  · obtain ⟨A, X, Y, H, hG⟩ := ex_num_large hm hmM rfl (not_le.1 hc).le
    exact ⟨A, X, Y, H, by rw [hG, cK, ite_eq_right hc]⟩

lemma form_single (T : Matrix (Fin 2) (Fin 2) ℂ) : star ![(1 : ℂ), 0] ⬝ᵥ (T *ᵥ ![1, 0]) = T 0 0 := by
  simp [dotProduct, Fin.sum_univ_two, Matrix.mulVec]

/-- **Sharp constant for the numerical radius.** -/
theorem radius_sharp {m M : ℝ} (hm : 0 < m) (hmM : m < M) : IsGreatest (radiusValues m M) (sharpRadius m M) := by
  constructor
  · obtain ⟨A, X, Y, H, hG⟩ := ex_radius hm hmM
    refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      A, X, Y, LinearMap.id, ![1, 0], H, by simp [dotProduct, Fin.sum_univ_two], ?_⟩
    rw [form_single, hG, Complex.norm_real, Real.norm_of_nonneg]
    rw [← cK_eq hm hmM]; exact (cK_pos (q_gt_one hm hmM)).le
  · rintro c ⟨h, d, k, _, _, _, _, _, _, A, X, Y, Φ, u, H, hu, rfl⟩
    rw [← cK_eq hm hmM]
    exact num_upper hm hmM H u hu

lemma lin_lt_norm {m M : ℝ} (hm : 0 < m) (hmM : m < M) (h : ¬ M + m ≤ (1 + √5) * √(m * M)) :
    ((M - m) / (M + m)) ^ 2 < sharpNorm m M := by
  have hM : 0 < M := hm.trans hmM
  have hs0 : 0 < √(m * M) := Real.sqrt_pos.2 (mul_pos hm hM)
  have hs2 : √(m * M) ^ 2 = m * M := Real.sq_sqrt (mul_pos hm hM).le
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h6 := Real.sqrt_nonneg 5
  unfold sharpNorm
  rw [ite_eq_right h]
  set s := √(m * M)
  push Not at h
  have h1 : (M - m) ^ 2 = (M + m) ^ 2 - 4 * s ^ 2 := by rw [hs2]; ring
  have h7 : 0 < (M + m) ^ 2 - 2 * s * (M + m) - 4 * s ^ 2 := by
    nlinarith [mul_pos (sub_pos.2 h) (show 0 < M + m - s + √5 * s by nlinarith)]
  rw [div_pow, h1, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos h7 h7]

lemma lin_lt_radius {m M : ℝ} (hm : 0 < m) (hmM : m < M) (h : ¬ M + m ≤ 4 * √(m * M)) :
    ((M - m) / (M + m)) ^ 2 < sharpRadius m M := by
  have hM : 0 < M := hm.trans hmM
  have hs0 : 0 < √(m * M) := Real.sqrt_pos.2 (mul_pos hm hM)
  have hs2 : √(m * M) ^ 2 = m * M := Real.sq_sqrt (mul_pos hm hM).le
  unfold sharpRadius
  rw [ite_eq_right h]
  set s := √(m * M)
  push Not at h
  have h1 : (M - m) ^ 2 = (M + m) ^ 2 - 4 * s ^ 2 := by rw [hs2]; ring
  rw [div_pow, h1, div_lt_div_iff₀ (by positivity) (by positivity)]
  have h2 := mul_pos (mul_pos (sub_pos.2 h) (sub_pos.2 h)) (show 0 < M + m + 2 * s by positivity)
  nlinarith

/-- **Lin's constant is right exactly up to the golden ratio.** -/
theorem lin_norm_iff {m M : ℝ} (hm : 0 < m) (hmM : m < M) :
    (∀ c ∈ normValues m M, c ≤ ((M - m) / (M + m)) ^ 2) ↔ M + m ≤ (1 + √5) * √(m * M) := by
  constructor
  · intro H
    by_contra h
    exact absurd (H _ (norm_sharp hm hmM).1) (not_le.2 (lin_lt_norm hm hmM h))
  · intro h c hc
    have := (norm_sharp hm hmM).2 hc
    rwa [sharpNorm, ite_eq_left h] at this

/-- **The real part version** `½(Γ + Γ*) ≤ ((M-m)/(M+m))²` holds for all data exactly when `M + m ≤ 4√(mM)`. -/
theorem lin_real_part_iff {m M : ℝ} (hm : 0 < m) (hmM : m < M) :
    (∀ (h d k : Type) (_ : Fintype h) (_ : DecidableEq h) (_ : Fintype d) (_ : DecidableEq d)
      (_ : Fintype k) (_ : DecidableEq k) (A : Matrix h h ℂ) (X Y : Matrix h d ℂ)
      (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix k k ℂ), Admissible m M Φ A X Y →
        ((((M - m) / (M + m)) ^ 2 : ℝ) • (1 : Matrix k k ℂ)
          - (1 / 2 : ℝ) • (Gam Φ A X Y + (Gam Φ A X Y)ᴴ)).PosSemidef) ↔ M + m ≤ 4 * √(m * M) := by
  constructor
  · intro H
    by_contra h
    obtain ⟨A, X, Y, Had, hG⟩ := ex_radius hm hmM
    have h1 := (H _ _ _ inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      A X Y LinearMap.id Had).diag_nonneg (i := 0)
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.add_apply, conjTranspose_apply, hG,
      Complex.star_def, Complex.conj_ofReal, Matrix.one_apply_eq, Complex.real_smul, Complex.real_smul] at h1
    have h2 : 0 ≤ ((M - m) / (M + m)) ^ 2 * 1 - 1 / 2 * (sharpRadius m M + sharpRadius m M) := by exact_mod_cast h1
    have h3 := lin_lt_radius hm hmM h
    linarith
  · intro h hh d k _ _ _ _ _ _ A X Y Φ Had
    obtain ⟨h1, h2⟩ := admissible_blocks Had
    have h3 := (blocks_bound hm hmM h1 h2).2 1 (by simp)
    rw [cK_eq hm hmM, sharpRadius, ite_eq_left h] at h3
    apply psd_of_smul (c := 2) (by norm_num)
    convert h3 using 1
    simp only [Gam, star_one, one_smul]
    rw [← Complex.coe_smul, ← Complex.coe_smul]
    push_cast
    module

/-- **Two-sided bound for the real part.** `-c ≤ ½(Γ + Γ*) ≤ c` with `c = sharpRadius m M`. -/
theorem real_part_bound {m M : ℝ} (hm : 0 < m) (hmM : m < M) {Φ : Matrix d d ℂ →ₗ[ℂ] Matrix k k ℂ}
    {A : Matrix h h ℂ} {X Y : Matrix h d ℂ} (H : Admissible m M Φ A X Y) :
    ((sharpRadius m M : ℂ) • (1 : Matrix k k ℂ) - (1 / 2 : ℂ) • (Gam Φ A X Y + (Gam Φ A X Y)ᴴ)).PosSemidef ∧
    ((sharpRadius m M : ℂ) • (1 : Matrix k k ℂ) + (1 / 2 : ℂ) • (Gam Φ A X Y + (Gam Φ A X Y)ᴴ)).PosSemidef := by
  obtain ⟨h1, h2⟩ := admissible_blocks H
  have h3 := (blocks_bound hm hmM h1 h2).2
  rw [cK_eq hm hmM] at h3
  constructor
  · apply psd_of_smul (c := 2) (by norm_num)
    convert h3 1 (by simp) using 1
    simp only [Gam, star_one, one_smul]
    push_cast
    module
  · apply psd_of_smul (c := 2) (by norm_num)
    convert h3 (-1) (by simp) using 1
    simp only [Gam, star_neg, star_one, neg_smul, one_smul]
    push_cast
    module

/-! ### Partial isometries -/

/-- a map with two Kraus operators -/
def kraus (K₁ K₂ : Matrix h k ℂ) : Matrix h h ℂ →ₗ[ℂ] Matrix k k ℂ where
  toFun Z := K₁ᴴ * Z * K₁ + K₂ᴴ * Z * K₂
  map_add' Z W := by simp only [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c Z := by simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, RingHom.id_apply]

lemma kraus_two_pos {K₁ K₂ : Matrix h k ℂ} (hK : K₁ᴴ * K₁ + K₂ᴴ * K₂ = 1) : IsUnitalTwoPositive (kraus K₁ K₂) where
  map_one := by change K₁ᴴ * (1 : Matrix h h ℂ) * K₁ + K₂ᴴ * (1 : Matrix h h ℂ) * K₂ = 1; rw [Matrix.mul_one, Matrix.mul_one, hK]
  two_pos A B C D H := by
    have h1 := (H.conjTranspose_mul_mul_same (fromBlocks K₁ 0 0 K₁)).add
      (H.conjTranspose_mul_mul_same (fromBlocks K₂ 0 0 K₂))
    convert h1 using 1
    simp [kraus, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_add]

/-- **With partial isometries, as in the original wording, no bound in terms of `m` and `M` exists.** -/
theorem partial_isometries_unbounded {m M : ℝ} (hm : 0 < m) (hmM : m < M) (K : ℝ) :
    ∃ (A X Y : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
      (Φ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ),
      (A - (m : ℂ) • 1).PosSemidef ∧ ((M : ℂ) • 1 - A).PosSemidef ∧ X * Xᴴ * X = X ∧ Y * Yᴴ * Y = Y ∧ Xᴴ * Y = 0 ∧
      IsUnitalTwoPositive Φ ∧ IsUnit (Φ (Xᴴ * A * X)).det ∧ IsUnit (Φ (Yᴴ * A * Y)).det ∧
      K < opNorm (Gam Φ A X Y) := by
  have hM : 0 < M := hm.trans hmM
  -- `A = [p, t; t, p] ⊕ m ⊕ m` with `p = (m+M)/2`, `t = (M-m)/2`
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (m + M) / 2 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (M - m) / 2 := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; positivity
  have ht0 : 0 < t := by rw [ht]; linarith
  have hc0 : 0 < t ^ 2 / p ^ 2 := by positivity
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = max 1 (K / (t ^ 2 / p ^ 2) + 1) := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := hN ▸ le_max_left _ _
  have hNK : K < t ^ 2 / p ^ 2 * N := by
    have : K / (t ^ 2 / p ^ 2) < N := lt_of_lt_of_le (lt_add_one _) (hN ▸ le_max_right _ _)
    rwa [div_lt_iff₀' hc0] at this
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = N⁻¹ := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε1 : ε ≤ 1 := by rw [hε]; exact inv_le_one_of_one_le₀ hN1
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r ^ 2 = 1 / 2 := ⟨√(1 / 2), Real.sq_sqrt (by norm_num)⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w ^ 2 = 1 - 3 * ε ^ 2 / 8 := ⟨_, Real.sq_sqrt (by nlinarith)⟩
  have hr' : (r : ℂ) ^ 2 = 1 / 2 := by
    have := congrArg Complex.ofReal hr; push_cast at this; exact this
  have c2 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
  have hw' : (w : ℂ) ^ 2 = 1 - 3 * (ε : ℂ) ^ 2 / 8 := by exact_mod_cast hw
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε0.ne'
  have hpm : (p : ℂ) = (m + M) / 2 := by exact_mod_cast hp
  have htm : (t : ℂ) = (M - m) / 2 := by exact_mod_cast ht
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  let L : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, 0; 1 / 2, (ε : ℂ) / 2]
  let G : Matrix (Fin 2) (Fin 2) ℂ := !![(r : ℂ), -(ε : ℂ) * r / 2; 0, w]
  let P : Matrix (Fin 2) (Fin 2) ℂ := !![(p : ℂ), 0; 0, m]
  let Q : Matrix (Fin 2) (Fin 2) ℂ := !![(t : ℂ), 0; 0, 0]
  let A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := fromBlocks P Q Qᴴ P
  let X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := fromBlocks 1 0 0 0
  let Y : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := fromBlocks 0 0 1 0
  have hA : A.IsHermitian := by
    rw [isHermitian_fromBlocks_iff]
    refine ⟨?_, rfl, by simp, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [P]
  obtain ⟨b1, b2⟩ := bounds_of_W hmM hA (by
    have : (((m + M : ℝ) : ℂ) • A - A * A - ((m * M : ℝ) : ℂ) • 1) = 0 := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [A, P, Q, Matrix.mul_apply, fromBlocks, Matrix.one_apply] <;> grind
    rw [this]; exact Matrix.PosSemidef.zero)
  have k1 : ∀ Z : Matrix (Fin 2) (Fin 2) ℂ, kraus (fromRows L 0) (fromRows 0 G) (fromBlocks Z 0 0 0) = Lᴴ * Z * L := by
    intro Z
    simp [kraus, conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.mul_assoc, fromBlocks_mul_fromRows,
      fromCols_mul_fromRows]
  have eXX : Xᴴ * A * X = fromBlocks P 0 0 0 := by simp [X, A, fromBlocks_conjTranspose, fromBlocks_multiply]
  have eXY : Xᴴ * A * Y = fromBlocks Q 0 0 0 := by simp [X, Y, A, fromBlocks_conjTranspose, fromBlocks_multiply]
  have eYX : Yᴴ * A * X = fromBlocks Qᴴ 0 0 0 := by simp [X, Y, A, fromBlocks_conjTranspose, fromBlocks_multiply]
  have eYY : Yᴴ * A * Y = fromBlocks P 0 0 0 := by simp [Y, A, fromBlocks_conjTranspose, fromBlocks_multiply]
  let J : Matrix (Fin 2) (Fin 2) ℂ := !![4 / (p : ℂ), -4 / (p * ε); -4 / (p * ε), 4 * (p + m) / (p * m * ε ^ 2)]
  have hJ : Lᴴ * P * L * J = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [c2, L, P, J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> field_simp <;> ring
  have hu : IsUnit (Lᴴ * P * L).det := by
    have := congrArg Matrix.det hJ
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact IsUnit.of_mul_eq_one _ this
  refine ⟨A, X, Y, kraus (fromRows L 0) (fromRows 0 G), b1, b2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [X, fromBlocks_conjTranspose, fromBlocks_multiply]
  · simp [Y, fromBlocks_conjTranspose, fromBlocks_multiply]
  · simp [X, Y, fromBlocks_conjTranspose, fromBlocks_multiply]
  · apply kraus_two_pos
    simp only [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows, conjTranspose_zero,
      Matrix.zero_mul, add_zero, zero_add]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [c2, L, G, Matrix.mul_apply, Fin.sum_univ_two] <;> grind
  · rw [eXX, k1]; exact hu
  · rw [eYY, k1]; exact hu
  · have hG : Gam (kraus (fromRows L 0) (fromRows 0 G)) A X Y
        = !![(t : ℂ) ^ 2 / p ^ 2, -((t : ℂ) ^ 2 / p ^ 2 / ε); 0, 0] := by
      unfold Gam
      rw [eXX, eXY, eYX, eYY, k1, k1, k1, Matrix.inv_eq_right_inv hJ]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [c2, L, Q, J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> field_simp <;> ring
    refine lt_of_lt_of_le hNK (le_opNorm _ ![0, 1] (by simp [dotProduct, Fin.sum_univ_two]) (by positivity) ?_)
    rw [hG, show N = ε⁻¹ by rw [hε, inv_inv]]
    simp [dotProduct, Fin.sum_univ_two, Matrix.mulVec]
    field_simp

/-! ### An integer example -/

/-- The covariance matrix `[3,2,2; 2,2,1; 2,1,2]`, split as `2 + 1`. -/
def B3 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ :=
  fromBlocks !![3, 2; 2, 2] !![2; 1] !![2, 1] !![2]

/-- `3 - 2√2 ≤ B3 ≤ 3 + 2√2`, the round-trip matrix is `[1, -1/2; 1/2, -1/4]`, and it sends `(2, -1)` to `(5/2, 5/4)`. -/
theorem example_integer :
    (B3 - ((3 - 2 * √2 : ℝ) : ℂ) • 1).PosSemidef ∧ (((3 + 2 * √2 : ℝ) : ℂ) • 1 - B3).PosSemidef ∧
    (!![2; 1] : Matrix (Fin 2) (Fin 1) ℂ) * (!![2] : Matrix (Fin 1) (Fin 1) ℂ)⁻¹ * (!![2, 1] : Matrix (Fin 1) (Fin 2) ℂ)
      * (!![3, 2; 2, 2] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = !![1, -1 / 2; 1 / 2, -1 / 4] ∧
    (!![1, -1 / 2; 1 / 2, -1 / 4] : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![2, -1] = ![5 / 2, 5 / 4] := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have hH : B3.IsHermitian := by
    rw [B3, isHermitian_fromBlocks_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp
  obtain ⟨b1, b2⟩ := bounds_of_W (m := 3 - 2 * √2) (M := 3 + 2 * √2) (by linarith) hH (by
    rw [show 3 - 2 * √2 + (3 + 2 * √2) = 6 by ring, show (3 - 2 * √2) * (3 + 2 * √2) = 1 by nlinarith]
    refine psd_two (a := 2) (b := 0) (Sum.elim ![0, 1] ![-1]) 0 (by norm_num) le_rfl ?_
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [B3, Matrix.mul_apply, fromBlocks, vecMulVec_apply, Matrix.one_apply, Fin.sum_univ_two] <;> norm_num)
  refine ⟨b1, b2, ?_, ?_⟩
  · rw [show (!![2] : Matrix (Fin 1) (Fin 1) ℂ)⁻¹ = !![1 / 2] from Matrix.inv_eq_right_inv (by
        ext i j; fin_cases i; fin_cases j; simp),
      show (!![3, 2; 2, 2] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = !![1, -1; -1, 3 / 2] from Matrix.inv_eq_right_inv (by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> norm_num
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

end
end OAMD.Wielandt
