import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hermitian Toeplitz determinants of convex functions and of starlike functions of order 1/2

For a normalised function `f(z) = z + a₂z² + …` on the unit disc, `herm q f` is the Hermitian
Toeplitz matrix of order `q` with first row `a₁, …, a_q`.

* `bounds`: if `f` is starlike of order 1/2 or convex, then `0 ≤ det ≤ 1`, for every `q`.
* `conjecture`: the same, and for `q ≥ 2` every number in `[0,1]` is a value of the determinant.
* `upper_iff`: the determinant is 1 exactly when `a₂ = ⋯ = a_q = 0`.

Steps: Hadamard's inequality for positive semidefinite matrices (`det_mem`) and its case of equality
(`det_diag`); Jack's lemma (`jack`); `Re f(z)/z > 1/2` for starlike functions of order 1/2
(`starlike_re`); convex functions are starlike of order 1/2 (`convex_starlike`); the matrix is
positive semidefinite (`herm_posSemidef`).
-/

open Matrix ComplexOrder Metric Set Filter Topology

noncomputable section

namespace OAMD.Toeplitz

/-- Hadamard's inequality: a positive semidefinite matrix has determinant between 0 and the product
of its diagonal. -/
lemma det_mem (n : ℕ) : ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
    0 ≤ A.det ∧ A.det ≤ ∏ i, A i i := by
  induction n with
  | zero => intro A _; simp
  | succ n ih =>
    intro A hA
    let e : Fin 1 ⊕ Fin n ≃ Fin (n+1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
    set P : Matrix (Fin 1) (Fin 1) ℂ := fun i j => A (e (.inl i)) (e (.inl j)) with hP
    set B : Matrix (Fin 1) (Fin n) ℂ := fun i j => A (e (.inl i)) (e (.inr j)) with hB
    set D : Matrix (Fin n) (Fin n) ℂ := fun i j => A (e (.inr i)) (e (.inr j)) with hD
    have hAe : A.submatrix e e = fromBlocks P B Bᴴ D := by
      ext i j
      rcases i with i | i <;> rcases j with j | j
      · rfl
      · rfl
      ·         exact (hA.isHermitian.apply _ _).symm
      · rfl
    have hdet : A.det = (fromBlocks P B Bᴴ D).det := by
      rw [← hAe, det_submatrix_equiv_self]
    have hprod : ∏ i, A i i = P 0 0 * ∏ i, D i i := by
      rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
      simp [hP, hD]
    have hblock : (fromBlocks P B Bᴴ D).PosSemidef := by
      rw [← hAe]; exact hA.submatrix e
    have hDpsd : D.PosSemidef := hA.submatrix (fun i => e (.inr i))
    have h00 : 0 ≤ P 0 0 := hA.diag_nonneg
    have hDprod : 0 ≤ ∏ i, D i i := Finset.prod_nonneg fun i _ => hDpsd.diag_nonneg
    rcases h00.eq_or_lt with h0 | hpos
    · -- the first diagonal entry vanishes
      have hz : A.det = 0 := by
        have hx := (hA.dotProduct_mulVec_zero_iff (x := Pi.single (e (.inl 0)) 1)).1 (by
          simp [← hP]
          exact h0.symm)
        by_contra hne
        have := Matrix.eq_zero_of_mulVec_eq_zero hne hx
        have h1 := congrFun this (e (.inl 0))
        simp at h1
      rw [hz, hprod, ← h0]; simp
    · have hPd : P.PosDef := by
        have : P = Matrix.diagonal (fun _ => P 0 0) := by
          ext i j; fin_cases i; fin_cases j; simp
        rw [this]
        exact PosDef.diagonal (fun _ => hpos)
      have : Invertible P := hPd.isUnit.invertible
      have hS : (D - Bᴴ * P⁻¹ * B).PosSemidef := (hPd.fromBlocks₁₁ B D).1 hblock
      obtain ⟨h1, h2⟩ := ih _ hS
      have hd : A.det = P 0 0 * (D - Bᴴ * P⁻¹ * B).det := by
        rw [hdet, det_fromBlocks₁₁, invOf_eq_nonsing_inv, Matrix.det_fin_one]
      have hK : (Bᴴ * P⁻¹ * B).PosSemidef := hPd.inv.posSemidef.conjTranspose_mul_mul_same B
      have h3 : ∏ i, (D - Bᴴ * P⁻¹ * B) i i ≤ ∏ i, D i i := by
        refine Finset.prod_le_prod₀ (fun i _ => hS.diag_nonneg) (fun i _ => ?_)
        change D i i - (Bᴴ * P⁻¹ * B) i i ≤ D i i
        exact sub_le_self _ hK.diag_nonneg
      rw [hd, hprod]
      exact ⟨mul_nonneg h00 h1, mul_le_mul_of_nonneg_left (h2.trans h3) h00⟩


/-- One-sided derivative test. -/
lemma deriv_nonpos {h : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt h d 0) (h0 : h 0 = 0)
    (hle : ∀ᶠ t in 𝓝[>] (0:ℝ), h t ≤ 0) : d ≤ 0 := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono 0 (fun t (ht : t ∈ Ioi (0:ℝ)) => (ne_of_gt ht : t ≠ 0)))
  refine le_of_tendsto h1 ?_
  filter_upwards [hle, self_mem_nhdsWithin] with t ht ht0
  have : (0:ℝ) < t := ht0
  simp only [slope, vsub_eq_sub, sub_zero, h0, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 this.le) ht

/-- Boundary form of the Schwarz lemma. -/
lemma boundary {ψ : ℂ → ℂ} {m : ℂ} (hd : HasDerivAt ψ m 1) (h1 : ψ 1 = 1)
    (hle : ∀ ζ : ℂ, ‖ζ‖ < 1 → ‖ψ ζ‖ ≤ ‖ζ‖) : m.im = 0 ∧ 1 ≤ m.re := by
  have key : ∀ v : ℂ, v.re < 0 → (m * v).re ≤ v.re := by
    intro v hv
    have hl : HasDerivAt (fun t : ℝ => (1:ℂ) + t * v) v 0 := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const v).const_add (1:ℂ)
      simpa using this
    have hψ : HasDerivAt (fun t : ℝ => ψ ((1:ℂ) + t * v)) (m * v) 0 := by
      have h2 : HasDerivAt ψ m ((fun t : ℝ => (1:ℂ) + t * v) 0) := by simpa using hd
      exact h2.comp (0:ℝ) hl
    have hsq : ∀ {u : ℝ → ℂ} {u' : ℂ}, HasDerivAt u u' 0 → u 0 = 1 →
        HasDerivAt (fun t => (u t).re ^ 2 + (u t).im ^ 2) (2 * u'.re) 0 := by
      intro u u' hu hu0
      have hr : HasDerivAt (fun t => (u t).re) u'.re 0 :=
        (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) hu)
      have hi : HasDerivAt (fun t => (u t).im) u'.im 0 :=
        (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) hu)
      have h9 : HasDerivAt (fun t => (u t).re ^ 2 + (u t).im ^ 2) _ 0 := (hr.pow 2).add (hi.pow 2)
      exact h9.congr_deriv (by simp [hu0])
    have hH := (hsq hψ (by simpa using h1)).sub (hsq hl (by simp))
    have hn : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      intro z; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hlt : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ‖(1:ℂ) + t * v‖ < 1 := by
      have hv0 : 0 < v.re ^ 2 + v.im ^ 2 := by nlinarith [sq_nonneg v.im]
      have : Ioo (0:ℝ) (-v.re / (v.re ^ 2 + v.im ^ 2)) ∈ 𝓝[>] (0:ℝ) :=
        Ioo_mem_nhdsGT (div_pos (by linarith) hv0)
      filter_upwards [this] with t ht
      have h3 : t * (v.re ^ 2 + v.im ^ 2) < -v.re := (lt_div_iff₀ hv0).1 ht.2
      have h4 : ‖(1:ℂ) + t * v‖ ^ 2 < 1 := by
        rw [← hn]
        simp only [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, Complex.add_im,
          Complex.one_im, Complex.im_ofReal_mul]
        nlinarith [ht.1, mul_lt_mul_of_pos_left h3 ht.1]
      nlinarith [norm_nonneg ((1:ℂ) + t * v)]
    have := deriv_nonpos hH (by simp [h1]) (by
      filter_upwards [hlt] with t ht
      simp only [Pi.sub_apply, hn]
      have := hle _ ht
      nlinarith [norm_nonneg (ψ ((1:ℂ) + t * v)), norm_nonneg ((1:ℂ) + t * v)])
    linarith
  have hre : ∀ s : ℝ, 1 - m.re - m.im * s ≤ 0 := by
    intro s
    have := key ⟨-1, s⟩ (by simp)
    simp only [Complex.mul_re] at this
    linarith
  constructor
  · by_contra hne
    have := hre ((1 - m.re - 1) / m.im)
    rw [mul_div_cancel₀ _ hne] at this
    linarith
  · have := hre 0
    linarith

/-- Jack's lemma, in the form of a first exit from the disc. -/
lemma jack {w : ℂ → ℂ} (hd : DifferentiableOn ℂ w (ball 0 1)) (h0 : w 0 = 0)
    (hne : ¬ ∀ z ∈ ball (0:ℂ) 1, ‖w z‖ < 1) :
    ∃ z ∈ ball (0:ℂ) 1, z ≠ 0 ∧ ‖w z‖ = 1 ∧ ∃ k : ℝ, 1 ≤ k ∧ z * deriv w z = k * w z := by
  push Not at hne
  obtain ⟨z1, hz1, hw1⟩ := hne
  have hz1' : ‖z1‖ < 1 := by simpa using hz1
  have hsub : closedBall (0:ℂ) ‖z1‖ ⊆ ball 0 1 := closedBall_subset_ball hz1'
  have hcont : ContinuousOn (fun z => ‖w z‖) (closedBall (0:ℂ) ‖z1‖) :=
    (hd.continuousOn.mono hsub).norm
  set K : Set ℂ := closedBall (0:ℂ) ‖z1‖ ∩ (fun z => ‖w z‖) ⁻¹' Ici 1 with hK
  have hKc : IsCompact K :=
    (isCompact_closedBall (0:ℂ) ‖z1‖).of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici) inter_subset_left
  obtain ⟨z, hzK, hzmin⟩ := hKc.exists_isMinOn ⟨z1, by simp [hK], hw1⟩ continuous_norm.continuousOn
  have hzle : ‖z‖ ≤ ‖z1‖ := by simpa using hzK.1
  have hzb : z ∈ ball (0:ℂ) 1 := hsub hzK.1
  have hwz : 1 ≤ ‖w z‖ := hzK.2
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [h0, norm_zero] at hwz; linarith
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hin : ∀ y : ℂ, ‖y‖ < ‖z‖ → ‖w y‖ < 1 := by
    intro y hy
    by_contra hcon
    have : y ∈ K := ⟨by simpa using (hy.le.trans hzle), not_lt.1 hcon⟩
    exact absurd (hzmin this) (not_le.2 hy)
  have hda : HasDerivAt w (deriv w z) z :=
    (hd.differentiableAt (isOpen_ball.mem_nhds hzb)).hasDerivAt
  -- the rescaled map
  have hschw : ∀ ζ : ℂ, ‖ζ‖ < 1 → ‖w (z * ζ)‖ ≤ ‖ζ‖ := by
    intro ζ hζ
    refine Complex.norm_le_norm_of_mapsTo_ball (f := fun ζ => w (z * ζ)) (R := 1) ?_ ?_ (by simp [h0]) hζ
    · refine hd.comp ((differentiable_id.const_mul z).differentiableOn) ?_
      intro ξ hξ
      have : ‖ξ‖ < 1 := by simpa using hξ
      have hz2 : ‖z‖ < 1 := by simpa using hzb
      simp only [id, mem_ball_zero_iff, norm_mul]
      nlinarith [norm_nonneg ξ]
    · intro ξ hξ
      have : ‖ξ‖ < 1 := by simpa using hξ
      have : ‖z * ξ‖ < ‖z‖ := by rw [norm_mul]; nlinarith
      simpa using (hin _ this).le
  have hnorm : ‖w z‖ = 1 := by
    refine le_antisymm ?_ hwz
    have hc : Tendsto (fun t : ℝ => ‖w (z * (t:ℂ))‖) (𝓝[<] 1) (𝓝 ‖w z‖) := by
      have h2 : ContinuousAt (fun t : ℝ => ‖w (z * (t:ℂ))‖) 1 := by
        have h3 : ContinuousAt w (z * ((1:ℝ):ℂ)) := by simpa using hda.continuousAt
        exact (ContinuousAt.comp (f := fun t : ℝ => z * (t:ℂ)) h3 (by fun_prop)).norm
      have := h2.tendsto
      simp only [Complex.ofReal_one, mul_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hc ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht
    have h4 : ‖(t:ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2
    exact (hschw _ h4).trans h4.le
  have hwne : w z ≠ 0 := by intro h; rw [h, norm_zero] at hnorm; norm_num at hnorm
  have hψ : HasDerivAt (fun ζ : ℂ => (w z)⁻¹ * w (z * ζ)) ((w z)⁻¹ * (deriv w z * z)) 1 := by
    have h5 : HasDerivAt w (deriv w z) ((fun ζ : ℂ => z * ζ) 1) := by simpa using hda
    have h6 : HasDerivAt (fun ζ : ℂ => z * ζ) z 1 := by simpa using (hasDerivAt_id (1:ℂ)).const_mul z
    exact (h5.comp (1:ℂ) h6).const_mul _
  obtain ⟨him, hre⟩ := boundary hψ (by simp [hwne]) (by
    intro ζ hζ
    rw [norm_mul, norm_inv, hnorm, inv_one, one_mul]; exact hschw ζ hζ)
  refine ⟨z, hzb, hz0, hnorm, _, hre, ?_⟩
  have h7 : (((w z)⁻¹ * (deriv w z * z)).re : ℂ) = (w z)⁻¹ * (deriv w z * z) :=
    Complex.ext (by simp) (by simpa using him.symm)
  rw [h7]; field_simp
/-- Equality in Hadamard's inequality, with positive diagonal: the matrix is diagonal. -/
lemma det_diag (n : ℕ) : ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef → (∀ i, 0 < A i i) →
    A.det = ∏ i, A i i → ∀ i j, i ≠ j → A i j = 0 := by
  induction n with
  | zero => intro A _ _ _ i; exact i.elim0
  | succ n ih =>
    intro A hA hpos' hdetA
    let e : Fin 1 ⊕ Fin n ≃ Fin (n+1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
    set P : Matrix (Fin 1) (Fin 1) ℂ := fun i j => A (e (.inl i)) (e (.inl j)) with hP
    set B : Matrix (Fin 1) (Fin n) ℂ := fun i j => A (e (.inl i)) (e (.inr j)) with hB
    set D : Matrix (Fin n) (Fin n) ℂ := fun i j => A (e (.inr i)) (e (.inr j)) with hD
    have hAe : A.submatrix e e = fromBlocks P B Bᴴ D := by
      ext i j
      rcases i with i | i <;> rcases j with j | j
      · rfl
      · rfl
      · exact (hA.isHermitian.apply _ _).symm
      · rfl
    have hdet : A.det = (fromBlocks P B Bᴴ D).det := by
      rw [← hAe, det_submatrix_equiv_self]
    have hprod : ∏ i, A i i = P 0 0 * ∏ i, D i i := by
      rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
      simp [hP, hD]
    have hblock : (fromBlocks P B Bᴴ D).PosSemidef := by
      rw [← hAe]; exact hA.submatrix e
    have hDpsd : D.PosSemidef := hA.submatrix (fun i => e (.inr i))
    have hpos : 0 < P 0 0 := hpos' _
    have hDpos : ∀ i, 0 < D i i := fun i => hpos' _
    have hPdiag : P = Matrix.diagonal (fun _ => P 0 0) := by
      ext i j; fin_cases i; fin_cases j; simp
    have hPd : P.PosDef := by
      rw [hPdiag]
      exact PosDef.diagonal (fun _ => hpos)
    have : Invertible P := hPd.isUnit.invertible
    have hS : (D - Bᴴ * P⁻¹ * B).PosSemidef := (hPd.fromBlocks₁₁ B D).1 hblock
    have hd : A.det = P 0 0 * (D - Bᴴ * P⁻¹ * B).det := by
      rw [hdet, det_fromBlocks₁₁, invOf_eq_nonsing_inv, Matrix.det_fin_one]
    have hle := (det_mem n _ hS).2
    have hinv : P⁻¹ = Matrix.of fun _ _ => (P 0 0)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply, hpos.ne']
    have hentry : ∀ i, (D - Bᴴ * P⁻¹ * B) i i = D i i - starRingEnd ℂ (B 0 i) * (P 0 0)⁻¹ * B 0 i := by
      intro i
      rw [Matrix.sub_apply, hinv]
      simp [Matrix.mul_apply]
    have hKn : ∀ i, 0 ≤ starRingEnd ℂ (B 0 i) * (P 0 0)⁻¹ * B 0 i := by
      intro i
      have h1 := (hPd.inv.posSemidef.conjTranspose_mul_mul_same B).diag_nonneg (i := i)
      have h2 : (Bᴴ * P⁻¹ * B) i i = starRingEnd ℂ (B 0 i) * (P 0 0)⁻¹ * B 0 i := by
        rw [hinv]; simp [Matrix.mul_apply]
      rwa [h2] at h1
    have hSD : ∀ i, (D - Bᴴ * P⁻¹ * B) i i ≤ D i i := fun i => by
      rw [hentry]; exact sub_le_self _ (hKn i)
    have hdS : (D - Bᴴ * P⁻¹ * B).det = ∏ i, D i i := by
      have : P 0 0 * (D - Bᴴ * P⁻¹ * B).det = P 0 0 * ∏ i, D i i := by rw [← hd, hdetA, hprod]
      exact mul_left_cancel₀ hpos.ne' this
    have hDprod : 0 < ∏ i, D i i := Finset.prod_pos fun i _ => hDpos i
    have hSeq : ∏ i, (D - Bᴴ * P⁻¹ * B) i i = ∏ i, D i i :=
      le_antisymm (Finset.prod_le_prod₀ (fun i _ => hS.diag_nonneg) fun i _ => hSD i) (hdS ▸ hle)
    have hSpos : ∀ i, 0 < (D - Bᴴ * P⁻¹ * B) i i := fun i =>
      lt_of_le_of_ne hS.diag_nonneg fun h => by
        have h0 : ∏ i, (D - Bᴴ * P⁻¹ * B) i i = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) h.symm
        exact hDprod.ne (h0.symm.trans hSeq)
    have hSii : ∀ i, (D - Bᴴ * P⁻¹ * B) i i = D i i := by
      by_contra hcon
      push Not at hcon
      obtain ⟨i, hi⟩ := hcon
      exact absurd hSeq (ne_of_lt (Finset.prod_lt_prod₀ (fun i _ => hSpos i) (fun i _ => hSD i)
        ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hSD i) hi⟩))
    have hB0 : ∀ i, B 0 i = 0 := by
      intro i
      have h1 := hSii i
      rw [hentry, sub_eq_self] at h1
      rcases mul_eq_zero.1 h1 with h2 | h2
      · rcases mul_eq_zero.1 h2 with h3 | h3
        · simpa using h3
        · exact absurd h3 (inv_ne_zero hpos.ne')
      · exact h2
    have hBz : B = 0 := by ext i j; fin_cases i; exact hB0 j
    have hDoff := ih D hDpsd hDpos (by rw [← hdS, hBz]; simp)
    intro i j hij
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    rcases i with i | i <;> rcases j with j | j
    · exact absurd (by rw [Subsingleton.elim i j]) hij
    · rw [Subsingleton.elim i 0]; exact hB0 j
    · rw [← hA.isHermitian.apply, Subsingleton.elim j 0]
      change star (B 0 i) = 0
      rw [hB0, star_zero]
    · exact hDoff i j fun h => hij (by rw [h])

/-- Starlike of order 1/2 (normalised). If `f z = 0` for some `z ≠ 0`, Lean's `x / 0 = 0`
makes the last condition fail, so `f z ≠ 0` is included. -/
def StarlikeHalf (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
    ∀ z ∈ ball (0:ℂ) 1, z ≠ 0 → 1 / 2 < (z * deriv f z / f z).re

/-- Convex univalent functions (normalised), by the usual analytic condition. -/
def ConvexFn (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
    ∀ z ∈ ball (0:ℂ) 1, deriv f z ≠ 0 ∧ 0 < (1 + z * deriv (deriv f) z / deriv f z).re

lemma half_aux {g : ℂ} (hg : g ≠ 0) : ‖1 - g⁻¹‖ ^ 2 * ‖g‖ ^ 2 = ‖g‖ ^ 2 + (1 - 2 * g.re) := by
  have h1 : (1 - g⁻¹) * g = g - 1 := by field_simp
  rw [← mul_pow, ← norm_mul, h1, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  ring

lemma half_lt {g : ℂ} (hg : g ≠ 0) (h : ‖1 - g⁻¹‖ < 1) : 1 / 2 < g.re := by
  have h1 := half_aux hg
  have h2 : 0 < ‖g‖ ^ 2 := by positivity
  have h3 : ‖1 - g⁻¹‖ ^ 2 < 1 := by nlinarith [norm_nonneg (1 - g⁻¹)]
  nlinarith

lemma half_eq {g : ℂ} (hg : g ≠ 0) (h : ‖1 - g⁻¹‖ = 1) : g.re = 1 / 2 := by
  have h1 := half_aux hg
  rw [h] at h1; linarith

lemma eq_mul_dslope {f : ℂ → ℂ} (h0 : f 0 = 0) : f = fun z => z * dslope f 0 z := by
  funext z
  have := sub_smul_dslope f 0 z
  simp only [sub_zero, h0, smul_eq_mul] at this
  exact this.symm

lemma dslope_diff {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1)) :
    DifferentiableOn ℂ (dslope f 0) (ball 0 1) :=
  (Complex.differentiableOn_dslope (ball_mem_nhds _ one_pos)).2 hd

lemma deriv_eq_dslope {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1)) (h0 : f 0 = 0)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    deriv f z = dslope f 0 z + z * deriv (dslope f 0) z := by
  have hg : HasDerivAt (dslope f 0) (deriv (dslope f 0) z) z :=
    ((dslope_diff hd).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have h1 : HasDerivAt f (1 * dslope f 0 z + z * deriv (dslope f 0) z) z := by
    conv => arg 1; rw [eq_mul_dslope h0]
    exact (hasDerivAt_id z).mul hg
  rw [h1.deriv, one_mul]

/-- Starlike of order 1/2 implies `Re f(z)/z > 1/2`. -/
lemma starlike_re {f : ℂ → ℂ} (hf : StarlikeHalf f) :
    ∀ z ∈ ball (0:ℂ) 1, 1 / 2 < (dslope f 0 z).re := by
  obtain ⟨hd, h0, h1, hs⟩ := hf
  have hgd := dslope_diff hd
  have hfz : ∀ z, f z = z * dslope f 0 z := fun z => congrFun (eq_mul_dslope h0) z
  have hg0 : dslope f 0 0 = 1 := by rw [dslope_same, h1]
  have hgne : ∀ z ∈ ball (0:ℂ) 1, dslope f 0 z ≠ 0 := by
    intro z hz hgz
    by_cases hz0 : z = 0
    · rw [hz0, hg0] at hgz; exact one_ne_zero hgz
    · have := hs z hz hz0
      rw [hfz z, hgz, mul_zero, div_zero, Complex.zero_re] at this
      norm_num at this
  have hw : ∀ z ∈ ball (0:ℂ) 1, ‖1 - (dslope f 0 z)⁻¹‖ < 1 := by
    by_contra hcon
    obtain ⟨z, hz, hz0, hn, k, hk, hjk⟩ :=
      jack (w := fun z => 1 - (dslope f 0 z)⁻¹) ((differentiableOn_const 1).sub (hgd.inv hgne))
        (by simp [h1]) hcon
    have hg : HasDerivAt (dslope f 0) (deriv (dslope f 0) z) z :=
      (hgd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hgz := hgne z hz
    have hw' := ((hg.inv hgz).const_sub 1).deriv
    have hw'' : deriv (fun z => 1 - (dslope f 0 z)⁻¹) z
        = -(-deriv (dslope f 0) z / dslope f 0 z ^ 2) := hw'
    rw [hw''] at hjk
    have hre := half_eq hgz hn
    have hq : z * deriv f z / f z = 1 + k * (dslope f 0 z - 1) := by
      rw [deriv_eq_dslope hd h0 hz, hfz z]
      field_simp at hjk ⊢
      linear_combination hjk
    have := hs z hz hz0
    rw [hq] at this
    simp only [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, Complex.sub_re, hre] at this
    linarith
  exact fun z hz => half_lt (hgne z hz) (hw z hz)

lemma solve_aux {Q C : ℂ} {k : ℝ} (hQ0 : Q ≠ 0) (hQ : Q * C = 1 + k * (1 - Q)) :
    C = ((1 + k : ℝ) : ℂ) * Q⁻¹ - (k : ℝ) := by
  have h1 : C = Q⁻¹ * (Q * C) := by rw [← mul_assoc, inv_mul_cancel₀ hQ0, one_mul]
  rw [h1, hQ]
  push_cast
  linear_combination (-(k:ℂ)) * inv_mul_cancel₀ hQ0

/-- Marx–Strohhäcker: convex functions are starlike of order 1/2. -/
lemma convex_starlike {f : ℂ → ℂ} (hf : ConvexFn f) : StarlikeHalf f := by
  obtain ⟨hd, h0, h1, hs⟩ := hf
  refine ⟨hd, h0, h1, ?_⟩
  have hgd := dslope_diff hd
  have hfz : ∀ z, f z = z * dslope f 0 z := fun z => congrFun (eq_mul_dslope h0) z
  have hg0 : dslope f 0 0 = 1 := by rw [dslope_same, h1]
  have hd' : DifferentiableOn ℂ (deriv f) (ball 0 1) := hd.deriv isOpen_ball
  have hw : ∀ z ∈ ball (0:ℂ) 1, ‖1 - dslope f 0 z / deriv f z‖ < 1 := by
    by_contra hcon
    obtain ⟨z, hz, hz0, hn, k, hk, hjk⟩ :=
      jack (w := fun z => 1 - dslope f 0 z / deriv f z)
        ((differentiableOn_const 1).sub (hgd.div hd' fun z hz => (hs z hz).1))
        (by simp [h1]) hcon
    have hnhds := isOpen_ball.mem_nhds hz
    have hg : HasDerivAt (dslope f 0) (deriv (dslope f 0) z) z :=
      (hgd.differentiableAt hnhds).hasDerivAt
    have hf' : HasDerivAt (deriv f) (deriv (deriv f) z) z := (hd'.differentiableAt hnhds).hasDerivAt
    obtain ⟨hne, hpos⟩ := hs z hz
    have hw'' : deriv (fun z => 1 - dslope f 0 z / deriv f z) z
        = -((deriv (dslope f 0) z * deriv f z - dslope f 0 z * deriv (deriv f) z) / deriv f z ^ 2) :=
      ((hg.div hf' hne).const_sub 1).deriv
    rw [hw''] at hjk
    have hdf := deriv_eq_dslope hd h0 hz
    have hQ : dslope f 0 z / deriv f z * (1 + z * deriv (deriv f) z / deriv f z)
        = 1 + k * (1 - dslope f 0 z / deriv f z) := by
      rw [← hjk]
      field_simp
      linear_combination (- deriv f z) * hdf
    have hQ0 : dslope f 0 z / deriv f z ≠ 0 := by
      intro h
      rw [h, zero_mul, sub_zero, mul_one] at hQ
      have := congrArg Complex.re hQ
      simp at this
      linarith
    have hre := half_eq (inv_ne_zero hQ0) (by rw [inv_inv]; exact hn)
    have hC : 1 + z * deriv (deriv f) z / deriv f z
        = ((1 + k : ℝ) : ℂ) * (dslope f 0 z / deriv f z)⁻¹ - (k : ℝ) := solve_aux hQ0 hQ
    rw [hC, Complex.sub_re, Complex.re_ofReal_mul, hre, Complex.ofReal_re] at hpos
    linarith
  intro z hz hz0
  have hne := (hs z hz).1
  have hg : dslope f 0 z ≠ 0 := by
    intro h
    have := hw z hz
    rw [h, zero_div, sub_zero, norm_one] at this
    exact lt_irrefl _ this
  have : z * deriv f z / f z = (dslope f 0 z / deriv f z)⁻¹ := by
    rw [hfz z]; field_simp
  rw [this]
  exact half_lt (inv_ne_zero (div_ne_zero hg hne)) (by rw [inv_inv]; exact hw z hz)

/-! ### Coefficients and the Hermitian Toeplitz matrix -/

/-- The Taylor coefficient `a_n` of `f` at the origin. -/
def coeff (f : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n f 0 / (n.factorial : ℂ)

/-- The Hermitian Toeplitz matrix `T_{q,1}(f)`: first row `a_1, a_2, …, a_q`, constant along
diagonals, conjugates below the diagonal. -/
def herm (q : ℕ) (f : ℂ → ℂ) : Matrix (Fin q) (Fin q) ℂ := fun i j =>
  if i ≤ j then coeff f ((j : ℕ) - (i : ℕ) + 1)
  else starRingEnd ℂ (coeff f ((i : ℕ) - (j : ℕ) + 1))

lemma cm (r θ : ℝ) : circleMap 0 r θ = r * Complex.exp (θ * Complex.I) := circleMap_zero r θ

/-- Mean value property with a nonnegative frequency. -/
lemma mean_pos {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) {r : ℝ} (hr : 0 < r)
    (hr1 : r < 1) (n : ℕ) :
    ∫ θ in (0:ℝ)..2 * Real.pi, g (circleMap 0 r θ) * Complex.exp (θ * Complex.I) ^ n
      = 2 * Real.pi * (g 0 * 0 ^ n) := by
  have hsub : closedBall (0:ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hG : DifferentiableOn ℂ (fun z => g z * z ^ n) (closedBall 0 r) :=
    (hg.mono hsub).mul (differentiable_id.pow n).differentiableOn
  have h := hG.circleIntegral_sub_inv_smul (mem_ball_self hr)
  have hrc : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h2 : ∀ θ : ℝ, deriv (circleMap 0 r) θ • ((circleMap 0 r θ - 0)⁻¹ •
      (g (circleMap 0 r θ) * circleMap 0 r θ ^ n))
      = (Complex.I * (r:ℂ) ^ n) * (g (circleMap 0 r θ) * Complex.exp (θ * Complex.I) ^ n) := by
    intro θ
    have hne : circleMap 0 r θ ≠ 0 := circleMap_ne_center hr.ne'
    rw [deriv_circleMap, sub_zero, smul_eq_mul, smul_eq_mul]
    have h3 : circleMap 0 r θ ^ n = (r:ℂ) ^ n * Complex.exp (θ * Complex.I) ^ n := by
      rw [cm, mul_pow]
    rw [h3]
    field_simp
  unfold circleIntegral at h
  simp only [h2] at h
  rw [intervalIntegral.integral_const_mul] at h
  have hc : Complex.I * (r:ℂ) ^ n ≠ 0 := mul_ne_zero Complex.I_ne_zero (pow_ne_zero _ hrc)
  apply mul_left_cancel₀ hc
  rw [h, smul_eq_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; ring
  · simp [hn.ne']

/-- The coefficient formula on the circle of radius `r`. -/
lemma mean_coeff {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1)) (h0 : f 0 = 0) {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (n : ℕ) :
    ∫ θ in (0:ℝ)..2 * Real.pi,
        dslope f 0 (circleMap 0 r θ) * (Complex.exp (θ * Complex.I))⁻¹ ^ n
      = 2 * Real.pi * ((r:ℂ) ^ n * coeff f (n + 1)) := by
  have hsub : closedBall (0:ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hD : DiffContOnCl ℂ f (ball 0 r) :=
    ((hd.mono hsub).mono closure_ball_subset_closedBall).diffContOnCl
  have h := hD.circleIntegral_one_div_sub_center_pow_smul hr (n + 1)
  have hrc : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h2 : ∀ θ : ℝ, deriv (circleMap 0 r) θ • ((1 / (circleMap 0 r θ - 0) ^ (n + 1 + 1)) •
      f (circleMap 0 r θ))
      = (Complex.I * ((r:ℂ) ^ n)⁻¹) *
        (dslope f 0 (circleMap 0 r θ) * (Complex.exp (θ * Complex.I))⁻¹ ^ n) := by
    intro θ
    have hne : circleMap 0 r θ ≠ 0 := circleMap_ne_center hr.ne'
    have he : Complex.exp (θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have h4 : f (circleMap 0 r θ) = circleMap 0 r θ * dslope f 0 (circleMap 0 r θ) :=
      congrFun (eq_mul_dslope h0) _
    rw [deriv_circleMap, sub_zero, smul_eq_mul, smul_eq_mul, h4]
    have h3 : circleMap 0 r θ ^ n = (r:ℂ) ^ n * Complex.exp (θ * Complex.I) ^ n := by
      rw [cm, mul_pow]
    rw [pow_succ, pow_succ, h3, inv_pow]
    field_simp
  unfold circleIntegral at h
  simp only [h2] at h
  rw [intervalIntegral.integral_const_mul] at h
  have hc : Complex.I * ((r:ℂ) ^ n)⁻¹ ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (inv_ne_zero (pow_ne_zero _ hrc))
  apply mul_left_cancel₀ hc
  rw [h, smul_eq_mul, coeff]
  field_simp

/-- The density `2 Re (f(z)/z) - 1` on the circle of radius `r`. -/
def dens (f : ℂ → ℂ) (r θ : ℝ) : ℝ := 2 * (dslope f 0 (circleMap 0 r θ)).re - 1

lemma cont_g {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) {r : ℝ} (hr : 0 < r)
    (hr1 : r < 1) : Continuous fun θ : ℝ => g (circleMap 0 r θ) := by
  refine hg.continuousOn.comp_continuous (continuous_circleMap 0 r) fun θ => ?_
  rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr]; exact hr1

lemma dens_int {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1)) (h0 : f 0 = 0)
    (h1 : deriv f 0 = 1) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (n : ℕ) :
    ∫ θ in (0:ℝ)..2 * Real.pi, (dens f r θ : ℂ) * (Complex.exp (θ * Complex.I))⁻¹ ^ n
      = 2 * Real.pi * ((r:ℂ) ^ n * coeff f (n + 1)) := by
  have hgd := dslope_diff hd
  have hgc := cont_g hgd hr hr1
  have hec : Continuous fun θ : ℝ => Complex.exp (θ * Complex.I) := by fun_prop
  have hic : Continuous fun θ : ℝ => (Complex.exp (θ * Complex.I))⁻¹ :=
    hec.inv₀ fun θ => Complex.exp_ne_zero _
  have hconj : ∀ θ : ℝ, starRingEnd ℂ (Complex.exp (θ * Complex.I))
      = (Complex.exp (θ * Complex.I))⁻¹ := by
    intro θ
    rw [← Complex.exp_conj, ← Complex.exp_neg]; simp
  have hsplit : ∀ θ : ℝ, (dens f r θ : ℂ) * (Complex.exp (θ * Complex.I))⁻¹ ^ n
      = dslope f 0 (circleMap 0 r θ) * (Complex.exp (θ * Complex.I))⁻¹ ^ n
        + (starRingEnd ℂ (dslope f 0 (circleMap 0 r θ) * Complex.exp (θ * Complex.I) ^ n)
        - starRingEnd ℂ ((fun _ => (1:ℂ)) (circleMap 0 r θ) * Complex.exp (θ * Complex.I) ^ n)) := by
    intro θ
    have h5 : (dens f r θ : ℂ) = dslope f 0 (circleMap 0 r θ)
        + starRingEnd ℂ (dslope f 0 (circleMap 0 r θ)) - 1 := by
      rw [Complex.add_conj, dens]; push_cast; ring
    rw [h5, map_mul, map_mul, map_pow, hconj, map_one]; ring
  have hI : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) →
      ∫ θ in (0:ℝ)..2 * Real.pi,
        starRingEnd ℂ (g (circleMap 0 r θ) * Complex.exp (θ * Complex.I) ^ n)
      = starRingEnd ℂ (2 * Real.pi * (g 0 * 0 ^ n)) := by
    intro g hg
    rw [← mean_pos hg hr hr1 n]
    exact Complex.conjLIE.toLinearIsometry.intervalIntegral_comp_comm _
  have hcc : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) → Continuous fun θ : ℝ =>
      starRingEnd ℂ (g (circleMap 0 r θ) * Complex.exp (θ * Complex.I) ^ n) := fun g hg =>
    Complex.continuous_conj.comp ((cont_g hg hr hr1).mul (hec.pow n))
  have hone : DifferentiableOn ℂ (fun _ : ℂ => (1:ℂ)) (ball 0 1) := differentiableOn_const 1
  have c1 : Continuous fun θ : ℝ =>
      dslope f 0 (circleMap 0 r θ) * (Complex.exp (θ * Complex.I))⁻¹ ^ n := hgc.mul (hic.pow n)
  have c2 := hcc _ hgd
  have c3 := hcc _ hone
  have c4 : Continuous fun θ : ℝ =>
      starRingEnd ℂ (dslope f 0 (circleMap 0 r θ) * Complex.exp (θ * Complex.I) ^ n)
        - starRingEnd ℂ ((fun _ => (1:ℂ)) (circleMap 0 r θ) * Complex.exp (θ * Complex.I) ^ n) :=
    c2.sub c3
  rw [intervalIntegral.integral_congr (fun θ _ => hsplit θ),
    intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c4.intervalIntegrable _ _),
    intervalIntegral.integral_sub (c2.intervalIntegrable _ _) (c3.intervalIntegrable _ _),
    hI _ hgd, hI _ hone, mean_coeff hd h0 hr hr1 n, dslope_same, h1]
  ring

/-- Entry of the damped Toeplitz matrix as an integral against the density. -/
lemma entry_int {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1)) (h0 : f 0 = 0)
    (h1 : deriv f 0 = 1) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {q : ℕ} (i j : Fin q) :
    ∫ θ in (0:ℝ)..2 * Real.pi, (dens f r θ : ℂ) *
        (Complex.exp (θ * Complex.I) ^ (i:ℕ) * (Complex.exp (θ * Complex.I))⁻¹ ^ (j:ℕ))
      = 2 * Real.pi * ((r:ℂ) ^ (((j:ℕ) - (i:ℕ)) + ((i:ℕ) - (j:ℕ))) * herm q f i j) := by
  have hconj : ∀ θ : ℝ, starRingEnd ℂ (Complex.exp (θ * Complex.I))
      = (Complex.exp (θ * Complex.I))⁻¹ := by
    intro θ
    rw [← Complex.exp_conj, ← Complex.exp_neg]; simp
  have hred : ∀ (z : ℂ) (a b : ℕ), z ≠ 0 → a ≤ b → z ^ a * z⁻¹ ^ b = z⁻¹ ^ (b - a) := by
    intro z a b hz hab
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Nat.add_sub_cancel_left, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow,
      one_mul]
  by_cases hij : i ≤ j
  · have hij' : (i:ℕ) ≤ (j:ℕ) := hij
    simp only [hred _ _ _ (Complex.exp_ne_zero _) hij']
    rw [dens_int hd h0 h1 hr hr1, herm, if_pos hij, Nat.sub_eq_zero_of_le hij', add_zero]
  · have hji : (j:ℕ) ≤ (i:ℕ) := (not_le.1 hij).le
    have h2 : ∀ θ : ℝ, (dens f r θ : ℂ) *
        (Complex.exp (θ * Complex.I) ^ (i:ℕ) * (Complex.exp (θ * Complex.I))⁻¹ ^ (j:ℕ))
        = starRingEnd ℂ ((dens f r θ : ℂ) * (Complex.exp (θ * Complex.I))⁻¹ ^ ((i:ℕ) - (j:ℕ))) := by
      intro θ
      rw [← hred _ _ _ (Complex.exp_ne_zero _) hji, map_mul, map_mul, map_pow, map_pow,
        Complex.conj_ofReal, map_inv₀, hconj, inv_inv]
      ring
    simp only [h2]
    have h3 := Complex.conjLIE.toLinearIsometry.intervalIntegral_comp_comm
      (a := 0) (b := 2 * Real.pi) (μ := MeasureTheory.volume)
      (fun θ : ℝ => (dens f r θ : ℂ) * (Complex.exp (θ * Complex.I))⁻¹ ^ ((i:ℕ) - (j:ℕ)))
    refine h3.trans ?_
    rw [dens_int hd h0 h1 hr hr1, herm, if_neg hij, Nat.sub_eq_zero_of_le hji, zero_add]
    have h4 : (2 * (Real.pi:ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    change starRingEnd ℂ _ = _
    rw [h4, map_mul, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_ofReal]

/-- The damped quadratic form is nonnegative. -/
lemma quad_nonneg {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1)) (h0 : f 0 = 0)
    (h1 : deriv f 0 = 1) (hre : ∀ z ∈ ball (0:ℂ) 1, 1 / 2 ≤ (dslope f 0 z).re)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {q : ℕ} (x : Fin q → ℂ) :
    0 ≤ ∑ i : Fin q, ∑ j : Fin q, starRingEnd ℂ (x i) *
      ((r:ℂ) ^ (((j:ℕ) - (i:ℕ)) + ((i:ℕ) - (j:ℕ))) * herm q f i j) * x j := by
  have hgc := cont_g (dslope_diff hd) hr hr1
  have hdc : Continuous fun θ : ℝ => (dens f r θ : ℂ) := by
    unfold dens
    exact Complex.continuous_ofReal.comp
      (((Complex.continuous_re.comp hgc).const_mul 2).sub continuous_const)
  have hec : Continuous fun θ : ℝ => Complex.exp (θ * Complex.I) := by fun_prop
  have hic : Continuous fun θ : ℝ => (Complex.exp (θ * Complex.I))⁻¹ :=
    hec.inv₀ fun θ => Complex.exp_ne_zero _
  have hconj : ∀ θ : ℝ, starRingEnd ℂ (Complex.exp (θ * Complex.I))
      = (Complex.exp (θ * Complex.I))⁻¹ := by
    intro θ
    rw [← Complex.exp_conj, ← Complex.exp_neg]; simp
  have hpi : (0:ℝ) < 2 * Real.pi := by positivity
  have key : ((2 * Real.pi : ℝ) : ℂ) * ∑ i : Fin q, ∑ j : Fin q, starRingEnd ℂ (x i) *
      ((r:ℂ) ^ (((j:ℕ) - (i:ℕ)) + ((i:ℕ) - (j:ℕ))) * herm q f i j) * x j
      = ((∫ θ in (0:ℝ)..2 * Real.pi, dens f r θ *
          Complex.normSq (∑ j, x j * (Complex.exp (θ * Complex.I))⁻¹ ^ (j:ℕ)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    have h2 : ∀ θ : ℝ, ((dens f r θ *
          Complex.normSq (∑ j, x j * (Complex.exp (θ * Complex.I))⁻¹ ^ (j:ℕ)) : ℝ) : ℂ)
        = ∑ i : Fin q, ∑ j : Fin q, starRingEnd ℂ (x i) * x j * ((dens f r θ : ℂ) *
          (Complex.exp (θ * Complex.I) ^ (i:ℕ) * (Complex.exp (θ * Complex.I))⁻¹ ^ (j:ℕ))) := by
      intro θ
      rw [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, map_inv₀, hconj, inv_inv]; ring
    have hcont : ∀ i j : Fin q, Continuous fun θ : ℝ => starRingEnd ℂ (x i) * x j *
        ((dens f r θ : ℂ) * (Complex.exp (θ * Complex.I) ^ (i:ℕ) *
          (Complex.exp (θ * Complex.I))⁻¹ ^ (j:ℕ))) := fun i j =>
      (hdc.mul ((hec.pow _).mul (hic.pow _))).const_mul _
    simp only [h2]
    rw [intervalIntegral.integral_finsetSum fun i _ =>
      (continuous_finsetSum _ fun j _ => hcont i j).intervalIntegrable _ _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum fun j _ => (hcont i j).intervalIntegrable _ _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, entry_int hd h0 h1 hr hr1]
    push_cast; ring
  have hint : 0 ≤ ∫ θ in (0:ℝ)..2 * Real.pi, dens f r θ *
      Complex.normSq (∑ j, x j * (Complex.exp (θ * Complex.I))⁻¹ ^ (j:ℕ)) := by
    refine intervalIntegral.integral_nonneg hpi.le fun θ _ => mul_nonneg ?_ (Complex.normSq_nonneg _)
    have : circleMap 0 r θ ∈ ball (0:ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr]; exact hr1
    have := hre _ this
    unfold dens; linarith
  have hS : ∑ i : Fin q, ∑ j : Fin q, starRingEnd ℂ (x i) *
      ((r:ℂ) ^ (((j:ℕ) - (i:ℕ)) + ((i:ℕ) - (j:ℕ))) * herm q f i j) * x j
      = (((2 * Real.pi)⁻¹ * ∫ θ in (0:ℝ)..2 * Real.pi, dens f r θ *
          Complex.normSq (∑ j, x j * (Complex.exp (θ * Complex.I))⁻¹ ^ (j:ℕ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← key, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hpi.ne',
      Complex.ofReal_one, one_mul]
  rw [hS]
  exact Complex.zero_le_real.2 (mul_nonneg (inv_nonneg.2 hpi.le) hint)

/-- `T_{q,1}(f)` is positive semidefinite as soon as `Re f(z)/z ≥ 1/2`. -/
lemma herm_posSemidef {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1)) (h0 : f 0 = 0)
    (h1 : deriv f 0 = 1) (hre : ∀ z ∈ ball (0:ℂ) 1, 1 / 2 ≤ (dslope f 0 z).re) (q : ℕ) :
    (herm q f).PosSemidef := by
  have hc1 : coeff f 1 = 1 := by simp [coeff, h1]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, herm, RCLike.star_def]
    rcases lt_trichotomy i j with h | h | h
    · rw [if_neg (not_le.2 h), if_pos h.le, Complex.conj_conj]
    · subst h; simp [hc1]
    · rw [if_pos h.le, if_neg (not_le.2 h)]
  · have hform : ∀ r : ℝ, ∑ i : Fin q, ∑ j : Fin q, starRingEnd ℂ (x i) *
        ((r:ℂ) ^ (((j:ℕ) - (i:ℕ)) + ((i:ℕ) - (j:ℕ))) * herm q f i j) * x j
        = (fun r : ℝ => ∑ i : Fin q, ∑ j : Fin q, starRingEnd ℂ (x i) *
        ((r:ℂ) ^ (((j:ℕ) - (i:ℕ)) + ((i:ℕ) - (j:ℕ))) * herm q f i j) * x j) r := fun _ => rfl
    have hlim : Tendsto (fun r : ℝ => ∑ i : Fin q, ∑ j : Fin q, starRingEnd ℂ (x i) *
        ((r:ℂ) ^ (((j:ℕ) - (i:ℕ)) + ((i:ℕ) - (j:ℕ))) * herm q f i j) * x j) (𝓝[<] 1)
        (𝓝 (star x ⬝ᵥ (herm q f).mulVec x)) := by
      have hcont : Continuous (fun r : ℝ => ∑ i : Fin q, ∑ j : Fin q, starRingEnd ℂ (x i) *
        ((r:ℂ) ^ (((j:ℕ) - (i:ℕ)) + ((i:ℕ) - (j:ℕ))) * herm q f i j) * x j) := by fun_prop
      have h2 := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
      convert h2 using 2
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def,
        Finset.mul_sum, Complex.ofReal_one, one_pow, one_mul, mul_assoc]
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hr
    exact quad_nonneg hd h0 h1 hre hr.1 hr.2 x

/-- The conjectured bounds for every order `q`, under `Re f(z)/z ≥ 1/2` only. -/
theorem bounds_of_re {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1)) (h0 : f 0 = 0)
    (h1 : deriv f 0 = 1) (hre : ∀ z ∈ ball (0:ℂ) 1, 1 / 2 ≤ (dslope f 0 z).re) (q : ℕ) :
    0 ≤ (herm q f).det ∧ (herm q f).det ≤ 1 := by
  obtain ⟨h2, h3⟩ := det_mem q _ (herm_posSemidef hd h0 h1 hre q)
  refine ⟨h2, h3.trans_eq ?_⟩
  have hc1 : coeff f 1 = 1 := by simp [coeff, h1]
  exact Finset.prod_eq_one fun i _ => by simp [herm, hc1]

theorem bounds {f : ℂ → ℂ} (hf : StarlikeHalf f ∨ ConvexFn f) (q : ℕ) :
    0 ≤ (herm q f).det ∧ (herm q f).det ≤ 1 := by
  have hs : StarlikeHalf f := hf.elim id convex_starlike
  exact bounds_of_re hs.1 hs.2.1 hs.2.2.1 (fun z hz => (starlike_re hs z hz).le) q

/-- The upper bound is attained exactly when `a_2 = ⋯ = a_q = 0`. -/
theorem upper_iff {f : ℂ → ℂ} (hf : StarlikeHalf f ∨ ConvexFn f) (q : ℕ) :
    (herm q f).det = 1 ↔ ∀ n, 2 ≤ n → n ≤ q → coeff f n = 0 := by
  have hs : StarlikeHalf f := hf.elim id convex_starlike
  have hpsd := herm_posSemidef hs.1 hs.2.1 hs.2.2.1 (fun z hz => (starlike_re hs z hz).le) q
  have hc1 : coeff f 1 = 1 := by simp [coeff, hs.2.2.1]
  have hdiag : ∀ i, herm q f i i = 1 := fun i => by simp [herm, hc1]
  constructor
  · intro hdet n hn hnq
    have h := det_diag q _ hpsd (fun i => by rw [hdiag]; exact one_pos)
      (by rw [hdet]; exact (Finset.prod_eq_one fun i _ => hdiag i).symm)
      ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (by intro h; have := congrArg Fin.val h; simp at this; omega)
    have h2 : herm q f ⟨0, by omega⟩ ⟨n - 1, by omega⟩ = coeff f (n - 1 - 0 + 1) :=
      if_pos (by simp)
    rw [h2, show n - 1 - 0 + 1 = n by omega] at h
    exact h
  · intro hz
    have : herm q f = 1 := by
      ext i j
      rcases lt_trichotomy i j with h | h | h
      · have h' : (i:ℕ) < j := h
        have hj := j.2
        rw [herm, if_pos h.le, hz _ (by omega) (by omega), Matrix.one_apply_ne h.ne]
      · subst h; rw [hdiag, Matrix.one_apply_eq]
      · have h' : (j:ℕ) < i := h
        have hi := i.2
        rw [herm, if_neg (not_le.2 h), hz _ (by omega) (by omega), map_zero,
          Matrix.one_apply_ne h.ne']
    rw [this, Matrix.det_one]

/-- The maps `z / (1 - t z)`, `0 ≤ t ≤ 1`, from the identity to the half-plane map. -/
def disk (t : ℝ) (z : ℂ) : ℂ := z / (1 - t * z)

lemma tz_lt {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    ‖(t:ℂ) * z‖ < 1 := by
  have h1 : ‖z‖ < 1 := by simpa using hz
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  nlinarith [norm_nonneg z]

lemma one_sub_ne {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    1 - (t:ℂ) * z ≠ 0 := by
  intro h
  have h1 := tz_lt ht ht1 hz
  rw [← sub_eq_zero.1 h, norm_one] at h1
  exact lt_irrefl _ h1

lemma disk_deriv {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    HasDerivAt (disk t) (1 / (1 - t * z) ^ 2) z := by
  have h := one_sub_ne ht ht1 hz
  have h8 : HasDerivAt (fun z : ℂ => 1 - (t:ℂ) * z) (-(t * 1)) z :=
    ((hasDerivAt_id z).const_mul (t:ℂ)).const_sub 1
  have h9 : HasDerivAt (disk t) _ z := (hasDerivAt_id z).div h8 h
  exact h9.congr_deriv (by simp only [id_eq]; congr 1; ring)

lemma pow_deriv {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) (c : ℂ)
    (n : ℕ) : HasDerivAt (fun z : ℂ => c / (1 - t * z) ^ (n + 1))
      (c * (n + 1) * t / (1 - t * z) ^ (n + 2)) z := by
  have h := one_sub_ne ht ht1 hz
  have h8 : HasDerivAt (fun z : ℂ => 1 - (t:ℂ) * z) (-(t * 1)) z :=
    ((hasDerivAt_id z).const_mul (t:ℂ)).const_sub 1
  have h9 : HasDerivAt (fun z : ℂ => c / (1 - t * z) ^ (n + 1)) _ z :=
    (hasDerivAt_const z c).div (h8.pow (n + 1)) (pow_ne_zero _ h)
  refine h9.congr_deriv ?_
  simp only [Pi.pow_apply, Nat.add_sub_cancel]
  push_cast
  rw [div_eq_div_iff (pow_ne_zero _ (pow_ne_zero _ h)) (pow_ne_zero _ h)]
  ring

lemma disk_iter {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) : ∀ z ∈ ball (0:ℂ) 1,
    iteratedDeriv (n + 1) (disk t) z = ((n + 1).factorial * t ^ n : ℂ) / (1 - t * z) ^ (n + 2) := by
  induction n with
  | zero => intro z hz; rw [zero_add, iteratedDeriv_one, (disk_deriv ht ht1 hz).deriv]; simp
  | succ n ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have : iteratedDeriv (n + 1) (disk t) =ᶠ[𝓝 z]
        fun z => ((n + 1).factorial * t ^ n : ℂ) / (1 - t * z) ^ (n + 1 + 1) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy using ih y hy
    rw [this.deriv_eq, (pow_deriv ht ht1 hz _ (n + 1)).deriv, Nat.factorial_succ (n + 1)]
    push_cast; ring

lemma disk_coeff {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) :
    coeff (disk t) (n + 1) = (t:ℂ) ^ n := by
  rw [coeff, disk_iter ht ht1 n 0 (mem_ball_self one_pos)]
  have : ((n + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (n + 1).factorial_ne_zero
  rw [mul_zero, sub_zero, one_pow, div_one, mul_div_cancel_left₀ _ this]

lemma disk_convex {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) : ConvexFn (disk t) := by
  refine ⟨fun z hz => (disk_deriv ht ht1 hz).differentiableAt.differentiableWithinAt,
    by simp [disk],
    by rw [(disk_deriv ht ht1 (mem_ball_self one_pos)).deriv]; simp, fun z hz => ?_⟩
  have h := one_sub_ne ht ht1 hz
  have h1 : deriv (disk t) =ᶠ[𝓝 z] fun z => 1 / (1 - (t:ℂ) * z) ^ (1 + 1) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy using (disk_deriv ht ht1 hy).deriv
  have h2 : deriv (deriv (disk t)) z = 2 * t / (1 - t * z) ^ 3 := by
    rw [h1.deriv_eq, (pow_deriv ht ht1 hz 1 1).deriv]; norm_num
  rw [h2, (disk_deriv ht ht1 hz).deriv]
  refine ⟨div_ne_zero one_ne_zero (pow_ne_zero _ h), ?_⟩
  have h3 : 1 + z * (2 * t / (1 - t * z) ^ 3) / (1 / (1 - t * z) ^ 2)
      = ((2:ℝ):ℂ) * (1 - t * z)⁻¹ - 1 := by
    have h4 : z * (2 * t / (1 - t * z) ^ 3) / (1 / (1 - t * z) ^ 2)
        = 2 * (t * z) * (1 - t * z)⁻¹ := by field_simp
    rw [h4]
    push_cast
    linear_combination (-2 : ℂ) * inv_mul_cancel₀ h
  rw [h3, Complex.sub_re, Complex.re_ofReal_mul, Complex.one_re]
  have : 1 / 2 < ((1 - (t:ℂ) * z)⁻¹).re :=
    half_lt (inv_ne_zero h) (by rw [inv_inv, sub_sub_cancel]; exact tz_lt ht ht1 hz)
  linarith

/-- The Toeplitz matrix with entries `t ^ |i - j|`. -/
def kms (q : ℕ) (t : ℝ) : Matrix (Fin q) (Fin q) ℂ := fun i j =>
  (t:ℂ) ^ (((j:ℕ) - (i:ℕ)) + ((i:ℕ) - (j:ℕ)))

lemma disk_herm {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (q : ℕ) : herm q (disk t) = kms q t := by
  ext i j
  by_cases h : i ≤ j
  · have h' : (i:ℕ) ≤ j := h
    rw [herm, if_pos h, disk_coeff ht ht1, kms, Nat.sub_eq_zero_of_le h', add_zero]
  · have h' : (j:ℕ) ≤ i := (not_le.1 h).le
    rw [herm, if_neg h, disk_coeff ht ht1, kms, Nat.sub_eq_zero_of_le h', zero_add, map_pow,
      Complex.conj_ofReal]

/-- Every number in `[0,1]` is a value of the determinant. -/
lemma attained {q : ℕ} (hq : 2 ≤ q) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (herm q (disk t)).det = s := by
  have hcont : Continuous fun t : ℝ => (kms q t).det.re := by
    refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact Complex.continuous_ofReal.pow _
  have h0 : (kms q 0).det.re = 1 := by
    have : kms q 0 = 1 := by
      ext i j
      by_cases h : i = j
      · subst h; simp [kms]
      · have h' : (i:ℕ) ≠ j := fun h2 => h (Fin.ext h2)
        rw [kms, Complex.ofReal_zero, zero_pow (by omega), Matrix.one_apply_ne h]
    rw [this, Matrix.det_one, Complex.one_re]
  have h1 : (kms q 1).det.re = 0 := by
    have : (kms q 1).det = 0 :=
      Matrix.det_zero_of_row_eq (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
        (by simp) (by funext k; simp [kms])
    rw [this, Complex.zero_re]
  obtain ⟨t, ht, hts⟩ := intermediate_value_Icc' (zero_le_one (α := ℝ)) hcont.continuousOn
    (by rw [h0, h1]; exact hs)
  refine ⟨t, ht.1, ht.2, ?_⟩
  have him := (bounds (Or.inr (disk_convex ht.1 ht.2)) q).1
  rw [disk_herm ht.1 ht.2] at him ⊢
  exact Complex.ext (by simpa using hts) (by simpa using (Complex.le_def.1 him).2.symm)

/-- The conjecture of Cudna, Kwon, Lecko, Sim and Śmiarowska, for every order `q ≥ 2` and both
classes; moreover every number in `[0,1]` is attained, already by a convex function. -/
theorem conjecture (q : ℕ) (hq : 2 ≤ q) :
    (∀ f, StarlikeHalf f ∨ ConvexFn f → 0 ≤ (herm q f).det ∧ (herm q f).det ≤ 1) ∧
    (∀ s ∈ Icc (0:ℝ) 1, ∃ f, StarlikeHalf f ∧ ConvexFn f ∧ (herm q f).det = s) := by
  refine ⟨fun _ hf => bounds hf q, fun s hs => ?_⟩
  obtain ⟨t, ht, ht1, h⟩ := attained hq hs
  exact ⟨disk t, convex_starlike (disk_convex ht ht1), disk_convex ht ht1, h⟩

end OAMD.Toeplitz
