import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push

/-!
# Best frames for phase retrieval

Vectors `a_1, ..., a_m` in `ℝ^d` measure `x` by `|a_i · x|`. The condition number is the ratio of the
best Lipschitz constants of this map (distances up to a global sign).
Main statements:
* `planar_tight`: in the plane every optimal frame is tight, for every number of vectors
  (Conjecture 1.2 of Xu, Xu, Zhang, arXiv 2510.04099, for `d = 2`);
* `six_bound`, `icosa_lower`, `icosa_upper`, `icosa_optimal`: for six vectors in space the least squared
  condition number is `(5+√5)/2`, attained by the icosahedral frame;
* `six_optimal_tight`: every optimal frame of six vectors in space is tight.
-/

open Finset Matrix

namespace OAMD.PhaseFrames

/-- `ℓ` is a lower Lipschitz bound (squared) of `x ↦ (|a_i · x|)_i`, distances taken up to sign. -/
def IsLower {m d : ℕ} (A : Fin m → Fin d → ℝ) (ℓ : ℝ) : Prop :=
  ∀ x y : Fin d → ℝ, ℓ * min (∑ k, (x k - y k) ^ 2) (∑ k, (x k + y k) ^ 2)
    ≤ ∑ i, (|∑ k, A i k * x k| - |∑ k, A i k * y k|) ^ 2

/-- `u` is an upper Lipschitz bound (squared) of the same map. -/
def IsUpper {m d : ℕ} (A : Fin m → Fin d → ℝ) (u : ℝ) : Prop :=
  ∀ x y : Fin d → ℝ, ∑ i, (|∑ k, A i k * x k| - |∑ k, A i k * y k|) ^ 2
    ≤ u * min (∑ k, (x k - y k) ^ 2) (∑ k, (x k + y k) ^ 2)

/-- `A` minimises the condition number among all systems of `m` vectors in `ℝ^d`. -/
def IsOptimal {m d : ℕ} (A : Fin m → Fin d → ℝ) : Prop :=
  ∃ ℓ u : ℝ, 0 < ℓ ∧ IsLower A ℓ ∧ IsUpper A u ∧
    ∀ (B : Fin m → Fin d → ℝ) (ℓ' u' : ℝ), IsLower B ℓ' → IsUpper B u' → ℓ' * u ≤ ℓ * u'

/-- `A` is a tight frame. -/
def IsTight {m d : ℕ} (A : Fin m → Fin d → ℝ) : Prop :=
  ∃ c : ℝ, ∀ x : Fin d → ℝ, ∑ i, (∑ k, A i k * x k) ^ 2 = c * ∑ k, x k ^ 2

lemma abs_sub_abs_sq (s t : ℝ) : (|s| - |t|) ^ 2 = min ((s + t) ^ 2) ((s - t) ^ 2) := by
  rcases le_total 0 (s * t) with h | h
  · have h1 : |s| * |t| = s * t := by rw [← abs_mul, abs_of_nonneg h]
    rw [min_eq_right (by nlinarith)]
    nlinarith [sq_abs s, sq_abs t]
  · have h1 : |s| * |t| = -(s * t) := by rw [← abs_mul, abs_of_nonpos h]
    rw [min_eq_left (by nlinarith)]
    nlinarith [sq_abs s, sq_abs t]

lemma isLower_iff {m d : ℕ} (A : Fin m → Fin d → ℝ) (ℓ : ℝ) :
    IsLower A ℓ ↔ ∀ u v : Fin d → ℝ, ℓ * min (∑ k, u k ^ 2) (∑ k, v k ^ 2)
      ≤ ∑ i, min ((∑ k, A i k * u k) ^ 2) ((∑ k, A i k * v k) ^ 2) := by
  constructor
  · intro h u v
    have := h (fun k => (u k + v k) / 2) (fun k => (u k - v k) / 2)
    have e1 : ∀ k, (u k + v k) / 2 - (u k - v k) / 2 = v k := fun k => by ring
    have e2 : ∀ k, (u k + v k) / 2 + (u k - v k) / 2 = u k := fun k => by ring
    simp only [e1, e2] at this
    rw [min_comm]
    refine this.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [abs_sub_abs_sq, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    congr 2 <;> refine Finset.sum_congr rfl fun k _ => by ring
  · intro h x y
    have := h (fun k => x k + y k) (fun k => x k - y k)
    rw [min_comm]
    refine this.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [abs_sub_abs_sq, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    congr 2 <;> refine Finset.sum_congr rfl fun k _ => by ring

lemma isUpper_iff {m d : ℕ} (A : Fin m → Fin d → ℝ) (u : ℝ) :
    IsUpper A u ↔ ∀ x : Fin d → ℝ, ∑ i, (∑ k, A i k * x k) ^ 2 ≤ u * ∑ k, x k ^ 2 := by
  constructor
  · intro h x
    have := h x 0
    simpa using this
  · intro h x y
    have h1 := h (fun k => x k - y k)
    have h2 := h (fun k => x k + y k)
    have e : ∀ i, (|∑ k, A i k * x k| - |∑ k, A i k * y k|) ^ 2 =
        min ((∑ k, A i k * (x k + y k)) ^ 2) ((∑ k, A i k * (x k - y k)) ^ 2) := by
      intro i
      rw [abs_sub_abs_sq, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      congr 2 <;> refine Finset.sum_congr rfl fun k _ => by ring
    simp only [e]
    rcases min_choice (∑ k, (x k - y k) ^ 2) (∑ k, (x k + y k) ^ 2) with hm | hm <;> rw [hm]
    · exact (Finset.sum_le_sum fun i _ => min_le_right _ _).trans h1
    · exact (Finset.sum_le_sum fun i _ => min_le_left _ _).trans h2

/-! ### Six vectors in space: the upper bound -/

/-- All `2 × 2` principal blocks have eigenvalues at most `lam`. -/
lemma welch_core (P : Matrix (Fin 6) (Fin 6) ℝ) (lam : ℝ) (hs : ∀ i j, P i j = P j i)
    (hp : ∀ i j, ∑ k, P k i * P k j = P i j) (ht : ∑ i, P i i = 3)
    (h : ∀ i j, i ≠ j → ∀ a b : ℝ, (a * P i i + b * P i j) ^ 2 + (a * P j i + b * P j j) ^ 2
      ≤ lam * ∑ k, (a * P k i + b * P k j) ^ 2) :
    (∀ i, P i i ≤ lam) ∧ ∀ i j, i ≠ j → P i j ^ 2 ≤ (lam - P i i) * (lam - P j j) := by
  have key : ∀ i j, i ≠ j → ∀ a b : ℝ,
      a ^ 2 * P i i + 2 * a * b * P i j + b ^ 2 * P j j ≤ lam * (a ^ 2 + b ^ 2) := by
    intro i j hij a b
    have h1 := h i j hij a b
    have e : ∑ k, (a * P k i + b * P k j) ^ 2 =
        a ^ 2 * P i i + 2 * a * b * P i j + b ^ 2 * P j j := by
      rw [← hp i i, ← hp i j, ← hp j j, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have h0 : 0 ≤ ∑ k, (a * P k i + b * P k j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [e] at h1 h0
    rw [hs j i] at h1
    set N := a ^ 2 * P i i + 2 * a * b * P i j + b ^ 2 * P j j with hN
    rcases h0.eq_or_lt with h0 | h0
    · have : 0 ≤ lam := by
        by_contra hl
        push Not at hl
        have a1 := h i j hij 1 0
        have a2 : 0 ≤ ∑ k, (1 * P k i + 0 * P k j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have a3 : P i i = 0 := by nlinarith [sq_nonneg (P i i), sq_nonneg (P j i)]
        have a4 : ∀ i, P i i = 0 := by
          intro i'
          obtain ⟨j', hj'⟩ : ∃ j', i' ≠ j' := ⟨i' + 1, by fin_cases i' <;> decide⟩
          have a1 := h i' j' hj' 1 0
          have a2 : 0 ≤ ∑ k, (1 * P k i' + 0 * P k j') ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          nlinarith [sq_nonneg (P i' i'), sq_nonneg (P j' i')]
        simp [a4] at ht
      rw [← h0]; positivity
    · have cs : N ^ 2 ≤ (a ^ 2 + b ^ 2) *
          ((a * P i i + b * P i j) ^ 2 + (a * P i j + b * P j j) ^ 2) := by
        have : N = a * (a * P i i + b * P i j) + b * (a * P i j + b * P j j) := by rw [hN]; ring
        rw [this]
        nlinarith [sq_nonneg (a * (a * P i j + b * P j j) - b * (a * P i i + b * P i j))]
      have : N * N ≤ (lam * (a ^ 2 + b ^ 2)) * N := by
        nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ a ^ 2 + b ^ 2)]
      exact le_of_mul_le_mul_right this h0
  have diag : ∀ i, P i i ≤ lam := by
    intro i
    obtain ⟨j, hj⟩ : ∃ j, i ≠ j := ⟨i + 1, by fin_cases i <;> decide⟩
    have := key i j hj 1 0
    linarith
  have off : ∀ i j, i ≠ j → P i j ^ 2 ≤ (lam - P i i) * (lam - P j j) := by
    intro i j hij
    have := discrim_le_zero (a := lam - P i i) (b := -(2 * P i j)) (c := lam - P j j) (fun x => by
      have := key i j hij x 1
      nlinarith)
    unfold discrim at this
    nlinarith
  exact ⟨diag, off⟩

/-- Welch-type estimate for a rank three projection of size six. -/
lemma welch (P : Matrix (Fin 6) (Fin 6) ℝ) (lam : ℝ) (hs : ∀ i j, P i j = P j i)
    (hp : ∀ i j, ∑ k, P k i * P k j = P i j) (ht : ∑ i, P i i = 3)
    (h : ∀ i j, i ≠ j → ∀ a b : ℝ, (a * P i i + b * P i j) ^ 2 + (a * P j i + b * P j j) ^ 2
      ≤ lam * ∑ k, (a * P k i + b * P k j) ^ 2) :
    (5 + √5) / 10 ≤ lam := by
  obtain ⟨diag, off⟩ := welch_core P lam hs hp ht h
  have tot : ∑ i, ∑ j, P i j ^ 2 = 3 := by
    rw [← ht]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hp i i]
    exact Finset.sum_congr rfl fun k _ => by rw [hs i k]; ring
  have bd : ∑ i, ∑ j, P i j ^ 2 ≤
      ∑ i, ∑ j, ((lam - P i i) * (lam - P j j) +
        if i = j then P i i ^ 2 - (lam - P i i) ^ 2 else 0) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp; nlinarith
    · simpa [hij] using off i j hij
  have ev : ∑ i, ∑ j, ((lam - P i i) * (lam - P j j) +
        if i = j then P i i ^ 2 - (lam - P i i) ^ 2 else 0) =
      (6 * lam - 3) ^ 2 + (2 * lam * 3 - 6 * lam ^ 2) := by
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.mul_sum, ← Finset.sum_mul]
    have e1 : ∑ i, (lam - P i i) = 6 * lam - 3 := by
      rw [Finset.sum_sub_distrib, ht]; simp
    have e2 : ∑ i, (P i i ^ 2 - (lam - P i i) ^ 2) = 2 * lam * 3 - 6 * lam ^ 2 := by
      have : ∀ i, P i i ^ 2 - (lam - P i i) ^ 2 = 2 * lam * P i i - lam ^ 2 := fun i => by ring
      simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, ht]; simp
    rw [e1, e2]; ring
  have half : 1 / 2 ≤ lam := by
    have : ∑ i, P i i ≤ ∑ _i : Fin 6, lam := Finset.sum_le_sum fun i _ => diag i
    rw [ht] at this; simp at this; linarith
  have q : 0 ≤ 5 * lam ^ 2 - 5 * lam + 1 := by nlinarith [tot, bd, ev]
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  by_contra hc
  push Not at hc
  nlinarith [Real.sqrt_nonneg 5]

lemma exists_perp (a b : Fin 3 → ℝ) : ∃ v : Fin 3 → ℝ, v ≠ 0 ∧
    ∑ k, a k * v k = 0 ∧ ∑ k, b k * v k = 0 := by
  have hdet : (Matrix.of ![a, b, 0] : Matrix (Fin 3) (Fin 3) ℝ).det = 0 := by
    apply Matrix.det_eq_zero_of_row_eq_zero 2; intro j; simp
  obtain ⟨v, hv, h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨v, hv, ?_, ?_⟩
  · simpa [Matrix.mulVec, dotProduct] using congrFun h 0
  · simpa [Matrix.mulVec, dotProduct] using congrFun h 1

/-- Two rows can be erased: the remaining ones still see every vector with weight `ℓ`. -/
lemma erase_two {A : Fin 6 → Fin 3 → ℝ} {ℓ : ℝ} (h : IsLower A ℓ) (i j : Fin 6)
    (hij : i ≠ j) (x : Fin 3 → ℝ) :
    ℓ * ∑ k, x k ^ 2 + (∑ k, A i k * x k) ^ 2 + (∑ k, A j k * x k) ^ 2
      ≤ ∑ n, (∑ k, A n k * x k) ^ 2 := by
  obtain ⟨v, hv, h1, h2⟩ := exists_perp (A i) (A j)
  have hpos : 0 < ∑ k, v k ^ 2 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨k, mem_univ _, (sq_nonneg _).lt_of_ne' (pow_ne_zero 2 hk)⟩
  set t := √((∑ k, x k ^ 2) / ∑ k, v k ^ 2) with ht
  have hx : 0 ≤ ∑ k, x k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ht2 : t ^ 2 * ∑ k, v k ^ 2 = ∑ k, x k ^ 2 := by
    rw [ht, Real.sq_sqrt (by positivity)]; field_simp
  have := (isLower_iff A ℓ).mp h x (fun k => t * v k)
  have e : ∑ k, (t * v k) ^ 2 = ∑ k, x k ^ 2 := by
    rw [← ht2, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e, min_self] at this
  have e3 : ∀ n, ∑ k, A n k * (t * v k) = t * ∑ k, A n k * v k := by
    intro n; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [e3] at this
  have b : ∑ n, min ((∑ k, A n k * x k) ^ 2) ((t * ∑ k, A n k * v k) ^ 2) ≤
      ∑ n, ((∑ k, A n k * x k) ^ 2 - (if n = i then (∑ k, A i k * x k) ^ 2 else 0)
        - (if n = j then (∑ k, A j k * x k) ^ 2 else 0)) := by
    refine Finset.sum_le_sum fun n _ => ?_
    by_cases hi : n = i
    · subst hi; simp [h1, hij]
    · by_cases hj : n = j
      · subst hj; simp [h2, hi]
      · simp [hi, hj]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at b
  linarith

/-- The matrix `A R`. -/
def proj (A : Fin 6 → Fin 3 → ℝ) (R : Fin 3 → Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => ∑ k, A i k * R k j

/-- The projection onto the range of `A`, its left inverse `R`, and the pair condition. -/
lemma proj_data (A : Fin 6 → Fin 3 → ℝ) (ℓ u : ℝ) (hℓ : 0 < ℓ) (hl : IsLower A ℓ)
    (hu : IsUpper A u) : 0 < u ∧ ∃ R : Fin 3 → Fin 6 → ℝ,
      (∀ k l, ∑ i, R k i * A i l = if k = l then 1 else 0) ∧
      (∀ i j, proj A R i j = proj A R j i) ∧
      (∀ i j, ∑ k, proj A R k i * proj A R k j = proj A R i j) ∧
      (∑ i, proj A R i i = 3) ∧
      (∀ i j, i ≠ j → ∀ a b : ℝ,
        (a * proj A R i i + b * proj A R i j) ^ 2 + (a * proj A R j i + b * proj A R j j) ^ 2
        ≤ (1 - ℓ / u) * ∑ k, (a * proj A R k i + b * proj A R k j) ^ 2) := by
  have hu' := (isUpper_iff A u).mp hu
  have her := erase_two hl
  set M : Matrix (Fin 6) (Fin 3) ℝ := Matrix.of A with hM
  have hMx : ∀ (x : Fin 3 → ℝ) n, (M *ᵥ x) n = ∑ k, A n k * x k := fun x n => rfl
  have low : ∀ x : Fin 3 → ℝ, ℓ * ∑ k, x k ^ 2 ≤ ∑ n, (∑ k, A n k * x k) ^ 2 := by
    intro x
    have := her 0 1 (by decide) x
    nlinarith [sq_nonneg (∑ k, A 0 k * x k), sq_nonneg (∑ k, A 1 k * x k)]
  have upos : 0 < u := by
    have h1 := low (fun _ => 1)
    have h2 := hu' (fun _ => 1)
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at h1 h2
    push_cast at h1 h2
    linarith
  set G := Mᵀ * M with hG
  have hdet : IsUnit G.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨x, hx, h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 : ∑ n, (∑ k, A n k * x k) ^ 2 = x ⬝ᵥ (G *ᵥ x) := by
      rw [hG, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [dotProduct, hMx, sq]
    rw [h, dotProduct_zero] at h1
    have h2 := low x
    rw [h1] at h2
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
    have : 0 < ∑ k, x k ^ 2 :=
      Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨k, mem_univ _, (sq_nonneg _).lt_of_ne' (pow_ne_zero 2 hk)⟩
    nlinarith
  set P := M * G⁻¹ * Mᵀ with hP
  have hGs : Gᵀ = G := by rw [hG, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hPs : Pᵀ = P := by
    rw [hP, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, hGs, Matrix.mul_assoc]
  have hPP : P * P = P := by
    calc P * P = M * (G⁻¹ * (Mᵀ * M) * G⁻¹) * Mᵀ := by rw [hP]; simp only [Matrix.mul_assoc]
      _ = P := by rw [← hG, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  have htr : P.trace = 3 := by
    rw [hP, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← hG, Matrix.mul_nonsing_inv _ hdet]
    simp
  have hs : ∀ i j, P i j = P j i := fun i j => congrFun (congrFun hPs j) i
  have hR : proj A (G⁻¹ * Mᵀ) = P := by
    rw [hP, Matrix.mul_assoc]; rfl
  refine ⟨upos, G⁻¹ * Mᵀ, ?_, by rw [hR]; exact hs, ?_, ?_, ?_⟩
  · intro k l
    have : (G⁻¹ * Mᵀ * M) k l = (1 : Matrix (Fin 3) (Fin 3) ℝ) k l := by
      rw [Matrix.mul_assoc, ← hG, Matrix.nonsing_inv_mul _ hdet]
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    exact this
  · rw [hR]
    exact (fun i j => by
      have := congrFun (congrFun hPP i) j
      rw [Matrix.mul_apply] at this
      rw [← this]; exact Finset.sum_congr rfl fun k _ => by rw [hs k i])
  · rw [hR]; simpa [Matrix.trace] using htr
  · rw [hR]
    exact (fun i j hij a b => by
      set z : Fin 6 → ℝ := fun k => a * (if k = i then 1 else 0) + b * (if k = j then 1 else 0)
        with hz
      set x := G⁻¹ *ᵥ (Mᵀ *ᵥ z) with hx
      have hAx : ∀ n, ∑ k, A n k * x k = a * P n i + b * P n j := by
        intro n
        rw [← hMx, hx, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hP]
        simp only [Matrix.mulVec, dotProduct, hz, mul_add, Finset.sum_add_distrib]
        simp [mul_comm]
      have h1 := her i j hij x
      have h2 := hu' x
      simp only [hAx] at h1 h2
      have h3 : ℓ / u * ∑ n, (a * P n i + b * P n j) ^ 2 ≤ ℓ * ∑ k, x k ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ upos]
        have := mul_le_mul_of_nonneg_left h2 hℓ.le
        linarith
      linarith)

/-- **Six vectors in space.** The squared condition number is at least `(5+√5)/2`. -/
theorem six_bound (A : Fin 6 → Fin 3 → ℝ) (ℓ u : ℝ) (hℓ : 0 < ℓ) (hl : IsLower A ℓ)
    (hu : IsUpper A u) : ℓ ≤ (5 - √5) / 10 * u := by
  obtain ⟨upos, R, -, hs, hp, ht, h⟩ := proj_data A ℓ u hℓ hl hu
  have main := welch _ (1 - ℓ / u) hs hp ht h
  have : ℓ / u ≤ (5 - √5) / 10 := by linarith
  rwa [div_le_iff₀ upos] at this

/-! ### The icosahedral frame -/

/-- The six lines through opposite vertices of the icosahedron. -/
noncomputable def icosa : Fin 6 → Fin 3 → ℝ :=
  ![![0, 1, (1 + √5) / 2], ![0, 1, -((1 + √5) / 2)], ![1, (1 + √5) / 2, 0],
    ![1, -((1 + √5) / 2), 0], ![(1 + √5) / 2, 0, 1], ![(1 + √5) / 2, 0, -1]]

lemma h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma two_lt : 2 < √5 := by
  rw [show (2 : ℝ) = √(2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma t014 (x y z : ℝ) : 2 * (x ^ 2 + y ^ 2 + z ^ 2) ≤
    (y + (1 + √5) / 2 * z) ^ 2 + (y - (1 + √5) / 2 * z) ^ 2 + ((1 + √5) / 2 * x + z) ^ 2 := by
  have h := mul_nonneg (sub_nonneg.mpr two_lt.le)
    (sq_nonneg ((y + (1 + √5) / 2 * z) - (y - (1 + √5) / 2 * z) + ((1 + √5) / 2 * x + z)))
  linear_combination h - (-√5*x^2/4 - √5*x*z - √5*z^2 + x^2/4 - x*z - 3*z^2/2) * h5

lemma t015 (x y z : ℝ) : 2 * (x ^ 2 + y ^ 2 + z ^ 2) ≤
    (y + (1 + √5) / 2 * z) ^ 2 + (y - (1 + √5) / 2 * z) ^ 2 + ((1 + √5) / 2 * x - z) ^ 2 := by
  have h := mul_nonneg (sub_nonneg.mpr two_lt.le)
    (sq_nonneg ((y + (1 + √5) / 2 * z) - (y - (1 + √5) / 2 * z) - ((1 + √5) / 2 * x - z)))
  linear_combination h - (-√5*x^2/4 + √5*x*z - √5*z^2 + x^2/4 + x*z - 3*z^2/2) * h5

lemma t023 (x y z : ℝ) : 2 * (x ^ 2 + y ^ 2 + z ^ 2) ≤
    (y + (1 + √5) / 2 * z) ^ 2 + (x + (1 + √5) / 2 * y) ^ 2 + (x - (1 + √5) / 2 * y) ^ 2 := by
  have h := mul_nonneg (sub_nonneg.mpr two_lt.le)
    (sq_nonneg ((y + (1 + √5) / 2 * z) + (x + (1 + √5) / 2 * y) - (x - (1 + √5) / 2 * y)))
  linear_combination h - (-√5*y^2 - √5*y*z - √5*z^2/4 - 3*y^2/2 - y*z + z^2/4) * h5

lemma t024 (x y z : ℝ) : 2 * (x ^ 2 + y ^ 2 + z ^ 2) ≤
    (y + (1 + √5) / 2 * z) ^ 2 + (x + (1 + √5) / 2 * y) ^ 2 + ((1 + √5) / 2 * x + z) ^ 2 := by
  have h := mul_nonneg (sub_nonneg.mpr two_lt.le)
    (sq_nonneg ((y + (1 + √5) / 2 * z) + (x + (1 + √5) / 2 * y) + ((1 + √5) / 2 * x + z)))
  linear_combination h - (-√5*x^2/4 - √5*x*y/2 - √5*x*z/2 - √5*y^2/4 - √5*y*z/2 - √5*z^2/4 - 3*x^2/4 - 2*x*y - 2*x*z - 3*y^2/4 - 2*y*z - 3*z^2/4) * h5

lemma t035 (x y z : ℝ) : 2 * (x ^ 2 + y ^ 2 + z ^ 2) ≤
    (y + (1 + √5) / 2 * z) ^ 2 + (x - (1 + √5) / 2 * y) ^ 2 + ((1 + √5) / 2 * x - z) ^ 2 := by
  have h := mul_nonneg (sub_nonneg.mpr two_lt.le)
    (sq_nonneg ((y + (1 + √5) / 2 * z) - (x - (1 + √5) / 2 * y) - ((1 + √5) / 2 * x - z)))
  linear_combination h - (-√5*x^2/4 + √5*x*y/2 + √5*x*z/2 - √5*y^2/4 - √5*y*z/2 - √5*z^2/4 - 3*x^2/4 + 2*x*y + 2*x*z - 3*y^2/4 - 2*y*z - 3*z^2/4) * h5

lemma t123 (x y z : ℝ) : 2 * (x ^ 2 + y ^ 2 + z ^ 2) ≤
    (y - (1 + √5) / 2 * z) ^ 2 + (x + (1 + √5) / 2 * y) ^ 2 + (x - (1 + √5) / 2 * y) ^ 2 := by
  have h := mul_nonneg (sub_nonneg.mpr two_lt.le)
    (sq_nonneg ((y - (1 + √5) / 2 * z) + (x + (1 + √5) / 2 * y) - (x - (1 + √5) / 2 * y)))
  linear_combination h - (-√5*y^2 + √5*y*z - √5*z^2/4 - 3*y^2/2 + y*z + z^2/4) * h5

lemma t125 (x y z : ℝ) : 2 * (x ^ 2 + y ^ 2 + z ^ 2) ≤
    (y - (1 + √5) / 2 * z) ^ 2 + (x + (1 + √5) / 2 * y) ^ 2 + ((1 + √5) / 2 * x - z) ^ 2 := by
  have h := mul_nonneg (sub_nonneg.mpr two_lt.le)
    (sq_nonneg ((y - (1 + √5) / 2 * z) + (x + (1 + √5) / 2 * y) + ((1 + √5) / 2 * x - z)))
  linear_combination h - (-√5*x^2/4 - √5*x*y/2 + √5*x*z/2 - √5*y^2/4 + √5*y*z/2 - √5*z^2/4 - 3*x^2/4 - 2*x*y + 2*x*z - 3*y^2/4 + 2*y*z - 3*z^2/4) * h5

lemma t134 (x y z : ℝ) : 2 * (x ^ 2 + y ^ 2 + z ^ 2) ≤
    (y - (1 + √5) / 2 * z) ^ 2 + (x - (1 + √5) / 2 * y) ^ 2 + ((1 + √5) / 2 * x + z) ^ 2 := by
  have h := mul_nonneg (sub_nonneg.mpr two_lt.le)
    (sq_nonneg ((y - (1 + √5) / 2 * z) - (x - (1 + √5) / 2 * y) - ((1 + √5) / 2 * x + z)))
  linear_combination h - (-√5*x^2/4 + √5*x*y/2 - √5*x*z/2 - √5*y^2/4 + √5*y*z/2 - √5*z^2/4 - 3*x^2/4 + 2*x*y - 2*x*z - 3*y^2/4 + 2*y*z - 3*z^2/4) * h5

lemma t245 (x y z : ℝ) : 2 * (x ^ 2 + y ^ 2 + z ^ 2) ≤
    (x + (1 + √5) / 2 * y) ^ 2 + ((1 + √5) / 2 * x + z) ^ 2 + ((1 + √5) / 2 * x - z) ^ 2 := by
  have h := mul_nonneg (sub_nonneg.mpr two_lt.le)
    (sq_nonneg ((x + (1 + √5) / 2 * y) + ((1 + √5) / 2 * x + z) + ((1 + √5) / 2 * x - z)))
  linear_combination h - (-√5*x^2 - √5*x*y - √5*y^2/4 - 3*x^2/2 - x*y + y^2/4) * h5

lemma t345 (x y z : ℝ) : 2 * (x ^ 2 + y ^ 2 + z ^ 2) ≤
    (x - (1 + √5) / 2 * y) ^ 2 + ((1 + √5) / 2 * x + z) ^ 2 + ((1 + √5) / 2 * x - z) ^ 2 := by
  have h := mul_nonneg (sub_nonneg.mpr two_lt.le)
    (sq_nonneg ((x - (1 + √5) / 2 * y) + ((1 + √5) / 2 * x + z) + ((1 + √5) / 2 * x - z)))
  linear_combination h - (-√5*x^2 + √5*x*y - √5*y^2/4 - 3*x^2/2 + x*y + y^2/4) * h5

lemma icosa_eval (x : Fin 3 → ℝ) :
    (∑ k, icosa 0 k * x k = x 1 + (1 + √5) / 2 * x 2) ∧
    (∑ k, icosa 1 k * x k = x 1 - (1 + √5) / 2 * x 2) ∧
    (∑ k, icosa 2 k * x k = x 0 + (1 + √5) / 2 * x 1) ∧
    (∑ k, icosa 3 k * x k = x 0 - (1 + √5) / 2 * x 1) ∧
    (∑ k, icosa 4 k * x k = (1 + √5) / 2 * x 0 + x 2) ∧
    (∑ k, icosa 5 k * x k = (1 + √5) / 2 * x 0 - x 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [icosa, Fin.sum_univ_three] <;> ring

/-- One class of any two-colouring of the six lines contains one of the ten good triples. -/
lemma colour : ∀ c : Fin 6 → Bool,
    (c 0 = c 1 ∧ c 1 = c 4) ∨ (c 0 = c 1 ∧ c 1 = c 5) ∨ (c 0 = c 2 ∧ c 2 = c 3) ∨
    (c 0 = c 2 ∧ c 2 = c 4) ∨ (c 0 = c 3 ∧ c 3 = c 5) ∨ (c 1 = c 2 ∧ c 2 = c 3) ∨
    (c 1 = c 2 ∧ c 2 = c 5) ∨ (c 1 = c 3 ∧ c 3 = c 4) ∨ (c 2 = c 4 ∧ c 4 = c 5) ∨
    (c 3 = c 4 ∧ c 4 = c 5) := by decide

lemma pick {p q r p' q' r' a b : ℝ} (cp cq cr : Bool) (h1 : cp = cq) (h2 : cq = cr)
    (hp : if cp then p ≤ p' else p' ≤ p) (hq : if cq then q ≤ q' else q' ≤ q)
    (hr : if cr then r ≤ r' else r' ≤ r) (ha : 2 * a ≤ p + q + r) (hb : 2 * b ≤ p' + q' + r') :
    2 * min a b ≤ min p p' + min q q' + min r r' := by
  subst h1; subst h2
  cases cp
  · simp only [Bool.false_eq_true, ite_false] at hp hq hr
    rw [min_eq_right hp, min_eq_right hq, min_eq_right hr]
    linarith [min_le_right a b]
  · simp only [ite_true] at hp hq hr
    rw [min_eq_left hp, min_eq_left hq, min_eq_left hr]
    linarith [min_le_left a b]

theorem icosa_lower : IsLower icosa 2 := by
  rw [isLower_iff]
  intro u v
  obtain ⟨u0, u1, u2, u3, u4, u5⟩ := icosa_eval u
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := icosa_eval v
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_six,
    u0, u1, u2, u3, u4, u5, v0, v1, v2, v3, v4, v5]
  have nn : ∀ s t : ℝ, 0 ≤ min (s ^ 2) (t ^ 2) := fun s t => le_min (sq_nonneg _) (sq_nonneg _)
  have cc : ∀ s t : ℝ, if decide (s ≤ t) then s ≤ t else t ≤ s := by
    intro s t; by_cases h : s ≤ t
    · simp [h]
    · simp [h, (not_le.mp h).le]
  have n0 := nn (u 1 + (1 + √5) / 2 * u 2) (v 1 + (1 + √5) / 2 * v 2)
  have n1 := nn (u 1 - (1 + √5) / 2 * u 2) (v 1 - (1 + √5) / 2 * v 2)
  have n2 := nn (u 0 + (1 + √5) / 2 * u 1) (v 0 + (1 + √5) / 2 * v 1)
  have n3 := nn (u 0 - (1 + √5) / 2 * u 1) (v 0 - (1 + √5) / 2 * v 1)
  have n4 := nn ((1 + √5) / 2 * u 0 + u 2) ((1 + √5) / 2 * v 0 + v 2)
  have n5 := nn ((1 + √5) / 2 * u 0 - u 2) ((1 + √5) / 2 * v 0 - v 2)
  have c0 := cc ((u 1 + (1 + √5) / 2 * u 2) ^ 2) ((v 1 + (1 + √5) / 2 * v 2) ^ 2)
  have c1 := cc ((u 1 - (1 + √5) / 2 * u 2) ^ 2) ((v 1 - (1 + √5) / 2 * v 2) ^ 2)
  have c2 := cc ((u 0 + (1 + √5) / 2 * u 1) ^ 2) ((v 0 + (1 + √5) / 2 * v 1) ^ 2)
  have c3 := cc ((u 0 - (1 + √5) / 2 * u 1) ^ 2) ((v 0 - (1 + √5) / 2 * v 1) ^ 2)
  have c4 := cc (((1 + √5) / 2 * u 0 + u 2) ^ 2) (((1 + √5) / 2 * v 0 + v 2) ^ 2)
  have c5 := cc (((1 + √5) / 2 * u 0 - u 2) ^ 2) (((1 + √5) / 2 * v 0 - v 2) ^ 2)
  rcases colour ![_, _, _, _, _, _] with h | h | h | h | h | h | h | h | h | h
  · have := pick _ _ _ h.1 h.2 c0 c1 c4 (t014 (u 0) (u 1) (u 2)) (t014 (v 0) (v 1) (v 2))
    linarith
  · have := pick _ _ _ h.1 h.2 c0 c1 c5 (t015 (u 0) (u 1) (u 2)) (t015 (v 0) (v 1) (v 2))
    linarith
  · have := pick _ _ _ h.1 h.2 c0 c2 c3 (t023 (u 0) (u 1) (u 2)) (t023 (v 0) (v 1) (v 2))
    linarith
  · have := pick _ _ _ h.1 h.2 c0 c2 c4 (t024 (u 0) (u 1) (u 2)) (t024 (v 0) (v 1) (v 2))
    linarith
  · have := pick _ _ _ h.1 h.2 c0 c3 c5 (t035 (u 0) (u 1) (u 2)) (t035 (v 0) (v 1) (v 2))
    linarith
  · have := pick _ _ _ h.1 h.2 c1 c2 c3 (t123 (u 0) (u 1) (u 2)) (t123 (v 0) (v 1) (v 2))
    linarith
  · have := pick _ _ _ h.1 h.2 c1 c2 c5 (t125 (u 0) (u 1) (u 2)) (t125 (v 0) (v 1) (v 2))
    linarith
  · have := pick _ _ _ h.1 h.2 c1 c3 c4 (t134 (u 0) (u 1) (u 2)) (t134 (v 0) (v 1) (v 2))
    linarith
  · have := pick _ _ _ h.1 h.2 c2 c4 c5 (t245 (u 0) (u 1) (u 2)) (t245 (v 0) (v 1) (v 2))
    linarith
  · have := pick _ _ _ h.1 h.2 c3 c4 c5 (t345 (u 0) (u 1) (u 2)) (t345 (v 0) (v 1) (v 2))
    linarith

theorem icosa_upper : IsUpper icosa (5 + √5) := by
  rw [isUpper_iff]
  intro x
  obtain ⟨u0, u1, u2, u3, u4, u5⟩ := icosa_eval x
  rw [Fin.sum_univ_three, Fin.sum_univ_six, u0, u1, u2, u3, u4, u5]
  refine le_of_eq ?_
  linear_combination (x 0 ^ 2 / 2 + x 1 ^ 2 / 2 + x 2 ^ 2 / 2) * h5

lemma icosa_ratio : (2 : ℝ) = (5 - √5) / 10 * (5 + √5) := by linear_combination (1 / 10) * h5

/-! ### Six vectors: equality forces a tight frame -/

lemma welch_eq (P : Matrix (Fin 6) (Fin 6) ℝ) (hs : ∀ i j, P i j = P j i)
    (hp : ∀ i j, ∑ k, P k i * P k j = P i j) (ht : ∑ i, P i i = 3)
    (off : ∀ i j, i ≠ j → P i j ^ 2 ≤ ((5 + √5) / 10 - P i i) * ((5 + √5) / 10 - P j j)) :
    (∀ i, P i i = 1 / 2) ∧ ∀ i j, i ≠ j → P i j ^ 2 = 1 / 20 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h50 : 0 < √5 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = (5 + √5) / 10 := ⟨_, rfl⟩
  rw [← hlam] at off
  have hq : 5 * lam ^ 2 - 5 * lam + 1 = 0 := by rw [hlam]; linear_combination (1 / 20) * h5
  have row : ∀ i, ∑ j, P i j ^ 2 = P i i := by
    intro i
    rw [← hp i i]
    exact Finset.sum_congr rfl fun k _ => by rw [hs i k]; ring
  set F : Fin 6 → Fin 6 → ℝ := fun i j => (lam - P i i) * (lam - P j j) +
        (if i = j then P i i ^ 2 - (lam - P i i) ^ 2 else 0) - P i j ^ 2 with hF
  have F0 : ∀ i j, 0 ≤ F i j := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp only [hF, ite_true]; exact le_of_eq (by ring)
    · simp only [hF, hij, ite_false]; linarith [off i j hij]
  have e1 : ∑ i, (lam - P i i) = 6 * lam - 3 := by
    rw [Finset.sum_sub_distrib, ht]; simp
  have rowF : ∀ i, ∑ j, F i j = (lam - P i i) * (6 * lam - 3) +
      (P i i ^ 2 - (lam - P i i) ^ 2) - P i i := by
    intro i
    simp only [hF, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, ← Finset.mul_sum, row]
    rw [← Finset.sum_sub_distrib, e1]
  have tot : ∑ i, ∑ j, F i j = 0 := by
    have : ∀ i, (lam - P i i) * (6 * lam - 3) + (P i i ^ 2 - (lam - P i i) ^ 2) - P i i =
        (5 * lam ^ 2 - 3 * lam) + (2 - 4 * lam) * P i i := fun i => by ring
    simp only [rowF, this, Finset.sum_add_distrib, ← Finset.mul_sum, ht]
    simp
    linear_combination 6 * hq
  have F1 : ∀ i j, F i j = 0 := by
    intro i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      fun i _ => Finset.sum_nonneg fun j _ => F0 i j).mp tot i (mem_univ _)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => F0 i j).mp h1 j (mem_univ _)
  have hd : ∀ i, P i i = 1 / 2 := by
    intro i
    have h1 := rowF i
    simp only [F1, Finset.sum_const_zero] at h1
    have h2 : (4 * lam - 2) * (P i i - 1 / 2) = 0 := by linear_combination h1 + hq
    have h3 : 4 * lam - 2 ≠ 0 := by rw [hlam]; intro h; linarith
    linarith [(mul_eq_zero.mp h2).resolve_left h3]
  refine ⟨hd, fun i j hij => ?_⟩
  have := F1 i j
  simp only [hF, hij, ite_false, hd] at this
  linear_combination -this + (1 / 5) * hq

/-- **Six vectors in space, equality.** At the least ratio the frame is tight. -/
theorem six_tight (A : Fin 6 → Fin 3 → ℝ) (ℓ u : ℝ) (hℓ : 0 < ℓ) (hl : IsLower A ℓ)
    (hu : IsUpper A u) (he : ℓ = (5 - √5) / 10 * u) (x : Fin 3 → ℝ) :
    ∑ i, (∑ k, A i k * x k) ^ 2 = u * ∑ k, x k ^ 2 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h50 : 0 ≤ √5 := Real.sqrt_nonneg _
  have hu' := (isUpper_iff A u).mp hu
  have her := erase_two hl
  obtain ⟨upos, R, hRA, hs, hp, ht, hoff⟩ := proj_data A ℓ u hℓ hl hu
  set P : Matrix (Fin 6) (Fin 6) ℝ := proj A R with hP
  have hRP : ∀ k j, ∑ i, R k i * P i j = R k j := by
    intro k j
    simp only [hP, proj, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ l, ∑ i, R k i * (A i l * R l j) = (if k = l then 1 else 0) * R l j := by
      intro l; rw [← hRA k l, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    simp [this]
  have hlam : 1 - ℓ / u = (5 + √5) / 10 := by
    rw [he, mul_div_assoc, div_self upos.ne']; ring
  rw [hlam] at hoff
  obtain ⟨hd, hg⟩ := welch_eq P hs hp ht (welch_core P _ hs hp ht hoff).2
  set r : Fin 6 → ℝ := fun i => ∑ k, R k i ^ 2 with hr
  set T : Fin 6 → Fin 6 → ℝ := fun i j => ∑ k, R k i * R k j with hT
  set W := ∑ i, r i with hW
  -- each pair
  have pair : ∀ i j, i ≠ j → ℓ * (r i + r j + 4 * √5 * (P i j * T i j)) ≤ 2 / 5 := by
    intro i j hij
    have hx := her i j hij (fun k => R k i + 2 * √5 * P i j * R k j)
    have e : ∀ n, ∑ k, A n k * (R k i + 2 * √5 * P i j * R k j) =
        P n i + 2 * √5 * P i j * P n j := by
      intro n; simp only [hP, proj, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [e] at hx
    have hs2 : (2 * √5 * P i j) ^ 2 = 1 := by
      rw [mul_pow, mul_pow, h5, hg i j hij]; norm_num
    have e1 : ∑ k, (R k i + 2 * √5 * P i j * R k j) ^ 2 =
        r i + r j + 4 * √5 * (P i j * T i j) := by
      have : ∀ k, (R k i + 2 * √5 * P i j * R k j) ^ 2 =
          R k i ^ 2 + R k j ^ 2 + 4 * √5 * (P i j * (R k i * R k j)) := by
        intro k; linear_combination R k j ^ 2 * hs2
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hr, hT]
    have e2 : ∑ n, (P n i + 2 * √5 * P i j * P n j) ^ 2 = 1 + √5 / 5 := by
      have : ∀ n, (P n i + 2 * √5 * P i j * P n j) ^ 2 =
          P n i * P n i + P n j * P n j + 4 * √5 * P i j * (P n i * P n j) := by
        intro n; linear_combination P n j ^ 2 * hs2
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hp, hd]
      linear_combination 4 * √5 * hg i j hij
    rw [e1, e2, hs j i, hd i, hd j] at hx
    have q1 : (1 / 2 + 2 * √5 * P i j * P i j) ^ 2 + (P i j + 2 * √5 * P i j * (1 / 2)) ^ 2 =
        3 / 5 + √5 / 5 := by
      have h20 := hg i j hij
      have a1 : 2 * √5 * P i j * P i j = √5 / 10 := by linear_combination 2 * √5 * h20
      rw [a1]
      linear_combination (1 + √5) ^ 2 * h20 + (1 / 100 + 1 / 20) * h5
    linarith
  have PT : ∑ i, ∑ j, P i j * T i j = W := by
    have : ∀ i, ∑ j, P i j * T i j = r i := by
      intro i
      simp only [hT, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sq]; nth_rewrite 3 [← hRP k i]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hs i j]; ring
    simp only [this, hW]
  have Tii : ∀ i, T i i = r i := fun i => Finset.sum_congr rfl fun k _ => by ring
  have total : ℓ * ((10 + 2 * √5) * W) ≤ 12 := by
    have b : ∑ i, ∑ j, (ℓ * (r i + r j + 4 * √5 * (P i j * T i j)) -
        if i = j then ℓ * ((2 + 2 * √5) * r i) else 0) ≤
        ∑ i : Fin 6, ∑ j : Fin 6, ((2 : ℝ) / 5 - if i = j then 2 / 5 else 0) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp only [ite_true, hd, Tii]; exact le_of_eq (by ring)
      · simpa [hij] using pair i j hij
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.mul_sum, Finset.sum_add_distrib, PT, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← hW] at b
    push_cast at b
    linarith
  have uW : u * W ≤ 3 := by
    rw [he] at total
    have : (5 - √5) / 10 * u * ((10 + 2 * √5) * W) = 4 * (u * W) := by
      linear_combination (-(1 / 5)) * u * W * h5
    linarith
  have col : ∀ k, ∑ i, A i k ^ 2 ≤ u := by
    intro k
    have := hu' (fun l => if l = k then 1 else 0)
    simpa using this
  have RA : ∑ k, ∑ i, R k i * A i k = 3 := by simp [hRA]
  have W' : ∑ k, ∑ i, R k i ^ 2 = W := by rw [hW]; simp only [hr]; rw [Finset.sum_comm]
  have zero : ∑ k, ∑ i, (u * R k i - A i k) ^ 2 ≤ 0 := by
    have e : ∀ k i, (u * R k i - A i k) ^ 2 =
        u ^ 2 * R k i ^ 2 - 2 * u * (R k i * A i k) + A i k ^ 2 := fun k i => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, W', RA]
    have : ∑ k, ∑ i, A i k ^ 2 ≤ ∑ _k : Fin 3, u := Finset.sum_le_sum fun k _ => col k
    simp at this
    nlinarith
  have AR : ∀ i k, A i k = u * R k i := by
    intro i k
    have n : ∀ k, 0 ≤ ∑ i, (u * R k i - A i k) ^ 2 := fun k =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have z := le_antisymm zero (Finset.sum_nonneg fun k _ => n k)
    have z1 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => n k).mp z k (mem_univ _)
    have z2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp z1 i (mem_univ _)
    linarith [pow_eq_zero_iff (two_ne_zero) |>.mp z2]
  have step : ∀ i, (∑ k, A i k * x k) ^ 2 =
      ∑ l, ∑ k, u * (x l * x k * (R l i * A i k)) := by
    intro i
    rw [sq]
    nth_rewrite 1 [show ∑ k, A i k * x k = ∑ l, u * R l i * x l from
      Finset.sum_congr rfl fun l _ => by rw [AR i l]]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [step]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hRA]
  congr 1
  rw [Finset.sum_eq_single l]
  · rw [if_pos rfl]; ring
  · intro k _ hk; rw [if_neg (Ne.symm hk)]; ring
  · intro h; exact absurd (mem_univ _) h

/-- **Conjecture for six vectors in space.** Every optimal frame is tight, and an optimal one has
squared condition number `(5+√5)/2`. -/
theorem six_optimal_tight (A : Fin 6 → Fin 3 → ℝ) (hA : IsOptimal A) : IsTight A := by
  obtain ⟨ℓ, u, hℓ, hl, hu, hopt⟩ := hA
  have h1 := hopt icosa 2 (5 + √5) icosa_lower icosa_upper
  have h2 := six_bound A ℓ u hℓ hl hu
  have h3 : ℓ = (5 - √5) / 10 * u := by
    refine le_antisymm h2 ?_
    have hp : 0 < 5 + √5 := by positivity
    rw [icosa_ratio] at h1
    refine le_of_mul_le_mul_right ?_ hp
    linarith
  exact ⟨u, six_tight A ℓ u hℓ hl hu h3⟩

/-- The icosahedral frame is optimal. -/
theorem icosa_optimal : IsOptimal icosa := by
  refine ⟨2, 5 + √5, by norm_num, icosa_lower, icosa_upper, fun B ℓ' u' hl hu => ?_⟩
  have hp : 0 < 5 + √5 := by positivity
  have hu0 : 0 ≤ u' := by
    have := (isUpper_iff B u').mp hu (fun _ => 1)
    have h0 : 0 ≤ ∑ i, (∑ k, B i k * (1 : ℝ)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    simp at this h0
    linarith
  rcases le_or_gt ℓ' 0 with h | h
  · nlinarith [mul_nonneg (neg_nonneg.mpr h) hp.le]
  · have := mul_le_mul_of_nonneg_right (six_bound B ℓ' u' h hl hu) hp.le
    calc ℓ' * (5 + √5) ≤ (5 - √5) / 10 * u' * (5 + √5) := this
      _ = 2 * u' := by rw [icosa_ratio]; ring

/-! ### Planar frames -/

/-- Smaller eigenvalue of the symmetric matrix `[[a, c], [c, b]]`. -/
noncomputable def lam (a b c : ℝ) : ℝ := (a + b - √((a - b) ^ 2 + 4 * c ^ 2)) / 2

lemma lam_facts (a b c : ℝ) : lam a b c ≤ a ∧ lam a b c ≤ b ∧
    (a - lam a b c) * (b - lam a b c) = c ^ 2 := by
  have h0 : 0 ≤ (a - b) ^ 2 + 4 * c ^ 2 := by positivity
  have hr := Real.sqrt_nonneg ((a - b) ^ 2 + 4 * c ^ 2)
  have hr2 := Real.sq_sqrt h0
  have h1 : |a - b| ≤ √((a - b) ^ 2 + 4 * c ^ 2) := by
    apply Real.abs_le_sqrt; nlinarith [sq_nonneg c]
  obtain ⟨h2, h3⟩ := abs_le.mp h1
  unfold lam
  refine ⟨by linarith, by linarith, ?_⟩
  linear_combination (1 / 4) * hr2

lemma lam_le (a b c x y : ℝ) :
    lam a b c * (x ^ 2 + y ^ 2) ≤ a * x ^ 2 + 2 * c * x * y + b * y ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := lam_facts a b c
  set l := lam a b c
  rcases h1.eq_or_lt with h | h
  · have hc : c = 0 := by
      have : c ^ 2 = 0 := by rw [← h3, h]; ring
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    subst hc
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sq_nonneg y)]
  · have h4 : 0 < a - l := sub_pos.mpr h
    have h5 : 0 ≤ (a - l) * ((a - l) * x ^ 2 + 2 * c * x * y + (b - l) * y ^ 2) := by
      have : (a - l) * ((a - l) * x ^ 2 + 2 * c * x * y + (b - l) * y ^ 2) =
          ((a - l) * x + c * y) ^ 2 := by linear_combination y ^ 2 * h3
      rw [this]; positivity
    have := nonneg_of_mul_nonneg_right h5 h4
    linarith

lemma lam_attained (a b c : ℝ) : ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧
    a * x + c * y = lam a b c * x ∧ c * x + b * y = lam a b c * y := by
  obtain ⟨h1, h2, h3⟩ := lam_facts a b c
  set l := lam a b c
  by_cases hb : b - l = 0
  · have hc : c = 0 := by
      have : c ^ 2 = 0 := by rw [← h3, hb]; ring
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    exact ⟨0, 1, by norm_num, by rw [hc]; ring, by linarith⟩
  · have hp : 0 < (b - l) ^ 2 + c ^ 2 := by positivity
    set r := √((b - l) ^ 2 + c ^ 2) with hr
    have hr0 : 0 < r := Real.sqrt_pos.mpr hp
    have hr2 : r ^ 2 = (b - l) ^ 2 + c ^ 2 := Real.sq_sqrt hp.le
    refine ⟨(b - l) / r, -c / r, ?_, ?_, ?_⟩
    · rw [div_pow, div_pow, ← add_div, hr2, neg_sq, div_self hp.ne']
    · field_simp; linear_combination h3
    · field_simp; ring

lemma lam_attained' (a b c : ℝ) : ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧
    c * x + b * y = lam a b c * y ∧
    a * x ^ 2 + 2 * c * x * y + b * y ^ 2 = lam a b c := by
  obtain ⟨x, y, h, h1, h2⟩ := lam_attained a b c
  exact ⟨x, y, h, h2, by linear_combination x * h1 + y * h2 + lam a b c * h⟩

lemma lam_diag (a b : ℝ) : min a b ≤ lam a b 0 := by
  obtain ⟨x, y, h, -, h2⟩ := lam_attained' a b 0
  have h3 := mul_le_mul_of_nonneg_right (min_le_left a b) (sq_nonneg x)
  have h4 := mul_le_mul_of_nonneg_right (min_le_right a b) (sq_nonneg y)
  have h5 : min a b * (x ^ 2 + y ^ 2) = min a b := by rw [h, mul_one]
  nlinarith

/-- Stretching the second coordinate cannot lower the smaller eigenvalue. -/
lemma lam_stretch (a b c s : ℝ) (hs : 1 < s) (h0 : 0 ≤ lam a b c) :
    lam a b c ≤ lam a (s ^ 2 * b) (s * c) ∧
    (lam a (s ^ 2 * b) (s * c) = lam a b c → 0 < lam a b c → c = 0 ∧ lam a b c = a) := by
  obtain ⟨x, y, h, h1, h2⟩ := lam_attained' a (s ^ 2 * b) (s * c)
  have h3 := lam_le a b c x (s * y)
  have h4 : lam a b c * (x ^ 2 + (s * y) ^ 2) = lam a b c + lam a b c * ((s ^ 2 - 1) * y ^ 2) := by
    linear_combination lam a b c * h
  have h5 : 0 ≤ (s ^ 2 - 1) * y ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg y)
  have h6 := mul_nonneg h0 h5
  refine ⟨by nlinarith, fun he hp => ?_⟩
  have h7 : lam a b c * ((s ^ 2 - 1) * y ^ 2) = 0 := by nlinarith
  have h8 : (s ^ 2 - 1) * y ^ 2 = 0 := (mul_eq_zero.mp h7).resolve_left hp.ne'
  have h9 : y = 0 := by
    have := (mul_eq_zero.mp h8).resolve_left (by nlinarith)
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  subst h9
  have hx : x ≠ 0 := by rintro rfl; norm_num at h
  have hc : c = 0 := by
    have : s * c * x = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact (mul_eq_zero.mp h').resolve_left (by linarith)
    · exact absurd h' hx
  refine ⟨hc, ?_⟩
  rw [← he]
  have hx2 : x ^ 2 = 1 := by linarith
  rw [← h2, hx2]; ring

variable {m : ℕ}

/-- Contribution of a splitting `S`, `Sᶜ` of the rows `(p i, q i)`. -/
noncomputable def val (p q : Fin m → ℝ) (S : Finset (Fin m)) : ℝ :=
  lam (∑ i ∈ S, p i ^ 2) (∑ i ∈ S, q i ^ 2) (∑ i ∈ S, p i * q i) +
  lam (∑ i ∈ Sᶜ, p i ^ 2) (∑ i ∈ Sᶜ, q i ^ 2) (∑ i ∈ Sᶜ, p i * q i)

lemma form_eq (p q : Fin m → ℝ) (S : Finset (Fin m)) (x y : ℝ) :
    ∑ i ∈ S, (p i * x + q i * y) ^ 2 = (∑ i ∈ S, p i ^ 2) * x ^ 2 +
      2 * (∑ i ∈ S, p i * q i) * x * y + (∑ i ∈ S, q i ^ 2) * y ^ 2 := by
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma lam_sum_nonneg (p q : Fin m → ℝ) (S : Finset (Fin m)) :
    0 ≤ lam (∑ i ∈ S, p i ^ 2) (∑ i ∈ S, q i ^ 2) (∑ i ∈ S, p i * q i) := by
  obtain ⟨x, y, -, -, h⟩ := lam_attained' (∑ i ∈ S, p i ^ 2) (∑ i ∈ S, q i ^ 2) (∑ i ∈ S, p i * q i)
  rw [← h, ← form_eq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma val_compl (p q : Fin m → ℝ) (S : Finset (Fin m)) : val p q Sᶜ = val p q S := by
  unfold val; rw [compl_compl, add_comm]

lemma lower_iff_val (p q : Fin m → ℝ) (ℓ : ℝ) :
    IsLower (fun i => ![p i, q i]) ℓ ↔ ∀ S, ℓ ≤ val p q S := by
  rw [isLower_iff]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · intro h S
    obtain ⟨x, y, h1, -, h2⟩ :=
      lam_attained' (∑ i ∈ S, p i ^ 2) (∑ i ∈ S, q i ^ 2) (∑ i ∈ S, p i * q i)
    obtain ⟨x', y', h1', -, h2'⟩ :=
      lam_attained' (∑ i ∈ Sᶜ, p i ^ 2) (∑ i ∈ Sᶜ, q i ^ 2) (∑ i ∈ Sᶜ, p i * q i)
    have := h ![x, y] ![x', y']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h1, h1', min_self, mul_one] at this
    refine this.trans ?_
    unfold val
    rw [← h2, ← h2', ← form_eq, ← form_eq, ← Finset.sum_add_sum_compl S]
    exact add_le_add (Finset.sum_le_sum fun _ _ => min_le_left _ _)
      (Finset.sum_le_sum fun _ _ => min_le_right _ _)
  · intro h u v
    set S := Finset.univ.filter
      (fun i => (p i * u 0 + q i * u 1) ^ 2 ≤ (p i * v 0 + q i * v 1) ^ 2) with hS
    have e1 : ∑ i ∈ S, min ((p i * u 0 + q i * u 1) ^ 2) ((p i * v 0 + q i * v 1) ^ 2) =
        ∑ i ∈ S, (p i * u 0 + q i * u 1) ^ 2 :=
      Finset.sum_congr rfl fun i hi => min_eq_left (by simpa [hS] using hi)
    have e2 : ∑ i ∈ Sᶜ, min ((p i * u 0 + q i * u 1) ^ 2) ((p i * v 0 + q i * v 1) ^ 2) =
        ∑ i ∈ Sᶜ, (p i * v 0 + q i * v 1) ^ 2 :=
      Finset.sum_congr rfl fun i hi => min_eq_right (by
        have : ¬ (p i * u 0 + q i * u 1) ^ 2 ≤ (p i * v 0 + q i * v 1) ^ 2 := by
          simpa [hS] using hi
        exact (not_le.mp this).le)
    rw [← Finset.sum_add_sum_compl S, e1, e2, form_eq, form_eq]
    have l1 := lam_le (∑ i ∈ S, p i ^ 2) (∑ i ∈ S, q i ^ 2) (∑ i ∈ S, p i * q i) (u 0) (u 1)
    have l2 := lam_le (∑ i ∈ Sᶜ, p i ^ 2) (∑ i ∈ Sᶜ, q i ^ 2) (∑ i ∈ Sᶜ, p i * q i) (v 0) (v 1)
    have n1 := lam_sum_nonneg p q S
    have n2 := lam_sum_nonneg p q Sᶜ
    have hv := h S
    unfold val at hv
    set M := min (u 0 ^ 2 + u 1 ^ 2) (v 0 ^ 2 + v 1 ^ 2) with hM
    have m0 : 0 ≤ M := le_min (by positivity) (by positivity)
    have m1 := mul_le_mul_of_nonneg_left (min_le_left (u 0 ^ 2 + u 1 ^ 2) (v 0 ^ 2 + v 1 ^ 2)) n1
    have m2 := mul_le_mul_of_nonneg_left (min_le_right (u 0 ^ 2 + u 1 ^ 2) (v 0 ^ 2 + v 1 ^ 2)) n2
    have m3 := mul_le_mul_of_nonneg_right hv m0
    rw [← hM] at m1 m2
    linarith [add_mul (lam (∑ i ∈ S, p i ^ 2) (∑ i ∈ S, q i ^ 2) (∑ i ∈ S, p i * q i))
      (lam (∑ i ∈ Sᶜ, p i ^ 2) (∑ i ∈ Sᶜ, q i ^ 2) (∑ i ∈ Sᶜ, p i * q i)) M]

lemma continuous_lam {f g h : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) : Continuous fun t => lam (f t) (g t) (h t) := by
  unfold lam
  exact ((hf.add hg).sub (((hf.sub hg).pow 2).add (continuous_const.mul (hh.pow 2))).sqrt).div_const 2

/-- A normalised planar frame whose second eigenvalue is below one can be improved. -/
lemma improve (p q : Fin m → ℝ) (ℓ : ℝ) (hp : ∑ i, p i ^ 2 = 1) (hpq : ∑ i, p i * q i = 0)
    (hq : ∑ i, q i ^ 2 < 1) (hℓ : 0 < ℓ) (hv : ∀ S, ℓ ≤ val p q S) :
    ∃ p' q' : Fin m → ℝ, ∃ ℓ' : ℝ, ℓ < ℓ' ∧ ∑ i, p' i ^ 2 = 1 ∧ ∑ i, p' i * q' i = 0 ∧
      ∑ i, q' i ^ 2 = 1 ∧ ∀ S, ℓ' ≤ val p' q' S := by
  set θ := ∑ i, q i ^ 2 with hθ
  -- splitting sums
  have spl : ∀ (f : Fin m → ℝ) (S : Finset (Fin m)), ∑ i ∈ S, f i + ∑ i ∈ Sᶜ, f i = ∑ i, f i :=
    fun f S => Finset.sum_add_sum_compl S f
  have hθ0 : 0 < θ := by
    have h1 := hv univ
    unfold val at h1
    have h2 := (lam_facts (∑ i, p i ^ 2) (∑ i, q i ^ 2) (∑ i, p i * q i)).2.1
    have h3 := (lam_facts (∑ i ∈ (univ : Finset (Fin m))ᶜ, p i ^ 2) (∑ i ∈ univᶜ, q i ^ 2)
      (∑ i ∈ univᶜ, p i * q i)).2.1
    have h4 : ∑ i ∈ (univ : Finset (Fin m))ᶜ, q i ^ 2 = 0 := by simp
    linarith
  have hl1 : ℓ < 1 := by
    obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
      by_contra hc
      push Not at hc
      simp [hc] at hp
    have h1 := hv {i}
    unfold val at h1
    have h2 := lam_le (∑ j ∈ {i}, p j ^ 2) (∑ j ∈ {i}, q j ^ 2) (∑ j ∈ {i}, p j * q j) (q i) (-p i)
    have h3 := (lam_facts (∑ j ∈ {i}ᶜ, p j ^ 2) (∑ j ∈ {i}ᶜ, q j ^ 2)
      (∑ j ∈ {i}ᶜ, p j * q j)).1
    have h4 := spl (fun j => p j ^ 2) {i}
    simp only [Finset.sum_singleton] at h1 h2 h4
    have h5 : 0 < p i ^ 2 := by positivity
    have h6 : lam (p i ^ 2) (q i ^ 2) (p i * q i) ≤ 0 := by
      by_contra hc
      push Not at hc
      have := mul_pos hc (by rw [neg_sq]; positivity : 0 < q i ^ 2 + (-p i) ^ 2)
      nlinarith
    linarith
  set s := 1 / √θ with hs
  have hsθ : s ^ 2 * θ = 1 := by
    rw [hs, div_pow, Real.sq_sqrt hθ0.le]; field_simp
  have hs1 : 1 < s := by
    rw [hs, lt_div_iff₀ (Real.sqrt_pos.mpr hθ0), one_mul, Real.sqrt_lt' one_pos]; simpa using hq
  set h := ∑ i ∈ univ.filter (fun i => q i = 0), p i ^ 2 with hh
  have hh1 : h ≤ 1 - ℓ := by
    have h1 := hv (univ.filter (fun i => q i = 0))
    unfold val at h1
    have h2 := (lam_facts (∑ i ∈ univ.filter (fun i => q i = 0), p i ^ 2)
      (∑ i ∈ univ.filter (fun i => q i = 0), q i ^ 2)
      (∑ i ∈ univ.filter (fun i => q i = 0), p i * q i)).2.1
    have h3 := (lam_facts (∑ i ∈ (univ.filter (fun i => q i = 0))ᶜ, p i ^ 2)
      (∑ i ∈ (univ.filter (fun i => q i = 0))ᶜ, q i ^ 2)
      (∑ i ∈ (univ.filter (fun i => q i = 0))ᶜ, p i * q i)).1
    have h4 : ∑ i ∈ univ.filter (fun i => q i = 0), q i ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [(Finset.mem_filter.mp hi).2]; ring
    have h5 := spl (fun i => p i ^ 2) (univ.filter (fun i => q i = 0))
    linarith
  have hh0 : 0 ≤ h := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let w : ℝ → Fin m → ℝ := fun t i =>
    if q i = 0 then √(1 - t * (1 - h)) * p i else √(1 + t * h) * p i
  let r : Fin m → ℝ := fun i => s * q i
  have w0 : w 0 = p := by funext i; simp [w]
  have r2 : ∀ S : Finset (Fin m), ∑ i ∈ S, r i ^ 2 = s ^ 2 * ∑ i ∈ S, q i ^ 2 := by
    intro S; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [r]; ring
  have wr : ∀ t (S : Finset (Fin m)),
      ∑ i ∈ S, w t i * r i = √(1 + t * h) * s * ∑ i ∈ S, p i * q i := by
    intro t S; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : q i = 0
    · simp [r, hi]
    · simp only [w, r, hi, ite_false]; ring
  have w2 : ∀ t, 0 ≤ t → t ≤ 1 → ∑ i, w t i ^ 2 = 1 := by
    intro t ht0 ht1
    have e : ∀ i, w t i ^ 2 = (1 + t * h) * p i ^ 2 - t * (if q i = 0 then p i ^ 2 else 0) := by
      intro i
      by_cases hi : q i = 0
      · simp only [w, hi, ite_true, mul_pow]
        rw [Real.sq_sqrt (by nlinarith)]; ring
      · simp only [w, hi, ite_false, mul_pow]
        rw [Real.sq_sqrt (by positivity)]; ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
    rw [hp, ← hh]; ring
  have cont : ∀ S, Continuous fun t => val (w t) r S := by
    intro S
    have cw : ∀ i, Continuous fun t => w t i := by
      intro i
      by_cases hi : q i = 0
      · simp only [w, hi, ite_true]
        exact ((continuous_const.sub (continuous_id.mul continuous_const)).sqrt).mul
          continuous_const
      · simp only [w, hi, ite_false]
        exact ((continuous_const.add (continuous_id.mul continuous_const)).sqrt).mul
          continuous_const
    unfold val
    refine Continuous.add (continuous_lam ?_ continuous_const ?_)
      (continuous_lam ?_ continuous_const ?_)
    · exact continuous_finsetSum _ fun i _ => (cw i).pow 2
    · exact continuous_finsetSum _ fun i _ => (cw i).mul continuous_const
    · exact continuous_finsetSum _ fun i _ => (cw i).pow 2
    · exact continuous_finsetSum _ fun i _ => (cw i).mul continuous_const
  -- a critical splitting consists of horizontal vectors on one side
  have crit : ∀ S, lam (∑ i ∈ S, p i ^ 2) (∑ i ∈ S, q i ^ 2) (∑ i ∈ S, p i * q i) = 0 →
      ∑ i ∈ Sᶜ, p i * q i = 0 → ∑ i ∈ Sᶜ, p i ^ 2 = ℓ →
      ∀ t, 0 < t → t ≤ 1 → ℓ < val (w t) r S := by
    intro S h1 h2 h3 t ht0 ht1
    have a1 := spl (fun i => p i ^ 2) S
    have a2 := spl (fun i => p i * q i) S
    have c0 : ∑ i ∈ S, p i * q i = 0 := by linarith
    have b0 : ∑ i ∈ S, q i ^ 2 = 0 := by
      have := (lam_facts (∑ i ∈ S, p i ^ 2) (∑ i ∈ S, q i ^ 2) (∑ i ∈ S, p i * q i)).2.2
      rw [h1, c0] at this
      have h4 : (∑ i ∈ S, p i ^ 2) * ∑ i ∈ S, q i ^ 2 = 0 := by linarith
      exact (mul_eq_zero.mp h4).resolve_left (by linarith)
    have q0 : ∀ i ∈ S, q i = 0 := by
      intro i hi
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (q i)).mp b0 i hi
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    have hS : ∑ i ∈ S, p i ^ 2 ≤ h :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => Finset.mem_filter.mpr ⟨mem_univ _, q0 i hi⟩) fun _ _ _ => sq_nonneg _
    have hS' : ∑ i ∈ S, p i ^ 2 = 1 - ℓ := by linarith
    have hhe : h = 1 - ℓ := by linarith
    have ws : ∑ i ∈ S, w t i ^ 2 = (1 - t * ℓ) * (1 - ℓ) := by
      rw [← hS', Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [w, q0 i hi, ite_true, mul_pow]
      rw [Real.sq_sqrt (by nlinarith), hhe]; ring
    have wc : ∑ i ∈ Sᶜ, w t i ^ 2 = 1 - (1 - t * ℓ) * (1 - ℓ) := by
      have := spl (fun i => w t i ^ 2) S
      rw [w2 t ht0.le ht1, ws] at this; linarith
    have rs : ∑ i ∈ S, r i ^ 2 = 0 := by rw [r2, b0, mul_zero]
    have rc : ∑ i ∈ Sᶜ, r i ^ 2 = 1 := by
      have := spl (fun i => q i ^ 2) S
      rw [b0, zero_add] at this
      rw [r2, this]; exact hsθ
    unfold val
    rw [ws, wc, rs, rc, wr, wr, c0, h2, mul_zero]
    have tl : 0 < t * ℓ := mul_pos ht0 hℓ
    have tl1 : t * ℓ < 1 := by nlinarith
    have pr : 0 ≤ (1 - t * ℓ) * (1 - ℓ) := mul_nonneg (by linarith) (by linarith)
    have d1 := lam_diag ((1 - t * ℓ) * (1 - ℓ)) 0
    have d2 := lam_diag (1 - (1 - t * ℓ) * (1 - ℓ)) 1
    rw [min_eq_right pr] at d1
    rw [min_eq_left (by linarith)] at d2
    nlinarith [mul_pos tl (sub_pos.mpr hl1)]
  have ev : ∀ S, ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ℓ < val (w t) r S := by
    intro S
    have e0 : val (w 0) r S = lam (∑ i ∈ S, p i ^ 2) (s ^ 2 * ∑ i ∈ S, q i ^ 2)
          (s * ∑ i ∈ S, p i * q i) + lam (∑ i ∈ Sᶜ, p i ^ 2) (s ^ 2 * ∑ i ∈ Sᶜ, q i ^ 2)
          (s * ∑ i ∈ Sᶜ, p i * q i) := by
      unfold val
      rw [wr, wr, r2, r2, w0]; simp
    have n1 := lam_sum_nonneg p q S
    have n2 := lam_sum_nonneg p q Sᶜ
    obtain ⟨s1, s1'⟩ := lam_stretch (∑ i ∈ S, p i ^ 2) (∑ i ∈ S, q i ^ 2)
      (∑ i ∈ S, p i * q i) s hs1 n1
    obtain ⟨s2, s2'⟩ := lam_stretch (∑ i ∈ Sᶜ, p i ^ 2) (∑ i ∈ Sᶜ, q i ^ 2)
      (∑ i ∈ Sᶜ, p i * q i) s hs1 n2
    have hvS := hv S
    unfold val at hvS
    have ge : ℓ ≤ val (w 0) r S := by rw [e0]; linarith
    rcases ge.eq_or_lt with heq | hlt
    · rw [e0] at heq
      have t1 := s1' (by linarith)
      have t2 := s2' (by linarith)
      have small : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioc (0 : ℝ) 1 :=
        Ioc_mem_nhdsGT one_pos
      rcases n1.eq_or_lt with z1 | z1
      · obtain ⟨c1, c2⟩ := t2 (by linarith)
        filter_upwards [small] with t ht
        exact crit S z1.symm c1 (by linarith) t ht.1 ht.2
      · rcases n2.eq_or_lt with z2 | z2
        · obtain ⟨c1, c2⟩ := t1 z1
          filter_upwards [small] with t ht
          rw [← val_compl]
          exact crit Sᶜ z2.symm (by rw [compl_compl]; exact c1)
            (by rw [compl_compl]; linarith) t ht.1 ht.2
        · have := spl (fun i => p i ^ 2) S
          have a1 := (t1 z1).2
          have a2 := (t2 z2).2
          linarith
    · exact nhdsWithin_le_nhds ((cont S).continuousAt.eventually (lt_mem_nhds hlt))
  have small : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioc (0 : ℝ) 1 :=
    Ioc_mem_nhdsGT one_pos
  obtain ⟨t, hall, ht⟩ := ((Filter.eventually_all.mpr ev).and small).exists
  obtain ⟨S0, hS0⟩ := Finite.exists_min (fun S => val (w t) r S)
  exact ⟨w t, r, val (w t) r S0, hall S0, w2 t ht.1.le ht.2, by rw [wr, hpq, mul_zero],
    by rw [r2]; exact hsθ, hS0⟩

/-- **Planar case of the conjecture**, for every number of vectors. -/
theorem planar_tight (A : Fin m → Fin 2 → ℝ) (hA : IsOptimal A) : IsTight A := by
  obtain ⟨ℓ, u, hℓ, hl, hu, hopt⟩ := hA
  by_contra hnt
  have hu' := (isUpper_iff A u).mp hu
  have hl' := (isLower_iff A ℓ).mp hl
  simp only [Fin.sum_univ_two] at hu' hl'
  set a := ∑ i, A i 0 ^ 2 with ha
  set b := ∑ i, A i 1 ^ 2 with hb
  set c := ∑ i, A i 0 * A i 1 with hc
  have form : ∀ x y : ℝ, ∑ i, (A i 0 * x + A i 1 * y) ^ 2 =
      a * x ^ 2 + 2 * c * x * y + b * y ^ 2 := fun x y =>
    form_eq (fun i => A i 0) (fun i => A i 1) univ x y
  obtain ⟨f1, f2, f3⟩ := lam_facts (-a) (-b) (-c)
  obtain ⟨x, y, h1, h2, h3⟩ := lam_attained (-a) (-b) (-c)
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = -lam (-a) (-b) (-c) := ⟨_, rfl⟩
  have hlam : lam (-a) (-b) (-c) = -μ := by rw [hμ]; ring
  rw [hlam] at f1 f2 f3 h2 h3
  have la : ℓ ≤ a := by
    have := hl' ![1, 0] ![1, 0]
    simpa [ha] using this
  have μ0 : 0 < μ := by linarith
  have μu : μ ≤ u := by
    have := hu' ![x, y]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, form, h1, mul_one] at this
    have e : a * x ^ 2 + 2 * c * x * y + b * y ^ 2 = μ := by
      linear_combination -x * h2 - y * h3 + μ * h1
    linarith
  have hlt : a + b < 2 * μ := by
    by_contra hge
    push Not at hge
    apply hnt
    have e1 : a = μ := by linarith
    have e2 : b = μ := by linarith
    have e3 : c = 0 := by
      have : c ^ 2 = 0 := by rw [e1, e2] at f3; linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    refine ⟨μ, fun z => ?_⟩
    simp only [Fin.sum_univ_two, form, e1, e2, e3]; ring
  have r0 : 0 < √μ := Real.sqrt_pos.mpr μ0
  have r2 : √μ ^ 2 = μ := Real.sq_sqrt μ0.le
  set p : Fin m → ℝ := fun i => (A i 0 * x + A i 1 * y) / √μ with hp
  set q : Fin m → ℝ := fun i => (A i 0 * (-y) + A i 1 * x) / √μ with hq
  have sp : ∑ i, p i ^ 2 = 1 := by
    simp only [hp, div_pow, r2, ← Finset.sum_div, form]
    rw [div_eq_one_iff_eq μ0.ne']
    linear_combination -x * h2 - y * h3 + μ * h1
  have sq' : ∑ i, q i ^ 2 = (a + b - μ) / μ := by
    simp only [hq, div_pow, r2, ← Finset.sum_div, form]
    congr 1
    linear_combination x * h2 + y * h3 + (a + b - μ) * h1
  have spq : ∑ i, p i * q i = 0 := by
    have : ∀ i, p i * q i = (A i 0 ^ 2 * (-(x * y)) + A i 0 * A i 1 * (x ^ 2 - y ^ 2)
        + A i 1 ^ 2 * (x * y)) / μ := by
      intro i; simp only [hp, hq]; rw [div_mul_div_comm, ← pow_two, r2]; ring
    simp only [this, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [← ha, ← hb, ← hc, div_eq_zero_iff]; left
    linear_combination y * h2 - x * h3
  have low : IsLower (fun i => ![p i, q i]) (ℓ / μ) := by
    rw [isLower_iff]
    intro U V
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have := hl' ![U 0 * x - U 1 * y, U 0 * y + U 1 * x] ![V 0 * x - V 1 * y, V 0 * y + V 1 * x]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    have n : ∀ W : Fin 2 → ℝ, (W 0 * x - W 1 * y) ^ 2 + (W 0 * y + W 1 * x) ^ 2 =
        W 0 ^ 2 + W 1 ^ 2 := fun W => by linear_combination (W 0 ^ 2 + W 1 ^ 2) * h1
    rw [n, n] at this
    have e : ∀ (W : Fin 2 → ℝ) i, (p i * W 0 + q i * W 1) ^ 2 =
        (A i 0 * (W 0 * x - W 1 * y) + A i 1 * (W 0 * y + W 1 * x)) ^ 2 / μ := by
      intro W i
      rw [← r2, ← div_pow]; congr 1; simp only [hp, hq]; ring
    simp only [e]
    simp only [min_div_div_right μ0.le, ← Finset.sum_div]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right this μ0.le
  obtain ⟨p', q', ℓ', g1, g2, g3, g4, g5⟩ := improve p q (ℓ / μ) sp spq
    (by rw [sq', div_lt_one μ0]; linarith) (div_pos hℓ μ0) ((lower_iff_val p q _).mp low)
  have up : IsUpper (fun i => ![p' i, q' i]) 1 := by
    rw [isUpper_iff]; intro z
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [form_eq, g2, g3, g4]; linarith
  have fin := hopt _ ℓ' 1 ((lower_iff_val p' q' ℓ').mpr g5) up
  rw [div_lt_iff₀ μ0] at g1
  have : 0 < ℓ' := by
    by_contra hc
    push Not at hc
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left μu this.le]

end OAMD.PhaseFrames
