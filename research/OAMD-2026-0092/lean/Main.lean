import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
B. Mourad and H. Abbas (arXiv:1310.1273v1, Section 5; Linear Multilinear Algebra 63 (2015) 869-881) ask which symmetric doubly
stochastic matrices are determined by their spectrum among all symmetric doubly stochastic matrices.

* Conjecture 5.1 there says that such a matrix with positive trace lies on a segment `[I, C_n]`, `[I, P]` or `[C_n, P]`, where `P` is a
  vertex. The second part of this file gives irreducible counterexamples in every order `n ≥ 4` (`odd_family`, `even_family`, `every_order`).
* Open question (1) there: if `G` is a `k`-regular graph that is determined by its spectrum, is `(1/k) A(G)` determined by its spectrum among
  the symmetric doubly stochastic matrices?  The first part shows that the answer is no for every complete multipartite graph with `m ≥ 3`
  parts of size `r ≥ 2` (`question_one_negative`).
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Matrix Finset

namespace DSGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The adjacency matrix. -/
def adj (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ := fun i j => if G.Adj i j then 1 else 0

/-- Similarity of real matrices.  For symmetric matrices this is the same as having the same spectrum. -/
def Similar (A B : Matrix V V ℝ) : Prop := ∃ X Y : Matrix V V ℝ, X * Y = 1 ∧ Y * X = 1 ∧ B = X * A * Y

/-- Symmetric doubly stochastic matrices. -/
def SDS (A : Matrix V V ℝ) : Prop := A.IsSymm ∧ (∀ i j, 0 ≤ A i j) ∧ ∀ i, ∑ j, A i j = 1

/-- `A` is determined by its spectrum among the symmetric doubly stochastic matrices. -/
def MatrixDS (A : Matrix V V ℝ) : Prop :=
  ∀ B : Matrix V V ℝ, SDS B → Similar A B → ∃ σ : Equiv.Perm V, B = A.submatrix σ σ

/-- The complete multipartite graph with `m` parts of size `r`. -/
def K (m r : ℕ) : SimpleGraph (Fin m × Fin r) where
  Adj p q := p.1 ≠ q.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

instance (m r : ℕ) : DecidableRel (K m r).Adj := fun p q => inferInstanceAs (Decidable (p.1 ≠ q.1))

/-- A graph is determined by its spectrum: every graph with a similar adjacency matrix is isomorphic to it. -/
def GraphDS (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ (H : SimpleGraph V) [DecidableRel H.Adj], Similar (adj G) (adj H) → Nonempty (H ≃g G)

/-! ### The matrix side -/

section MatrixSide

variable {m r : ℕ}

/-- `Q = (2/m) J - I`. -/
noncomputable def Q (a b : Fin m) : ℝ := 2 / m - if a = b then 1 else 0

/-- Copy `0` uses `Q`, the other copies use the identity. -/
noncomputable def T (i : Fin r) (a b : Fin m) : ℝ := if i.val = 0 then Q a b else if a = b then 1 else 0

lemma T_symm (i : Fin r) (a b : Fin m) : T i a b = T i b a := by
  unfold T Q; simp only [eq_comm]

lemma T_sum (hm : 0 < m) (i : Fin r) (a : Fin m) : ∑ b, T i a b = 1 := by
  have h : (m : ℝ) ≠ 0 := by positivity
  unfold T Q
  split_ifs
  · rw [Finset.sum_sub_distrib]; simp; field_simp; norm_num
  · simp

lemma T_sq (hm : 0 < m) (i : Fin r) (a c : Fin m) : ∑ b, T i a b * T i b c = if a = c then 1 else 0 := by
  have h : (m : ℝ) ≠ 0 := by positivity
  unfold T Q
  split_ifs with h0 h1 h1
  all_goals simp [sub_mul, mul_sub, Finset.sum_sub_distrib, h1]
  all_goals field_simp
  all_goals ring

lemma T_le (hm : 2 ≤ m) (i : Fin r) (a b : Fin m) : T i a b ≤ 1 := by
  have h : (2 : ℝ) / m ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hm
  unfold T Q
  split_ifs <;> linarith

/-- `W = Q ⊕ I ⊕ ... ⊕ I`. -/
noncomputable def W : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ :=
  fun p q => if p.2 = q.2 then T p.2 p.1 q.1 else 0

lemma sum_W (F : Fin m × Fin r → ℝ) (p : Fin m × Fin r) :
    ∑ q, W p q * F q = ∑ b, T p.2 p.1 b * F (b, p.2) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [W]

lemma W_symm (p q : Fin m × Fin r) : W p q = W q p := by
  unfold W
  by_cases h : p.2 = q.2
  · simp [h, T_symm q.2 p.1 q.1]
  · simp [h, Ne.symm h]

lemma W_sq (hm : 0 < m) : (W : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ) * W = 1 := by
  ext p q
  rw [Matrix.mul_apply, sum_W (fun l => W l q)]
  by_cases h : p.2 = q.2
  · simp only [W, h, ite_true]
    rw [T_sq hm, Matrix.one_apply]
    simp [Prod.ext_iff, h]
  · simp [W, h, Prod.ext_iff]

/-- The normalised adjacency matrix of `K m r`. -/
noncomputable def N (m r : ℕ) : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ :=
  (1 / ((r : ℝ) * (m - 1))) • adj (K m r)

/-- The cospectral mate. -/
noncomputable def B (m r : ℕ) : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ := W * N m r * W

lemma N_apply (p q : Fin m × Fin r) :
    N m r p q = 1 / ((r : ℝ) * (m - 1)) * (1 - if p.1 = q.1 then 1 else 0) := by
  simp only [N, Matrix.smul_apply, adj, K, smul_eq_mul]
  by_cases h : p.1 = q.1 <;> simp [h]

lemma B_apply (hm : 0 < m) (p q : Fin m × Fin r) :
    B m r p q = 1 / ((r : ℝ) * (m - 1)) * (1 - ∑ b, T p.2 p.1 b * T q.2 b q.1) := by
  have h1 : ∀ l : Fin m × Fin r, (W * N m r : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ) p l = 1 / ((r : ℝ) * (m - 1)) * (1 - T p.2 p.1 l.1) := by
    intro l
    rw [Matrix.mul_apply, sum_W (fun x => N m r x l)]
    simp only [N_apply]
    have : ∀ b, T p.2 p.1 b * (1 / ((r : ℝ) * (m - 1)) * (1 - if b = l.1 then 1 else 0)) =
        1 / ((r : ℝ) * (m - 1)) * (T p.2 p.1 b - T p.2 p.1 b * if b = l.1 then 1 else 0) := by
      intro b; ring
    simp only [this]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, T_sum hm]
    simp
  unfold B
  rw [Matrix.mul_apply]
  simp only [h1]
  have h2 : ∀ l : Fin m × Fin r, 1 / ((r : ℝ) * (m - 1)) * (1 - T p.2 p.1 l.1) * W l q =
      W q l * (1 / ((r : ℝ) * (m - 1)) * (1 - T p.2 p.1 l.1)) := by
    intro l; rw [W_symm l q]; ring
  simp only [h2]
  rw [sum_W (fun l => 1 / ((r : ℝ) * (m - 1)) * (1 - T p.2 p.1 l.1))]
  have h3 : ∀ b, T q.2 q.1 b * (1 / ((r : ℝ) * (m - 1)) * (1 - T p.2 p.1 b)) =
      1 / ((r : ℝ) * (m - 1)) * (T q.2 q.1 b - T p.2 p.1 b * T q.2 b q.1) := by
    intro b; rw [T_symm q.2 b q.1]; ring
  simp only [h3]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, T_sum hm]

/-- The product of two of the matrices `I`, `Q` is again `I` or `Q`. -/
lemma TT (hm : 0 < m) (i j : Fin r) (a c : Fin m) :
    ∑ b, T i a b * T j b c = if (i.val = 0 ↔ j.val = 0) then (if a = c then 1 else 0) else Q a c := by
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · have : i = j := Fin.ext (by omega)
    subst this
    simp [T_sq hm]
  · simp [T, hi, hj]
  · simp [T, hi, hj]
  · have : ∀ b c : Fin m, T j b c = T i b c := by intro b c; simp [T, hi, hj]
    simp only [this]
    simp [T_sq hm, hi, hj]

theorem B_SDS (hm : 2 ≤ m) (hr : 0 < r) : SDS (B m r) := by
  have hm0 : 0 < m := by omega
  have hm1 : (0 : ℝ) < m - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hc : (0 : ℝ) < 1 / ((r : ℝ) * (m - 1)) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · ext p q
    rw [Matrix.transpose_apply, B_apply hm0, B_apply hm0]
    congr 2
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [T_symm q.2 q.1 b, T_symm p.2 b p.1]; ring
  · intro p q
    rw [B_apply hm0, TT hm0]
    refine mul_nonneg hc.le ?_
    have hQ : Q p.1 q.1 ≤ 1 := by
      have := T_le hm (⟨0, hr⟩ : Fin r) p.1 q.1
      simpa [T] using this
    split_ifs <;> linarith
  · intro p
    simp only [B_apply hm0]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Fintype.sum_prod_type (f := fun q : Fin m × Fin r => ∑ b, T p.2 p.1 b * T q.2 b q.1)]
    have : ∑ x : Fin m, ∑ y : Fin r, ∑ b, T p.2 p.1 b * T y b x = r := by
      rw [Finset.sum_comm]
      have : ∀ y : Fin r, ∑ x : Fin m, ∑ b, T p.2 p.1 b * T y b x = 1 := by
        intro y
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, T_sum hm0, mul_one]
      simp [this]
    rw [this]
    simp
    field_simp

theorem N_similar_B (hm : 0 < m) : Similar (N m r) (B m r) := ⟨W, W, W_sq hm, W_sq hm, rfl⟩

theorem N_not_MatrixDS (hm : 3 ≤ m) (hr : 2 ≤ r) : ¬ MatrixDS (N m r) := by
  intro h
  have hm0 : 0 < m := by omega
  obtain ⟨σ, hσ⟩ := h (B m r) (B_SDS (by omega) (by omega)) (N_similar_B hm0)
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < m - 1 := by linarith
  have hr0 : (0 : ℝ) < r := by have : 0 < r := by omega
                               exact_mod_cast this
  have hc : (0 : ℝ) < 1 / ((r : ℝ) * (m - 1)) := by positivity
  let p : Fin m × Fin r := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let q : Fin m × Fin r := (⟨1, by omega⟩, ⟨1, by omega⟩)
  have h1 : B m r p q = 1 / ((r : ℝ) * (m - 1)) * (1 - 2 / m) := by
    rw [B_apply hm0, TT hm0]
    simp [p, q, Q]
  have h2 : B m r p q = N m r (σ p) (σ q) := by rw [hσ]; rfl
  rw [h1, N_apply] at h2
  have h3 := mul_left_cancel₀ hc.ne' h2
  have hpos : (0 : ℝ) < 2 / m := by positivity
  have hlt : (2 : ℝ) / m < 1 := by rw [div_lt_one (by linarith)]; linarith
  split_ifs at h3 <;> linarith

end MatrixSide

/-! ### The graph side: the complete multipartite graph is determined by its spectrum -/

section GraphSide

variable (H : SimpleGraph V) [DecidableRel H.Adj]

lemma adj_symm (i j : V) : adj H i j = adj H j i := by simp [adj, H.adj_comm i j]

lemma adj_sq (i j : V) : adj H i j * adj H i j = adj H i j := by simp [adj]

lemma adj_nonneg (i j : V) : 0 ≤ adj H i j := by unfold adj; split_ifs <;> norm_num

lemma adj_le_one (i j : V) : adj H i j ≤ 1 := by unfold adj; split_ifs <;> norm_num

/-- If `M = A² + rA` satisfies `M² = knM` and `tr A² = nk`, where `n = k + r`, then `M = kJ`. -/
lemma key (k r : ℝ) (hk : 0 ≤ k) (hn : (Fintype.card V : ℝ) = k + r) (hpos : 0 < Fintype.card V)
    (M : Matrix V V ℝ) (hM : M = adj H * adj H + r • adj H)
    (h1 : M * M = (k * Fintype.card V) • M) (h2 : (adj H * adj H).trace = Fintype.card V * k) (i j : V) :
    M i j = k := by
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  have hn0 : 0 < n := by rw [hndef]; exact_mod_cast hpos
  have hs : ∑ i, ∑ j, adj H i j = n * k := by
    rw [← h2, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [adj_symm H j i, adj_sq]
  have hcs : (n * k) ^ 2 ≤ n * ∑ i, (∑ j, adj H i j) ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) (fun _ => (1 : ℝ)) (fun i => ∑ j, adj H i j)
    simp only [one_mul, hs] at this
    simpa [hndef] using this
  have hcs' : n * k ^ 2 ≤ ∑ i, (∑ j, adj H i j) ^ 2 := by
    have : n * (n * k ^ 2) ≤ n * ∑ i, (∑ j, adj H i j) ^ 2 := by nlinarith [hcs]
    exact le_of_mul_le_mul_left this hn0
  have hAA : ∑ i, ∑ j, (adj H * adj H) i j = ∑ l, (∑ j, adj H l j) ^ 2 := by
    simp only [Matrix.mul_apply]
    have : ∀ i, ∑ j, ∑ l, adj H i l * adj H l j = ∑ l, adj H i l * ∑ j, adj H l j := by
      intro i
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_mul, sq]
    congr 1
    exact Finset.sum_congr rfl fun i _ => adj_symm H i l
  have hS : n * (n * k) ≤ ∑ i, ∑ j, M i j := by
    have : ∑ i, ∑ j, M i j = ∑ l, (∑ j, adj H l j) ^ 2 + r * (n * k) := by
      rw [← hAA, ← hs, hM]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
    rw [this]
    have h3 : n * (n * k) = n * k ^ 2 + r * (n * k) := by
      nth_rewrite 2 [hn]; ring
    linarith
  have hMs : ∀ i j, M i j = M j i := by
    intro i j
    rw [hM]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    rw [adj_symm H i j]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [adj_symm H i l, adj_symm H l j]; ring
  have htr : M.trace = n * k := by
    rw [hM, Matrix.trace_add, h2, Matrix.trace_smul]
    have : (adj H).trace = 0 := by simp [Matrix.trace, adj]
    rw [this]; simp
  have hMM : ∑ i, ∑ j, M i j ^ 2 = (k * n) * (n * k) := by
    have h4 : (M * M).trace = (k * n) * (n * k) := by rw [h1, Matrix.trace_smul, htr, smul_eq_mul]
    rw [← h4, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hMs j i, sq]
  have hzero : ∑ i, ∑ j, (M i j - k) ^ 2 ≤ 0 := by
    have : ∑ i, ∑ j, (M i j - k) ^ 2 = (∑ i, ∑ j, M i j ^ 2) - 2 * k * (∑ i, ∑ j, M i j) + n * (n * k ^ 2) := by
      have h5 : ∀ i j, (M i j - k) ^ 2 = M i j ^ 2 - 2 * k * M i j + k ^ 2 := by intro i j; ring
      simp only [h5, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [hndef]
    rw [this, hMM]
    nlinarith [mul_le_mul_of_nonneg_left hS hk]
  have h6 : ∀ i ∈ (Finset.univ : Finset V), 0 ≤ ∑ j, (M i j - k) ^ 2 :=
    fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have h7 := (Finset.sum_eq_zero_iff_of_nonneg h6).1 (le_antisymm hzero (Finset.sum_nonneg h6)) i (Finset.mem_univ i)
  have h8 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (M i j - k))).1 h7 j (Finset.mem_univ j)
  have h9 : M i j - k = 0 := by simpa using h8
  linarith

/-- Combinatorial step: `A² + rA = kJ` with `n = k + r = mr` forces the complete multipartite graph. -/
lemma iso_of_key {m r : ℕ} (hr : 0 < r) (k : ℝ) (hV : Fintype.card V = m * r)
    (hn : (Fintype.card V : ℝ) = k + r)
    (h : ∀ i j, (adj H * adj H + (r : ℝ) • adj H) i j = k) : Nonempty (H ≃g K m r) := by
  classical
  have hdeg : ∀ i, ∑ l, adj H i l = k := by
    intro i
    have := h i i
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at this
    have h0 : adj H i i = 0 := by simp [adj]
    rw [h0, mul_zero, add_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [adj_symm H l i, adj_sq]
  have hnb : ∀ i j l, ¬ H.Adj i j → H.Adj i l → H.Adj j l := by
    intro i j l hij hil
    have h1 := h i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at h1
    have h0 : adj H i j = 0 := by simp [adj, hij]
    rw [h0, mul_zero, add_zero] at h1
    have h2 : ∑ l, adj H i l * (1 - adj H l j) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, h1, hdeg, sub_self]
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ =>
      mul_nonneg (adj_nonneg H i l) (sub_nonneg.2 (adj_le_one H l j)))).1 h2 l (Finset.mem_univ l)
    by_contra hjl
    have hlj : ¬ H.Adj l j := fun h => hjl h.symm
    simp [adj, hil, hlj] at h3
  let s : Setoid V :=
    { r := fun i j => ¬ H.Adj i j
      iseqv := ⟨fun i => H.loopless.irrefl i, fun h h' => h h'.symm, fun {i j l} hij hjl hil => hjl (hnb i j l hij hil)⟩ }
  have hfib : ∀ y : Quotient s, Nonempty ({x // Quotient.mk s x = y} ≃ Fin r) := by
    intro y
    induction y using Quotient.inductionOn with
    | h i =>
      refine ⟨Fintype.equivFinOfCardEq ?_⟩
      have h1 : Fintype.card {x // Quotient.mk s x = Quotient.mk s i} = Fintype.card {x // ¬ H.Adj i x} := by
        refine Fintype.card_congr (Equiv.subtypeEquivRight fun x => ?_)
        rw [Quotient.eq]
        exact ⟨fun h h' => h h'.symm, fun h h' => h h'.symm⟩
      rw [h1, Fintype.card_subtype]
      have h2 : ((Finset.univ.filter fun x => ¬ H.Adj i x).card : ℝ) = r := by
        rw [Finset.card_filter]
        push_cast
        have h3 : ∀ x, (if ¬ H.Adj i x then (1 : ℝ) else 0) = 1 - adj H i x := by
          intro x; unfold adj; split_ifs <;> simp_all
        simp only [h3, Finset.sum_sub_distrib, hdeg]
        simp
        linarith
      exact_mod_cast h2
  let e2 : ∀ y : Quotient s, {x // Quotient.mk s x = y} ≃ Fin r := fun y => (hfib y).some
  let e3 : V ≃ Quotient s × Fin r :=
    (Equiv.sigmaFiberEquiv (Quotient.mk s)).symm.trans (Equiv.sigmaEquivProdOfEquiv e2)
  have hcard : Fintype.card (Quotient s) = m := by
    have h1 := Fintype.card_congr e3
    rw [Fintype.card_prod, Fintype.card_fin, hV] at h1
    exact (Nat.eq_of_mul_eq_mul_right hr h1).symm
  let e4 : Quotient s ≃ Fin m := Fintype.equivFinOfCardEq hcard
  let e : V ≃ Fin m × Fin r := e3.trans (Equiv.prodCongr e4 (Equiv.refl _))
  have he : ∀ x, (e x).1 = e4 (Quotient.mk s x) := fun x => rfl
  refine ⟨⟨e, ?_⟩⟩
  intro i j
  change (e i).1 ≠ (e j).1 ↔ H.Adj i j
  rw [he, he, Ne, e4.injective.eq_iff, Quotient.eq]
  exact not_not

end GraphSide

lemma K_sq {m r : ℕ} (p q : Fin m × Fin r) :
    (adj (K m r) * adj (K m r)) p q = r * (m - 2 + if p.1 = q.1 then 1 else 0) := by
  have h : ∀ p q : Fin m × Fin r, adj (K m r) p q = 1 - if p.1 = q.1 then 1 else 0 := by
    intro p q; by_cases h : p.1 = q.1 <;> simp [adj, K, h]
  rw [Matrix.mul_apply]
  simp only [h]
  rw [Fintype.sum_prod_type]
  have h2 : ∀ x : Fin m, ((1 : ℝ) - if p.1 = x then 1 else 0) * (1 - if x = q.1 then 1 else 0) =
      1 - (if p.1 = x then 1 else 0) - (if x = q.1 then 1 else 0) + (if p.1 = x then (if x = q.1 then 1 else 0) else 0) := by
    intro x; split_ifs <;> norm_num
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp
  ring_nf
  tauto

theorem K_graphDS {m r : ℕ} (hm : 0 < m) (hr : 0 < r) : GraphDS (K m r) := by
  intro H _ hsim
  obtain ⟨X, Y, hXY, hYX, hA⟩ := hsim
  set k : ℝ := r * (m - 1) with hk
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hcard : Fintype.card (Fin m × Fin r) = m * r := by simp
  have hn : (Fintype.card (Fin m × Fin r) : ℝ) = k + r := by rw [hcard]; push_cast; rw [hk]; ring
  have hk0 : 0 ≤ k := mul_nonneg (by positivity) (by linarith)
  have hAA : adj H * adj H = X * (adj (K m r) * adj (K m r)) * Y := by
    rw [hA]
    calc X * adj (K m r) * Y * (X * adj (K m r) * Y) = X * adj (K m r) * (Y * X) * adj (K m r) * Y := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hYX, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  let J : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ := Matrix.of fun _ _ => k
  have hJ : adj (K m r) * adj (K m r) + (r : ℝ) • adj (K m r) = J := by
    ext p q
    change _ = k
    rw [Matrix.add_apply, Matrix.smul_apply, K_sq, smul_eq_mul]
    by_cases h : p.1 = q.1
    · have h1 : adj (K m r) p q = 0 := by simp [adj, K, h]
      rw [h1, if_pos h, hk]; ring
    · have h1 : adj (K m r) p q = 1 := by simp [adj, K, h]
      rw [h1, if_neg h, hk]; ring
  have hM : adj H * adj H + (r : ℝ) • adj H = X * J * Y := by
    rw [← hJ, hAA, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← hA]
  have hJJ : J * J = (k * Fintype.card (Fin m × Fin r)) • J := by
    ext p q
    rw [Matrix.mul_apply, Matrix.smul_apply]
    change ∑ _l : Fin m × Fin r, k * k = (k * Fintype.card (Fin m × Fin r)) * k
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have h1 : (adj H * adj H + (r : ℝ) • adj H) * (adj H * adj H + (r : ℝ) • adj H) =
      (k * Fintype.card (Fin m × Fin r)) • (adj H * adj H + (r : ℝ) • adj H) := by
    rw [hM]
    calc X * J * Y * (X * J * Y) = X * (J * (Y * X) * J) * Y := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hYX, Matrix.mul_one, hJJ, Matrix.mul_smul, Matrix.smul_mul]
  have h2 : (adj H * adj H).trace = Fintype.card (Fin m × Fin r) * k := by
    rw [hAA, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hYX, Matrix.one_mul, Matrix.trace]
    simp only [Matrix.diag_apply, K_sq, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hk]; ring
  have h3 := key H k r hk0 hn (by rw [hcard]; positivity) _ rfl h1 h2
  exact iso_of_key H hr k hcard hn h3

/-! ### The answer -/

theorem K_regular {m r : ℕ} (p : Fin m × Fin r) :
    (Finset.univ.filter fun q => (K m r).Adj p q).card = r * (m - 1) := by
  have h : (Finset.univ.filter fun q : Fin m × Fin r => (K m r).Adj p q) =
      (Finset.univ.erase p.1) ×ˢ (Finset.univ : Finset (Fin r)) := by
    ext q
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_erase]
    simp only [Finset.mem_univ, true_and, and_true]
    exact ⟨fun h => Ne.symm (show p.1 ≠ q.1 from h), fun h => show p.1 ≠ q.1 from Ne.symm h⟩
  rw [h, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp [mul_comm]

/-- Any two vertices are joined by a path of length at most two. -/
theorem K_diam {m r : ℕ} (hm : 2 ≤ m) (p q : Fin m × Fin r) :
    p = q ∨ (K m r).Adj p q ∨ ∃ l, (K m r).Adj p l ∧ (K m r).Adj l q := by
  by_cases h : p.1 = q.1
  · right; right
    have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
    obtain ⟨a, ha⟩ := exists_ne p.1
    exact ⟨(a, p.2), ha.symm, by change a ≠ q.1; rw [← h]; exact ha⟩
  · right; left; exact h

theorem K_connected {m r : ℕ} (hm : 2 ≤ m) (hr : 0 < r) : (K m r).Connected := by
  have : Nonempty (Fin m × Fin r) := ⟨(⟨0, by omega⟩, ⟨0, hr⟩)⟩
  refine SimpleGraph.Connected.mk fun p q => ?_
  rcases K_diam hm p q with h | h | ⟨l, h1, h2⟩
  · rw [h]
  · exact h.reachable
  · exact h1.reachable.trans h2.reachable

/-- Negative answer to question (1): for all `m ≥ 3` and `r ≥ 2` the graph is connected, regular of degree `r(m-1)` and
determined by its spectrum, but its normalised adjacency matrix is not determined by its spectrum among symmetric doubly
stochastic matrices. -/
theorem question_one_negative {m r : ℕ} (hm : 3 ≤ m) (hr : 2 ≤ r) :
    (∀ p : Fin m × Fin r, (Finset.univ.filter fun q => (K m r).Adj p q).card = r * (m - 1)) ∧
    (K m r).Connected ∧
    GraphDS (K m r) ∧
    ¬ MatrixDS ((1 / ((r : ℝ) * (m - 1))) • adj (K m r)) :=
  ⟨K_regular, K_connected (by omega) (by omega), K_graphDS (by omega) (by omega), N_not_MatrixDS hm hr⟩

/-! ### Irreducible counterexamples to Conjecture 5.1 -/

section Family

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The matrix `α J + β I + γ w wᵀ`. -/
def Fam (α β γ : ℝ) (w : V → ℝ) : Matrix V V ℝ := fun i j => α + (if i = j then β else 0) + γ * (w i * w j)

lemma sq_sum_zero (T : V → V → ℝ) (hT : ∑ i, ∑ j, T i j ^ 2 = 0) (i j : V) : T i j = 0 := by
  have h6 : ∀ i ∈ (Finset.univ : Finset V), 0 ≤ ∑ j, T i j ^ 2 :=
    fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have h7 := (Finset.sum_eq_zero_iff_of_nonneg h6).1 hT i (Finset.mem_univ i)
  have h8 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (T i j))).1 h7 j (Finset.mem_univ j)
  simpa using h8

/-- A symmetric matrix `M` with `M² = cM` has `∑ M_ij² = c tr M`. -/
lemma sq_sum (M : Matrix V V ℝ) (c : ℝ) (hM : ∀ i j, M i j = M j i) (hMM : M * M = c • M) :
    ∑ i, ∑ j, M i j ^ 2 = c * M.trace := by
  have : (M * M).trace = c * M.trace := by rw [hMM, Matrix.trace_smul, smul_eq_mul]
  rw [← this, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hM j i, sq]

/-- A symmetric doubly stochastic matrix similar to `α J + β I + γ w wᵀ` has the same form with another vector `u`. -/
theorem transfer {α β γ q N : ℝ} (w : V → ℝ) (hN : (Fintype.card V : ℝ) = N) (hn : α * N + β = 1) (hα : α ≠ 0) (hγ : γ ≠ 0)
    (hne : α * N ≠ γ * q) (hq : 0 < q) (hw0 : ∑ i, w i = 0) (hw2 : ∑ i, w i * w i = q)
    (B : Matrix V V ℝ) (hB : SDS B) (hsim : Similar (Fam α β γ w) B) :
    ∃ u : V → ℝ, ∑ i, u i = 0 ∧ ∑ i, u i * u i = q ∧ B = Fam α β γ u := by
  obtain ⟨hBs, hB0, hB1⟩ := hB
  obtain ⟨X, Y, hXY, hYX, hE⟩ := hsim
  have hsym : ∀ i j, B i j = B j i := fun i j => by
    have := congrFun (congrFun hBs j) i
    simpa [Matrix.transpose_apply] using this
  obtain ⟨J, hJv⟩ : ∃ J : Matrix V V ℝ, ∀ i j, J i j = 1 := ⟨fun _ _ => 1, fun _ _ => rfl⟩
  obtain ⟨S, hSv⟩ : ∃ S : Matrix V V ℝ, ∀ i j, S i j = w i * w j := ⟨fun i j => w i * w j, fun _ _ => rfl⟩
  have hA : Fam α β γ w = α • J + β • (1 : Matrix V V ℝ) + γ • S := by
    ext i j
    simp only [Fam, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, hJv, hSv]
    split_ifs <;> ring
  have hJJ : J * J = N • J := by
    ext i j; rw [Matrix.mul_apply, Matrix.smul_apply]; simp [hJv, hN]
  have hSS : S * S = q • S := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hSv]
    have : ∀ l, w i * w l * (w l * w j) = (w i * w j) * (w l * w l) := by intro l; ring
    simp only [this, ← Finset.mul_sum, hw2]; ring
  have hJS : J * S = 0 := by
    ext i j
    simp only [Matrix.mul_apply, hJv, hSv, one_mul, ← Finset.sum_mul, hw0, zero_mul, Matrix.zero_apply]
  have hSJ : S * J = 0 := by
    ext i j
    simp only [Matrix.mul_apply, hJv, hSv, mul_one, ← Finset.mul_sum, hw0, mul_zero, Matrix.zero_apply]
  obtain ⟨G, hGdef⟩ : ∃ G, G = X * J * Y := ⟨_, rfl⟩
  obtain ⟨F, hFdef⟩ : ∃ F, F = X * S * Y := ⟨_, rfl⟩
  have tr : ∀ M N : Matrix V V ℝ, X * M * Y * (X * N * Y) = X * (M * N) * Y := by
    intro M N
    calc X * M * Y * (X * N * Y) = X * M * (Y * X) * N * Y := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hYX, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hGG : G * G = N • G := by rw [hGdef, tr, hJJ, Matrix.mul_smul, Matrix.smul_mul]
  have hFF : F * F = q • F := by rw [hFdef, tr, hSS, Matrix.mul_smul, Matrix.smul_mul]
  have hGF : G * F = 0 := by rw [hGdef, hFdef, tr, hJS, Matrix.mul_zero, Matrix.zero_mul]
  have hFG : F * G = 0 := by rw [hGdef, hFdef, tr, hSJ, Matrix.mul_zero, Matrix.zero_mul]
  have trr : ∀ M : Matrix V V ℝ, (X * M * Y).trace = M.trace := by
    intro M; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hYX, Matrix.one_mul]
  have hGt : G.trace = N := by rw [hGdef, trr]; simp [Matrix.trace, hJv, hN]
  have hFt : F.trace = q := by rw [hFdef, trr]; simpa [Matrix.trace, hSv] using hw2
  have hBF : B = α • G + β • (1 : Matrix V V ℝ) + γ • F := by
    rw [hE, hA, hGdef, hFdef]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hXY]
  obtain ⟨b, hbdef⟩ : ∃ b, b = α • G + γ • F := ⟨_, rfl⟩
  have hbv : ∀ i j, b i j = α * G i j + γ * F i j := by
    intro i j; rw [hbdef]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hbij : ∀ i j, b i j = B i j - (if i = j then β else 0) := by
    intro i j
    have := congrFun (congrFun hBF i) j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Matrix.one_apply] at this
    rw [hbv, this]
    split_ifs <;> ring
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = α * (α * N - γ * q) := ⟨_, rfl⟩
  have hκ0 : κ ≠ 0 := by rw [hκ]; exact mul_ne_zero hα (sub_ne_zero.2 hne)
  have hbb : b * b = κ • G + (γ * q) • b := by
    have h1 : b * b = (α * α * N) • G + (γ * γ * q) • F := by
      rw [hbdef]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hGG, hGF, hFG, hFF]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
      ring
    rw [h1]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hbv, hκ]
    ring
  have hbs : ∀ i j, b i j = b j i := by
    intro i j
    rw [hbij, hbij, hsym i j]
    congr 1
    simp only [eq_comm]
  have hbr : ∀ i, ∑ j, b i j = α * N := by
    intro i
    simp only [hbij, Finset.sum_sub_distrib, hB1, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    linarith
  have hGe : ∀ i j, κ * G i j = (∑ l, b i l * b l j) - γ * q * b i j := by
    intro i j
    have := congrFun (congrFun hbb i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul] at this
    linarith
  have hGs : ∀ i j, G i j = G j i := by
    intro i j
    refine mul_left_cancel₀ hκ0 ?_
    rw [hGe, hGe, hbs i j]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hbs i l, hbs l j]; ring
  have hGr : ∀ i, ∑ j, G i j = N := by
    intro i
    refine mul_left_cancel₀ hκ0 ?_
    rw [Finset.mul_sum]
    simp only [hGe, Finset.sum_sub_distrib, ← Finset.mul_sum, hbr]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hbr, ← Finset.sum_mul]
    rw [hκ]; ring
  have hG1 : ∀ i j, G i j = 1 := by
    intro i j
    have h1 : ∑ i, ∑ j, (G i j - 1) ^ 2 = 0 := by
      have h2 : ∀ i j, (G i j - 1) ^ 2 = G i j ^ 2 - 2 * G i j + 1 := by intro i j; ring
      simp only [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hGr, sq_sum G N hGs hGG, hGt]
      simp [hN]
      ring
    have := sq_sum_zero (fun i j => G i j - 1) h1 i j
    linarith
  have hFe : ∀ i j, γ * F i j = b i j - α := by
    intro i j
    rw [hbv, hG1]; ring
  have hFs : ∀ i j, F i j = F j i := by
    intro i j
    refine mul_left_cancel₀ hγ ?_
    rw [hFe, hFe, hbs i j]
  have hFr : ∀ i, ∑ j, F i j = 0 := by
    intro i
    refine mul_left_cancel₀ hγ ?_
    rw [Finset.mul_sum]
    simp only [hFe, Finset.sum_sub_distrib, hbr]
    simp [hN]
    ring
  have hFFe : ∀ i j, ∑ l, F i l * F l j = q * F i j := by
    intro i j
    have := congrFun (congrFun hFF i) j
    simpa [Matrix.mul_apply, Matrix.smul_apply] using this
  obtain ⟨z, hz⟩ : ∃ z, F z z ≠ 0 := by
    by_contra h
    push Not at h
    have : F.trace = 0 := by simp [Matrix.trace, h]
    rw [hFt] at this
    exact hq.ne' this
  have hzpos : 0 < F z z := by
    have h1 : 0 ≤ q * F z z := by
      rw [← hFFe z z]
      exact Finset.sum_nonneg fun l _ => by rw [hFs l z]; exact mul_self_nonneg _
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right h1 hq) (Ne.symm hz)
  obtain ⟨ρ, hρ0, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ * ρ = F z z := ⟨Real.sqrt (F z z), Real.sqrt_pos.2 hzpos, Real.mul_self_sqrt hzpos.le⟩
  obtain ⟨u, hu⟩ : ∃ u : V → ℝ, ∀ i, u i = F i z / ρ := ⟨_, fun _ => rfl⟩
  have hu2 : ∑ i, u i * u i = q := by
    have h1 : ∀ i, u i * u i = (1 / F z z) * (F z i * F i z) := by
      intro i
      rw [hu, hFs z i, div_mul_div_comm, hρ]; ring
    simp only [h1, ← Finset.mul_sum, hFFe]
    field_simp
  have hFu : ∀ i, ∑ j, F i j * u j = q * u i := by
    intro i
    simp only [hu, mul_div_assoc', ← Finset.sum_div, hFFe]
  have hrank : ∀ i j, F i j = u i * u j := by
    intro i j
    have h1 : ∑ i, ∑ j, (F i j - u i * u j) ^ 2 = 0 := by
      have h2 : ∀ i j, (F i j - u i * u j) ^ 2 = F i j ^ 2 - 2 * (u i * (F i j * u j)) + (u i * u i) * (u j * u j) := by
        intro i j; ring
      simp only [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hFu, hu2, ← Finset.sum_mul, sq_sum F q hFs hFF, hFt]
      have h3 : ∀ i, u i * (q * u i) = q * (u i * u i) := by intro i; ring
      simp only [h3, ← Finset.mul_sum, hu2]
      ring
    have := sq_sum_zero (fun i j => F i j - u i * u j) h1 i j
    linarith
  refine ⟨u, ?_, hu2, ?_⟩
  · simp only [hu, ← Finset.sum_div]
    have : ∑ i, F i z = 0 := by
      rw [← hFr z]
      exact Finset.sum_congr rfl fun i _ => hFs i z
    rw [this, zero_div]
  · ext i j
    have h1 := hbij i j
    have h2 := hFe i j
    simp only [Fam]
    rw [← hrank]
    linarith

/-- Two functions with equally many places for every value differ by a permutation. -/
lemma perm_of_card (u w : V → ℝ)
    (h : ∀ c : ℝ, ((Finset.univ.filter fun i => u i = c).card : ℝ) = (Finset.univ.filter fun i => w i = c).card) :
    ∃ σ : Equiv.Perm V, ∀ i, u i = w (σ i) := by
  have e : ∀ c : ℝ, Nonempty ({i // u i = c} ≃ {i // w i = c}) := by
    intro c
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact_mod_cast h c
  let e' : ∀ c : ℝ, {i // u i = c} ≃ {i // w i = c} := fun c => (e c).some
  exact ⟨Equiv.ofFiberEquiv e', fun i => (Equiv.ofFiberEquiv_map e' i).symm⟩

lemma fam_perm (α β γ : ℝ) (u w : V → ℝ) (σ : Equiv.Perm V) (h : ∀ i, u i = w (σ i)) :
    Fam α β γ u = (Fam α β γ w).submatrix σ σ := by
  ext i j
  simp only [Fam, Matrix.submatrix_apply, h, σ.injective.eq_iff]

/-! ### Odd order -/

lemma odd_half (s : ℕ) (u : V → ℝ) (h1 : ∀ i, u i * u i ≤ 1) (h0 : ∑ i, u i = 0) (h2 : ∑ i, u i * u i = 2 * s)
    (hP : (Finset.univ.filter fun i => 0 < u i).card ≤ s) (i : V) : u i = 0 ∨ u i = 1 ∨ u i = -1 := by
  have p : ∀ i, 0 ≤ 2 * (if 0 < u i then (1 : ℝ) else 0) - u i - u i * u i := by
    intro i
    have := h1 i
    split_ifs with h
    · nlinarith
    · push Not at h; nlinarith
  have hc : ∑ i, (if 0 < u i then (1 : ℝ) else 0) ≤ s := by
    rw [Finset.sum_boole]; exact_mod_cast hP
  have hs : ∑ i, (2 * (if 0 < u i then (1 : ℝ) else 0) - u i - u i * u i) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun i _ => p i)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h0, h2]
    linarith
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => p i)).1 hs i (Finset.mem_univ i)
  split_ifs at h3 with h
  · right; left
    have : (u i - 1) * (u i + 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h4 | h4
    · linarith
    · linarith
  · have : u i * (u i + 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h4 | h4
    · left; exact h4
    · right; right; linarith

lemma odd_vals (s : ℕ) (hV : Fintype.card V = 2 * s + 1) (u : V → ℝ) (h1 : ∀ i, u i * u i ≤ 1) (h0 : ∑ i, u i = 0)
    (h2 : ∑ i, u i * u i = 2 * s) (i : V) : u i = 0 ∨ u i = 1 ∨ u i = -1 := by
  have hd : (Finset.univ.filter fun i => 0 < u i).card + (Finset.univ.filter fun i => u i < 0).card ≤ 2 * s + 1 := by
    rw [← hV, ← Finset.card_union_of_disjoint]
    · exact Finset.card_le_univ _
    · rw [Finset.disjoint_filter]; intro i _ h; exact not_lt.2 h.le
  rcases Nat.lt_or_ge s (Finset.univ.filter fun i => 0 < u i).card with h | h
  · have h3 : (Finset.univ.filter fun i => 0 < -u i).card ≤ s := by
      simp only [neg_pos]; omega
    have := odd_half s (fun i => -u i) (by simpa using h1) (by simpa using h0) (by simpa using h2) h3 i
    rcases this with h | h | h
    · left; linarith
    · right; right; linarith
    · right; left; linarith
  · exact odd_half s u h1 h0 h2 h i

lemma odd_counts (s : ℕ) (hV : Fintype.card V = 2 * s + 1) (u : V → ℝ) (h1 : ∀ i, u i * u i ≤ 1) (h0 : ∑ i, u i = 0)
    (h4 : ∑ i, u i * u i = 2 * s) (c : ℝ) :
    ((Finset.univ.filter fun i => u i = c).card : ℝ) =
      if c = 0 then 1 else if c = 1 then (s : ℝ) else if c = -1 then (s : ℝ) else 0 := by
  have hv := odd_vals s hV u h1 h0 h4
  have hV' : (Fintype.card V : ℝ) = 2 * s + 1 := by exact_mod_cast hV
  rw [Finset.card_filter]
  push_cast
  split_ifs with c0 c1 c2
  · have : ∀ i, (if u i = c then (1 : ℝ) else 0) = 1 - u i * u i := by
      intro i; rcases hv i with h | h | h <;> rw [h, c0] <;> norm_num
    simp only [this, Finset.sum_sub_distrib, h4]; simp [hV']
  · have : ∀ i, (if u i = c then (1 : ℝ) else 0) = (1 / 2) * (u i * u i) + (1 / 2) * u i := by
      intro i; rcases hv i with h | h | h <;> rw [h, c1] <;> norm_num
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, h4, h0]; ring
  · have : ∀ i, (if u i = c then (1 : ℝ) else 0) = (1 / 2) * (u i * u i) - (1 / 2) * u i := by
      intro i; rcases hv i with h | h | h <;> rw [h, c2] <;> norm_num
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, h4, h0]; ring
  · refine Finset.sum_eq_zero fun i _ => if_neg fun h' => ?_
    rcases hv i with h | h | h
    · exact c0 (h'.symm.trans h)
    · exact c1 (h'.symm.trans h)
    · exact c2 (h'.symm.trans h)

theorem odd_DS (s : ℕ) (hs : 1 ≤ s) (hV : Fintype.card V = 2 * s + 1) (t : ℝ) (ht : 0 < t) (ht1 : t < 1) (w : V → ℝ)
    (hw : ∀ i, w i * w i ≤ 1) (hw0 : ∑ i, w i = 0) (hw2 : ∑ i, w i * w i = 2 * s) :
    MatrixDS (Fam ((1 - t) / (2 * s)) (((2 * s + 1) * t - 1) / (2 * s)) (-t) w) := by
  intro B hB hsim
  have hs' : (0 : ℝ) < 2 * s := by have : (1 : ℝ) ≤ s := by exact_mod_cast hs
                                   linarith
  have hV' : (Fintype.card V : ℝ) = 2 * s + 1 := by exact_mod_cast hV
  have hα : 0 < (1 - t) / (2 * s) := div_pos (by linarith) hs'
  obtain ⟨u, hu0, hu2, hBu⟩ := transfer w hV' (by field_simp; ring) hα.ne' (by linarith)
    (by have h1 : 0 < (1 - t) / (2 * s) * (2 * s + 1) := mul_pos hα (by linarith)
        have h2 : -t * (2 * s) < 0 := by nlinarith
        linarith) hs' hw0 hw2 B hB hsim
  have hu1 : ∀ i, u i * u i ≤ 1 := by
    intro i
    have h1 := hB.2.1 i i
    rw [hBu] at h1
    simp only [Fam, if_true] at h1
    have h2 : (1 - t) / (2 * s) + ((2 * s + 1) * t - 1) / (2 * s) = t := by field_simp; ring
    rw [h2] at h1
    by_contra h
    push Not at h
    nlinarith
  obtain ⟨σ, hσ⟩ := perm_of_card u w fun c => (odd_counts s hV u hu1 hu0 hu2 c).trans (odd_counts s hV w hw hw0 hw2 c).symm
  exact ⟨σ, by rw [hBu]; exact fam_perm _ _ _ u w σ hσ⟩

/-! ### Even order -/

lemma even_pt (ρ m y : ℝ) (hρ : 1 < ρ) (hm : 0 < m) (hmρ : m * m ≤ ρ * ρ) (hy : 0 < y) (hym : y ≤ m) (h : y * m ≤ ρ) :
    ρ * (y * y - 1) ≤ ρ * ρ - m * m := by
  have h1 : y * y ≤ m * m := by nlinarith
  have h2 : (y * y) * (m * m) ≤ ρ * ρ := by nlinarith [mul_pos hy hm]
  rcases le_total ρ (m * m) with h3 | h3
  · rcases le_total 1 (y * y) with h4 | h4
    · nlinarith [mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 h4)]
    · nlinarith
  · nlinarith

lemma even_vals (ρ : ℝ) (hρ : 1 < ρ) (hρn : (Fintype.card V : ℝ) - 2 < ρ) (u : V → ℝ) (hd : ∀ i, u i * u i ≤ ρ * ρ)
    (ho : ∀ i j, i ≠ j → u i * u j ≤ ρ) (h0 : ∑ i, u i = 0) (h2 : ∑ i, u i * u i = 2 * (ρ * ρ) + Fintype.card V - 2) :
    ∃ i0 i1, u i0 = ρ ∧ u i1 = -ρ ∧ ∀ i, i ≠ i0 → i ≠ i1 → u i = 1 ∨ u i = -1 := by
  have hcard : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hpos : 0 < ∑ i, u i * u i := by rw [h2]; nlinarith
  have hne : (Finset.univ : Finset V).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h] at hpos; simp at hpos
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ u hne
  obtain ⟨i1, -, hi1⟩ := Finset.exists_min_image Finset.univ u hne
  have key : ∀ v : V → ℝ, ∑ i, v i = 0 → (∀ i, v i ≤ 0) → ∑ i, v i * v i = 0 := by
    intro v hv hv0
    have := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hv0 i)).1 hv
    exact Finset.sum_eq_zero fun i hi => by rw [this i hi, zero_mul]
  have hm : 0 < u i0 := by
    by_contra h
    push Not at h
    exact hpos.ne' (key u h0 fun i => (hi0 i (Finset.mem_univ i)).trans h)
  have hm' : u i1 < 0 := by
    by_contra h
    push Not at h
    have := key (fun i => -u i) (by simpa using h0) (fun i => by have := hi1 i (Finset.mem_univ i); linarith)
    simp only [neg_mul_neg] at this
    exact hpos.ne' this
  have h01 : i1 ≠ i0 := by rintro rfl; linarith
  obtain ⟨T, hT⟩ : ∃ T, T = (ρ * ρ - u i0 * u i0) + (ρ * ρ - u i1 * u i1) := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by have := hd i0; have := hd i1; linarith
  let O := (Finset.univ.erase i0).erase i1
  have hO : ∀ i ∈ O, i ≠ i0 ∧ i ≠ i1 := by
    intro i hi
    simp only [O, Finset.mem_erase, Finset.mem_univ, and_true] at hi
    exact ⟨hi.2, hi.1⟩
  have hsplit : ∀ f : V → ℝ, ∑ i, f i = f i0 + (f i1 + ∑ i ∈ O, f i) := by
    intro f
    rw [Finset.add_sum_erase _ f (Finset.mem_erase.2 ⟨h01, Finset.mem_univ i1⟩), Finset.add_sum_erase _ f (Finset.mem_univ i0)]
  have hOc : (O.card : ℝ) = Fintype.card V - 2 := by
    have := hsplit (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at this
    linarith
  have hOs : ∑ i ∈ O, (u i * u i - 1) = T := by
    have := hsplit (fun i => u i * u i)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hOc, hT]
    linarith
  have hpt : ∀ i ∈ O, ρ * (u i * u i - 1) ≤ T := by
    intro i hi
    obtain ⟨a, b⟩ := hO i hi
    have e0 := hd i0
    have e1 := hd i1
    rcases lt_trichotomy (u i) 0 with h | h | h
    · have := even_pt ρ (-u i1) (-u i) hρ (by linarith) (by linarith) (by linarith)
        (by have := hi1 i (Finset.mem_univ i); linarith) (by have := ho i i1 b; linarith)
      rw [neg_mul_neg, neg_mul_neg] at this
      linarith
    · rw [h]; linarith
    · have := even_pt ρ (u i0) (u i) hρ hm e0 h (hi0 i (Finset.mem_univ i)) (ho i i0 a)
      linarith
  have hTz : T = 0 := by
    have h3 : ρ * T ≤ (Fintype.card V - 2) * T := by
      rw [← hOs, Finset.mul_sum, hOs, ← hOc, ← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul O _ T hpt
    by_contra h
    have : 0 < T := lt_of_le_of_ne hT0 (Ne.symm h)
    nlinarith
  have e0 := hd i0
  have e1 := hd i1
  refine ⟨i0, i1, ?_, ?_, ?_⟩
  · have : u i0 * u i0 = ρ * ρ := by linarith
    nlinarith
  · have : u i1 * u i1 = ρ * ρ := by linarith
    nlinarith
  · intro i a b
    have hi : i ∈ O := by simp only [O, Finset.mem_erase, Finset.mem_univ, and_true]; exact ⟨b, a⟩
    have h5 : ∀ i ∈ O, u i * u i - 1 ≤ 0 := by
      intro i hi
      have := hpt i hi
      rw [hTz] at this
      by_contra h
      push Not at h
      nlinarith
    have h6 := (Finset.sum_eq_zero_iff_of_nonpos h5).1 (hOs.trans hTz) i hi
    have : (u i - 1) * (u i + 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith

lemma even_counts (ρ : ℝ) (hρ : 1 < ρ) (hρn : (Fintype.card V : ℝ) - 2 < ρ) (u : V → ℝ) (hd : ∀ i, u i * u i ≤ ρ * ρ)
    (ho : ∀ i j, i ≠ j → u i * u j ≤ ρ) (h0 : ∑ i, u i = 0) (h2 : ∑ i, u i * u i = 2 * (ρ * ρ) + Fintype.card V - 2) (c : ℝ) :
    ((Finset.univ.filter fun i => u i = c).card : ℝ) =
      if c = ρ then 1 else if c = -ρ then 1 else if c = 1 then (Fintype.card V : ℝ) / 2 - 1
        else if c = -1 then (Fintype.card V : ℝ) / 2 - 1 else 0 := by
  obtain ⟨i0, i1, e0, e1, hv⟩ := even_vals ρ hρ hρn u hd ho h0 h2
  have h01 : i0 ≠ i1 := by rintro rfl; linarith
  rw [Finset.card_filter]
  push_cast
  have ind : ∀ a b : ℝ, ∑ i, (1 / 2 + a * u i - b * (if i = i0 then (1 : ℝ) else 0) - (1 - b) * (if i = i1 then (1 : ℝ) else 0)) =
      (Fintype.card V : ℝ) / 2 - 1 := by
    intro a b
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h0, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp
    ring
  have split : ∀ i, i = i0 ∨ i = i1 ∨ (i ≠ i0 ∧ i ≠ i1) := by intro i; tauto
  split_ifs with c0 c1 c2 c3
  · rw [Finset.sum_eq_single i0]
    · rw [e0, c0, if_pos rfl]
    · intro i _ hi
      refine if_neg fun h => ?_
      rcases split i with rfl | rfl | ⟨a, b⟩
      · exact hi rfl
      · linarith
      · rcases hv i a b with h' | h' <;> linarith
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single i1]
    · rw [e1, c1, if_pos rfl]
    · intro i _ hi
      refine if_neg fun h => ?_
      rcases split i with rfl | rfl | ⟨a, b⟩
      · linarith
      · exact hi rfl
      · rcases hv i a b with h' | h' <;> linarith
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [← ind (1 / 2) ((1 + ρ) / 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases split i with rfl | rfl | ⟨a, b⟩
    · rw [e0, if_neg (by rw [c2]; exact hρ.ne'), if_pos rfl, if_neg h01]; ring
    · rw [e1, if_neg (by rw [c2]; intro h; linarith), if_pos rfl, if_neg h01.symm]; ring
    · rw [if_neg a, if_neg b]
      rcases hv i a b with h' | h' <;> rw [h', c2] <;> norm_num
  · rw [← ind (-(1 / 2)) ((1 - ρ) / 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases split i with rfl | rfl | ⟨a, b⟩
    · rw [e0, if_neg (by rw [c3]; intro h; linarith), if_pos rfl, if_neg h01]; ring
    · rw [e1, if_neg (by rw [c3]; intro h; linarith), if_pos rfl, if_neg h01.symm]; ring
    · rw [if_neg a, if_neg b]
      rcases hv i a b with h' | h' <;> rw [h', c3] <;> norm_num
  · refine Finset.sum_eq_zero fun i _ => if_neg fun h => ?_
    rcases split i with rfl | rfl | ⟨a, b⟩
    · exact c0 (h.symm.trans e0)
    · exact c1 (h.symm.trans e1)
    · rcases hv i a b with h' | h'
      · exact c2 (h.symm.trans h')
      · exact c3 (h.symm.trans h')

theorem even_DS (ρ D : ℝ) (hρ : 1 < ρ) (hρn : (Fintype.card V : ℝ) - 2 < ρ) (hD : D = ρ + Fintype.card V - 1) (hD0 : 0 < D) (w : V → ℝ)
    (hd : ∀ i, w i * w i ≤ ρ * ρ) (ho : ∀ i j, i ≠ j → w i * w j ≤ ρ) (hw0 : ∑ i, w i = 0)
    (hw2 : ∑ i, w i * w i = 2 * (ρ * ρ) + Fintype.card V - 2) :
    MatrixDS (Fam (1 / D) ((ρ - 1) / D) (-(1 / (ρ * D))) w) := by
  intro B hB hsim
  have hρ0 : 0 < ρ := by linarith
  have hcard : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hq : 0 < 2 * (ρ * ρ) + (Fintype.card V : ℝ) - 2 := by nlinarith
  have hγ : 0 < 1 / (ρ * D) := by positivity
  have hα : 0 < 1 / D := by positivity
  obtain ⟨u, hu0, hu2, hBu⟩ := transfer w rfl (by rw [hD] at hD0 ⊢; field_simp; ring) hα.ne' (by linarith)
    (by have h1 : 0 ≤ 1 / D * (Fintype.card V : ℝ) := mul_nonneg hα.le hcard
        have h2 : -(1 / (ρ * D)) * (2 * (ρ * ρ) + Fintype.card V - 2) < 0 := by nlinarith [mul_pos hγ hq]
        linarith) hq hw0 hw2 B hB hsim
  have hu1 : ∀ i, u i * u i ≤ ρ * ρ := by
    intro i
    have h1 := hB.2.1 i i
    rw [hBu] at h1
    simp only [Fam, if_true] at h1
    have h2 : 1 / D + (ρ - 1) / D + -(1 / (ρ * D)) * (u i * u i) = (1 / (ρ * D)) * (ρ * ρ - u i * u i) := by field_simp; ring
    rw [h2] at h1
    have := nonneg_of_mul_nonneg_right h1 hγ
    linarith
  have hu3 : ∀ i j, i ≠ j → u i * u j ≤ ρ := by
    intro i j hij
    have h1 := hB.2.1 i j
    rw [hBu] at h1
    simp only [Fam, if_neg hij] at h1
    have h2 : 1 / D + 0 + -(1 / (ρ * D)) * (u i * u j) = (1 / (ρ * D)) * (ρ - u i * u j) := by field_simp; ring
    rw [h2] at h1
    have := nonneg_of_mul_nonneg_right h1 hγ
    linarith
  obtain ⟨σ, hσ⟩ := perm_of_card u w fun c =>
    (even_counts ρ hρ hρn u hu1 hu3 hu0 hu2 c).trans (even_counts ρ hρ hρn w hd ho hw0 hw2 c).symm
  exact ⟨σ, by rw [hBu]; exact fam_perm _ _ _ u w σ hσ⟩

end Family

section Orders

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A vertex of the polytope of symmetric doubly stochastic matrices: not the midpoint of two different elements. -/
def IsVertex (P : Matrix V V ℝ) : Prop :=
  SDS P ∧ ∀ Q R : Matrix V V ℝ, SDS Q → SDS R → (∀ i j, P i j = (Q i j + R i j) / 2) → Q = R

/-- A symmetric matrix is irreducible if no set of places is cut off from the rest. -/
def Irred (A : Matrix V V ℝ) : Prop := ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → ∃ i ∈ S, ∃ j ∈ Sᶜ, A i j ≠ 0

/-- The matrix `C_n = (J - I)/(n - 1)`. -/
noncomputable def Cn (V : Type*) [Fintype V] [DecidableEq V] : Matrix V V ℝ :=
  fun i j => if i = j then 0 else 1 / ((Fintype.card V : ℝ) - 1)

/-- `A` lies on one of the segments `[I, C_n]`, `[I, P]`, `[C_n, P]` with a vertex `P`. -/
def OnSegments (A : Matrix V V ℝ) : Prop :=
  ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ (A = u • (1 : Matrix V V ℝ) + (1 - u) • Cn V ∨
    ∃ P, IsVertex P ∧ (A = u • (1 : Matrix V V ℝ) + (1 - u) • P ∨ A = u • Cn V + (1 - u) • P))

/-- An irreducible counterexample to Conjecture 5.1. -/
def IrreducibleCounterexample (A : Matrix V V ℝ) : Prop :=
  SDS A ∧ 0 < A.trace ∧ Irred A ∧ MatrixDS A ∧ ¬ OnSegments A

lemma fam_SDS (α β γ : ℝ) (w : V → ℝ) (hw0 : ∑ i, w i = 0) (hn : α * Fintype.card V + β = 1)
    (h : ∀ i j, 0 ≤ Fam α β γ w i j) : SDS (Fam α β γ w) := by
  refine ⟨?_, h, ?_⟩
  · ext i j
    change Fam α β γ w j i = Fam α β γ w i j
    simp only [Fam, mul_comm (w j), eq_comm (a := j)]
  · intro i
    simp only [Fam, Finset.sum_add_distrib, ← Finset.mul_sum, hw0, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp
    linarith

lemma fam_trace (α β γ q : ℝ) (w : V → ℝ) (hw2 : ∑ i, w i * w i = q) :
    (Fam α β γ w).trace = Fintype.card V * (α + β) + γ * q := by
  simp only [Matrix.trace, Matrix.diag_apply, Fam, if_true, Finset.sum_add_distrib, ← Finset.mul_sum, hw2]
  simp
  ring

/-- A symmetric doubly stochastic matrix that is positive on the four pairs `{i, i'} × {j, j'}` is not a vertex. -/
lemma not_vertex_of_four (P : Matrix V V ℝ) (hP : SDS P) (i i' j j' : V) (h1 : i ≠ i') (h2 : j ≠ j') (a : i ≠ j) (b : i ≠ j')
    (c : i' ≠ j) (d : i' ≠ j') (p1 : 0 < P i j) (p2 : 0 < P i j') (p3 : 0 < P i' j) (p4 : 0 < P i' j') : ¬ IsVertex P := by
  intro hv
  obtain ⟨hs, h0, hr⟩ := hP
  have hsym : ∀ x y, P x y = P y x := fun x y => by
    have := congrFun (congrFun hs y) x
    simpa [Matrix.transpose_apply] using this
  obtain ⟨ε, hε, l1, l2, l3, l4⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ P i j ∧ ε ≤ P i j' ∧ ε ≤ P i' j ∧ ε ≤ P i' j' :=
    ⟨min (min (P i j) (P i j')) (min (P i' j) (P i' j')), lt_min (lt_min p1 p2) (lt_min p3 p4),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have l1' : ε ≤ P j i := by rw [hsym]; exact l1
  have l2' : ε ≤ P j' i := by rw [hsym]; exact l2
  have l3' : ε ≤ P j i' := by rw [hsym]; exact l3
  have l4' : ε ≤ P j' i' := by rw [hsym]; exact l4
  obtain ⟨f, hf⟩ : ∃ f : V → ℝ, ∀ x, f x = (if x = i then 1 else 0) - (if x = i' then 1 else 0) := ⟨_, fun _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : V → ℝ, ∀ x, g x = (if x = j then 1 else 0) - (if x = j' then 1 else 0) := ⟨_, fun _ => rfl⟩
  have hfs : ∑ x, f x = 0 := by simp [hf]
  have hgs : ∑ x, g x = 0 := by simp [hg]
  have cases5 : ∀ x, (x = i ∧ f x = 1 ∧ g x = 0) ∨ (x = i' ∧ f x = -1 ∧ g x = 0) ∨ (x = j ∧ f x = 0 ∧ g x = 1) ∨
      (x = j' ∧ f x = 0 ∧ g x = -1) ∨ (f x = 0 ∧ g x = 0) := by
    intro x
    by_cases x1 : x = i
    · left; subst x1; simp [hf, hg, h1, a, b]
    by_cases x2 : x = i'
    · right; left; subst x2; simp [hf, hg, h1.symm, c, d]
    by_cases x3 : x = j
    · right; right; left; subst x3; simp [hf, hg, h2, a.symm, c.symm]
    by_cases x4 : x = j'
    · right; right; right; left; subst x4; simp [hf, hg, h2.symm, b.symm, d.symm]
    · right; right; right; right; simp [hf, hg, x1, x2, x3, x4]
  obtain ⟨E, hE⟩ : ∃ E : V → V → ℝ, ∀ x y, E x y = f x * g y + g x * f y := ⟨_, fun _ _ => rfl⟩
  have hall : ∀ x y, E x y = 0 ∨ (ε ≤ P x y ∧ (E x y = 1 ∨ E x y = -1)) := by
    intro x y
    rcases cases5 x with ⟨hx, e1, e2⟩ | ⟨hx, e1, e2⟩ | ⟨hx, e1, e2⟩ | ⟨hx, e1, e2⟩ | ⟨e1, e2⟩ <;>
    rcases cases5 y with ⟨hy, e3, e4⟩ | ⟨hy, e3, e4⟩ | ⟨hy, e3, e4⟩ | ⟨hy, e3, e4⟩ | ⟨e3, e4⟩ <;>
    rw [hE, e1, e2, e3, e4] <;>
    first
    | (left; norm_num; done)
    | (right; refine ⟨?_, by norm_num⟩; rwa [hx, hy])
  have hN : ∀ c : ℝ, (c = ε ∨ c = -ε) → ∀ x y, 0 ≤ P x y + c * E x y := by
    intro c hc x y
    have := h0 x y
    rcases hall x y with h | ⟨h, h' | h'⟩
    · rw [h]; linarith
    · rw [h']; rcases hc with rfl | rfl <;> linarith
    · rw [h']; rcases hc with rfl | rfl <;> linarith
  have hS : ∀ c : ℝ, (c = ε ∨ c = -ε) → SDS (fun x y => P x y + c * E x y : Matrix V V ℝ) := by
    intro c hc
    refine ⟨?_, hN c hc, ?_⟩
    · ext x y
      change P y x + c * E y x = P x y + c * E x y
      rw [hsym y x, hE, hE]; ring
    · intro x
      have : ∑ y, E x y = 0 := by
        simp only [hE, Finset.sum_add_distrib, ← Finset.mul_sum, hfs, hgs]; ring
      rw [Finset.sum_add_distrib, hr, ← Finset.mul_sum, this]; ring
  have := hv.2 _ _ (hS ε (Or.inl rfl)) (hS (-ε) (Or.inr rfl)) (fun x y => by
    change P x y = ((P x y + ε * E x y) + (P x y + -ε * E x y)) / 2; ring)
  have h5 : E i j = 1 := by rw [hE, hf, hf, hg, hg]; simp [h1, h2, a, b, a.symm, c.symm]
  have h6 : P i j + ε * E i j = P i j + -ε * E i j := congrFun (congrFun this i) j
  rw [h5] at h6
  linarith

/-- A zero on the diagonal and an entry `A x y` that is smaller than four entries on `{i, i'} × {j, j'}` keep `A` off all segments. -/
lemma off_segments (A : Matrix V V ℝ) (k x y i i' j j' : V) (hk : A k k = 0) (hxy : x ≠ y) (hA : 0 ≤ A x y)
    (h1 : i ≠ i') (h2 : j ≠ j') (a : i ≠ j) (b : i ≠ j') (c : i' ≠ j) (d : i' ≠ j')
    (p1 : A x y < A i j) (p2 : A x y < A i j') (p3 : A x y < A i' j) (p4 : A x y < A i' j') : ¬ OnSegments A := by
  rintro ⟨u, hu0, hu1, h | ⟨P, hP, h | h⟩⟩
  · have e := fun p q => congrFun (congrFun h p) q
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Cn] at e
    have e1 := e x y
    have e2 := e i j
    rw [if_neg hxy, if_neg hxy] at e1
    rw [if_neg a, if_neg a] at e2
    linarith
  · have e := fun p q => congrFun (congrFun h p) q
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at e
    have hu : u = 0 := by
      have e1 := e k k
      rw [hk, if_pos rfl] at e1
      nlinarith [mul_nonneg (sub_nonneg.2 hu1) (hP.1.2.1 k k)]
    have q : ∀ p q, p ≠ q → P p q = A p q := by
      intro p q hpq
      rw [e p q, if_neg hpq, hu]; ring
    exact not_vertex_of_four P hP.1 i i' j j' h1 h2 a b c d (by rw [q _ _ a]; linarith) (by rw [q _ _ b]; linarith)
      (by rw [q _ _ c]; linarith) (by rw [q _ _ d]; linarith) hP
  · have e := fun p q => congrFun (congrFun h p) q
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Cn] at e
    have e1 := e x y
    rw [if_neg hxy] at e1
    have hp := mul_nonneg (sub_nonneg.2 hu1) (hP.1.2.1 x y)
    have q : ∀ p q, p ≠ q → A x y < A p q → 0 < P p q := by
      intro p q hpq hlt
      have e2 := e p q
      rw [if_neg hpq] at e2
      by_contra hneg
      push Not at hneg
      have := mul_nonneg (sub_nonneg.2 hu1) (neg_nonneg.2 hneg)
      linarith
    exact not_vertex_of_four P hP.1 i i' j j' h1 h2 a b c d (q _ _ a p1) (q _ _ b p2) (q _ _ c p3) (q _ _ d p4) hP

lemma fam_off (α β γ : ℝ) (hγ : γ < 0) (w : V → ℝ) (hnn : ∀ i j, 0 ≤ Fam α β γ w i j) (k i i' j j' : V) (hk : Fam α β γ w k k = 0)
    (h1 : i ≠ i') (h2 : j ≠ j') (a : 0 < w i) (b : 0 < w i') (c : w j < 0) (d : w j' < 0) : ¬ OnSegments (Fam α β γ w) := by
  have ne : ∀ p q, 0 < w p → w q < 0 → p ≠ q := by rintro p q hp hq rfl; linarith
  have lt : ∀ p q, 0 < w p → w q < 0 → Fam α β γ w i i' < Fam α β γ w p q := by
    intro p q hp hq
    simp only [Fam, if_neg h1, if_neg (ne p q hp hq)]
    have h3 := mul_pos a b
    have h4 := mul_neg_of_pos_of_neg hp hq
    nlinarith
  exact off_segments _ k i i' i i' j j' hk h1 (hnn i i') h1 h2 (ne _ _ a c) (ne _ _ a d) (ne _ _ b c) (ne _ _ b d)
    (lt _ _ a c) (lt _ _ a d) (lt _ _ b c) (lt _ _ b d)

/-- Odd order `n = 2s + 1`. -/
theorem odd_family (s : ℕ) (hs : 1 ≤ s) (hV : Fintype.card V = 2 * s + 1) (t : ℝ) (ht : 0 < t) (ht1 : (2 * s + 1) * t ≤ 1) (w : V → ℝ)
    (hv : ∀ i, w i = 0 ∨ w i = 1 ∨ w i = -1) (hw0 : ∑ i, w i = 0) (hw2 : ∑ i, w i * w i = 2 * s)
    (o i i' j j' : V) (ho : w o = 0) (h1 : i ≠ i') (h2 : j ≠ j') (a : w i = 1) (b : w i' = 1) (c : w j = -1) (d : w j' = -1) :
    IrreducibleCounterexample (Fam ((1 - t) / (2 * s)) (((2 * s + 1) * t - 1) / (2 * s)) (-t) w) ∧
      (Fam ((1 - t) / (2 * s)) (((2 * s + 1) * t - 1) / (2 * s)) (-t) w).trace = t := by
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs' : (0 : ℝ) < 2 * s := by linarith
  have hV' : (Fintype.card V : ℝ) = 2 * s + 1 := by exact_mod_cast hV
  have ht2 : t < 1 := by nlinarith
  have hα : 0 < (1 - t) / (2 * s) := div_pos (by linarith) hs'
  have hαt : t ≤ (1 - t) / (2 * s) := by rw [le_div_iff₀ hs']; linarith
  have hαβ : (1 - t) / (2 * s) + ((2 * s + 1) * t - 1) / (2 * s) = t := by field_simp; ring
  have hw : ∀ i, w i * w i ≤ 1 := by intro i; rcases hv i with h | h | h <;> rw [h] <;> norm_num
  have hww : ∀ i j, w i * w j ≤ 1 := by
    intro i j; rcases hv i with h | h | h <;> rcases hv j with h' | h' | h' <;> rw [h, h'] <;> norm_num
  have diag : ∀ i, Fam ((1 - t) / (2 * s)) (((2 * s + 1) * t - 1) / (2 * s)) (-t) w i i = t - t * (w i * w i) := by
    intro i; simp only [Fam, if_true]; rw [hαβ]; ring
  have hnn : ∀ i j, 0 ≤ Fam ((1 - t) / (2 * s)) (((2 * s + 1) * t - 1) / (2 * s)) (-t) w i j := by
    intro i j
    by_cases hij : i = j
    · rw [← hij, diag]; nlinarith [hw i]
    · simp only [Fam, if_neg hij]; nlinarith [hww i j]
  have htr : (Fam ((1 - t) / (2 * s)) (((2 * s + 1) * t - 1) / (2 * s)) (-t) w).trace = t := by
    rw [fam_trace _ _ _ (2 * s) w hw2, hαβ, hV']; ring
  refine ⟨⟨fam_SDS _ _ _ w hw0 (by rw [hV']; field_simp; ring) hnn, by rw [htr]; exact ht, ?_,
    odd_DS s hs hV t ht ht2 w hw hw0 hw2,
    fam_off _ _ _ (by linarith) w hnn i i i' j j' (by rw [diag, a]; ring) h1 h2 (by rw [a]; norm_num) (by rw [b]; norm_num)
      (by rw [c]; norm_num) (by rw [d]; norm_num)⟩, htr⟩
  rintro S ⟨x, hx⟩ ⟨y, hy⟩
  by_cases hoS : o ∈ S
  · refine ⟨o, hoS, y, hy, ?_⟩
    have : o ≠ y := by rintro rfl; exact Finset.mem_compl.1 hy hoS
    simp only [Fam, if_neg this, ho]
    simpa using hα.ne'
  · refine ⟨x, hx, o, Finset.mem_compl.2 hoS, ?_⟩
    have : x ≠ o := by rintro rfl; exact hoS hx
    simp only [Fam, if_neg this, ho]
    simpa using hα.ne'

/-- Even order `n`. -/
theorem even_family (ρ : ℝ) (hn : 2 < Fintype.card V) (hρn : (Fintype.card V : ℝ) - 2 < ρ) (w : V → ℝ)
    (hd : ∀ i, w i * w i ≤ ρ * ρ) (ho : ∀ i j, i ≠ j → w i * w j ≤ ρ) (hw0 : ∑ i, w i = 0)
    (hw2 : ∑ i, w i * w i = 2 * (ρ * ρ) + Fintype.card V - 2) (hz : ∀ i, w i ≠ 0)
    (i i' j j' : V) (h1 : i ≠ i') (h2 : j ≠ j') (a : w i = ρ) (b : 0 < w i') (c : w j < 0) (d : w j' < 0) :
    IrreducibleCounterexample (Fam (1 / (ρ + Fintype.card V - 1)) ((ρ - 1) / (ρ + Fintype.card V - 1))
      (-(1 / (ρ * (ρ + Fintype.card V - 1)))) w) := by
  have hn' : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hρ : 1 < ρ := by linarith
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨D, hD⟩ : ∃ D, D = ρ + (Fintype.card V : ℝ) - 1 := ⟨_, rfl⟩
  have hD0 : 0 < D := by linarith
  rw [← hD]
  have hγ : 0 < 1 / (ρ * D) := by positivity
  have diag : ∀ i, Fam (1 / D) ((ρ - 1) / D) (-(1 / (ρ * D))) w i i = 1 / (ρ * D) * (ρ * ρ - w i * w i) := by
    intro i; simp only [Fam, if_true]; field_simp; ring
  have off : ∀ i j, i ≠ j → Fam (1 / D) ((ρ - 1) / D) (-(1 / (ρ * D))) w i j = 1 / (ρ * D) * (ρ - w i * w j) := by
    intro i j hij; simp only [Fam, if_neg hij]; field_simp; ring
  have hnn : ∀ i j, 0 ≤ Fam (1 / D) ((ρ - 1) / D) (-(1 / (ρ * D))) w i j := by
    intro i j
    by_cases hij : i = j
    · rw [← hij, diag]; exact mul_nonneg hγ.le (sub_nonneg.2 (hd i))
    · rw [off i j hij]; exact mul_nonneg hγ.le (sub_nonneg.2 (ho i j hij))
  refine ⟨fam_SDS _ _ _ w hw0 (by rw [hD] at hD0 ⊢; field_simp; ring) hnn, ?_, ?_,
    even_DS ρ D hρ hρn hD hD0 w hd ho hw0 hw2,
    fam_off _ _ _ (by linarith) w hnn i i i' j j' (by rw [diag, a]; ring) h1 h2 (by rw [a]; exact hρ0) b c d⟩
  · rw [fam_trace _ _ _ _ w hw2]
    have : (Fintype.card V : ℝ) * (1 / D + (ρ - 1) / D) + -(1 / (ρ * D)) * (2 * (ρ * ρ) + Fintype.card V - 2) =
        1 / (ρ * D) * ((Fintype.card V - 2) * (ρ * ρ - 1)) := by field_simp; ring
    rw [this]
    exact mul_pos hγ (mul_pos (by linarith) (by nlinarith))
  · have opp : ∀ x y, w x * w y < 0 → Fam (1 / D) ((ρ - 1) / D) (-(1 / (ρ * D))) w x y ≠ 0 := by
      intro x y hxy
      have hne : x ≠ y := by rintro rfl; nlinarith [mul_self_nonneg (w x)]
      rw [off x y hne]
      exact (mul_pos hγ (by linarith)).ne'
    have hi : 0 < w i := by rw [a]; exact hρ0
    rintro S ⟨x, hx⟩ ⟨y, hy⟩
    rcases lt_or_gt_of_ne (hz x) with hwx | hwx <;> rcases lt_or_gt_of_ne (hz y) with hwy | hwy
    · by_cases hiS : i ∈ S
      · exact ⟨i, hiS, y, hy, opp _ _ (mul_neg_of_pos_of_neg hi hwy)⟩
      · exact ⟨x, hx, i, Finset.mem_compl.2 hiS, opp _ _ (mul_neg_of_neg_of_pos hwx hi)⟩
    · exact ⟨x, hx, y, hy, opp _ _ (mul_neg_of_neg_of_pos hwx hwy)⟩
    · exact ⟨x, hx, y, hy, opp _ _ (mul_neg_of_pos_of_neg hwx hwy)⟩
    · by_cases hjS : j ∈ S
      · exact ⟨j, hjS, y, hy, opp _ _ (mul_neg_of_neg_of_pos c hwy)⟩
      · exact ⟨x, hx, j, Finset.mem_compl.2 hjS, opp _ _ (mul_neg_of_pos_of_neg hwx c)⟩

/-- The vector for odd order: one entry `0`, then `s` entries `1` and `s` entries `-1`. -/
def wodd (s : ℕ) : Option (Bool × Fin s) → ℝ
  | none => 0
  | some (true, _) => 1
  | some (false, _) => -1

/-- The vector for even order: `ρ, 1, …, 1` and `-ρ, -1, …, -1`. -/
noncomputable def weven (s : ℕ) (ρ : ℝ) : Bool × Fin s → ℝ
  | (true, k) => if k.val = 0 then ρ else 1
  | (false, k) => -(if k.val = 0 then ρ else 1)

/-- In every order `n ≥ 4` there is an irreducible counterexample to Conjecture 5.1. -/
theorem every_order (n : ℕ) (hn : 4 ≤ n) : ∃ A : Matrix (Fin n) (Fin n) ℝ, IrreducibleCounterexample A := by
  rcases Nat.even_or_odd' n with ⟨s, rfl | rfl⟩
  · have hs : 2 ≤ s := by omega
    let e : Fin (2 * s) ≃ Bool × Fin s := Fintype.equivOfCardEq (by simp)
    let z : Fin s := ⟨0, by omega⟩
    let z' : Fin s := ⟨1, by omega⟩
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 2 * s := ⟨_, rfl⟩
    have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
    have hc : (Fintype.card (Fin (2 * s)) : ℝ) = 2 * s := by simp
    have sq : ∀ k : Fin s, (if k.val = 0 then ρ else 1) * (if k.val = 0 then ρ else 1) = 1 + (ρ * ρ - 1) * (if k = z then 1 else 0) := by
      intro k
      by_cases hk : k = z
      · have : k.val = 0 := by rw [hk]
        rw [if_pos this, if_pos hk]; ring
      · have : k.val ≠ 0 := fun h => hk (Fin.ext h)
        rw [if_neg this, if_neg hk]; ring
    have hb : ∀ k : Fin s, (1 : ℝ) ≤ (if k.val = 0 then ρ else 1) ∧ (if k.val = 0 then ρ else 1) ≤ ρ := by
      intro k; split_ifs <;> constructor <;> linarith
    refine ⟨_, even_family (V := Fin (2 * s)) ρ (by simp; omega) (by rw [hc]; linarith) (fun x => weven s ρ (e x)) ?_ ?_ ?_ ?_ ?_
      (e.symm (true, z)) (e.symm (true, z')) (e.symm (false, z)) (e.symm (false, z')) ?_ ?_ ?_ ?_ ?_ ?_⟩
    · intro x
      obtain ⟨b, k⟩ := e x
      have := hb k
      cases b <;> simp only [weven] <;> nlinarith
    · intro x y hxy
      have hne : e x ≠ e y := e.injective.ne hxy
      revert hne
      obtain ⟨b, k⟩ := e x
      obtain ⟨b', k'⟩ := e y
      intro hne
      have h3 := hb k
      have h4 := hb k'
      have h5 : b = b' → (if k.val = 0 then ρ else 1) * (if k'.val = 0 then ρ else 1) ≤ ρ := by
        intro hbb
        have hkk : k ≠ k' := by rintro rfl; exact hne (by rw [hbb])
        by_cases h6 : k.val = 0
        · have h7 : k'.val ≠ 0 := fun h => hkk (Fin.ext (h6.trans h.symm))
          rw [if_pos h6, if_neg h7]; linarith
        · rw [if_neg h6, one_mul]; exact h4.2
      cases b <;> cases b' <;> simp only [weven]
      · have := h5 rfl; linarith
      · nlinarith
      · nlinarith
      · exact h5 rfl
    · rw [Equiv.sum_comp e (weven s ρ), Fintype.sum_prod_type]
      simp [weven]
    · rw [Equiv.sum_comp e (fun p => weven s ρ p * weven s ρ p), Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [weven, neg_mul_neg, sq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, if_true, hc]
      simp
      ring
    · intro x
      obtain ⟨b, k⟩ := e x
      have := hb k
      cases b <;> simp only [weven] <;> intro h <;> linarith
    · intro h; have := e.symm.injective h; simp [z, z'] at this
    · intro h; have := e.symm.injective h; simp [z, z'] at this
    · simp [weven, z]
    · simp [weven, z']
    · simp only [Equiv.apply_symm_apply, weven, z]; simp; linarith
    · simp only [Equiv.apply_symm_apply, weven, z']; simp
  · have hs : 2 ≤ s := by omega
    let e : Fin (2 * s + 1) ≃ Option (Bool × Fin s) := Fintype.equivOfCardEq (by simp)
    let z : Fin s := ⟨0, by omega⟩
    let z' : Fin s := ⟨1, by omega⟩
    have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
    refine ⟨_, (odd_family (V := Fin (2 * s + 1)) s (by omega) (by simp) (1 / (2 * (2 * s + 1))) (by positivity) ?_ (fun x => wodd s (e x)) ?_ ?_ ?_
      (e.symm none) (e.symm (some (true, z))) (e.symm (some (true, z'))) (e.symm (some (false, z))) (e.symm (some (false, z')))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_).1⟩
    · field_simp; norm_num
    · intro x
      rcases e x with _ | ⟨b, k⟩
      · left; rfl
      · cases b
        · right; right; rfl
        · right; left; rfl
    · rw [Equiv.sum_comp e (wodd s), Fintype.sum_option, Fintype.sum_prod_type]
      simp [wodd]
    · rw [Equiv.sum_comp e (fun p => wodd s p * wodd s p), Fintype.sum_option, Fintype.sum_prod_type]
      simp [wodd]
      ring
    · simp [wodd]
    · intro h; have := e.symm.injective h; simp [z, z'] at this
    · intro h; have := e.symm.injective h; simp [z, z'] at this
    · simp [wodd]
    · simp [wodd]
    · simp [wodd]
    · simp [wodd]

/-- The example of order four. -/
noncomputable def A4 : Matrix (Fin 4) (Fin 4) ℝ := (1 / 9 : ℝ) • !![0, 6, 0, 3; 6, 0, 3, 0; 0, 3, 4, 2; 3, 0, 2, 4]

/-- The vector of the example of order four. -/
def w4 : Fin 4 → ℝ := ![3, -3, 1, -1]

theorem A4_counterexample : IrreducibleCounterexample A4 := by
  have h : A4 = Fam (1 / (3 + Fintype.card (Fin 4) - 1)) ((3 - 1) / (3 + Fintype.card (Fin 4) - 1))
      (-(1 / (3 * (3 + Fintype.card (Fin 4) - 1)))) w4 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A4, Fam, w4]
  rw [h]
  refine even_family (V := Fin 4) 3 (by simp) (by norm_num) w4 ?_ ?_ ?_ ?_ ?_ 0 2 1 3 (by decide) (by decide) ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> norm_num [w4]
  · intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [w4]
  · norm_num [w4, Fin.sum_univ_four]
  · norm_num [w4, Fin.sum_univ_four]
  · intro i; fin_cases i <;> norm_num [w4]
  all_goals norm_num [w4]

/-- The example of order five, with `t = 1/9`. -/
noncomputable def A5 : Matrix (Fin 5) (Fin 5) ℝ :=
  (1 / 9 : ℝ) • !![1, 2, 2, 2, 2; 2, 0, 1, 3, 3; 2, 1, 0, 3, 3; 2, 3, 3, 0, 1; 2, 3, 3, 1, 0]

/-- The vector of the example of order five. -/
def w5 : Fin 5 → ℝ := ![0, 1, 1, -1, -1]

theorem A5_counterexample : IrreducibleCounterexample A5 := by
  have h : A5 = Fam ((1 - 1 / 9) / (2 * (2 : ℕ))) (((2 * (2 : ℕ) + 1) * (1 / 9) - 1) / (2 * (2 : ℕ))) (-(1 / 9)) w5 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A5, Fam, w5]
  rw [h]
  refine (odd_family (V := Fin 5) 2 (by norm_num) (by simp) (1 / 9) (by norm_num) (by norm_num) w5 ?_ ?_ ?_ 0 1 2 3 4 ?_ (by decide) (by decide)
    ?_ ?_ ?_ ?_).1
  · intro i; fin_cases i <;> norm_num [w5]
  · norm_num [w5, Fin.sum_univ_five]
  · norm_num [w5, Fin.sum_univ_five]
  all_goals norm_num [w5]

end Orders

end DSGraph
