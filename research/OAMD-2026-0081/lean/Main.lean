import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Five states whose overlaps no five pure states have

`G` is a graph, and a list `r` of numbers on its edges is realised by states `ρ_v` if `r_uv = Tr (ρ_u ρ_v)`.

* `no_five_pure`: no five pure states have overlap `0` for the first pair and `1/2` for the nine others.
* `boundary_not_pure`: in every graph that contains `K₅`, some boundary point of the set of all lists
  is not realised by pure states.
-/

open Matrix Finset Topology
open scoped ComplexOrder

namespace OAMD.FiveStates

variable {n : ℕ}

local notation "Mat" n => Matrix (Fin n) (Fin n) ℂ

/-- A density matrix: positive semidefinite with trace one. -/
def IsState (ρ : Mat n) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- The rank one projector of a vector. -/
def proj (ψ : Fin n → ℂ) : Mat n := vecMulVec ψ (star ψ)

/-- A pure state: the projector of a unit vector. -/
def IsPure (ρ : Mat n) : Prop := ∃ ψ : Fin n → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ ρ = proj ψ

/-! ## Five pure states -/

lemma star_ip (ψ φ : Fin n → ℂ) : star (star ψ ⬝ᵥ φ) = star φ ⬝ᵥ ψ := by
  rw [star_dotProduct, star_star]

lemma trace_proj_mul (ψ φ : Fin n → ℂ) :
    (proj ψ * proj φ).trace = (star ψ ⬝ᵥ φ) * star (star ψ ⬝ᵥ φ) := by
  rw [star_ip, proj, proj, vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_comm ψ (star φ)]

/-- A unit vector whose overlaps with two orthogonal unit vectors add up to one lies in their span. -/
lemma in_span {e f v : Fin n → ℂ} (he : star e ⬝ᵥ e = 1) (hf : star f ⬝ᵥ f = 1) (hv : star v ⬝ᵥ v = 1)
    (hef : star e ⬝ᵥ f = 0)
    (h : (star e ⬝ᵥ v) * star (star e ⬝ᵥ v) + (star f ⬝ᵥ v) * star (star f ⬝ᵥ v) = 1) :
    v = (star e ⬝ᵥ v) • e + (star f ⬝ᵥ v) • f := by
  have hfe : star f ⬝ᵥ e = 0 := by rw [← star_ip, hef, star_zero]
  rw [← sub_eq_zero, ← dotProduct_star_self_eq_zero]
  simp only [star_sub, star_add, star_smul, sub_dotProduct, add_dotProduct, dotProduct_sub, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, he, hf, hv, hef, hfe, ← star_ip e v, ← star_ip f v]
  linear_combination -h

/-- The overlap of two such vectors in terms of the numbers `w = conj ⟨e,v⟩ · ⟨f,v⟩`. -/
lemma overlap_formula {e f v v' : Fin n → ℂ} (he : star e ⬝ᵥ e = 1) (hf : star f ⬝ᵥ f = 1)
    (hef : star e ⬝ᵥ f = 0) {a b a' b' : ℂ} (hv : v = a • e + b • f) (hv' : v' = a' • e + b' • f) :
    (star v ⬝ᵥ v') * star (star v ⬝ᵥ v') = (a * star a) * (a' * star a') + (b * star b) * (b' * star b')
      + ((star a * b) * star (star a' * b') + star (star a * b) * (star a' * b')) := by
  have hfe : star f ⬝ᵥ e = 0 := by rw [← star_ip, hef, star_zero]
  have : star v ⬝ᵥ v' = star a * a' + star b * b' := by
    rw [hv, hv']
    simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, he, hf, hef, hfe]
    ring
  rw [this]
  simp only [star_add, star_mul', star_star]
  ring

/-- Three complex numbers of equal nonzero size cannot be pairwise orthogonal in the plane. -/
lemma no_three {x y z : ℂ} (hx : x * star x = 1 / 4) (hy : y * star y = 1 / 4) (hz : z * star z = 1 / 4)
    (hxy : x * star y + star x * y = 0) (hxz : x * star z + star x * z = 0)
    (hyz : y * star z + star y * z = 0) : False := by
  have key : 4 * (x * star x) * (y * star y) * (z * star z)
      + (x * star y + star x * y) * (y * star z + star y * z) * (x * star z + star x * z)
      - (x * star x) * (y * star z + star y * z) ^ 2 - (y * star y) * (x * star z + star x * z) ^ 2
      - (z * star z) * (x * star y + star x * y) ^ 2 = 0 := by ring
  rw [hx, hy, hz, hxy, hxz, hyz] at key
  norm_num at key

/-- **No five pure states.** In no dimension do five pure states have overlap `0` for the first two and
overlap `1/2` for the nine other pairs. -/
theorem no_five_pure {ρ : Fin 5 → Mat n} (hρ : ∀ i, IsPure (ρ i)) (h01 : (ρ 0 * ρ 1).trace = 0)
    (h : ∀ i j, i < j → (i, j) ≠ (0, 1) → (ρ i * ρ j).trace = 1 / 2) : False := by
  choose ψ hψ hρ using hρ
  simp only [hρ, trace_proj_mul] at h01 h
  have hef : star (ψ 0) ⬝ᵥ ψ 1 = 0 := by simpa using h01
  have a (j : Fin 5) (hj : 1 < j) : (star (ψ 0) ⬝ᵥ ψ j) * star (star (ψ 0) ⬝ᵥ ψ j) = 1 / 2 :=
    h 0 j (lt_trans (by decide) hj) (by simp [hj.ne'])
  have b (j : Fin 5) (hj : 1 < j) : (star (ψ 1) ⬝ᵥ ψ j) * star (star (ψ 1) ⬝ᵥ ψ j) = 1 / 2 :=
    h 1 j hj (by simp)
  have s (j : Fin 5) (hj : 1 < j) := in_span (hψ 0) (hψ 1) (hψ j) hef (by rw [a j hj, b j hj]; norm_num)
  have w (j : Fin 5) (hj : 1 < j) : (star (star (ψ 0) ⬝ᵥ ψ j) * (star (ψ 1) ⬝ᵥ ψ j))
      * star (star (star (ψ 0) ⬝ᵥ ψ j) * (star (ψ 1) ⬝ᵥ ψ j)) = 1 / 4 := by
    rw [star_mul', star_star]
    linear_combination (star (ψ 1) ⬝ᵥ ψ j) * star (star (ψ 1) ⬝ᵥ ψ j) * a j hj + 1 / 2 * b j hj
  have o (i j : Fin 5) (hi : 1 < i) (hj : 1 < j) (hij : i < j) := by
    have := overlap_formula (hψ 0) (hψ 1) hef (s i hi) (s j hj)
    rw [h i j hij (by simp [(lt_trans (by decide : (0 : Fin 5) < 1) hi).ne']), a i hi, a j hj, b i hi, b j hj] at this
    exact this
  refine no_three (w 2 (by decide)) (w 3 (by decide)) (w 4 (by decide)) ?_ ?_ ?_
  · linear_combination -(o 2 3 (by decide) (by decide) (by decide))
  · linear_combination -(o 2 4 (by decide) (by decide) (by decide))
  · linear_combination -(o 3 4 (by decide) (by decide) (by decide))

/-! ## Boundary points

The next lemmas are standard facts on positive semidefinite matrices. -/

/-- One Schur step. -/
lemma schur_step {A : Mat n} (hA : A.PosSemidef) (a : Fin n) (h : A a a ≠ 0) :
    ∃ w : Fin n → ℂ, (A - vecMulVec w (star w)).PosSemidef ∧
      (∀ j, (A - vecMulVec w (star w)) a j = 0) ∧ (∀ i, A i a = 0 → w i = 0) := by
  have h0 : 0 ≤ A a a := hA.diag_nonneg
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ A a a = (r : ℂ) := by
    refine ⟨(A a a).re, ?_, ?_⟩
    · rcases (Complex.le_def.1 h0).1.lt_or_eq with h1 | h1
      · simpa using h1
      · exact absurd (Complex.ext h1.symm (Complex.le_def.1 h0).2.symm) h
    · exact Complex.ext (by simp) (by simpa using (Complex.le_def.1 h0).2.symm)
  have hs : (Real.sqrt r : ℂ) * Real.sqrt r = r := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr0.le]
  have hs0 : (Real.sqrt r : ℂ) ≠ 0 := by
    simpa using (Real.sqrt_pos.2 hr0).ne'
  have hrc : (r : ℂ) ≠ 0 := by simpa using hr0.ne'
  have herm : ∀ i j, star (A j i) = A i j := fun i j => hA.1.apply i j
  refine ⟨fun i => A i a / Real.sqrt r, ?_, ?_, ?_⟩
  · refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · refine hA.1.sub ?_
      ext i j
      simp [vecMulVec_apply, mul_comm]
    · intro x
      have key := hA.dotProduct_mulVec_nonneg (x - ((A *ᵥ x) a / r) • Pi.single a 1)
      have e1 : (star x ᵥ* A) a = star ((A *ᵥ x) a) := by
        have := congrFun (star_mulVec A x) a
        rw [hA.1.eq] at this
        simpa using this.symm
      have e2 : star x ⬝ᵥ (fun i => A i a / (Real.sqrt r : ℂ)) = star ((A *ᵥ x) a) / Real.sqrt r := by
        rw [← e1]; simp only [dotProduct, vecMul, Finset.sum_div, mul_div_assoc]
      have e3 : star (fun i => A i a / (Real.sqrt r : ℂ)) ⬝ᵥ x = (A *ᵥ x) a / Real.sqrt r := by
        have h3 : star (fun i => A i a / (Real.sqrt r : ℂ)) ⬝ᵥ x
            = star (star x ⬝ᵥ (fun i => A i a / (Real.sqrt r : ℂ))) := by
          simpa using star_dotProduct_star (fun i => A i a / (Real.sqrt r : ℂ)) (star x)
        rw [h3, e2]; simp
      have goal_eq : star x ⬝ᵥ (A - vecMulVec (fun i => A i a / (Real.sqrt r : ℂ))
          (star fun i => A i a / (Real.sqrt r : ℂ))) *ᵥ x
          = star x ⬝ᵥ A *ᵥ x - star ((A *ᵥ x) a) * (A *ᵥ x) a / r := by
        rw [sub_mulVec, dotProduct_sub, vecMulVec_mulVec, dotProduct_smul, e3, e2]
        congr 1
        simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, ← hs]
        field_simp
      have e4 : star x ⬝ᵥ A.col a = star ((A *ᵥ x) a) := e1
      rw [goal_eq]
      refine key.trans_eq ?_
      simp only [star_sub, star_smul, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, ← Pi.single_star, star_one, single_one_dotProduct,
        mulVec_single_one, smul_eq_mul, e4, col_apply, hr, star_div₀]
      simp
      field_simp
      ring
  · intro j
    change A a j - (A a a / Real.sqrt r) * star (A j a / Real.sqrt r) = 0
    rw [star_div₀, herm a j, hr]
    simp only [Complex.star_def, Complex.conj_ofReal]
    rw [div_mul_div_comm, hs, mul_div_cancel_left₀ _ hrc, sub_self]
  · intro i hi
    simp [hi]

/-- A positive semidefinite matrix is a sum of `n` rank one squares. -/
lemma exists_gram {A : Mat n} (hA : A.PosSemidef) :
    ∃ X : Mat n, A = X * Xᴴ := by
  have main : ∀ s : Finset (Fin n), ∀ A : Mat n, A.PosSemidef → (∀ i ∉ s, ∀ j, A i j = 0) →
      ∃ v : Fin n → Fin n → ℂ, A = ∑ k ∈ s, vecMulVec (v k) (star (v k)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro A _ h; exact ⟨0, by ext i j; simp [h i (by simp) j]⟩
    | insert a s ha ih =>
      intro A hA h
      by_cases h0 : A a a = 0
      · have hc : A *ᵥ Pi.single a 1 = 0 := by
          rw [← hA.dotProduct_mulVec_zero_iff]
          simpa [← Pi.single_star] using h0
        have hrow : ∀ j, A a j = 0 := fun j => by
          have := congrFun hc j
          rw [mulVec_single_one] at this
          rw [← hA.1.apply a j]; simpa using this
        obtain ⟨v, hv⟩ := ih A hA (fun i hi j => by
          by_cases hia : i = a
          · rw [hia, hrow]
          · exact h i (by simp [hia, hi]) j)
        refine ⟨Function.update v a 0, ?_⟩
        rw [Finset.sum_insert ha]
        simp only [Function.update_self]
        rw [Finset.sum_congr rfl (fun k hk => by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hk ha)]), ← hv]
        ext i j; simp
      · obtain ⟨w, hw, hwa, hwi⟩ := schur_step hA a h0
        obtain ⟨v, hv⟩ := ih _ hw (fun i hi j => by
          by_cases hia : i = a
          · rw [hia, hwa]
          · have hr := h i (by simp [hia, hi])
            simp [vecMulVec_apply, hr, hwi i (hr a)])
        refine ⟨Function.update v a w, ?_⟩
        rw [Finset.sum_insert ha]
        simp only [Function.update_self]
        rw [Finset.sum_congr rfl (fun k hk => by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hk ha)]), ← hv]
        abel
  obtain ⟨v, hv⟩ := main univ A hA (by simp)
  refine ⟨Matrix.of fun i k => v k i, ?_⟩
  rw [hv]
  ext i j
  simp [Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]

lemma trace_mul_nonneg' {A B : Mat n} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  obtain ⟨X, rfl⟩ := exists_gram hA
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  simpa using (hB.conjTranspose_mul_mul_same X).trace_nonneg

lemma mul_eq_zero_of_trace {A B : Mat n} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (h : (A * B).trace = 0) : A * B = 0 := by
  obtain ⟨X, rfl⟩ := exists_gram hA
  obtain ⟨Y, rfl⟩ := exists_gram hB
  have h1 : (Xᴴ * Y) * (Xᴴ * Y)ᴴ = Xᴴ * (Y * Yᴴ) * X := by
    simp [Matrix.mul_assoc]
  have h2 : Xᴴ * Y = 0 := by
    rw [← trace_mul_conjTranspose_self_eq_zero_iff, h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    exact h
  calc X * Xᴴ * (Y * Yᴴ) = X * (Xᴴ * Y) * Yᴴ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h2]; simp

/-- Cauchy-Schwarz for the Euclidean product, as a statement on the rank one projector. -/
lemma rankone_le (v x : Fin n → ℂ) :
    0 ≤ (star v ⬝ᵥ v) * (star x ⬝ᵥ x) - (star x ⬝ᵥ v) * (star v ⬝ᵥ x) := by
  have h : 0 ≤ ∑ i, ∑ j, star (v i * x j - v j * x i) * (v i * x j - v j * x i) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => star_mul_self_nonneg _
  have e : ∑ i, ∑ j, star (v i * x j - v j * x i) * (v i * x j - v j * x i)
      = 2 * ((star v ⬝ᵥ v) * (star x ⬝ᵥ x) - (star x ⬝ᵥ v) * (star v ⬝ᵥ x)) := by
    have : ∀ i j, star (v i * x j - v j * x i) * (v i * x j - v j * x i)
        = (star (v i) * v i) * (star (x j) * x j) + (star (x i) * x i) * (star (v j) * v j)
          - (star (v i) * x i) * (star (x j) * v j) - (star (x i) * v i) * (star (v j) * x j) := by
      intro i j; simp only [star_sub, star_mul']; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul_sum,
      dotProduct, Pi.star_apply]
    ring
  rw [e] at h
  have h2 : (0 : ℂ) ≤ (1 / 2 : ℝ) := by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have := mul_nonneg h2 h
  refine this.trans_eq ?_
  push_cast; ring

lemma gram_apply (X : Mat n) (x : Fin n → ℂ) :
    star x ⬝ᵥ (X * Xᴴ) *ᵥ x = ∑ k, (star x ⬝ᵥ X.col k) * (star (X.col k) ⬝ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_mulVec]
  rfl

lemma gram_trace (X : Mat n) : (X * Xᴴ).trace = ∑ k, star (X.col k) ⬝ᵥ X.col k := by
  rw [Matrix.trace_mul_comm]
  rfl

/-- `ρ ≤ tr ρ` for positive semidefinite `ρ`. -/
lemma state_le_one {ρ : Mat n} (h : IsState ρ) : (1 - ρ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_one.sub h.1.1) fun x => ?_
  obtain ⟨X, rfl⟩ := exists_gram h.1
  have h1 := h.2
  rw [gram_trace] at h1
  rw [sub_mulVec, dotProduct_sub, gram_apply, one_mulVec, ← one_mul (star x ⬝ᵥ x), ← h1,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_nonneg fun k _ => rankone_le _ _

lemma state_sub_sq {ρ : Mat n} (h : IsState ρ) : (ρ - ρ * ρ).PosSemidef := by
  obtain ⟨X, rfl⟩ := exists_gram h.1
  have h' : IsState (Xᴴ * X) := ⟨posSemidef_conjTranspose_mul_self X, by
    rw [Matrix.trace_mul_comm]; exact h.2⟩
  have := (state_le_one h').mul_mul_conjTranspose_same X
  convert this using 1
  noncomm_ring

/-- If `a` and `b` have overlap `0`, the overlaps of a third state with `a` and `b` add up to at most `1`. -/
lemma two_overlaps_le {a b c : Mat n} (ha : IsState a) (hb : IsState b) (hc : IsState c)
    (hab : (a * b).trace = 0) : (a * c).trace + (b * c).trace ≤ 1 := by
  have ab := mul_eq_zero_of_trace ha.1 hb.1 hab
  have ba := mul_eq_zero_of_trace hb.1 ha.1 (by rwa [Matrix.trace_mul_comm])
  have hH : (1 - a - b)ᴴ = 1 - a - b := ((isHermitian_one.sub ha.1.1).sub hb.1.1).eq
  have h1 := trace_mul_nonneg' (state_sub_sq ha) hc.1
  have h2 := trace_mul_nonneg' (state_sub_sq hb) hc.1
  have h3 := trace_mul_nonneg' (posSemidef_conjTranspose_mul_self (1 - a - b)) hc.1
  have e : (1 - a - b)ᴴ * (1 - a - b) = 1 - a - b - (a - a * a) - (b - b * b) := by
    rw [hH]
    simp only [mul_sub, sub_mul, one_mul, mul_one, ab, ba]
    abel
  rw [e] at h3
  have h := add_nonneg (add_nonneg h1 h2) h3
  rw [← trace_add, ← trace_add, ← add_mul, ← add_mul] at h
  have e2 : a - a * a + (b - b * b) + (1 - a - b - (a - a * a) - (b - b * b)) = 1 - a - b := by abel
  rw [e2, sub_mul, sub_mul, one_mul, trace_sub, trace_sub, hc.2, sub_sub] at h
  exact sub_nonneg.1 h

variable {V : Type}

/-- The edge `{u, v}` of `G`. -/
def edge {G : SimpleGraph V} {u v : V} (h : G.Adj u v) : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.2 h⟩

/-- The states `ρ v` realise the list `r` through the overlaps `Tr (ρ_u ρ_v)`. -/
def Realises (G : SimpleGraph V) (ρ : V → Matrix (Fin n) (Fin n) ℂ) (r : G.edgeSet → ℝ) : Prop :=
  ∀ (u v : V) (h : G.Adj u v), ((r (edge h) : ℝ) : ℂ) = (ρ u * ρ v).trace

/-- `Q(G)`: lists realised by density matrices of some finite size. -/
def Q (G : SimpleGraph V) : Set (G.edgeSet → ℝ) :=
  {r | ∃ (n : ℕ) (ρ : V → Matrix (Fin n) (Fin n) ℂ), (∀ v, IsState (ρ v)) ∧ Realises G ρ r}

/-- `Q(G)|pure`: lists realised by pure states. -/
def Qpure (G : SimpleGraph V) : Set (G.edgeSet → ℝ) :=
  {r | ∃ (n : ℕ) (ρ : V → Matrix (Fin n) (Fin n) ℂ), (∀ v, IsPure (ρ v)) ∧ Realises G ρ r}

/-- Diagonals of the three states that are used: two basis states and one half of the identity. -/
noncomputable def p : Fin 3 → Fin 2 → ℝ := ![![1, 0], ![0, 1], ![1 / 2, 1 / 2]]

/-- The three qubit states. -/
noncomputable def M (k : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i => ((p k i : ℝ) : ℂ)

lemma M_state (k : Fin 3) : IsState (M k) := by
  refine ⟨PosSemidef.diagonal fun i => ?_, ?_⟩
  · have : 0 ≤ p k i := by fin_cases k <;> fin_cases i <;> simp [p]
    simpa using this
  · rw [M, trace_diagonal, Fin.sum_univ_two]
    fin_cases k <;> simp [p]
    norm_num

/-- The overlaps of the three qubit states. -/
noncomputable def ov (k l : Fin 3) : ℝ := p k 0 * p l 0 + p k 1 * p l 1

lemma ov_comm (k l : Fin 3) : ov k l = ov l k := by simp only [ov]; ring

lemma ov_mem (k l : Fin 3) : 0 ≤ ov k l ∧ ov k l ≤ 1 := by
  fin_cases k <;> fin_cases l <;> simp [ov, p] <;> norm_num

lemma M_trace (k l : Fin 3) : (M k * M l).trace = ((ov k l : ℝ) : ℂ) := by
  rw [M, M, diagonal_mul_diagonal, trace_diagonal, Fin.sum_univ_two, ov]
  push_cast; rfl

/-- The list of the family in which the vertex `v` carries the state `M (c v)`. -/
noncomputable def listOf (G : SimpleGraph V) (c : V → Fin 3) : G.edgeSet → ℝ := fun e =>
  Sym2.lift ⟨fun u v => ov (c u) (c v), fun _ _ => ov_comm _ _⟩ e.1

lemma listOf_edge {G : SimpleGraph V} (c : V → Fin 3) {u v : V} (h : G.Adj u v) :
    listOf G c (edge h) = ov (c u) (c v) := rfl

lemma listOf_mem_Q (G : SimpleGraph V) (c : V → Fin 3) : listOf G c ∈ Q G :=
  ⟨2, fun v => M (c v), fun v => M_state _, fun u v h => by rw [listOf_edge, M_trace]⟩

lemma listOf_mem_cube (G : SimpleGraph V) (c : V → Fin 3) (e : G.edgeSet) :
    0 ≤ listOf G c e ∧ listOf G c e ≤ 1 := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ u v => exact ov_mem _ _

/-- **Mixed states at the boundary.** Let `f 0, …, f 4` be five vertices of `G` that are pairwise adjacent.
Some list `r` with the value `0` on the edge `f 0 f 1` and `1/2` on the nine other edges between these
vertices lies in `Q(G)`, is a boundary point of `Q(G)`, also inside the cube `[0,1]^E`, and is not realised
by pure states of any size. -/
theorem boundary_not_pure (G : SimpleGraph V) (f : Fin 5 → V) (hf : ∀ i j, i ≠ j → G.Adj (f i) (f j)) :
    ∃ r, (∀ i j (h : i ≠ j), r (edge (hf i j h)) = if s(i, j) = s(0, 1) then 0 else 1 / 2) ∧
      r ∈ Q G ∧ r ∈ frontier (Q G) ∧ r ∈ closure ({s | ∀ e, 0 ≤ s e ∧ s e ≤ 1} \ Q G) ∧ r ∉ Qpure G := by
  classical
  have inj : ∀ i j, f i = f j → i = j := fun i j h => by
    by_contra hij
    exact (hf i j hij).ne h
  let c : V → Fin 3 := fun v => if v = f 0 then 0 else if v = f 1 then 1 else 2
  have c0 : c (f 0) = 0 := by simp [c]
  have c1 : c (f 1) = 1 := by
    have : f 1 ≠ f 0 := fun h => absurd (inj _ _ h) (by decide)
    simp [c, this]
  have c2 : ∀ j : Fin 5, 1 < j → c (f j) = 2 := fun j hj => by
    have h0 : f j ≠ f 0 := fun h => absurd (inj _ _ h) (by omega)
    have h1 : f j ≠ f 1 := fun h => absurd (inj _ _ h) (by omega)
    simp [c, h0, h1]
  have hQ := listOf_mem_Q G c
  have h01 := hf 0 1 (by decide)
  have h02 := hf 0 2 (by decide)
  have h12 := hf 1 2 (by decide)
  have ne1 : edge h01 ≠ edge h02 := fun h => by
    have := congrArg Subtype.val h
    simp only [edge, Sym2.eq_iff] at this
    rcases this with ⟨_, h⟩ | ⟨h, _⟩
    · exact absurd (inj _ _ h) (by decide)
    · exact absurd (inj _ _ h) (by decide)
  have ne2 : edge h12 ≠ edge h02 := fun h => by
    have := congrArg Subtype.val h
    simp only [edge, Sym2.eq_iff] at this
    rcases this with ⟨h, _⟩ | ⟨h, _⟩
    · exact absurd (inj _ _ h) (by decide)
    · exact absurd (inj _ _ h) (by decide)
  have v02 : listOf G c (edge h02) = 1 / 2 := by
    rw [listOf_edge, c0, c2 2 (by decide)]; simp [ov, p]
  have hcl : listOf G c ∈ closure ({s | ∀ e, 0 ≤ s e ∧ s e ≤ 1} \ Q G) := by
    have hcont : Continuous fun t : ℝ => Function.update (listOf G c) (edge h02) t :=
      continuous_const.update _ continuous_id
    have ht : Filter.Tendsto (fun t : ℝ => Function.update (listOf G c) (edge h02) t) (𝓝[>] (1 / 2))
        (𝓝 (listOf G c)) := by
      have := (hcont.tendsto (1 / 2)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 / 2)))
      rwa [← v02, Function.update_eq_self, v02] at this
    refine mem_closure_of_tendsto ht ?_
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (1 / 2), t ∈ Set.Ioo (1 / 2 : ℝ) 1 := Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hev] with t ht
    refine ⟨fun e => ?_, ?_⟩
    · by_cases he : e = edge h02
      · subst he
        rw [Function.update_self]
        exact ⟨by linarith [ht.1], ht.2.le⟩
      · rw [Function.update_of_ne he]
        exact listOf_mem_cube G c e
    · rintro ⟨n, ρ, hρ, hr⟩
      have r1 := hr _ _ h01
      have r2 := hr _ _ h02
      have r3 := hr _ _ h12
      rw [Function.update_of_ne ne1, listOf_edge, c0, c1] at r1
      rw [Function.update_self] at r2
      rw [Function.update_of_ne ne2, listOf_edge, c1, c2 2 (by decide)] at r3
      have h := two_overlaps_le (hρ (f 0)) (hρ (f 1)) (hρ (f 2)) (by rw [← r1]; simp [ov, p])
      rw [← r2, ← r3, ← Complex.ofReal_add] at h
      have h' := Complex.real_le_real.1 (h.trans_eq Complex.ofReal_one.symm)
      have : ov 1 2 = 1 / 2 := by simp [ov, p]
      linarith [ht.1]
  have hval : ∀ i j (h : i ≠ j), listOf G c (edge (hf i j h)) = if s(i, j) = s(0, 1) then 0 else 1 / 2 := by
    have hc : ∀ j, c (f j) = (![0, 1, 2, 2, 2] : Fin 5 → Fin 3) j := fun j => by
      fin_cases j
      · exact c0
      · exact c1
      · exact c2 2 (by decide)
      · exact c2 3 (by decide)
      · exact c2 4 (by decide)
    intro i j h
    rw [listOf_edge, hc, hc]
    fin_cases i <;> fin_cases j <;> simp [ov, p] at h ⊢ <;> norm_num
  refine ⟨listOf G c, hval, hQ, ?_, hcl, ?_⟩
  · rw [frontier_eq_closure_inter_closure]
    exact ⟨subset_closure hQ, closure_mono (Set.sdiff_subset_compl _ _) hcl⟩
  · rintro ⟨n, ρ, hρ, hr⟩
    refine no_five_pure (ρ := fun i => ρ (f i)) (fun i => hρ _) ?_ fun i j hij hne => ?_
    · rw [← hr _ _ h01, hval 0 1 (by decide)]; simp
    · rw [← hr _ _ (hf i j hij.ne), hval i j hij.ne, ite_eq_right ?_]
      · push_cast; rfl
      · rw [Sym2.eq_iff]
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hne rfl
        · exact absurd hij (by decide)

/-- The complete graph on five vertices: the list with one value `0` and nine values `1/2`. -/
theorem complete_five (r : (⊤ : SimpleGraph (Fin 5)).edgeSet → ℝ)
    (h : ∀ e, r e = if e.1 = s(0, 1) then 0 else 1 / 2) :
    r ∈ Q (⊤ : SimpleGraph (Fin 5)) ∧ r ∈ frontier (Q (⊤ : SimpleGraph (Fin 5))) ∧
      r ∉ Qpure (⊤ : SimpleGraph (Fin 5)) := by
  obtain ⟨r', h1, h2, h3, _, h4⟩ := boundary_not_pure (⊤ : SimpleGraph (Fin 5)) id (fun i j hij => hij)
  have : r = r' := by
    funext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => exact (h _).trans (h1 u v (by simpa using he)).symm
  exact this ▸ ⟨h2, h3, h4⟩

end OAMD.FiveStates
