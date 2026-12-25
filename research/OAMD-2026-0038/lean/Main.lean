import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module

/-!
# Convexity of sets of two-state overlaps

`G` is a finite graph, and an edge weighting `r` is realised by states `ρ_v` if `r_uv = Tr (ρ_u ρ_v)`.

* `incoherent_classification`: the set realised by jointly diagonal states is convex, equivalently
  equal to the event graph polytope, exactly when every edge has an endpoint of degree one.
* `quantum_classification`: the set realised by all states (or by pure states) is convex exactly when
  `G` has no `K₄` minor.
* `four_state_bound`: the inequality behind the obstruction.
* `isDeterministic_iff`: the lists of vertex labellings, described by paths of edges of weight one.
* `diamond_range`: the exact range of one overlap when the other five of four states are fixed.
-/

open Matrix Finset
open scoped ComplexOrder

namespace OAMD.EventGraph

variable {n : ℕ}

local notation "Mat" n => Matrix (Fin n) (Fin n) ℂ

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
        ext i j; simp [vecMulVec_apply]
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


/-- A density matrix: positive semidefinite with trace one. -/
def IsState (ρ : Matrix (Fin n) (Fin n) ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- The rank one projector of a vector. -/
def proj (ψ : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := vecMulVec ψ (star ψ)

/-- A pure state: the projector of a unit vector. -/
def IsPure (ρ : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ ψ : Fin n → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ ρ = proj ψ

lemma IsPure.isState {ρ : Mat n} (h : IsPure ρ) : IsState ρ := by
  obtain ⟨ψ, h1, rfl⟩ := h
  refine ⟨posSemidef_vecMulVec_self_star ψ, ?_⟩
  rw [proj, trace_vecMulVec, dotProduct_comm]; exact h1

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

lemma trace_sq_le {ρ : Mat n} (h : IsState ρ) : (ρ * ρ).trace ≤ 1 := by
  have := (state_sub_sq h).trace_nonneg
  rw [trace_sub, h.2] at this
  exact sub_nonneg.1 this

/-- Overlap one forces equality. -/
lemma eq_of_trace_mul_eq_one {ρ σ : Mat n} (hρ : IsState ρ) (hσ : IsState σ)
    (h : (ρ * σ).trace = 1) : ρ = σ := by
  have hH : (ρ - σ)ᴴ = ρ - σ := (hρ.1.1.sub hσ.1.1).eq
  have h1 : ((ρ - σ)ᴴ * (ρ - σ)).trace = (ρ * ρ).trace + (σ * σ).trace - 2 := by
    rw [hH, sub_mul, mul_sub, mul_sub, trace_sub, trace_sub, trace_sub, Matrix.trace_mul_comm σ ρ, h]
    ring
  have h2 : ((ρ - σ)ᴴ * (ρ - σ)).trace ≤ 0 := by
    rw [h1]
    calc (ρ * ρ).trace + (σ * σ).trace - 2 ≤ 1 + 1 - 2 := by
          gcongr <;> exact trace_sq_le ‹_›
      _ = 0 := by norm_num
  have h3 := le_antisymm h2 (posSemidef_conjTranspose_mul_self (ρ - σ)).trace_nonneg
  exact sub_eq_zero.1 (trace_conjTranspose_mul_self_eq_zero_iff.1 h3)

/-- `tr (B C) ≤ tr B · tr C` for positive semidefinite matrices. -/
lemma trace_mul_le {B C : Mat n} (hB : B.PosSemidef) (hC : C.PosSemidef) :
    (B * C).trace ≤ B.trace * C.trace := by
  obtain ⟨X, rfl⟩ := exists_gram hB
  have hM : ((X * Xᴴ).trace • (1 : Mat n) - X * Xᴴ).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · refine IsHermitian.sub ?_ hB.1
      have ht : star (X * Xᴴ).trace = (X * Xᴴ).trace := by
        rw [← trace_conjTranspose, hB.1.eq]
      rw [IsHermitian, conjTranspose_smul, ht, conjTranspose_one]
    · rw [sub_mulVec, dotProduct_sub, gram_apply, smul_mulVec, one_mulVec, dotProduct_smul,
        smul_eq_mul, gram_trace, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_nonneg fun k _ => rankone_le _ _
  have := trace_mul_nonneg' hM hC
  rw [sub_mul, trace_sub, smul_mul_assoc, one_mul, trace_smul, smul_eq_mul] at this
  exact sub_nonneg.1 this

/-- Compressing `b` by `1 - a` leaves trace at most `1 - tr (a b)`. -/
lemma trace_compress_le {a b : Mat n} (ha : IsState a) (hb : IsState b) :
    ((1 - a) * b * (1 - a)).trace ≤ 1 - (a * b).trace := by
  have h := trace_mul_nonneg' (state_sub_sq ha) hb.1
  have e : ((1 - a) * b * (1 - a)).trace = 1 - (a * b).trace - ((a - a * a) * b).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have : (1 - a) * (1 - a) * b = b - a * b - (a - a * a) * b := by noncomm_ring
    rw [this, trace_sub, trace_sub, hb.2]
  rw [e]
  exact sub_le_self _ h

lemma trace_shuffle {x y b c : Mat n} (h : x * y = y * x) :
    ((y * b * y) * (x * c * x)).trace = ((x * b * x) * (y * c * y)).trace := by
  have t : ∀ x y : Mat n, ((y * b * y) * (x * c * x)).trace = ((x * y) * b * (y * x) * c).trace := by
    intro x y
    calc ((y * b * y) * (x * c * x)).trace = ((y * b * y * x * c) * x).trace := by
          simp only [Matrix.mul_assoc]
      _ = (x * (y * b * y * x * c)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [t x y, t y x, h]

/-- **The obstruction.** If `a ⊥ c`, `a ⊥ d` and `b ⊥ d` then
`tr (b c) ≤ (1 - tr (a b)) (1 - tr (c d))`, for density matrices of any dimension. -/
theorem four_state_bound {a b c d : Mat n} (ha : IsState a) (hb : IsState b) (hc : IsState c)
    (hd : IsState d) (hac : (a * c).trace = 0) (hbd : (b * d).trace = 0)
    (had : (a * d).trace = 0) :
    (b * c).trace ≤ (1 - (a * b).trace) * (1 - (c * d).trace) := by
  have ac := mul_eq_zero_of_trace ha.1 hc.1 hac
  have ca := mul_eq_zero_of_trace hc.1 ha.1 (by rwa [Matrix.trace_mul_comm])
  have bd := mul_eq_zero_of_trace hb.1 hd.1 hbd
  have db := mul_eq_zero_of_trace hd.1 hb.1 (by rwa [Matrix.trace_mul_comm])
  have ad := mul_eq_zero_of_trace ha.1 hd.1 had
  have da := mul_eq_zero_of_trace hd.1 ha.1 (by rwa [Matrix.trace_mul_comm])
  have hNa : (1 - a)ᴴ = 1 - a := (isHermitian_one.sub ha.1.1).eq
  have hNd : (1 - d)ᴴ = 1 - d := (isHermitian_one.sub hd.1.1).eq
  have hB : ((1 - a) * b * (1 - a)).PosSemidef := by
    have := hb.1.mul_mul_conjTranspose_same (1 - a); rwa [hNa] at this
  have hC : ((1 - d) * c * (1 - d)).PosSemidef := by
    have := hc.1.mul_mul_conjTranspose_same (1 - d); rwa [hNd] at this
  have hbN : (1 - d) * b = b := by rw [sub_mul, one_mul, db, sub_zero]
  have hbN' : b * (1 - d) = b := by rw [mul_sub, mul_one, bd, sub_zero]
  have hcN : (1 - a) * c = c := by rw [sub_mul, one_mul, ac, sub_zero]
  have hcN' : c * (1 - a) = c := by rw [mul_sub, mul_one, ca, sub_zero]
  have hcomm : (1 - a) * (1 - d) = (1 - d) * (1 - a) := by
    simp only [mul_sub, sub_mul, one_mul, mul_one, ad, da]; abel
  have key : (b * c).trace = (((1 - a) * b * (1 - a)) * ((1 - d) * c * (1 - d))).trace := by
    rw [← trace_shuffle hcomm, hbN, hbN', hcN, hcN']
  have h1 := trace_compress_le ha hb
  have h2 := trace_compress_le hd hc
  rw [Matrix.trace_mul_comm d c] at h2
  rw [key]
  exact (trace_mul_le hB hC).trans (mul_le_mul h1 h2 hC.trace_nonneg (hB.trace_nonneg.trans h1))

/-- No four density matrices, in any dimension, have overlaps `1/2` along a path `a - b - c - d`
and overlap `0` for the three other pairs. -/
theorem no_four_states {a b c d : Mat n} (ha : IsState a) (hb : IsState b) (hc : IsState c)
    (hd : IsState d) (hab : (a * b).trace = 1 / 2) (hbc : (b * c).trace = 1 / 2)
    (hcd : (c * d).trace = 1 / 2) (hac : (a * c).trace = 0) (hbd : (b * d).trace = 0)
    (had : (a * d).trace = 0) : False := by
  have h := four_state_bound ha hb hc hd hac hbd had
  rw [hab, hbc, hcd] at h
  have h' : (((1 / 2 : ℝ) : ℂ)) ≤ (((1 - 1 / 2) * (1 - 1 / 2) : ℝ) : ℂ) := by push_cast; exact h
  have := Complex.real_le_real.1 h'
  norm_num at this

lemma trace_proj_mul (ψ φ : Fin n → ℂ) :
    (proj ψ * proj φ).trace = (star ψ ⬝ᵥ φ) * (star φ ⬝ᵥ ψ) := by
  rw [proj, proj, vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_comm ψ (star φ)]


variable {V : Type}

/-- The edge `{u, v}` of `G`. -/
def edge {G : SimpleGraph V} {u v : V} (h : G.Adj u v) : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.2 h⟩

/-- The states `ρ v` realise the edge weighting `r` through two-state overlaps `Tr (ρ_u ρ_v)`. -/
def Realises (G : SimpleGraph V) (ρ : V → Matrix (Fin n) (Fin n) ℂ) (r : G.edgeSet → ℝ) : Prop :=
  ∀ (u v : V) (h : G.Adj u v), ((r (edge h) : ℝ) : ℂ) = (ρ u * ρ v).trace

/-- `Q(G)`: edge weightings realised by density matrices of some finite dimension. -/
def Q (G : SimpleGraph V) : Set (G.edgeSet → ℝ) :=
  {r | ∃ (n : ℕ) (ρ : V → Matrix (Fin n) (Fin n) ℂ), (∀ v, IsState (ρ v)) ∧ Realises G ρ r}

/-- `Q(G)|pure`: edge weightings realised by pure states. -/
def Qpure (G : SimpleGraph V) : Set (G.edgeSet → ℝ) :=
  {r | ∃ (n : ℕ) (ρ : V → Matrix (Fin n) (Fin n) ℂ), (∀ v, IsPure (ρ v)) ∧ Realises G ρ r}

/-- The deterministic edge weighting of a labelling of the vertices: `1` on an edge whose ends
have equal labels and `0` otherwise. -/
def IsDeterministic (G : SimpleGraph V) (r : G.edgeSet → ℝ) : Prop :=
  ∃ c : V → V, ∀ (u v : V) (h : G.Adj u v),
    (c u = c v → r (edge h) = 1) ∧ (c u ≠ c v → r (edge h) = 0)

/-- `C(G)`: the event graph polytope, the convex hull of the deterministic edge weightings. -/
def C (G : SimpleGraph V) : Set (G.edgeSet → ℝ) := convexHull ℝ {r | IsDeterministic G r}

lemma exists_deterministic (G : SimpleGraph V) (c : V → V) :
    ∃ r : G.edgeSet → ℝ, ∀ (u v : V) (h : G.Adj u v),
      (c u = c v → r (edge h) = 1) ∧ (c u ≠ c v → r (edge h) = 0) := by
  classical
  refine ⟨fun e => if (Sym2.map c e.1).IsDiag then 1 else 0, fun u v h => ?_⟩
  simp +contextual [edge]

lemma Qpure_subset_Q (G : SimpleGraph V) : Qpure G ⊆ Q G := by
  rintro r ⟨n, ρ, h, h'⟩
  exact ⟨n, ρ, fun v => (h v).isState, h'⟩

/-- Deterministic edge weightings are realised by basis vectors. -/
lemma deterministic_mem_Qpure [Fintype V] {G : SimpleGraph V} {r : G.edgeSet → ℝ} (h : IsDeterministic G r) :
    r ∈ Qpure G := by
  classical
  obtain ⟨c, hc⟩ := h
  let e := Fintype.equivFin V
  refine ⟨Fintype.card V, fun v => proj (Pi.single (e (c v)) 1), fun v => ⟨_, ?_, rfl⟩, ?_⟩
  · simp
  · intro u v h
    rw [trace_proj_mul]
    by_cases huv : c u = c v
    · rw [(hc u v h).1 huv]; simp [huv, ← Pi.single_star]
    · rw [(hc u v h).2 huv]; simp [huv, ← Pi.single_star]

/-- `G` has a `K₄` minor: four disjoint connected vertex sets with an edge between any two. -/
def HasK4Minor (G : SimpleGraph V) : Prop :=
  ∃ f : V → Option (Fin 4), (∀ i, (G.induce {v | f v = some i}).Connected) ∧
    ∀ i j, i ≠ j → ∃ u v, f u = some i ∧ f v = some j ∧ G.Adj u v

/-- States realising the value one along the edges of a connected set are all equal. -/
lemma const_on_branch {G : SimpleGraph V} {s : Set V} (hs : (G.induce s).Connected)
    {ρ : V → Matrix (Fin n) (Fin n) ℂ} (hρ : ∀ v, IsState (ρ v))
    (h1 : ∀ u v, G.Adj u v → u ∈ s → v ∈ s → (ρ u * ρ v).trace = 1) :
    ∀ u ∈ s, ∀ v ∈ s, ρ u = ρ v := by
  intro u hu v hv
  obtain ⟨p⟩ := hs.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  have : ∀ (a b : s), (G.induce s).Walk a b → ρ a = ρ b := by
    intro a b p
    induction p with
    | nil => rfl
    | cons hadj _ ih =>
      exact (eq_of_trace_mul_eq_one (hρ _) (hρ _) (h1 _ _ hadj (Subtype.prop _) (Subtype.prop _))).trans ih
  exact this _ _ p

/-- **Theorem 2, obstruction.** If `G` has a `K₄` minor, two deterministic edge weightings have a
midpoint that no density matrices realise. -/
theorem minor_obstruction {G : SimpleGraph V} (hG : HasK4Minor G) :
    ∃ r₁ r₂ : G.edgeSet → ℝ, IsDeterministic G r₁ ∧ IsDeterministic G r₂ ∧
      (1 / 2 : ℝ) • r₁ + (1 / 2 : ℝ) • r₂ ∉ Q G := by
  classical
  obtain ⟨f, hconn, hadj⟩ := hG
  have hrep : ∀ i, ∃ v, f v = some i := fun i => by
    obtain ⟨⟨v, hv⟩⟩ := (hconn i).nonempty
    exact ⟨v, hv⟩
  choose rep hrep using hrep
  -- the partitions `{0,1},{2,3}` and `{1,2},{0},{3}`
  let g₁ : Fin 4 → Fin 4 := ![0, 0, 2, 2]
  let g₂ : Fin 4 → Fin 4 := ![0, 1, 1, 3]
  let c (g : Fin 4 → Fin 4) (v : V) : V := (f v).elim v (fun i => rep (g i))
  have hc : ∀ g u v i j, f u = some i → f v = some j → (c g u = c g v ↔ g i = g j) := by
    intro g u v i j hu hv
    simp only [c, hu, hv, Option.elim]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have := congrArg f h
    rw [hrep, hrep] at this
    exact Option.some.inj this
  obtain ⟨r₁, h₁⟩ := exists_deterministic G (c g₁)
  obtain ⟨r₂, h₂⟩ := exists_deterministic G (c g₂)
  refine ⟨r₁, r₂, ⟨_, h₁⟩, ⟨_, h₂⟩, ?_⟩
  rintro ⟨n, ρ, hρ, hr⟩
  -- value of the midpoint between branch sets
  have val : ∀ u v i j, G.Adj u v → f u = some i → f v = some j → (ρ u * ρ v).trace
      = (((if g₁ i = g₁ j then 1 / 2 else 0) + (if g₂ i = g₂ j then 1 / 2 else 0) : ℝ) : ℂ) := by
    intro u v i j huv hu hv
    rw [← hr u v huv]
    congr 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    · split_ifs with h
      · rw [(h₁ u v huv).1 ((hc g₁ u v i j hu hv).2 h)]; norm_num
      · rw [(h₁ u v huv).2 (fun h' => h ((hc g₁ u v i j hu hv).1 h'))]; norm_num
    · split_ifs with h
      · rw [(h₂ u v huv).1 ((hc g₂ u v i j hu hv).2 h)]; norm_num
      · rw [(h₂ u v huv).2 (fun h' => h ((hc g₂ u v i j hu hv).1 h'))]; norm_num
  have hconst : ∀ i, ∀ u, f u = some i → ρ u = ρ (rep i) := fun i u hu =>
    const_on_branch (hconn i) hρ (fun u v huv hu hv => by
      rw [val u v i i huv hu hv]; norm_num) u hu (rep i) (hrep i)
  have ov : ∀ i j, i ≠ j → (ρ (rep i) * ρ (rep j)).trace
      = (((if g₁ i = g₁ j then 1 / 2 else 0) + (if g₂ i = g₂ j then 1 / 2 else 0) : ℝ) : ℂ) := by
    intro i j hij
    obtain ⟨u, v, hu, hv, huv⟩ := hadj i j hij
    rw [← hconst i u hu, ← hconst j v hv, val u v i j huv hu hv]
  refine no_four_states (hρ (rep 0)) (hρ (rep 1)) (hρ (rep 2)) (hρ (rep 3)) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    rw [ov _ _ (by decide)]
    simp [g₁, g₂]

/-- With a `K₄` minor the classical polytope is not inside the quantum set, neither quantum set is
convex, and the quantum set is not the convex hull of the pure one. -/
theorem not_convex_of_minor [Fintype V] {G : SimpleGraph V} (hG : HasK4Minor G) :
    ¬ C G ⊆ Q G ∧ ¬ Convex ℝ (Q G) ∧ ¬ Convex ℝ (Qpure G) ∧ Q G ≠ convexHull ℝ (Qpure G) := by
  obtain ⟨r₁, r₂, h₁, h₂, h⟩ := minor_obstruction hG
  have p₁ := deterministic_mem_Qpure h₁
  have p₂ := deterministic_mem_Qpure h₂
  have mid : ∀ S : Set (G.edgeSet → ℝ), Convex ℝ S → r₁ ∈ S → r₂ ∈ S →
      (1 / 2 : ℝ) • r₁ + (1 / 2 : ℝ) • r₂ ∈ S := fun S hS a b =>
    hS a b (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun hs => h (hs ?_), fun hs => h ?_, fun hs => h (Qpure_subset_Q G ?_), fun hs => h ?_⟩
  · exact mid _ (convex_convexHull ℝ _) (subset_convexHull ℝ _ h₁) (subset_convexHull ℝ _ h₂)
  · exact mid _ hs (Qpure_subset_Q G p₁) (Qpure_subset_Q G p₂)
  · exact mid _ hs p₁ p₂
  · rw [hs]
    exact mid _ (convex_convexHull ℝ _) (subset_convexHull ℝ _ p₁) (subset_convexHull ℝ _ p₂)


/-! ## Multi-affine extension -/

section multiaffine
variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- The edge weighting of a labelling of the vertices by vectors, for a symmetric form `b`. -/
def weight (G : SimpleGraph V) (b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hb : ∀ x y, b x y = b y x) (ρ : V → E) :
    G.edgeSet → ℝ :=
  fun e => Sym2.lift ⟨fun u v => b (ρ u) (ρ v), fun u v => hb (ρ u) (ρ v)⟩ e.1

lemma weight_edge {G : SimpleGraph V} {b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {hb : ∀ x y, b x y = b y x}
    {ρ : V → E} {u v : V} (h : G.Adj u v) : weight G b hb ρ (edge h) = b (ρ u) (ρ v) := rfl

/-- If all labellings by elements of `A` land in a convex set `K`, so do all labellings by elements
of the convex hull of `A`. -/
lemma multiaffine [Fintype V] {G : SimpleGraph V} {b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    {hb : ∀ x y, b x y = b y x} {A : Set E} {K : Set (G.edgeSet → ℝ)} (hK : Convex ℝ K)
    (hA : ∀ ρ : V → E, (∀ v, ρ v ∈ A) → weight G b hb ρ ∈ K) :
    ∀ ρ : V → E, (∀ v, ρ v ∈ convexHull ℝ A) → weight G b hb ρ ∈ K := by
  classical
  have main : ∀ s : Finset V, ∀ ρ : V → E, (∀ v ∈ s, ρ v ∈ convexHull ℝ A) → (∀ v ∉ s, ρ v ∈ A) →
      weight G b hb ρ ∈ K := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro ρ _ h; exact hA ρ (fun v => h v (by simp))
    | insert a s ha ih =>
      intro ρ h1 h2
      have hconv : Convex ℝ {x : E | weight G b hb (Function.update ρ a x) ∈ K} := by
        intro x hx y hy α β hα hβ hαβ
        have : weight G b hb (Function.update ρ a (α • x + β • y))
            = α • weight G b hb (Function.update ρ a x) + β • weight G b hb (Function.update ρ a y) := by
          funext e
          obtain ⟨e, he⟩ := e
          induction e using Sym2.ind with
          | _ u v =>
            have huv : G.Adj u v := he
            change b _ _ = α * b _ _ + β * b _ _
            by_cases hu : u = a
            · subst hu
              have hv : v ≠ u := huv.ne'
              simp [Function.update_of_ne hv]
            · by_cases hv : v = a
              · subst hv
                simp [Function.update_of_ne hu]
              · simp only [Function.update_of_ne hu, Function.update_of_ne hv]
                rw [← add_mul, hαβ, one_mul]
        change weight G b hb _ ∈ K
        rw [this]
        exact hK hx hy hα hβ hαβ
      have hsub : convexHull ℝ A ⊆ {x : E | weight G b hb (Function.update ρ a x) ∈ K} := by
        refine convexHull_min (fun x hx => ?_) hconv
        refine ih _ (fun v hv => ?_) (fun v hv => ?_)
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hv ha)]
          exact h1 v (mem_insert_of_mem hv)
        · by_cases hva : v = a
          · subst hva; simpa using hx
          · rw [Function.update_of_ne hva]
            exact h2 v (by simp [hva, hv])
      have := hsub (h1 a (mem_insert_self a s))
      simpa using this
  exact fun ρ h => main univ ρ (fun v _ => h v) (by simp)

end multiaffine

/-! ## Incoherent realisations -/

/-- The states are diagonal in one common orthonormal basis (given by a unitary matrix). -/
def SetIncoherent (ρ : V → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ U : Matrix (Fin n) (Fin n) ℂ, Uᴴ * U = 1 ∧
    ∀ v i j, i ≠ j → (U * ρ v * Uᴴ) i j = 0

/-- `Q(G)|inc`: edge weightings realised by set-incoherent density matrices. -/
def Qinc (G : SimpleGraph V) : Set (G.edgeSet → ℝ) :=
  {r | ∃ (n : ℕ) (ρ : V → Matrix (Fin n) (Fin n) ℂ),
    (∀ v, IsState (ρ v)) ∧ SetIncoherent ρ ∧ Realises G ρ r}

/-- Incoherent realisations are pairwise products of probability vectors. -/
lemma mem_Qinc_iff {G : SimpleGraph V} {r : G.edgeSet → ℝ} :
    r ∈ Qinc G ↔ ∃ (n : ℕ) (p : V → Fin n → ℝ), (∀ v i, 0 ≤ p v i) ∧ (∀ v, ∑ i, p v i = 1) ∧
      ∀ (u v : V) (h : G.Adj u v), r (edge h) = ∑ i, p u i * p v i := by
  constructor
  · rintro ⟨n, ρ, hρ, ⟨U, hU, hd⟩, hr⟩
    have hU' : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
    have hpsd : ∀ v, (U * ρ v * Uᴴ).PosSemidef := fun v => (hρ v).1.mul_mul_conjTranspose_same U
    have hre : ∀ v i, (((U * ρ v * Uᴴ) i i).re : ℂ) = (U * ρ v * Uᴴ) i i := fun v i => by
      have := (Complex.le_def.1 ((hpsd v).diag_nonneg (i := i))).2
      exact Complex.ext (by simp) (by simpa using this)
    refine ⟨n, fun v i => ((U * ρ v * Uᴴ) i i).re, fun v i => ?_, fun v => ?_, fun u v h => ?_⟩
    · exact (Complex.le_def.1 ((hpsd v).diag_nonneg (i := i))).1
    · have h1 : (U * ρ v * Uᴴ).trace = 1 := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]; exact (hρ v).2
      apply Complex.ofReal_injective
      push_cast
      rw [← h1]
      exact Finset.sum_congr rfl fun i _ => hre v i
    · apply Complex.ofReal_injective
      rw [hr u v h]
      push_cast
      have h1 : (ρ u * ρ v).trace = ((U * ρ u * Uᴴ) * (U * ρ v * Uᴴ)).trace := by
        have : (U * ρ u * Uᴴ) * (U * ρ v * Uᴴ) = U * (ρ u * ρ v) * Uᴴ := by
          calc _ = U * ρ u * (Uᴴ * U) * ρ v * Uᴴ := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [hU]; simp only [Matrix.mul_assoc, Matrix.one_mul]
        rw [this, Matrix.trace_mul_comm (U * (ρ u * ρ v)) Uᴴ, ← Matrix.mul_assoc, hU, Matrix.one_mul]
      rw [h1, Matrix.trace]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hre, hre, diag_apply, Matrix.mul_apply, Finset.sum_eq_single i]
      · intro j _ hj
        rw [hd u i j (Ne.symm hj), zero_mul]
      · simp
  · rintro ⟨n, p, h0, h1, hr⟩
    refine ⟨n, fun v => diagonal fun i => (p v i : ℂ), fun v => ⟨?_, ?_⟩, ⟨1, by simp, fun v i j hij => ?_⟩, ?_⟩
    · exact PosSemidef.diagonal fun i => Complex.zero_le_real.2 (h0 v i)
    · rw [trace_diagonal]; exact_mod_cast h1 v
    · simp [hij]
    · intro u v h
      rw [hr u v h, diagonal_mul_diagonal, trace_diagonal]
      push_cast; rfl

lemma deterministic_mem_Qinc [Fintype V] {G : SimpleGraph V} {r : G.edgeSet → ℝ}
    (h : IsDeterministic G r) : r ∈ Qinc G := by
  classical
  obtain ⟨c, hc⟩ := h
  let e := Fintype.equivFin V
  refine mem_Qinc_iff.2 ⟨Fintype.card V, fun v => Pi.single (e (c v)) 1, fun v i => ?_, ?_, ?_⟩
  · by_cases hi : i = e (c v)
    · subst hi; simp
    · simp [hi]
  · intro v; simp
  · intro u v h
    by_cases huv : c u = c v
    · rw [(hc u v h).1 huv]; simp [huv, Pi.single_apply]
    · rw [(hc u v h).2 huv]; simp [Pi.single_apply, Ne.symm huv]

/-- `Q(G)|inc ⊆ C(G)`. -/
lemma Qinc_subset_C [Fintype V] (G : SimpleGraph V) : Qinc G ⊆ C G := by
  classical
  intro r hr
  obtain ⟨n, p, h0, h1, hr⟩ := mem_Qinc_iff.1 hr
  let b : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ
  have hb : ∀ x y, b x y = b y x := fun x y => dotProduct_comm x y
  have hw : r = weight G b hb p := by
    funext e
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ u v => exact hr u v he
  rw [hw]
  refine multiaffine (A := Set.range fun i : Fin n => (Pi.single i (1 : ℝ) : Fin n → ℝ))
    (convex_convexHull ℝ _) ?_ p ?_
  · intro ρ hρ
    choose f hf using hρ
    have hne : ∀ v : V, Nonempty V := fun v => ⟨v⟩
    -- relabel the basis indices by vertices
    let c : V → V := fun v => (⟨f v, v, rfl⟩ : Set.range f).2.choose
    have hcf : ∀ v, f (c v) = f v := fun v => (⟨f v, v, rfl⟩ : Set.range f).2.choose_spec
    have hcc : ∀ u v, f u = f v → c u = c v := by
      intro u v h
      have : (⟨f u, u, rfl⟩ : Set.range f) = ⟨f v, v, rfl⟩ := Subtype.ext h
      simp only [c]
      congr 1
      funext y
      simp [h]
    refine subset_convexHull ℝ _ ⟨c, fun u v h => ?_⟩
    have hval : weight G b hb ρ (edge h) = if f u = f v then 1 else 0 := by
      rw [weight_edge, ← hf, ← hf]
      change (Pi.single (f u) (1 : ℝ) : Fin n → ℝ) ⬝ᵥ Pi.single (f v) 1 = _
      simp [Pi.single_apply, eq_comm]
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · rw [hval, ite_eq_left (by rw [← hcf u, hc, hcf])]
    · rw [hval, ite_eq_right (fun h' => hc (hcc u v h'))]
  · intro v
    have : p v = ∑ i, p v i • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [this]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => h0 v i) (h1 v)
      fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩


/-! ## Theorem 1: which graphs have a convex incoherent set -/

/-- Every edge has an endpoint of degree one: every component is a star or a single vertex. -/
def StarForest (G : SimpleGraph V) : Prop :=
  ∀ u v, G.Adj u v → (∀ w, G.Adj u w → w = v) ∨ (∀ w, G.Adj v w → w = u)

/-- Agreement probability one makes the second distribution deterministic. -/
lemma point_mass {p q : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hq : ∀ i, 0 ≤ q i)
    (hq1 : ∑ i, q i = 1) (h : ∑ i, p i * q i = 1) : ∃ i, q i = 1 := by
  have hle : ∀ i, q i ≤ 1 := fun i => hq1 ▸ Finset.single_le_sum (fun j _ => hq j) (mem_univ i)
  have h0 : ∑ i, p i * (1 - q i) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hp1, h, sub_self]
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (hp i) (sub_nonneg.2 (hle i))).1 h0
  by_contra hcon
  push Not at hcon
  have : ∀ i, p i = 0 := fun i => by
    rcases mul_eq_zero.1 (h1 i (mem_univ i)) with h2 | h2
    · exact h2
    · exact absurd (by linarith) (hcon i)
  simp [this] at hp1

lemma point_mass_zero {q : Fin n → ℝ} (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) {i j : Fin n}
    (hi : q i = 1) (hij : j ≠ i) : q j = 0 := by
  have h1 : q i + q j ≤ ∑ k, q k := by
    rw [← Finset.sum_pair hij.symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => hq k
  have := hq j
  linarith

/-- On a path `a - u - v - b` the values `1, 1/2, 1` are not incoherent. -/
lemma no_path {a u v b : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) (ha1 : ∑ i, a i = 1) (hu : ∀ i, 0 ≤ u i)
    (hu1 : ∑ i, u i = 1) (hv : ∀ i, 0 ≤ v i) (hv1 : ∑ i, v i = 1) (hb : ∀ i, 0 ≤ b i)
    (hb1 : ∑ i, b i = 1) (h1 : ∑ i, a i * u i = 1) (h2 : ∑ i, b i * v i = 1)
    (h3 : ∑ i, u i * v i = 1 / 2) : False := by
  obtain ⟨i, hi⟩ := point_mass ha ha1 hu hu1 h1
  obtain ⟨j, hj⟩ := point_mass hb hb1 hv hv1 h2
  rw [Finset.sum_eq_single i (fun k _ hk => by rw [point_mass_zero hu hu1 hi hk, zero_mul])
    (by simp), hi, one_mul] at h3
  by_cases hij : i = j
  · rw [hij, hj] at h3; norm_num at h3
  · rw [point_mass_zero hv hv1 hj hij] at h3; norm_num at h3

/-- On a triangle the values `2/3, 2/3, 1/3` are not incoherent. -/
lemma no_triangle {p q s : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) (hs : ∀ i, 0 ≤ s i) (hs1 : ∑ i, s i = 1)
    (h1 : ∑ i, p i * q i = 2 / 3) (h2 : ∑ i, p i * s i = 2 / 3)
    (h3 : ∑ i, q i * s i = 1 / 3) : False := by
  have hle : ∀ i, q i ≤ 1 := fun i => hq1 ▸ Finset.single_le_sum (fun j _ => hq j) (mem_univ i)
  have hle' : ∀ i, s i ≤ 1 := fun i => hs1 ▸ Finset.single_le_sum (fun j _ => hs j) (mem_univ i)
  have hqs : ∀ i, q i * s i ≤ 1 / 3 := fun i =>
    h3 ▸ Finset.single_le_sum (f := fun i => q i * s i) (fun j _ => mul_nonneg (hq j) (hs j))
      (mem_univ i)
  have hge : ∀ i, (1 - q i) * (1 - s i) ≤ 4 / 3 - q i - s i := fun i => by nlinarith [hqs i]
  have hge0 : ∀ i, 0 ≤ (1 - q i) * (1 - s i) := fun i =>
    mul_nonneg (sub_nonneg.2 (hle i)) (sub_nonneg.2 (hle' i))
  have h0 : ∑ i, p i * (4 / 3 - q i - s i) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, h1, h2, ← Finset.sum_mul, hp1]; norm_num
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (hp i) ((hge0 i).trans (hge i))).1 h0
  have key : ∀ i, p i ≠ 0 → (q i = 1 ∧ s i = 1 / 3) ∨ (s i = 1 ∧ q i = 1 / 3) := fun i hi => by
    have e := (mul_eq_zero.1 (hz i (mem_univ i))).resolve_left hi
    have e2 : (1 - q i) * (1 - s i) = 0 := le_antisymm ((hge i).trans e.le) (hge0 i)
    rcases mul_eq_zero.1 e2 with h | h
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  -- a single index carries all of `p`
  have fin : ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) → ∑ i, t i = 1 →
      (∀ i, p i ≠ 0 → t i = 1 ∨ t i = 1 / 3) → ∑ i, p i * t i = 2 / 3 → ∀ i, p i ≠ 0 → t i ≠ 1 := by
    intro t ht ht1 htv hpt i _ hti
    have hp0 : ∀ j, j ≠ i → p j = 0 := fun j hj => by
      by_contra hne
      have := point_mass_zero ht ht1 hti hj
      rcases htv j hne with h | h <;> rw [this] at h <;> norm_num at h
    have e1 : p i = 1 := by
      rw [← hp1, Finset.sum_eq_single i (fun j _ hj => hp0 j hj) (by simp)]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hp0 j hj, zero_mul]) (by simp), e1, hti] at hpt
    norm_num at hpt
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    simp [hcon] at hp1
  rcases key i hi with ⟨h, -⟩ | ⟨h, -⟩
  · exact fin q hq hq1 (fun j hj => (key j hj).elim (fun h => .inl h.1) (fun h => .inr h.2)) h1 i hi h
  · exact fin s hs hs1 (fun j hj => (key j hj).elim (fun h => .inr h.2) (fun h => .inl h.1)) h2 i hi h

/-- If `C(G) ⊆ Q(G)|inc` then `G` is a star forest. -/
lemma starForest_of_subset [Fintype V] {G : SimpleGraph V} (hG : C G ⊆ Qinc G) :
    StarForest G := by
  classical
  intro u v huv
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨a, hua, hav⟩, ⟨b, hvb, hbu⟩⟩ := hcon
  have hC : ∀ c : V → V, ∃ r, r ∈ C G ∧ ∀ (x y : V) (h : G.Adj x y),
      (c x = c y → r (edge h) = 1) ∧ (c x ≠ c y → r (edge h) = 0) := fun c => by
    obtain ⟨r, hr⟩ := exists_deterministic G c
    exact ⟨r, subset_convexHull ℝ _ ⟨c, hr⟩, hr⟩
  have hconv : Convex ℝ (C G) := convex_convexHull ℝ _
  have huv' := huv.ne
  have hua' := hua.ne
  have hvb' := hvb.ne
  by_cases hab : a = b
  · subst hab
    obtain ⟨r₁, m₁, h₁⟩ := hC (fun x => if x = u then a else x)
    obtain ⟨r₂, m₂, h₂⟩ := hC (fun x => if x = v then a else x)
    obtain ⟨r₃, m₃, h₃⟩ := hC (fun x => if x = u ∨ x = v then a else x)
    have hm : (2 / 3 : ℝ) • ((1 / 2 : ℝ) • r₁ + (1 / 2 : ℝ) • r₂) + (1 / 3 : ℝ) • r₃ ∈ C G :=
      hconv (hconv m₁ m₂ (by norm_num) (by norm_num) (by norm_num)) m₃
        (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨n, p, h0, h1, hr⟩ := mem_Qinc_iff.1 (hG hm)
    have e1 := hr a u hua.symm
    have e2 := hr a v hvb.symm
    have e3 := hr u v huv
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 e3
    rw [(h₁ a u hua.symm).1 (by simp [hua'.symm]), (h₂ a u hua.symm).2 (by simp [huv', hua'.symm]),
      (h₃ a u hua.symm).1 (by simp)] at e1
    rw [(h₁ a v hvb.symm).2 (by simp [huv'.symm, hvb'.symm]), (h₂ a v hvb.symm).1 (by simp),
      (h₃ a v hvb.symm).1 (by simp)] at e2
    rw [(h₁ u v huv).2 (by simp [huv'.symm, hvb'.symm]), (h₂ u v huv).2 (by simp [huv', hua']),
      (h₃ u v huv).1 (by simp)] at e3
    exact no_triangle (h0 a) (h1 a) (h0 u) (h1 u) (h0 v) (h1 v) (by rw [← e1]; norm_num)
      (by rw [← e2]; norm_num) (by rw [← e3]; norm_num)
  · obtain ⟨r₁, m₁, h₁⟩ := hC (fun x => if x = a then u else if x = b then v else x)
    obtain ⟨r₂, m₂, h₂⟩ := hC (fun x => if x = a ∨ x = b ∨ x = v then u else x)
    have hm : (1 / 2 : ℝ) • r₁ + (1 / 2 : ℝ) • r₂ ∈ C G :=
      hconv m₁ m₂ (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨n, p, h0, h1, hr⟩ := mem_Qinc_iff.1 (hG hm)
    have e1 := hr a u hua.symm
    have e2 := hr b v hvb.symm
    have e3 := hr u v huv
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 e3
    rw [(h₁ a u hua.symm).1 (by simp [hua', Ne.symm hbu]), (h₂ a u hua.symm).1 (by simp)] at e1
    rw [(h₁ b v hvb.symm).1 (by simp [Ne.symm hab, Ne.symm hav, hvb']),
      (h₂ b v hvb.symm).1 (by simp)] at e2
    rw [(h₁ u v huv).2 (by simp [hua', Ne.symm hbu, Ne.symm hav, hvb', huv']),
      (h₂ u v huv).1 (by simp)] at e3
    exact no_path (h0 a) (h1 a) (h0 u) (h1 u) (h0 v) (h1 v) (h0 b) (h1 b) (by rw [← e1]; norm_num)
      (by rw [← e2]; norm_num) (by rw [← e3]; norm_num)

/-- For a star forest every edge weighting with values in `[0,1]` is incoherently realisable. -/
lemma cube_subset_Qinc [Fintype V] {G : SimpleGraph V} (hG : StarForest G) {r : G.edgeSet → ℝ}
    (hr : ∀ e, 0 ≤ r e ∧ r e ≤ 1) : r ∈ Qinc G := by
  classical
  let e := Fintype.equivFin V
  -- a leaf has a unique neighbour, and in an isolated edge the smaller endpoint is the leaf
  let leaf (v w : V) : Prop := G.Adj v w ∧ (∀ w', G.Adj v w' → w' = w) ∧
    ((∀ w', G.Adj w w' → w' = v) → e v < e w)
  let hub (v : V) : V := if h : ∃ w, leaf v w then h.choose else v
  let t (v : V) : ℝ := if h : G.Adj v (hub v) then r (edge h) else 0
  have ht : ∀ v, 0 ≤ t v ∧ t v ≤ 1 := fun v => by
    simp only [t]; split_ifs with h
    · exact hr _
    · norm_num
  have hub_leaf : ∀ v w, leaf v w → hub v = w := fun v w h => by
    have hex : ∃ w, leaf v w := ⟨w, h⟩
    simp only [hub, dite_eq_left hex]
    exact h.2.1 _ hex.choose_spec.1
  have hub_not : ∀ v, (¬ ∃ w, leaf v w) → hub v = v := fun v h => by simp only [hub, dite_eq_right h]
  -- every edge joins a leaf to a vertex that is its own hub
  have hedge : ∀ u v, G.Adj u v → (hub u = v ∧ hub v = v) ∨ (hub v = u ∧ hub u = u) := by
    intro u v huv
    have hno : ∀ u v, leaf u v → ¬ ∃ w, leaf v w := by
      rintro u v ⟨h1, h2, h3⟩ ⟨w, h4, h5, h6⟩
      have : u = w := h5 u h1.symm
      subst this
      exact lt_asymm (h3 h5) (h6 h2)
    have hor : leaf u v ∨ leaf v u := by
      by_cases hu : ∀ w, G.Adj u w → w = v
      · by_cases hv : ∀ w, G.Adj v w → w = u
        · rcases lt_trichotomy (e u) (e v) with h | h | h
          · exact .inl ⟨huv, hu, fun _ => h⟩
          · exact absurd (e.injective h) huv.ne
          · exact .inr ⟨huv.symm, hv, fun _ => h⟩
        · exact .inl ⟨huv, hu, fun h => absurd h hv⟩
      · have hv := (hG u v huv).resolve_left hu
        exact .inr ⟨huv.symm, hv, fun h => absurd h hu⟩
    rcases hor with h | h
    · exact .inl ⟨hub_leaf _ _ h, hub_not _ (hno _ _ h)⟩
    · exact .inr ⟨hub_leaf _ _ h, hub_not _ (hno _ _ h)⟩
  let p (v : V) : Fin (Fintype.card V) → ℝ :=
    t v • Pi.single (e (hub v)) 1 + (1 - t v) • Pi.single (e v) 1
  have hself : ∀ v, hub v = v → p v = Pi.single (e v) 1 := fun v h => by
    simp only [p, h]; rw [← add_smul]; simp
  have hval : ∀ u v (h : G.Adj u v), hub u = v → hub v = v →
      ∑ i, p u i * p v i = r (edge h) := by
    intro u v h hu hv
    have htu : t u = r (edge h) := by
      have h' : G.Adj u (hub u) := hu.symm ▸ h
      simp only [t, dite_eq_left h']
      congr 1
      exact Subtype.ext (by simp [edge, hu])
    rw [hself v hv]
    simp [p, hu, htu, Pi.single_apply, h.ne']
  refine mem_Qinc_iff.2 ⟨Fintype.card V, p, fun v i => ?_, fun v => ?_, fun u v h => ?_⟩
  · have h1 : ∀ j : Fin (Fintype.card V), 0 ≤ (Pi.single j (1 : ℝ) : Fin _ → ℝ) i := fun j => by
      rw [Pi.single_apply]; split_ifs <;> norm_num
    exact add_nonneg (mul_nonneg (ht v).1 (h1 _)) (mul_nonneg (sub_nonneg.2 (ht v).2) (h1 _))
  · simp [p, Finset.sum_add_distrib, ← Finset.mul_sum]
  · rcases hedge u v h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (hval u v h h1 h2).symm
    · rw [show edge h = edge h.symm from Subtype.ext Sym2.eq_swap, ← hval v u h.symm h1 h2]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma C_subset_cube (G : SimpleGraph V) {r : G.edgeSet → ℝ} (hr : r ∈ C G) :
    ∀ e, 0 ≤ r e ∧ r e ≤ 1 := by
  have hconv : Convex ℝ {r : G.edgeSet → ℝ | ∀ e, 0 ≤ r e ∧ r e ≤ 1} := by
    intro x hx y hy α β hα hβ hαβ e
    have h1 := hx e
    have h2 := hy e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor <;> nlinarith
  refine convexHull_min ?_ hconv hr
  rintro x ⟨c, hc⟩ ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := he
    change 0 ≤ x (edge huv) ∧ x (edge huv) ≤ 1
    by_cases h : c u = c v
    · rw [(hc u v huv).1 h]; norm_num
    · rw [(hc u v huv).2 h]; norm_num

/-- **Theorem 1.** The incoherent set is convex exactly for star forests, and exactly then it is
the event graph polytope. -/
theorem incoherent_classification [Fintype V] (G : SimpleGraph V) :
    (Convex ℝ (Qinc G) ↔ StarForest G) ∧ (Qinc G = C G ↔ StarForest G) := by
  have h1 : StarForest G → Qinc G = C G := fun h =>
    (Qinc_subset_C G).antisymm fun r hr => cube_subset_Qinc h (C_subset_cube G hr)
  refine ⟨⟨fun h => starForest_of_subset ?_, fun h => ?_⟩, ⟨fun h => starForest_of_subset h.ge, h1⟩⟩
  · exact convexHull_min (fun r hr => deterministic_mem_Qinc hr) h
  · rw [h1 h]; exact convex_convexHull ℝ _


/-! ## Theorem 2, positive direction: treewidth at most two -/

/-- The triangle condition: `1 - x - y - z + 2 √(xyz) ≥ 0`. -/
def Tri (x y z : ℝ) : Prop := 0 ≤ 1 - x - y - z + 2 * (√x * √y * √z)

lemma Tri.swap {x y z : ℝ} (h : Tri x y z) : Tri y x z := by
  unfold Tri at *; linarith [mul_comm √x √y]

lemma Tri.rot {x y z : ℝ} (h : Tri x y z) : Tri y z x := by
  unfold Tri at *; nlinarith [h]

/-- The third overlap is at most `(√(xy) + √((1-x)(1-y)))²`. -/
def Hyp (x y z : ℝ) : Prop := z ≤ x * y + (1 - x) * (1 - y) + 2 * √(x * (1 - x) * (y * (1 - y)))

lemma sqrt_prod {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    √(x * (1 - x) * (y * (1 - y))) = √x * √y * (√(1 - x) * √(1 - y)) := by
  have h1 : 0 ≤ 1 - x := by linarith
  have h2 : 0 ≤ 1 - y := by linarith
  rw [Real.sqrt_mul (mul_nonneg hx h1), Real.sqrt_mul hx, Real.sqrt_mul hy]; ring

lemma Tri.sq {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Tri x y z ↔ (√z - √x * √y) ^ 2 ≤ (1 - x) * (1 - y) := by
  have a := Real.sq_sqrt hx
  have b := Real.sq_sqrt hy
  have c := Real.sq_sqrt hz
  have e : (√z - √x * √y) ^ 2 = z + x * y - 2 * (√x * √y * √z) := by
    calc _ = √z ^ 2 + √x ^ 2 * √y ^ 2 - 2 * (√x * √y * √z) := by ring
      _ = _ := by rw [a, b, c]
  rw [e]; unfold Tri
  constructor <;> intro h <;> nlinarith

lemma hyp_iff {x y z : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) (hz : 0 ≤ z) :
    Hyp x y z ↔ √z ≤ √x * √y + √(1 - x) * √(1 - y) := by
  have h1 : 0 ≤ 1 - x := by linarith
  have h2 : 0 ≤ 1 - y := by linarith
  have e : x * y + (1 - x) * (1 - y) + 2 * √(x * (1 - x) * (y * (1 - y)))
      = (√x * √y + √(1 - x) * √(1 - y)) ^ 2 := by
    rw [sqrt_prod hx hx1 hy hy1, add_sq, mul_pow, mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy,
      Real.sq_sqrt h1, Real.sq_sqrt h2]; ring
  unfold Hyp
  rw [e, Real.sqrt_le_left (by positivity)]

lemma Tri.hyp {x y z : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) (hz : 0 ≤ z)
    (h : Tri x y z) : Hyp x y z := by
  rw [hyp_iff hx hx1 hy hy1 hz]
  rw [Tri.sq hx hy hz] at h
  have h1 : 0 ≤ 1 - x := by linarith
  have h2 : 0 ≤ 1 - y := by linarith
  have : √z - √x * √y ≤ √(1 - x) * √(1 - y) := by
    rw [← Real.sqrt_mul h1]
    exact Real.le_sqrt_of_sq_le h
  linarith

lemma tri_of_hyp {x y z : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) (hz : 0 ≤ z)
    (hz1 : z ≤ 1) (h1 : Hyp x y z) (h2 : Hyp y z x) : Tri x y z := by
  by_contra hcon
  have n1 : ¬ Tri y z x := fun h => hcon h.rot.rot
  rw [Tri.sq hx hy hz, not_le] at hcon
  rw [Tri.sq hy hz hx, not_le] at n1
  rw [hyp_iff hx hx1 hy hy1 hz] at h1
  rw [hyp_iff hy hy1 hz hz1 hx] at h2
  have low : ∀ {a b c : ℝ}, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      √c ≤ √a * √b + √(1 - a) * √(1 - b) → (1 - a) * (1 - b) < (√c - √a * √b) ^ 2 →
      √c < √a * √b := by
    intro a b c ha ha1 hb hb1 h h'
    have p1 : 0 ≤ 1 - a := by linarith
    have p2 : 0 ≤ 1 - b := by linarith
    by_contra hge
    push Not at hge
    have p3 : (√c - √a * √b) ^ 2 ≤ (√(1 - a) * √(1 - b)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    rw [mul_pow, Real.sq_sqrt p1, Real.sq_sqrt p2] at p3
    linarith
  have a1 := low hx hx1 hy hy1 h1 hcon
  have a2 := low hy hy1 hz hz1 h2 n1
  have b1 : √x * √y ≤ √x := mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 hy1)
  have b2 : √y * √z ≤ √z := mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 hy1)
  linarith

/-- The hypograph of `(x,y) ↦ (√(xy) + √((1-x)(1-y)))²` is convex. -/
lemma hyp_convex {x₁ y₁ z₁ x₂ y₂ z₂ s t : ℝ} (hx₁ : 0 ≤ x₁) (hx₁' : x₁ ≤ 1) (hy₁ : 0 ≤ y₁)
    (hy₁' : y₁ ≤ 1) (hx₂ : 0 ≤ x₂) (hx₂' : x₂ ≤ 1) (hy₂ : 0 ≤ y₂) (hy₂' : y₂ ≤ 1)
    (h₁ : Hyp x₁ y₁ z₁) (h₂ : Hyp x₂ y₂ z₂) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    Hyp (s * x₁ + t * x₂) (s * y₁ + t * y₂) (s * z₁ + t * z₂) := by
  unfold Hyp at *
  have vx₁ : 0 ≤ x₁ * (1 - x₁) := mul_nonneg hx₁ (by linarith)
  have vy₁ : 0 ≤ y₁ * (1 - y₁) := mul_nonneg hy₁ (by linarith)
  have vx₂ : 0 ≤ x₂ * (1 - x₂) := mul_nonneg hx₂ (by linarith)
  have vy₂ : 0 ≤ y₂ * (1 - y₂) := mul_nonneg hy₂ (by linarith)
  rw [Real.sqrt_mul vx₁] at h₁
  rw [Real.sqrt_mul vx₂] at h₂
  have a₁ := Real.sq_sqrt vx₁
  have b₁ := Real.sq_sqrt vy₁
  have a₂ := Real.sq_sqrt vx₂
  have b₂ := Real.sq_sqrt vy₂
  set A₁ := √(x₁ * (1 - x₁))
  set B₁ := √(y₁ * (1 - y₁))
  set A₂ := √(x₂ * (1 - x₂))
  set B₂ := √(y₂ * (1 - y₂))
  have ht' : t = 1 - s := by linarith
  have key : s * (A₁ * B₁) + t * (A₂ * B₂) + s * t * ((x₁ - x₂) * (y₁ - y₂))
      ≤ √((s * x₁ + t * x₂) * (1 - (s * x₁ + t * x₂)) * ((s * y₁ + t * y₂) * (1 - (s * y₁ + t * y₂)))) := by
    apply Real.le_sqrt_of_sq_le
    have ex : (s * x₁ + t * x₂) * (1 - (s * x₁ + t * x₂))
        = s * A₁ ^ 2 + t * A₂ ^ 2 + s * t * (x₁ - x₂) ^ 2 := by
      rw [a₁, a₂, ht']; ring
    have ey : (s * y₁ + t * y₂) * (1 - (s * y₁ + t * y₂))
        = s * B₁ ^ 2 + t * B₂ ^ 2 + s * t * (y₁ - y₂) ^ 2 := by
      rw [b₁, b₂, ht']; ring
    rw [ex, ey]
    have p1 : 0 ≤ s * t * (A₁ * B₂ - A₂ * B₁) ^ 2 := by positivity
    have p2 : 0 ≤ s * (s * t) * (A₁ * (y₁ - y₂) - (x₁ - x₂) * B₁) ^ 2 := by positivity
    have p3 : 0 ≤ t * (s * t) * (A₂ * (y₁ - y₂) - (x₁ - x₂) * B₂) ^ 2 := by positivity
    linarith
  have m1 := mul_le_mul_of_nonneg_left h₁ hs
  have m2 := mul_le_mul_of_nonneg_left h₂ ht
  have e : s * (x₁ * y₁ + (1 - x₁) * (1 - y₁)) + t * (x₂ * y₂ + (1 - x₂) * (1 - y₂))
      = (s * x₁ + t * x₂) * (s * y₁ + t * y₂) + (1 - (s * x₁ + t * x₂)) * (1 - (s * y₁ + t * y₂))
        + 2 * (s * t * ((x₁ - x₂) * (y₁ - y₂))) := by
    rw [ht']; ring
  linarith

/-- The triangle region is convex. -/
lemma tri_convex {x₁ y₁ z₁ x₂ y₂ z₂ s t : ℝ} (hx₁ : 0 ≤ x₁ ∧ x₁ ≤ 1) (hy₁ : 0 ≤ y₁ ∧ y₁ ≤ 1)
    (hz₁ : 0 ≤ z₁ ∧ z₁ ≤ 1) (hx₂ : 0 ≤ x₂ ∧ x₂ ≤ 1) (hy₂ : 0 ≤ y₂ ∧ y₂ ≤ 1)
    (hz₂ : 0 ≤ z₂ ∧ z₂ ≤ 1) (h₁ : Tri x₁ y₁ z₁) (h₂ : Tri x₂ y₂ z₂) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) : Tri (s * x₁ + t * x₂) (s * y₁ + t * y₂) (s * z₁ + t * z₂) := by
  have box : ∀ {a b : ℝ}, (0 ≤ a ∧ a ≤ 1) → (0 ≤ b ∧ b ≤ 1) →
      0 ≤ s * a + t * b ∧ s * a + t * b ≤ 1 := by
    rintro a b ⟨p, p'⟩ ⟨q, q'⟩
    constructor <;> nlinarith
  have X := box hx₁ hx₂
  have Y := box hy₁ hy₂
  have Z := box hz₁ hz₂
  refine tri_of_hyp X.1 X.2 Y.1 Y.2 Z.1 Z.2 ?_ ?_
  · exact hyp_convex hx₁.1 hx₁.2 hy₁.1 hy₁.2 hx₂.1 hx₂.2 hy₂.1 hy₂.2
      (h₁.hyp hx₁.1 hx₁.2 hy₁.1 hy₁.2 hz₁.1) (h₂.hyp hx₂.1 hx₂.2 hy₂.1 hy₂.2 hz₂.1) hs ht hst
  · exact hyp_convex hy₁.1 hy₁.2 hz₁.1 hz₁.2 hy₂.1 hy₂.2 hz₂.1 hz₂.2
      (h₁.rot.hyp hy₁.1 hy₁.2 hz₁.1 hz₁.2 hx₁.1) (h₂.rot.hyp hy₂.1 hy₂.2 hz₂.1 hz₂.2 hx₂.1) hs ht hst

/-- Real coefficients for the extension step. -/
lemma exists_coeff {X Y Z : ℝ} (hX : 0 ≤ X) (hX1 : X ≤ 1) (hZ : 0 ≤ Z) (hZ1 : Z ≤ 1)
    (h : 0 ≤ 1 - X ^ 2 - Y ^ 2 - Z ^ 2 + 2 * (X * Y * Z)) :
    ∃ s t g : ℝ, s + t * Z = X ∧ s * Z + t = Y ∧ s ^ 2 + t ^ 2 + 2 * (s * t * Z) + g ^ 2 = 1 := by
  rcases hZ1.lt_or_eq with hlt | rfl
  · have hD : 0 < 1 - Z ^ 2 := by nlinarith
    have hD0 := hD.ne'
    have hle : (X ^ 2 + Y ^ 2 - 2 * (X * Y * Z)) / (1 - Z ^ 2) ≤ 1 := by
      rw [div_le_one hD]; linarith
    refine ⟨(X - Y * Z) / (1 - Z ^ 2), (Y - X * Z) / (1 - Z ^ 2),
      √(1 - (X ^ 2 + Y ^ 2 - 2 * (X * Y * Z)) / (1 - Z ^ 2)), ?_, ?_, ?_⟩
    · field_simp; ring
    · field_simp; ring
    · rw [Real.sq_sqrt (by linarith)]; field_simp; ring
  · have hXY : X = Y := by nlinarith [sq_nonneg (X - Y)]
    refine ⟨X, 0, √(1 - X ^ 2), by ring, by rw [← hXY]; ring, ?_⟩
    rw [Real.sq_sqrt (by nlinarith)]; ring


/-- Squared modulus of the Euclidean product. -/
lemma mul_swap_eq_normSq (a b : Fin n → ℂ) :
    (star a ⬝ᵥ b) * (star b ⬝ᵥ a) = ((Complex.normSq (star a ⬝ᵥ b) : ℝ) : ℂ) := by
  have : star b ⬝ᵥ a = star (star a ⬝ᵥ b) := by
    rw [← star_dotProduct_star, star_star]
  rw [this, Complex.star_def, Complex.mul_conj]

/-- **Necessity of the triangle condition** for three unit vectors. -/
lemma tri_of_vectors {a b c : Fin n → ℂ} (ha : star a ⬝ᵥ a = 1) (hb : star b ⬝ᵥ b = 1)
    (hc : star c ⬝ᵥ c = 1) :
    Tri (Complex.normSq (star a ⬝ᵥ b)) (Complex.normSq (star a ⬝ᵥ c))
      (Complex.normSq (star b ⬝ᵥ c)) := by
  set p := star a ⬝ᵥ b with hp
  set s := star a ⬝ᵥ c with hs
  set q := star b ⬝ᵥ c with hq
  have sw : ∀ x y : Fin n → ℂ, star y ⬝ᵥ x = star (star x ⬝ᵥ y) := fun x y => by
    rw [← star_dotProduct_star, star_star]
  have h := rankone_le (b - p • a) (c - s • a)
  have e1 : star (b - p • a) ⬝ᵥ (b - p • a) = 1 - star p * p := by
    simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, ha, hb, ← hp, sw a b]
    ring
  have e2 : star (c - s • a) ⬝ᵥ (c - s • a) = 1 - star s * s := by
    simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, ha, hc, ← hs, sw a c]
    ring
  have e3 : star (b - p • a) ⬝ᵥ (c - s • a) = q - star p * s := by
    simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, ha, ← hs, ← hq, sw a b, ← hp]
    ring
  rw [mul_comm (star (c - s • a) ⬝ᵥ (b - p • a)), mul_swap_eq_normSq, e1, e2, e3] at h
  have n1 : ∀ z : ℂ, star z * z = ((Complex.normSq z : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  rw [n1, n1] at h
  have h' : Complex.normSq (q - star p * s) ≤
      (1 - Complex.normSq p) * (1 - Complex.normSq s) := by
    have := sub_nonneg.1 h
    exact_mod_cast this
  have np := Complex.normSq_nonneg p
  have ns := Complex.normSq_nonneg s
  have nq := Complex.normSq_nonneg q
  rw [Tri.sq np ns nq]
  refine le_trans ?_ h'
  rw [Complex.normSq_eq_norm_sq p, Complex.normSq_eq_norm_sq s, Complex.normSq_eq_norm_sq q,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
    Complex.normSq_eq_norm_sq, ← sq_abs (‖q‖ - ‖p‖ * ‖s‖)]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  have := abs_norm_sub_norm_le q (star p * s)
  rwa [norm_mul, norm_star] at this

/-- **Extension step.** A new unit vector with prescribed overlaps with two given unit vectors. -/
lemma extend {N : ℕ} (k : Fin N) {a b : Fin N → ℂ} (ha : star a ⬝ᵥ a = 1) (hb : star b ⬝ᵥ b = 1)
    (ha0 : ∀ j, k ≤ j → a j = 0) (hb0 : ∀ j, k ≤ j → b j = 0) {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hy : 0 ≤ y) (h : Tri x y (Complex.normSq (star a ⬝ᵥ b))) :
    ∃ φ : Fin N → ℂ, star φ ⬝ᵥ φ = 1 ∧ (∀ j, k < j → φ j = 0) ∧
      Complex.normSq (star a ⬝ᵥ φ) = x ∧ Complex.normSq (star b ⬝ᵥ φ) = y := by
  have sw : ∀ x y : Fin N → ℂ, star y ⬝ᵥ x = star (star x ⬝ᵥ y) := fun x y => by
    rw [← star_dotProduct_star, star_star]
  have cs : ∀ r : ℝ, star (r : ℂ) = r := fun r => by rw [Complex.star_def, Complex.conj_ofReal]
  -- a phase turning the overlap of `a` and `b` into a nonnegative real number
  obtain ⟨w, hw, hwz⟩ : ∃ w : ℂ, star w * w = 1 ∧ w * (star a ⬝ᵥ b) = (‖star a ⬝ᵥ b‖ : ℂ) := by
    by_cases h0 : star a ⬝ᵥ b = 0
    · exact ⟨1, by simp, by simp [h0]⟩
    · have hn : (‖star a ⬝ᵥ b‖ : ℂ) ≠ 0 := by simpa using h0
      have hm : star (star a ⬝ᵥ b) * (star a ⬝ᵥ b) = (‖star a ⬝ᵥ b‖ : ℂ) * ‖star a ⬝ᵥ b‖ := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; ring
      refine ⟨star (star a ⬝ᵥ b) / ‖star a ⬝ᵥ b‖, ?_, ?_⟩
      · rw [star_div₀, star_star, cs, div_mul_div_comm, mul_comm (star a ⬝ᵥ b), hm,
          div_self (mul_ne_zero hn hn)]
      · rw [div_mul_eq_mul_div, hm, mul_div_assoc, div_self hn, mul_one]
  set Z := ‖star a ⬝ᵥ b‖ with hZ
  have hzz : Complex.normSq (star a ⬝ᵥ b) = Z ^ 2 := Complex.normSq_eq_norm_sq _
  have hZ0 : 0 ≤ Z := norm_nonneg _
  have hZ1 : Z ≤ 1 := by
    have h1 := rankone_le a b
    rw [ha, hb, mul_comm (star b ⬝ᵥ a), mul_swap_eq_normSq, hzz] at h1
    have h2 : Z ^ 2 ≤ 1 := by
      have := sub_nonneg.1 h1
      rw [one_mul] at this
      exact_mod_cast this
    nlinarith
  have hreal : 0 ≤ 1 - √x ^ 2 - √y ^ 2 - Z ^ 2 + 2 * (√x * √y * Z) := by
    unfold Tri at h
    rwa [hzz, Real.sqrt_sq hZ0, ← Real.sq_sqrt hx, ← Real.sq_sqrt hy, Real.sqrt_sq (Real.sqrt_nonneg x),
      Real.sqrt_sq (Real.sqrt_nonneg y)] at h
  obtain ⟨s, t, g, h1, h2, h3⟩ := exists_coeff (Real.sqrt_nonneg x) (Real.sqrt_le_one.2 hx1) hZ0 hZ1 hreal
  have ek : ∀ c : Fin N → ℂ, (∀ j, k ≤ j → c j = 0) → star c ⬝ᵥ Pi.single k (1 : ℂ) = 0 := fun c hc => by
    simp [hc k le_rfl]
  have ek' : ∀ c : Fin N → ℂ, (∀ j, k ≤ j → c j = 0) → star (Pi.single k (1 : ℂ) : Fin N → ℂ) ⬝ᵥ c = 0 :=
    fun c hc => by rw [sw c, ek c hc, star_zero]
  have eab : star a ⬝ᵥ (w • b) = (Z : ℂ) := by rw [dotProduct_smul, smul_eq_mul, hwz]
  have eba : star (w • b) ⬝ᵥ a = (Z : ℂ) := by rw [sw a, eab, Complex.star_def, Complex.conj_ofReal]
  have ebb : star (w • b) ⬝ᵥ (w • b) = 1 := by
    rw [star_smul, smul_dotProduct, dotProduct_smul, hb, smul_eq_mul, smul_eq_mul, mul_one, hw]
  have hwb0 : ∀ j, k ≤ j → (w • b) j = 0 := fun j hj => by simp [hb0 j hj]
  have ekk : star (Pi.single k (1 : ℂ) : Fin N → ℂ) ⬝ᵥ Pi.single k (1 : ℂ) = 1 := by simp
  set φ : Fin N → ℂ := (s : ℂ) • a + (t : ℂ) • (w • b) + (g : ℂ) • Pi.single k 1 with hφ
  have p1 : star a ⬝ᵥ φ = (√x : ℂ) := by
    rw [hφ, dotProduct_add, dotProduct_add, dotProduct_smul (s : ℂ), dotProduct_smul (t : ℂ),
      dotProduct_smul (g : ℂ), ha, eab,
      ek a ha0, ← h1]
    simp
  have p2 : star (w • b) ⬝ᵥ φ = (√y : ℂ) := by
    rw [hφ, dotProduct_add, dotProduct_add, dotProduct_smul (s : ℂ), dotProduct_smul (t : ℂ),
      dotProduct_smul (g : ℂ), eba, ebb,
      ek _ hwb0, ← h2]
    simp
  have p3 : star (Pi.single k (1 : ℂ) : Fin N → ℂ) ⬝ᵥ φ = (g : ℂ) := by
    rw [hφ, dotProduct_add, dotProduct_add, dotProduct_smul (s : ℂ), dotProduct_smul (t : ℂ),
      dotProduct_smul (g : ℂ),
      ek' a ha0, ek' _ hwb0, ekk]
    simp
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · have : star φ ⬝ᵥ φ = (s : ℂ) * (star a ⬝ᵥ φ) + (t : ℂ) * (star (w • b) ⬝ᵥ φ)
        + (g : ℂ) * (star (Pi.single k (1 : ℂ) : Fin N → ℂ) ⬝ᵥ φ) := by
      conv_lhs => rw [hφ]
      simp only [star_add, star_smul (_ : ℂ) a, star_smul (t : ℂ), star_smul (g : ℂ), cs, add_dotProduct,
        smul_dotProduct, smul_eq_mul]
      rw [← hφ]
    rw [this, p1, p2, p3]
    have : s * √x + t * √y + g * g = 1 := by rw [← h1, ← h2, ← h3]; ring
    exact_mod_cast this
  · intro j hj
    have hjk : j ≠ k := hj.ne'
    simp [hφ, ha0 j hj.le, hb0 j hj.le, hjk]
  · rw [p1, Complex.normSq_ofReal, Real.mul_self_sqrt hx]
  · have e : star (w • b) ⬝ᵥ φ = star w * (star b ⬝ᵥ φ) := by
      rw [star_smul, smul_dotProduct, smul_eq_mul]
    have hnw : Complex.normSq (star w) = 1 := by
      have : ((Complex.normSq w : ℝ) : ℂ) = 1 := by rw [← hw, Complex.star_def, mul_comm, Complex.mul_conj]
      rw [Complex.star_def, Complex.normSq_conj]; exact_mod_cast this
    have := congrArg Complex.normSq p2
    rw [e, Complex.normSq_mul, hnw, one_mul, Complex.normSq_ofReal, Real.mul_self_sqrt hy] at this
    exact this


/-- Partial 2-trees (treewidth at most two), by an elimination order: in some supergraph `H`, every
vertex has at most two earlier neighbours, and if there are two they are adjacent. -/
def PartialTwoTree [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (H : SimpleGraph V) (e : V ≃ Fin (Fintype.card V)), G ≤ H ∧ ∀ v, ∃ a b : V,
    (∀ w, H.Adj w v → e w < e v → w = a ∨ w = b) ∧
    (H.Adj a v → H.Adj b v → e a < e v → e b < e v → a ≠ b → H.Adj a b)

/-- Edge weightings with values in `[0,1]` that satisfy the triangle condition on every triangle. -/
def TriRegion (H : SimpleGraph V) : Set (H.edgeSet → ℝ) :=
  {r | (∀ e, 0 ≤ r e ∧ r e ≤ 1) ∧ ∀ (u v w : V) (h₁ : H.Adj u v) (h₂ : H.Adj u w) (h₃ : H.Adj v w),
    Tri (r (edge h₁)) (r (edge h₂)) (r (edge h₃))}

lemma triRegion_convex (H : SimpleGraph V) : Convex ℝ (TriRegion H) := by
  intro x hx y hy α β hα hβ hαβ
  refine ⟨fun e => ?_, fun u v w h₁ h₂ h₃ => ?_⟩
  · have h1 := hx.1 e
    have h2 := hy.1 e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor <;> nlinarith
  · exact tri_convex (hx.1 _) (hx.1 _) (hx.1 _) (hy.1 _) (hy.1 _) (hy.1 _)
      (hx.2 u v w h₁ h₂ h₃) (hy.2 u v w h₁ h₂ h₃) hα hβ hαβ

lemma edge_symm {G : SimpleGraph V} {u v : V} (h : G.Adj u v) : edge h.symm = edge h :=
  Subtype.ext Sym2.eq_swap

lemma normSq_swap (a b : Fin n → ℂ) :
    Complex.normSq (star b ⬝ᵥ a) = Complex.normSq (star a ⬝ᵥ b) := by
  have := mul_swap_eq_normSq a b
  rw [mul_comm, mul_swap_eq_normSq] at this
  exact_mod_cast this

/-- A pure realisation, in terms of unit vectors. -/
lemma mem_Qpure_iff {G : SimpleGraph V} {r : G.edgeSet → ℝ} :
    r ∈ Qpure G ↔ ∃ (n : ℕ) (ψ : V → Fin n → ℂ), (∀ v, star (ψ v) ⬝ᵥ ψ v = 1) ∧
      ∀ (u v : V) (h : G.Adj u v), r (edge h) = Complex.normSq (star (ψ u) ⬝ᵥ ψ v) := by
  constructor
  · rintro ⟨n, ρ, hρ, hr⟩
    choose ψ h1 h2 using hρ
    refine ⟨n, ψ, h1, fun u v h => ?_⟩
    have := hr u v h
    rw [h2, h2, trace_proj_mul, mul_swap_eq_normSq] at this
    exact_mod_cast this
  · rintro ⟨n, ψ, h1, hr⟩
    refine ⟨n, fun v => proj (ψ v), fun v => ⟨_, h1 v, rfl⟩, fun u v h => ?_⟩
    rw [hr u v h, trace_proj_mul, mul_swap_eq_normSq]

lemma Qpure_subset_triRegion (H : SimpleGraph V) : Qpure H ⊆ TriRegion H := by
  intro r hr
  obtain ⟨n, ψ, h1, hr⟩ := mem_Qpure_iff.1 hr
  refine ⟨?_, fun u v w h₁ h₂ h₃ => ?_⟩
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : H.Adj u v := he
      change 0 ≤ r (edge huv) ∧ r (edge huv) ≤ 1
      rw [hr]
      refine ⟨Complex.normSq_nonneg _, ?_⟩
      have h := rankone_le (ψ u) (ψ v)
      rw [h1, h1, mul_comm (star (ψ v) ⬝ᵥ ψ u), mul_swap_eq_normSq, one_mul] at h
      exact_mod_cast sub_nonneg.1 h
  · rw [hr, hr, hr]
    exact tri_of_vectors (h1 u) (h1 v) (h1 w)

/-- Along an elimination order every point of the triangle region is realised by unit vectors. -/
lemma triRegion_subset_Qpure [Fintype V] {H : SimpleGraph V} {e : V ≃ Fin (Fintype.card V)}
    (he : ∀ v, ∃ a b : V, (∀ w, H.Adj w v → e w < e v → w = a ∨ w = b) ∧
      (H.Adj a v → H.Adj b v → e a < e v → e b < e v → a ≠ b → H.Adj a b)) :
    TriRegion H ⊆ Qpure H := by
  classical
  rintro r ⟨hr1, hr2⟩
  have main : ∀ k : ℕ, k ≤ Fintype.card V → ∃ ψ : V → Fin (Fintype.card V) → ℂ,
      (∀ v, (e v).val < k → star (ψ v) ⬝ᵥ ψ v = 1 ∧ ∀ j, e v < j → ψ v j = 0) ∧
      ∀ (u v : V) (h : H.Adj u v), (e u).val < k → (e v).val < k →
        Complex.normSq (star (ψ u) ⬝ᵥ ψ v) = r (edge h) := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨fun _ => 0, fun v h => absurd h (Nat.not_lt_zero _),
        fun u v _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨ψ, hψ, hov⟩ := ih (Nat.le_of_succ_le hk)
      let i : Fin (Fintype.card V) := ⟨k, hk⟩
      let v₀ : V := e.symm i
      have ev : e v₀ = i := e.apply_symm_apply i
      have hlt : ∀ u, e u < e v₀ ↔ (e u).val < k := fun u => by rw [ev]; rfl
      have hzero : ∀ u, (e u).val < k → ∀ j, i ≤ j → ψ u j = 0 := fun u hu j hj =>
        (hψ u hu).2 j (lt_of_lt_of_le (show e u < i from hu) hj)
      obtain ⟨φ, hφ1, hφ0, hφ⟩ : ∃ φ : Fin (Fintype.card V) → ℂ, star φ ⬝ᵥ φ = 1 ∧
          (∀ j, i < j → φ j = 0) ∧ ∀ (u : V) (h : H.Adj u v₀), (e u).val < k →
            Complex.normSq (star (ψ u) ⬝ᵥ φ) = r (edge h) := by
        obtain ⟨a, b, hab, hadj⟩ := he v₀
        -- extension over a single earlier neighbour
        have one : ∀ c (hc : H.Adj c v₀), (e c).val < k →
            (∀ w, H.Adj w v₀ → (e w).val < k → w = c) → ∃ φ : Fin (Fintype.card V) → ℂ,
            star φ ⬝ᵥ φ = 1 ∧ (∀ j, i < j → φ j = 0) ∧ ∀ (u : V) (h : H.Adj u v₀), (e u).val < k →
              Complex.normSq (star (ψ u) ⬝ᵥ φ) = r (edge h) := by
          intro c hc hck huniq
          have hx := hr1 (edge hc)
          have ht : Tri (r (edge hc)) (r (edge hc)) (Complex.normSq (star (ψ c) ⬝ᵥ ψ c)) := by
            rw [(hψ c hck).1]
            unfold Tri
            rw [map_one, Real.sqrt_one, mul_one, Real.mul_self_sqrt hx.1]; linarith
          obtain ⟨φ, p1, p2, p3, -⟩ := extend i (hψ c hck).1 (hψ c hck).1 (hzero c hck) (hzero c hck)
            hx.1 hx.2 hx.1 ht
          refine ⟨φ, p1, p2, fun u h hu => ?_⟩
          obtain rfl := huniq u h hu
          exact p3
        by_cases hA : H.Adj a v₀ ∧ (e a).val < k
        · by_cases hB : (H.Adj b v₀ ∧ (e b).val < k) ∧ a ≠ b
          · obtain ⟨⟨hB1, hB2⟩, hne⟩ := hB
            have hAB := hadj hA.1 hB1 ((hlt a).2 hA.2) ((hlt b).2 hB2) hne
            have hx := hr1 (edge hA.1)
            have hy := hr1 (edge hB1)
            have ht := (hr2 a b v₀ hAB hA.1 hB1).rot
            rw [← hov a b hAB hA.2 hB2] at ht
            obtain ⟨φ, p1, p2, p3, p4⟩ := extend i (hψ a hA.2).1 (hψ b hB2).1 (hzero a hA.2)
              (hzero b hB2) hx.1 hx.2 hy.1 ht
            refine ⟨φ, p1, p2, fun u h hu => ?_⟩
            rcases hab u h ((hlt u).2 hu) with rfl | rfl
            · exact p3
            · exact p4
          · refine one a hA.1 hA.2 fun w hw hwk => ?_
            rcases hab w hw ((hlt w).2 hwk) with h | h
            · exact h
            · subst h
              by_contra hne
              exact hB ⟨⟨hw, hwk⟩, fun h => hne h.symm⟩
        · by_cases hB : H.Adj b v₀ ∧ (e b).val < k
          · refine one b hB.1 hB.2 fun w hw hwk => ?_
            rcases hab w hw ((hlt w).2 hwk) with h | h
            · subst h; exact absurd ⟨hw, hwk⟩ hA
            · exact h
          · refine ⟨Pi.single i 1, by simp, fun j hj => by simp [hj.ne'], fun u h hu => ?_⟩
            rcases hab u h ((hlt u).2 hu) with rfl | rfl
            · exact absurd ⟨h, hu⟩ hA
            · exact absurd ⟨h, hu⟩ hB
      have hcase : ∀ u, (e u).val < k + 1 → u = v₀ ∨ (u ≠ v₀ ∧ (e u).val < k) := fun u hu => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hu with h | h
        · refine .inr ⟨fun h' => ?_, h⟩
          rw [h', ev] at h; exact lt_irrefl _ h
        · refine .inl (e.injective ?_)
          rw [ev]; exact Fin.ext h
      refine ⟨Function.update ψ v₀ φ, fun v hv => ?_, fun u v h hu hv => ?_⟩
      · rcases hcase v hv with rfl | ⟨hne, hv'⟩
        · rw [Function.update_self]; exact ⟨hφ1, by rw [ev]; exact hφ0⟩
        · rw [Function.update_of_ne hne]; exact hψ v hv'
      · rcases hcase u hu with hu' | ⟨hune, hu'⟩
        · rcases hcase v hv with hv' | ⟨hvne, hv'⟩
          · exact absurd (hu'.trans hv'.symm) h.ne
          · subst hu'
            rw [Function.update_self, Function.update_of_ne hvne, normSq_swap, hφ v h.symm hv', edge_symm]
        · rcases hcase v hv with hv' | ⟨hvne, hv'⟩
          · subst hv'
            rw [Function.update_self, Function.update_of_ne hune, hφ u h hu']
          · rw [Function.update_of_ne hune, Function.update_of_ne hvne]
            exact hov u v h hu' hv'
  obtain ⟨ψ, h1, h2⟩ := main _ le_rfl
  exact mem_Qpure_iff.2 ⟨_, ψ, fun v => (h1 v (e v).2).1, fun u v h => (h2 u v h (e u).2 (e v).2).symm⟩

/-- Every state is a convex combination of pure states. -/
lemma state_mem_hull {ρ : Mat n} (h : IsState ρ) : ρ ∈ convexHull ℝ {σ : Mat n | IsPure σ} := by
  classical
  obtain ⟨X, rfl⟩ := exists_gram h.1
  let w : Fin n → ℝ := fun k => (star (X.col k) ⬝ᵥ X.col k).re
  have hw : ∀ k, ((w k : ℝ) : ℂ) = star (X.col k) ⬝ᵥ X.col k := fun k => by
    have := (Complex.le_def.1 (dotProduct_star_self_nonneg (X.col k))).2
    exact Complex.ext (by simp [w]) (by simpa using this)
  have hw0 : ∀ k, 0 ≤ w k := fun k => (Complex.le_def.1 (dotProduct_star_self_nonneg (X.col k))).1
  have hw1 : ∑ k, w k = 1 := by
    have := h.2
    rw [gram_trace] at this
    apply Complex.ofReal_injective
    push_cast
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => hw k
  let ψ : Fin n → Fin n → ℂ := fun k =>
    if w k = 0 then Pi.single k 1 else ((√(w k))⁻¹ : ℂ) • X.col k
  have hψ : ∀ k, star (ψ k) ⬝ᵥ ψ k = 1 := fun k => by
    by_cases h0 : w k = 0
    · simp [ψ, h0]
    · have hs : (√(w k) : ℂ) * √(w k) = w k := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw0 k)]
      have hne : (w k : ℂ) ≠ 0 := by exact_mod_cast h0
      simp only [ψ, h0, if_false]
      rw [star_smul, smul_dotProduct, dotProduct_smul, ← hw, smul_eq_mul, smul_eq_mul, star_inv₀,
        Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← mul_inv, hs, inv_mul_cancel₀ hne]
  have hsum : X * Xᴴ = ∑ k, w k • proj (ψ k) := by
    have : ∀ k, w k • proj (ψ k) = proj (X.col k) := fun k => by
      by_cases h0 : w k = 0
      · have : X.col k = 0 := by
          rw [← dotProduct_star_self_eq_zero, ← hw, h0, Complex.ofReal_zero]
        rw [h0, this]; simp [proj]
      · have hs : (√(w k) : ℂ) * √(w k) = w k := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw0 k)]
        have hne : (w k : ℂ) ≠ 0 := by exact_mod_cast h0
        ext i j
        simp only [ψ, h0, if_false, proj, Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, star_smul,
          Pi.star_apply, smul_eq_mul, Complex.real_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
        rw [show (w k : ℂ) * (((√(w k) : ℂ))⁻¹ * X.col k i * (((√(w k) : ℂ))⁻¹ * (starRingEnd ℂ) (X.col k j)))
          = (w k : ℂ) * ((√(w k) : ℂ) * √(w k))⁻¹ * (X.col k i * (starRingEnd ℂ) (X.col k j)) by
            rw [mul_inv]; ring, hs, mul_inv_cancel₀ hne, one_mul]
    rw [Finset.sum_congr rfl fun k _ => this k]
    ext i j
    simp [Matrix.mul_apply, Matrix.sum_apply, proj, vecMulVec_apply]
  rw [hsum]
  exact (convex_convexHull ℝ _).sum_mem (fun k _ => hw0 k) hw1
    fun k _ => subset_convexHull ℝ _ ⟨ψ k, hψ k, rfl⟩

/-- `Q(G)` lies in the convex hull of `Q(G)|pure`, for every graph. -/
lemma Q_subset_hull [Fintype V] (G : SimpleGraph V) : Q G ⊆ convexHull ℝ (Qpure G) := by
  rintro r ⟨n, ρ, hρ, hr⟩
  let b : (Mat n) →ₗ[ℝ] (Mat n) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun A B => ((A * B).trace).re) (by intros; simp [add_mul]) (by intros; simp)
      (by intros; simp [mul_add]) (by intros; simp)
  have hb : ∀ x y, b x y = b y x := fun x y => by
    change ((x * y).trace).re = ((y * x).trace).re
    rw [Matrix.trace_mul_comm]
  have hw : ∀ (σ : V → Mat n) (s : G.edgeSet → ℝ), Realises G σ s → s = weight G b hb σ := by
    intro σ s hs
    funext e
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := he
      change s (edge huv) = ((σ u * σ v).trace).re
      rw [← hs u v huv, Complex.ofReal_re]
  rw [hw ρ r hr]
  refine multiaffine (A := {σ : Mat n | IsPure σ}) (convex_convexHull ℝ _) ?_ ρ
    fun v => state_mem_hull (hρ v)
  intro σ hσ
  refine subset_convexHull ℝ _ ⟨n, σ, hσ, fun u v h => ?_⟩
  have h0 := Complex.le_def.1 (trace_mul_nonneg' (IsPure.isState (hσ u)).1 (IsPure.isState (hσ v)).1)
  exact Complex.ext (by rfl) (by simpa using h0.2)

/-- **Theorem 2, positive direction.** For partial 2-trees all the convexity statements hold. -/
theorem convex_of_partialTwoTree [Fintype V] {G : SimpleGraph V} (hG : PartialTwoTree G) :
    Convex ℝ (Qpure G) ∧ Q G = Qpure G ∧ Convex ℝ (Q G) ∧ C G ⊆ Q G := by
  obtain ⟨H, e, hGH, he⟩ := hG
  have hQ : Qpure H = TriRegion H :=
    (Qpure_subset_triRegion H).antisymm (triRegion_subset_Qpure he)
  have hconv : Convex ℝ (Qpure H) := hQ ▸ triRegion_convex H
  let R : (H.edgeSet → ℝ) →ₗ[ℝ] (G.edgeSet → ℝ) :=
    LinearMap.funLeft ℝ ℝ fun e => ⟨e.1, SimpleGraph.edgeSet_mono hGH e.2⟩
  have hR : Qpure G = R '' Qpure H := by
    ext r
    constructor
    · intro hr
      obtain ⟨n, ψ, h1, hr⟩ := mem_Qpure_iff.1 hr
      let s : H.edgeSet → ℝ := fun e => Sym2.lift ⟨fun u v => Complex.normSq (star (ψ u) ⬝ᵥ ψ v),
        fun u v => normSq_swap (ψ v) (ψ u)⟩ e.1
      refine ⟨s, mem_Qpure_iff.2 ⟨n, ψ, h1, fun u v h => rfl⟩, ?_⟩
      funext e
      obtain ⟨e, he⟩ := e
      induction e using Sym2.ind with
      | _ u v => exact (hr u v he).symm
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨n, ψ, h1, hs⟩ := mem_Qpure_iff.1 hs
      exact mem_Qpure_iff.2 ⟨n, ψ, h1, fun u v h => hs u v (hGH h)⟩
  have h1 : Convex ℝ (Qpure G) := hR ▸ hconv.linear_image R
  have h2 : Q G = Qpure G :=
    ((Q_subset_hull G).trans_eq h1.convexHull_eq).antisymm (Qpure_subset_Q G)
  exact ⟨h1, h2, h2 ▸ h1, h2 ▸ convexHull_min (fun r hr => deterministic_mem_Qpure hr) h1⟩


/-! ## Graphs without a `K₄` minor are partial 2-trees -/

lemma HasK4Minor.mono {G G' : SimpleGraph V} (h : G' ≤ G) (hG : HasK4Minor G') : HasK4Minor G := by
  obtain ⟨f, h1, h2⟩ := hG
  refine ⟨f, fun i => (h1 i).mono (SimpleGraph.comap_monotone _ h), fun i j hij => ?_⟩
  obtain ⟨u, v, hu, hv, huv⟩ := h2 i j hij
  exact ⟨u, v, hu, hv, h huv⟩

/-- An interval of a path induces a connected graph. -/
lemma interval_connected {G : SimpleGraph V} {f : ℕ → V} {p q : ℕ} (hpq : p ≤ q)
    (h : ∀ t, p ≤ t → t < q → G.Adj (f t) (f (t + 1))) {S : Set V}
    (hS : ∀ v, v ∈ S ↔ ∃ t, p ≤ t ∧ t ≤ q ∧ f t = v) : (G.induce S).Connected := by
  have hp : f p ∈ S := (hS _).2 ⟨p, le_rfl, hpq, rfl⟩
  have main : ∀ d, (hd : p + d ≤ q) →
      (G.induce S).Reachable ⟨f p, hp⟩ ⟨f (p + d), (hS _).2 ⟨p + d, by omega, hd, rfl⟩⟩ := by
    intro d
    induction d with
    | zero => exact fun _ => SimpleGraph.Reachable.refl _
    | succ d ih =>
      intro hd
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      exact h (p + d) (by omega) (by omega)
  have hr : ∀ x : S, (G.induce S).Reachable ⟨f p, hp⟩ x := by
    rintro ⟨x, hx⟩
    obtain ⟨t, h1, h2, rfl⟩ := (hS x).1 hx
    have := main (t - p) (by omega)
    have e : p + (t - p) = t := by omega
    simpa only [e] using this
  exact { preconnected := fun x y => (hr x).symm.trans (hr y), nonempty := ⟨⟨f p, hp⟩⟩ }

/-- A path with `k` edges, as a function on `0, …, k`. -/
def IsP (G : SimpleGraph V) (k : ℕ) (f : ℕ → V) : Prop :=
  (∀ i ≤ k, ∀ j ≤ k, f i = f j → i = j) ∧ ∀ t < k, G.Adj (f t) (f (t + 1))

/-- If every non-isolated vertex has at least three neighbours and there is an edge, then there is
a `K₄` minor. -/
lemma minor_of_three [Fintype V] {G : SimpleGraph V} {x₀ y₀ : V} (h₀ : G.Adj x₀ y₀)
    (hD : ∀ v w, G.Adj v w → ¬ ∃ a b, ∀ w, G.Adj v w → w = a ∨ w = b) : HasK4Minor G := by
  classical
  -- a longest path
  have bound : ∀ k, (∃ f, IsP G k f) → k ≤ Fintype.card V := by
    rintro k ⟨f, hf, -⟩
    have := Finset.card_le_card_of_injOn (s := Finset.range (k + 1)) (t := (univ : Finset V)) f
      (fun _ _ => mem_univ _) (fun i hi j hj hij => hf i (by simpa [Nat.lt_succ_iff] using hi) j
        (by simpa [Nat.lt_succ_iff] using hj) hij)
    rw [Finset.card_range, Finset.card_univ] at this
    omega
  have h1 : ∃ f, IsP G 1 f := by
    refine ⟨fun t => if t = 0 then x₀ else y₀, ?_, ?_⟩
    · intro i hi j hj hij
      by_contra hne
      have hc : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h₀.ne (by simpa using hij)
      · exact h₀.ne (by simpa using hij.symm)
    · intro t ht
      obtain rfl : t = 0 := by omega
      simpa using h₀
  obtain ⟨k, hk1, hkP, hkmax⟩ : ∃ k, 1 ≤ k ∧ (∃ f, IsP G k f) ∧ ∀ k', (∃ f, IsP G k' f) → k' ≤ k := by
    refine ⟨Nat.findGreatest (fun k => ∃ f, IsP G k f) (Fintype.card V), ?_, ?_, ?_⟩
    · exact Nat.le_findGreatest (bound 1 h1) h1
    · exact Nat.findGreatest_spec (P := fun k => ∃ f, IsP G k f) (bound 1 h1) h1
    · exact fun k' hk' => Nat.le_findGreatest (bound k' hk') hk'
  -- neighbours of the first vertex of a longest path lie on it
  have nbr : ∀ f, IsP G k f → ∀ w, G.Adj (f 0) w → ∃ t, 1 ≤ t ∧ t ≤ k ∧ w = f t := by
    intro f hf w hw
    by_contra hcon
    push Not at hcon
    have : ∃ g, IsP G (k + 1) g := by
      refine ⟨fun t => if t = 0 then w else f (t - 1), ?_, ?_⟩
      · have hw' : ∀ t ≤ k, w ≠ f t := fun t ht => by
          rcases Nat.eq_zero_or_pos t with rfl | h
          · exact hw.ne'
          · exact hcon t h ht
        intro i hi j hj hij
        by_cases h1 : i = 0 <;> by_cases h2 : j = 0
        · omega
        · simp only [h1, h2, if_true, if_false] at hij
          exact absurd hij (hw' _ (by omega))
        · simp only [h1, h2, if_true, if_false] at hij
          exact absurd hij.symm (hw' _ (by omega))
        · simp only [h1, h2, if_false] at hij
          have := hf.1 _ (by omega) _ (by omega) hij
          omega
      · intro t ht
        rcases Nat.eq_zero_or_pos t with rfl | h
        · simpa using hw.symm
        · have := hf.2 (t - 1) (by omega)
          have e : t - 1 + 1 = t := by omega
          rw [e] at this
          simpa [h.ne', Nat.succ_ne_zero] using this
    have := hkmax _ this
    omega
  -- a longest path whose first vertex has a second neighbour as early as possible
  have hex : ∃ i, ∃ f, IsP G k f ∧ 2 ≤ i ∧ i ≤ k ∧ G.Adj (f 0) (f i) := by
    obtain ⟨f, hf⟩ := hkP
    have := hD (f 0) (f 1) (hf.2 0 (by omega))
    push Not at this
    obtain ⟨w, hw, hw1, -⟩ := this (f 1) (f 1)
    obtain ⟨t, ht1, htk, rfl⟩ := nbr f hf w hw
    refine ⟨t, f, hf, ?_, htk, hw⟩
    rcases Nat.lt_or_ge t 2 with h | h
    · obtain rfl : t = 1 := by omega
      exact absurd rfl hw1
    · exact h
  obtain ⟨f, hf, hi2, hik, hadj⟩ := Nat.find_spec hex
  have hmin : ∀ j, j < Nat.find hex → ¬ ∃ f, IsP G k f ∧ 2 ≤ j ∧ j ≤ k ∧ G.Adj (f 0) (f j) :=
    fun j hj => Nat.find_min hex hj
  generalize Nat.find hex = i at hi2 hik hadj hmin
  -- a third neighbour `f j` with `i < j`
  obtain ⟨j, hij, hjk, hj⟩ : ∃ j, i < j ∧ j ≤ k ∧ G.Adj (f 0) (f j) := by
    have := hD (f 0) (f i) hadj
    push Not at this
    obtain ⟨w, hw, hw1, hw2⟩ := this (f 1) (f i)
    obtain ⟨t, ht1, htk, rfl⟩ := nbr f hf w hw
    have t1 : t ≠ 1 := fun h => hw1 (by rw [h])
    have t2 : t ≠ i := fun h => hw2 (by rw [h])
    refine ⟨t, ?_, htk, hw⟩
    by_contra hlt
    exact hmin t (by omega) ⟨f, hf, by omega, htk, hw⟩
  -- the rotated path, and a third neighbour `f l` of `f (i-1)` with `i < l`
  obtain ⟨l, hil, hlk, hl⟩ : ∃ l, i < l ∧ l ≤ k ∧ G.Adj (f (i - 1)) (f l) := by
    let g : ℕ → V := fun t => if t < i then f (i - 1 - t) else f t
    have hg : IsP G k g := by
      refine ⟨fun a ha b hb hab => ?_, fun t ht => ?_⟩
      · by_cases h1 : a < i <;> by_cases h2 : b < i <;> simp only [g, h1, h2, if_true, if_false] at hab
        · have := hf.1 _ (by omega) _ (by omega) hab; omega
        · have := hf.1 _ (by omega) _ (by omega) hab; omega
        · have := hf.1 _ (by omega) _ (by omega) hab; omega
        · exact hf.1 _ ha _ hb hab
      · by_cases h1 : t + 1 < i
        · have h2 : t < i := by omega
          simp only [g, h1, h2, if_true]
          have := hf.2 (i - 1 - (t + 1)) (by omega)
          have e : i - 1 - (t + 1) + 1 = i - 1 - t := by omega
          rw [e] at this
          exact this.symm
        · by_cases h2 : t < i
          · have e1 : i - 1 - t = 0 := by omega
            have e2 : t + 1 = i := by omega
            simp only [g, h1, h2, if_true, if_false, e1]
            rw [e2]; exact hadj
          · simp only [g, h1, h2, if_false]
            exact hf.2 t ht
    have g0 : g 0 = f (i - 1) := by simp [g, show 0 < i by omega]
    have hnb : G.Adj (f (i - 1)) (f i) := by
      have := hf.2 (i - 1) (by omega)
      rwa [show i - 1 + 1 = i by omega] at this
    have := hD (f (i - 1)) (f i) hnb
    push Not at this
    obtain ⟨w, hw, hw1, hw2⟩ := this (f (i - 2)) (f i)
    obtain ⟨t, ht1, htk, rfl⟩ := nbr g hg w (by rw [g0]; exact hw)
    by_cases hti : t < i
    · exfalso
      have gt : g t = f (i - 1 - t) := by simp only [g, hti, if_true]
      have t1 : t ≠ 1 := fun h => hw1 (by rw [gt, h, show i - 1 - 1 = i - 2 by omega])
      exact hmin t hti ⟨g, hg, by omega, htk, by rw [g0]; exact hw⟩
    · have gt : g t = f t := by simp only [g, hti, if_false]
      rw [gt] at hw hw2
      have t2 : t ≠ i := fun h => hw2 (by rw [h])
      exact ⟨t, by omega, htk, hw⟩
  -- the four branch sets
  let cls : ℕ → Fin 4 := fun t => if t + 1 < i then 0 else if t < i then 1 else if t = i then 2 else 3
  let lab : V → Option (Fin 4) := fun v => if h : ∃ t, t ≤ k ∧ f t = v then some (cls h.choose) else none
  have lab_f : ∀ t ≤ k, lab (f t) = some (cls t) := fun t ht => by
    have h : ∃ s, s ≤ k ∧ f s = f t := ⟨t, ht, rfl⟩
    have := hf.1 _ h.choose_spec.1 _ ht h.choose_spec.2
    simp only [lab, dite_eq_left h, this]
  have lab_iff : ∀ v c, lab v = some c ↔ ∃ t, t ≤ k ∧ f t = v ∧ cls t = c := fun v c => by
    constructor
    · intro h
      by_cases hv : ∃ t, t ≤ k ∧ f t = v
      · obtain ⟨t, ht, rfl⟩ := hv
        rw [lab_f t ht] at h
        exact ⟨t, ht, rfl, Option.some.inj h⟩
      · simp only [lab, dite_eq_right hv] at h
        exact absurd h (by simp)
    · rintro ⟨t, ht, rfl, rfl⟩
      exact lab_f t ht
  have c0 : ∀ t, cls t = 0 ↔ t + 1 < i := fun t => by
    simp only [cls]; split_ifs with h1 h2 h3 <;> simp [h1]
  have c1 : ∀ t, cls t = 1 ↔ t + 1 = i := fun t => by
    simp only [cls]; split_ifs with h1 h2 h3 <;> simp <;> omega
  have c2 : ∀ t, cls t = 2 ↔ t = i := fun t => by
    simp only [cls]; split_ifs with h1 h2 h3 <;> simp <;> omega
  have c3 : ∀ t, cls t = 3 ↔ i < t := fun t => by
    simp only [cls]; split_ifs with h1 h2 h3 <;> simp <;> omega
  have conn : ∀ c p q, p ≤ q → q ≤ k → (∀ t, t ≤ k → (cls t = c ↔ p ≤ t ∧ t ≤ q)) →
      (G.induce {v | lab v = some c}).Connected := fun c p q hpq hqk h =>
    interval_connected hpq (fun t _ ht => hf.2 t (by omega)) fun v => by
      rw [Set.mem_setOf_eq, lab_iff]
      constructor
      · rintro ⟨t, ht, rfl, hc⟩
        exact ⟨t, ((h t ht).1 hc).1, ((h t ht).1 hc).2, rfl⟩
      · rintro ⟨t, h1, h2, rfl⟩
        exact ⟨t, by omega, rfl, (h t (by omega)).2 ⟨h1, h2⟩⟩
  refine ⟨lab, fun c => ?_, ?_⟩
  · have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> simp
    rcases hc with rfl | rfl | rfl | rfl
    · exact conn 0 0 (i - 2) (by omega) (by omega) fun t _ => by rw [c0]; omega
    · exact conn 1 (i - 1) (i - 1) le_rfl (by omega) fun t _ => by rw [c1]; omega
    · exact conn 2 i i le_rfl (by omega) fun t _ => by rw [c2]; omega
    · exact conn 3 (i + 1) k (by omega) le_rfl fun t _ => by rw [c3]; omega
  · have key : ∀ a b, a < b → ∃ u v, lab u = some a ∧ lab v = some b ∧ G.Adj u v := by
      have mk : ∀ s t, s ≤ k → t ≤ k → G.Adj (f s) (f t) → ∀ a b, cls s = a → cls t = b →
          ∃ u v, lab u = some a ∧ lab v = some b ∧ G.Adj u v := by
        rintro s t hs ht h a b rfl rfl
        exact ⟨f s, f t, lab_f s hs, lab_f t ht, h⟩
      have s1 : G.Adj (f (i - 2)) (f (i - 1)) := by
        have := hf.2 (i - 2) (by omega)
        rwa [show i - 2 + 1 = i - 1 by omega] at this
      have s2 : G.Adj (f (i - 1)) (f i) := by
        have := hf.2 (i - 1) (by omega)
        rwa [show i - 1 + 1 = i by omega] at this
      have m01 := mk (i - 2) (i - 1) (by omega) (by omega) s1 0 1 ((c0 _).2 (by omega)) ((c1 _).2 (by omega))
      have m02 := mk 0 i (by omega) hik hadj 0 2 ((c0 _).2 (by omega)) ((c2 _).2 rfl)
      have m03 := mk 0 j (by omega) hjk hj 0 3 ((c0 _).2 (by omega)) ((c3 _).2 hij)
      have m12 := mk (i - 1) i (by omega) hik s2 1 2 ((c1 _).2 (by omega)) ((c2 _).2 rfl)
      have m13 := mk (i - 1) l (by omega) hlk hl 1 3 ((c1 _).2 (by omega)) ((c3 _).2 hil)
      have m23 := mk i (i + 1) hik (by omega) (hf.2 i (by omega)) 2 3 ((c2 _).2 rfl) ((c3 _).2 (by omega))
      intro a b hab
      have : (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨
          (a = 2 ∧ b = 3) := by
        revert a b; decide
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        assumption
    intro a b hab
    rcases lt_or_gt_of_ne hab with h | h
    · exact key a b h
    · obtain ⟨u, v, hu, hv, huv⟩ := key b a h
      exact ⟨v, u, hv, hu, huv.symm⟩

/-- Replacing a vertex `v` by an edge between two of its neighbours creates no new `K₄` minor. -/
lemma minor_lift {G G' : SimpleGraph V} {v a b : V} (ha : G.Adj v a) (hb : G.Adj v b)
    (h : ∀ x y, G'.Adj x y → x ≠ v ∧ y ≠ v ∧ (G.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)))
    (hG' : HasK4Minor G') : HasK4Minor G := by
  classical
  obtain ⟨f, h1, h2⟩ := hG'
  have hv : f v = none := by
    by_contra hne
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨j, hj⟩ : ∃ j : Fin 4, i ≠ j := (by decide : ∀ i : Fin 4, ∃ j, i ≠ j) i
    obtain ⟨u, w, hu, -, huw⟩ := h2 i j hj
    have huv := (h _ _ huw).1
    obtain ⟨p⟩ := (h1 i).preconnected ⟨v, hi⟩ ⟨u, hu⟩
    cases p with
    | nil => exact huv rfl
    | cons hadj _ => exact (h _ _ hadj).1 rfl
  let f' : V → Option (Fin 4) := Function.update f v (f a)
  have f'v : f' v = f a := Function.update_self _ _ _
  have f'x : ∀ x, x ≠ v → f' x = f x := fun x hx => Function.update_of_ne hx _ _
  have hsub : ∀ i x, f x = some i → f' x = some i := fun i x hx => by
    rw [f'x x (fun h => by rw [h, hv] at hx; exact absurd hx (by simp))]; exact hx
  refine ⟨f', fun i => ?_, fun i j hij => ?_⟩
  · obtain ⟨⟨z, hz⟩⟩ := (h1 i).nonempty
    have step : ∀ x y : {x | f x = some i}, (G'.induce _).Walk x y →
        (G.induce {x | f' x = some i}).Reachable ⟨x, hsub i _ x.2⟩ ⟨y, hsub i _ y.2⟩ := by
      intro x y p
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy _ ih =>
        refine SimpleGraph.Reachable.trans ?_ ih
        have hxy' : G.Adj x.1 y.1 ∨ (x.1 = a ∧ y.1 = b) ∨ (x.1 = b ∧ y.1 = a) := (h _ _ hxy).2.2
        rcases hxy' with h' | ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact SimpleGraph.Adj.reachable h'
        · have hv' : f' v = some i := by rw [f'v, ← hx]; exact x.2
          have e1 : (G.induce {x | f' x = some i}).Adj ⟨x, hsub i _ x.2⟩ ⟨v, hv'⟩ := by
            change G.Adj x.1 v; rw [hx]; exact ha.symm
          have e2 : (G.induce {x | f' x = some i}).Adj ⟨v, hv'⟩ ⟨y, hsub i _ y.2⟩ := by
            change G.Adj v y.1; rw [hy]; exact hb
          exact e1.reachable.trans e2.reachable
        · have hv' : f' v = some i := by rw [f'v, ← hy]; exact y.2
          have e1 : (G.induce {x | f' x = some i}).Adj ⟨x, hsub i _ x.2⟩ ⟨v, hv'⟩ := by
            change G.Adj x.1 v; rw [hx]; exact hb.symm
          have e2 : (G.induce {x | f' x = some i}).Adj ⟨v, hv'⟩ ⟨y, hsub i _ y.2⟩ := by
            change G.Adj v y.1; rw [hy]; exact ha
          exact e1.reachable.trans e2.reachable
    have all : ∀ x : {x | f' x = some i}, (G.induce {x | f' x = some i}).Reachable ⟨z, hsub i _ hz⟩ x := by
      rintro ⟨x, hx⟩
      by_cases hxv : x = v
      · subst hxv
        have hfa : f a = some i := by rw [← f'v]; exact hx
        obtain ⟨p⟩ := (h1 i).preconnected ⟨z, hz⟩ ⟨a, hfa⟩
        refine (step _ _ p).trans (SimpleGraph.Adj.reachable ?_)
        exact ha.symm
      · have hfx : f x = some i := by rw [← f'x x hxv]; exact hx
        obtain ⟨p⟩ := (h1 i).preconnected ⟨z, hz⟩ ⟨x, hfx⟩
        exact step _ _ p
    exact { preconnected := fun x y => (all x).symm.trans (all y), nonempty := ⟨⟨z, hsub i _ hz⟩⟩ }
  · obtain ⟨u, w, hu, hw, huw⟩ := h2 i j hij
    rcases (h _ _ huw).2.2 with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨u, w, hsub i u hu, hsub j w hw, h'⟩
    · exact ⟨v, w, by rw [f'v]; exact hu, hsub j w hw, hb⟩
    · exact ⟨u, v, hsub i u hu, by rw [f'v]; exact hw, hb.symm⟩

lemma exists_order [Fintype V] [DecidableEq V] : ∀ (m : ℕ) (s : Finset V), s.card = m → ∀ G : SimpleGraph V,
    (∀ x y, G.Adj x y → x ∈ s ∧ y ∈ s) → ¬ HasK4Minor G →
    ∃ (H : SimpleGraph V) (ord : V → ℕ), G ≤ H ∧ (∀ x y, H.Adj x y → x ∈ s ∧ y ∈ s) ∧
      (∀ x ∈ s, ∀ y ∈ s, ord x = ord y → x = y) ∧ (∀ x ∈ s, ord x < m) ∧
      ∀ v ∈ s, ∃ a b, (∀ w, H.Adj w v → ord w < ord v → w = a ∨ w = b) ∧
        (H.Adj a v → H.Adj b v → ord a < ord v → ord b < ord v → a ≠ b → H.Adj a b) := by
  intro m
  induction m with
  | zero =>
    intro s hs G hG _
    rw [Finset.card_eq_zero] at hs
    subst hs
    exact ⟨G, fun _ => 0, le_rfl, hG, by simp, by simp, by simp⟩
  | succ m ih =>
    intro s hs G hG hmin
    obtain ⟨v, hv, a, b, hab⟩ : ∃ v ∈ s, ∃ a b, ∀ w, G.Adj v w → w = a ∨ w = b := by
      by_contra hcon
      push Not at hcon
      obtain ⟨x, hx⟩ : s.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨y, hy, -⟩ := hcon x hx x x
      refine hmin (minor_of_three hy fun v w hvw => ?_)
      push Not
      exact hcon v (hG v w hvw).1
    let G' : SimpleGraph V :=
      { Adj := fun x y => x ≠ v ∧ y ≠ v ∧ (G.Adj x y ∨ (a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧
          ((x = a ∧ y = b) ∨ (x = b ∧ y = a))))
        symm := ⟨by
          rintro x y ⟨h1, h2, h3⟩
          refine ⟨h2, h1, h3.imp (fun h => h.symm) ?_⟩
          rintro ⟨h4, h5, h6, h7⟩
          exact ⟨h4, h5, h6, h7.symm.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩)⟩⟩
        loopless := ⟨by
          rintro x ⟨-, -, h | ⟨h4, -, -, h | h⟩⟩
          · exact G.loopless.irrefl x h
          · exact h4 (h.1.symm.trans h.2)
          · exact h4 (h.2.symm.trans h.1)⟩ }
    have hmin' : ¬ HasK4Minor G' := by
      intro h
      by_cases hc : G.Adj v a ∧ G.Adj v b
      · exact hmin (minor_lift (G' := G') hc.1 hc.2 (fun x y (hxy : G'.Adj x y) =>
          ⟨hxy.1, hxy.2.1, hxy.2.2.imp id fun h => h.2.2.2⟩) h)
      · refine hmin (h.mono fun x y hxy => ?_)
        rcases hxy.2.2 with h | ⟨-, h1, h2, -⟩
        · exact h
        · exact absurd ⟨h1, h2⟩ hc
    have hG's : ∀ x y, G'.Adj x y → x ∈ s.erase v ∧ y ∈ s.erase v := by
      rintro x y ⟨h1, h2, h | ⟨-, h3, h4, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩
      · exact ⟨mem_erase.2 ⟨h1, (hG _ _ h).1⟩, mem_erase.2 ⟨h2, (hG _ _ h).2⟩⟩
      · exact ⟨mem_erase.2 ⟨h1, (hG _ _ h3).2⟩, mem_erase.2 ⟨h2, (hG _ _ h4).2⟩⟩
      · exact ⟨mem_erase.2 ⟨h1, (hG _ _ h4).2⟩, mem_erase.2 ⟨h2, (hG _ _ h3).2⟩⟩
    obtain ⟨H', ord, i1, i2, i3, i4, i5⟩ := ih (s.erase v) (by rw [card_erase_of_mem hv]; omega) G' hG's hmin'
    let H : SimpleGraph V :=
      { Adj := fun x y => H'.Adj x y ∨ (G.Adj x y ∧ (x = v ∨ y = v))
        symm := ⟨by
          rintro x y (h | ⟨h, h'⟩)
          · exact .inl h.symm
          · exact .inr ⟨h.symm, h'.symm⟩⟩
        loopless := ⟨by
          rintro x (h | ⟨h, -⟩)
          · exact H'.loopless.irrefl x h
          · exact G.loopless.irrefl x h⟩ }
    have hne : ∀ x ∈ s, x ≠ v → x ∈ s.erase v := fun x hx h => mem_erase.2 ⟨h, hx⟩
    have hH'v : ∀ x y, H'.Adj x y → x ≠ v ∧ y ≠ v := fun x y h =>
      ⟨(mem_erase.1 (i2 x y h).1).1, (mem_erase.1 (i2 x y h).2).1⟩
    let o : V → ℕ := Function.update ord v m
    have ov : o v = m := Function.update_self _ _ _
    have ox : ∀ x, x ≠ v → o x = ord x := fun x hx => Function.update_of_ne hx _ _
    have olt : ∀ x ∈ s, x ≠ v → o x < m := fun x hx h => by rw [ox x h]; exact i4 x (hne x hx h)
    refine ⟨H, o, fun x y hxy => ?_, fun x y hxy => ?_, fun x hx y hy hxy => ?_, fun x hx => ?_, fun w hw => ?_⟩
    · by_cases h : x = v ∨ y = v
      · exact .inr ⟨hxy, h⟩
      · push Not at h
        exact .inl (i1 ⟨h.1, h.2, .inl hxy⟩)
    · rcases hxy with h | h
      · exact ⟨mem_of_mem_erase (i2 x y h).1, mem_of_mem_erase (i2 x y h).2⟩
      · exact hG x y h.1
    · by_cases h1 : x = v <;> by_cases h2 : y = v
      · rw [h1, h2]
      · have := olt y hy h2; rw [← hxy, h1, ov] at this; omega
      · have := olt x hx h1; rw [hxy, h2, ov] at this; omega
      · rw [ox x h1, ox y h2] at hxy
        exact i3 x (hne x hx h1) y (hne y hy h2) hxy
    · by_cases h : x = v
      · rw [h, ov]; omega
      · have := olt x hx h; omega
    · by_cases hwv : w = v
      · subst hwv
        have back : ∀ x, H.Adj x w → G.Adj w x := fun x h => by
          rcases h with h | h
          · exact absurd rfl (hH'v _ _ h).2
          · exact h.1.symm
        refine ⟨a, b, fun x hx _ => hab x (back x hx), fun h1 h2 _ _ hne => .inl (i1 ?_)⟩
        have g1 := back a h1
        have g2 := back b h2
        exact ⟨g1.ne', g2.ne', .inr ⟨hne, g1, g2, .inl ⟨rfl, rfl⟩⟩⟩
      · obtain ⟨a', b', j1, j2⟩ := i5 w (hne w hw hwv)
        have hbig : ∀ x, o x < o w → x ≠ v := fun x hx h => by
          have := olt w hw hwv
          rw [h, ov] at hx; omega
        have back : ∀ x, H.Adj x w → o x < o w → H'.Adj x w := fun x h hx => by
          rcases h with h | ⟨-, h | h⟩
          · exact h
          · exact absurd h (hbig x hx)
          · exact absurd h hwv
        have oo : ∀ x, o x < o w → ord x < ord w := fun x hx => by
          rwa [ox x (hbig x hx), ox w hwv] at hx
        exact ⟨a', b', fun x hx hlt => j1 x (back x hx hlt) (oo x hlt), fun h1 h2 l1 l2 hne =>
          .inl (j2 (back _ h1 l1) (back _ h2 l2) (oo _ l1) (oo _ l2) hne)⟩

/-- Graphs without a `K₄` minor are partial 2-trees (classical). -/
theorem partialTwoTree_of_no_minor [Fintype V] {G : SimpleGraph V} (h : ¬ HasK4Minor G) :
    PartialTwoTree G := by
  classical
  obtain ⟨H, ord, h1, -, h3, h4, h5⟩ := exists_order (Fintype.card V) univ card_univ G (by simp) h
  let e₀ : V → Fin (Fintype.card V) := fun v => ⟨ord v, h4 v (mem_univ v)⟩
  have inj : Function.Injective e₀ := fun x y hxy =>
    h3 x (mem_univ x) y (mem_univ y) (congrArg Fin.val hxy)
  have bij : Function.Bijective e₀ := (Fintype.bijective_iff_injective_and_card e₀).2 ⟨inj, by simp⟩
  exact ⟨H, Equiv.ofBijective e₀ bij, h1, fun v => h5 v (mem_univ v)⟩

/-- **Theorem 2.** For every finite graph the following are equivalent: the quantum set is convex,
the pure quantum set is convex, the quantum set is the convex hull of the pure one, the event graph
polytope lies in the quantum set, and the graph has no `K₄` minor. -/
theorem quantum_classification [Fintype V] (G : SimpleGraph V) :
    (Convex ℝ (Q G) ↔ ¬ HasK4Minor G) ∧ (Convex ℝ (Qpure G) ↔ ¬ HasK4Minor G) ∧
    (Q G = convexHull ℝ (Qpure G) ↔ ¬ HasK4Minor G) ∧ (C G ⊆ Q G ↔ ¬ HasK4Minor G) := by
  have pos : ¬ HasK4Minor G → _ := fun h => convex_of_partialTwoTree (partialTwoTree_of_no_minor h)
  refine ⟨⟨fun h hG => (not_convex_of_minor hG).2.1 h, fun h => (pos h).2.2.1⟩,
    ⟨fun h hG => (not_convex_of_minor hG).2.2.1 h, fun h => (pos h).1⟩,
    ⟨fun h hG => (not_convex_of_minor hG).2.2.2 h, fun h => ?_⟩,
    ⟨fun h hG => (not_convex_of_minor hG).1 h, fun h => (pos h).2.2.2⟩⟩
  rw [(pos h).2.1, (pos h).1.convexHull_eq]


variable {V : Type}

/-! ## Two complements -/

/-- The deterministic edge weightings are exactly the `0/1` weightings for which two adjacent
vertices joined by a path of edges of weight one have weight one themselves. -/
theorem isDeterministic_iff (G : SimpleGraph V) (r : G.edgeSet → ℝ) :
    IsDeterministic G r ↔ (∀ e, r e = 0 ∨ r e = 1) ∧ ∀ (u v : V) (h : G.Adj u v),
      Relation.ReflTransGen (fun x y => ∃ h : G.Adj x y, r (edge h) = 1) u v → r (edge h) = 1 := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨?_, fun u v h hp => (hc u v h).1 ?_⟩
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        by_cases huv : c u = c v
        · exact .inr ((hc u v he).1 huv)
        · exact .inl ((hc u v he).2 huv)
    · have : ∀ x y, Relation.ReflTransGen (fun x y => ∃ h : G.Adj x y, r (edge h) = 1) x y →
          c x = c y := by
        intro x y hxy
        induction hxy with
        | refl => rfl
        | tail _ hs ih =>
          obtain ⟨hadj, h1⟩ := hs
          refine ih.trans ?_
          by_contra hne
          rw [(hc _ _ hadj).2 hne] at h1
          exact zero_ne_one h1
      exact this u v hp
  · rintro ⟨h01, hp⟩
    have hsymm : ∀ x y, (∃ h : G.Adj x y, r (edge h) = 1) → ∃ h : G.Adj y x, r (edge h) = 1 := by
      rintro x y ⟨h, h1⟩
      refine ⟨h.symm, ?_⟩
      have : edge h.symm = edge h := Subtype.ext Sym2.eq_swap
      rw [this, h1]
    have hrev : ∀ x y, Relation.ReflTransGen (fun x y => ∃ h : G.Adj x y, r (edge h) = 1) x y →
        Relation.ReflTransGen (fun x y => ∃ h : G.Adj x y, r (edge h) = 1) y x := by
      intro x y hxy
      induction hxy with
      | refl => exact .refl
      | tail _ hs ih => exact Relation.ReflTransGen.head (hsymm _ _ hs) ih
    let s : Setoid V :=
      { r := Relation.ReflTransGen (fun x y => ∃ h : G.Adj x y, r (edge h) = 1)
        iseqv := ⟨fun _ => .refl, fun h => hrev _ _ h,
          fun h h' => h.trans h'⟩ }
    refine ⟨fun v => (Quotient.mk s v).out, fun u v h => ⟨fun huv => ?_, fun huv => ?_⟩⟩
    · have : Quotient.mk s u = Quotient.mk s v := Quotient.out_injective huv
      exact hp u v h (Quotient.exact this)
    · rcases h01 (edge h) with h0 | h1
      · exact h0
      · refine absurd ?_ huv
        have : Quotient.mk s u = Quotient.mk s v := Quotient.sound (Relation.ReflTransGen.single ⟨h, h1⟩)
        simp only [this]

/-- Five known overlaps on four states, and the exact range of the sixth. -/
theorem diamond_range :
    {x : ℝ | ∃ (n : ℕ) (a b c d : Matrix (Fin n) (Fin n) ℂ),
      IsState a ∧ IsState b ∧ IsState c ∧ IsState d ∧ (a * b).trace = 1 / 2 ∧ (c * d).trace = 1 / 2 ∧
      (a * c).trace = 0 ∧ (a * d).trace = 0 ∧ (b * d).trace = 0 ∧ (x : ℂ) = (b * c).trace} =
    Set.Icc 0 (1 / 4) := by
  ext x
  constructor
  · rintro ⟨n, a, b, c, d, ha, hb, hc, hd, hab, hcd, hac, had, hbd, hx⟩
    have h1 := trace_mul_nonneg' hb.1 hc.1
    have h2 := four_state_bound ha hb hc hd hac hbd had
    rw [hab, hcd, ← hx] at h2
    rw [← hx] at h1
    have e : (1 - 1 / 2 : ℂ) * (1 - 1 / 2) = ((1 / 4 : ℝ) : ℂ) := by push_cast; norm_num
    rw [e] at h2
    exact ⟨Complex.zero_le_real.1 h1, Complex.real_le_real.1 h2⟩
  · rintro ⟨h0, h1⟩
    -- `a = e₀`, `b = t (e₀ + e₁)`, `c = t (p e₁ + q e₂ + e₃)`, `d = e₃` with `t ^ 2 = 1 / 2`
    let t : ℝ := √(1 / 2)
    let p : ℝ := 2 * √x
    let q : ℝ := √(1 - p ^ 2)
    have ht : t * t = 1 / 2 := Real.mul_self_sqrt (by norm_num)
    have hp : p * p = 4 * x := by
      have := Real.mul_self_sqrt h0
      simp only [p]; linarith
    have hq : q * q = 1 - 4 * x := by
      have : q * q = 1 - p ^ 2 := Real.mul_self_sqrt (by nlinarith)
      rw [this, sq, hp]
    have ht' : (t : ℂ) * t = 1 / 2 := by rw [← Complex.ofReal_mul, ht]; push_cast; rfl
    have hp' : (p : ℂ) * p = 4 * x := by rw [← Complex.ofReal_mul, hp]; push_cast; rfl
    have hq' : (q : ℂ) * q = 1 - 4 * x := by rw [← Complex.ofReal_mul, hq]; push_cast; rfl
    let a : Fin 4 → ℂ := ![1, 0, 0, 0]
    let b : Fin 4 → ℂ := ![(t : ℂ), (t : ℂ), 0, 0]
    let c : Fin 4 → ℂ := ![0, (t : ℂ) * p, (t : ℂ) * q, (t : ℂ)]
    let d : Fin 4 → ℂ := ![0, 0, 0, 1]
    have st : ∀ v : Fin 4 → ℂ, star v ⬝ᵥ v = 1 → IsState (proj v) := fun v hv =>
      IsPure.isState ⟨v, hv, rfl⟩
    refine ⟨4, proj a, proj b, proj c, proj d, st a ?_, st b ?_, st c ?_, st d ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (try rw [trace_proj_mul]) <;>
      simp only [a, b, c, d, dotProduct, Fin.sum_univ_four, Pi.star_apply, Complex.star_def,
        Matrix.cons_val, map_mul, map_one, map_zero, Complex.conj_ofReal]
    · ring
    · linear_combination 2 * ht'
    · linear_combination (p * p + q * q + 1 : ℂ) * ht' + (1 / 2 : ℂ) * hp' + (1 / 2 : ℂ) * hq'
    · ring
    · linear_combination ht'
    · linear_combination ht'
    · ring
    · ring
    · ring
    · linear_combination (-(t * t * p * p) - (1 / 2) * (p * p) : ℂ) * ht' - (1 / 4 : ℂ) * hp'

end OAMD.EventGraph
