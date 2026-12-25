import Main
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
/-!
Independent restatement with matrices. `Spec`, `Phi`, `audit_all` and `audit_two` do not use the definitions of `Main`; `quality_iff` and `spec_iff` link the two versions.
Hessian norm = second derivative of the logarithmic barrier along a line.
-/
open Matrix OAMD.DikinLine

namespace OAMD.DikinLineAudit

/-- `{x : g_i(x) ≥ 0 for all i}`. -/
def Feas {m n : ℕ} (g : Fin m → (Fin n → ℝ) → ℝ) : Set (Fin n → ℝ) := {x | ∀ i, 0 ≤ g i x}

/-- `L(x) = -∑ log g_i(x)`. -/
noncomputable def logBarrier {m n : ℕ} (g : Fin m → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  -∑ i, Real.log (g i x)

/-- `yᵀ ∇²L(xc) y`, as a second derivative along a line. -/
noncomputable def hessNorm {m n : ℕ} (g : Fin m → (Fin n → ℝ) → ℝ) (xc y : Fin n → ℝ) : ℝ :=
  deriv (deriv fun t : ℝ => logBarrier g (xc + t • y)) 0

/-- Every run of (trust region step, then exact line search on the feasible segment) has range
quality at least `α`. `xc` centre, `xh` trust-region solution, `xo` output, `xn`/`xx` min/max. -/
def Quality {m n : ℕ} (α : ℝ) (g : Fin m → (Fin n → ℝ) → ℝ) (q : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ xc xh xo xn xx : Fin n → ℝ,
    Bornology.IsBounded (Feas g) →
    (∀ i, 0 < g i xc) → (∀ y, (∀ i, 0 < g i y) → logBarrier g xc ≤ logBarrier g y) →
    hessNorm g xc (xh - xc) ≤ ((m : ℝ) + 1) / m →
    (∀ x, hessNorm g xc (x - xc) ≤ ((m : ℝ) + 1) / m → q xh ≤ q x) →
    xo ∈ Feas g → (∃ t : ℝ, xo = xc + t • (xh - xc)) →
    (∀ t : ℝ, xc + t • (xh - xc) ∈ Feas g → q xo ≤ q (xc + t • (xh - xc))) →
    xn ∈ Feas g → (∀ x ∈ Feas g, q xn ≤ q x) → xx ∈ Feas g → (∀ x ∈ Feas g, q x ≤ q xx) →
    q xo - q xn ≤ (1 - α) * (q xx - q xn)

/-- The guarantee over all dimensions, all systems of `m` convex quadratic inequalities
`d_i - c_iᵀx - ½ xᵀQ_i x ≥ 0` and all quadratic objectives. -/
def Spec (m : ℕ) (α : ℝ) : Prop :=
  ∀ (n : ℕ) (Q : Fin m → Matrix (Fin n) (Fin n) ℝ) (c : Fin m → Fin n → ℝ) (d : Fin m → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (κ : ℝ),
    (∀ i, (Q i)ᵀ = Q i ∧ ∀ x, 0 ≤ x ⬝ᵥ (Q i *ᵥ x)) → Aᵀ = A →
    Quality α (fun i x => d i - c i ⬝ᵥ x - x ⬝ᵥ (Q i *ᵥ x) / 2)
      (fun x => x ⬝ᵥ (A *ᵥ x) / 2 + b ⬝ᵥ x + κ)

/-- The explicit one-variable function. -/
noncomputable def Phi (m : ℕ) (w : ℝ) : ℝ :=
  (m * (1 + √(1 + 4 * ((m : ℝ) + 1) / (m - 1) * w ^ 2)) + (m + 1) * w ^ 2) /
    ((m + 1) * (1 + w) * (m ^ 2 + w))

lemma quality_iff {m n : ℕ} (α : ℝ) (S : QSystem m n) (q : Quad n) :
    Quality α S.slack q.val ↔ ∀ xc xh xo xn xx, IsRun S q xc xh xo → xn ∈ S.F →
      (∀ x ∈ S.F, q.val xn ≤ q.val x) → xx ∈ S.F → (∀ x ∈ S.F, q.val x ≤ q.val xx) →
      q.val xo - q.val xn ≤ (1 - α) * (q.val xx - q.val xn) := by
  have hb : logBarrier S.slack = S.barrier := by
    funext x; simp [logBarrier, QSystem.barrier]
  have hh : ∀ xc, (∀ i, 0 < S.slack i xc) → ∀ y, hessNorm S.slack xc y = S.hess xc y := by
    intro xc h y
    unfold hessNorm; rw [hb]; exact barrier_second_deriv h y
  constructor
  · intro H xc xh xo xn xx r h1 h2 h3 h4
    have hp := r.center.1
    refine H xc xh xo xn xx r.bdd hp (by rw [hb]; exact r.center.2) (by rw [hh xc hp]; exact r.ball)
      (fun x hx => r.trs x (by rwa [hh xc hp] at hx)) r.out_mem r.out_line r.out_min h1 h2 h3 h4
  · intro H xc xh xo xn xx hB hp hc h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [hb] at hc
    exact H xc xh xo xn xx ⟨hB, ⟨hp, hc⟩, by rwa [hh xc hp] at h1,
      fun x hx => h2 x (by rwa [hh xc hp]), h3, h4, h5⟩ h6 h7 h8 h9

/-- `x ↦ c ⬝ᵥ x` as a linear map. -/
def dotL {n : ℕ} (c : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := c ⬝ᵥ x
  map_add' x y := dotProduct_add c x y
  map_smul' r x := by simp [dotProduct_smul]

lemma symm_of {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (h : Mᵀ = M) (x y : Fin n → ℝ) :
    Matrix.toLinearMap₂' ℝ M x y = Matrix.toLinearMap₂' ℝ M y x := by
  rw [Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_apply', dotProduct_mulVec, dotProduct_comm,
    ← Matrix.mulVec_transpose, h]

lemma exists_dot {n : ℕ} (f : (Fin n → ℝ) →ₗ[ℝ] ℝ) : ∃ c : Fin n → ℝ, ∀ x, f x = c ⬝ᵥ x := by
  refine ⟨fun i => f (fun j => if i = j then 1 else 0), fun x => ?_⟩
  rw [f.pi_apply_eq_sum_univ x]
  simp only [dotProduct, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma exists_mat {n : ℕ} (B : LinearMap.BilinForm ℝ (Fin n → ℝ)) (h : ∀ x y, B x y = B y x) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, Mᵀ = M ∧ ∀ x y, B x y = x ⬝ᵥ (M *ᵥ y) := by
  refine ⟨LinearMap.toMatrix₂' ℝ B, ?_, fun x y => ?_⟩
  · ext i j
    rw [Matrix.transpose_apply, LinearMap.toMatrix₂'_apply, LinearMap.toMatrix₂'_apply, h]
  · rw [← Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_toMatrix']

lemma spec_iff (m : ℕ) (α : ℝ) : Spec m α ↔ Guarantee m α := by
  constructor
  · intro H n S q
    rw [← quality_iff]
    choose M hM hM' using fun i => exists_mat (S.Q i) (S.symm i)
    choose c hc using fun i => exists_dot (S.c i)
    obtain ⟨A, hA, hA'⟩ := exists_mat q.A q.symm
    obtain ⟨b, hb⟩ := exists_dot q.b
    have h := H n M c S.d A b q.k (fun i => ⟨hM i, fun x => by rw [← hM']; exact S.nonneg i x⟩) hA
    have e1 : S.slack = fun i x => S.d i - c i ⬝ᵥ x - x ⬝ᵥ (M i *ᵥ x) / 2 := by
      funext i x; rw [QSystem.slack, hc, hM']
    have e2 : q.val = fun x => x ⬝ᵥ (A *ᵥ x) / 2 + b ⬝ᵥ x + q.k := by
      funext x; rw [Quad.val, hA', hb]
    rw [e1, e2]; exact h
  · intro H n Q c d A b κ hQ hA
    let S : QSystem m n :=
      { Q := fun i => Matrix.toLinearMap₂' ℝ (Q i)
        c := fun i => dotL (c i)
        d := d
        symm := fun i => symm_of (hQ i).1
        nonneg := fun i x => by rw [Matrix.toLinearMap₂'_apply']; exact (hQ i).2 x }
    let q : Quad n := { A := Matrix.toLinearMap₂' ℝ A, b := dotL b, k := κ, symm := symm_of hA }
    have h := (quality_iff α S q).2 (H n S q)
    have e1 : S.slack = fun i x => d i - c i ⬝ᵥ x - x ⬝ᵥ (Q i *ᵥ x) / 2 := by
      funext i x
      show d i - c i ⬝ᵥ x - Matrix.toLinearMap₂' ℝ (Q i) x x / 2 = _
      rw [Matrix.toLinearMap₂'_apply']
    have e2 : q.val = fun x => x ⬝ᵥ (A *ᵥ x) / 2 + b ⬝ᵥ x + κ := by
      funext x
      show Matrix.toLinearMap₂' ℝ A x x / 2 + b ⬝ᵥ x + κ = _
      rw [Matrix.toLinearMap₂'_apply']
    rw [e1, e2] at h; exact h

/-- Lower bound for every `m ≥ 2`; exact value for `2 ≤ m ≤ 15`. -/
theorem audit_all {m : ℕ} (hm : 2 ≤ m) :
    ∃ w, 0 ≤ w ∧ w ≤ 1 ∧ (∀ v, 0 ≤ v → v ≤ 1 → Phi m w ≤ Phi m v) ∧ Spec m (Phi m w) ∧
      (m ≤ 15 → IsGreatest {α | Spec m α} (Phi m w)) := by
  obtain ⟨w, h0, h1, h⟩ := exists_min hm
  have hg : Guarantee m (φ m w) := guarantee_of_le hm (phi_nonneg hm h0) h
  refine ⟨w, h0, h1, h, (spec_iff _ _).2 hg, fun hm2 => ⟨(spec_iff _ _).2 hg, fun α hα => ?_⟩⟩
  obtain ⟨v, v0, v1, hv, hG⟩ := sharp_guarantee hm hm2
  exact (hG.2 ((spec_iff _ _).1 hα)).trans (hv w h0 h1)

/-- Two constraints: `0.30099` is a valid guarantee and `0.301` is not. -/
theorem audit_two : Spec 2 (30099 / 100000) ∧ ¬ Spec 2 (301 / 1000) := by
  rw [spec_iff, spec_iff]; exact two_constraints

end OAMD.DikinLineAudit

#print axioms OAMD.DikinLineAudit.audit_all
#print axioms OAMD.DikinLineAudit.audit_two
