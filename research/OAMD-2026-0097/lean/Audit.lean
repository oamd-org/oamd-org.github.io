import Main
/-!
Independent restatement. `Feas`, `logBarrier`, `hessNorm`, `Quality`, `Spec`, `Phi` and the theorems
`audit_lower`, `audit_upper`, `audit_limit`, `audit_four` do not use the definitions of `Main`; `spec_iff` links the two versions.
Hessian norm = second derivative of the logarithmic barrier along a line.
-/
open Matrix OAMD.PolytopeLine

namespace OAMD.PolytopeLineAudit

/-- `{x : c_i ⬝ x ≤ d_i for all i}`. -/
def Feas {m n : ℕ} (c : Fin m → Fin n → ℝ) (d : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ i, c i ⬝ᵥ x ≤ d i}

/-- `L(x) = -∑ log (d_i - c_i ⬝ x)`. -/
noncomputable def logBarrier {m n : ℕ} (c : Fin m → Fin n → ℝ) (d : Fin m → ℝ) (x : Fin n → ℝ) : ℝ :=
  -∑ i, Real.log (d i - c i ⬝ᵥ x)

/-- `yᵀ ∇²L(xc) y`, as a second derivative along a line. -/
noncomputable def hessNorm {m n : ℕ} (c : Fin m → Fin n → ℝ) (d : Fin m → ℝ) (xc y : Fin n → ℝ) : ℝ :=
  deriv (deriv fun t : ℝ => logBarrier c d (xc + t • y)) 0

/-- Every run of (trust-region step with radius² `m/(m-1)`, then exact line search on the feasible
segment) has range quality at least `α`. `xc` centre, `xh` trust-region solution, `xo` output,
`xn`/`xx` minimum and maximum points. -/
def Quality {m n : ℕ} (α : ℝ) (c : Fin m → Fin n → ℝ) (d : Fin m → ℝ) (q : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ xc xh xo xn xx : Fin n → ℝ,
    Bornology.IsBounded (Feas c d) →
    (∀ i, c i ⬝ᵥ xc < d i) → (∀ y, (∀ i, c i ⬝ᵥ y < d i) → logBarrier c d xc ≤ logBarrier c d y) →
    hessNorm c d xc (xh - xc) ≤ (m : ℝ) / (m - 1) →
    (∀ x, hessNorm c d xc (x - xc) ≤ (m : ℝ) / (m - 1) → q xh ≤ q x) →
    xo ∈ Feas c d → (∃ t : ℝ, xo = xc + t • (xh - xc)) →
    (∀ t : ℝ, xc + t • (xh - xc) ∈ Feas c d → q xo ≤ q (xc + t • (xh - xc))) →
    xn ∈ Feas c d → (∀ x ∈ Feas c d, q xn ≤ q x) → xx ∈ Feas c d → (∀ x ∈ Feas c d, q x ≤ q xx) →
    q xo - q xn ≤ (1 - α) * (q xx - q xn)

/-- The guarantee over all dimensions, all systems of `m` linear inequalities and all quadratic
objectives. -/
def Spec (m : ℕ) (α : ℝ) : Prop :=
  ∀ (n : ℕ) (c : Fin m → Fin n → ℝ) (d : Fin m → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (r : ℝ), Aᵀ = A → Quality α c d (fun x => x ⬝ᵥ (A *ᵥ x) / 2 + b ⬝ᵥ x + r)

/-- The explicit function for `k` convex quadratic inequalities. -/
noncomputable def Phi (k : ℕ) (w : ℝ) : ℝ :=
  (k * (1 + √(1 + 4 * ((k : ℝ) + 1) / (k - 1) * w ^ 2)) + (k + 1) * w ^ 2) /
    ((k + 1) * (1 + w) * (k ^ 2 + w))

lemma spec_iff (m : ℕ) (α : ℝ) : Spec m α ↔ Guarantee m α := by
  have key : ∀ (n : ℕ) (S : LinSystem m n) (q : Quad n), Quality α S.c S.d q.val ↔
      ∀ xc xh xo xn xx, IsRun S q xc xh xo → xn ∈ S.F → (∀ x ∈ S.F, q.val xn ≤ q.val x) →
        xx ∈ S.F → (∀ x ∈ S.F, q.val x ≤ q.val xx) →
        q.val xo - q.val xn ≤ (1 - α) * (q.val xx - q.val xn) := by
    intro n S q
    have hF : Feas S.c S.d = S.F := by
      ext x; exact forall_congr' fun i => sub_nonneg.symm
    have hb : logBarrier S.c S.d = S.barrier := rfl
    have hp : ∀ x, (∀ i, S.c i ⬝ᵥ x < S.d i) ↔ ∀ i, 0 < S.slack i x := fun x =>
      forall_congr' fun i => sub_pos.symm
    have hh : ∀ xc, (∀ i, 0 < S.slack i xc) → ∀ y, hessNorm S.c S.d xc y = S.hess xc y := by
      intro xc h y
      unfold hessNorm; rw [hb]; exact barrier_second_deriv h y
    unfold Quality
    simp only [hF, hb, hp]
    constructor
    · intro H xc xh xo xn xx r h1 h2 h3 h4
      have hc := r.center.1
      exact H xc xh xo xn xx r.bdd hc r.center.2 (by rw [hh xc hc]; exact r.ball)
        (fun x hx => r.trs x (by rwa [hh xc hc] at hx)) r.out_mem r.out_line r.out_min h1 h2 h3 h4
    · intro H xc xh xo xn xx hB hc hm h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact H xc xh xo xn xx ⟨hB, ⟨hc, hm⟩, by rwa [hh xc hc] at h1,
        fun x hx => h2 x (by rwa [hh xc hc]), h3, h4, h5⟩ h6 h7 h8 h9
  constructor
  · intro H n S q
    exact (key n S q).1 (H n S.c S.d q.A q.b q.r q.symm)
  · intro H n c d A b r hA
    exact (key n ⟨c, d⟩ ⟨A, b, r, hA⟩).2 (H n ⟨c, d⟩ ⟨A, b, r, hA⟩)

/-- **Lower bound**, every `m ≥ 3`: `m` linear inequalities have at least the guarantee `min Phi (m-1)`. -/
theorem audit_lower {m : ℕ} (hm : 3 ≤ m) : ∃ w, 0 ≤ w ∧ w ≤ 1 ∧
    (∀ v, 0 ≤ v → v ≤ 1 → Phi (m - 1) w ≤ Phi (m - 1) v) ∧ Spec m (Phi (m - 1) w) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨w, h0, h1, h⟩ := exists_min (m := k) (by omega)
  exact ⟨w, h0, h1, h, (spec_iff _ _).2 (lower_bound (by omega) (phi_nonneg (by omega) h0) h)⟩

/-- **Upper bound**, every `m ≥ 4`. -/
theorem audit_upper {m : ℕ} (hm : 4 ≤ m) {z c w α : ℝ} (hz : 1 / ((m : ℝ) - 1) ≤ z) (hc : 0 < c)
    (hc2 : 2 * c = 1 + 1 / ((m : ℝ) - 1) - 1 / ((m : ℝ) - 1) ^ 2 - z ^ 2
      - (z - 1 / ((m : ℝ) - 1)) ^ 2 / ((m : ℝ) - 3))
    (hw : w = z / (2 * c)) (hw1 : w ≤ 1) (h : Spec m α) :
    α ≤ (1 / c + w ^ 2) / ((1 + w) * (((m : ℝ) - 1) ^ 2 + w)) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 3 := ⟨m - 3, by omega⟩
  refine upper_bound (by omega) (by push_cast; ring) hz hc ?_ hw hw1 ((spec_iff _ _).1 h)
  rw [hc2]; congr 2; ring

/-- **The limit.** -/
theorem audit_limit : ∃ κ,
    IsLeast ((fun w : ℝ => (1 + √(1 + 4 * w ^ 2) + w ^ 2) / (1 + w)) '' Set.Ici 0) κ ∧
    17345 / 10000 < κ ∧ κ < 17346 / 10000 ∧
    Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ 2 * sSup {α | Spec m α}) Filter.atTop (nhds κ) := by
  simp only [spec_iff]
  exact limit_exact

/-- Four linear inequalities: `0.1495` is a valid guarantee and `0.1564` is not. -/
theorem audit_four : Spec 4 (1495 / 10000) ∧ ¬ Spec 4 (1564 / 10000) := by
  rw [spec_iff, spec_iff]; exact four_inequalities

end OAMD.PolytopeLineAudit

#print axioms OAMD.PolytopeLineAudit.audit_lower
#print axioms OAMD.PolytopeLineAudit.audit_upper
#print axioms OAMD.PolytopeLineAudit.audit_limit
#print axioms OAMD.PolytopeLineAudit.audit_four
