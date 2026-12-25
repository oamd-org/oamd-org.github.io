import Main
open MeasureTheory Set
open scoped ENNReal

/-! The statements below are written out from scratch, without the definitions of this study.
`g τ` is the infimum of all `γ ≥ 0` (or `γ = ∞`) for which the energy inequality holds for all
switching signals `σ` with dwell time `τ`, all square-integrable inputs `u` and all solutions `x`
that start at `0`. The set `S` contains the switching times. -/

/-- Theorem 1. Mode `0`: `x₀' = -x₀ + u`, `x₁' = -x₁`, output `x₁`.
Mode `1`: `x₀' = -x₀`, `x₁' = 4 x₀ - x₁`, output `0`. -/
example :
    let g : ℝ → ℝ≥0∞ := fun τ => sInf {γ : ℝ≥0∞ |
      ∀ (σ : ℝ → Fin 2) (u : ℝ → ℝ) (x : ℝ → Fin 2 → ℝ),
        (∃ S : Set ℝ, (∀ T, (S ∩ Icc 0 T).Finite) ∧ (∀ a ∈ S, ∀ b ∈ S, a < b → τ ≤ b - a) ∧
          ∀ a b, 0 ≤ a → a < b → Disjoint S (Ioo a b) → ∃ p, ∀ t ∈ Ioo a b, σ t = p) →
        MemLp u 2 (volume.restrict (Ioi 0)) →
        (∀ t, 0 ≤ t →
          (IntervalIntegrable (fun s => -x s 0 + if σ s = 0 then u s else 0) volume 0 t ∧
            x t 0 = ∫ s in (0 : ℝ)..t, (-x s 0 + if σ s = 0 then u s else 0)) ∧
          (IntervalIntegrable (fun s => -x s 1 + if σ s = 0 then 0 else 4 * x s 0) volume 0 t ∧
            x t 1 = ∫ s in (0 : ℝ)..t, (-x s 1 + if σ s = 0 then 0 else 4 * x s 0))) →
        ∫⁻ s in Ioi (0 : ℝ), ‖if σ s = 0 then x s 1 else 0‖ₑ ^ 2 ≤
          γ ^ 2 * ∫⁻ s in Ioi (0 : ℝ), ‖u s‖ₑ ^ 2}
    (∀ τ, 0 < τ → g τ = ENNReal.ofReal (τ / Real.sinh τ)) ∧ g 0 = 1 ∧
      ¬ ConvexOn ℝ (Ici 0) fun τ => (g τ).toReal := by
  intro g
  have key : g = OAMD.DwellGain.gain OAMD.DwellGain.twoSys := by
    funext τ
    refine congrArg sInf (Set.ext fun γ => forall_congr' fun σ => forall_congr' fun u =>
      forall_congr' fun x => ?_)
    have r0 : OAMD.DwellGain.rhs OAMD.DwellGain.twoSys σ u x 0 =
        fun s => -x s 0 + if σ s = 0 then u s else 0 := by
      funext s
      have : ∀ p : Fin 2, (OAMD.DwellGain.twoSys.A p).mulVec (x s) 0 + u s * OAMD.DwellGain.twoSys.B p 0 =
          -x s 0 + if p = 0 then u s else 0 := by
        intro p; fin_cases p <;>
          simp [OAMD.DwellGain.twoSys, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact this (σ s)
    have r1 : OAMD.DwellGain.rhs OAMD.DwellGain.twoSys σ u x 1 =
        fun s => -x s 1 + if σ s = 0 then 0 else 4 * x s 0 := by
      funext s
      have : ∀ p : Fin 2, (OAMD.DwellGain.twoSys.A p).mulVec (x s) 1 + u s * OAMD.DwellGain.twoSys.B p 1 =
          -x s 1 + if p = 0 then 0 else 4 * x s 0 := by
        intro p; fin_cases p <;>
          simp [OAMD.DwellGain.twoSys, Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_comm]
      exact this (σ s)
    have o : OAMD.DwellGain.output OAMD.DwellGain.twoSys σ x = fun s => if σ s = 0 then x s 1 else 0 := by
      funext s
      have : ∀ p : Fin 2, OAMD.DwellGain.twoSys.C p ⬝ᵥ x s = if p = 0 then x s 1 else 0 := by
        intro p; fin_cases p <;> simp [OAMD.DwellGain.twoSys, dotProduct, Fin.sum_univ_two]
      exact this (σ s)
    simp only [OAMD.DwellGain.IsSolution, OAMD.DwellGain.energy, OAMD.DwellGain.DwellSignal,
      Fin.forall_fin_two, r0, r1, o]
  rw [key]
  exact ⟨fun τ h => OAMD.DwellGain.gain_twoSys h, OAMD.DwellGain.gain_twoSys_zero,
    OAMD.DwellGain.gain_not_convex⟩

/-- Theorem 2, with `k = 2 sinh(T) / T`. Mode `0`: `x₀' = -x₀ + u`, `x₁' = -x₁`, output `x₀`.
Mode `1`: `x₀' = -x₀ + k x₁`, `x₁' = -x₁`. Mode `2`: `x₀' = -x₀`, `x₁' = k x₀ - x₁`. The output is
`0` in modes `1` and `2`. -/
example (T : ℝ) (hT : 0 < T) :
    let k : ℝ := 2 * Real.sinh T / T
    let g : ℝ → ℝ≥0∞ := fun τ => sInf {γ : ℝ≥0∞ |
      ∀ (σ : ℝ → Fin 3) (u : ℝ → ℝ) (x : ℝ → Fin 2 → ℝ),
        (∃ S : Set ℝ, (∀ T, (S ∩ Icc 0 T).Finite) ∧ (∀ a ∈ S, ∀ b ∈ S, a < b → τ ≤ b - a) ∧
          ∀ a b, 0 ≤ a → a < b → Disjoint S (Ioo a b) → ∃ p, ∀ t ∈ Ioo a b, σ t = p) →
        MemLp u 2 (volume.restrict (Ioi 0)) →
        (∀ t, 0 ≤ t →
          (IntervalIntegrable (fun s => -x s 0 + if σ s = 0 then u s else if σ s = 1 then k * x s 1 else 0)
              volume 0 t ∧
            x t 0 = ∫ s in (0 : ℝ)..t, (-x s 0 + if σ s = 0 then u s else if σ s = 1 then k * x s 1 else 0)) ∧
          (IntervalIntegrable (fun s => -x s 1 + if σ s = 2 then k * x s 0 else 0) volume 0 t ∧
            x t 1 = ∫ s in (0 : ℝ)..t, (-x s 1 + if σ s = 2 then k * x s 0 else 0))) →
        ∫⁻ s in Ioi (0 : ℝ), ‖if σ s = 0 then x s 0 else 0‖ₑ ^ 2 ≤
          γ ^ 2 * ∫⁻ s in Ioi (0 : ℝ), ‖u s‖ₑ ^ 2}
    (∀ τ, 0 ≤ τ → τ < T → g τ = ⊤) ∧ (∀ τ, T ≤ τ → g τ = 1) ∧
      ¬ ContinuousWithinAt g (Ici 0) T := by
  intro k g
  have key : g = OAMD.DwellGain.gain (OAMD.DwellGain.jumpSys T) := by
    funext τ
    refine congrArg sInf (Set.ext fun γ => forall_congr' fun σ => forall_congr' fun u =>
      forall_congr' fun x => ?_)
    have r0 : OAMD.DwellGain.rhs (OAMD.DwellGain.jumpSys T) σ u x 0 =
        fun s => -x s 0 + if σ s = 0 then u s else if σ s = 1 then k * x s 1 else 0 := by
      funext s
      have : ∀ p : Fin 3, ((OAMD.DwellGain.jumpSys T).A p).mulVec (x s) 0 +
          u s * (OAMD.DwellGain.jumpSys T).B p 0 =
          -x s 0 + if p = 0 then u s else if p = 1 then k * x s 1 else 0 := by
        intro p; fin_cases p <;>
          simp [OAMD.DwellGain.jumpSys, Matrix.mulVec, dotProduct, Fin.sum_univ_two, k]
      exact this (σ s)
    have r1 : OAMD.DwellGain.rhs (OAMD.DwellGain.jumpSys T) σ u x 1 =
        fun s => -x s 1 + if σ s = 2 then k * x s 0 else 0 := by
      funext s
      have : ∀ p : Fin 3, ((OAMD.DwellGain.jumpSys T).A p).mulVec (x s) 1 +
          u s * (OAMD.DwellGain.jumpSys T).B p 1 = -x s 1 + if p = 2 then k * x s 0 else 0 := by
        intro p; fin_cases p <;>
          simp [OAMD.DwellGain.jumpSys, Matrix.mulVec, dotProduct, Fin.sum_univ_two, k, add_comm]
      exact this (σ s)
    have o : OAMD.DwellGain.output (OAMD.DwellGain.jumpSys T) σ x = fun s => if σ s = 0 then x s 0 else 0 := by
      funext s
      have : ∀ p : Fin 3, (OAMD.DwellGain.jumpSys T).C p ⬝ᵥ x s = if p = 0 then x s 0 else 0 := by
        intro p; fin_cases p <;> simp [OAMD.DwellGain.jumpSys, dotProduct, Fin.sum_univ_two]
      exact this (σ s)
    simp only [OAMD.DwellGain.IsSolution, OAMD.DwellGain.energy, OAMD.DwellGain.DwellSignal,
      Fin.forall_fin_two, r0, r1, o]
  rw [key]
  refine ⟨fun τ h0 h => ?_, fun τ h => ?_, OAMD.DwellGain.gain_not_continuous hT⟩
  · rw [OAMD.DwellGain.gain_jumpSys hT h0]; simp [h]
  · rw [OAMD.DwellGain.gain_jumpSys hT (hT.le.trans h)]; simp [h]

/-- Every eigenvalue of every matrix `A_p` in both systems has negative real part. -/
example (T : ℝ) : (∀ p : Fin 2, ∀ (μ : ℂ) (v : Fin 2 → ℂ), v ≠ 0 →
      ((![!![-1, 0; 0, -1], !![-1, 0; 4, -1]] p : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal).mulVec v = μ • v →
      μ.re < 0) ∧
    ∀ p : Fin 3, ∀ (μ : ℂ) (v : Fin 2 → ℂ), v ≠ 0 →
      ((![!![-1, 0; 0, -1], !![-1, 2 * Real.sinh T / T; 0, -1], !![-1, 0; 2 * Real.sinh T / T, -1]] p :
        Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal).mulVec v = μ • v → μ.re < 0 :=
  ⟨OAMD.DwellGain.twoSys_hurwitz, OAMD.DwellGain.jumpSys_hurwitz T⟩

#print axioms OAMD.DwellGain.gain_twoSys
#print axioms OAMD.DwellGain.gain_twoSys_zero
#print axioms OAMD.DwellGain.gain_not_convex
#print axioms OAMD.DwellGain.gain_jumpSys
#print axioms OAMD.DwellGain.gain_not_continuous
#print axioms OAMD.DwellGain.twoSys_hurwitz
#print axioms OAMD.DwellGain.jumpSys_hurwitz
