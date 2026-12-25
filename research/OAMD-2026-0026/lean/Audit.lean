import Main

/-! Independent restatement of the results in Mathlib terms only (no definition from `Main`). -/

open MeasureTheory Filter Topology

/-- Two-sided bound. `μ` is the uniform law on `[-1,1]`, i.e. Lebesgue measure conditioned on it. -/
theorem audit_bounds (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1/100) :
    let μ : Measure ℝ := ProbabilityTheory.cond volume (Set.Icc (-1) 1)
    let P : ℝ := ((Measure.pi fun _ : Fin 4 => μ)
      {x : Fin 4 → ℝ | ∀ k ∈ Finset.Icc 1 3,
        |(∑ i, x i ^ k)/4 - ∫ z, z^k ∂μ| ≤ ε/√4}).toReal
    3*ε^3*(1-25*ε)^2*(Real.log (1/ε) + Real.log (2/√3) + 3/2) ≤ P ∧
      P ≤ 3*ε^3*(1+25*ε)^2*(Real.log (1/ε) + Real.log (2/√3) + 3/2) :=
  OAMD.FourNodes.four_nodes h0 h1

/-- The same for the explicit volume, with the three moments `0, 1/3, 0` written out. -/
theorem audit_volume (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1/100) :
    |(volume {x : Fin 4 → ℝ | (∀ i, -1 ≤ x i ∧ x i ≤ 1) ∧
        |(x 0 + x 1 + x 2 + x 3)/4| ≤ ε/2 ∧
        |(x 0^2 + x 1^2 + x 2^2 + x 3^2)/4 - 1/3| ≤ ε/2 ∧
        |(x 0^3 + x 1^3 + x 2^3 + x 3^3)/4| ≤ ε/2}).toReal/16
      - 3*ε^3*(Real.log (1/ε) + Real.log (2/√3) + 3/2)| ≤
      170*ε^4*(Real.log (1/ε) + Real.log (2/√3) + 3/2) := by
  rw [← OAMD.FourNodes.p_volume]; exact OAMD.FourNodes.four_nodes_error h0 h1

/-- Random-variable form: any `X : Ω → ℝ⁴` whose law is the product of four uniform laws. -/
theorem audit_random {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) (X : Fin 4 → Ω → ℝ)
    (hX : Measurable fun ω i => X i ω)
    (hlaw : ℙ.map (fun ω i => X i ω) =
      Measure.pi fun _ : Fin 4 => ProbabilityTheory.cond volume (Set.Icc (-1:ℝ) 1))
    (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1/100) :
    |(ℙ {ω | |(∑ i, X i ω)/4| ≤ ε/2 ∧ |(∑ i, X i ω^2)/4 - 1/3| ≤ ε/2 ∧
        |(∑ i, X i ω^3)/4| ≤ ε/2}).toReal
      - 3*ε^3*(Real.log (1/ε) + Real.log (2/√3) + 3/2)| ≤
      170*ε^4*(Real.log (1/ε) + Real.log (2/√3) + 3/2) := by
  have hs : {ω | |(∑ i, X i ω)/4| ≤ ε/2 ∧ |(∑ i, X i ω^2)/4 - 1/3| ≤ ε/2 ∧
      |(∑ i, X i ω^3)/4| ≤ ε/2} = (fun ω i => X i ω) ⁻¹' OAMD.FourNodes.Match ε := by
    ext ω
    rw [Set.mem_preimage, OAMD.FourNodes.mem_Match]
    simp only [Fin.sum_univ_four, Set.mem_ofPred_eq]
  rw [hs, ← Measure.map_apply hX (OAMD.FourNodes.measurable_Match ε), hlaw]
  exact OAMD.FourNodes.four_nodes_error h0 h1

/-- The asymptotic expansion and its two leading limits. -/
theorem audit_asymptotic :
    let μ : Measure ℝ := ProbabilityTheory.cond volume (Set.Icc (-1) 1)
    let P : ℝ → ℝ := fun ε => ((Measure.pi fun _ : Fin 4 => μ)
      {x : Fin 4 → ℝ | ∀ k ∈ Finset.Icc 1 3,
        |(∑ i, x i ^ k)/4 - ∫ z, z^k ∂μ| ≤ ε/√4}).toReal
    ((fun ε => P ε - 3*ε^3*(Real.log (1/ε) + Real.log (2/√3) + 3/2))
      =O[𝓝[>] 0] fun ε => ε^4*Real.log (1/ε)) ∧
    Tendsto (fun ε => P ε/(3*ε^3) - Real.log (1/ε)) (𝓝[>] 0) (𝓝 (Real.log (2/√3) + 3/2)) ∧
    Tendsto (fun ε => P ε/(ε^3*Real.log (1/ε))) (𝓝[>] 0) (𝓝 3) ∧
    Tendsto (fun ε => P ε/ε^3) (𝓝[>] 0) atTop :=
  ⟨OAMD.FourNodes.four_nodes_isBigO, OAMD.FourNodes.four_nodes_limit, OAMD.FourNodes.four_nodes_leading,
    OAMD.FourNodes.four_nodes_unbounded⟩

/-- The lower bound is positive, so the bounds are not vacuous. -/
theorem audit_positive (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1/100) :
    0 < 3*ε^3*(1-25*ε)^2*(Real.log (1/ε) + Real.log (2/√3) + 3/2) := by
  have h2 : 0 < Real.log (1/ε) + Real.log (2/√3) + 3/2 := OAMD.FourNodes.lam_pos h0 h1
  have h3 : 0 < 1 - 25*ε := by linarith
  positivity

#print axioms audit_bounds
#print axioms audit_positive
#print axioms audit_volume
#print axioms audit_random
#print axioms audit_asymptotic
