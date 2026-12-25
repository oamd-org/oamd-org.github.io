import Main
/-! Independent restatement: only Mathlib notions appear in the first four statements below. The last two, `audit_cube` and `audit_hexagon`, use `OAMD.Linhart.Regular`. -/
open Real MeasureTheory
open scoped RealInnerProductSpace

/-- Linhart's conjecture with uniqueness.
`μ` is a uniform distribution on the unit sphere of `ℝ^d`: a probability measure on the sphere that no linear isometry changes.
`W w x` is the width in direction `x` of the zonotope spanned by `w 1, …, w n`.
`Reg w` says that the zonotope is regular in the sense of Linhart: equal positive lengths, a eutactic star, equal angles.
The mean widths are assumed to be equal. -/
theorem audit_linhart {d n : ℕ} (hd : 2 ≤ d) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (hprob : IsProbabilityMeasure μ) (hsphere : ∀ᵐ x ∂μ, ‖x‖ = 1)
    (hinv : ∀ f : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), μ.map f = μ)
    (W : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hW : ∀ w x, W w x
      = sSup ((fun y => ⟪y, x⟫) '' {y | ∃ t : Fin n → ℝ, (∀ i, t i ∈ Set.Icc (0:ℝ) 1) ∧ y = ∑ i, t i • w i})
      - sInf ((fun y => ⟪y, x⟫) '' {y | ∃ t : Fin n → ℝ, (∀ i, t i ∈ Set.Icc (0:ℝ) 1) ∧ y = ∑ i, t i • w i}))
    (Reg : (Fin n → EuclideanSpace ℝ (Fin d)) → Prop)
    (hReg : ∀ w, Reg w ↔ (∃ l : ℝ, 0 < l ∧ ∀ i, ‖w i‖ = l) ∧
      (∃ c : ℝ, ∀ k l : Fin d, ∑ i, w i k * w i l = if k = l then c else 0) ∧
      (∃ r : ℝ, ∀ i j, i ≠ j → |⟪w i, w j⟫| = r))
    (u v : Fin n → EuclideanSpace ℝ (Fin d)) (hu : Reg u)
    (hmean : ∫ x, W v x ∂μ = ∫ x, W u x ∂μ) :
    ∫ x, (W u x - ∫ y, W u y ∂μ)^2 ∂μ ≤ ∫ x, (W v x - ∫ y, W v y ∂μ)^2 ∂μ ∧
    (∫ x, (W v x - ∫ y, W v y ∂μ)^2 ∂μ = ∫ x, (W u x - ∫ y, W u y ∂μ)^2 ∂μ ↔ Reg v) := by
  have e : W = fun w x => OAMD.Linhart.width (OAMD.Linhart.zonotope w) x := by
    funext w x; exact hW w x
  have r : ∀ w, Reg w ↔ OAMD.Linhart.Regular w := fun w =>
    (hReg w).trans ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.length, h.eutactic, h.angle⟩⟩
  subst e
  rw [r v]
  exact OAMD.Linhart.linhart_mean_width hd ⟨hprob, hsphere, hinv⟩ u v ((r u).1 hu) hmean

/-- The mean width is a positive constant times the sum of the lengths, so equal mean width means equal total length. -/
theorem audit_mean_width {d : ℕ} (hd : 0 < d) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (hprob : IsProbabilityMeasure μ) (hsphere : ∀ᵐ x ∂μ, ‖x‖ = 1)
    (hinv : ∀ f : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), μ.map f = μ) :
    ∃ m : ℝ, 0 < m ∧ ∀ (n : ℕ) (u : Fin n → EuclideanSpace ℝ (Fin d)), ∫ x, ∑ i, |⟪u i, x⟫| ∂μ = m * ∑ i, ‖u i‖ := by
  obtain ⟨m, h0, h⟩ := OAMD.Linhart.mean_width hd ⟨hprob, hsphere, hinv⟩
  refine ⟨m, h0, fun n u => ?_⟩
  rw [← h u]
  simp only [OAMD.Linhart.width_zonotope]

/-- The bound for the mean square of the width, for all `n ≥ d ≥ 2`. Here `R = (n-d)/(d(n-1))`. -/
theorem audit_bound {d n : ℕ} (hd : 2 ≤ d) (hn : d ≤ n) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (hprob : IsProbabilityMeasure μ) (hsphere : ∀ᵐ x ∂μ, ‖x‖ = 1)
    (hinv : ∀ f : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), μ.map f = μ)
    (R : ℝ) (hR : R = ((n:ℝ) - d) / (d * (n - 1)))
    (u : Fin n → EuclideanSpace ℝ (Fin d)) (hu : 0 < ∑ i, ‖u i‖) :
    2/(π*d) * ((∑ i, ‖u i‖)^2 * ((1 - 1/n) * (√(1 - √R^2) + √R * arcsin √R) + π/2/n))
      ≤ ∫ x, (∑ i, |⟪u i, x⟫|)^2 ∂μ ∧
    (∫ x, (∑ i, |⟪u i, x⟫|)^2 ∂μ
      = 2/(π*d) * ((∑ i, ‖u i‖)^2 * ((1 - 1/n) * (√(1 - √R^2) + √R * arcsin √R) + π/2/n)) ↔
      (∃ l : ℝ, 0 < l ∧ ∀ i, ‖u i‖ = l) ∧
      (∃ c : ℝ, ∀ k l : Fin d, ∑ i, u i k * u i l = if k = l then c else 0) ∧
      (∃ r : ℝ, ∀ i j, i ≠ j → |⟪u i, u j⟫| = r)) := by
  subst hR
  have H := OAMD.Linhart.mean_square_bound hd hn ⟨hprob, hsphere, hinv⟩ u hu
  simp only [OAMD.Linhart.width_zonotope] at H
  exact ⟨H.1, H.2.trans ⟨fun h => ⟨h.length, h.eutactic, h.angle⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩⟩

/-- A uniform distribution on the sphere exists in every dimension `d ≥ 1`, so the hypotheses on `μ` are not contradictory. -/
theorem audit_exists_uniform {d : ℕ} (hd : 0 < d) : ∃ μ : Measure (EuclideanSpace ℝ (Fin d)),
    IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, ‖x‖ = 1) ∧
    ∀ f : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), μ.map f = μ := by
  obtain ⟨μ, h⟩ := OAMD.Linhart.exists_uniform hd
  exact ⟨μ, h.prob, h.sphere, h.invariant⟩

/-- Regular systems exist: the edges of the cube, with `n = d`. -/
theorem audit_cube (d : ℕ) : OAMD.Linhart.Regular (fun i : Fin d => (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin d))) :=
  OAMD.Linhart.regular_cube d

/-- Regular systems with `n > d` exist: the three directions of the regular hexagon. -/
theorem audit_hexagon : OAMD.Linhart.Regular
    (![!₂[1, 0], !₂[1/2, √3/2], !₂[-(1/2), √3/2]] : Fin 3 → EuclideanSpace ℝ (Fin 2)) := by
  have h3 : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
  refine ⟨⟨1, one_pos, fun i => ?_⟩, ⟨3/2, fun k l => ?_⟩, ⟨1/2, fun i j hij => ?_⟩⟩
  · have : ∀ x : EuclideanSpace ℝ (Fin 2), x 0 * x 0 + x 1 * x 1 = 1 → ‖x‖ = 1 := fun x hx => by
      have : ‖x‖^2 = 1 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sq, sq]; exact hx
      nlinarith [norm_nonneg x]
    apply this
    fin_cases i <;> simp <;> nlinarith
  · rw [Fin.sum_univ_three]
    fin_cases k <;> fin_cases l <;> simp <;> nlinarith
  · rw [OAMD.Linhart.inner_eq_sum, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp <;> rw [abs_eq (by norm_num)] <;> first | (left; nlinarith) | (right; nlinarith))

#print axioms audit_linhart
#print axioms audit_mean_width
#print axioms audit_bound
#print axioms audit_exists_uniform
#print axioms audit_cube
#print axioms audit_hexagon
