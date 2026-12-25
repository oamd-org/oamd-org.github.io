import Main

/-! The main statements again, written without the definitions of `Main.lean`. -/

open MeasureTheory

/-- The standard normal law: density proportional to `exp (-x²/2)`, total mass one. -/
example : OAMD.EarthMover.stdNormal =
    ((volume.withDensity fun x : ℝ => ENNReal.ofReal (Real.exp (-x ^ 2 / 2))) Set.univ)⁻¹ •
      volume.withDensity fun x : ℝ => ENNReal.ofReal (Real.exp (-x ^ 2 / 2)) := rfl

/-- **Exactly when Conjecture 1 holds.** `γ` is the standard normal law and `P` is the law of
`(r x, ρ x + √(1-ρ²) z)` for independent `x, z ~ γ`. The left side of the first equation is
`eCor = eCov / min (eVar, eVar)`, with `eCov` the infimum over all plans `π` from `P` to the product of its
marginals. -/
example {r ρ : ℝ} (hr : 1 ≤ r) (h0 : ρ ≠ 0) (h1 : |ρ| < 1) (γ : Measure ℝ)
    (hγ : γ = ((volume.withDensity fun x : ℝ => ENNReal.ofReal (Real.exp (-x ^ 2 / 2))) Set.univ)⁻¹ •
      volume.withDensity fun x : ℝ => ENNReal.ofReal (Real.exp (-x ^ 2 / 2)))
    (P : Measure (ℝ × ℝ))
    (hP : P = (γ.prod γ).map fun p => (r * p.1, ρ * p.1 + √(1 - ρ ^ 2) * p.2)) :
    sInf {c : ℝ | ∃ π : Measure ((ℝ × ℝ) × (ℝ × ℝ)), π.map Prod.fst = P ∧
        π.map Prod.snd = (P.map Prod.fst).prod (P.map Prod.snd) ∧
        c = ∫ w, (|w.1.1 - w.2.1| + |w.1.2 - w.2.2|) ∂π} /
      min (∫ p, |p.1 - p.2| ∂((P.map Prod.fst).prod (P.map Prod.fst)))
        (∫ p, |p.1 - p.2| ∂((P.map Prod.snd).prod (P.map Prod.snd)))
      = √(1 - √(1 - ρ ^ 2)) ↔ 2 * r ≤ |ρ| * (1 + r ^ 2) := by
  subst hγ hP
  exact OAMD.EarthMover.conjecture_iff hr h0 h1

/-- **Equal variances: strictly smaller than conjectured.** -/
example {ρ : ℝ} (h0 : ρ ≠ 0) (h1 : |ρ| < 1) (γ : Measure ℝ)
    (hγ : γ = ((volume.withDensity fun x : ℝ => ENNReal.ofReal (Real.exp (-x ^ 2 / 2))) Set.univ)⁻¹ •
      volume.withDensity fun x : ℝ => ENNReal.ofReal (Real.exp (-x ^ 2 / 2)))
    (P : Measure (ℝ × ℝ))
    (hP : P = (γ.prod γ).map fun p => (1 * p.1, ρ * p.1 + √(1 - ρ ^ 2) * p.2)) :
    sInf {c : ℝ | ∃ π : Measure ((ℝ × ℝ) × (ℝ × ℝ)), π.map Prod.fst = P ∧
        π.map Prod.snd = (P.map Prod.fst).prod (P.map Prod.snd) ∧
        c = ∫ w, (|w.1.1 - w.2.1| + |w.1.2 - w.2.2|) ∂π} /
      min (∫ p, |p.1 - p.2| ∂((P.map Prod.fst).prod (P.map Prod.fst)))
        (∫ p, |p.1 - p.2| ∂((P.map Prod.snd).prod (P.map Prod.snd)))
      < √(1 - √(1 - ρ ^ 2)) := by
  subst hγ hP
  exact OAMD.EarthMover.eCor_lt_equal_variances h0 h1

/-- Sanity: the denominator of eCor is positive. -/
example {r ρ : ℝ} (hr : 1 ≤ r) (h1 : |ρ| < 1) :
    0 < min (OAMD.EarthMover.eVar ((OAMD.EarthMover.binormal r ρ).map Prod.fst))
      (OAMD.EarthMover.eVar ((OAMD.EarthMover.binormal r ρ).map Prod.snd)) := by
  have h : 0 < OAMD.EarthMover.eVar OAMD.EarthMover.stdNormal := by
    rw [OAMD.EarthMover.eVar_stdNormal]
    exact mul_pos (Real.sqrt_pos.2 two_pos) OAMD.EarthMover.meanAbs_pos
  rw [OAMD.EarthMover.binormal_fst, OAMD.EarthMover.binormal_snd r h1, OAMD.EarthMover.eVar_scaled (by linarith)]
  exact lt_min (mul_pos (by linarith) h) h

/-- **Below the threshold, for all `r ≥ 1`: strictly smaller than conjectured.** -/
example {r ρ : ℝ} (hr : 1 ≤ r) (h0 : ρ ≠ 0) (h1 : |ρ| < 1) (hlt : |ρ| * (1 + r ^ 2) < 2 * r) (γ : Measure ℝ)
    (hγ : γ = ((volume.withDensity fun x : ℝ => ENNReal.ofReal (Real.exp (-x ^ 2 / 2))) Set.univ)⁻¹ •
      volume.withDensity fun x : ℝ => ENNReal.ofReal (Real.exp (-x ^ 2 / 2)))
    (P : Measure (ℝ × ℝ))
    (hP : P = (γ.prod γ).map fun p => (r * p.1, ρ * p.1 + √(1 - ρ ^ 2) * p.2)) :
    sInf {c : ℝ | ∃ π : Measure ((ℝ × ℝ) × (ℝ × ℝ)), π.map Prod.fst = P ∧
        π.map Prod.snd = (P.map Prod.fst).prod (P.map Prod.snd) ∧
        c = ∫ w, (|w.1.1 - w.2.1| + |w.1.2 - w.2.2|) ∂π} /
      min (∫ p, |p.1 - p.2| ∂((P.map Prod.fst).prod (P.map Prod.fst)))
        (∫ p, |p.1 - p.2| ∂((P.map Prod.snd).prod (P.map Prod.snd)))
      < √(1 - √(1 - ρ ^ 2)) := by
  subst hγ hP
  exact OAMD.EarthMover.eCor_lt_conjecture hr h0 h1 hlt

/-- **Theorem 2, the inequality "≥".** -/
example {r ρ : ℝ} (hr : 1 ≤ r) (h0 : ρ ≠ 0) (h1 : |ρ| < 1) (γ : Measure ℝ)
    (hγ : γ = ((volume.withDensity fun x : ℝ => ENNReal.ofReal (Real.exp (-x ^ 2 / 2))) Set.univ)⁻¹ •
      volume.withDensity fun x : ℝ => ENNReal.ofReal (Real.exp (-x ^ 2 / 2)))
    (P : Measure (ℝ × ℝ))
    (hP : P = (γ.prod γ).map fun p => (r * p.1, ρ * p.1 + √(1 - ρ ^ 2) * p.2)) :
    (√(1 + r ^ 2) - √(1 + r ^ 2 - 2 * |ρ| * r)) / √2 ≤
    sInf {c : ℝ | ∃ π : Measure ((ℝ × ℝ) × (ℝ × ℝ)), π.map Prod.fst = P ∧
        π.map Prod.snd = (P.map Prod.fst).prod (P.map Prod.snd) ∧
        c = ∫ w, (|w.1.1 - w.2.1| + |w.1.2 - w.2.2|) ∂π} /
      min (∫ p, |p.1 - p.2| ∂((P.map Prod.fst).prod (P.map Prod.fst)))
        (∫ p, |p.1 - p.2| ∂((P.map Prod.snd).prod (P.map Prod.snd))) := by
  subst hγ hP
  exact OAMD.EarthMover.eCor_lower_bound hr h0 h1

/-- Sanity: the end law in the next example is the product of the two marginals. -/
example (r : ℝ) {ρ : ℝ} (h1 : |ρ| < 1) :
    ((OAMD.EarthMover.binormal r ρ).map Prod.fst).prod ((OAMD.EarthMover.binormal r ρ).map Prod.snd) =
      OAMD.EarthMover.normal2.map (OAMD.EarthMover.stretch r) := by
  rw [OAMD.EarthMover.binormal_fst, OAMD.EarthMover.binormal_snd r h1, OAMD.EarthMover.prod_marginals]

/-- Sanity: the cost of every plan in the definition of `eCov` is a convergent integral. So the infimum does
not see the value `0` that Lean gives to divergent integrals. -/
example {r ρ : ℝ} (π : Measure ((ℝ × ℝ) × (ℝ × ℝ)))
    (h1 : π.map Prod.fst = OAMD.EarthMover.binormal r ρ)
    (h2 : π.map Prod.snd = OAMD.EarthMover.normal2.map (OAMD.EarthMover.stretch r)) :
    Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => |w.1.1 - w.2.1| + |w.1.2 - w.2.2|) π := by
  simpa only [one_mul] using OAMD.EarthMover.integrable_cost (OAMD.EarthMover.finiteMean_binormal r ρ)
    (OAMD.EarthMover.finiteMean_stretch r) h1 h2 1

/-- A plan that moves all mass towards the line `y = r x` is optimal, and its cost is known. -/
example {P Q : Measure (ℝ × ℝ)}
    (hP1 : Integrable (fun p : ℝ × ℝ => p.1) P) (hP2 : Integrable (fun p : ℝ × ℝ => p.2) P)
    (hQ1 : Integrable (fun p : ℝ × ℝ => p.1) Q) (hQ2 : Integrable (fun p : ℝ × ℝ => p.2) Q)
    {r : ℝ} (hr : 0 ≤ r) (π₀ : Measure ((ℝ × ℝ) × (ℝ × ℝ)))
    (h1 : π₀.map Prod.fst = P) (h2 : π₀.map Prod.snd = Q)
    (h : ∀ᵐ w ∂π₀, (r * w.1.1 ≤ w.1.2 ∧ w.2.1 ≤ w.1.1 ∧ w.1.2 ≤ w.2.2) ∨
      (w.1.2 ≤ r * w.1.1 ∧ w.1.1 ≤ w.2.1 ∧ w.2.2 ≤ w.1.2)) :
    ∫ w, (r * |w.1.1 - w.2.1| + |w.1.2 - w.2.2|) ∂π₀
        = ∫ p, |p.2 - r * p.1| ∂Q - ∫ p, |p.2 - r * p.1| ∂P ∧
      ∀ π : Measure ((ℝ × ℝ) × (ℝ × ℝ)), π.map Prod.fst = P → π.map Prod.snd = Q →
        ∫ w, (r * |w.1.1 - w.2.1| + |w.1.2 - w.2.2|) ∂π₀
          ≤ ∫ w, (r * |w.1.1 - w.2.1| + |w.1.2 - w.2.2|) ∂π :=
  OAMD.EarthMover.toward_optimal ⟨hP1, hP2⟩ ⟨hQ1, hQ2⟩ hr π₀ h1 h2 h

#print axioms OAMD.EarthMover.conjecture_iff
#print axioms OAMD.EarthMover.eCor_lt_conjecture
#print axioms OAMD.EarthMover.eCor_lt_equal_variances
#print axioms OAMD.EarthMover.eCor_lower_bound
#print axioms OAMD.EarthMover.toward_optimal
