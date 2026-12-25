import Main
open MeasureTheory Set

/-! The statements below are written out from scratch. They use no definition of this study.

`a j ≥ 0` are the coefficients, `h j t ≤ t` the delayed arguments. All equations are normalised by
`∑ j, a j t = 1`. A solution is given in integrated form. -/

/-- Stability side. For `n ≥ 4` and `M < 1/(n-1)` there are constants `K` and `ν > 0`, depending only
on `n`, `M` and the largest delay `D`, that bound every solution of every such equation. -/
example (n : ℕ) (hn : 4 ≤ n) (M : ℝ) (hM0 : 0 ≤ M) (hM : M < 1 / ((n : ℝ) - 1)) (D : ℝ) :
    ∃ K ν : ℝ, 0 < ν ∧ ∀ a h : Fin n → ℝ → ℝ,
      (∀ j, Measurable (a j)) → (∀ j, Measurable (h j)) → (∀ j t, 0 ≤ a j t) →
      (∀ t, ∑ j, a j t = 1) → (∀ j t, h j t ≤ t) → (∀ j t, t - D ≤ h j t) →
      (∀ t, ∑ j, ∫ u in (h j t)..t, a j u ≤ M) →
      ∀ (t₀ B : ℝ) (x : ℝ → ℝ), Measurable x → ContinuousOn x (Ici t₀) →
        (∀ s t, t₀ ≤ s → s ≤ t → x t - x s = -∫ u in s..t, ∑ j, a j u * x (h j u)) →
        (∀ t ≤ t₀, |x t| ≤ B) →
        ∀ t, t₀ ≤ t → |x t| ≤ K * B * Real.exp (-ν * (t - t₀)) := by
  obtain ⟨K, ν, hν, hK⟩ := (OAMD.DelayConstant.best_constant n hn).1 M hM0 hM D
  exact ⟨K, ν, hν, fun a h h1 h2 h3 h4 h5 h6 h7 t₀ B x m c e b =>
    hK a h ⟨h1, h2, h3, h4, h5, h6, h7⟩ t₀ B x ⟨m, c, e⟩ b⟩

/-- Unstable side. For `n ≥ 4` and `M > 1/(n-1)` some such equation has an unbounded solution. -/
example (n : ℕ) (hn : 4 ≤ n) (M : ℝ) (hM : 1 / ((n : ℝ) - 1) < M) :
    ∃ (D : ℝ) (a h : Fin n → ℝ → ℝ) (x : ℝ → ℝ),
      (∀ j, Measurable (a j)) ∧ (∀ j, Measurable (h j)) ∧ (∀ j t, 0 ≤ a j t) ∧
      (∀ t, ∑ j, a j t = 1) ∧ (∀ j t, h j t ≤ t) ∧ (∀ j t, t - D ≤ h j t) ∧
      (∀ t, ∑ j, ∫ u in (h j t)..t, a j u ≤ M) ∧ Continuous x ∧
      (∀ s t, 0 ≤ s → s ≤ t → x t - x s = -∫ u in s..t, ∑ j, a j u * x (h j u)) ∧
      (∀ t ≤ 0, |x t| ≤ 1) ∧ ∀ C, ∃ t, 0 ≤ t ∧ C < |x t| := by
  obtain ⟨D, a, h, x, H, S, c, b, u⟩ := (OAMD.DelayConstant.best_constant n hn).2 M hM
  exact ⟨D, a, h, x, H.meas_a, H.meas_h, H.nonneg, H.sum_one, H.le, H.bdd, H.int, c, S.eq, b, u⟩

/-- The question: for every `n ≥ 2` a bound below one does not suffice. -/
example (n : ℕ) (hn : 2 ≤ n) :
    ∃ M : ℝ, 0 < M ∧ M < 1 ∧ ∃ (D : ℝ) (a h : Fin n → ℝ → ℝ) (x : ℝ → ℝ),
      (∀ j, Measurable (a j)) ∧ (∀ j, Measurable (h j)) ∧ (∀ j t, 0 ≤ a j t) ∧
      (∀ t, ∑ j, a j t = 1) ∧ (∀ j t, h j t ≤ t) ∧ (∀ j t, t - D ≤ h j t) ∧
      (∀ t, ∑ j, ∫ u in (h j t)..t, a j u ≤ M) ∧ Continuous x ∧
      (∀ s t, 0 ≤ s → s ≤ t → x t - x s = -∫ u in s..t, ∑ j, a j u * x (h j u)) ∧
      (∀ t ≤ 0, |x t| ≤ 1) ∧ ∀ C, ∃ t, 0 ≤ t ∧ C < |x t| := by
  obtain ⟨M, h0, h1, D, a, h, x, H, S, c, b, u⟩ := OAMD.DelayConstant.no_for_two_or_more n hn
  exact ⟨M, h0, h1, D, a, h, x, H.meas_a, H.meas_h, H.nonneg, H.sum_one, H.le, H.bdd, H.int, c,
    S.eq, b, u⟩

/-- The worked example: two terms, bound `4/5`, an unbounded solution. -/
example : ∃ (D : ℝ) (a h : Fin 2 → ℝ → ℝ) (x : ℝ → ℝ),
      (∀ j, Measurable (a j)) ∧ (∀ j, Measurable (h j)) ∧ (∀ j t, 0 ≤ a j t) ∧
      (∀ t, ∑ j, a j t = 1) ∧ (∀ j t, h j t ≤ t) ∧ (∀ j t, t - D ≤ h j t) ∧
      (∀ t, ∑ j, ∫ u in (h j t)..t, a j u ≤ 4 / 5) ∧ Continuous x ∧
      (∀ s t, 0 ≤ s → s ≤ t → x t - x s = -∫ u in s..t, ∑ j, a j u * x (h j u)) ∧
      (∀ t ≤ 0, |x t| ≤ 1) ∧ ∀ C, ∃ t, 0 ≤ t ∧ C < |x t| := by
  obtain ⟨D, a, h, x, H, S, c, b, u⟩ := OAMD.DelayConstant.unstable_two
  exact ⟨D, a, h, x, H.meas_a, H.meas_h, H.nonneg, H.sum_one, H.le, H.bdd, H.int, c, S.eq, b, u⟩

/-- The stability side is not about an empty class: such equations exist for all `M ≥ 0`, `D ≥ 0`,
with the solution `exp (-t)`. -/
example (n : ℕ) (hn : 1 ≤ n) (M D : ℝ) (hM : 0 ≤ M) (hD : 0 ≤ D) :
    ∃ a h : Fin n → ℝ → ℝ, (∀ j, Measurable (a j)) ∧ (∀ j, Measurable (h j)) ∧
      (∀ j t, 0 ≤ a j t) ∧ (∀ t, ∑ j, a j t = 1) ∧ (∀ j t, h j t ≤ t) ∧
      (∀ j t, t - D ≤ h j t) ∧ (∀ t, ∑ j, ∫ u in (h j t)..t, a j u ≤ M) ∧
      ∀ s t, 0 ≤ s → s ≤ t → Real.exp (-t) - Real.exp (-s) =
        -∫ u in s..t, ∑ j, a j u * Real.exp (-(h j u)) := by
  obtain ⟨a, h, H, S⟩ := OAMD.DelayConstant.class_nonempty n hn M D hM hD
  exact ⟨a, h, H.meas_a, H.meas_h, H.nonneg, H.sum_one, H.le, H.bdd, H.int, S.eq⟩

#print axioms OAMD.DelayConstant.best_constant
#print axioms OAMD.DelayConstant.unstable_two
#print axioms OAMD.DelayConstant.class_nonempty
#print axioms OAMD.DelayConstant.best_constant_isLUB
#print axioms OAMD.DelayConstant.no_for_two_or_more
#print axioms OAMD.DelayConstant.stable
#print axioms OAMD.DelayConstant.unstable
