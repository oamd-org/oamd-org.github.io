import Main

open Filter Topology

/-- Open question of arXiv:2611.12310 (App. "Polyak's tuning from rest"), answered: for every
condition number `L/μ ≥ 9 + 4√5` Polyak's tuning started at rest (`x₋₁ = x₀`, here `x 1 = x 0`)
fails to converge on some function of one real variable. The run approaches a genuine three-cycle. -/
theorem audit_fails (μ L : ℝ) (hμ : 0 < μ) (hκ : 9 + 4 * √5 ≤ L / μ) :
    ∃ f : ℝ → ℝ, Differentiable ℝ f ∧
      ConvexOn ℝ Set.univ (fun x => f x - μ / 2 * x ^ 2) ∧
      (∀ x y, |deriv f x - deriv f y| ≤ L * |x - y|) ∧
      ∃ x : ℕ → ℝ, x 1 = x 0 ∧
        (∀ n, x (n + 2) = x (n + 1) - 4 / (√L + √μ) ^ 2 * deriv f (x (n + 1))
          + ((√L - √μ) / (√L + √μ)) ^ 2 * (x (n + 1) - x n)) ∧
        ∃ a b c, a < b ∧ b < c ∧ Tendsto (fun k => x (3 * k + 1)) atTop (𝓝 c) ∧
          Tendsto (fun k => x (3 * k + 2)) atTop (𝓝 a) ∧
          Tendsto (fun k => x (3 * k + 3)) atTop (𝓝 b) := by
  obtain ⟨f, x, hf, hx, hr, h⟩ := OAMD.HeavyBallRest.fails_from_rest hμ hκ
  exact ⟨f, hf.diff, hf.strong, hf.smooth, x, hr, hx, h⟩

/-- Below the threshold every run, from any pair of starting points, converges to the critical point. -/
theorem audit_converges (μ L : ℝ) (hμ : 0 < μ) (hL : μ < L) (hκ : L / μ < 9 + 4 * √5)
    (f : ℝ → ℝ) (hd : Differentiable ℝ f)
    (hc : ConvexOn ℝ Set.univ (fun x => f x - μ / 2 * x ^ 2))
    (hs : ∀ x y, |deriv f x - deriv f y| ≤ L * |x - y|)
    (x : ℕ → ℝ) (hx : ∀ n, x (n + 2) = x (n + 1) - 4 / (√L + √μ) ^ 2 * deriv f (x (n + 1))
          + ((√L - √μ) / (√L + √μ)) ^ 2 * (x (n + 1) - x n)) :
    ∃ z, deriv f z = 0 ∧ Tendsto x atTop (𝓝 z) :=
  OAMD.HeavyBallRest.converges hμ hL hκ ⟨hd, hc, hs⟩ hx

/-- The sharp dichotomy for functions of one variable, started at rest. -/
theorem audit_iff (μ L : ℝ) (hμ : 0 < μ) (hL : μ < L) :
    (∀ f : ℝ → ℝ, Differentiable ℝ f →
      ConvexOn ℝ Set.univ (fun x => f x - μ / 2 * x ^ 2) →
      (∀ x y, |deriv f x - deriv f y| ≤ L * |x - y|) →
      ∀ x : ℕ → ℝ, x 1 = x 0 →
        (∀ n, x (n + 2) = x (n + 1) - 4 / (√L + √μ) ^ 2 * deriv f (x (n + 1))
          + ((√L - √μ) / (√L + √μ)) ^ 2 * (x (n + 1) - x n)) →
        ∃ z, Tendsto x atTop (𝓝 z)) ↔ L / μ < 9 + 4 * √5 := by
  rw [← OAMD.HeavyBallRest.rest_convergence_iff hμ hL]
  exact ⟨fun H f x hf hx hr => H f hf.diff hf.strong hf.smooth x hr hx,
    fun H f hd hc hs x hr hx => H f x ⟨hd, hc, hs⟩ hx hr⟩

/-- Sanity check: the class of functions is not empty, for any `0 < μ ≤ L`. -/
theorem audit_nonempty (μ L : ℝ) (hμ : 0 < μ) (hL : μ ≤ L) :
    ∃ f : ℝ → ℝ, Differentiable ℝ f ∧ ConvexOn ℝ Set.univ (fun x => f x - μ / 2 * x ^ 2) ∧
      ∀ x y, |deriv f x - deriv f y| ≤ L * |x - y| :=
  let h := OAMD.HeavyBallRest.quad_inClass hμ hL
  ⟨_, h.diff, h.strong, h.smooth⟩

#print axioms audit_nonempty
#print axioms audit_fails
#print axioms audit_converges
#print axioms audit_iff
