import Main

open Filter Topology

/-- For every condition number `L/μ ≥ 9 + 4√5` and every `δ > 0` there is one function of one real variable with
minimiser `0` such that Polyak's tuning started at rest at **any** `c` with `|c| ≥ δ` does not converge.
Here `x 0` is `x₋₁` and `x 1` is `x₀`; "at rest" means `x 1 = x 0`. -/
theorem audit_far_starts (μ L δ : ℝ) (hμ : 0 < μ) (hκ : 9 + 4 * √5 ≤ L / μ) (hδ : 0 < δ) :
    ∃ f : ℝ → ℝ, Differentiable ℝ f ∧
      ConvexOn ℝ Set.univ (fun x => f x - μ / 2 * x ^ 2) ∧
      (∀ x y, |deriv f x - deriv f y| ≤ L * |x - y|) ∧ (∀ z, deriv f z = 0 ↔ z = 0) ∧
      ∀ c, δ ≤ |c| → ∀ x : ℕ → ℝ, x 0 = c → x 1 = c →
        (∀ n, x (n + 2) = x (n + 1) - 4 / (√L + √μ) ^ 2 * deriv f (x (n + 1))
          + ((√L - √μ) / (√L + √μ)) ^ 2 * (x (n + 1) - x n)) →
        ¬ ∃ z, Tendsto x atTop (𝓝 z) := by
  obtain ⟨f, hf, crit, H⟩ := OAMD.HeavyBallFarStarts.far_starts_fail hμ hκ hδ
  exact ⟨f, hf.diff, hf.strong, hf.smooth, crit, fun c hc x h0 h1 hx =>
    H x hx (h1.trans h0.symm) (h0 ▸ hc)⟩

/-- Let `u` be the fourth root of `(1+√17)/2`. For `L/μ ≥ ((u+1)/(u-1))²` there is one function with minimiser `0`
for which **every** start at rest other than `0` fails. Strictly above this number all these runs are unbounded. -/
theorem audit_every_start (μ L u : ℝ) (hμ : 0 < μ) (hu : 1 < u) (h4 : u ^ 4 = (1 + √17) / 2)
    (hκ : ((u + 1) / (u - 1)) ^ 2 ≤ L / μ) :
    ∃ f : ℝ → ℝ, Differentiable ℝ f ∧
      ConvexOn ℝ Set.univ (fun x => f x - μ / 2 * x ^ 2) ∧
      (∀ x y, |deriv f x - deriv f y| ≤ L * |x - y|) ∧ (∀ z, deriv f z = 0 ↔ z = 0) ∧
      ∀ c, c ≠ 0 → ∀ x : ℕ → ℝ, x 0 = c → x 1 = c →
        (∀ n, x (n + 2) = x (n + 1) - 4 / (√L + √μ) ^ 2 * deriv f (x (n + 1))
          + ((√L - √μ) / (√L + √μ)) ^ 2 * (x (n + 1) - x n)) →
        (¬ ∃ z, Tendsto x atTop (𝓝 z)) ∧
        (((u + 1) / (u - 1)) ^ 2 < L / μ → ∀ C, ∃ n, C < x n) := by
  obtain ⟨f, hf, crit, H⟩ := OAMD.HeavyBallFarStarts.every_start hμ hu h4 hκ
  exact ⟨f, hf.diff, hf.strong, hf.smooth, crit, fun c hc x h0 h1 hx =>
    H x hx (h1.trans h0.symm) (h0 ▸ hc)⟩

/-- Such a `u` exists, and the number `((u+1)/(u-1))²` lies between `73.00` and `73.01`. -/
theorem audit_kappa : ∃ u : ℝ, 1 < u ∧ u ^ 4 = (1 + √17) / 2 ∧
    7300 / 100 < ((u + 1) / (u - 1)) ^ 2 ∧ ((u + 1) / (u - 1)) ^ 2 < 7301 / 100 := by
  have a1 : (41231 / 10000 : ℝ) < √17 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have a2 : √17 < (412311 / 100000 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  obtain ⟨u, hu, h4⟩ : ∃ u ∈ Set.Icc (1:ℝ) 2, u ^ 4 = (1 + √17) / 2 :=
    intermediate_value_Icc (by norm_num) (f := fun u : ℝ => u ^ 4) (by fun_prop)
      ⟨by norm_num; linarith, by norm_num; linarith⟩
  have u0 : 0 ≤ u := by linarith [hu.1]
  have b1 : (1265095 / 1000000 : ℝ) < u := by
    refine lt_of_pow_lt_pow_left₀ 4 u0 ?_
    rw [h4]; norm_num; linarith
  have b2 : u < (1265110 / 1000000 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 4 (by norm_num) ?_
    rw [h4]; norm_num; linarith
  have u1 : 0 < u - 1 := by linarith
  refine ⟨u, by linarith, h4, ?_, ?_⟩
  · rw [div_pow, lt_div_iff₀ (by positivity)]
    nlinarith [mul_pos u1 (sub_pos.2 b2)]
  · rw [div_pow, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos (sub_pos.2 b1) (sub_pos.2 b1)]

/-- For `L/μ ≤ 9 + 4√5` every run is bounded, for every function of the class and any two starting values. -/
theorem audit_bounded (μ L : ℝ) (hμ : 0 < μ) (hL : μ < L) (hκ : L / μ ≤ 9 + 4 * √5)
    (f : ℝ → ℝ) (hd : Differentiable ℝ f)
    (hc : ConvexOn ℝ Set.univ (fun x => f x - μ / 2 * x ^ 2))
    (hs : ∀ x y, |deriv f x - deriv f y| ≤ L * |x - y|)
    (x : ℕ → ℝ) (hx : ∀ n, x (n + 2) = x (n + 1) - 4 / (√L + √μ) ^ 2 * deriv f (x (n + 1))
          + ((√L - √μ) / (√L + √μ)) ^ 2 * (x (n + 1) - x n)) :
    ∃ C, ∀ n, |x n| ≤ C :=
  OAMD.HeavyBallFarStarts.runs_bounded hμ hL hκ ⟨hd, hc, hs⟩ hx

/-- Sanity check: runs from rest exist, for every function and every starting point. -/
theorem audit_run (μ L : ℝ) (f : ℝ → ℝ) (c : ℝ) :
    ∃ x : ℕ → ℝ, x 0 = c ∧ x 1 = c ∧
      ∀ n, x (n + 2) = x (n + 1) - 4 / (√L + √μ) ^ 2 * deriv f (x (n + 1))
          + ((√L - √μ) / (√L + √μ)) ^ 2 * (x (n + 1) - x n) := by
  obtain ⟨x, hx, h1, h0⟩ := OAMD.HeavyBallFarStarts.exists_run μ L f c
  exact ⟨x, h0, h1.trans h0, hx⟩

#print axioms audit_far_starts
#print axioms audit_every_start
#print axioms audit_kappa
#print axioms audit_bounded
#print axioms audit_run
