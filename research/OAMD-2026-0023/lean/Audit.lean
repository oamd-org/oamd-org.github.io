import Main
open Metric

/-! The statements below use Mathlib only, and no definition of this study. -/

/-- Case `n = 2`: `z / √(1 - z²)` is `1/2`-convex. -/
example : let f : ℂ → ℂ := fun z => z / (1 - z ^ 2) ^ (1 / 2 : ℂ)
    DifferentiableOn ℂ f (ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
    (∀ z ∈ ball (0:ℂ) 1, z ≠ 0 → f z ≠ 0) ∧ (∀ z ∈ ball (0:ℂ) 1, deriv f z ≠ 0) ∧
    ∀ z ∈ ball (0:ℂ) 1, z ≠ 0 →
      0 < ((1 - ((1 / 2 : ℝ) : ℂ)) * (z * deriv f z / f z)
        + ((1 / 2 : ℝ) : ℂ) * (1 + z * deriv (deriv f) z / deriv f z)).re :=
  OAMD.SchwarzianNorm.simple_mem

/-- Its Schwarzian norm is exactly `3`. The conjectured supremum for `n = 2` is `5/2`. -/
example : let f : ℂ → ℂ := fun z => z / (1 - z ^ 2) ^ (1 / 2 : ℂ)
    IsGreatest {x : ℝ | ∃ z ∈ ball (0:ℂ) 1, x = ‖deriv (fun w => deriv (deriv f) w / deriv f w) z
      - (1 / 2) * (deriv (deriv f) z / deriv f z) ^ 2‖ * (1 - ‖z‖ ^ 2) ^ 2} 3 ∧
    (2 * (3 - 1 / 2) * (1 - 1 / 2) : ℝ) = 5 / 2 :=
  ⟨OAMD.SchwarzianNorm.simple_norm, by norm_num⟩

/-- For every `n ≥ 1` some `1/n`-convex function exceeds the conjectured value at a point. -/
example (n : ℕ) (hn : 1 ≤ n) : ∃ f : ℂ → ℂ,
    (DifferentiableOn ℂ f (ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
     (∀ z ∈ ball (0:ℂ) 1, z ≠ 0 → f z ≠ 0) ∧ (∀ z ∈ ball (0:ℂ) 1, deriv f z ≠ 0) ∧
     ∀ z ∈ ball (0:ℂ) 1, z ≠ 0 →
       0 < ((1 - ((1 / (n:ℝ) : ℝ) : ℂ)) * (z * deriv f z / f z)
         + ((1 / (n:ℝ) : ℝ) : ℂ) * (1 + z * deriv (deriv f) z / deriv f z)).re) ∧
    ∃ z ∈ ball (0:ℂ) 1, 2 * (3 - 1 / (n:ℝ)) * (1 - 1 / (n:ℝ)) <
      ‖deriv (fun w => deriv (deriv f) w / deriv f w) z
        - (1 / 2) * (deriv (deriv f) z / deriv f z) ^ 2‖ * (1 - ‖z‖ ^ 2) ^ 2 :=
  OAMD.SchwarzianNorm.exceeds n hn

/-- The conjectured number is not the least upper bound over the class. -/
example (n : ℕ) (hn : 1 ≤ n) : ¬ IsLUB
    {x : ℝ | ∃ f : ℂ → ℂ,
      (DifferentiableOn ℂ f (ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
       (∀ z ∈ ball (0:ℂ) 1, z ≠ 0 → f z ≠ 0) ∧ (∀ z ∈ ball (0:ℂ) 1, deriv f z ≠ 0) ∧
       ∀ z ∈ ball (0:ℂ) 1, z ≠ 0 →
         0 < ((1 - ((1 / (n:ℝ) : ℝ) : ℂ)) * (z * deriv f z / f z)
           + ((1 / (n:ℝ) : ℝ) : ℂ) * (1 + z * deriv (deriv f) z / deriv f z)).re) ∧
      ∃ z ∈ ball (0:ℂ) 1, x = ‖deriv (fun w => deriv (deriv f) w / deriv f w) z
        - (1 / 2) * (deriv (deriv f) z / deriv f z) ^ 2‖ * (1 - ‖z‖ ^ 2) ^ 2}
    (2 * (3 - 1 / (n:ℝ)) * (1 - 1 / (n:ℝ))) :=
  OAMD.SchwarzianNorm.conjecture_false n hn

#print axioms OAMD.SchwarzianNorm.simple_mem
#print axioms OAMD.SchwarzianNorm.simple_norm
#print axioms OAMD.SchwarzianNorm.exceeds
#print axioms OAMD.SchwarzianNorm.conjecture_false
