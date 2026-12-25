import Main
open Metric

/-- The full statement, written out without any definition of the study. -/
example (a : ℝ) (ha : a ≤ 0) (n : ℕ) (hn : 1 ≤ n) :
    {c : ℂ | ∃ (f : ℂ → ℂ) (p : FormalMultilinearSeries ℂ ℂ ℂ),
      (DifferentiableOn ℂ f (ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
       (∀ z ∈ ball (0:ℂ) 1, deriv f z ≠ 0) ∧
       (∀ z ∈ ball (0:ℂ) 1, z ≠ 0 → f z ≠ 0 ∧ 0 <
          ((1-(a:ℂ))*(z*deriv f z/f z) + (a:ℂ)*(1+z*deriv (deriv f) z/deriv f z)).re)) ∧
      HasFPowerSeriesAt f p 0 ∧ (∀ k, 2 ≤ k → k ≤ n → p.coeff k = 0) ∧ p.coeff (n+1) = c}
      = closedBall 0 (2/((n:ℝ)*max 1 |1+(n:ℝ)*a|)) :=
  OAMD.Gap.coefficientDisk a ha n hn

/-- Two functions with the same coefficient on the boundary circle agree on the disk. -/
example (a : ℝ) (ha : a ≤ 0) (n : ℕ) (hn : 1 ≤ n) (f g : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
       (∀ z ∈ ball (0:ℂ) 1, deriv f z ≠ 0) ∧
       (∀ z ∈ ball (0:ℂ) 1, z ≠ 0 → f z ≠ 0 ∧ 0 <
          ((1-(a:ℂ))*(z*deriv f z/f z) + (a:ℂ)*(1+z*deriv (deriv f) z/deriv f z)).re))
    (hg : DifferentiableOn ℂ g (ball 0 1) ∧ g 0 = 0 ∧ deriv g 0 = 1 ∧
       (∀ z ∈ ball (0:ℂ) 1, deriv g z ≠ 0) ∧
       (∀ z ∈ ball (0:ℂ) 1, z ≠ 0 → g z ≠ 0 ∧ 0 <
          ((1-(a:ℂ))*(z*deriv g z/g z) + (a:ℂ)*(1+z*deriv (deriv g) z/deriv g z)).re))
    (p q : FormalMultilinearSeries ℂ ℂ ℂ)
    (hp : HasFPowerSeriesAt f p 0) (hq : HasFPowerSeriesAt g q 0)
    (gp : ∀ k, 2 ≤ k → k ≤ n → p.coeff k = 0) (gq : ∀ k, 2 ≤ k → k ≤ n → q.coeff k = 0)
    (e : p.coeff (n+1) = q.coeff (n+1))
    (top : ‖p.coeff (n+1)‖ = 2/((n:ℝ)*max 1 |1+(n:ℝ)*a|)) :
    ∀ z ∈ ball (0:ℂ) 1, f z = g z :=
  fun _ hz => OAMD.Gap.unique a ha n hn hf hg hp hq gp gq e top hz

/-- The case `n = 2`, `a < -1`. -/
example (a : ℝ) (ha : a < -1) :
    IsGreatest {v : ℝ | ∃ (f : ℂ → ℂ) (p : FormalMultilinearSeries ℂ ℂ ℂ),
      (DifferentiableOn ℂ f (ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
       (∀ z ∈ ball (0:ℂ) 1, deriv f z ≠ 0) ∧
       (∀ z ∈ ball (0:ℂ) 1, z ≠ 0 → f z ≠ 0 ∧ 0 <
          ((1-(a:ℂ))*(z*deriv f z/f z) + (a:ℂ)*(1+z*deriv (deriv f) z/deriv f z)).re)) ∧
      HasFPowerSeriesAt f p 0 ∧ p.coeff 2 = 0 ∧ v = ‖p.coeff 3‖} (1/|2*a+1|) :=
  OAMD.Gap.hypothesis a ha

/-- Numerical instances: `a = -3/2`, `n = 2` gives radius `1/2`; at the resonance
`a = -1/2`, `n = 2` the radius is `1`; at the threshold `a = -2`, `n = 1` it is `2`. -/
example : OAMD.Gap.values (-3/2) 2 = closedBall 0 (1/2) := by
  rw [OAMD.Gap.coefficientDisk _ (by norm_num) 2 (by norm_num)]
  norm_num [abs_of_neg]
example : OAMD.Gap.values (-1/2) 2 = closedBall 0 1 := by
  rw [OAMD.Gap.coefficientDisk _ (by norm_num) 2 (by norm_num)]
  norm_num
example : OAMD.Gap.values (-2) 1 = closedBall 0 2 := by
  rw [OAMD.Gap.coefficientDisk _ (by norm_num) 1 (by norm_num)]
  norm_num [abs_of_neg]

#print axioms OAMD.Gap.coefficientDisk
#print axioms OAMD.Gap.unique
#print axioms OAMD.Gap.hypothesis
