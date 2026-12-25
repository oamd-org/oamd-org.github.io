import Main
open Metric

example (a : ℝ) (ha : a ≤ 0) :
    let t := -1-a
    let C := 3*t^3*(3*t+2)
    let F := 12*t^3*(t+1)
    let G := (t+2)*(7*t^3-16*t^2-28*t-8) + 2*t^2*(7*t^2+4*t-2)
             + 4*t^2*(2*t+1)^2 - C
    let u := if 2*G ≤ F then 1 else F/(2*G)
    IsGreatest {v : ℝ | ∃ (f : ℂ → ℂ) (p : FormalMultilinearSeries ℂ ℂ ℂ),
      (DifferentiableOn ℂ f (ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
       (∀ z ∈ ball (0:ℂ) 1, deriv f z ≠ 0) ∧
       (∀ z ∈ ball (0:ℂ) 1, z ≠ 0 → f z ≠ 0 ∧ 0 <
          ((1-(a:ℂ))*(z*deriv f z/f z) + (a:ℂ)*(1+z*deriv (deriv f) z/deriv f z)).re)) ∧
      HasFPowerSeriesAt f p 0 ∧ v = ‖p.coeff 2*p.coeff 4-p.coeff 3^2‖}
      (if -2 ≤ a then 1 else (C+F*u-G*u^2)/(C*(2*t+1)^2)) :=
  OAMD.Complete.allNegative a ha

example (t : ℝ) (ht : 1 ≤ t) :
    IsGreatest (OAMD.Schur.actual (-1-t))
      (OAMD.Outer.M t (OAMD.Outer.opt t)/OAMD.Outer.D t) := OAMD.Complete.sharp t ht

example : IsGreatest (OAMD.Schur.actual (-3)) (1/16) := by
  have h := OAMD.Complete.sharp 2 (by norm_num)
  rw [OAMD.Outer.examples.2.2.2,show (-1:ℝ)-2 = -3 by norm_num] at h
  exact h

example : IsGreatest (OAMD.Schur.actual (-2)) 1 := by
  simpa using OAMD.Complete.allNegative (-2) (by norm_num)

example : IsGreatest (OAMD.Schur.actual (-1/2)) 1 := by
  have h := OAMD.Complete.allNegative (-1/2) (by norm_num)
  rw [ite_eq_left (by norm_num : (-2:ℝ) ≤ -1/2)] at h
  exact h
