import Main
open Metric

/-! The claims of the study, restated with Mathlib notions only. No definition of `Main` occurs in
the statements. The number `p` is a positive integer. "`F` has the form `1 + F_p z^p + ⋯`" is written
as `F z = 1 + z^p * G z` with `G` analytic on the unit disk, so that `F_p = G 0`. In the same way
"`f` has the form `z + O(z^(p+1))`" is written as `f z = z + z^(p+1) * H z`. -/

/-- Theorem A, (i) and (iii): every `F` of the class `C_p` comes from some `f` in `M_a^p`
exactly when `a ≤ -2/p` or `0 ≤ a`. -/
example (p : ℕ) (hp : p ≠ 0) (a : ℝ) :
    (∀ F : ℂ → ℂ,
      ((∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧ ∀ z ∈ ball (0:ℂ) 1, F z = 1+z^p*G z) ∧
        ∀ z ∈ ball (0:ℂ) 1, 0 < (F z).re) →
      ∃ f : ℂ → ℂ, ((DifferentiableOn ℂ f (ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
          (∀ z ∈ ball (0:ℂ) 1, deriv f z ≠ 0) ∧
          (∀ z ∈ ball (0:ℂ) 1, z ≠ 0 → f z ≠ 0 ∧ 0 <
            ((1-(a:ℂ))*(z*deriv f z/f z) + (a:ℂ)*(1+z*deriv (deriv f) z/deriv f z)).re)) ∧
          ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 1) ∧
            ∀ z ∈ ball (0:ℂ) 1, f z = z+z^(p+1)*H z) ∧
        ∀ z ∈ ball (0:ℂ) 1, z ≠ 0 →
          (1-(a:ℂ))*(z*deriv f z/f z) + (a:ℂ)*(1+z*deriv (deriv f) z/deriv f z) = F z) ↔
    a ≤ -2/p ∨ 0 ≤ a :=
  OAMD.Gap.gapImage hp a

/-- Theorem A, (i) and (ii): the same when `f` may be any function of `M_a`. -/
example (p : ℕ) (hp : p ≠ 0) (a : ℝ) :
    (∀ F : ℂ → ℂ,
      ((∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧ ∀ z ∈ ball (0:ℂ) 1, F z = 1+z^p*G z) ∧
        ∀ z ∈ ball (0:ℂ) 1, 0 < (F z).re) →
      ∃ f : ℂ → ℂ, (DifferentiableOn ℂ f (ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
          (∀ z ∈ ball (0:ℂ) 1, deriv f z ≠ 0) ∧
          (∀ z ∈ ball (0:ℂ) 1, z ≠ 0 → f z ≠ 0 ∧ 0 <
            ((1-(a:ℂ))*(z*deriv f z/f z) + (a:ℂ)*(1+z*deriv (deriv f) z/deriv f z)).re)) ∧
        ∀ z ∈ ball (0:ℂ) 1, z ≠ 0 →
          (1-(a:ℂ))*(z*deriv f z/f z) + (a:ℂ)*(1+z*deriv (deriv f) z/deriv f z) = F z) ↔
    a ≤ -2/p ∨ 0 ≤ a :=
  OAMD.Gap.gapInside hp a

/-- The other inclusion in Theorem A (iii): for `f` in `M_a^p` the expression is in `C_p`. -/
example (p : ℕ) (hp : p ≠ 0) (a : ℝ) (f : ℂ → ℂ)
    (hf : (DifferentiableOn ℂ f (ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
          (∀ z ∈ ball (0:ℂ) 1, deriv f z ≠ 0) ∧
          (∀ z ∈ ball (0:ℂ) 1, z ≠ 0 → f z ≠ 0 ∧ 0 <
            ((1-(a:ℂ))*(z*deriv f z/f z) + (a:ℂ)*(1+z*deriv (deriv f) z/deriv f z)).re)) ∧
          ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 1) ∧
            ∀ z ∈ ball (0:ℂ) 1, f z = z+z^(p+1)*H z) :
    ∃ F : ℂ → ℂ,
      ((∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧ ∀ z ∈ ball (0:ℂ) 1, F z = 1+z^p*G z) ∧
        ∀ z ∈ ball (0:ℂ) 1, 0 < (F z).re) ∧
      ∀ z ∈ ball (0:ℂ) 1, z ≠ 0 →
        (1-(a:ℂ))*(z*deriv f z/f z) + (a:ℂ)*(1+z*deriv (deriv f) z/deriv f z) = F z :=
  OAMD.Gap.gapEasy hp hf

/-- Theorem B (a): the largest `|F_p|` in the image is `2|1+pa|`. -/
example (p : ℕ) (hp : p ≠ 0) (a : ℝ) (lo : -2/p ≤ a) (hi : a ≤ 0) :
    IsGreatest {v : ℝ | ∃ G f : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧
      (∀ z ∈ ball (0:ℂ) 1, 0 < (1+z^p*G z).re) ∧
      (DifferentiableOn ℂ f (ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
        (∀ z ∈ ball (0:ℂ) 1, deriv f z ≠ 0) ∧
        (∀ z ∈ ball (0:ℂ) 1, z ≠ 0 → f z ≠ 0 ∧ 0 <
          ((1-(a:ℂ))*(z*deriv f z/f z) + (a:ℂ)*(1+z*deriv (deriv f) z/deriv f z)).re)) ∧
      (∀ z ∈ ball (0:ℂ) 1, z ≠ 0 →
        (1-(a:ℂ))*(z*deriv f z/f z) + (a:ℂ)*(1+z*deriv (deriv f) z/deriv f z) = 1+z^p*G z) ∧
      v = ‖G 0‖} (2*|1+p*a|) :=
  OAMD.Gap.maxLead hp lo hi

/-- Theorem B (b): a small first coefficient is enough. -/
example (p : ℕ) (hp : p ≠ 0) (a : ℝ) (lo : -2/p < a) (hi : a < -2/(p+1)) (G : ℂ → ℂ)
    (hG : DifferentiableOn ℂ G (ball 0 1)) (fp : ∀ z ∈ ball (0:ℂ) 1, 0 < (1+z^p*G z).re)
    (sm : ‖G 0‖ ≤ 2*|1+p*a| * (((p+1)*|a|-2)/(2-(p-1)*|a|))) :
    ∃ f : ℂ → ℂ, ((DifferentiableOn ℂ f (ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
        (∀ z ∈ ball (0:ℂ) 1, deriv f z ≠ 0) ∧
        (∀ z ∈ ball (0:ℂ) 1, z ≠ 0 → f z ≠ 0 ∧ 0 <
          ((1-(a:ℂ))*(z*deriv f z/f z) + (a:ℂ)*(1+z*deriv (deriv f) z/deriv f z)).re)) ∧
        ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 1) ∧
          ∀ z ∈ ball (0:ℂ) 1, f z = z+z^(p+1)*H z) ∧
      ∀ z ∈ ball (0:ℂ) 1, z ≠ 0 →
        (1-(a:ℂ))*(z*deriv f z/f z) + (a:ℂ)*(1+z*deriv (deriv f) z/deriv f z) = 1+z^p*G z :=
  OAMD.Gap.small hp lo hi hG fp sm

/-- Theorem B (c): for `-2/(p+1) < a < 0` even `F_p = 0` is not enough. -/
example (p : ℕ) (a : ℝ) (lo : -2/(p+1) < a) (hi : a < 0) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧
      (∀ z ∈ ball (0:ℂ) 1, 0 < (1+z^p*G z).re) ∧ G 0 = 0 ∧
      ¬ ∃ f : ℂ → ℂ, (DifferentiableOn ℂ f (ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
        (∀ z ∈ ball (0:ℂ) 1, deriv f z ≠ 0) ∧
        (∀ z ∈ ball (0:ℂ) 1, z ≠ 0 → f z ≠ 0 ∧ 0 <
          ((1-(a:ℂ))*(z*deriv f z/f z) + (a:ℂ)*(1+z*deriv (deriv f) z/deriv f z)).re)) ∧
        ∀ z ∈ ball (0:ℂ) 1, z ≠ 0 →
          (1-(a:ℂ))*(z*deriv f z/f z) + (a:ℂ)*(1+z*deriv (deriv f) z/deriv f z) = 1+z^p*G z :=
  OAMD.Gap.noBall lo hi

/-- The function named in Theorem B (c), with `q = p+1`: it has positive real part and is not in the
image for `-2/q < a < 0`. With `q = p` it is the function that shows that (ii) implies (i). -/
example (q : ℕ) (hq : q ≠ 0) (a : ℝ) (lo : -2/q < a) (hi : a < 0) :
    (∀ z ∈ ball (0:ℂ) 1, 0 < ((1+z^q)/(1-z^q)).re) ∧
      ¬ ∃ f : ℂ → ℂ, (DifferentiableOn ℂ f (ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
        (∀ z ∈ ball (0:ℂ) 1, deriv f z ≠ 0) ∧
        (∀ z ∈ ball (0:ℂ) 1, z ≠ 0 → f z ≠ 0 ∧ 0 <
          ((1-(a:ℂ))*(z*deriv f z/f z) + (a:ℂ)*(1+z*deriv (deriv f) z/deriv f z)).re)) ∧
        ∀ z ∈ ball (0:ℂ) 1, z ≠ 0 →
          (1-(a:ℂ))*(z*deriv f z/f z) + (a:ℂ)*(1+z*deriv (deriv f) z/deriv f z) = (1+z^q)/(1-z^q) :=
  OAMD.Gap.notReached hq lo hi

/-- Sanity check: the class `C_p` is not empty for any `p`, so Theorem A is not vacuous. -/
example (p : ℕ) : ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧
    ∀ z ∈ ball (0:ℂ) 1, 0 < (1+z^p*G z).re :=
  ⟨fun _ => 0,differentiableOn_const _,by simp⟩

#print axioms OAMD.Gap.gapImage
#print axioms OAMD.Gap.gapInside
#print axioms OAMD.Gap.gapEasy
#print axioms OAMD.Gap.maxLead
#print axioms OAMD.Gap.small
#print axioms OAMD.Gap.noBall
#print axioms OAMD.Gap.notReached
