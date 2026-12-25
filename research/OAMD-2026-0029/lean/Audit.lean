import Main
open Metric

/-! The claims of the study, restated with Mathlib notions only. No definition of `Main` occurs in
the statements. `p` is a power series of `f` at the origin, so `p.coeff n` is the Taylor coefficient. -/

/-- Theorem 1. -/
example (a : ℝ) :
    (∀ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) → F 0 = 1 → (∀ z ∈ ball (0:ℂ) 1, 0 < (F z).re) →
      ∃ f : ℂ → ℂ, (DifferentiableOn ℂ f (ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
        (∀ z ∈ ball (0:ℂ) 1, deriv f z ≠ 0) ∧
        (∀ z ∈ ball (0:ℂ) 1, z ≠ 0 → f z ≠ 0 ∧ 0 <
          ((1-(a:ℂ))*(z*deriv f z/f z) + (a:ℂ)*(1+z*deriv (deriv f) z/deriv f z)).re)) ∧
        ∀ z ∈ ball (0:ℂ) 1, z ≠ 0 →
          (1-(a:ℂ))*(z*deriv f z/f z) + (a:ℂ)*(1+z*deriv (deriv f) z/deriv f z) = F z) ↔
    a ≤ -2 ∨ 0 ≤ a :=
  OAMD.Mocanu.image a

/-- Theorem 2 for `a < -1`: inequality (9) is an equality for every admissible `s = |a₂|`. -/
example (a s : ℝ) (ha : a < -1) (h0 : 0 ≤ s) (h1 : s ≤ 2) (h2 : |1+a| * s ≤ 2) :
    ∃ (f : ℂ → ℂ) (p : FormalMultilinearSeries ℂ ℂ ℂ),
      (DifferentiableOn ℂ f (ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
       (∀ z ∈ ball (0:ℂ) 1, deriv f z ≠ 0) ∧
       (∀ z ∈ ball (0:ℂ) 1, z ≠ 0 → f z ≠ 0 ∧ 0 <
          ((1-(a:ℂ))*(z*deriv f z/f z) + (a:ℂ)*(1+z*deriv (deriv f) z/deriv f z)).re)) ∧
      HasFPowerSeriesAt f p 0 ∧ ‖p.coeff 2‖ = s ∧
      ‖p.coeff 3 - p.coeff 2^2‖ = 1/|1+2*a| * (1+(|1-a^2|-|1+a|^2)/4*s^2) :=
  OAMD.Mocanu.nineSharp ha h0 h1 h2

/-- The range of `|a₂|`, and strict inequality in (9) for `-1 < a < 0`. -/
example (a : ℝ) (f : ℂ → ℂ) (p : FormalMultilinearSeries ℂ ℂ ℂ)
    (hf : DifferentiableOn ℂ f (ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
       (∀ z ∈ ball (0:ℂ) 1, deriv f z ≠ 0) ∧
       (∀ z ∈ ball (0:ℂ) 1, z ≠ 0 → f z ≠ 0 ∧ 0 <
          ((1-(a:ℂ))*(z*deriv f z/f z) + (a:ℂ)*(1+z*deriv (deriv f) z/deriv f z)).re))
    (hp : HasFPowerSeriesAt f p 0) :
    (‖p.coeff 2‖ ≤ 2 ∧ |1+a| * ‖p.coeff 2‖ ≤ 2) ∧
    (-1 < a → a < 0 → a ≠ -1/2 → ‖p.coeff 3 - p.coeff 2^2‖ <
      1/|1+2*a| * (1+(|1-a^2|-|1+a|^2)/4*‖p.coeff 2‖^2)) :=
  ⟨OAMD.Mocanu.range hf hp, fun h1 h2 h3 => OAMD.Mocanu.nineStrict h1 h2 h3 hf hp⟩

/-- Values of a functional `g(a₂, a₃)` over the functions with `Re J > d`. -/
abbrev Values (a d : ℝ) (g : ℂ → ℂ → ℝ) : Set ℝ :=
  {v : ℝ | ∃ (f : ℂ → ℂ) (p : FormalMultilinearSeries ℂ ℂ ℂ),
      (DifferentiableOn ℂ f (ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
       (∀ z ∈ ball (0:ℂ) 1, deriv f z ≠ 0) ∧
       (∀ z ∈ ball (0:ℂ) 1, z ≠ 0 → f z ≠ 0 ∧ d <
          ((1-(a:ℂ))*(z*deriv f z/f z) + (a:ℂ)*(1+z*deriv (deriv f) z/deriv f z)).re)) ∧
      HasFPowerSeriesAt f p 0 ∧ v = g (p.coeff 2) (p.coeff 3)}

/-- Theorem 3 for `a ≤ -2`: the bounds (14) and (15) are the exact maxima. -/
example (a : ℝ) (ha : a ≤ -2) :
    IsGreatest (Values a 0 fun x _ => ‖x/2‖) (1/|1+a|) ∧
    IsGreatest (Values a 0 fun x y => ‖y/2-x^2/4‖)
      (max (1/(2*|1+2*a|)) (|a^2+4*a+1|/(2*(1+a)^2*|1+2*a|))) := by
  have h1 := OAMD.Mocanu.logOne (a := a) (by linarith)
  have h2 := OAMD.Mocanu.logTwo (a := a) (by linarith)
  rw [ite_eq_left ha] at h1 h2
  exact ⟨h1, h2⟩

/-- Theorem 3 for `-2 ≤ a ≤ 0`: the maxima are `1` and `1/2`. -/
example (a : ℝ) (lo : -2 ≤ a) (hi : a ≤ 0) :
    IsGreatest (Values a 0 fun x _ => ‖x/2‖) 1 ∧
    IsGreatest (Values a 0 fun x y => ‖y/2-x^2/4‖) (1/2) := by
  have h1 := OAMD.Mocanu.logOne hi
  have h2 := OAMD.Mocanu.logTwo hi
  rcases lo.eq_or_lt with h | h
  · subst h
    rw [ite_eq_left le_rfl] at h1 h2
    have e1 : 1/|1+(-2:ℝ)| = 1 := by norm_num
    have e2 : OAMD.Mocanu.rhsLog (-2) = 1/2 := by
      norm_num [OAMD.Mocanu.rhsLog]
    rw [e1] at h1
    rw [e2] at h2
    exact ⟨h1, h2⟩
  · rw [ite_eq_right (not_le.mpr h)] at h1 h2
    exact ⟨h1, h2⟩

/-- For `-2 < a < 0` the right sides of (14) and (15) are strictly larger than `1` and `1/2`. -/
example (a : ℝ) (lo : -2 < a) (hi : a < 0) (h1 : a ≠ -1) (h2 : a ≠ -1/2) :
    1 < 1/|1+a| ∧ 1/2 < max (1/(2*|1+2*a|)) (|a^2+4*a+1|/(2*(1+a)^2*|1+2*a|)) :=
  OAMD.Mocanu.logStrict lo hi h1 h2

/-- Theorem 4 (a). -/
example (a : ℝ) (ha : a ≤ -2) (μ : ℂ) :
    IsGreatest (Values a 0 fun x y => ‖y-μ*x^2‖)
      (max 1 ‖((a:ℂ)^2+8*a+3-4*μ*(1+2*a))/(1+a)^2‖/|1+2*a|) :=
  OAMD.Mocanu.fsOuter ha μ

/-- Theorem 4 (b). -/
example (a : ℝ) (lo : -1 ≤ a) (hi : a ≤ 0) (μ : ℂ) :
    IsGreatest (Values a 0 fun x y => ‖y-μ*x^2‖) (max 1 ‖3-4*μ‖) :=
  OAMD.Mocanu.fsInner lo hi μ

/-- Theorem 4 (c). -/
example (a : ℝ) (lo : -2 ≤ a) (hi : a ≤ 0) (μ : ℂ) (hμ : 1 ≤ ‖3-4*μ‖) :
    IsGreatest (Values a 0 fun x y => ‖y-μ*x^2‖) ‖3-4*μ‖ :=
  OAMD.Mocanu.fsKoebe lo hi μ hμ

/-- Theorem 4 (d). For these `a` we have `|1+2a| = -1-2a`. -/
example (a : ℝ) (lo : -2 < a) (hi : a < -1) (μ : ℝ)
    (hμ : (3-4*μ)*(-1-2*a) ≤ 2*a^2+4*a+1) :
    IsGreatest (Values a 0 fun x y => ‖y-(μ:ℂ)*x^2‖) (max (1/(-1-2*a)) |3-4*μ|) :=
  OAMD.Mocanu.fsMiddle lo hi μ hμ

/-- Values of `|a₃ - μ a₂²|` over Mocanu's line, in the notation of Elin, Jacobzon and Tuneski. -/
abbrev Line (β : ℝ) (μ : ℂ) : Set ℝ :=
  {v : ℝ | ∃ (f : ℂ → ℂ) (p : FormalMultilinearSeries ℂ ℂ ℂ),
      (DifferentiableOn ℂ f (ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
       (∀ z ∈ ball (0:ℂ) 1, deriv f z ≠ 0) ∧
       (∀ z ∈ ball (0:ℂ) 1, z ≠ 0 → f z ≠ 0 ∧ β/2 <
          ((β:ℂ)*(z*deriv f z/f z) + (1-(β:ℂ))*(1+z*deriv (deriv f) z/deriv f z)).re)) ∧
      HasFPowerSeriesAt f p 0 ∧ v = ‖p.coeff 3-μ*p.coeff 2^2‖}

theorem line (β : ℝ) (μ : ℂ) : Line β μ = OAMD.Mocanu.FS (1-β) (β/2) μ := by
  unfold Line OAMD.Mocanu.FS OAMD.Mocanu.Class OAMD.Mocanu.J OAMD.Mocanu.U
  have e : (1-((1-β:ℝ):ℂ)) = (β:ℂ) := by push_cast; ring
  simp only [e]
  push_cast
  rfl

/-- Theorem 5 (a). -/
example (β : ℝ) (hβ : β ≤ 1) (μ : ℂ) :
    IsGreatest (Line β μ) (max ((2-β)/(6-4*β)) ‖1-μ‖) := by
  rw [line]; exact OAMD.Mocanu.ejtSharp hβ μ

/-- Theorem 5 (b), and the formal substitute for (c): for `1 < β < 3/2` the bound is the maximum
exactly when `|1-μ|` is at least the other term. -/
example (β : ℝ) (lo : 1 < β) (hi : β < 3/2) (μ : ℂ) :
    IsGreatest (Line β μ) (max ((2-β)/(6-4*β)) ‖1-μ‖) ↔ (2-β)/(6-4*β) ≤ ‖1-μ‖ := by
  rw [line]; exact OAMD.Mocanu.ejtBeyond lo hi μ

/-- Hence the bound is the maximum for every `μ` exactly when `β ≤ 1`. -/
example (β : ℝ) (hβ : β < 3/2) :
    (∀ μ : ℂ, IsGreatest (Line β μ) (max ((2-β)/(6-4*β)) ‖1-μ‖)) ↔ β ≤ 1 := by
  simp only [line]; exact OAMD.Mocanu.filtration hβ

/-- For `4/3 < β < 3/2` and `μ = 1` all values are at most `1`, below the bound. -/
example (β : ℝ) (lo : 4/3 < β) (hi : β < 3/2) :
    (∀ v ∈ Line β 1, v ≤ 1) ∧ 1 < max ((2-β)/(6-4*β)) ‖(1:ℂ)-1‖ := by
  rw [line]
  exact ⟨(OAMD.Mocanu.ejtGap lo hi).1, lt_max_of_lt_left (OAMD.Mocanu.ejtGap lo hi).2⟩

/-- Sanity check: the classes are not empty, so the statements are not vacuous. -/
example (a : ℝ) (ha : a ≤ 0) : ∃ v, v ∈ Values a 0 fun x _ => ‖x/2‖ :=
  ⟨_, (OAMD.Mocanu.logOne ha).1⟩

#print axioms OAMD.Mocanu.image
#print axioms OAMD.Mocanu.nineSharp
#print axioms OAMD.Mocanu.nineStrict
#print axioms OAMD.Mocanu.range
#print axioms OAMD.Mocanu.logOne
#print axioms OAMD.Mocanu.logTwo
#print axioms OAMD.Mocanu.logStrict
#print axioms OAMD.Mocanu.fsOuter
#print axioms OAMD.Mocanu.fsInner
#print axioms OAMD.Mocanu.fsKoebe
#print axioms OAMD.Mocanu.fsMiddle
#print axioms OAMD.Mocanu.ejtSharp
#print axioms OAMD.Mocanu.ejtBeyond
#print axioms OAMD.Mocanu.ejtGap
#print axioms OAMD.Mocanu.filtration
