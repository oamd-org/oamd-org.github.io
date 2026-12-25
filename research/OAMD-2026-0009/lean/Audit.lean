import Main

/-!
Statements written out without the definitions of Main.lean.

A direction is a unit complex number a j, standing for the plane vector
(re, im). The measurement of the real signal (x, y) at position j is
sqrt (2/n) * (re (a j) * x + im (a j) * y). Positions repeat with period n.
-/

open Real Finset

/-- All lengths. The threshold is L/n when L and n share a factor. Otherwise it is
(L + sin (π/n) / sin (r π/n)) / n for a short signed inverse r of L modulo n. -/
example (n L : ℕ) (hL : 0 < L) (hn : L < n) :
    (1 < Nat.gcd L n → ∀ B : ℝ, (∃ a : ℕ → ℂ, (∀ j, a (j+n) = a j) ∧
      (∀ j, ‖a j‖ = 1) ∧
      (∀ x y : ℝ, (∑ k ∈ range n,
        (Real.sqrt (2/(n:ℝ)) * ((a k).re*x+(a k).im*y))^2) = x^2+y^2) ∧
      ∀ j < n, ∀ x y : ℝ, (∑ k ∈ range L,
        (Real.sqrt (2/(n:ℝ)) * ((a (j+k)).re*x+(a (j+k)).im*y))^2) ≤ B*(x^2+y^2)) ↔
      (L:ℝ)/n ≤ B) ∧
    (Nat.Coprime L n → ∃ r : ℕ, 1 ≤ r ∧ 2*r ≤ n ∧
      ((↑(r*L) : ZMod n) = 1 ∨ (↑(r*L) : ZMod n) = -1) ∧
      ∀ B : ℝ, (∃ a : ℕ → ℂ, (∀ j, a (j+n) = a j) ∧
      (∀ j, ‖a j‖ = 1) ∧
      (∀ x y : ℝ, (∑ k ∈ range n,
        (Real.sqrt (2/(n:ℝ)) * ((a k).re*x+(a k).im*y))^2) = x^2+y^2) ∧
      ∀ j < n, ∀ x y : ℝ, (∑ k ∈ range L,
        (Real.sqrt (2/(n:ℝ)) * ((a (j+k)).re*x+(a (j+k)).im*y))^2) ≤ B*(x^2+y^2)) ↔
        ((L:ℝ) + sin (π/n) / sin (r*(π/n)))/n ≤ B) := by
  simpa only [OAMD.Burst.real_inputs,OAMD.Burst.rho,OAMD.Burst.Signed,Nat.cast_one] using
    OAMD.Burst.full_value n L hL hn

/-- With k*L+1 equal-power measurements the cap 1/k is impossible. -/
example (k L : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ L) :
    ¬ ∃ a : ℕ → ℂ, (∀ j, a (j+(k*L+1)) = a j) ∧ (∀ j, ‖a j‖ = 1) ∧
      (∀ x y : ℝ, (∑ i ∈ range (k*L+1),
        (Real.sqrt (2/((k*L+1 : ℕ):ℝ)) * ((a i).re*x+(a i).im*y))^2) = x^2+y^2) ∧
      ∀ j < k*L+1, ∀ x y : ℝ, (∑ i ∈ range L,
        (Real.sqrt (2/((k*L+1 : ℕ):ℝ)) * ((a (j+i)).re*x+(a (j+i)).im*y))^2)
          ≤ 1/(k:ℝ)*(x^2+y^2) := by
  rw [← OAMD.Burst.real_inputs]
  exact OAMD.Burst.strict_cost k L hk hl

/-- The worked example. Five measurements, two consecutive losses, value (3+√5)/10. -/
example (B : ℝ) : (∃ a : ℕ → ℂ, (∀ j, a (j+5) = a j) ∧ (∀ j, ‖a j‖ = 1) ∧
      (∀ x y : ℝ, (∑ k ∈ range 5,
        (Real.sqrt (2/((5:ℕ):ℝ)) * ((a k).re*x+(a k).im*y))^2) = x^2+y^2) ∧
      ∀ j < 5, ∀ x y : ℝ, (∑ k ∈ range 2,
        (Real.sqrt (2/((5:ℕ):ℝ)) * ((a (j+k)).re*x+(a (j+k)).im*y))^2) ≤ B*(x^2+y^2)) ↔
      (3+Real.sqrt 5)/10 ≤ B := by
  rw [← OAMD.Burst.real_inputs]
  have hs : OAMD.Burst.Signed 5 (2*2) 1 := by unfold OAMD.Burst.Signed; decide
  have h := OAMD.Burst.sharp_planar (by decide : 2 ≤ 2) (by decide) hs B
  have value : (((2:ℕ):ℝ) + OAMD.Burst.rho 5 2)/((5:ℕ):ℝ) = (3+Real.sqrt 5)/10 := by
    have hp : 0 < sin (π/5) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h0 := Real.sqrt_nonneg 5
    unfold OAMD.Burst.rho
    push_cast
    rw [sin_two_mul,cos_pi_div_five]
    field_simp
    nlinarith
  rwa [value] at h

/-- Ten measurements, four consecutive losses, value 2/5. -/
example (B : ℝ) : OAMD.Burst.CanDo 10 4 B ↔ 2/5 ≤ B := by
  rw [OAMD.Burst.shared_factor (by decide) (by decide)]
  norm_num

/-- The two ends L = 1 and L = n - 1 agree when n = 2. -/
example (B : ℝ) : OAMD.Burst.CanDo 2 1 B ↔ 1 ≤ B := by
  rw [OAMD.Burst.endpoint (by decide) (Or.inl rfl)]
  norm_num

example (B : ℝ) : OAMD.Burst.CanDo 7 6 B ↔ 1 ≤ B := by
  rw [OAMD.Burst.endpoint (by decide) (Or.inr rfl)]
  norm_num

#print axioms OAMD.Burst.full_value
#print axioms OAMD.Burst.optimum
#print axioms OAMD.Burst.sharp_planar
#print axioms OAMD.Burst.shared_factor
#print axioms OAMD.Burst.endpoint
#print axioms OAMD.Burst.strict_cost
#print axioms OAMD.Burst.real_inputs
