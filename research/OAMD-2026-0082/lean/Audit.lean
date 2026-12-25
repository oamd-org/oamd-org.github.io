import Main

/-! Restatement from scratch: only Mathlib notions, no definition of `Main.lean` in a statement. -/

open Matrix ComplexOrder Metric

/-- Bounds, both classes, every order `q`. The determinant is that of the Hermitian Toeplitz matrix
with first row `a_1, …, a_q`, where `a_n = f⁽ⁿ⁾(0)/n!`. In `ℂ`, `0 ≤ w` means `w` real and `≥ 0`. -/
theorem audit_bounds (q : ℕ) (f : ℂ → ℂ)
    (hd : DifferentiableOn ℂ f (ball 0 1)) (h0 : f 0 = 0) (h1 : deriv f 0 = 1)
    (hf : (∀ z ∈ ball (0:ℂ) 1, z ≠ 0 → 1 / 2 < (z * deriv f z / f z).re) ∨
      (∀ z ∈ ball (0:ℂ) 1, deriv f z ≠ 0 ∧ 0 < (1 + z * deriv (deriv f) z / deriv f z).re)) :
    let a : ℕ → ℂ := fun n => iteratedDeriv n f 0 / (n.factorial : ℂ)
    let T : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      if i ≤ j then a ((j : ℕ) - (i : ℕ) + 1) else starRingEnd ℂ (a ((i : ℕ) - (j : ℕ) + 1))
    0 ≤ T.det ∧ T.det ≤ 1 :=
  OAMD.Toeplitz.bounds (hf.imp (fun h => ⟨hd, h0, h1, h⟩) (fun h => ⟨hd, h0, h1, h⟩)) q

/-- Sharpness: every `s ∈ [0,1]` is a value, for one function that lies in both classes. -/
theorem audit_attained (q : ℕ) (hq : 2 ≤ q) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
      (∀ z ∈ ball (0:ℂ) 1, z ≠ 0 → 1 / 2 < (z * deriv f z / f z).re) ∧
      (∀ z ∈ ball (0:ℂ) 1, deriv f z ≠ 0 ∧ 0 < (1 + z * deriv (deriv f) z / deriv f z).re) ∧
      Matrix.det (fun i j : Fin q =>
        if i ≤ j then iteratedDeriv ((j : ℕ) - (i : ℕ) + 1) f 0 / (((j : ℕ) - (i : ℕ) + 1).factorial : ℂ)
        else starRingEnd ℂ
          (iteratedDeriv ((i : ℕ) - (j : ℕ) + 1) f 0 / (((i : ℕ) - (j : ℕ) + 1).factorial : ℂ)))
        = (s : ℂ) := by
  obtain ⟨f, hs, hc, h⟩ := (OAMD.Toeplitz.conjecture q hq).2 s ⟨hs0, hs1⟩
  exact ⟨f, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, hc.2.2.2, h⟩

/-- The upper bound holds with equality exactly when `a_2 = ⋯ = a_q = 0`. -/
theorem audit_upper (q : ℕ) (f : ℂ → ℂ)
    (hd : DifferentiableOn ℂ f (ball 0 1)) (h0 : f 0 = 0) (h1 : deriv f 0 = 1)
    (hf : (∀ z ∈ ball (0:ℂ) 1, z ≠ 0 → 1 / 2 < (z * deriv f z / f z).re) ∨
      (∀ z ∈ ball (0:ℂ) 1, deriv f z ≠ 0 ∧ 0 < (1 + z * deriv (deriv f) z / deriv f z).re)) :
    Matrix.det (fun i j : Fin q =>
        if i ≤ j then iteratedDeriv ((j : ℕ) - (i : ℕ) + 1) f 0 / (((j : ℕ) - (i : ℕ) + 1).factorial : ℂ)
        else starRingEnd ℂ
          (iteratedDeriv ((i : ℕ) - (j : ℕ) + 1) f 0 / (((i : ℕ) - (j : ℕ) + 1).factorial : ℂ))) = 1
      ↔ ∀ n, 2 ≤ n → n ≤ q → iteratedDeriv n f 0 / (n.factorial : ℂ) = 0 :=
  OAMD.Toeplitz.upper_iff (hf.imp (fun h => ⟨hd, h0, h1, h⟩) (fun h => ⟨hd, h0, h1, h⟩)) q

#print axioms audit_bounds
#print axioms audit_attained
#print axioms audit_upper
