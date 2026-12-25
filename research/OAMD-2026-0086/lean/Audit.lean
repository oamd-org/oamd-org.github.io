import Main

/-! Restates the results without any local definition. -/

open Filter Topology

example (a b g A B C e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (h1 : b * A ≤ a * B) (h2 : b * C ≤ g * B) (h3 : a * C ≤ g * A)
    (hc : 0 < a * A + b * B + g * C) (he : 0 < e)
    (hfix : (a + b * e * e + g * e) / (A + B * e * e + C * e) = e) :
    (∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
      (∀ n, x (n + 2) = (a + b * x (n + 1) * x n + g * x n) / (A + B * x (n + 1) * x n + C * x n)) →
      Tendsto x atTop (𝓝 e)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
      (∀ n, x (n + 2) = (a + b * x (n + 1) * x n + g * x n) / (A + B * x (n + 1) * x n + C * x n)) →
      |x 0 - e| < δ → |x 1 - e| < δ → ∀ n, |x n - e| < ε) :=
  OAMD.RatioOrder.global_stability ha hb hg hA hB hC h1 h2 h3 hc he hfix

/-- Two arbitrary positive solutions: the distance never increases. -/
example (a b g A B C : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (h1 : b * A ≤ a * B) (h2 : b * C ≤ g * B) (h3 : a * C ≤ g * A)
    (hc : 0 < a * A + b * B + g * C) (x y : ℕ → ℝ) (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n)
    (rx : ∀ n, x (n + 2) = (a + b * x (n + 1) * x n + g * x n) / (A + B * x (n + 1) * x n + C * x n))
    (ry : ∀ n, y (n + 2) = (a + b * y (n + 1) * y n + g * y n) / (A + B * y (n + 1) * y n + C * y n))
    (n : ℕ) :
    max (max |Real.log (x (n + 1) / y (n + 1))| |Real.log (x (n + 2) / y (n + 2))|)
        |Real.log (x (n + 1) / y (n + 1)) + Real.log (x (n + 2) / y (n + 2))| ≤
      max (max |Real.log (x n / y n)| |Real.log (x (n + 1) / y (n + 1))|)
        |Real.log (x n / y n) + Real.log (x (n + 1) / y (n + 1))| :=
  OAMD.RatioOrder.contraction ha hb hg hA hB hC h1 h2 h3 hc hx hy rx ry n

/-- There is at most one positive equilibrium. -/
example (a b g A B C e e' : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (h1 : b * A ≤ a * B) (h2 : b * C ≤ g * B) (h3 : a * C ≤ g * A)
    (hc : 0 < a * A + b * B + g * C) (he : 0 < e) (he' : 0 < e')
    (hfix : (a + b * e * e + g * e) / (A + B * e * e + C * e) = e)
    (hfix' : (a + b * e' * e' + g * e') / (A + B * e' * e' + C * e') = e') : e' = e :=
  OAMD.RatioOrder.unique_equilibrium ha hb hg hA hB hC h1 h2 h3 hc he he' hfix hfix'

/-- For `a, B > 0` there is a positive equilibrium. -/
example (a b g A B C : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hg : 0 ≤ g) (hA : 0 ≤ A) (hB : 0 < B)
    (hC : 0 ≤ C) : ∃ e : ℝ, 0 < e ∧ (a + b * e * e + g * e) / (A + B * e * e + C * e) = e :=
  OAMD.RatioOrder.exists_eq ha hb hg hA hB hC

/-- Nonnegative starting values. -/
example (a b g A B C : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hg : 0 ≤ g) (hA : 0 < A) (hB : 0 < B)
    (hC : 0 ≤ C) (h1 : b * A ≤ a * B) (h2 : b * C ≤ g * B) (h3 : a * C ≤ g * A) :
    ∃ e, 0 < e ∧ (a + b * e * e + g * e) / (A + B * e * e + C * e) = e ∧
    (∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 →
      (∀ n, x (n + 2) = (a + b * x (n + 1) * x n + g * x n) / (A + B * x (n + 1) * x n + C * x n)) →
      Tendsto x atTop (𝓝 e)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 →
      (∀ n, x (n + 2) = (a + b * x (n + 1) * x n + g * x n) / (A + B * x (n + 1) * x n + C * x n)) →
      |x 0 - e| < δ → |x 1 - e| < δ → ∀ n, |x n - e| < ε) :=
  OAMD.RatioOrder.global_stability_nonneg ha hb hg hA hB hC h1 h2 h3

/-- The hypotheses can be met: `α = 2`, `A = 1`, where the equilibrium solves `e ^ 3 = 2`. -/
example : ∃ e : ℝ, 0 < e ∧ (2 + e) / (1 + e * e) = e := by
  obtain ⟨e, he, h, -⟩ := OAMD.RatioOrder.global_stability_nonneg (a := 2) (b := 0) (g := 1) (A := 1)
    (B := 1) (C := 0) (by norm_num) le_rfl zero_le_one one_pos one_pos le_rfl (by norm_num)
    (by norm_num) (by norm_num)
  exact ⟨e, he, by simpa using h⟩

/-- Part 2, Conjecture 3.7 (there for `α > A`). -/
example (α A : ℝ) (hα : 0 < α) (hA : 0 < A) (x : ℕ → ℝ) (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1)
    (hrec : ∀ n, x (n + 2) = (α + x n) / (A + x (n + 1) * x n)) :
    ∃ e, 0 < e ∧ Tendsto x atTop (𝓝 e) := OAMD.RatioOrder.equation14 hα hA hx0 hx1 hrec

/-- Part 1, Conjecture 12.1: a positive equilibrium, attraction and stability. -/
example (α A : ℝ) (hA : 0 < A) (hα : A < α) :
    ∃ e, 0 < e ∧ (α + e * e) / (A + e * e) = e ∧
    (∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 →
      (∀ n, x (n + 2) = (α + x (n + 1) * x n) / (A + x (n + 1) * x n)) → Tendsto x atTop (𝓝 e)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 →
      (∀ n, x (n + 2) = (α + x (n + 1) * x n) / (A + x (n + 1) * x n)) →
      |x 0 - e| < δ → |x 1 - e| < δ → ∀ n, |x n - e| < ε) := OAMD.RatioOrder.equation11_stable hA hα

/-- Part 2, Conjecture 11.1. -/
example (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (x : ℕ → ℝ) (hx : ∀ n, 0 < x n)
    (hrec : ∀ n, x (n + 2) = (α + β * x (n + 1) * x n + x n) / (x (n + 1) * x n)) :
    ∃ e, 0 < e ∧ Tendsto x atTop (𝓝 e) := OAMD.RatioOrder.equation22 hα hβ hx hrec

/-- Part 1, Conjecture 2.2. -/
example (α : ℝ) (hα : 0 < α) (x : ℕ → ℝ) (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1)
    (hrec : ∀ n, x (n + 2) = α / (1 + x (n + 1) * x n)) :
    ∃ e, 0 < e ∧ Tendsto x atTop (𝓝 e) := OAMD.RatioOrder.equation1 hα hx0 hx1 hrec

/-- Part 1, Conjecture 8.1. -/
example (β : ℝ) (hβ : 0 < β) (x : ℕ → ℝ) (hx : ∀ n, 0 < x n)
    (hrec : ∀ n, x (n + 2) = β + 1 / (x (n + 1) * x n)) :
    ∃ e, 0 < e ∧ Tendsto x atTop (𝓝 e) := OAMD.RatioOrder.equation7 hβ hx hrec

/-- Part 2, Conjecture 14.1 for `α ≤ γ`. -/
example (α γ B : ℝ) (hα : 0 < α) (hγ : α ≤ γ) (hB : 0 < B) (x : ℕ → ℝ) (hx0 : 0 ≤ x 0)
    (hx1 : 0 ≤ x 1) (hrec : ∀ n, x (n + 2) = (α + γ * x n) / (1 + B * x (n + 1) * x n + x n)) :
    ∃ e, 0 < e ∧ Tendsto x atTop (𝓝 e) := OAMD.RatioOrder.equation25 hα hγ hB hx0 hx1 hrec

/-- Part 2, Conjecture 16.1 for `β A ≤ α`. -/
example (α β A : ℝ) (hα : 0 < α) (hβ : 0 < β) (hA : 0 < A) (hβA : β * A ≤ α) (x : ℕ → ℝ)
    (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1)
    (hrec : ∀ n, x (n + 2) = (α + β * x (n + 1) * x n + x n) / (A + x (n + 1) * x n)) :
    ∃ e, 0 < e ∧ Tendsto x atTop (𝓝 e) := OAMD.RatioOrder.equation27 hα hβ hA hβA hx0 hx1 hrec

/-- Part 2, Conjecture 19.1 for `β/B ≤ α/A ≤ 1`. -/
example (α β A B : ℝ) (hα : 0 < α) (hβ : 0 < β) (hA : 0 < A) (hB : 0 < B)
    (hβA : β * A ≤ α * B) (hαA : α ≤ A) (x : ℕ → ℝ) (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1)
    (hrec : ∀ n, x (n + 2) = (α + β * x (n + 1) * x n + x n) / (A + B * x (n + 1) * x n + x n)) :
    ∃ e, 0 < e ∧ Tendsto x atTop (𝓝 e) :=
  OAMD.RatioOrder.equation30 hα hβ hA hB hβA hαA hx0 hx1 hrec

#print axioms OAMD.RatioOrder.global_stability
#print axioms OAMD.RatioOrder.contraction
#print axioms OAMD.RatioOrder.global_stability_nonneg
#print axioms OAMD.RatioOrder.unique_equilibrium
#print axioms OAMD.RatioOrder.exists_eq
#print axioms OAMD.RatioOrder.equation11_stable
#print axioms OAMD.RatioOrder.equation14
#print axioms OAMD.RatioOrder.equation11
#print axioms OAMD.RatioOrder.equation22
#print axioms OAMD.RatioOrder.equation1
#print axioms OAMD.RatioOrder.equation7
#print axioms OAMD.RatioOrder.equation25
#print axioms OAMD.RatioOrder.equation27
#print axioms OAMD.RatioOrder.equation30
