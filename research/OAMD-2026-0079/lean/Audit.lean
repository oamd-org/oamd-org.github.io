import Main

open scoped RealInnerProductSpace
open Finset

/-- Upper bound, in every real inner product space `E`. The losses `f 0, …, f (n-1)` are convex and
`M`-Lipschitz on the convex set `Q`, whose diameter is at most `D`. The point `x t` minimises the sum of
the losses before round `t` over `Q` (no condition for `t = 0`). Then the regret against every `u ∈ Q`
is at most `M D ∑_{k=1}^{n} √((k+1)/(2k))`. -/
theorem audit_upper (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : Set E) (hQ : Convex ℝ Q) (D M : ℝ) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hdiam : ∀ y ∈ Q, ∀ z ∈ Q, ‖y - z‖ ≤ D) (n : ℕ) (f : ℕ → E → ℝ)
    (hf : ∀ t < n, ConvexOn ℝ Q (f t))
    (hL : ∀ t < n, ∀ y ∈ Q, ∀ z ∈ Q, |f t y - f t z| ≤ M * ‖y - z‖)
    (x : ℕ → E) (hx : ∀ t < n, x t ∈ Q)
    (hmin : ∀ t < n, ∀ y ∈ Q, ∑ s ∈ range t, f s (x t) ≤ ∑ s ∈ range t, f s y)
    (u : E) (hu : u ∈ Q) :
    ∑ t ∈ range n, (f t (x t) - f t u)
      ≤ M * D * ∑ k ∈ Icc 1 n, √(((k : ℝ) + 1) / (2 * k)) := by
  have e : ∑ k ∈ Icc 1 n, √(((k : ℝ) + 1) / (2 * k)) = OAMD.FTL.V n := by
    rw [OAMD.FTL.V, Finset.sum_bij' (fun k _ => k - 1) (fun k _ => k + 1)] <;>
      simp only [mem_Icc, Finset.mem_range] <;> intro k hk <;> try omega
    have : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub hk.1]; norm_num
    rw [this]; congr 2 <;> ring
  rw [e]
  exact OAMD.FTL.regret_le hQ hD hM hdiam hf hL hx hmin hu

/-- The bound is the exact worst case for every number of rounds: it is the largest element of the set
of all regrets, here in `ℝ^(n+1)`. -/
theorem audit_exact (M D : ℝ) (hM : 0 ≤ M) (hD : 0 ≤ D) (n : ℕ) :
    IsGreatest {R : ℝ | ∃ (Q : Set (EuclideanSpace ℝ (Fin (n + 1))))
        (f : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin (n + 1)))
        (u : EuclideanSpace ℝ (Fin (n + 1))),
        Convex ℝ Q ∧ IsClosed Q ∧ (∀ y ∈ Q, ∀ z ∈ Q, ‖y - z‖ ≤ D) ∧
        (∀ t < n, ConvexOn ℝ Q (f t)) ∧
        (∀ t < n, ∀ y ∈ Q, ∀ z ∈ Q, |f t y - f t z| ≤ M * ‖y - z‖) ∧
        (∀ t < n, x t ∈ Q) ∧
        (∀ t < n, ∀ y ∈ Q, ∑ s ∈ range t, f s (x t) ≤ ∑ s ∈ range t, f s y) ∧ u ∈ Q ∧
        R = ∑ t ∈ range n, (f t (x t) - f t u)}
      (M * D * ∑ k ∈ range n, √(((k : ℝ) + 2) / (2 * (k + 1)))) :=
  OAMD.FTL.exact_regret hM hD n

/-- Ties are not needed: for every `r < 1` there are linear losses `y ↦ ⟪g t, y⟫` with `‖g t‖ ≤ M`
such that every leader after round one is the unique minimiser and the regret is at least `r` times
the exact worst case. -/
theorem audit_unique_leaders (M D r : ℝ) (hM : 0 < M) (hD : 0 ≤ D) (hr : r < 1) (n : ℕ) :
    ∃ (Q : Set (EuclideanSpace ℝ (Fin (n + 1)))) (g x : ℕ → EuclideanSpace ℝ (Fin (n + 1)))
      (u : EuclideanSpace ℝ (Fin (n + 1))), Convex ℝ Q ∧ IsCompact Q ∧
      (∀ y ∈ Q, ∀ z ∈ Q, ‖y - z‖ ≤ D) ∧ (∀ t < n, ‖g t‖ ≤ M) ∧ (∀ t < n, x t ∈ Q) ∧ u ∈ Q ∧
      (∀ t, 0 < t → t < n → ∀ y ∈ Q, y ≠ x t → ∑ s ∈ range t, ⟪g s, x t⟫ < ∑ s ∈ range t, ⟪g s, y⟫) ∧
      r * (M * D * ∑ k ∈ range n, √(((k : ℝ) + 2) / (2 * (k + 1))))
        ≤ ∑ t ∈ range n, (⟪g t, x t⟫ - ⟪g t, u⟫) :=
  OAMD.FTL.unique_leaders hM hD hr n

/-- Size of the constant: between `n/√2` and `n/√2 + H_n/(2√2)`, with the harmonic number `H_n`. -/
theorem audit_size (n : ℕ) :
    n / √2 ≤ ∑ k ∈ range n, √(((k : ℝ) + 2) / (2 * (k + 1))) ∧
    ∑ k ∈ range n, √(((k : ℝ) + 2) / (2 * (k + 1)))
      ≤ (n + (∑ k ∈ range n, 1 / ((k : ℝ) + 1)) / 2) / √2 :=
  OAMD.FTL.V_bounds n

#print axioms audit_upper
#print axioms audit_exact
#print axioms audit_unique_leaders
#print axioms audit_size
