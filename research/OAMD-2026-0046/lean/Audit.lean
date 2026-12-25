import Main

/-! Restatements. The first three examples do not use the definitions of `Main` in their statements. -/

open Finset

/-- `V3` written out for a sequence: the largest, over 11 consecutive starting places, of the
smallest of three consecutive terms. Any real sequence obeying the recurrence keeps this number. -/
example (x : ℕ → ℝ)
    (hx : ∀ n, x (n + 4) = max (max (max (x (n + 1)) (x (n + 2))) (x (n + 3))) 0 - x n) (k : ℕ) :
    (range 11).sup' ⟨0, by simp⟩ (fun j => min (min (x (k + j)) (x (k + j + 1))) (x (k + j + 2)))
      = (range 11).sup' ⟨0, by simp⟩ (fun j => min (min (x j) (x (j + 1))) (x (j + 2))) := by
  have it : ∀ k j, OAMD.MaxFour.F^[j] (x k, x (k + 1), x (k + 2), x (k + 3))
      = (x (k + j), x (k + j + 1), x (k + j + 2), x (k + j + 3)) := by
    intro k j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [OAMD.MaxFour.F, ← hx]
      rfl
  have hv : ∀ k, OAMD.MaxFour.V3 (x k, x (k + 1), x (k + 2), x (k + 3))
      = (range 11).sup' ⟨0, by simp⟩
        (fun j => min (min (x (k + j)) (x (k + j + 1))) (x (k + j + 2))) := by
    intro k
    unfold OAMD.MaxFour.V3
    congr 1
    funext j
    rw [it]
    rfl
  have h0 := hv 0
  simp only [Nat.zero_add] at h0
  rw [← hv, ← h0]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih, ← OAMD.MaxFour.V3_invariant (x k, x (k + 1), x (k + 2), x (k + 3))]
    congr 1
    simp only [OAMD.MaxFour.F, ← hx]

/-- A continuous function kept by the map does not depend on `y` when `x ≥ w ≥ y ≥ z ≥ 0`. -/
example (H : ℝ × ℝ × ℝ × ℝ → ℝ) (hc : Continuous H)
    (hF : ∀ x y z w : ℝ, H (y, z, w, max (max (max y z) w) 0 - x) = H (x, y, z, w))
    (x y y' z w : ℝ) (hz : 0 ≤ z) (h1 : z ≤ y) (h2 : y ≤ w) (h1' : z ≤ y') (h2' : y' ≤ w)
    (hwx : w ≤ x) : H (x, y, z, w) = H (x, y', z, w) :=
  OAMD.MaxFour.no_fourth hc (fun p => hF p.1 p.2.1 p.2.2.1 p.2.2.2) hz h1 h2 h1' h2' hwx

/-- There is a continuous `V` on `ℝ⁴`, kept by the map, such that
* `(V1, V2, V)` takes every value `(a, b, c)` of an open set of `ℝ³` at points `x > w > y > z > 0`,
* for every continuous `H` kept by the map, the values `(V1, V2, V, H)` at the points with
  `x ≥ w ≥ y ≥ z ≥ 0` contain no nonempty open subset of `ℝ⁴`.
`V1` and `V2`, the two earlier integrals, are written out. -/
example : ∃ V : ℝ × ℝ × ℝ × ℝ → ℝ, Continuous V ∧
    (∀ x y z w : ℝ, V (y, z, w, max (max (max y z) w) 0 - x) = V (x, y, z, w)) ∧
    (∀ a b c : ℝ, a < b → b + c < 2 * a → 2 * a - b < 2 * c → ∃ x y z w : ℝ,
      0 < z ∧ z < y ∧ y < w ∧ w < x ∧
      max (max (max (max 0 x) y) z) w + max 0 (-x) + max 0 (-y) + max 0 (-z) + max 0 (-w) = a ∧
      max (max (max (max (max 0 x) y) z) w) (x + w) + max (max 0 x) y + max (max 0 y) z
        + max (max 0 z) w - x - y - z - w = b ∧ V (x, y, z, w) = c) ∧
    ∀ H : ℝ × ℝ × ℝ × ℝ → ℝ, Continuous H →
      (∀ x y z w : ℝ, H (y, z, w, max (max (max y z) w) 0 - x) = H (x, y, z, w)) →
      interior {q : ℝ × ℝ × ℝ × ℝ | ∃ x y z w : ℝ, 0 ≤ z ∧ z ≤ y ∧ y ≤ w ∧ w ≤ x ∧
        q = (max (max (max (max 0 x) y) z) w + max 0 (-x) + max 0 (-y) + max 0 (-z) + max 0 (-w),
          max (max (max (max (max 0 x) y) z) w) (x + w) + max (max 0 x) y + max (max 0 y) z
            + max (max 0 z) w - x - y - z - w, V (x, y, z, w), H (x, y, z, w))} = ∅ := by
  refine ⟨OAMD.MaxFour.V3, OAMD.MaxFour.V3_continuous,
    fun x y z w => OAMD.MaxFour.V3_invariant (x, y, z, w), OAMD.MaxFour.independent, ?_⟩
  intro H hc hF
  refine Set.eq_empty_of_subset_empty ((interior_mono ?_).trans
    (OAMD.MaxFour.no_independent_fourth hc
      (fun p => hF p.1 p.2.1 p.2.2.1 p.2.2.2)).subset)
  rintro q ⟨x, y, z, w, h1, h2, h3, h4, rfl⟩
  exact ⟨(x, y, z, w), ⟨h1, h2, h3, h4⟩, rfl⟩

example : (3 : ℝ) < 4 ∧ (4 : ℝ) + 3 / 2 < 2 * 3 ∧ (2 : ℝ) * 3 - 4 < 2 * (3 / 2) := by norm_num

/-- The worked example: `(5, 2, 1, 3)` has `V3 = 2`. -/
example : OAMD.MaxFour.V3 (5, 2, 1, 3) = 2 := by
  rw [OAMD.MaxFour.V3_value (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Boundary check: the two explicit formulas agree where both apply, `z = x - w`. -/
example (x z w : ℝ) (h : z = x - w) : w = x - z ∧ z = 2 * x - (x + w - z) - z := by
  constructor <;> linarith

#print axioms OAMD.MaxFour.V1_invariant
#print axioms OAMD.MaxFour.V2_invariant
#print axioms OAMD.MaxFour.V3_invariant
#print axioms OAMD.MaxFour.V3_continuous
#print axioms OAMD.MaxFour.V1_value
#print axioms OAMD.MaxFour.V2_value
#print axioms OAMD.MaxFour.V3_value
#print axioms OAMD.MaxFour.independent
#print axioms OAMD.MaxFour.no_fourth
#print axioms OAMD.MaxFour.function_of_three
#print axioms OAMD.MaxFour.function_of_three'
#print axioms OAMD.MaxFour.two_graphs
#print axioms OAMD.MaxFour.no_independent_fourth
#print axioms OAMD.MaxFour.image_open_piece
#print axioms OAMD.MaxFour.ten_not_enough
#print axioms OAMD.MaxFour.decreasing_periodic
