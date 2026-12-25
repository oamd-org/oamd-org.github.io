import Main

/-!
The statements again, in plain coordinates, with no definition from Main.lean.

`v i` is a vector with real coordinates `v i a`, `a : Fin d`. The list has period `n`.
`norm`  : all vectors have the same squared length `c`.
`tight` : the list is a Parseval frame, `∑_i <v_i, x>^2 = |x|^2`.
A burst starting at `j` loses positions `j, ..., j+L-1` (cyclically), and its error on the
signal `x` is `∑_{i<L} <v_{j+i}, x>^2`, the quadratic form of `W_j`. As `W_j` is positive
semidefinite, `W_j ≤ E` for every `j` says that the worst burst error is at most `E`.
-/

open Finset

namespace Audit
variable {d : ℕ}

theorem inner_coord (x y : Fin d → ℝ) :
    inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 y) = ∑ a, x a * y a := by
  rw [PiLp.inner_apply]
  exact sum_congr rfl fun a _ => by simp [mul_comm]

theorem norm_coord (x : Fin d → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖^2 = ∑ a, x a ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]

theorem same_norm {v : ℕ → Fin d → ℝ} {c : ℝ} (norm : ∀ i, ∑ a, v i a ^ 2 = c) (i : ℕ) :
    ‖(WithLp.toLp 2 (v i) : EuclideanSpace ℝ (Fin d))‖ =
      ‖(WithLp.toLp 2 (v 0) : EuclideanSpace ℝ (Fin d))‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_coord, norm_coord, norm, norm]

/-- Strict inequality: some burst and some signal have error above `|x|^2/k`. -/
theorem strict (d k L b : ℕ) (hb : 1 ≤ b) (hbk : b < k) (hbd : b < d)
    (v : ℕ → Fin d → ℝ) (c : ℝ) (per : ∀ i, v (i + (k*L+b)) = v i)
    (norm : ∀ i, ∑ a, v i a ^ 2 = c)
    (tight : ∀ x : Fin d → ℝ, ∑ i ∈ range (k*L+b), (∑ a, v i a * x a)^2 = ∑ a, x a ^ 2) :
    ∃ j < k*L+b, ∃ x : Fin d → ℝ,
      1/(k:ℝ) * ∑ a, x a ^ 2 < ∑ i ∈ range L, (∑ a, v (j+i) a * x a)^2 := by
  obtain ⟨j, hj, x, hx⟩ := OAMD.BurstGap.strict (d:=d) (L:=L)
    (v:=fun i => WithLp.toLp 2 (v i)) hb hbk hbd (fun i => by simp only [per]) (same_norm norm)
    (fun x => by
      have := tight x.ofLp
      simp only [← inner_coord, ← norm_coord] at this
      exact this)
  refine ⟨j, hj, x.ofLp, ?_⟩
  simp only [← inner_coord, ← norm_coord]
  exact hx

/-- Explicit gap: any common bound `E` for all burst errors exceeds `1/k` by a stated amount. -/
theorem explicit_gap (d k L b : ℕ) (hb : 1 ≤ b) (hbk : b < k) (hbd : b < d)
    (v : ℕ → Fin d → ℝ) (c E : ℝ) (per : ∀ i, v (i + (k*L+b)) = v i)
    (norm : ∀ i, ∑ a, v i a ^ 2 = c)
    (tight : ∀ x : Fin d → ℝ, ∑ i ∈ range (k*L+b), (∑ a, v i a * x a)^2 = ∑ a, x a ^ 2)
    (cap : ∀ j, ∀ x : Fin d → ℝ, ∑ i ∈ range L, (∑ a, v (j+i) a * x a)^2 ≤ E * ∑ a, x a ^ 2) :
    1/(k:ℝ) + 1/((k:ℝ) * ((k*L+b : ℕ):ℝ) * (1 + (3*(k:ℝ))^(2*k+2))^(k*L+b)) ≤ E := by
  apply OAMD.BurstGap.explicit_gap (d:=d) (L:=L)
    (v:=fun i => WithLp.toLp 2 (v i)) hb hbk hbd (fun i => by simp only [per]) (same_norm norm)
  · intro x
    have := tight x.ofLp
    simp only [← inner_coord, ← norm_coord] at this
    exact this
  · intro j x
    have := cap j x.ofLp
    simp only [← inner_coord, ← norm_coord] at this
    exact this

/-- One extra vector, `n = k L + 1`, in any dimension `d ≥ 2`: a closed-form lower bound above `1/k`.
For `d = 2` it is the exact optimum. -/
theorem one_extra (d k L : ℕ) (hd : 2 ≤ d) (hk : 2 ≤ k) (hL : 2 ≤ L)
    (v : ℕ → Fin d → ℝ) (c E : ℝ) (per : ∀ i, v (i + (k*L+1)) = v i)
    (norm : ∀ i, ∑ a, v i a ^ 2 = c)
    (tight : ∀ x : Fin d → ℝ, ∑ i ∈ range (k*L+1), (∑ a, v i a * x a)^2 = ∑ a, x a ^ 2)
    (cap : ∀ j, ∀ x : Fin d → ℝ, ∑ i ∈ range L, (∑ a, v (j+i) a * x a)^2 ≤ E * ∑ a, x a ^ 2) :
    ((L:ℝ) + Real.sin (Real.pi/((k*L+1 : ℕ):ℝ)) /
      Real.sin (k*(Real.pi/((k*L+1 : ℕ):ℝ))))/((k*L+1 : ℕ):ℝ) ≤ E ∧
    1/(k:ℝ) < ((L:ℝ) + Real.sin (Real.pi/((k*L+1 : ℕ):ℝ)) /
      Real.sin (k*(Real.pi/((k*L+1 : ℕ):ℝ))))/((k*L+1 : ℕ):ℝ) := by
  apply OAMD.BurstGap.one_extra (d:=d) (L:=L)
    (v:=fun i => WithLp.toLp 2 (v i)) hd hk hL (fun i => by simp only [per]) (same_norm norm)
  · intro x
    have := tight x.ofLp
    simp only [← inner_coord, ← norm_coord] at this
    exact this
  · intro j x
    have := cap j x.ofLp
    simp only [← inner_coord, ← norm_coord] at this
    exact this

/-- Any window length prime to `n`, any dimension: the planar optimum is a lower bound. -/
theorem planar_floor (d n L r : ℕ) (hd : 2 ≤ d) (hr : 2 ≤ r) (hrn : 2*r ≤ n)
    (inv : ((r*L : ℕ) : ZMod n) = 1 ∨ ((r*L : ℕ) : ZMod n) = -1)
    (v : ℕ → Fin d → ℝ) (c E : ℝ) (per : ∀ i, v (i + n) = v i)
    (norm : ∀ i, ∑ a, v i a ^ 2 = c)
    (tight : ∀ x : Fin d → ℝ, ∑ i ∈ range n, (∑ a, v i a * x a)^2 = ∑ a, x a ^ 2)
    (cap : ∀ j, ∀ x : Fin d → ℝ, ∑ i ∈ range L, (∑ a, v (j+i) a * x a)^2 ≤ E * ∑ a, x a ^ 2) :
    ((L:ℝ) + Real.sin (Real.pi/n) / Real.sin (r*(Real.pi/n)))/n ≤ E := by
  refine OAMD.BurstGap.dimension_free (d:=d) (L:=L) (n:=n) (r:=r)
    (v:=fun i => WithLp.toLp 2 (v i)) hd hr hrn (by simpa [OAMD.Burst.Signed] using inv)
    (fun i => by simp only [per]) (same_norm norm) ?_ ?_
  · intro x
    have := tight x.ofLp
    simp only [← inner_coord, ← norm_coord] at this
    exact this
  · intro j x
    have := cap j x.ofLp
    simp only [← inner_coord, ← norm_coord] at this
    exact this

/-- The hypotheses are not empty: four vectors in the plane, `k = 3`, `L = 1`, `b = 1`. -/
example : ∃ v : ℕ → Fin 2 → ℝ, (∀ i, v (i + (3*1+1)) = v i) ∧ (∀ i, ∑ a, v i a ^ 2 = 1/2) ∧
    ∀ x : Fin 2 → ℝ, ∑ i ∈ range (3*1+1), (∑ a, v i a * x a)^2 = ∑ a, x a ^ 2 := by
  refine ⟨fun i a => if i % 2 = a.val then Real.sqrt (1/2) else 0, ?_, ?_, ?_⟩
  · intro i; funext a; simp [Nat.add_mod]
  · intro i
    have h : Real.sqrt (1/2)^2 = 1/2 := Real.sq_sqrt (by norm_num)
    rcases Nat.mod_two_eq_zero_or_one i with e | e <;> simp [Fin.sum_univ_two, e]
  · intro x
    have h : Real.sqrt (1/2)^2 = 1/2 := Real.sq_sqrt (by norm_num)
    simp only [Fin.sum_univ_two, sum_range_succ, sum_range_zero]
    norm_num [mul_pow]
    ring

end Audit

#print axioms Audit.strict
#print axioms Audit.explicit_gap
#print axioms Audit.one_extra
#print axioms Audit.planar_floor
#print axioms OAMD.BurstGap.strict
#print axioms OAMD.BurstGap.explicit_gap
#print axioms OAMD.BurstGap.dimension_free
#print axioms OAMD.BurstGap.one_extra
