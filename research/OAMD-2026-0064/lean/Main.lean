import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# The variance factor for tangent copies of a reversible chain

* Finite Markov chains, with both variances written as finite sums over paths and copies. This
  part is taken over from the Lean file of OAMD-2026-0011.
* A small spectral theorem: moments of a vector under a symmetric operator are the moments of a
  finite positive measure on `[-1, 1]`.
* The polynomials `V n` and `D n`, the factor `revFactor n`, and the second-moment inequality for
  sequences with decreasing quotients.
* Reversible chains: the bound, its sharpness, uniqueness of the maximum, and equality.
-/

open Finset
open scoped InnerProductSpace

namespace OAMD.Reversible

/-! ## Part C. Finite Markov chains

Both sums are written out over finitely many paths; no conditional expectation is hidden. -/

section Chain

variable {S : Type*} [Fintype S]

/-- `P` is a transition matrix. -/
def IsStochastic (P : S → S → ℝ) : Prop := (∀ s t, 0 ≤ P s t) ∧ ∀ s, ∑ t, P s t = 1

/-- `π` is a stationary probability vector of `P`. -/
def IsStationary (π : S → ℝ) (P : S → S → ℝ) : Prop :=
  (∀ s, 0 ≤ π s) ∧ ∑ s, π s = 1 ∧ ∀ t, ∑ s, π s * P s t = π t

/-- Probability of the path `ω 0, …, ω n`. -/
def pathWeight (π : S → ℝ) (P : S → S → ℝ) (n : ℕ) (ω : Fin (n + 1) → S) : ℝ :=
  π (ω 0) * ∏ i : Fin n, P (ω i.castSucc) (ω i.succ)

/-- Given a path, the copies `y i` are independent, and `y i` is drawn from the transition
law that produced `ω (i+1)`, that is from `P (ω i) ·`. -/
def copyWeight (P : S → S → ℝ) (n : ℕ) (ω : Fin (n + 1) → S) (y : Fin n → S) : ℝ :=
  ∏ i : Fin n, P (ω i.castSucc) (y i)

/-- Variance of `X` under the weights `w` on a finite set. -/
def variance {Ω : Type*} [Fintype Ω] (w X : Ω → ℝ) : ℝ :=
  ∑ ω, w ω * (X ω - ∑ ω', w ω' * X ω') ^ 2

/-- Variance of the original sum `f(S₁) + ⋯ + f(Sₙ)`. -/
def varOriginal (π : S → ℝ) (P : S → S → ℝ) (f : S → ℝ) (n : ℕ) : ℝ :=
  variance (pathWeight π P n) fun ω => ∑ i : Fin n, f (ω i.succ)

/-- Variance of the tangent-copy sum `f(Y₁) + ⋯ + f(Yₙ)`. -/
def varCopy (π : S → ℝ) (P : S → S → ℝ) (f : S → ℝ) (n : ℕ) : ℝ :=
  variance (fun q : (Fin (n + 1) → S) × (Fin n → S) =>
    pathWeight π P n q.1 * copyWeight P n q.1 q.2) fun q => ∑ i : Fin n, f (q.2 i)

/-- One-step conditional mean, the forecast of `f` from the current state. -/
def forecastOp (P : S → S → ℝ) (f : S → ℝ) (s : S) : ℝ := ∑ t, P s t * f t

/-- Expectation over paths. -/
def pathE (π : S → ℝ) (P : S → S → ℝ) (n : ℕ) (F : (Fin (n + 1) → S) → ℝ) : ℝ :=
  ∑ ω, pathWeight π P n ω * F ω

/-- Stationary covariance form at lag `d`. -/
def corr (π : S → ℝ) (P : S → S → ℝ) (φ ψ : S → ℝ) (d : ℕ) : ℝ :=
  ∑ s, π s * (φ s * (forecastOp P)^[d] ψ s)

variable (π : S → ℝ) (P : S → S → ℝ)

theorem pathWeight_nonneg (hP : IsStochastic P) (hπ : IsStationary π P) (n : ℕ)
    (ω : Fin (n + 1) → S) : 0 ≤ pathWeight π P n ω :=
  mul_nonneg (hπ.1 _) (prod_nonneg fun _ _ => hP.1 _ _)

omit [Fintype S] in
theorem pathWeight_snoc (n : ℕ) (ω : Fin (n + 1) → S) (t : S) :
    pathWeight π P (n + 1) (Fin.snoc (α := fun _ => S) ω t) =
      pathWeight π P n ω * P (ω (Fin.last n)) t := by
  unfold pathWeight
  rw [Fin.prod_univ_castSucc, mul_assoc]
  have h0 : (Fin.snoc (α := fun _ => S) ω t : Fin (n + 1 + 1) → S) 0 = ω 0 := by
    simp
  rw [h0]
  congr 2
  · refine prod_congr rfl fun i _ => ?_
    rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
  · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

theorem pathE_succ (n : ℕ) (F : (Fin (n + 2) → S) → ℝ) :
    pathE π P (n + 1) F =
      pathE π P n fun ω => ∑ t, P (ω (Fin.last n)) t * F (Fin.snoc (α := fun _ => S) ω t) := by
  unfold pathE
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 2) => S)).sum_comp, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun ω _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  have : Fin.snocEquiv (fun _ : Fin (n + 2) => S) (t, ω) = Fin.snoc (α := fun _ => S) ω t := rfl
  rw [this, pathWeight_snoc]
  ring

theorem pathE_zero (F : (Fin 1 → S) → ℝ) : pathE π P 0 F = ∑ s, π s * F fun _ => s := by
  unfold pathE pathWeight
  rw [← (Equiv.funUnique (Fin 1) S).symm.sum_comp]
  refine sum_congr rfl fun s _ => ?_
  simp only [univ_eq_empty, prod_empty, mul_one]
  rfl

variable {π P}

theorem corr_step (hπ : IsStationary π P) (φ ψ : S → ℝ) :
    corr π P (fun _ => 1) (forecastOp P fun t => φ t * ψ t) 0 = corr π P φ ψ 0 := by
  unfold corr forecastOp
  simp only [Function.iterate_zero, id, one_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← hπ.2.2 t, sum_mul]
  exact sum_congr rfl fun s _ => by ring

/-- Two-point function of the stationary chain. -/
theorem two_point (hP : IsStochastic P) (hπ : IsStationary π P) (n : ℕ) :
    ∀ (φ ψ : S → ℝ) (i j : Fin (n + 1)), i ≤ j →
      pathE π P n (fun ω => φ (ω i) * ψ (ω j)) = corr π P φ ψ (j - i) := by
  induction n with
  | zero =>
    intro φ ψ i j _
    rw [pathE_zero]
    have : (j : ℕ) - i = 0 := by omega
    rw [this]
    rfl
  | succ n ih =>
    intro φ ψ i j hij
    rw [pathE_succ]
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        have := ih (fun _ => 1) (forecastOp P fun t => φ t * ψ t) (Fin.last n) (Fin.last n) le_rfl
        simp only [one_mul, Nat.sub_self] at this ⊢
        rw [← corr_step hπ, ← this]
        rfl
      | cast i =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        have := ih φ (forecastOp P ψ) i (Fin.last n) (Fin.le_last i)
        have e : ((Fin.last (n + 1) : Fin (n + 2)) : ℕ) - (i.castSucc : ℕ) =
            ((Fin.last n : Fin (n + 1)) - (i : ℕ)) + 1 := by
          simp only [Fin.val_last, Fin.val_castSucc]; omega
        rw [e]
        unfold corr at this ⊢
        simp only [Function.iterate_succ_apply]
        rw [← this]
        unfold pathE forecastOp
        refine sum_congr rfl fun ω _ => ?_
        dsimp only
        congr 1
        rw [mul_sum]
        exact sum_congr rfl fun t _ => by ring
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_le.mpr (Fin.castSucc_lt_last j))
      | cast i =>
        simp only [Fin.snoc_castSucc, Fin.val_castSucc]
        rw [← ih φ ψ i j (by simpa using hij)]
        unfold pathE
        refine sum_congr rfl fun ω _ => ?_
        dsimp only
        rw [← sum_mul, hP.2, one_mul]

/-- Natural-number indexing of a path, constant after the final time. -/
def ev {N : ℕ} (ω : Fin (N + 1) → S) (i : ℕ) : S := ω ⟨min i N, by omega⟩

theorem two_point_nat (hP : IsStochastic P) (hπ : IsStationary π P) (N : ℕ) (φ ψ : S → ℝ)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ N) :
    pathE π P N (fun ω => φ (ev ω i) * ψ (ev ω j)) = corr π P φ ψ (j - i) := by
  have := two_point hP hπ N φ ψ ⟨min i N, by omega⟩ ⟨min j N, by omega⟩
    (by simp only [Fin.mk_le_mk]; omega)
  simp only [Nat.min_eq_left hj, Nat.min_eq_left (hij.trans hj)] at this
  unfold ev
  simp only [Nat.min_eq_left hj, Nat.min_eq_left (hij.trans hj)]
  exact this

theorem pathE_add (N : ℕ) (F G : (Fin (N + 1) → S) → ℝ) :
    pathE π P N (fun ω => F ω + G ω) = pathE π P N F + pathE π P N G := by
  unfold pathE; rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

theorem pathE_sub (N : ℕ) (F G : (Fin (N + 1) → S) → ℝ) :
    pathE π P N (fun ω => F ω - G ω) = pathE π P N F - pathE π P N G := by
  unfold pathE; rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring

theorem pathE_sum {ι : Type*} (K : Finset ι) (N : ℕ) (F : ι → (Fin (N + 1) → S) → ℝ) :
    pathE π P N (fun ω => ∑ i ∈ K, F i ω) = ∑ i ∈ K, pathE π P N (F i) := by
  unfold pathE; simp only [mul_sum]; rw [sum_comm]

/-- Common second moment of the innovations. -/
def innovationVar (π : S → ℝ) (P : S → S → ℝ) (f : S → ℝ) : ℝ :=
  corr π P f f 0 - corr π P (forecastOp P f) (forecastOp P f) 0

theorem corr_shift (φ ψ : S → ℝ) (d : ℕ) :
    corr π P φ (forecastOp P ψ) d = corr π P φ ψ (d + 1) := by
  unfold corr; simp only [Function.iterate_succ_apply]

/-- Second moment of a window sum of a stationary function. -/
def lagSum (π : S → ℝ) (P : S → S → ℝ) (φ : S → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, ∑ j ∈ range n, corr π P φ φ ((i - j) + (j - i))

theorem pathE_window_sq (hP : IsStochastic P) (hπ : IsStationary π P) (φ : S → ℝ) (N a n : ℕ)
    (ha : a + n ≤ N + 1) :
    pathE π P N (fun ω => (∑ i ∈ range n, φ (ev ω (a + i))) ^ 2) = lagSum π P φ n := by
  have e : (fun ω : Fin (N + 1) → S => (∑ i ∈ range n, φ (ev ω (a + i))) ^ 2) =
      fun ω => ∑ i ∈ range n, ∑ j ∈ range n, φ (ev ω (a + i)) * φ (ev ω (a + j)) := by
    funext ω; rw [sq, sum_mul_sum]
  rw [e, pathE_sum, lagSum]
  refine sum_congr rfl fun i hi => ?_
  rw [pathE_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  rcases le_total i j with h | h
  · rw [two_point_nat hP hπ N φ φ (a + i) (a + j) (by omega) (by omega)]
    congr 1; omega
  · have sw : (fun ω : Fin (N + 1) → S => φ (ev ω (a + i)) * φ (ev ω (a + j))) =
        fun ω => φ (ev ω (a + j)) * φ (ev ω (a + i)) := by funext ω; ring
    rw [sw, two_point_nat hP hπ N φ φ (a + j) (a + i) (by omega) (by omega)]
    congr 1; omega

/-! ### Conditional moments of the copies -/

omit [Fintype S] in
theorem copy_split (n : ℕ) (q : Fin (n + 1) → S → ℝ) (y0 : S) (y : Fin n → S) :
    ∏ i, q i ((Fin.cons y0 y : Fin (n + 1) → S) i) = q 0 y0 * ∏ i : Fin n, q i.succ (y i) := by
  rw [Fin.prod_univ_succ]; simp

theorem sum_cons (n : ℕ) (F : (Fin (n + 1) → S) → ℝ) :
    ∑ y, F y = ∑ y0, ∑ y : Fin n → S, F (Fin.cons y0 y) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => S)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem product_moments (h : S → ℝ) (n : ℕ) : ∀ q : Fin n → S → ℝ, (∀ i, ∑ t, q i t = 1) →
    (∑ y : Fin n → S, ∏ i, q i (y i) = 1) ∧
    (∑ y : Fin n → S, (∏ i, q i (y i)) * ∑ i, h (y i) = ∑ i, ∑ t, q i t * h t) ∧
    (∑ y : Fin n → S, (∏ i, q i (y i)) * (∑ i, h (y i)) ^ 2 =
      (∑ i, ∑ t, q i t * h t) ^ 2 +
        ∑ i, (∑ t, q i t * h t ^ 2 - (∑ t, q i t * h t) ^ 2)) := by
  induction n with
  | zero => intro q _; simp
  | succ n ih =>
    intro q hq
    obtain ⟨m0, m1, m2⟩ := ih (fun i => q i.succ) (fun i => hq i.succ)
    refine ⟨?_, ?_, ?_⟩
    · rw [sum_cons]
      simp only [copy_split, ← mul_sum, m0, mul_one, hq]
    · rw [sum_cons]
      have : ∀ y0, ∑ y : Fin n → S, (∏ i, q i ((Fin.cons y0 y : Fin (n + 1) → S) i)) *
          ∑ i, h ((Fin.cons y0 y : Fin (n + 1) → S) i) =
          q 0 y0 * h y0 + q 0 y0 * ∑ i : Fin n, ∑ t, q i.succ t * h t := by
        intro y0
        rw [← m1, ← mul_one (q 0 y0 * h y0), ← m0, mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun y _ => ?_
        rw [copy_split, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        ring
      rw [sum_congr rfl fun y0 _ => this y0, sum_add_distrib, ← sum_mul, hq, one_mul,
        Fin.sum_univ_succ]
    · rw [sum_cons]
      set M := ∑ i : Fin n, ∑ t, q i.succ t * h t with hM
      set V := ∑ i : Fin n, (∑ t, q i.succ t * h t ^ 2 - (∑ t, q i.succ t * h t) ^ 2) with hV
      have : ∀ y0, ∑ y : Fin n → S, (∏ i, q i ((Fin.cons y0 y : Fin (n + 1) → S) i)) *
          (∑ i, h ((Fin.cons y0 y : Fin (n + 1) → S) i)) ^ 2 =
          q 0 y0 * h y0 ^ 2 + q 0 y0 * h y0 * (2 * M) + q 0 y0 * (M ^ 2 + V) := by
        intro y0
        rw [← m2, ← m1, ← mul_one (q 0 y0 * h y0 ^ 2), ← m0]
        simp only [mul_sum]
        rw [← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun y _ => ?_
        rw [copy_split, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, ← mul_sum]
        ring
      rw [sum_congr rfl fun y0 _ => this y0, sum_add_distrib, sum_add_distrib, ← sum_mul,
        ← sum_mul, hq, one_mul, Fin.sum_univ_succ, Fin.sum_univ_succ, ← hM, ← hV]
      ring

end Chain
section ChainTheorems

variable {S : Type*} [Fintype S] {π : S → ℝ} {P : S → S → ℝ}

omit [Fintype S] in
theorem ev_succ {n : ℕ} (ω : Fin (n + 1) → S) (i : Fin n) : ev ω (0 + 1 + i) = ω i.succ := by
  unfold ev
  congr 1
  apply Fin.ext
  simp only [Fin.val_succ]
  omega

omit [Fintype S] in
theorem ev_castSucc {n : ℕ} (ω : Fin (n + 1) → S) (i : Fin n) : ev ω (0 + i) = ω i.castSucc := by
  unfold ev
  congr 1
  apply Fin.ext
  simp only [Fin.val_castSucc]
  omega

theorem pathE_point (hP : IsStochastic P) (hπ : IsStationary π P) (N : ℕ) (φ : S → ℝ) (i : ℕ)
    (hi : i ≤ N) : pathE π P N (fun ω => φ (ev ω i)) = ∑ s, π s * φ s := by
  have := two_point_nat hP hπ N φ (fun _ => 1) i i le_rfl hi
  simp only [mul_one, Nat.sub_self, corr, Function.iterate_zero, id] at this
  exact this

theorem pathE_one (hP : IsStochastic P) (hπ : IsStationary π P) (N : ℕ) :
    ∑ ω, pathWeight π P N ω = 1 := by
  have := pathE_point hP hπ N (fun _ => 1) 0 (Nat.zero_le _)
  simp only [pathE, mul_one] at this
  rw [this, hπ.2.1]

/-- The stationary mean. -/
def mean (π : S → ℝ) (f : S → ℝ) : ℝ := ∑ s, π s * f s

theorem mean_forecast (hπ : IsStationary π P) (φ : S → ℝ) :
    mean π (forecastOp P φ) = mean π φ := by
  unfold mean forecastOp
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← hπ.2.2 t, sum_mul]
  exact sum_congr rfl fun s _ => by ring

theorem forecast_centered (hP : IsStochastic P) (f : S → ℝ) (c : ℝ) (s : S) :
    forecastOp P (fun t => f t - c) s = forecastOp P f s - c := by
  unfold forecastOp
  simp only [mul_sub, sum_sub_distrib]
  rw [← sum_mul, hP.2, one_mul]

/-- The original variance is the lag sum of the centered observable. -/
theorem varOriginal_eq (hP : IsStochastic P) (hπ : IsStationary π P) (f : S → ℝ) (n : ℕ) :
    varOriginal π P f n = lagSum π P (fun s => f s - mean π f) n := by
  have hm : ∑ ω, pathWeight π P n ω * ∑ i : Fin n, f (ω i.succ) = n * mean π f := by
    have : (fun ω : Fin (n + 1) → S => ∑ i : Fin n, f (ω i.succ)) =
        fun ω => ∑ i : Fin n, f (ev ω (0 + 1 + i)) := by
      funext ω; exact sum_congr rfl fun i _ => by rw [ev_succ]
    have h := pathE_sum (π := π) (P := P) univ n (fun (i : Fin n) ω => f (ev ω (0 + 1 + i)))
    rw [← this] at h
    refine h.trans ?_
    rw [sum_congr rfl fun (i : Fin n) _ => pathE_point hP hπ n f (0 + 1 + i) (by omega)]
    simp [mean]
  rw [varOriginal, variance, hm, ← pathE_window_sq hP hπ _ n (0 + 1) n (by omega)]
  refine sum_congr rfl fun ω _ => ?_
  dsimp only
  rw [sum_range fun i => f (ev ω (0 + 1 + i)) - mean π f, sum_sub_distrib,
    sum_congr rfl fun i _ => congrArg f (ev_succ ω i)]
  simp

/-- The tangent-copy variance splits into the forecast variance and `n` innovations. -/
theorem varCopy_eq (hP : IsStochastic P) (hπ : IsStationary π P) (f : S → ℝ) (n : ℕ) :
    varCopy π P f n = lagSum π P (forecastOp P fun s => f s - mean π f) n +
      n * innovationVar π P fun s => f s - mean π f := by
  have hq : ∀ (ω : Fin (n + 1) → S) (i : Fin n), ∑ t, P (ω i.castSucc) t = 1 := fun ω i => hP.2 _
  have hm : ∑ q : (Fin (n + 1) → S) × (Fin n → S),
      pathWeight π P n q.1 * copyWeight P n q.1 q.2 * ∑ i : Fin n, f (q.2 i) = n * mean π f := by
    rw [Fintype.sum_prod_type]
    have : ∀ ω : Fin (n + 1) → S, ∑ y : Fin n → S,
        pathWeight π P n ω * copyWeight P n ω y * ∑ i : Fin n, f (y i) =
        pathWeight π P n ω * ∑ i : Fin n, forecastOp P f (ev ω (0 + i)) := by
      intro ω
      have := (product_moments f n (fun i t => P (ω i.castSucc) t) (hq ω)).2.1
      simp only [ev_castSucc]
      unfold forecastOp
      rw [← this, mul_sum]
      exact sum_congr rfl fun y _ => by rw [copyWeight]; ring
    rw [sum_congr rfl fun ω _ => this ω]
    have h := pathE_sum (π := π) (P := P) univ n
      (fun (i : Fin n) ω => forecastOp P f (ev ω (0 + i)))
    refine h.trans ?_
    rw [sum_congr rfl fun (i : Fin n) _ =>
      pathE_point hP hπ n (forecastOp P f) (0 + i) (by omega)]
    have := mean_forecast hπ f
    unfold mean at this
    simp [mean, this]
  rw [varCopy, variance, hm, Fintype.sum_prod_type]
  set f0 : S → ℝ := fun s => f s - mean π f with hf0
  have inner : ∀ ω : Fin (n + 1) → S, ∑ y : Fin n → S,
      pathWeight π P n ω * copyWeight P n ω y * (∑ i : Fin n, f (y i) - n * mean π f) ^ 2 =
      pathWeight π P n ω * ((∑ i ∈ range n, forecastOp P f0 (ev ω (0 + i))) ^ 2 +
        ∑ i ∈ range n, (forecastOp P (fun t => f0 t ^ 2) (ev ω (0 + i)) -
          forecastOp P f0 (ev ω (0 + i)) ^ 2)) := by
    intro ω
    have := (product_moments f0 n (fun i t => P (ω i.castSucc) t) (hq ω)).2.2
    rw [sum_range fun i => forecastOp P f0 (ev ω (0 + i)),
      sum_range fun i => forecastOp P (fun t => f0 t ^ 2) (ev ω (0 + i)) -
          forecastOp P f0 (ev ω (0 + i)) ^ 2]
    simp only [ev_castSucc]
    unfold forecastOp
    rw [← this, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [copyWeight, hf0, sum_sub_distrib]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [sum_congr rfl fun ω _ => inner ω]
  change pathE π P n _ = _
  rw [pathE_add, pathE_window_sq hP hπ (forecastOp P f0) n 0 n (by omega), pathE_sum]
  congr 1
  have each : ∀ i ∈ range n, pathE π P n (fun ω =>
      forecastOp P (fun t => f0 t ^ 2) (ev ω (0 + i)) - forecastOp P f0 (ev ω (0 + i)) ^ 2) =
      innovationVar π P f0 := by
    intro i hi
    rw [mem_range] at hi
    rw [pathE_sub, pathE_point hP hπ n (forecastOp P fun t => f0 t ^ 2) (0 + i) (by omega),
      pathE_point hP hπ n (fun s => forecastOp P f0 s ^ 2) (0 + i) (by omega)]
    have := mean_forecast hπ (fun t => f0 t ^ 2)
    unfold mean at this
    rw [this, innovationVar, corr, corr]
    simp only [Function.iterate_zero, id, sq]
  rw [sum_congr rfl each, sum_const, card_range, nsmul_eq_mul]

end ChainTheorems

section Spectral
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A symmetric operator has an eigenvector in every nonzero invariant subspace. -/
theorem exists_eigenvector (T : E →ₗ[ℝ] E) (hT : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (W : Submodule ℝ E) (hW : ∀ x ∈ W, T x ∈ W) (hne : W ≠ ⊥) :
    ∃ v ∈ W, ‖v‖ = 1 ∧ T v = ⟪v, T v⟫_ℝ • v := by
  have hcont : Continuous T := T.continuous_of_finiteDimensional
  have hK : IsCompact (Metric.sphere (0 : E) 1 ∩ (W : Set E)) :=
    (isCompact_sphere 0 1).inter_right W.isClosed_of_finiteDimensional
  obtain ⟨x, hxW, hx0⟩ := W.ne_bot_iff.mp hne
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hKne : (Metric.sphere (0 : E) 1 ∩ (W : Set E)).Nonempty := by
    refine ⟨‖x‖⁻¹ • x, ?_, W.smul_mem _ hxW⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne']
  obtain ⟨v, ⟨hv1, hvW⟩, hmax⟩ := hK.exists_isMaxOn hKne
    (f := fun v => ⟪v, T v⟫_ℝ) (continuous_id.inner hcont).continuousOn
  rw [mem_sphere_zero_iff_norm] at hv1
  refine ⟨v, hvW, hv1, ?_⟩
  set M := ⟪v, T v⟫_ℝ with hM
  have hle : ∀ w ∈ W, ⟪w, T w⟫_ℝ ≤ M * ‖w‖ ^ 2 := by
    intro w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · simp
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have h := hmax (show ‖w‖⁻¹ • w ∈ Metric.sphere (0 : E) 1 ∩ (W : Set E) from by
      refine ⟨?_, W.smul_mem _ hw⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn.ne'])
    simp only [Set.mem_ofPred_eq, map_smul, real_inner_smul_left, real_inner_smul_right] at h
    have h2 := mul_le_mul_of_nonneg_right h (sq_nonneg ‖w‖)
    calc ⟪w, T w⟫_ℝ = ‖w‖⁻¹ * (‖w‖⁻¹ * ⟪w, T w⟫_ℝ) * ‖w‖ ^ 2 := by field_simp
      _ ≤ M * ‖w‖ ^ 2 := h2
  set d := T v - M • v with hd
  have hdW : d ∈ W := W.sub_mem (hW v hvW) (W.smul_mem _ hvW)
  have hvd : ⟪v, d⟫_ℝ = 0 := by
    rw [hd, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv1]; simp [hM]
  have hTvd : ⟪T v, d⟫_ℝ = ‖d‖ ^ 2 := by
    have : T v = d + M • v := by rw [hd]; abel
    rw [this, inner_add_left, real_inner_smul_left, hvd, real_inner_self_eq_norm_sq]; ring
  have key : ∀ t : ℝ, 2 * t * ‖d‖ ^ 2 + t ^ 2 * (⟪d, T d⟫_ℝ - M * ‖d‖ ^ 2) ≤ 0 := by
    intro t
    have h := hle (v + t • d) (W.add_mem hvW (W.smul_mem _ hdW))
    have e1 : ⟪v + t • d, T (v + t • d)⟫_ℝ = M + 2 * t * ‖d‖ ^ 2 + t ^ 2 * ⟪d, T d⟫_ℝ := by
      have a : ⟪v, T d⟫_ℝ = ‖d‖ ^ 2 := by rw [← hT, hTvd]
      have b : ⟪d, T v⟫_ℝ = ‖d‖ ^ 2 := by rw [real_inner_comm, hTvd]
      simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, a, b]
      rw [← hM]; ring
    have e2 : ‖v + t • d‖ ^ 2 = 1 + t ^ 2 * ‖d‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, hvd, hv1, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs]; ring
    rw [e1, e2] at h
    nlinarith
  have hd0 : ‖d‖ ^ 2 = 0 := by
    by_contra hne0
    have hpos : 0 < ‖d‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne0)
    set c := |⟪d, T d⟫_ℝ - M * ‖d‖ ^ 2| + 1 with hc
    have hcpos : 0 < c := by positivity
    have h := key (‖d‖ ^ 2 / c)
    have hge : -c ≤ ⟪d, T d⟫_ℝ - M * ‖d‖ ^ 2 := by
      have := neg_abs_le (⟪d, T d⟫_ℝ - M * ‖d‖ ^ 2); linarith
    have h3 : (‖d‖ ^ 2 / c) ^ 2 * (-c) ≤
        (‖d‖ ^ 2 / c) ^ 2 * (⟪d, T d⟫_ℝ - M * ‖d‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hge (sq_nonneg _)
    have h4 : 2 * (‖d‖ ^ 2 / c) * ‖d‖ ^ 2 + (‖d‖ ^ 2 / c) ^ 2 * (-c) =
        (‖d‖ ^ 2) ^ 2 / c := by field_simp; ring
    have h5 : 0 < (‖d‖ ^ 2) ^ 2 / c := by positivity
    linarith
  have : d = 0 := by
    rw [← norm_eq_zero]; exact pow_eq_zero_iff two_ne_zero |>.mp hd0
  rw [hd] at this
  exact sub_eq_zero.mp this

/-- Moments of a vector under a symmetric operator with `|⟨x, T x⟩| ≤ ‖x‖²` are the moments of a
finite positive measure on `[-1, 1]`. -/
theorem exists_moments (T : E →ₗ[ℝ] E) (hT : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hb : ∀ x, |⟪x, T x⟫_ℝ| ≤ ‖x‖ ^ 2) :
    ∀ (m : ℕ) (W : Submodule ℝ E), Module.finrank ℝ W ≤ m → (∀ x ∈ W, T x ∈ W) → ∀ u ∈ W,
      ∃ e w : Fin m → ℝ, (∀ i, |e i| ≤ 1) ∧ (∀ i, 0 ≤ w i) ∧
        ∀ d : ℕ, ⟪u, (T ^ d) u⟫_ℝ = ∑ i, w i * e i ^ d := by
  intro m
  induction m with
  | zero =>
    intro W hr _ u hu
    have : W = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hr)
    rw [this, Submodule.mem_bot] at hu
    exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun d => by simp [hu]⟩
  | succ m ih =>
    intro W hr hW u hu
    by_cases hbot : W = ⊥
    · rw [hbot, Submodule.mem_bot] at hu
      exact ⟨0, 0, fun i => by simp, fun i => by simp, fun d => by simp [hu]⟩
    obtain ⟨v, hvW, hv1, hTv⟩ := exists_eigenvector T hT W hW hbot
    set l := ⟪v, T v⟫_ℝ with hl
    let W' : Submodule ℝ E := W ⊓ (ℝ ∙ v)ᗮ
    have memW' : ∀ x, x ∈ W' ↔ x ∈ W ∧ ⟪v, x⟫_ℝ = 0 := fun x => by
      simp only [W', Submodule.mem_inf, Submodule.mem_orthogonal_singleton_iff_inner_right]
    have hlt : W' < W := by
      refine lt_of_le_of_ne inf_le_left fun h => ?_
      have := ((memW' v).mp (h ▸ hvW)).2
      rw [real_inner_self_eq_norm_sq, hv1] at this
      norm_num at this
    have hr' : Module.finrank ℝ W' ≤ m := by
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
    have hinv : ∀ x ∈ W', T x ∈ W' := by
      intro x hx
      rw [memW'] at hx ⊢
      refine ⟨hW x hx.1, ?_⟩
      rw [← hT, hTv, real_inner_smul_left, hx.2, mul_zero]
    set a := ⟪v, u⟫_ℝ with ha
    set u' := u - a • v with hu'
    have hu'W : u' ∈ W' := by
      rw [memW']
      refine ⟨W.sub_mem hu (W.smul_mem _ hvW), ?_⟩
      rw [hu', inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv1]
      simp [ha]
    obtain ⟨e, w, he, hw, hm⟩ := ih W' hr' hinv u' hu'W
    have pv : ∀ d : ℕ, (T ^ d) v = l ^ d • v := by
      intro d
      induction d with
      | zero => simp
      | succ d hd => rw [pow_succ', mul_apply_eq_comp, hd, map_smul, hTv, smul_smul, pow_succ]
    have pW : ∀ d : ℕ, (T ^ d) u' ∈ W' := by
      intro d
      induction d with
      | zero => simpa using hu'W
      | succ d hd => rw [pow_succ', mul_apply_eq_comp]; exact hinv _ hd
    refine ⟨Fin.cons l e, Fin.cons (a ^ 2) w, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa [hv1] using hb v
      · simpa using he i
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using sq_nonneg a
      · simpa using hw i
    · intro d
      have eu : u = a • v + u' := by rw [hu']; abel
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hm d]
      have h1 : ⟪v, (T ^ d) u'⟫_ℝ = 0 := ((memW' _).mp (pW d)).2
      have h2 : ⟪u', v⟫_ℝ = 0 := by rw [real_inner_comm]; exact ((memW' _).mp hu'W).2
      conv_lhs => rw [eu]
      simp only [map_add, map_smul, pv, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, h1, h2, real_inner_self_eq_norm_sq, hv1]
      ring

end Spectral

/-! ## The two polynomials -/

/-- `V n x = n + 2 ∑_{k=1}^{n-1} (n-k) x^k`: variance of an `n`-term sum of a unit mode with
eigenvalue `x`. -/
def V (n : ℕ) (x : ℝ) : ℝ := n + 2 * ∑ k ∈ range n, ((n : ℝ) - (k + 1)) * x ^ (k + 1)

/-- `D n x = n (1 - x²) + x² V n x`: variance of the sum of its tangent copies. -/
def D (n : ℕ) (x : ℝ) : ℝ := n * (1 - x ^ 2) + x ^ 2 * V n x

theorem V_succ (n : ℕ) (x : ℝ) : V (n + 1) x = V n x + (1 + 2 * ∑ k ∈ range n, x ^ (k + 1)) := by
  unfold V
  rw [sum_range_succ]
  have : ∑ k ∈ range n, (((n + 1 : ℕ) : ℝ) - (k + 1)) * x ^ (k + 1) =
      ∑ k ∈ range n, ((n : ℝ) - (k + 1)) * x ^ (k + 1) + ∑ k ∈ range n, x ^ (k + 1) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    push_cast; ring
  rw [this]; push_cast; ring

theorem V_eq_sum (n : ℕ) (x : ℝ) :
    V n x = ∑ i ∈ range n, ∑ j ∈ range n, x ^ ((i - j) + (j - i)) := by
  induction n with
  | zero => simp [V]
  | succ n ih =>
    have hrefl : ∑ i ∈ range n, x ^ (n - i) = ∑ k ∈ range n, x ^ (k + 1) := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      congr 1; omega
    rw [V_succ, ih, sum_range_succ, sum_congr rfl fun i _ => sum_range_succ _ n, sum_add_distrib,
      sum_range_succ (fun j => x ^ ((n - j) + (j - n)))]
    have a : ∑ i ∈ range n, x ^ ((i - n) + (n - i)) = ∑ k ∈ range n, x ^ (k + 1) := by
      rw [← hrefl]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      congr 1; omega
    have b : ∑ i ∈ range n, x ^ ((n - i) + (i - n)) = ∑ k ∈ range n, x ^ (k + 1) := by
      rw [← hrefl]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      congr 1; omega
    rw [a, b]; simp; ring

theorem le_V {n : ℕ} {x : ℝ} (hx : 0 ≤ x) : (n : ℝ) ≤ V n x := by
  unfold V
  have : 0 ≤ ∑ k ∈ range n, ((n : ℝ) - (k + 1)) * x ^ (k + 1) := by
    refine sum_nonneg fun k hk => mul_nonneg ?_ (pow_nonneg hx _)
    rw [mem_range] at hk
    have : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
    push_cast at this; linarith
  linarith

theorem V_le {n : ℕ} {x : ℝ} (h1 : -1 ≤ x) (h0 : x ≤ 0) : V n x ≤ n := by
  induction n with
  | zero => simp [V]
  | succ n ih =>
    have g : ∑ k ∈ range n, x ^ (k + 1) ≤ 0 := by
      have e : (1 - x) * ∑ k ∈ range n, x ^ (k + 1) = x * (1 - x ^ n) := by
        have := mul_neg_geom_sum x n
        rw [← this]
        simp only [pow_succ, ← sum_mul]; ring
      have hp : x ^ n ≤ 1 := by
        have := pow_le_one₀ (n := n) (abs_nonneg x) (abs_le.mpr ⟨h1, by linarith⟩)
        exact (le_abs_self _).trans (by rwa [abs_pow])
      have : (1 - x) * ∑ k ∈ range n, x ^ (k + 1) ≤ 0 := by
        rw [e]; exact mul_nonpos_of_nonpos_of_nonneg h0 (by linarith)
      by_contra h
      have := mul_pos (show 0 < 1 - x by linarith) (not_le.mp h)
      linarith
    rw [V_succ]; push_cast; linarith

theorem D_sub_V (n : ℕ) (x : ℝ) : D n x - V n x = (1 - x ^ 2) * (n - V n x) := by
  unfold D; ring

theorem D_pos {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) : 0 < D n x := by
  have h := mul_le_mul_of_nonneg_left (le_V (n := n) hx) (sq_nonneg x)
  have : (0 : ℝ) < n := by exact_mod_cast hn
  unfold D; nlinarith

theorem V_one (n : ℕ) : V n 1 = (n : ℝ) ^ 2 := by rw [V_eq_sum]; simp [sq]
theorem V_zero (n : ℕ) : V n 0 = n := by simp [V]

/-! ## The best factor -/

/-- The best factor for reversible chains: the largest value of `V n x / D n x`, `0 ≤ x ≤ 1`. -/
noncomputable def revFactor (n : ℕ) : ℝ := sSup ((fun x => V n x / D n x) '' Set.Icc 0 1)

theorem continuous_V (n : ℕ) : Continuous (V n) := by unfold V; fun_prop
theorem continuous_D (n : ℕ) : Continuous (D n) := by
  have := continuous_V n
  unfold D; fun_prop

theorem revFactor_isGreatest (n : ℕ) (hn : 0 < n) :
    IsGreatest ((fun x => V n x / D n x) '' Set.Icc 0 1) (revFactor n) := by
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    ((continuous_V n).continuousOn.div (continuous_D n).continuousOn
      fun y (hy : y ∈ Set.Icc (0 : ℝ) 1) => (D_pos hn hy.1).ne')
  have h : IsGreatest ((fun x => V n x / D n x) '' Set.Icc 0 1) (V n x / D n x) := by
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hm hy
  rw [show revFactor n = V n x / D n x from h.csSup_eq]
  exact h

theorem exists_max (n : ℕ) (hn : 0 < n) : ∃ x ∈ Set.Icc (0 : ℝ) 1,
    V n x = revFactor n * D n x ∧ ∀ y ∈ Set.Icc (0 : ℝ) 1, V n y ≤ revFactor n * D n y := by
  obtain ⟨⟨x, hx, he⟩, hm⟩ := revFactor_isGreatest n hn
  refine ⟨x, hx, ?_, fun y hy => ?_⟩
  · rw [← he]; exact (div_mul_cancel₀ _ (D_pos hn hx.1).ne').symm
  · rw [← div_le_iff₀ (D_pos hn hy.1)]
    exact hm ⟨y, hy, rfl⟩

theorem one_le_revFactor (n : ℕ) (hn : 0 < n) : 1 ≤ revFactor n := by
  obtain ⟨_, _, _, h⟩ := exists_max n hn
  have h0 := h 0 ⟨le_rfl, zero_le_one⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [D, V_zero] at h0
  nlinarith

theorem one_lt_revFactor (n : ℕ) (hn : 1 < n) : 1 < revFactor n := by
  obtain ⟨_, _, _, h⟩ := exists_max n (by omega)
  have h0 := h (1 / 2) ⟨by norm_num, by norm_num⟩
  have hD := D_pos (n := n) (by omega) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have hV : (n : ℝ) < V n (1 / 2) := by
    unfold V
    have : 0 < ∑ k ∈ range n, ((n : ℝ) - (k + 1)) * (1 / 2 : ℝ) ^ (k + 1) := by
      refine sum_pos' (fun k hk => mul_nonneg ?_ (by positivity)) ⟨0, by simp; omega, ?_⟩
      · rw [mem_range] at hk
        have : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
        push_cast at this; linarith
      · have : (1 : ℝ) < n := by exact_mod_cast hn
        refine mul_pos ?_ (by positivity)
        push_cast; linarith
    linarith
  have hs := D_sub_V n (1 / 2)
  by_contra hc
  have : revFactor n * D n (1 / 2) ≤ 1 * D n (1 / 2) :=
    mul_le_mul_of_nonneg_right (not_lt.mp hc) hD.le
  nlinarith

/-- For two terms the factor is `4/3`. -/
theorem revFactor_two : revFactor 2 = 4 / 3 := by
  refine IsGreatest.csSup_eq ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩, ?_⟩
  · norm_num [V, D, sum_range_succ]
  · rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [div_le_iff₀ (D_pos two_pos hy.1)]
    have e1 : V 2 y = 2 + 2 * y := by simp [V, sum_range_succ]; ring
    have e2 : D 2 y = 2 + 2 * y ^ 3 := by rw [D, e1]; push_cast; ring
    rw [e1, e2]
    nlinarith [mul_nonneg (show 0 ≤ 1 + y by linarith [hy.1]) (sq_nonneg (1 - 2 * y))]

/-! ## The maximum is reached once -/

section Tails
variable (a : ℕ → ℝ) (n : ℕ)

/-- Tail sums of a finite sequence. -/
def tail (j : ℕ) : ℝ := ∑ k ∈ range n, if j ≤ k then a k else 0

theorem tail_split (j : ℕ) (hj : j < n) : tail a n j = a j + tail a n (j + 1) := by
  unfold tail
  have : ∀ k ∈ range n, (if j ≤ k then a k else 0) =
      (if k = j then a j else 0) + if j + 1 ≤ k then a k else 0 := by
    intro k _
    rcases lt_trichotomy k j with h | h | h
    · simp [show ¬ j ≤ k by omega, show k ≠ j by omega, show ¬ j + 1 ≤ k by omega]
    · subst h; simp
    · simp [show j ≤ k by omega, show k ≠ j by omega, show j + 1 ≤ k by omega]
  rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq' (range n) j]
  simp [hj]

theorem tail_zero_of_le (j : ℕ) (hj : n ≤ j) : tail a n j = 0 :=
  sum_eq_zero fun k hk => ite_eq_right (by rw [mem_range] at hk; omega)

variable {a n}

theorem tail_nonneg (ha : ∀ k, 0 ≤ a k) (j : ℕ) : 0 ≤ tail a n j :=
  sum_nonneg fun k _ => by split_ifs; exacts [ha k, le_rfl]

/-- Log-concavity in the form `a_m a_{k+1} ≤ a_{m+1} a_k` for `m ≤ k` passes to tails. -/
theorem tail_step (h0 : ∀ k, n ≤ k → a k = 0) (hc : ∀ m k, m ≤ k → a m * a (k + 1) ≤ a (m + 1) * a k)
    (m : ℕ) : tail a n m * tail a n (m + 2) ≤ tail a n (m + 1) ^ 2 := by
  rcases Nat.lt_or_ge (m + 1) n with h | h
  · have key : a m * tail a n (m + 2) ≤ a (m + 1) * tail a n (m + 1) := by
      have e : a m * tail a n (m + 2) = ∑ k ∈ range n, a m * if m + 1 ≤ k then a (k + 1) else 0 := by
        unfold tail
        rw [mul_sum]
        have s1 := sum_range_succ' (fun k => a m * if m + 2 ≤ k then a k else 0) n
        have s2 := sum_range_succ (fun k => a m * if m + 2 ≤ k then a k else 0) n
        rw [h0 n le_rfl] at s2
        simp only [ite_self, mul_zero, add_zero, show ¬ m + 2 ≤ 0 by omega, ite_false] at s1 s2
        rw [← s2, s1]
        refine sum_congr rfl fun k _ => ?_
        simp only [show (m + 2 ≤ k + 1) = (m + 1 ≤ k) from by
          apply propext; constructor <;> intro <;> omega]
      rw [e, tail, mul_sum]
      refine sum_le_sum fun k _ => ?_
      split_ifs with hk
      · exact hc m k (by omega)
      · simp
    rw [tail_split a n m (by omega), tail_split a n (m + 1) h] at *
    nlinarith
  · rw [tail_zero_of_le a n (m + 2) (by omega), mul_zero]; positivity

theorem tail_ratio (ha : ∀ k, 0 ≤ a k) (h0 : ∀ k, n ≤ k → a k = 0) (hpos : ∀ k, k < n → 0 < a k)
    (hc : ∀ m k, m ≤ k → a m * a (k + 1) ≤ a (m + 1) * a k) (i j : ℕ) :
    tail a n (i + j) * tail a n 0 ≤ tail a n i * tail a n j := by
  have tpos : ∀ j, j < n → 0 < tail a n j := fun j hj => by
    rw [tail_split a n j hj]; have := hpos j hj; have := tail_nonneg (n := n) ha (j + 1); linarith
  have step : ∀ i j, tail a n (i + j + 1) * tail a n j ≤ tail a n (i + j) * tail a n (j + 1) := by
    intro i
    induction i with
    | zero => intro j; rw [zero_add, mul_comm]
    | succ i ih =>
      intro j
      rcases Nat.lt_or_ge (i + j + 1) n with h | h
      · have h1 := ih j
        have h2 := tail_step h0 hc (i + j)
        have p1 := tpos (i + j) (by omega)
        have p2 := tpos (i + j + 1) h
        have pj := tail_nonneg (n := n) ha j
        rw [show i + 1 + j + 1 = i + j + 2 by omega, show i + 1 + j = i + j + 1 by omega]
        have a1 := mul_le_mul_of_nonneg_right h2 pj
        have a2 := mul_le_mul_of_nonneg_left h1 p2.le
        have : tail a n (i + j) * (tail a n (i + j + 2) * tail a n j) ≤
            tail a n (i + j) * (tail a n (i + j + 1) * tail a n (j + 1)) := by nlinarith
        exact le_of_mul_le_mul_left this p1
      · rw [tail_zero_of_le a n (i + 1 + j + 1) (by omega), zero_mul]
        exact mul_nonneg (tail_nonneg ha _) (tail_nonneg ha _)
  induction j with
  | zero => simp
  | succ j ih =>
    rcases Nat.lt_or_ge j n with h | h
    · have h1 := step i j
      have p := tpos j h
      have a1 := mul_le_mul_of_nonneg_right h1 (tail_nonneg (n := n) ha 0)
      have a2 := mul_le_mul_of_nonneg_right ih (tail_nonneg (n := n) ha (j + 1))
      have : tail a n j * (tail a n (i + (j + 1)) * tail a n 0) ≤
          tail a n j * (tail a n i * tail a n (j + 1)) := by
        rw [← add_assoc]; nlinarith
      exact le_of_mul_le_mul_left this p
    · rw [tail_zero_of_le a n (i + (j + 1)) (by omega), zero_mul]
      exact mul_nonneg (tail_nonneg ha _) (tail_nonneg ha _)

theorem count_one (N k : ℕ) (hk : k ≤ N) :
    ∑ i ∈ range N, (if i + 1 ≤ k then (1 : ℝ) else 0) = k := by
  rw [← sum_filter]
  have : (range N).filter (fun i => i + 1 ≤ k) = range k := by
    ext i; simp only [mem_filter, mem_range]; omega
  rw [this]; simp

theorem count_two (N k : ℕ) (hk : k ≤ N) :
    ∑ i ∈ range N, ∑ j ∈ range N, (if (i + 1) + (j + 1) ≤ k then (1 : ℝ) else 0) =
      k * (k - 1) / 2 := by
  have inner : ∀ i ∈ range N, ∑ j ∈ range N, (if (i + 1) + (j + 1) ≤ k then (1 : ℝ) else 0) =
      ((k - (i + 1) : ℕ) : ℝ) := by
    intro i _
    rw [← count_one N (k - (i + 1)) (by omega)]
    refine sum_congr rfl fun j _ => ?_
    congr 1; apply propext; omega
  rw [sum_congr rfl inner]
  have cut : ∑ i ∈ range N, ((k - (i + 1) : ℕ) : ℝ) = ∑ i ∈ range k, ((k - (i + 1) : ℕ) : ℝ) := by
    refine (sum_subset (range_subset_range.mpr hk) fun i _ hi => ?_).symm
    rw [mem_range] at hi
    rw [show k - (i + 1) = 0 by omega]; simp
  rw [cut, sum_congr rfl fun i hi => by rw [Nat.cast_sub (by rw [mem_range] at hi; omega)]]
  clear cut inner hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have : ∑ i ∈ range k, (((k + 1 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ)) =
        ∑ i ∈ range k, ((k : ℝ) - ((i + 1 : ℕ) : ℝ)) + k := by
      rw [show (k : ℝ) = ∑ i ∈ range k, (1 : ℝ) by simp, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [sum_const, card_range, nsmul_eq_mul, mul_one]; push_cast; ring
    rw [this, ih]; push_cast; ring

/-- For a log-concave sequence `∑ k(k-1) a_k · ∑ a_k ≤ 2 (∑ k a_k)²`. -/
theorem second_moment (ha : ∀ k, 0 ≤ a k) (h0 : ∀ k, n ≤ k → a k = 0)
    (hpos : ∀ k, k < n → 0 < a k)
    (hc : ∀ m k, m ≤ k → a m * a (k + 1) ≤ a (m + 1) * a k) :
    (∑ k ∈ range n, (k : ℝ) * (k - 1) * a k) * (∑ k ∈ range n, a k) ≤
      2 * (∑ k ∈ range n, (k : ℝ) * a k) ^ 2 := by
  have t0 : tail a n 0 = ∑ k ∈ range n, a k := by simp [tail]
  have t1 : ∑ i ∈ range n, tail a n (i + 1) = ∑ k ∈ range n, (k : ℝ) * a k := by
    unfold tail
    rw [sum_comm]
    refine sum_congr rfl fun k hk => ?_
    rw [← count_one n k (by rw [mem_range] at hk; omega), sum_mul]
    exact sum_congr rfl fun i _ => by split_ifs <;> simp
  have t2 : ∑ i ∈ range n, ∑ j ∈ range n, tail a n ((i + 1) + (j + 1)) =
      ∑ k ∈ range n, (k : ℝ) * (k - 1) / 2 * a k := by
    unfold tail
    rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
    refine sum_congr rfl fun k hk => ?_
    rw [← count_two n k (by rw [mem_range] at hk; omega), sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by split_ifs <;> simp
  have main : (∑ i ∈ range n, ∑ j ∈ range n, tail a n ((i + 1) + (j + 1))) * tail a n 0 ≤
      (∑ i ∈ range n, tail a n (i + 1)) ^ 2 := by
    rw [sq, sum_mul_sum, sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [sum_mul]
    exact sum_le_sum fun j _ => tail_ratio ha h0 hpos hc (i + 1) (j + 1)
  rw [t2, t1, t0] at main
  have : ∑ k ∈ range n, (k : ℝ) * (k - 1) * a k =
      2 * ∑ k ∈ range n, (k : ℝ) * (k - 1) / 2 * a k := by
    rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
  rw [this]; linarith

end Tails

/-! ## Reversible chains: both variances from one finite measure -/

section Reversible

variable {S : Type*} [Fintype S] {π : S → ℝ} {P : S → S → ℝ}

/-- Detailed balance. -/
def IsReversible (π : S → ℝ) (P : S → S → ℝ) : Prop := ∀ s t, π s * P s t = π t * P t s

/-- The symmetric operator with matrix `√(P s t · P t s)`. -/
noncomputable def symOp (P : S → S → ℝ) : EuclideanSpace ℝ S →ₗ[ℝ] EuclideanSpace ℝ S where
  toFun v := WithLp.toLp 2 fun s => ∑ t, Real.sqrt (P s t * P t s) * v t
  map_add' u v := by
    ext s
    simp only [PiLp.add_apply, mul_add, sum_add_distrib]
  map_smul' c v := by
    ext s
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun t _ => by ring

theorem symOp_symm (u v : EuclideanSpace ℝ S) : ⟪symOp P u, v⟫_ℝ = ⟪u, symOp P v⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  change ∑ s, v s * (∑ t, Real.sqrt (P s t * P t s) * u t) =
    ∑ s, (∑ t, Real.sqrt (P s t * P t s) * v t) * u s
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun s _ => ?_
  rw [mul_comm (P s t)]; ring

theorem symOp_bound (hP : IsStochastic P) (v : EuclideanSpace ℝ S) :
    |⟪v, symOp P v⟫_ℝ| ≤ ‖v‖ ^ 2 := by
  have hn : ‖v‖ ^ 2 = ∑ s, v s ^ 2 := EuclideanSpace.real_norm_sq_eq v
  have hi : ⟪v, symOp P v⟫_ℝ = ∑ s, ∑ t, Real.sqrt (P s t * P t s) * v t * v s := by
    rw [PiLp.inner_apply]
    change ∑ s, (∑ t, Real.sqrt (P s t * P t s) * v t) * v s = _
    exact sum_congr rfl fun s _ => sum_mul _ _ _
  have h1 : ∑ s, ∑ t, P s t * v s ^ 2 = ‖v‖ ^ 2 := by
    rw [hn]; exact sum_congr rfl fun s _ => by rw [← sum_mul, hP.2, one_mul]
  have h2 : ∑ s, ∑ t, P t s * v t ^ 2 = ‖v‖ ^ 2 := by rw [sum_comm]; exact h1
  rw [hi]
  calc |∑ s, ∑ t, Real.sqrt (P s t * P t s) * v t * v s|
      ≤ ∑ s, ∑ t, |Real.sqrt (P s t * P t s) * v t * v s| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ s, ∑ t, (P s t * v s ^ 2 + P t s * v t ^ 2) / 2 := by
        refine sum_le_sum fun s _ => sum_le_sum fun t _ => ?_
        have a := Real.sq_sqrt (hP.1 s t)
        have b := Real.sq_sqrt (hP.1 t s)
        rw [Real.sqrt_mul (hP.1 s t), abs_mul, abs_mul,
          abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
        have c := sq_nonneg (Real.sqrt (P s t) * |v s| - Real.sqrt (P t s) * |v t|)
        have d : (Real.sqrt (P s t) * |v s| - Real.sqrt (P t s) * |v t|) ^ 2 =
            Real.sqrt (P s t) ^ 2 * |v s| ^ 2 + Real.sqrt (P t s) ^ 2 * |v t| ^ 2 -
              2 * (Real.sqrt (P s t) * Real.sqrt (P t s) * |v t| * |v s|) := by ring
        rw [d, a, b, sq_abs, sq_abs] at c
        linarith
    _ = ‖v‖ ^ 2 := by
        simp only [← sum_div, sum_add_distrib, h1, h2]; ring

/-- An observable as a vector, weighted by the square root of the stationary law. -/
noncomputable def obsVec (π : S → ℝ) (g : S → ℝ) : EuclideanSpace ℝ S :=
  WithLp.toLp 2 fun s => Real.sqrt (π s) * g s

theorem symOp_obsVec (hP : IsStochastic P) (hπ : IsStationary π P) (hr : IsReversible π P)
    (g : S → ℝ) : symOp P (obsVec π g) = obsVec π (forecastOp P g) := by
  ext s
  change ∑ t, Real.sqrt (P s t * P t s) * (Real.sqrt (π t) * g t) =
    Real.sqrt (π s) * ∑ t, P s t * g t
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  have : Real.sqrt (P s t * P t s) * Real.sqrt (π t) = Real.sqrt (π s) * P s t := by
    rw [← Real.sqrt_mul (mul_nonneg (hP.1 s t) (hP.1 t s))]
    have : P s t * P t s * π t = π s * (P s t) ^ 2 := by
      have := hr s t
      linear_combination (-(P s t)) * this
    rw [this, Real.sqrt_mul (hπ.1 s), Real.sqrt_sq (hP.1 s t)]
  linear_combination (g t) * this

theorem symOp_pow (hP : IsStochastic P) (hπ : IsStationary π P) (hr : IsReversible π P)
    (g : S → ℝ) (d : ℕ) : (symOp P ^ d) (obsVec π g) = obsVec π ((forecastOp P)^[d] g) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, symOp_obsVec hP hπ hr, Function.iterate_succ_apply']

theorem inner_obsVec (hπ : IsStationary π P) (φ ψ : S → ℝ) :
    ⟪obsVec π φ, obsVec π ψ⟫_ℝ = ∑ s, π s * (φ s * ψ s) := by
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun s _ => ?_
  have h := Real.mul_self_sqrt (hπ.1 s)
  change (Real.sqrt (π s) * ψ s) * (Real.sqrt (π s) * φ s) = _
  linear_combination (φ s * ψ s) * h

/-- Spectral representation: one finite measure on `[-1, 1]` gives all products of iterated
forecasts. -/
theorem corr_moments (hP : IsStochastic P) (hπ : IsStationary π P) (hr : IsReversible π P)
    (f : S → ℝ) : ∃ (m : ℕ) (e w : Fin m → ℝ), (∀ i, |e i| ≤ 1) ∧ (∀ i, 0 ≤ w i) ∧
      ∀ a b : ℕ, ∑ s, π s * ((forecastOp P)^[a] f s * (forecastOp P)^[b] f s) =
        ∑ i, w i * e i ^ (a + b) := by
  obtain ⟨e, w, he, hw, hm⟩ := exists_moments (symOp P) symOp_symm (symOp_bound hP) _ ⊤ le_rfl
    (fun _ _ => Submodule.mem_top) (obsVec π f) Submodule.mem_top
  refine ⟨_, e, w, he, hw, ?_⟩
  have key : ∀ a b : ℕ, ⟪(symOp P ^ a) (obsVec π f), (symOp P ^ b) (obsVec π f)⟫_ℝ =
      ⟪obsVec π f, (symOp P ^ (a + b)) (obsVec π f)⟫_ℝ := by
    intro a
    induction a with
    | zero => intro b; simp
    | succ a ih =>
      intro b
      rw [pow_succ', mul_apply_eq_comp, symOp_symm, ← mul_apply_eq_comp, ← pow_succ', ih]
      congr 3; omega
  intro a b
  rw [← hm (a + b), ← key, symOp_pow hP hπ hr, symOp_pow hP hπ hr, inner_obsVec hπ]

/-- Both variances of a reversible chain as mixtures of `V n x` and `D n x`. -/
theorem modes (hP : IsStochastic P) (hπ : IsStationary π P) (hr : IsReversible π P)
    (f : S → ℝ) : ∃ (m : ℕ) (e w : Fin m → ℝ), (∀ i, |e i| ≤ 1) ∧ (∀ i, 0 ≤ w i) ∧
      (∀ a b : ℕ, ∑ s, π s * ((forecastOp P)^[a] (fun s => f s - mean π f) s *
        (forecastOp P)^[b] (fun s => f s - mean π f) s) = ∑ i, w i * e i ^ (a + b)) ∧
      (∀ n, varOriginal π P f n = ∑ i, w i * V n (e i)) ∧
      (∀ n, varCopy π P f n = ∑ i, w i * D n (e i)) := by
  obtain ⟨m, e, w, he, hw, h⟩ := corr_moments hP hπ hr fun s => f s - mean π f
  have h1 : ∀ d, corr π P (fun s => f s - mean π f) (fun s => f s - mean π f) d =
      ∑ i, w i * e i ^ d := fun d => by
    rw [← zero_add d, ← h 0 d, zero_add]; rfl
  have h2 : ∀ d, corr π P (forecastOp P fun s => f s - mean π f)
      (forecastOp P fun s => f s - mean π f) d = ∑ i, w i * e i ^ (d + 2) := fun d => by
    rw [show d + 2 = 1 + (d + 1) by omega, ← h 1 (d + 1)]; rfl
  have swap : ∀ (n : ℕ) (g : Fin m → ℕ → ℝ),
      ∑ i ∈ range n, ∑ j ∈ range n, ∑ l, w l * g l ((i - j) + (j - i)) =
        ∑ l, w l * ∑ i ∈ range n, ∑ j ∈ range n, g l ((i - j) + (j - i)) := by
    intro n g
    simp only [mul_sum]
    rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
  refine ⟨m, e, w, he, hw, h, fun n => ?_, fun n => ?_⟩
  · rw [varOriginal_eq hP hπ, lagSum]
    simp only [h1]
    rw [swap n fun l d => e l ^ d]
    exact sum_congr rfl fun l _ => by rw [V_eq_sum]
  · rw [varCopy_eq hP hπ, lagSum, innovationVar]
    simp only [h1, h2]
    rw [swap n fun l d => e l ^ (d + 2), ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [D, V_eq_sum]
    simp only [pow_add, ← sum_mul, pow_zero, zero_add]
    ring

end Reversible

/-! ## The symmetric two-state chain -/

section TwoState

/-- Value `1` or `-1` of a state. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- The chain on two states that stays with probability `(1+x)/2` and moves otherwise. -/
noncomputable def twoP (x : ℝ) (s t : Bool) : ℝ := if s = t then (1 + x) / 2 else (1 - x) / 2

/-- The uniform law on two states. -/
noncomputable def twoLaw (_ : Bool) : ℝ := 1 / 2

theorem twoP_stochastic {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) : IsStochastic (twoP x) := by
  constructor
  · intro s t; unfold twoP; split_ifs <;> linarith
  · intro s; cases s <;> simp [twoP] <;> ring

theorem twoLaw_stationary (x : ℝ) : IsStationary twoLaw (twoP x) := by
  refine ⟨fun _ => by norm_num [twoLaw], by norm_num [twoLaw], fun t => ?_⟩
  cases t <;> simp [twoP, twoLaw] <;> ring

theorem two_reversible (x : ℝ) : IsReversible twoLaw (twoP x) := by
  intro s t; simp only [twoLaw, twoP, eq_comm]

theorem forecast_sgn (x c : ℝ) :
    (forecastOp (twoP x) fun s => c * sgn s) = fun s => (c * x) * sgn s := by
  funext s
  cases s <;> simp [forecastOp, twoP, sgn] <;> ring

theorem iterate_sgn (x c : ℝ) (d : ℕ) :
    (forecastOp (twoP x))^[d] (fun s => c * sgn s) = fun s => (c * x ^ d) * sgn s := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih, forecast_sgn]
    funext s; rw [pow_succ]; ring

theorem corr_sgn (x c : ℝ) (d : ℕ) :
    corr twoLaw (twoP x) (fun s => c * sgn s) (fun s => c * sgn s) d = c ^ 2 * x ^ d := by
  unfold corr
  rw [iterate_sgn]
  simp [twoLaw, sgn]; ring

theorem two_variances {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) (n : ℕ) :
    varOriginal twoLaw (twoP x) sgn n = V n x ∧ varCopy twoLaw (twoP x) sgn n = D n x := by
  have hP := twoP_stochastic h1 h2
  have hπ := twoLaw_stationary x
  have hm : (fun s => sgn s - mean twoLaw sgn) = fun s => 1 * sgn s := by
    funext s; simp [mean, twoLaw, sgn]
  have c1 : ∀ d, corr twoLaw (twoP x) (fun s => 1 * sgn s) (fun s => 1 * sgn s) d = x ^ d :=
    fun d => by rw [corr_sgn]; ring
  have c2 : ∀ d, corr twoLaw (twoP x) (fun s => 1 * x * sgn s) (fun s => 1 * x * sgn s) d =
      x ^ 2 * x ^ d := fun d => by rw [corr_sgn]; ring
  constructor
  · rw [varOriginal_eq hP hπ, hm, lagSum, V_eq_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => c1 _
  · rw [varCopy_eq hP hπ, hm, lagSum, innovationVar, forecast_sgn, D, V_eq_sum, c1, c2]
    rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => c2 _]
    simp only [← mul_sum, pow_zero]
    ring

theorem V_nonneg {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) (n : ℕ) : 0 ≤ V n x := by
  rw [← (two_variances h1 h2 n).1]
  exact sum_nonneg fun ω _ => mul_nonneg
    (pathWeight_nonneg _ _ (twoP_stochastic h1 h2) (twoLaw_stationary x) n ω) (sq_nonneg _)

theorem D_nonneg {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) (n : ℕ) : 0 ≤ D n x := by
  have h := mul_nonneg (sq_nonneg x) (V_nonneg h1 h2 n)
  have : 0 ≤ (n : ℝ) * (1 - x ^ 2) := mul_nonneg (Nat.cast_nonneg n) (by nlinarith)
  unfold D; linarith

theorem two_primitive {x : ℝ} (h0 : -1 < x) (h1 : x < 1) :
    ∃ N, 0 < N ∧ ∀ s t, 0 < (Matrix.of (twoP x) ^ N) s t :=
  ⟨1, one_pos, fun s t => by
    rw [pow_one, Matrix.of_apply]; unfold twoP; split_ifs <;> linarith⟩

end TwoState

/-! ## Headline statements -/

/-- The bound holds for each eigenvalue in `[-1, 1]`. -/
theorem V_le_mul_D (n : ℕ) (hn : 0 < n) {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) :
    V n x ≤ revFactor n * D n x := by
  rcases le_or_gt 0 x with h | h
  · obtain ⟨_, _, _, hm⟩ := exists_max n hn
    exact hm x ⟨h, h2⟩
  · have a := D_sub_V n x
    have b : 0 ≤ (1 - x ^ 2) * (n - V n x) :=
      mul_nonneg (by nlinarith) (by linarith [V_le (n := n) h1 h.le])
    have c := mul_le_mul_of_nonneg_right (one_le_revFactor n hn) (D_nonneg h1 h2 n)
    linarith

/-- **Theorem, part (a).** The variance bound for every stationary reversible finite chain. -/
theorem reversible_bound {S : Type*} [Fintype S] {π : S → ℝ} {P : S → S → ℝ}
    (hP : IsStochastic P) (hπ : IsStationary π P) (hr : IsReversible π P) (f : S → ℝ) (n : ℕ)
    (hn : 0 < n) : varOriginal π P f n ≤ revFactor n * varCopy π P f n := by
  obtain ⟨m, e, w, he, hw, _, h1, h2⟩ := modes hP hπ hr f
  rw [h1, h2, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have := mul_le_mul_of_nonneg_left
    (V_le_mul_D n hn (abs_le.mp (he i)).1 (abs_le.mp (he i)).2) (hw i)
  linarith

/-- Two terms: the factor `4/3`. -/
theorem two_term_bound {S : Type*} [Fintype S] {π : S → ℝ} {P : S → S → ℝ}
    (hP : IsStochastic P) (hπ : IsStationary π P) (hr : IsReversible π P) (f : S → ℝ) :
    varOriginal π P f 2 ≤ 4 / 3 * varCopy π P f 2 := by
  rw [← revFactor_two]; exact reversible_bound hP hπ hr f 2 two_pos

/-- A stationary reversible finite Markov chain with a real observable. The last field says that
some power of the transition matrix is entrywise positive: irreducible and aperiodic. -/
structure ReversibleChain where
  /-- the state space -/
  State : Type
  [fintype : Fintype State]
  [decEq : DecidableEq State]
  /-- the stationary law -/
  law : State → ℝ
  /-- the transition matrix -/
  step : State → State → ℝ
  /-- the observable -/
  observable : State → ℝ
  stochastic : IsStochastic step
  stationary : IsStationary law step
  reversible : IsReversible law step
  primitive : ∃ N, 0 < N ∧ ∀ s t, 0 < (Matrix.of step ^ N) s t

namespace ReversibleChain
attribute [instance] fintype decEq

/-- Variance of the original `n`-term sum. -/
def original (C : ReversibleChain) (n : ℕ) : ℝ := varOriginal C.law C.step C.observable n

/-- Variance of the tangent-copy sum. -/
def copy (C : ReversibleChain) (n : ℕ) : ℝ := varCopy C.law C.step C.observable n

/-- The symmetric two-state chain with eigenvalue `x`. -/
noncomputable def two (x : ℝ) (h0 : -1 < x) (h1 : x < 1) : ReversibleChain where
  State := Bool
  law := twoLaw
  step := twoP x
  observable := sgn
  stochastic := twoP_stochastic h0.le h1.le
  stationary := twoLaw_stationary x
  reversible := two_reversible x
  primitive := two_primitive h0 h1

end ReversibleChain

/-- All ratios of original to tangent-copy variance over these chains. -/
def ratios (n : ℕ) : Set ℝ :=
  {r | ∃ C : ReversibleChain, 0 < C.copy n ∧ r = C.original n / C.copy n}

/-- The two-state chain whose eigenvalue maximises `V / D` attains the factor. -/
theorem two_attains (n : ℕ) (hn : 0 < n) (y : ℝ) (h1 : -1 < y) (h2 : y < 1) (h3 : 0 ≤ y)
    (h4 : V n y = revFactor n * D n y) : revFactor n ∈ ratios n := by
  obtain ⟨a, b⟩ := two_variances h1.le h2.le n
  have a' : (ReversibleChain.two y h1 h2).original n = V n y := a
  have b' : (ReversibleChain.two y h1 h2).copy n = D n y := b
  refine ⟨.two y h1 h2, ?_, ?_⟩
  · rw [b']; exact D_pos hn h3
  · rw [a', b', h4, mul_div_cancel_right₀ _ (D_pos hn h3).ne']

/-- **Theorem, parts (a) and (c).** The factor is the largest ratio, and it is attained. -/
theorem sharp_factor (n : ℕ) (hn : 0 < n) : IsGreatest (ratios n) (revFactor n) := by
  constructor
  · obtain ⟨x, hx, he, _⟩ := exists_max n hn
    rcases hx.2.eq_or_lt with h | h
    · -- the value at `1` is `1`, which is also the value at `0`
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h1 : revFactor n = 1 := by
        rw [h, D, V_one] at he
        have h2 : (n : ℝ) ^ 2 ≠ 0 := by positivity
        have he' : revFactor n * (n : ℝ) ^ 2 = 1 * (n : ℝ) ^ 2 := by linear_combination -he
        exact mul_right_cancel₀ h2 he'
      exact two_attains n hn 0 (by norm_num) one_pos le_rfl (by simp [h1, D, V_zero])
    · exact two_attains n hn x (by linarith [hx.1]) h hx.1 he
  · rintro _ ⟨C, hC, rfl⟩
    exact (div_le_iff₀ hC).mpr
      (reversible_bound C.stochastic C.stationary C.reversible C.observable n hn)

/-- **Two terms.** The largest ratio is exactly `4/3`. -/
theorem two_terms : IsGreatest (ratios 2) (4 / 3) := by
  rw [← revFactor_two]; exact sharp_factor 2 two_pos

/-! ## The maximum is reached at one point only -/

section Unique

/-- First derivative of `V n`. -/
def V1 (n : ℕ) (x : ℝ) : ℝ := 2 * ∑ k ∈ range n, ((n : ℝ) - (k + 1)) * ((k + 1) * x ^ k)

/-- Second derivative of `V n`. -/
def V2 (n : ℕ) (x : ℝ) : ℝ :=
  2 * ∑ k ∈ range n, ((n : ℝ) - (k + 1)) * ((k + 1) * (k * x ^ (k - 1)))

theorem hasDerivAt_V (n : ℕ) (x : ℝ) : HasDerivAt (V n) (V1 n x) x := by
  unfold V V1
  have h : ∀ k ∈ range n, HasDerivAt (fun x : ℝ => ((n : ℝ) - (k + 1)) * x ^ (k + 1))
      (((n : ℝ) - (k + 1)) * ((k + 1) * x ^ k)) x := by
    intro k _
    have := (hasDerivAt_pow (k + 1) x).const_mul ((n : ℝ) - (k + 1))
    simpa using this
  exact ((HasDerivAt.fun_sum h).const_mul 2).const_add _

theorem hasDerivAt_V1 (n : ℕ) (x : ℝ) : HasDerivAt (V1 n) (V2 n x) x := by
  unfold V1 V2
  have h : ∀ k ∈ range n, HasDerivAt (fun x : ℝ => ((n : ℝ) - (k + 1)) * ((k + 1) * x ^ k))
      (((n : ℝ) - (k + 1)) * ((k + 1) * (k * x ^ (k - 1)))) x := by
    intro k _
    exact ((hasDerivAt_pow k x).const_mul ((k : ℝ) + 1)).const_mul ((n : ℝ) - (k + 1))
  exact (HasDerivAt.fun_sum h).const_mul 2

theorem lt_V {n : ℕ} (hn : 1 < n) {x : ℝ} (hx : 0 < x) : (n : ℝ) < V n x := by
  unfold V
  have : 0 < ∑ k ∈ range n, ((n : ℝ) - (k + 1)) * x ^ (k + 1) := by
    refine sum_pos' (fun k hk => mul_nonneg ?_ (by positivity))
      ⟨0, mem_range.mpr (by omega), ?_⟩
    · rw [mem_range] at hk
      have : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
      push_cast at this; linarith
    · have h1 : (1 : ℝ) < n := by exact_mod_cast hn
      refine mul_pos ?_ (by positivity)
      push_cast; linarith
  linarith

theorem V1_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ V1 n x := by
  unfold V1
  refine mul_nonneg two_pos.le (sum_nonneg fun k hk => mul_nonneg ?_ (by positivity))
  rw [mem_range] at hk
  have : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
  push_cast at this; linarith

/-- The terms of `V n x`. -/
def term (n : ℕ) (x : ℝ) : ℕ → ℝ
  | 0 => n
  | k + 1 => if k + 1 < n then 2 * ((n : ℝ) - (k + 1)) * x ^ (k + 1) else 0

theorem term_sum (m : ℕ) (x : ℝ) (g : ℕ → ℝ) :
    ∑ k ∈ range (m + 1), g k * term (m + 1) x k =
      g 0 * (m + 1 : ℕ) + 2 * ∑ k ∈ range (m + 1),
        g (k + 1) * ((((m + 1 : ℕ) : ℝ) - (k + 1)) * x ^ (k + 1)) := by
  rw [sum_range_succ', sum_range_succ (fun k => g (k + 1) * _), mul_add, mul_sum]
  have z : (((m + 1 : ℕ) : ℝ) - (m + 1)) = 0 := by push_cast; ring
  rw [z]
  have : ∀ k ∈ range m, g (k + 1) * term (m + 1) x (k + 1) =
      2 * (g (k + 1) * ((((m + 1 : ℕ) : ℝ) - (k + 1)) * x ^ (k + 1))) := by
    intro k hk
    rw [mem_range] at hk
    simp only [term, show k + 1 < m + 1 by omega, ite_true]; ring
  rw [sum_congr rfl this]
  simp only [term]; ring

/-- `1 / V n` is convex on `(0, 1)`: the second-moment inequality for the terms of `V n x`. -/
theorem V_mul_V2_le (n : ℕ) (hn : 1 < n) {x : ℝ} (hx : 0 < x) :
    V n x * V2 n x ≤ 2 * V1 n x ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hpos : ∀ k, k < m + 1 → 0 < term (m + 1) x k := by
    intro k hk
    cases k with
    | zero => simp only [term]; positivity
    | succ k =>
      simp only [term, hk, ite_true]
      have : ((k + 1 : ℕ) : ℝ) < (m + 1 : ℕ) := by exact_mod_cast hk
      push_cast at this ⊢
      have h2 : 0 < (m : ℝ) + 1 - (k + 1) := by linarith
      positivity
  have h0 : ∀ k, m + 1 ≤ k → term (m + 1) x k = 0 := by
    intro k hk
    cases k with
    | zero => omega
    | succ k => simp only [term, show ¬ k + 1 < m + 1 by omega, ite_false]
  have ha : ∀ k, 0 ≤ term (m + 1) x k := fun k => by
    rcases Nat.lt_or_ge k (m + 1) with h | h
    · exact (hpos k h).le
    · rw [h0 k h]
  have hlc : ∀ i k, i ≤ k → term (m + 1) x i * term (m + 1) x (k + 1) ≤
      term (m + 1) x (i + 1) * term (m + 1) x k := by
    intro i k hik
    rcases Nat.lt_or_ge (k + 1) (m + 1) with h | h
    · have hkm : (k : ℝ) + 1 ≤ m := by exact_mod_cast (show k + 1 ≤ m by omega)
      have hik' : (i : ℝ) ≤ k := by exact_mod_cast hik
      cases i with
      | zero =>
        cases k with
        | zero => simp only [term, h, ite_true]; rw [mul_comm]
        | succ k =>
          simp only [term, h, show 0 + 1 < m + 1 by omega, show k + 1 < m + 1 by omega, ite_true]
          push_cast at hkm ⊢
          have hx' : 0 < x ^ (k + 1 + 1) := by positivity
          have e1 : (m + 1 : ℝ) * (2 * (m + 1 - (k + 1 + 1)) * x ^ (k + 1 + 1)) =
              (2 * ((m + 1) * (m + 1 - (k + 1 + 1)))) * x ^ (k + 1 + 1) := by ring
          have e2 : 2 * ((m : ℝ) + 1 - (0 + 1)) * x ^ (0 + 1) *
              (2 * (m + 1 - (k + 1)) * x ^ (k + 1)) =
              (4 * (m * (m + 1 - (k + 1)))) * x ^ (k + 1 + 1) := by ring
          rw [e1, e2]
          refine mul_le_mul_of_nonneg_right ?_ hx'.le
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          nlinarith
      | succ i =>
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        simp only [term, h, show i + 1 < m + 1 by omega, show i + 1 + 1 < m + 1 by omega,
          show k + 1 < m + 1 by omega, ite_true]
        push_cast at hkm hik' ⊢
        have hx' : 0 < x ^ (i + k + 3) := by positivity
        have e1 : 2 * ((m : ℝ) + 1 - (i + 1)) * x ^ (i + 1) *
            (2 * (m + 1 - (k + 1 + 1)) * x ^ (k + 1 + 1)) =
            (4 * ((m + 1 - (i + 1)) * (m + 1 - (k + 1 + 1)))) * x ^ (i + k + 3) := by ring
        have e2 : 2 * ((m : ℝ) + 1 - (i + 1 + 1)) * x ^ (i + 1 + 1) *
            (2 * (m + 1 - (k + 1)) * x ^ (k + 1)) =
            (4 * ((m + 1 - (i + 1 + 1)) * (m + 1 - (k + 1)))) * x ^ (i + k + 3) := by ring
        rw [e1, e2]
        refine mul_le_mul_of_nonneg_right ?_ hx'.le
        nlinarith
    · rw [h0 (k + 1) h, mul_zero]; exact mul_nonneg (ha _) (ha _)
  have main := second_moment ha h0 hpos hlc
  have s0 : ∑ k ∈ range (m + 1), term (m + 1) x k = V (m + 1) x := by
    have := term_sum m x fun _ => 1
    simp only [one_mul] at this
    rw [this, V]
  have s1 : ∑ k ∈ range (m + 1), (k : ℝ) * term (m + 1) x k = x * V1 (m + 1) x := by
    rw [term_sum m x fun k => (k : ℝ), V1, Nat.cast_zero, zero_mul, zero_add, mul_left_comm x,
      mul_sum (range (m + 1)) _ x]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    push_cast; ring
  have s2 : ∑ k ∈ range (m + 1), (k : ℝ) * (k - 1) * term (m + 1) x k =
      x ^ 2 * V2 (m + 1) x := by
    rw [term_sum m x fun k => (k : ℝ) * (k - 1), V2, Nat.cast_zero, zero_mul, zero_mul, zero_add,
      mul_left_comm (x ^ 2), mul_sum (range (m + 1)) _ (x ^ 2)]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    cases k with
    | zero => simp
    | succ k => push_cast; ring
  rw [s0, s1, s2] at main
  have hx2 : 0 < x ^ 2 := by positivity
  have : x ^ 2 * (V (m + 1) x * V2 (m + 1) x) ≤ x ^ 2 * (2 * V1 (m + 1) x ^ 2) := by nlinarith
  exact le_of_mul_le_mul_left this hx2

/-- `G = D / V`, whose minimum on `[0, 1]` is `1 / revFactor n`. -/
noncomputable def G (n : ℕ) (x : ℝ) : ℝ := x ^ 2 + (1 - x ^ 2) * n / V n x

/-- First derivative of `G n`. -/
noncomputable def G1 (n : ℕ) (x : ℝ) : ℝ :=
  2 * x - 2 * x * n / V n x - (1 - x ^ 2) * n * V1 n x / V n x ^ 2

theorem D_eq {n : ℕ} {x : ℝ} (h : V n x ≠ 0) : D n x = V n x * G n x := by
  unfold D G; field_simp; ring

theorem hasDerivAt_G {n : ℕ} {x : ℝ} (h : V n x ≠ 0) : HasDerivAt (G n) (G1 n x) x := by
  have a := hasDerivAt_pow 2 x
  have b := (((a.const_sub 1).mul_const (n : ℝ)).div (hasDerivAt_V n x) h)
  refine (a.add b).congr_deriv ?_
  unfold G1; field_simp; push_cast; ring

theorem hasDerivAt_G1 {n : ℕ} {x : ℝ} (h : V n x ≠ 0) : HasDerivAt (G1 n)
    (2 - 2 * n / V n x + 4 * x * n * V1 n x / V n x ^ 2 +
      (1 - x ^ 2) * n * (2 * V1 n x ^ 2 - V n x * V2 n x) / V n x ^ 3) x := by
  have i := (hasDerivAt_id x).const_mul 2
  have v := hasDerivAt_V n x
  have a := i.sub ((i.mul_const (n : ℝ)).div v h)
  have b := ((((hasDerivAt_pow 2 x).const_sub 1).mul_const (n : ℝ)).mul (hasDerivAt_V1 n x)).div
    (v.pow 2) (pow_ne_zero 2 h)
  refine (a.sub b).congr_deriv ?_
  simp only [id, Pi.mul_apply, Pi.pow_apply]
  field_simp; push_cast; ring

theorem G1_strictMono (n : ℕ) (hn : 1 < n) : StrictMonoOn (G1 n) (Set.Ioo 0 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hV : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < V n x := fun x hx => hn0.trans (lt_V hn hx.1)
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    (fun x hx => (hasDerivAt_G1 (hV x hx).ne').continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioo] at hx
  have v := hV x hx
  rw [(hasDerivAt_G1 v.ne').deriv]
  have t1 : 2 * (n : ℝ) / V n x < 2 := by
    rw [div_lt_iff₀ v]; linarith [lt_V hn hx.1]
  have t2 : 0 ≤ 4 * x * n * V1 n x / V n x ^ 2 := by
    have := V1_nonneg n hx.1.le
    have := hx.1
    positivity
  have t3 : 0 ≤ (1 - x ^ 2) * n * (2 * V1 n x ^ 2 - V n x * V2 n x) / V n x ^ 3 := by
    refine div_nonneg (mul_nonneg (mul_nonneg ?_ hn0.le) ?_) (by positivity)
    · nlinarith [hx.1, hx.2]
    · linarith [V_mul_V2_le n hn hx.1]
  linarith

/-- The point of `[0, 1]` where `V / D` is largest is unique and lies strictly inside. -/
theorem exists_unique_max (n : ℕ) (hn : 1 < n) : ∃ x, 0 < x ∧ x < 1 ∧
    V n x = revFactor n * D n x ∧
    ∀ y ∈ Set.Icc (0 : ℝ) 1, V n y = revFactor n * D n y → y = x := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hC := one_lt_revFactor n hn
  obtain ⟨x, hx, he, hmax⟩ := exists_max n (by omega)
  have crit : ∀ y ∈ Set.Icc (0 : ℝ) 1, V n y = revFactor n * D n y →
      y ∈ Set.Ioo (0 : ℝ) 1 ∧ G1 n y = 0 := by
    intro y hy h
    have y0 : y ≠ 0 := by
      rintro rfl
      rw [V_zero, D, V_zero] at h
      nlinarith
    have y1 : y ≠ 1 := by
      rintro rfl
      rw [V_one, D, V_one] at h
      have : 0 < (n : ℝ) ^ 2 := by positivity
      nlinarith
    have hyI : y ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hy.1 (Ne.symm y0), lt_of_le_of_ne hy.2 y1⟩
    have vy := hn0.trans (lt_V hn hyI.1)
    refine ⟨hyI, IsLocalMin.hasDerivAt_eq_zero (f := G n) ?_ (hasDerivAt_G vy.ne')⟩
    filter_upwards [isOpen_Ioo.mem_nhds hyI] with z hz
    have vz := hn0.trans (lt_V hn hz.1)
    have a := hmax z ⟨hz.1.le, hz.2.le⟩
    rw [D_eq vz.ne'] at a
    rw [D_eq vy.ne'] at h
    have a' : 1 ≤ revFactor n * G n z := by
      by_contra hc
      have := mul_lt_mul_of_pos_left (not_le.mp hc) vz
      linarith
    have h' : revFactor n * G n y = 1 := by
      have : V n y * (revFactor n * G n y) = V n y * 1 := by linear_combination -h
      exact mul_left_cancel₀ vy.ne' this
    by_contra hc
    have := mul_lt_mul_of_pos_left (not_le.mp hc) (zero_lt_one.trans hC)
    linarith
  obtain ⟨hxI, hx0⟩ := crit x hx he
  refine ⟨x, hxI.1, hxI.2, he, fun y hy h => ?_⟩
  obtain ⟨hyI, hy0⟩ := crit y hy h
  exact (G1_strictMono n hn).injOn hyI hxI (hy0.trans hx0.symm)

end Unique

/-! ## Equality -/

theorem V_neg_one (n : ℕ) : V n (-1) = if Even n then 0 else 1 := by
  have h : ∀ n : ℕ, ∑ k ∈ range n, (-1 : ℝ) ^ (k + 1) = if Even n then 0 else -1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      by_cases hn : Even n
      · simp [hn, Nat.even_add_one, Even.neg_one_pow hn, pow_succ]
      · simp [hn, Nat.even_add_one, Odd.neg_one_pow (Nat.not_even_iff_odd.mp hn), pow_succ]
  induction n with
  | zero => simp [V]
  | succ n ih =>
    rw [V_succ, ih, h]
    by_cases hn : Even n <;> simp [hn, Nat.even_add_one] <;> norm_num

/-- Where the pointwise bound is an equality on `[-1, 1]`. -/
theorem V_eq_iff (n : ℕ) (hn : 1 < n) {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (he : V n x = revFactor n * D n x)
    (hu : ∀ y ∈ Set.Icc (0 : ℝ) 1, V n y = revFactor n * D n y → y = x) {y : ℝ} (h1 : -1 ≤ y)
    (h2 : y ≤ 1) : V n y = revFactor n * D n y ↔ y = x ∨ (y = -1 ∧ Even n) := by
  constructor
  · intro h
    rcases le_or_gt 0 y with hy | hy
    · exact Or.inl (hu y ⟨hy, h2⟩ h)
    · right
      have hC := one_lt_revFactor n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have a := D_sub_V n y
      have b : 0 ≤ (1 - y ^ 2) * (n - V n y) :=
        mul_nonneg (by nlinarith) (by linarith [V_le (n := n) h1 hy.le])
      have c := D_nonneg h1 h2 n
      have d0 : D n y = 0 := by nlinarith
      have v := V_nonneg h1 h2 n
      have e : (n : ℝ) * (1 - y ^ 2) = 0 := by
        have p : 0 ≤ (n : ℝ) * (1 - y ^ 2) := mul_nonneg hn0.le (by nlinarith)
        have q := mul_nonneg (sq_nonneg y) v
        unfold D at d0; linarith
      have hy1 : y = -1 := by
        have : 1 - y ^ 2 = 0 := (mul_eq_zero.mp e).resolve_left hn0.ne'
        nlinarith
      refine ⟨hy1, ?_⟩
      by_contra hodd
      rw [d0, mul_zero, hy1, V_neg_one] at h
      simp [hodd] at h
  · rintro (rfl | ⟨rfl, hev⟩)
    · exact he
    · simp [D, V_neg_one, hev]

section Equality
variable {S : Type*} [Fintype S] {π : S → ℝ} {P : S → S → ℝ}

/-- Squared norm of a quadratic polynomial of the transition operator. -/
theorem quadratic_norm {m : ℕ} {e w : Fin m → ℝ} (g : S → ℝ)
    (hm : ∀ a b : ℕ, ∑ s, π s * ((forecastOp P)^[a] g s * (forecastOp P)^[b] g s) =
      ∑ i, w i * e i ^ (a + b)) (c2 c1 c0 : ℝ) :
    ∑ s, π s * (c2 * forecastOp P (forecastOp P g) s + c1 * forecastOp P g s + c0 * g s) ^ 2 =
      ∑ i, w i * (c2 * e i ^ 2 + c1 * e i + c0) ^ 2 := by
  have l : ∑ s, π s * (c2 * forecastOp P (forecastOp P g) s + c1 * forecastOp P g s +
      c0 * g s) ^ 2 =
      c2 ^ 2 * ∑ s, π s * ((forecastOp P)^[2] g s * (forecastOp P)^[2] g s) +
      2 * c2 * c1 * ∑ s, π s * ((forecastOp P)^[2] g s * (forecastOp P)^[1] g s) +
      2 * c2 * c0 * ∑ s, π s * ((forecastOp P)^[2] g s * (forecastOp P)^[0] g s) +
      c1 ^ 2 * ∑ s, π s * ((forecastOp P)^[1] g s * (forecastOp P)^[1] g s) +
      2 * c1 * c0 * ∑ s, π s * ((forecastOp P)^[1] g s * (forecastOp P)^[0] g s) +
      c0 ^ 2 * ∑ s, π s * ((forecastOp P)^[0] g s * (forecastOp P)^[0] g s) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
    ring
  rw [l]
  simp only [hm, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem weighted_sq_eq_zero {ι : Type*} [Fintype ι] {w q : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∑ i, w i * q i ^ 2 = 0 ↔ ∀ i, w i ≠ 0 → q i = 0 := by
  rw [sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)]
  refine forall_congr' fun i => ?_
  simp only [mem_univ, true_implies, mul_eq_zero, pow_eq_zero_iff two_ne_zero]
  exact or_iff_not_imp_left

/-- **Theorem, parts (b) and (c).** There is one `x` in `(0, 1)` with the following property. For
every stationary reversible finite chain, the bound is an equality exactly when the centred
observable `g` satisfies `(P - x) g = 0` (odd `n`) or `(P + 1)(P - x) g = 0` (even `n`) at all states
of positive stationary mass. -/
theorem equality_iff (n : ℕ) (hn : 1 < n) : ∃ x, 0 < x ∧ x < 1 ∧
    V n x = revFactor n * D n x ∧
    (∀ y ∈ Set.Icc (0 : ℝ) 1, V n y = revFactor n * D n y → y = x) ∧
    ∀ {S : Type} [Fintype S] {π : S → ℝ} {P : S → S → ℝ}, IsStochastic P → IsStationary π P →
      IsReversible π P → ∀ f : S → ℝ,
        let g : S → ℝ := fun s => f s - mean π f
        (varOriginal π P f n = revFactor n * varCopy π P f n ↔
          if Even n then ∀ s, π s ≠ 0 →
            forecastOp P (forecastOp P g) s + (1 - x) * forecastOp P g s - x * g s = 0
          else ∀ s, π s ≠ 0 → forecastOp P g s = x * g s) := by
  obtain ⟨x, h0, h1, he, hu⟩ := exists_unique_max n hn
  refine ⟨x, h0, h1, he, hu, ?_⟩
  intro S _ π P hP hπ hr f g
  obtain ⟨m, e, w, hb, hw, hm, v1, v2⟩ := modes hP hπ hr f
  have zero : varOriginal π P f n = revFactor n * varCopy π P f n ↔
      ∀ i, w i ≠ 0 → (e i = x ∨ (e i = -1 ∧ Even n)) := by
    rw [v1, v2, mul_sum, eq_comm, ← sub_eq_zero, ← sum_sub_distrib,
      sum_eq_zero_iff_of_nonneg fun i _ => ?_]
    · refine forall_congr' fun i => ?_
      rw [← V_eq_iff n hn h0 h1 he hu (abs_le.mp (hb i)).1 (abs_le.mp (hb i)).2]
      have : revFactor n * (w i * D n (e i)) - w i * V n (e i) =
          w i * (revFactor n * D n (e i) - V n (e i)) := by ring
      rw [this, mul_eq_zero, or_iff_not_imp_left, sub_eq_zero, eq_comm (a := V n (e i))]
      simp
    · have := mul_le_mul_of_nonneg_left
        (V_le_mul_D n (by omega) (abs_le.mp (hb i)).1 (abs_le.mp (hb i)).2) (hw i)
      linarith
  rw [zero]
  by_cases hev : Even n
  · have q := quadratic_norm (π := π) (P := P) g hm 1 (1 - x) (-x)
    simp only [hev, ite_true, and_true]
    have l := weighted_sq_eq_zero (w := π) (q := fun s => 1 * forecastOp P (forecastOp P g) s +
      (1 - x) * forecastOp P g s + -x * g s) hπ.1
    have r := weighted_sq_eq_zero (w := w) (q := fun i => 1 * e i ^ 2 + (1 - x) * e i + -x) hw
    rw [q] at l
    have : (∀ i, w i ≠ 0 → (e i = x ∨ e i = -1)) ↔
        ∀ i, w i ≠ 0 → 1 * e i ^ 2 + (1 - x) * e i + -x = 0 := by
      refine forall_congr' fun i => imp_congr_right fun _ => ?_
      have fac : 1 * e i ^ 2 + (1 - x) * e i + -x = (e i - x) * (e i - -1) := by ring
      rw [fac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    rw [this, ← r, l]
    refine forall_congr' fun s => imp_congr_right fun _ => ?_
    rw [show 1 * forecastOp P (forecastOp P g) s + (1 - x) * forecastOp P g s + -x * g s =
      forecastOp P (forecastOp P g) s + (1 - x) * forecastOp P g s - x * g s by ring]
  · have q := quadratic_norm (π := π) (P := P) g hm 0 1 (-x)
    simp only [hev, ite_false, and_false, or_false]
    have l := weighted_sq_eq_zero (w := π) (q := fun s => 0 * forecastOp P (forecastOp P g) s +
      1 * forecastOp P g s + -x * g s) hπ.1
    have r := weighted_sq_eq_zero (w := w) (q := fun i => 0 * e i ^ 2 + 1 * e i + -x) hw
    rw [q] at l
    have : (∀ i, w i ≠ 0 → e i = x) ↔ ∀ i, w i ≠ 0 → 0 * e i ^ 2 + 1 * e i + -x = 0 := by
      refine forall_congr' fun i => imp_congr_right fun _ => ?_
      constructor <;> intro h <;> linarith
    rw [this, ← r, l]
    refine forall_congr' fun s => imp_congr_right fun _ => ?_
    constructor <;> intro h <;> linarith

end Equality

end OAMD.Reversible
