import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Random dictatorship for one of two facilities on `[0,1]`

A. Deligkas, A. Filos-Ratsikas, A. A. Voudouris, "Heterogeneous facility location with limited resources", arXiv:2105.02712v1,
Games and Economic Behavior 139 (2023). The two facilities are the Booleans `true` and `false`.

* `proportional_ratio`: Conjecture 7.3 there. With proportional tie-breaking the approximation ratio is exactly `3/2`.
* `any_tie_lower`: no tie-breaking weights that depend only on the approvals, and are the same for every dictator, give less than `3/2`.
* `fixed_ratio`: the exact ratio of `p`-RD is `1 / (√((5 + min p (1-p)) / 2) - 1)`.
* `fixed_half`, `fixed_best`: the smallest of these values is `2 (2 + √11) / 7`, attained at `p = 1/2`.
* `proportional_strategyproof`: the proportional rule is strategyproof when positions and approvals are private.
-/

open Finset MeasureTheory

namespace OAMD.RandomDictator

/-! ## The model -/

/-- Utility of an agent at position `x` with approvals `a` when facility `j` is built at `y`. -/
noncomputable def util (a : Bool → Bool) (x : ℝ) (j : Bool) (y : ℝ) : ℝ :=
  if a j = true then 1 - |x - y| else 0

/-- Social welfare of building facility `j` at `y`. -/
noncomputable def welfare {ι : Type} [Fintype ι] (x : ι → ℝ) (t : ι → Bool → Bool) (j : Bool) (y : ℝ) : ℝ :=
  ∑ i, util (t i) (x i) j y

/-- Probability that a dictator with approvals `a` leads to facility `j`, if a dictator who approves
both facilities gets facility `j` with probability `w j`. -/
noncomputable def choice (w : Bool → ℝ) (a : Bool → Bool) (j : Bool) : ℝ :=
  if a j = true then (if a (!j) = true then w j else 1) else 0

/-- Expected welfare of random dictatorship: the dictator is uniform, and the facility is built at the dictator's position. -/
noncomputable def rdWelfare {ι : Type} [Fintype ι] (w : Bool → ℝ) (x : ι → ℝ) (t : ι → Bool → Bool) : ℝ :=
  (∑ m, ∑ j, choice w (t m) j * welfare x t j (x m)) / (Fintype.card ι : ℝ)

/-- Expected utility of an agent with true position `x0` and true approvals `a0` at the reports `(x, t)`. -/
noncomputable def rdUtil {ι : Type} [Fintype ι] (w : Bool → ℝ) (x : ι → ℝ) (t : ι → Bool → Bool)
    (a0 : Bool → Bool) (x0 : ℝ) : ℝ :=
  (∑ m, ∑ j, choice w (t m) j * util a0 x0 j (x m)) / (Fintype.card ι : ℝ)

/-- Number of agents who approve facility `j`. -/
noncomputable def approvers {ι : Type} [Fintype ι] (t : ι → Bool → Bool) (j : Bool) : ℝ :=
  ((univ.filter fun i => t i j = true).card : ℝ)

/-- Proportional tie-breaking. -/
noncomputable def propTie {ι : Type} [Fintype ι] (t : ι → Bool → Bool) (j : Bool) : ℝ :=
  approvers t j / (approvers t true + approvers t false)

/-- Tie-breaking with a fixed probability `p` for facility `true`. -/
noncomputable def fixedTie (p : ℝ) (j : Bool) : ℝ := if j = true then p else 1 - p

/-- Positions lie in `[0,1]` and every agent approves at least one facility. -/
def Valid {ι : Type} (x : ι → ℝ) (t : ι → Bool → Bool) : Prop :=
  (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ i, ∃ j, t i j = true

/-- The tie-breaking rule `w` makes random dictatorship a `ρ`-approximation on all finite instances. -/
def Guarantee (w : ∀ (ι : Type) [Fintype ι], (ι → Bool → Bool) → Bool → ℝ) (ρ : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (x : ι → ℝ) (t : ι → Bool → Bool), Valid x t →
    ∀ (j : Bool) (y : ℝ), y ∈ Set.Icc (0 : ℝ) 1 → welfare x t j y ≤ ρ * rdWelfare (w ι t) x t

theorem core_k3 {M E s : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E) (hs : 0 ≤ s) (hsE : s ≤ M / 2 + E) :
    4 * M * (E * (s / 2 - E)) ≤ 15 / 32 * (s * (M - E) * (M - E)) := by
  have g1 : 0 ≤ 15 / 64 * M ^ 2 - M * E + 83 / 64 * E ^ 2 := by
    nlinarith [sq_nonneg (15 * M - 32 * E), sq_nonneg E]
  have g : 0 ≤ (M / 2 + E) * (15 / 32 * (M - E) ^ 2 - 2 * M * E) + 4 * M * E ^ 2 := by
    have h1 := mul_nonneg hM g1
    have h2 : 0 ≤ E ^ 3 := by positivity
    nlinarith
  have h0 : 0 ≤ M * E ^ 2 := by positivity
  rcases le_total 0 (15 / 32 * (M - E) ^ 2 - 2 * M * E) with hc | hc
  · have := mul_nonneg hs hc
    linarith
  · have := mul_le_mul_of_nonpos_right hsE hc
    linarith

theorem core_small {M e s d h : ℝ} (he : 0 ≤ e) (hs : 0 ≤ s) (hsM : s ≤ 3 * M / 2 - e)
    (hD : 0 ≤ 4 * M - e + h) (hde : d ≤ e) :
    0 ≤ (4 * M - e + h) * (d ^ 2 / 2 + h ^ 2 / 4 + (M - e) * (M - e - s / 2)) + s * e * (e - d) / 2 := by
  have hM : 0 ≤ M := by linarith
  have h1 : 0 ≤ s * e * (e - d) := mul_nonneg (mul_nonneg hs he) (by linarith)
  rcases le_or_gt 0 (d ^ 2 / 2 + h ^ 2 / 4 + (M - e) * (M - e - s / 2)) with hq | hq
  · have := mul_nonneg hD hq
    linarith
  have hd2 := sq_nonneg d
  have hh2 := sq_nonneg h
  have hneg : (M - e) * (M - e - s / 2) < 0 := by linarith
  have hE : 0 < M - e := by
    by_contra hc
    have h2 : M - e ≤ 0 := not_lt.1 hc
    have := mul_nonneg_of_nonpos_of_nonpos h2 (by linarith : M - e - s / 2 ≤ 0)
    linarith
  have hE2 : M - e < s / 2 := by
    by_contra hc
    have := mul_nonneg hE.le (by linarith : 0 ≤ M - e - s / 2)
    linarith
  have hsM' : s < M := by linarith
  have hhs : h < s / 2 := by
    by_contra hc
    have h3 : s / 2 ≤ h := not_lt.1 hc
    have h4 : (s / 2) ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ (by linarith) h3 2
    have h5 := sq_nonneg (M - e - s / 4)
    linarith
  have k1 : 4 * M * (d ^ 2 / 2 + h ^ 2 / 4 + (M - e) * (M - e - s / 2)) ≤
      (4 * M - e + h) * (d ^ 2 / 2 + h ^ 2 / 4 + (M - e) * (M - e - s / 2)) :=
    mul_le_mul_of_nonpos_right (by linarith) hq.le
  have k0 : 0 ≤ M * h ^ 2 := mul_nonneg hM hh2
  have k2 := mul_nonneg hs (sq_nonneg (d - e / 8))
  have k2' := mul_nonneg (sub_nonneg.2 hsM'.le) hd2
  have k3 := core_k3 hM hE.le hs (by linarith : s ≤ M / 2 + (M - e))
  linarith

theorem core_large {M e s d h : ℝ} (he : 0 ≤ e) (hs : 0 ≤ s) (hsM : s ≤ 3 * M / 2 - e) (hh : d - M ≤ h)
    (hde : e ≤ d) :
    0 ≤ (4 * M - e + h) * (d ^ 2 / 2 + h ^ 2 / 4 + (M - e) * (M - e - s / 2)) + s * e * (e - d) / 2 := by
  have hM : 0 ≤ M := by linarith
  have hD3 : 3 * M ≤ 4 * M - e + h := by linarith
  have hD : 0 ≤ 4 * M - e + h := by linarith
  have hE : 0 ≤ (4 * M - e + h) * (h ^ 2 / 4) := mul_nonneg hD (by positivity)
  have hd2 : e * e ≤ d ^ 2 := by nlinarith
  have hed : e * e ≤ e * d := mul_le_mul_of_nonneg_left hde he
  have hdd : e * d ≤ d ^ 2 := by nlinarith
  have hed0 : 0 ≤ e * (d - e) := mul_nonneg he (by linarith)
  suffices hb : 0 ≤ d ^ 2 / 2 + (M - e) * (M - e - s / 2) ∧
      s * (e * (d - e)) / 2 ≤ 3 * M * (d ^ 2 / 2 + (M - e) * (M - e - s / 2)) by
    have := mul_le_mul_of_nonneg_right hD3 hb.1
    linarith [hb.2]
  rcases le_total (M - e) 0 with hc | hc
  · have q := mul_nonneg_of_nonpos_of_nonpos hc (by linarith : M - e - s / 2 ≤ 0)
    refine ⟨by positivity, ?_⟩
    have h1 := mul_le_mul_of_nonneg_right (by linarith : s ≤ M) hed0
    have h2 := mul_nonneg hM q
    have h3 := mul_le_mul_of_nonneg_left hdd hM
    have h4 : 0 ≤ M * (e * e) := by positivity
    have h5 : 0 ≤ M * d ^ 2 := by positivity
    linarith
  · have q : ((M - e) * (M - e) - (M - e) * e) / 4 ≤ (M - e) * (M - e - s / 2) := by
      have := mul_le_mul_of_nonneg_left (by linarith : ((M - e) - e) / 4 ≤ M - e - s / 2) hc
      linarith
    have q2 := sq_nonneg (M - e - e / 2)
    have b1 : 0 ≤ d ^ 2 / 2 + (M - e) * (M - e - s / 2) - e * (d - e) / 4 := by nlinarith
    refine ⟨by linarith, ?_⟩
    have h1 := mul_le_mul_of_nonneg_right (by linarith : s ≤ 3 * M / 2) hed0
    have h2 := mul_nonneg hM b1
    linarith

/-- The cubic inequality behind the proportional rule. -/
theorem poly_prop {a0 a1 b0 b1 c0 c1 : ℝ} (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1)
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) :
    2 * ((a0 + c0) * (a0 + a1 + b0 + b1 + c0 + c1) * (a0 + a1 + b0 + b1 + 2 * (c0 + c1))) ≤
      3 * ((a0 + a1 + b0 + b1 + 2 * (c0 + c1)) *
          (a0 ^ 2 + a1 ^ 2 + b0 ^ 2 + b1 ^ 2 + c0 ^ 2 + c1 ^ 2 + c0 * (a0 + 2 * b0) + c1 * (a1 + 2 * b1)) +
        (a0 + a1 + c0 + c1) * (c0 * (a0 - b0) + c1 * (a1 - b1))) := by
  have hrest : 0 ≤ c1 * ((a0 + a1 + c0 + c1) * a1 + (b0 + b1 + c0 + c1) * b1) := by positivity
  rcases le_total b0 a0 with h | h
  · have hsq : 0 ≤ (a0 + a1 + b0 + b1 + 2 * (c0 + c1)) *
        ((a1 + b1 + c1 - 2 / 3 * (a0 + c0)) - c1) ^ 2 := by positivity
    have hH : 0 ≤ (4 * (2 / 3 * (a0 + c0)) - (a0 - b0) + (a1 + b1 + 2 * c1 - 2 / 3 * (a0 + c0))) *
        ((b1 - a1) ^ 2 / 2 + (a1 + b1 + 2 * c1 - 2 / 3 * (a0 + c0)) ^ 2 / 4 +
          (2 / 3 * (a0 + c0) - (a0 - b0)) * (2 / 3 * (a0 + c0) - (a0 - b0) - c0 / 2)) +
        c0 * (a0 - b0) * ((a0 - b0) - (b1 - a1)) / 2 := by
      rcases le_total (b1 - a1) (a0 - b0) with h' | h'
      · exact core_small (by linarith) hc0 (by linarith) (by linarith) h'
      · exact core_large (by linarith) hc0 (by linarith) (by linarith) h'
    linarith
  · have h1 : 0 ≤ (a0 + a1 + b0 + b1 + 2 * (c0 + c1)) *
        ((a1 + c1 / 2 - (a0 + c0) / 3) ^ 2 + (b1 + c1 / 2 - (a0 + c0) / 3) ^ 2 + (b0 - (a0 + c0) / 3) ^ 2 +
          c1 ^ 2 / 2 + b0 * c0) := by positivity
    have h2 : 0 ≤ (b0 + b1 + c0 + c1) * (c0 * (b0 - a0)) :=
      mul_nonneg (by positivity) (mul_nonneg hc0 (by linarith))
    linarith

/-- The quadratic inequality behind a fixed tie-breaking probability `p ≥ q`, `q ≤ 1/2`. -/
theorem poly_fixed {a0 a1 b0 b1 c0 c1 p q t : ℝ} (hb0 : 0 ≤ b0) (ha1 : 0 ≤ a1) (hb1 : 0 ≤ b1)
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hq : 0 ≤ q) (hq2 : q ≤ 1 / 2) (hp : q ≤ p) (hp1 : p ≤ 1)
    (ht : 0 ≤ t) (hts : (t + 1) ^ 2 = (5 + q) / 2) :
    t * ((a0 + c0) * (a0 + a1 + b0 + b1 + c0 + c1)) ≤
      a0 ^ 2 + a1 ^ 2 + b0 ^ 2 + b1 ^ 2 + c0 ^ 2 + c1 ^ 2 + c0 * (a0 + 2 * b0) + c1 * (a1 + 2 * b1) +
        p * (c0 * (a0 - b0) + c1 * (a1 - b1)) := by
  have ht2 : t ≤ 2 / 3 := by
    by_contra hc
    have hc' : 2 / 3 < t := not_le.1 hc
    nlinarith
  have ht3 : t ^ 2 ≤ 1 - q := by nlinarith
  have ht4 : 2 * t ≤ 2 - q := by nlinarith
  have hc1a : 0 ≤ c1 * a1 := by positivity
  have hc1b : 0 ≤ c1 * b1 := by positivity
  have hc0b : 0 ≤ c0 * b0 := by positivity
  -- the inequality at the end point q
  have e0 : t * ((a0 + c0) * (a0 + a1 + b0 + b1 + c0 + c1)) ≤
      a0 ^ 2 + a1 ^ 2 + b0 ^ 2 + b1 ^ 2 + c0 ^ 2 + c1 ^ 2 + c0 * (a0 + 2 * b0) + c1 * (a1 + 2 * b1) +
        q * (c0 * (a0 - b0) + c1 * (a1 - b1)) := by
    have k1 : 0 ≤ (1 - q - t ^ 2) * (a0 - c0) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have k2 : 0 ≤ (2 - q - 2 * t) * (c0 * b0) := mul_nonneg (by linarith) hc0b
    have k3 : 0 ≤ q * (c1 * a1) := mul_nonneg hq hc1a
    have k4 : 0 ≤ (1 - q) * (c1 * b1) := mul_nonneg (by linarith) hc1b
    have k5 : (a0 + c0) ^ 2 * ((t + 1) ^ 2) = (a0 + c0) ^ 2 * ((5 + q) / 2) := by rw [hts]
    linarith [sq_nonneg (a1 - b1), sq_nonneg c1, sq_nonneg (a1 + b1 + c1 - t * (a0 + c0)),
      sq_nonneg (b0 - t * (a0 - c0) / 2)]
  -- the inequality at the end point 1
  have e1 : t * ((a0 + c0) * (a0 + a1 + b0 + b1 + c0 + c1)) ≤
      a0 ^ 2 + a1 ^ 2 + b0 ^ 2 + b1 ^ 2 + c0 ^ 2 + c1 ^ 2 + c0 * (a0 + 2 * b0) + c1 * (a1 + 2 * b1) +
        1 * (c0 * (a0 - b0) + c1 * (a1 - b1)) := by
    have k1 : 0 ≤ (1 - t - 3 / 4 * t ^ 2) * (a0 + c0) ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg _)
    linarith [sq_nonneg (a1 - b1), sq_nonneg c1, sq_nonneg (a1 + b1 + c1 - t * (a0 + c0)),
      sq_nonneg (b0 - t * (a0 + c0) / 2)]
  rcases le_total 0 (c0 * (a0 - b0) + c1 * (a1 - b1)) with hK | hK
  · have := mul_le_mul_of_nonneg_right hp hK
    linarith
  · have := mul_le_mul_of_nonpos_right hp1 hK
    linarith

/-! ## Rounding by a threshold -/

/-- `1` if the threshold `θ` does not separate `a` and `b`. -/
noncomputable def K (θ a b : ℝ) : ℝ := if (θ ≤ a ↔ θ ≤ b) then 1 else 0

theorem K_eq (θ a b : ℝ) : K θ a b = 1 - (Set.Ioc (min a b) (max a b)).indicator (fun _ => (1 : ℝ)) θ := by
  unfold K
  rw [Set.indicator_apply]
  by_cases h1 : θ ≤ a <;> by_cases h2 : θ ≤ b
  · rw [ite_eq_left (iff_of_true h1 h2), ite_eq_right fun h => not_lt.2 (le_min h1 h2) h.1, sub_zero]
  · rw [ite_eq_right fun h => h2 (h.1 h1), ite_eq_left ⟨min_lt_of_right_lt (not_le.1 h2), le_max_of_le_left h1⟩, sub_self]
  · rw [ite_eq_right fun h => h1 (h.2 h2), ite_eq_left ⟨min_lt_of_left_lt (not_le.1 h1), le_max_of_le_right h2⟩, sub_self]
  · rw [ite_eq_left (iff_of_false h1 h2),
      ite_eq_right fun h => not_lt.2 h.2 (max_lt (not_le.1 h1) (not_le.1 h2)), sub_zero]

theorem ind_int (a b : ℝ) :
    IntervalIntegrable (fun θ => (Set.Ioc (min a b) (max a b)).indicator (fun _ => (1 : ℝ)) θ) volume 0 1 := by
  rw [intervalIntegrable_iff]
  exact Integrable.indicator (intervalIntegrable_iff.1 intervalIntegrable_const) measurableSet_Ioc

theorem K_int (a b : ℝ) : IntervalIntegrable (fun θ => K θ a b) volume 0 1 := by
  have h : (fun θ => K θ a b) = fun θ => 1 - (Set.Ioc (min a b) (max a b)).indicator (fun _ => (1 : ℝ)) θ :=
    funext fun θ => K_eq θ a b
  rw [h]
  exact intervalIntegrable_const.sub (ind_int a b)

theorem integral_K {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ∫ θ in (0 : ℝ)..1, K θ a b = 1 - |a - b| := by
  have hsub : Set.Ioc (min a b) (max a b) ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc (min a b) (max a b) :=
    Set.inter_eq_left.2 (Set.Ioc_subset_Ioc (le_min ha.1 hb.1) (max_le ha.2 hb.2))
  have e : ∫ θ in (0 : ℝ)..1, (Set.Ioc (min a b) (max a b)).indicator (fun _ => (1 : ℝ)) θ = |a - b| := by
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator measurableSet_Ioc,
      Set.inter_comm, hsub]
    simp [Measure.real, Real.volume_Ioc, max_sub_min_eq_abs, abs_sub_comm]
  have h : (fun θ => K θ a b) = fun θ => 1 - (Set.Ioc (min a b) (max a b)).indicator (fun _ => (1 : ℝ)) θ :=
    funext fun θ => K_eq θ a b
  rw [h, intervalIntegral.integral_sub intervalIntegrable_const (ind_int a b), e]
  simp

theorem round {κ : Type} (s : Finset κ) (c a b : κ → ℝ) (ha : ∀ p, a p ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ p, b p ∈ Set.Icc (0 : ℝ) 1) (h : ∀ θ, 0 ≤ ∑ p ∈ s, c p * K θ (a p) (b p)) :
    0 ≤ ∑ p ∈ s, c p * (1 - |a p - b p|) := by
  have e : ∫ θ in (0 : ℝ)..1, ∑ p ∈ s, c p * K θ (a p) (b p) = ∑ p ∈ s, c p * (1 - |a p - b p|) := by
    rw [intervalIntegral.integral_finsetSum fun p _ => (K_int (a p) (b p)).const_mul (c p)]
    exact Finset.sum_congr rfl fun p _ => by
      rw [intervalIntegral.integral_const_mul, integral_K (ha p) (hb p)]
  rw [← e]
  exact intervalIntegral.integral_nonneg zero_le_one fun θ _ => h θ

/-! ## Counting agents by type and side -/

section count
variable {ι : Type} [Fintype ι]

/-- agents that approve only `j`, on side `s` -/
noncomputable def mA (t : ι → Bool → Bool) (σ : ι → Bool) (j s : Bool) : ℝ :=
  ∑ i, if t i j = true ∧ t i (!j) = false ∧ σ i = s then (1 : ℝ) else 0

/-- agents that approve both facilities, on side `s` -/
noncomputable def mC (t : ι → Bool → Bool) (σ : ι → Bool) (j s : Bool) : ℝ :=
  ∑ i, if t i j = true ∧ t i (!j) = true ∧ σ i = s then (1 : ℝ) else 0

theorem mA_nonneg (t : ι → Bool → Bool) (σ : ι → Bool) (j s : Bool) : 0 ≤ mA t σ j s :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num

theorem mC_nonneg (t : ι → Bool → Bool) (σ : ι → Bool) (j s : Bool) : 0 ≤ mC t σ j s :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num

theorem mC_symm (t : ι → Bool → Bool) (σ : ι → Bool) (j s : Bool) : mC t σ (!j) s = mC t σ j s := by
  unfold mC
  refine Finset.sum_congr rfl fun i _ => ?_
  cases j <;> cases h1 : t i true <;> cases h2 : t i false <;> simp [h1, h2]

theorem side_sum (t : ι → Bool → Bool) (σ : ι → Bool) (j s : Bool) :
    (∑ i, if t i j = true then (if σ i = s then (1 : ℝ) else 0) else 0) = mA t σ j s + mC t σ j s := by
  unfold mA mC
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases t i j <;> cases t i (!j) <;> by_cases h : σ i = s <;> simp [h]

theorem approvers_eq (t : ι → Bool → Bool) (σ : ι → Bool) (j : Bool) :
    approvers t j = mA t σ j true + mA t σ j false + mC t σ j true + mC t σ j false := by
  unfold approvers mA mC
  rw [← Finset.sum_boole, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases t i j <;> cases t i (!j) <;> cases σ i <;> simp

theorem card_eq (t : ι → Bool → Bool) (σ : ι → Bool) (ht : ∀ i, ∃ j, t i j = true) (j : Bool) :
    (Fintype.card ι : ℝ) = mA t σ j true + mA t σ j false + mA t σ (!j) true + mA t σ (!j) false +
      mC t σ j true + mC t σ j false := by
  have h0 : (Fintype.card ι : ℝ) = ∑ _i : ι, (1 : ℝ) := by simp
  rw [h0]
  unfold mA mC
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨k, hk⟩ := ht i
  rw [Bool.not_not]
  have hor : t i j = true ∨ t i (!j) = true := by
    cases j <;> cases k <;> simp_all
  cases h1 : t i j <;> cases h2 : t i (!j) <;> cases σ i <;> simp_all

theorem sum_bool_at (f : Bool → ℝ) (j : Bool) : ∑ k, f k = f j + f (!j) := by
  cases j <;> simp [add_comm]

/-- The welfare of random dictatorship on an instance with two locations. -/
theorem rd_two_sides (w : Bool → ℝ) (t : ι → Bool → Bool) (σ : ι → Bool) (j : Bool) :
    (∑ m, ∑ k, choice w (t m) k * ∑ i, if t i k = true then (if σ i = σ m then (1 : ℝ) else 0) else 0) =
      (mA t σ j true * (mA t σ j true + mC t σ j true) + mA t σ j false * (mA t σ j false + mC t σ j false)) +
      (mA t σ (!j) true * (mA t σ (!j) true + mC t σ j true) +
        mA t σ (!j) false * (mA t σ (!j) false + mC t σ j false)) +
      (mC t σ j true * (w j * (mA t σ j true + mC t σ j true) + w (!j) * (mA t σ (!j) true + mC t σ j true)) +
        mC t σ j false * (w j * (mA t σ j false + mC t σ j false) +
          w (!j) * (mA t σ (!j) false + mC t σ j false))) := by
  have h1 : ∀ m, (∑ k, choice w (t m) k * ∑ i, if t i k = true then (if σ i = σ m then (1 : ℝ) else 0) else 0) =
      choice w (t m) j * (mA t σ j (σ m) + mC t σ j (σ m)) +
        choice w (t m) (!j) * (mA t σ (!j) (σ m) + mC t σ j (σ m)) := by
    intro m
    rw [sum_bool_at _ j, side_sum, side_sum, mC_symm]
  simp only [h1]
  generalize hAt : mA t σ j true + mC t σ j true = At
  generalize hAf : mA t σ j false + mC t σ j false = Af
  generalize hBt : mA t σ (!j) true + mC t σ j true = Bt
  generalize hBf : mA t σ (!j) false + mC t σ j false = Bf
  have h2 : ∀ m, choice w (t m) j * (mA t σ j (σ m) + mC t σ j (σ m)) +
        choice w (t m) (!j) * (mA t σ (!j) (σ m) + mC t σ j (σ m)) =
      ((if t m j = true ∧ t m (!j) = false ∧ σ m = true then (1 : ℝ) else 0) * At +
        (if t m j = true ∧ t m (!j) = false ∧ σ m = false then (1 : ℝ) else 0) * Af) +
      ((if t m (!j) = true ∧ t m (!(!j)) = false ∧ σ m = true then (1 : ℝ) else 0) * Bt +
        (if t m (!j) = true ∧ t m (!(!j)) = false ∧ σ m = false then (1 : ℝ) else 0) * Bf) +
      ((if t m j = true ∧ t m (!j) = true ∧ σ m = true then (1 : ℝ) else 0) * (w j * At + w (!j) * Bt) +
        (if t m j = true ∧ t m (!j) = true ∧ σ m = false then (1 : ℝ) else 0) * (w j * Af + w (!j) * Bf)) := by
    intro m
    unfold choice
    rw [Bool.not_not]
    cases hσ : σ m <;> simp only [hAt, hAf, hBt, hBf] <;> cases t m j <;> cases t m (!j) <;> simp
  simp only [h2, Finset.sum_add_distrib, ← Finset.sum_mul]
  rfl

end count

/-! ## The general reduction -/

theorem master {ι : Type} [Fintype ι] (w : Bool → ℝ) (x : ι → ℝ) (t : ι → Bool → Bool) (hv : Valid x t)
    (j : Bool) (hw : w (!j) = 1 - w j) {ρ y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hpoly : ∀ a0 a1 b0 b1 c0 c1 : ℝ, 0 ≤ a0 → 0 ≤ a1 → 0 ≤ b0 → 0 ≤ b1 → 0 ≤ c0 → 0 ≤ c1 →
      approvers t j = a0 + a1 + c0 + c1 → approvers t (!j) = b0 + b1 + c0 + c1 →
      (a0 + c0) * (a0 + a1 + b0 + b1 + c0 + c1) ≤
        ρ * (a0 ^ 2 + a1 ^ 2 + b0 ^ 2 + b1 ^ 2 + c0 ^ 2 + c1 ^ 2 + c0 * (a0 + 2 * b0) + c1 * (a1 + 2 * b1) +
          w j * (c0 * (a0 - b0) + c1 * (a1 - b1)))) :
    welfare x t j y ≤ ρ * rdWelfare w x t := by
  classical
  rcases isEmpty_or_nonempty ι with he | hne
  · simp [welfare, rdWelfare]
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  -- index set of the terms
  let c : (ι × Bool × ι) ⊕ ι → ℝ := Sum.elim
    (fun p => ρ * choice w (t p.1) p.2.1 * (if t p.2.2 p.2.1 = true then 1 else 0))
    (fun i => -(Fintype.card ι : ℝ) * (if t i j = true then 1 else 0))
  let a : (ι × Bool × ι) ⊕ ι → ℝ := Sum.elim (fun p => x p.2.2) (fun i => x i)
  let b : (ι × Bool × ι) ⊕ ι → ℝ := Sum.elim (fun p => x p.1) (fun _ => y)
  have hexp : ∀ k : ℝ → ℝ → ℝ, ∑ p, c p * k (a p) (b p) =
      ρ * (∑ m, ∑ l, choice w (t m) l * ∑ i, if t i l = true then k (x i) (x m) else 0) -
        (Fintype.card ι : ℝ) * ∑ i, if t i j = true then k (x i) y else 0 := by
    intro k
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, c, a, b, Sum.elim_inl, Sum.elim_inr, Finset.mul_sum, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
  have hround : 0 ≤ ∑ p, c p * (1 - |a p - b p|) := by
    refine round univ c a b ?_ ?_ ?_
    · rintro (p | i)
      · exact hv.1 _
      · exact hv.1 _
    · rintro (p | i)
      · exact hv.1 _
      · exact hy
    · intro θ
      rw [hexp (K θ)]
      let σ : ι → Bool := fun i => decide (θ ≤ x i ↔ θ ≤ y)
      have hK1 : ∀ i m, K θ (x i) (x m) = if σ i = σ m then (1 : ℝ) else 0 := by
        intro i m
        unfold K
        by_cases h1 : θ ≤ x i <;> by_cases h2 : θ ≤ x m <;> by_cases h3 : θ ≤ y <;>
          simp only [σ, h1, h2, h3] <;> simp
      have hK2 : ∀ i, K θ (x i) y = if σ i = true then (1 : ℝ) else 0 := by
        intro i
        unfold K
        by_cases h1 : θ ≤ x i <;> by_cases h3 : θ ≤ y <;> simp only [σ, h1, h3] <;> simp
      simp only [hK1, hK2]
      rw [rd_two_sides w t σ j, side_sum, card_eq t σ hv.2 j, hw]
      have := hpoly (mA t σ j true) (mA t σ j false) (mA t σ (!j) true) (mA t σ (!j) false)
        (mC t σ j true) (mC t σ j false) (mA_nonneg _ _ _ _) (mA_nonneg _ _ _ _) (mA_nonneg _ _ _ _)
        (mA_nonneg _ _ _ _) (mC_nonneg _ _ _ _) (mC_nonneg _ _ _ _) (approvers_eq t σ j)
        (by rw [approvers_eq t σ (!j), mC_symm, mC_symm])
      linarith
  rw [hexp fun u v => 1 - |u - v|] at hround
  unfold rdWelfare
  rw [← mul_div_assoc, le_div_iff₀ hn]
  unfold welfare util
  linarith

/-! ## Proportional tie-breaking: the ratio is 3/2 (Conjecture 7.3) -/

theorem approvers_nonneg {ι : Type} [Fintype ι] (t : ι → Bool → Bool) (j : Bool) : 0 ≤ approvers t j :=
  Nat.cast_nonneg _

theorem approvers_sum_pos {ι : Type} [Fintype ι] [Nonempty ι] (t : ι → Bool → Bool)
    (ht : ∀ i, ∃ j, t i j = true) : 0 < approvers t true + approvers t false := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨j, hj⟩ := ht i
  have : 0 < approvers t j := by
    unfold approvers
    exact_mod_cast Finset.card_pos.2 ⟨i, by simp [hj]⟩
  cases j
  · linarith [approvers_nonneg t true]
  · linarith [approvers_nonneg t false]

theorem propTie_not {ι : Type} [Fintype ι] [Nonempty ι] (t : ι → Bool → Bool)
    (ht : ∀ i, ∃ j, t i j = true) (j : Bool) : propTie t (!j) = 1 - propTie t j := by
  have h := approvers_sum_pos t ht
  unfold propTie
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq h.ne']
  cases j <;> simp [add_comm]

/-- Upper bound of Conjecture 7.3. -/
theorem proportional_upper : Guarantee (fun _ => propTie) (3 / 2) := by
  intro ι _ x t hv j y hy
  rcases isEmpty_or_nonempty ι with he | hne
  · simp [welfare, rdWelfare]
  refine master (propTie t) x t hv j (propTie_not t hv.2 j) hy ?_
  intro a0 a1 b0 b1 c0 c1 ha0 ha1 hb0 hb1 hc0 hc1 hA hB
  have hD := approvers_sum_pos t hv.2
  have hD' : approvers t true + approvers t false = a0 + a1 + b0 + b1 + 2 * (c0 + c1) := by
    cases j
    · simp only [Bool.not_false] at hB
      linarith
    · simp only [Bool.not_true] at hB
      linarith
  have hp : propTie t j * (a0 + a1 + b0 + b1 + 2 * (c0 + c1)) = a0 + a1 + c0 + c1 := by
    unfold propTie
    rw [← hD', div_mul_cancel₀ _ hD.ne', hA]
  rw [hD'] at hD
  have hP := poly_prop ha0 ha1 hb0 hb1 hc0 hc1
  rw [← hp] at hP
  refine le_of_mul_le_mul_right ?_ hD
  linarith

/-- Six agents, all with a single approval, on which every random dictatorship loses a factor `3/2`. -/
theorem lower_instance :
    ∃ (x : Fin 6 → ℝ) (t : Fin 6 → Bool → Bool), Valid x t ∧ welfare x t true 0 = 3 ∧
      ∀ w : Bool → ℝ, rdWelfare w x t = 2 := by
  refine ⟨![0, 0, 0, 1, 0, 1], ![id, id, id, id, not, not], ⟨?_, ?_⟩, ?_, fun w => ?_⟩
  · intro i
    fin_cases i <;> simp
  · intro i
    fin_cases i
    · exact ⟨true, rfl⟩
    · exact ⟨true, rfl⟩
    · exact ⟨true, rfl⟩
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
    · exact ⟨false, rfl⟩
  · simp [welfare, util, Fin.sum_univ_succ]
    norm_num
  · simp [rdWelfare, welfare, util, choice, Fin.sum_univ_succ]
    norm_num

/-- No tie-breaking weights that depend only on the approvals, and are the same for every dictator, bring random dictatorship below `3/2`. -/
theorem any_tie_lower (w : ∀ (ι : Type) [Fintype ι], (ι → Bool → Bool) → Bool → ℝ) {ρ : ℝ} (h : Guarantee w ρ) :
    3 / 2 ≤ ρ := by
  obtain ⟨x, t, hv, h1, h2⟩ := lower_instance
  have h := h (Fin 6) x t hv true 0 ⟨le_rfl, zero_le_one⟩
  rw [h1, h2] at h
  linarith

/-- **Conjecture 7.3**: random dictatorship with proportional tie-breaking has approximation ratio exactly 3/2. -/
theorem proportional_ratio : IsLeast {ρ : ℝ | Guarantee (fun _ => propTie) ρ} (3 / 2) :=
  ⟨proportional_upper, fun _ hρ => any_tie_lower _ hρ⟩

/-! ## Fixed tie-breaking: the exact ratio of `p`-RD -/

theorem fixedTie_not (p : ℝ) (j : Bool) : fixedTie p (!j) = 1 - fixedTie p j := by
  cases j <;> simp [fixedTie]

/-- The threshold `t = √((5+q)/2) - 1`. -/
theorem tq_facts {q : ℝ} (hq : 0 ≤ q) :
    0 < √((5 + q) / 2) - 1 ∧ (√((5 + q) / 2) - 1 + 1) ^ 2 = (5 + q) / 2 := by
  constructor
  · have : (1 : ℝ) < √((5 + q) / 2) := by
      rw [Real.lt_sqrt zero_le_one]
      linarith
    linarith
  · rw [sub_add_cancel, Real.sq_sqrt (by linarith)]

theorem fixed_upper {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Guarantee (fun _ _ _ => fixedTie p) (1 / (√((5 + min p (1 - p)) / 2) - 1)) := by
  have hq0 : 0 ≤ min p (1 - p) := le_min hp.1 (by linarith [hp.2])
  have hq1 : min p (1 - p) ≤ 1 / 2 := by
    rcases le_total p (1 - p) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  obtain ⟨ht0, hts⟩ := tq_facts hq0
  intro ι _ x t hv j y hy
  refine master (fixedTie p) x t hv j (fixedTie_not p j) hy ?_
  intro a0 a1 b0 b1 c0 c1 ha0 ha1 hb0 hb1 hc0 hc1 _ _
  have hj : min p (1 - p) ≤ fixedTie p j ∧ fixedTie p j ≤ 1 := by
    cases j
    · simp only [fixedTie, Bool.false_eq_true, ite_false]
      exact ⟨min_le_right _ _, by linarith [hp.1]⟩
    · simp only [fixedTie, ite_true]
      exact ⟨min_le_left _ _, hp.2⟩
  have := poly_fixed (a0 := a0) hb0 ha1 hb1 hc0 hc1 hq0 hq1 hj.1 hj.2 ht0.le hts
  rw [one_div, inv_mul_eq_div, le_div_iff₀ ht0]
  linarith

/-- `k` agents at 0 approve only `j`, `k` agents at 0 approve both, and at 1 there are `m` agents for each
single facility. -/
theorem fixed_instance (w : Bool → ℝ) (j : Bool) (hw : w (!j) = 1 - w j) (k m : ℕ) (hk : 0 < k) :
    ∃ (x : (Fin k ⊕ Fin k) ⊕ (Fin m ⊕ Fin m) → ℝ) (t : (Fin k ⊕ Fin k) ⊕ (Fin m ⊕ Fin m) → Bool → Bool),
      Valid x t ∧ welfare x t j 0 = 2 * k ∧
        rdWelfare w x t = ((3 + w j) * k ^ 2 + 2 * m ^ 2) / (2 * (k + m)) := by
  refine ⟨Sum.elim (fun _ => 0) (fun _ => 1),
    Sum.elim (Sum.elim (fun _ l => l == j) (fun _ _ => true)) (Sum.elim (fun _ l => l == j) (fun _ l => l == !j)),
    ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ((i | i) | (i | i)) <;> simp
  · rintro ((i | i) | (i | i))
    · exact ⟨j, by simp⟩
    · exact ⟨j, by simp⟩
    · exact ⟨j, by simp⟩
    · exact ⟨!j, by simp⟩
  · simp only [welfare, util, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    cases j <;> simp <;> ring
  · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hm' : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hne : (2 * ((k : ℝ) + m)) ≠ 0 := by positivity
    have hcard : (Fintype.card ((Fin k ⊕ Fin k) ⊕ (Fin m ⊕ Fin m)) : ℝ) = 2 * (k + m) := by
      simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
      ring
    unfold rdWelfare
    rw [hcard]
    congr 1
    cases j
    · simp only [Bool.not_false] at hw
      simp [welfare, util, choice, Fintype.sum_sum_type, hw]
      ring
    · simp only [Bool.not_true] at hw
      simp [welfare, util, choice, Fintype.sum_sum_type, hw]
      ring

theorem fixed_lower {p ρ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (h : Guarantee (fun _ _ _ => fixedTie p) ρ) :
    1 / (√((5 + min p (1 - p)) / 2) - 1) ≤ ρ := by
  have hq0 : 0 ≤ min p (1 - p) := le_min hp.1 (by linarith [hp.2])
  obtain ⟨ht0, hts⟩ := tq_facts hq0
  obtain ⟨j, hj⟩ : ∃ j, fixedTie p j = min p (1 - p) := by
    rcases le_total p (1 - p) with h | h
    · exact ⟨true, by simp [fixedTie, min_eq_left h]⟩
    · exact ⟨false, by simp [fixedTie, min_eq_right h]⟩
  generalize min p (1 - p) = q at *
  generalize √((5 + q) / 2) - 1 = τ at *
  -- the bound given by every pair k, m
  have hkm : ∀ k : ℕ, 0 < k → 4 * (1 + (⌊τ * k⌋₊ : ℝ) / k) ≤ ρ * (3 + q + 2 * ((⌊τ * k⌋₊ : ℝ) / k) ^ 2) := by
    intro k hk
    obtain ⟨x, t, hv, h1, h2⟩ := fixed_instance (fixedTie p) j (fixedTie_not p j) k ⌊τ * k⌋₊ hk
    have h3 := h _ x t hv j 0 ⟨le_rfl, zero_le_one⟩
    rw [h1, h2, hj] at h3
    have hm : (0 : ℝ) ≤ (⌊τ * k⌋₊ : ℝ) := Nat.cast_nonneg _
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    generalize (⌊τ * k⌋₊ : ℝ) = m at h3 hm ⊢
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at h3
    have e1 : 4 * (1 + m / k) = (2 * (k : ℝ) * (2 * (k + m))) / (k : ℝ) ^ 2 := by
      field_simp
      ring
    have e2 : ρ * (3 + q + 2 * (m / k) ^ 2) = (ρ * ((3 + q) * (k : ℝ) ^ 2 + 2 * m ^ 2)) / (k : ℝ) ^ 2 := by
      field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right h3 (by positivity)
  have hlim : Filter.Tendsto (fun k : ℕ => (⌊τ * (k : ℝ)⌋₊ : ℝ) / (k : ℝ)) Filter.atTop (nhds τ) :=
    (tendsto_nat_floor_mul_div_atTop ht0.le).comp tendsto_natCast_atTop_atTop
  have hl1 := (hlim.const_add 1).const_mul 4
  have hl2 := (((hlim.pow 2).const_mul 2).const_add (3 + q)).const_mul ρ
  have hfin : 4 * (1 + τ) ≤ ρ * (3 + q + 2 * τ ^ 2) :=
    le_of_tendsto_of_tendsto hl1 hl2 (Filter.eventually_atTop.2 ⟨1, fun k hk => hkm k hk⟩)
  have e : 3 + q + 2 * τ ^ 2 = 4 * τ * (1 + τ) := by nlinarith
  rw [e] at hfin
  rw [div_le_iff₀ ht0]
  have hpos : 0 < 1 + τ := by linarith
  nlinarith

/-- **The exact approximation ratio of `p`-RD.** -/
theorem fixed_ratio {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {ρ : ℝ | Guarantee (fun _ _ _ => fixedTie p) ρ} (1 / (√((5 + min p (1 - p)) / 2) - 1)) :=
  ⟨fixed_upper hp, fun _ h => fixed_lower hp h⟩

/-- The best fixed probability is `1/2`, with ratio `2(2+√11)/7 = 1.5190...` -/
theorem fixed_half : 1 / (√((5 + min (1 / 2 : ℝ) (1 - 1 / 2)) / 2) - 1) = 2 * (2 + √11) / 7 := by
  have h1 : (5 + min (1 / 2 : ℝ) (1 - 1 / 2)) / 2 = 11 / 2 ^ 2 := by norm_num
  have h2 : (3 : ℝ) < √11 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h3 : √11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  rw [h1, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num), div_eq_div_iff (by linarith) (by norm_num)]
  linarith

theorem fixed_best {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    2 * (2 + √11) / 7 ≤ 1 / (√((5 + min p (1 - p)) / 2) - 1) := by
  rw [← fixed_half]
  have hq0 : 0 ≤ min p (1 - p) := le_min hp.1 (by linarith [hp.2])
  have hq1 : min p (1 - p) ≤ min (1 / 2) (1 - 1 / 2) := by
    refine le_min ?_ ?_ <;>
    · rcases le_total p (1 - p) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
  refine one_div_le_one_div_of_le (tq_facts hq0).1 (sub_le_sub_right (Real.sqrt_le_sqrt ?_) 1)
  linarith

/-! ## Strategyproofness of proportional tie-breaking -/

theorem util_mem {a : Bool → Bool} {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (j : Bool) :
    util a x j y ∈ Set.Icc (0 : ℝ) 1 := by
  unfold util
  have h1 : |x - y| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  split_ifs
  · exact ⟨by linarith, by linarith [abs_nonneg (x - y)]⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem propTie_mem {ι : Type} [Fintype ι] (t : ι → Bool → Bool) (j : Bool) : propTie t j ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 := approvers_nonneg t true
  have h2 := approvers_nonneg t false
  unfold propTie
  refine ⟨div_nonneg (approvers_nonneg t j) (by linarith), div_le_one_of_le₀ ?_ (by linarith)⟩
  cases j <;> linarith

/-- An agent who approves only `j` cannot raise the weight of `j`. -/
theorem propTie_update_le {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → Bool → Bool) (i : ι) (a : Bool → Bool)
    (ha : ∃ j, a j = true) (j : Bool) (h1 : t i j = true) (h2 : t i (!j) = false) :
    propTie (Function.update t i a) j ≤ propTie t j := by
  have hR : ∀ (s : ι → Bool → Bool) (l : Bool), approvers s l =
      (∑ k ∈ univ.erase i, if s k l = true then (1 : ℝ) else 0) + if s i l = true then (1 : ℝ) else 0 := by
    intro s l
    unfold approvers
    rw [← Finset.sum_boole, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hR' : ∀ l, (∑ k ∈ univ.erase i, if Function.update t i a k l = true then (1 : ℝ) else 0) =
      ∑ k ∈ univ.erase i, if t k l = true then (1 : ℝ) else 0 := by
    intro l
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hs : ∀ s : ι → Bool → Bool, approvers s true + approvers s false = approvers s j + approvers s (!j) := by
    intro s
    cases j <;> simp [add_comm]
  unfold propTie
  rw [hs, hs, hR _ j, hR _ (!j), hR t j, hR t (!j), hR', hR', Function.update_self, h1, h2]
  have hN : 0 ≤ ∑ k ∈ univ.erase i, if t k j = true then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num
  have hM : 0 ≤ ∑ k ∈ univ.erase i, if t k (!j) = true then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num
  generalize (∑ k ∈ univ.erase i, if t k j = true then (1 : ℝ) else 0) = N at *
  generalize (∑ k ∈ univ.erase i, if t k (!j) = true then (1 : ℝ) else 0) = M at *
  have hor : a j = true ∨ a (!j) = true := by
    obtain ⟨k, hk⟩ := ha
    cases j <;> cases k <;> simp_all
  cases hj : a j <;> cases hj' : a (!j) <;> simp_all
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-- Random dictatorship with proportional tie-breaking is strategyproof when both the positions and the
approvals are private. -/
theorem proportional_strategyproof {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (t : ι → Bool → Bool)
    (hv : Valid x t) (i : ι) (x' : ℝ) (hx' : x' ∈ Set.Icc (0 : ℝ) 1) (a : Bool → Bool) (ha : ∃ j, a j = true) :
    rdUtil (propTie (Function.update t i a)) (Function.update x i x') (Function.update t i a) (t i) (x i) ≤
      rdUtil (propTie t) x t (t i) (x i) := by
  have : Nonempty ι := ⟨i⟩
  have ht' : ∀ k, ∃ j, Function.update t i a k j = true := by
    intro k
    by_cases hk : k = i
    · subst hk; simpa using ha
    · simpa [Function.update_of_ne hk] using hv.2 k
  have hw := propTie_not t hv.2 true
  have hw' := propTie_not _ ht' true
  simp only [Bool.not_true] at hw hw'
  unfold rdUtil
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ => ?_) (Nat.cast_nonneg _)
  by_cases hm : m = i
  · subst hm
    simp only [Function.update_self]
    have hR : ∑ j, choice (propTie t) (t m) j * util (t m) (x m) j (x m) = 1 := by
      obtain ⟨k, hk⟩ := hv.2 m
      cases h1 : t m true <;> cases h2 : t m false <;>
        simp [choice, util, h1, h2, hw]
      cases k <;> simp_all
    rw [hR]
    have hu := util_mem (a := t m) (hv.1 m) hx'
    have p1 := propTie_mem (Function.update t m a) true
    obtain ⟨k, hk⟩ := ha
    cases h1 : a true <;> cases h2 : a false
    · cases k <;> simp_all
    · simpa [choice, h1, h2] using (hu false).2
    · simpa [choice, h1, h2] using (hu true).2
    · simp only [choice, h1, h2, Fintype.sum_bool, Bool.not_true, Bool.not_false, ite_true, hw']
      have e1 := mul_le_mul_of_nonneg_left (hu true).2 p1.1
      have e2 := mul_le_mul_of_nonneg_left (hu false).2 (sub_nonneg.2 p1.2)
      linarith
  · rw [Function.update_of_ne hm, Function.update_of_ne hm]
    have hu := util_mem (a := t i) (hv.1 i) (hv.1 m)
    cases h1 : t m true <;> cases h2 : t m false <;>
      simp only [choice, h1, h2, Fintype.sum_bool, Bool.not_true, Bool.not_false, ite_true, ite_false,
        Bool.false_eq_true, le_refl]
    -- the dictator approves both facilities
    rw [hw, hw']
    cases g1 : t i true <;> cases g2 : t i false
    · simp [util, g1, g2]
    · have key := propTie_update_le t i a ha false g2 (by simpa using g1)
      rw [hw, hw'] at key
      have z : util (t i) (x i) true (x m) = 0 := by simp [util, g1]
      rw [z]
      have := mul_le_mul_of_nonneg_right key (hu false).1
      linarith
    · have key := propTie_update_le t i a ha true g1 (by simpa using g2)
      have z : util (t i) (x i) false (x m) = 0 := by simp [util, g2]
      rw [z]
      have := mul_le_mul_of_nonneg_right key (hu true).1
      linarith
    · have z : util (t i) (x i) true (x m) = util (t i) (x i) false (x m) := by simp [util, g1, g2]
      rw [z]
      linarith

end OAMD.RandomDictator
