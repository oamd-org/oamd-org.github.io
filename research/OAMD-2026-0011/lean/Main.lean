import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Finsupp.SMul
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Sharp variance inflation for stationary tangent copies

A process `X` is split into forecasts `A` (conditional means given the past) and innovations
`Z = X - A`. The tangent copies of `X` have the same forecasts and fresh innovations.

* Part A: the sharp bound and its strictness for second-order data in a real semi-inner
  product space, with times running over all integers.
* Part B: the exact constant when forecasts use only the last `m` innovations, an explicit
  optimal filter, and sharpness of the unrestricted constant.
* Part C: the same results for stationary finite Markov chains, with both variances written
  as finite sums over paths and copies.
-/

open Finset
open scoped InnerProductSpace

namespace OAMD.Tangent

/-! ## Part A. Second-order processes -/

section General

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unrestricted sharp factor `1 + √(1 - 1/n)`. -/
noncomputable def factor (n : ℕ) : ℝ := 1 + Real.sqrt (1 - 1 / (n : ℝ))

/-- The exact squared-distance remainder. -/
theorem deficit (u z p : E) (c : ℝ)
    (ho : ⟪u, z - p⟫_ℝ = 0) (hs : ‖p‖ ^ 2 = c ^ 2 * ‖z‖ ^ 2) :
    c * ((1 + c) * (‖u‖ ^ 2 + ‖z‖ ^ 2) - ‖u + z‖ ^ 2) = ‖c • u - p‖ ^ 2 := by
  rw [inner_sub_right, sub_eq_zero] at ho
  rw [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_left,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hs, ho]
  ring

theorem le_of_projection (u z p : E) (c : ℝ) (hc : 0 ≤ c)
    (ho : ⟪u, z - p⟫_ℝ = 0) (hs : ‖p‖ ^ 2 = c ^ 2 * ‖z‖ ^ 2) :
    ‖u + z‖ ^ 2 ≤ (1 + c) * (‖u‖ ^ 2 + ‖z‖ ^ 2) := by
  rcases hc.eq_or_lt with rfl | hc
  · have hp : ‖p‖ = 0 := by
      have : ‖p‖ ^ 2 = 0 := by rw [hs]; ring
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    have h1 : ⟪u, p⟫_ℝ = 0 := by
      have := abs_real_inner_le_norm u p
      rw [hp, mul_zero] at this
      exact abs_nonpos_iff.mp this
    rw [inner_sub_right, h1, sub_zero] at ho
    rw [norm_add_sq_real, ho]
    linarith
  · have h := deficit u z p c ho hs
    have h2 : 0 ≤ c * ((1 + c) * (‖u‖ ^ 2 + ‖z‖ ^ 2) - ‖u + z‖ ^ 2) := by
      rw [h]; positivity
    have := nonneg_of_mul_nonneg_right h2 hc
    linarith

theorem norm_eq_zero_of_equality (u z p : E) (c : ℝ)
    (ho : ⟪u, z - p⟫_ℝ = 0) (hs : ‖p‖ ^ 2 = c ^ 2 * ‖z‖ ^ 2)
    (he : ‖u + z‖ ^ 2 = (1 + c) * (‖u‖ ^ 2 + ‖z‖ ^ 2)) : ‖c • u - p‖ = 0 := by
  have h := deficit u z p c ho hs
  rw [he, sub_self, mul_zero] at h
  exact pow_eq_zero_iff (two_ne_zero) |>.mp h.symm

theorem inner_eq_zero_of_norm_eq_zero {x : E} (h : ‖x‖ = 0) (y : E) : ⟪x, y⟫_ℝ = 0 := by
  have := abs_real_inner_le_norm x y
  rw [h, zero_mul] at this
  exact abs_nonpos_iff.mp this

/-- Energy of a finite sum over an injective list of orthogonal increments. -/
theorem energy {ι : Type*} [DecidableEq ι] (z : ι → E) (s : ℝ) (K : Finset ι)
    (h : ∀ i ∈ K, ∀ j ∈ K, ⟪z i, z j⟫_ℝ = if i = j then s else 0) :
    ‖∑ i ∈ K, z i‖ ^ 2 = K.card * s := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  have : ∀ i ∈ K, ⟪z i, ∑ j ∈ K, z j⟫_ℝ = s := by
    intro i hi
    rw [inner_sum, sum_congr rfl (fun j hj => h i hi j hj), sum_ite_eq, ite_eq_left hi]
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul]

/-- Squared size of the coefficient, with window length `k + 1`. -/
theorem coeff_sq (k : ℕ) :
    Real.sqrt (1 - 1 / ((k + 1 : ℕ) : ℝ)) ^ 2 = (k : ℝ) / (k + 1) := by
  have h : (1 : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) = (k : ℝ) / (k + 1) := by
    push_cast; field_simp; ring
  rw [h]
  exact Real.sq_sqrt (by positivity)

section Horizon

variable (A Z : ℕ → E) (s : ℝ) (α : ℤ → ℝ) (k T : ℕ)

theorem horizon_projection
    (hZ : ∀ i < T + k + 1, ∀ j < T + k + 1, ⟪Z i, Z j⟫_ℝ = if i = j then s else 0)
    (hA : ∀ i < T + k + 1, ∀ j < T + k + 1, ⟪A i, Z j⟫_ℝ = α (i - j))
    (h0 : ∀ d ≤ 0, α d = 0) :
    ⟪∑ i ∈ range (k + 1), A (T + i),
      ∑ i ∈ range (k + 1), Z (T + i) - ∑ i ∈ range k, Z (T + i)⟫_ℝ = 0 ∧
    ‖∑ i ∈ range k, Z (T + i)‖ ^ 2 =
      Real.sqrt (1 - 1 / ((k + 1 : ℕ) : ℝ)) ^ 2 * ‖∑ i ∈ range (k + 1), Z (T + i)‖ ^ 2 ∧
    ‖∑ i ∈ range (k + 1), Z (T + i)‖ ^ 2 = ((k + 1 : ℕ) : ℝ) * s := by
  have e : ∀ K ≤ k + 1, ‖∑ i ∈ range K, Z (T + i)‖ ^ 2 = (K : ℝ) * s := by
    intro K hK
    rw [energy (fun i => Z (T + i)) s (range K), card_range]
    intro i hi j hj
    rw [mem_range] at hi hj
    rw [hZ _ (by omega) _ (by omega)]
    simp
  refine ⟨?_, ?_, e _ le_rfl⟩
  · rw [sum_range_succ (fun i => Z (T + i)), add_sub_cancel_left, sum_inner]
    refine sum_eq_zero fun i hi => ?_
    rw [mem_range] at hi
    rw [hA _ (by omega) _ (by omega)]
    exact h0 _ (by push_cast; omega)
  · rw [e k (by omega), e (k + 1) le_rfl, coeff_sq]
    push_cast
    field_simp

/-- The sharp bound for a window of length `k + 1` starting at time `T`. -/
theorem horizon_bound
    (hZ : ∀ i < T + k + 1, ∀ j < T + k + 1, ⟪Z i, Z j⟫_ℝ = if i = j then s else 0)
    (hA : ∀ i < T + k + 1, ∀ j < T + k + 1, ⟪A i, Z j⟫_ℝ = α (i - j))
    (h0 : ∀ d ≤ 0, α d = 0) :
    ‖∑ i ∈ range (k + 1), A (T + i) + ∑ i ∈ range (k + 1), Z (T + i)‖ ^ 2 ≤
      factor (k + 1) * (‖∑ i ∈ range (k + 1), A (T + i)‖ ^ 2 + ((k + 1 : ℕ) : ℝ) * s) := by
  obtain ⟨h1, h2, h3⟩ := horizon_projection A Z s α k T hZ hA h0
  rw [← h3]
  exact le_of_projection _ _ _ _ (Real.sqrt_nonneg _) h1 h2

/-- Equality in a window with a past of length `Q (k+1)` forces a large forecast:
the forecast coefficient at each lag `q (k+1) + 1` must be the same nonzero number. -/
theorem horizon_equality (hk : 0 < k) (Q : ℕ) (hT : T = Q * (k + 1))
    (hZ : ∀ i < T + k + 1, ∀ j < T + k + 1, ⟪Z i, Z j⟫_ℝ = if i = j then s else 0)
    (hA : ∀ i < T + k + 1, ∀ j < T + k + 1, ⟪A i, Z j⟫_ℝ = α (i - j))
    (h0 : ∀ d ≤ 0, α d = 0)
    (he : ‖∑ i ∈ range (k + 1), A (T + i) + ∑ i ∈ range (k + 1), Z (T + i)‖ ^ 2 =
      factor (k + 1) * (‖∑ i ∈ range (k + 1), A (T + i)‖ ^ 2 + ((k + 1 : ℕ) : ℝ) * s)) :
    (Q : ℝ) * s ≤ ‖A (T + k)‖ ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := horizon_projection A Z s α k T hZ hA h0
  rw [← h3] at he
  have hz := norm_eq_zero_of_equality _ _ _ _ h1 h2 he
  have hc2 := coeff_sq k
  set c := Real.sqrt (1 - 1 / ((k + 1 : ℕ) : ℝ)) with hc
  -- pair the vector identity with each innovation
  have pair : ∀ m < T + k + 1, c * ∑ i ∈ range (k + 1), α (T + i - m) =
      if T ≤ m ∧ m < T + k then s else 0 := by
    intro m hm
    have := inner_eq_zero_of_norm_eq_zero hz (Z m)
    rw [inner_sub_left, real_inner_smul_left, sum_inner, sum_inner, sub_eq_zero] at this
    have a1 : ∑ i ∈ range (k + 1), ⟪A (T + i), Z m⟫_ℝ =
        ∑ i ∈ range (k + 1), α (T + i - m) := by
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [hA _ (by omega) _ hm]
      push_cast; rfl
    rw [← a1, this]
    split_ifs with hw
    · rw [sum_eq_single (m - T)]
      · rw [hZ _ (by omega) _ hm, ite_eq_left (by omega)]
      · intro b hb hne
        rw [mem_range] at hb
        rw [hZ _ (by omega) _ hm, ite_eq_right (by omega)]
      · intro hn
        exact absurd (mem_range.mpr (by omega)) hn
    · refine sum_eq_zero fun i hi => ?_
      rw [mem_range] at hi
      rw [hZ _ (by omega) _ hm, ite_eq_right (by omega)]
  -- subtract consecutive equations
  have step : ∀ m, m + 1 < T + k + 1 → c * α (T + k - m) - c * α (T - m - 1) =
      (if T ≤ m ∧ m < T + k then s else 0) - (if T ≤ m + 1 ∧ m + 1 < T + k then s else 0) := by
    intro m hm
    rw [← pair m (by omega), ← pair (m + 1) hm, sum_range_succ, sum_range_succ']
    have : ∑ i ∈ range k, α (T + ((i + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ)) =
        ∑ i ∈ range k, α (T + i - m) :=
      sum_congr rfl fun i _ => by congr 1; push_cast; ring
    rw [this]
    have e1 : (T : ℤ) + ((0 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) = T - m - 1 := by push_cast; ring
    rw [e1]
    ring
  have lag : ∀ q : ℕ, q * (k + 1) + 1 ≤ T → c * α ((q * (k + 1) + 1 : ℕ) : ℤ) = s := by
    intro q
    induction q with
    | zero =>
      intro _
      have := step (T + k - 1) (by omega)
      rw [ite_eq_left (by omega), ite_eq_right (by omega), h0 (T - ((T + k - 1 : ℕ) : ℤ) - 1) (by omega)] at this
      have e1 : (T : ℤ) + k - ((T + k - 1 : ℕ) : ℤ) = ((0 * (k + 1) + 1 : ℕ) : ℤ) := by omega
      rw [e1] at this
      linarith
    | succ q ih =>
      intro hq
      have hq' : q * (k + 1) + (k + 1) + 1 ≤ T := by linarith [Nat.succ_mul q (k + 1)]
      have := step (T - 1 - (q * (k + 1) + 1)) (by omega)
      rw [ite_eq_right (by omega), ite_eq_right (by omega)] at this
      have e1 : (T : ℤ) + k - ((T - 1 - (q * (k + 1) + 1) : ℕ) : ℤ) =
          (((q + 1) * (k + 1) + 1 : ℕ) : ℤ) := by
        have : (q + 1) * (k + 1) = q * (k + 1) + (k + 1) := Nat.succ_mul q (k + 1)
        rw [this]; omega
      have e2 : (T : ℤ) - ((T - 1 - (q * (k + 1) + 1) : ℕ) : ℤ) - 1 =
          ((q * (k + 1) + 1 : ℕ) : ℤ) := by omega
      rw [e1, e2, ih (by omega)] at this
      linarith
  -- Bessel's inequality through one test vector
  have idx : ∀ q ∈ range Q, q * (k + 1) + 1 ≤ T := by
    intro q hq
    rw [mem_range] at hq
    have : (q + 1) * (k + 1) ≤ Q * (k + 1) := Nat.mul_le_mul_right _ hq
    rw [hT]
    linarith [Nat.succ_mul q (k + 1)]
  set W : E := ∑ q ∈ range Q, Z (T + k - (q * (k + 1) + 1)) with hW
  have w1 : c * ⟪A (T + k), W⟫_ℝ = Q * s := by
    rw [hW, inner_sum, mul_sum]
    have : ∀ q ∈ range Q, c * ⟪A (T + k), Z (T + k - (q * (k + 1) + 1))⟫_ℝ = s := by
      intro q hq
      have hi := idx q hq
      rw [hA _ (by omega) _ (by omega), ← lag q hi]
      congr 2
      omega
    rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]
  have w2 : ‖W‖ ^ 2 = Q * s := by
    rw [hW, energy (fun q => Z (T + k - (q * (k + 1) + 1))) s (range Q), card_range]
    intro i hi j hj
    have h1 := idx i hi
    have h2 := idx j hj
    rw [hZ _ (by omega) _ (by omega)]
    congr 1
    apply propext
    constructor
    · intro h
      have : i * (k + 1) = j * (k + 1) := by omega
      exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) this
    · rintro rfl; rfl
  have cs : ⟪A (T + k), W⟫_ℝ ^ 2 ≤ ‖A (T + k)‖ ^ 2 * ‖W‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  rw [w2] at cs
  have hs0 : 0 ≤ (Q : ℝ) * s := by rw [← w2]; positivity
  have hcle : c ^ 2 ≤ 1 := by
    rw [hc2, div_le_one (by positivity)]; linarith
  have main : ((Q : ℝ) * s) * (Q * s) ≤ ‖A (T + k)‖ ^ 2 * (Q * s) := by
    calc ((Q : ℝ) * s) * (Q * s) = c ^ 2 * ⟪A (T + k), W⟫_ℝ ^ 2 := by rw [← w1]; ring
      _ ≤ 1 * (‖A (T + k)‖ ^ 2 * (Q * s)) := by
          apply mul_le_mul hcle cs (by positivity) (by norm_num)
      _ = _ := one_mul _
  rcases hs0.eq_or_lt with h | h
  · rw [← h]; positivity
  · exact le_of_mul_le_mul_right main h

end Horizon

/-- Second-order data of a stationary process split into forecasts `A` and innovations `Z`.
In `L²` of a probability space: `A t` is the conditional mean of the centered observation
`X t` given the past before `t`, and `Z t = X t - A t`.  Only the consequences listed here
are used; they follow from the conditional-mean property and second-order stationarity. -/
structure SecondOrder (A Z : ℤ → E) (s : ℝ) : Prop where
  /-- innovations are orthogonal with common second moment `s` -/
  innovation : ∀ i j, ⟪Z i, Z j⟫_ℝ = if i = j then s else 0
  /-- a forecast is orthogonal to present and future innovations -/
  predictable : ∀ i j, i ≤ j → ⟪A i, Z j⟫_ℝ = 0
  /-- the forecast-innovation covariance depends on the lag only -/
  stationary : ∀ i j, ⟪A (i + 1), Z (j + 1)⟫_ℝ = ⟪A i, Z j⟫_ℝ

namespace SecondOrder

variable {A Z : ℤ → E} {s : ℝ}

theorem shift_nat (h : SecondOrder A Z s) (i j : ℤ) (r : ℕ) :
    ⟪A (i + r), Z (j + r)⟫_ℝ = ⟪A i, Z j⟫_ℝ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← ih, ← h.stationary (i + r) (j + r)]
    push_cast
    rw [add_assoc, add_assoc]

theorem lag (h : SecondOrder A Z s) (i j : ℤ) : ⟪A i, Z j⟫_ℝ = ⟪A (i - j), Z 0⟫_ℝ := by
  rcases le_total 0 j with hj | hj
  · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    have := h.shift_nat (i - r) 0 r
    rw [sub_add_cancel, zero_add] at this
    exact this
  · obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hj)
    have := h.shift_nat i j r
    rw [← this]
    congr 2 <;> congr 1 <;> omega

/-- **Upper bound.** The variance of the original `n`-term sum is at most
`1 + √(1 - 1/n)` times the variance of the tangent-copy sum. -/
theorem bound (h : SecondOrder A Z s) (n : ℕ) :
    ‖∑ t ∈ range n, (A t + Z t)‖ ^ 2 ≤
      factor n * (‖∑ t ∈ range n, A t‖ ^ 2 + n * s) := by
  cases n with
  | zero => simp
  | succ k =>
    have := horizon_bound (fun i : ℕ => A i) (fun i : ℕ => Z i) s (fun d => ⟪A d, Z 0⟫_ℝ) k 0
      (fun i _ j _ => by rw [h.innovation]; simp) (fun i _ j _ => h.lag i j)
      (fun d hd => h.predictable d 0 hd)
    simp only [zero_add] at this
    rw [sum_add_distrib]
    exact this

/-- **Exact remainder.** With `ρ = √(1 - 1/n)` and `n = k + 1`, the gap in the bound is
`1/ρ` times the squared distance between `ρ` times the forecast sum and the sum of all
innovations but the last. -/
theorem remainder (h : SecondOrder A Z s) (k : ℕ) :
    Real.sqrt (1 - 1 / ((k + 1 : ℕ) : ℝ)) *
      (factor (k + 1) * (‖∑ t ∈ range (k + 1), A t‖ ^ 2 + ((k + 1 : ℕ) : ℝ) * s) -
        ‖∑ t ∈ range (k + 1), (A t + Z t)‖ ^ 2) =
      ‖Real.sqrt (1 - 1 / ((k + 1 : ℕ) : ℝ)) • ∑ t ∈ range (k + 1), A t -
        ∑ t ∈ range k, Z t‖ ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := horizon_projection (fun i : ℕ => A i) (fun i : ℕ => Z i) s
    (fun d => ⟪A d, Z 0⟫_ℝ) k 0
    (fun i _ j _ => by rw [h.innovation]; simp) (fun i _ j _ => h.lag i j)
    (fun d hd => h.predictable d 0 hd)
  simp only [zero_add] at h1 h2 h3
  rw [sum_add_distrib, ← h3, factor]
  exact deficit _ _ _ _ h1 h2

/-- **Strictness.** For `n > 1` equality never holds with positive tangent variance. -/
theorem strict (h : SecondOrder A Z s) (n : ℕ) (hn : 1 < n)
    (hD : 0 < ‖∑ t ∈ range n, A t‖ ^ 2 + n * s) :
    ‖∑ t ∈ range n, (A t + Z t)‖ ^ 2 <
      factor n * (‖∑ t ∈ range n, A t‖ ^ 2 + n * s) := by
  refine lt_of_le_of_ne (h.bound n) fun he => ?_
  have hs : 0 ≤ s := by
    have := h.innovation 0 0
    rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at this
    rw [← this]; positivity
  rcases hs.eq_or_lt with hs0 | hs0
  · -- without innovations both variances agree and the factor exceeds one
    have hz : ‖∑ t ∈ range n, Z (t : ℤ)‖ ^ 2 = 0 := by
      rw [energy (fun t : ℕ => Z (t : ℤ)) s (range n)
        (fun i _ j _ => by rw [h.innovation]; simp), ← hs0, mul_zero]
    have hz' : ‖∑ t ∈ range n, Z (t : ℤ)‖ = 0 := pow_eq_zero_iff two_ne_zero |>.mp hz
    rw [sum_add_distrib, norm_add_sq_real, real_inner_comm,
      inner_eq_zero_of_norm_eq_zero hz', hz, ← hs0] at he
    rw [← hs0] at hD
    have hf : 0 < Real.sqrt (1 - 1 / (n : ℝ)) := by
      apply Real.sqrt_pos.mpr
      rw [sub_pos, div_lt_one (by positivity)]
      exact_mod_cast hn
    unfold factor at he
    nlinarith [mul_pos hf hD]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨Q, hQ⟩ := exists_nat_gt (‖A k‖ ^ 2 / s)
    rw [div_lt_iff₀ hs0] at hQ
    set T := Q * (k + 1) with hT
    -- move the window: time `i` of the horizon is time `i - T` of the process
    have := horizon_equality (fun i : ℕ => A (i - T)) (fun i : ℕ => Z (i - T)) s
      (fun d => ⟪A d, Z 0⟫_ℝ) k T (by omega) Q hT
      (fun i _ j _ => by rw [h.innovation]; simp)
      (fun i _ j _ => by rw [h.lag]; congr 2; ring)
      (fun d hd => h.predictable d 0 hd)
      (by
        have e : ∀ i : ℕ, ((T + i : ℕ) : ℤ) - T = i := fun i => by push_cast; ring
        simp only [e]
        rw [← sum_add_distrib]
        exact he)
    have e : ((T + k : ℕ) : ℤ) - T = k := by push_cast; ring
    rw [e] at this
    linarith

end SecondOrder

end General

/-! ## Part B. Finite forecast memory -/

section Coefficients

/-- `count n m r` is the number of integers in `[1, n+m-1]` congruent to `r` modulo `n`,
for `1 ≤ r ≤ n` and `m ≥ 1`. -/
def count (n m r : ℕ) : ℕ := 1 + (n + m - 1 - r) / n

/-- The sum `H = ∑_{r=1}^{n-1} 1 / L_r`. -/
noncomputable def recip (n m : ℕ) : ℝ := ∑ r ∈ Icc 1 (n - 1), 1 / (count n m r : ℝ)

/-- The squared residual `R = 1 + H / (1 + L_n H)`. -/
noncomputable def loss (n m : ℕ) : ℝ := 1 + recip n m / (1 + count n m n * recip n m)

/-- The exact factor for forecast memory `m ≥ 1`. -/
noncomputable def memFactor (n m : ℕ) : ℝ := 1 + Real.sqrt (1 - loss n m / n)

/-- Common total of the residual in each residue class. -/
noncomputable def total (n m : ℕ) : ℝ := 1 / (1 + count n m n * recip n m)

/-- Residual on one period. -/
noncomputable def period (n m ρ : ℕ) : ℝ :=
  if ρ + 1 = n then (total n m - 1) / count n m n else total n m / count n m (ρ + 1)

/-- The residual vector. -/
noncomputable def resid (n m : ℕ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => period n m (i % n)

/-- Partial sums of the (unnormalised) optimal filter. -/
noncomputable def partialSum (n m : ℕ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => (if i % n + 1 = n then 0 else 1) - ((i / n : ℕ) + 1) * period n m (i % n)

/-- The optimal filter with memory `m`; it is used at the lags `1, …, m`. -/
noncomputable def optFilter (n m i : ℕ) : ℝ :=
  (partialSum n m i - partialSum n m (i - 1)) / Real.sqrt (1 - loss n m / n)

theorem count_pos (n m r : ℕ) : (0 : ℝ) < count n m r := by
  unfold count; push_cast; positivity

theorem one_le_count (n m r : ℕ) : (1 : ℝ) ≤ count n m r := by
  unfold count; push_cast
  have : (0 : ℝ) ≤ (((n + m - 1 - r) / n : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

theorem recip_eq (k m : ℕ) :
    recip (k + 1) m = ∑ ρ ∈ range k, 1 / (count (k + 1) m (ρ + 1) : ℝ) := by
  unfold recip
  rw [Nat.add_sub_cancel, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp [add_comm]

theorem recip_nonneg (n m : ℕ) : 0 ≤ recip n m :=
  sum_nonneg fun r _ => (one_div_pos.mpr (count_pos n m r)).le

theorem denom_pos (n m : ℕ) : 0 < 1 + count n m n * recip n m := by
  have := mul_nonneg (count_pos n m n).le (recip_nonneg n m)
  linarith

theorem loss_eq (n m : ℕ) : loss n m = 1 + total n m * recip n m := by
  unfold loss total; ring

theorem total_eq (n m : ℕ) : total n m * (1 + count n m n * recip n m) = 1 := by
  unfold total; exact one_div_mul_cancel (denom_pos n m).ne'

theorem last_eq (n m : ℕ) : (total n m - 1) / count n m n = - (total n m * recip n m) := by
  rw [div_eq_iff (count_pos n m n).ne']
  linarith [total_eq n m]

/-- Counting indices by residue class. -/
theorem sum_mod (n : ℕ) (hn : 0 < n) (G : ℕ → ℝ) (M : ℕ) :
    ∑ i ∈ range M, G (i % n) = ∑ ρ ∈ range n, (((M + n - 1 - ρ) / n : ℕ) : ℝ) * G ρ := by
  induction M with
  | zero =>
    symm
    simp only [range_zero, sum_empty]
    refine sum_eq_zero fun ρ _ => ?_
    rw [Nat.div_eq_of_lt (by omega)]
    simp
  | succ M ih =>
    rw [sum_range_succ, ih]
    have key : ∀ ρ ∈ range n, (((M + 1 + n - 1 - ρ) / n : ℕ) : ℝ) * G ρ =
        (((M + n - 1 - ρ) / n : ℕ) : ℝ) * G ρ + if ρ = M % n then G ρ else 0 := by
      intro ρ hρ
      rw [mem_range] at hρ
      have e : M + 1 + n - 1 - ρ = (M + n - 1 - ρ) + 1 := by omega
      rw [e, Nat.succ_div]
      have iff : (n ∣ M + n - 1 - ρ + 1) ↔ ρ = M % n := by
        have hd := Nat.div_add_mod M n
        have hm := Nat.mod_lt M hn
        have e2 : M + n - 1 - ρ + 1 = n * (M / n) + (M % n + n - ρ) := by omega
        rw [e2, Nat.dvd_add_right (dvd_mul_right _ _)]
        constructor
        · rintro ⟨w, hw⟩
          have h1 : 0 < n * w := by omega
          have h2 : n * w < n * 2 := by omega
          have hw1 : w = 1 := by
            have a := Nat.pos_of_mul_pos_left h1
            have b := Nat.lt_of_mul_lt_mul_left h2
            omega
          rw [hw1] at hw
          omega
        · intro h
          exact ⟨1, by omega⟩
      by_cases h : ρ = M % n
      · rw [ite_eq_left (iff.mpr h), ite_eq_left h]; push_cast; ring
      · rw [ite_eq_right (fun x => h (iff.mp x)), ite_eq_right h]; push_cast; ring
    rw [sum_congr rfl key, sum_add_distrib, sum_ite_eq' (range n) (M % n) G,
      ite_eq_left (mem_range.mpr (Nat.mod_lt M hn))]

theorem sum_mod_count (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (G : ℕ → ℝ) :
    ∑ i ∈ range (n + m - 1), G (i % n) = ∑ ρ ∈ range n, (count n m (ρ + 1) : ℝ) * G ρ := by
  rw [sum_mod n hn]
  refine sum_congr rfl fun ρ hρ => ?_
  rw [mem_range] at hρ
  have : n + m - 1 + n - 1 - ρ = (n + m - 1 - (ρ + 1)) + n := by omega
  rw [this, Nat.add_div_right _ hn, count, Nat.add_comm]

theorem period_sum (k m : ℕ) : ∑ ρ ∈ range (k + 1), period (k + 1) m ρ = 0 := by
  rw [sum_range_succ]
  have h1 : ∑ ρ ∈ range k, period (k + 1) m ρ = total (k + 1) m * recip (k + 1) m := by
    rw [recip_eq, mul_sum]
    refine sum_congr rfl fun ρ hρ => ?_
    rw [mem_range] at hρ
    rw [period, ite_eq_right (by omega)]
    ring
  rw [h1, period, ite_eq_left rfl, last_eq]
  ring

theorem period_sum_head (k m : ℕ) :
    ∑ ρ ∈ range k, period (k + 1) m ρ = total (k + 1) m * recip (k + 1) m := by
  have h := period_sum k m
  rw [sum_range_succ, period, ite_eq_left rfl, last_eq] at h
  linarith

/-- The sum of the squared residual. -/
theorem resid_sq (k m : ℕ) (hm : 0 < m) :
    ∑ j ∈ range (k + 1 + m), resid (k + 1) m j ^ 2 = loss (k + 1) m := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have e : k + 1 + (m + 1) = (k + 1 + (m + 1) - 1) + 1 := by omega
  rw [e, sum_range_succ']
  simp only [resid]
  rw [sum_mod_count (k + 1) (m + 1) (by omega) (by omega)
    (fun ρ => period (k + 1) (m + 1) ρ ^ 2), sum_range_succ]
  have h1 : ∑ ρ ∈ range k, (count (k + 1) (m + 1) (ρ + 1) : ℝ) * period (k + 1) (m + 1) ρ ^ 2 =
      total (k + 1) (m + 1) ^ 2 * recip (k + 1) (m + 1) := by
    rw [recip_eq, mul_sum]
    refine sum_congr rfl fun ρ hρ => ?_
    rw [mem_range] at hρ
    rw [period, ite_eq_right (by omega)]
    have := (count_pos (k + 1) (m + 1) (ρ + 1)).ne'
    field_simp
  rw [h1, period, ite_eq_left rfl, last_eq, loss_eq]
  have := total_eq (k + 1) (m + 1)
  linear_combination (total (k + 1) (m + 1) * recip (k + 1) (m + 1)) * this

theorem resid_head (k m : ℕ) :
    ∑ j ∈ range (k + 1), resid (k + 1) m j = loss (k + 1) m := by
  rw [sum_range_succ', loss_eq, ← period_sum_head, add_comm]
  congr 1
  refine sum_congr rfl fun ρ hρ => ?_
  rw [mem_range] at hρ
  rw [resid, Nat.mod_eq_of_lt (by omega)]

/-- Every window of length `n` that starts at a positive index has zero sum. -/
theorem resid_window (k m d : ℕ) :
    ∑ l ∈ range (k + 1), resid (k + 1) m (l + d + 1) = 0 := by
  induction d with
  | zero =>
    rw [← period_sum k m]
    refine sum_congr rfl fun ρ hρ => ?_
    rw [mem_range] at hρ
    rw [resid, Nat.mod_eq_of_lt hρ]
  | succ d ih =>
    rw [sum_range_succ]
    rw [sum_range_succ'] at ih
    rw [← ih]
    congr 1
    · exact sum_congr rfl fun l _ => by congr 1; ring
    · have e1 : k + (d + 1) + 1 = (d + (k + 1)) + 1 := by ring
      rw [e1, resid, Nat.add_mod_right, zero_add, resid]

theorem partialSum_head (k m j : ℕ) (hj : j < k + 1) :
    partialSum (k + 1) m j = 1 - resid (k + 1) m j := by
  cases j with
  | zero => simp [partialSum, resid]
  | succ i =>
    rw [partialSum, resid, Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega),
      ite_eq_right (by omega)]
    push_cast; ring

theorem partialSum_step (k m i : ℕ) :
    partialSum (k + 1) m (k + 1 + i) - partialSum (k + 1) m i = - resid (k + 1) m (k + 1 + i) := by
  cases i with
  | zero =>
    rw [add_zero, partialSum, partialSum, resid, Nat.mod_eq_of_lt (by omega),
      Nat.div_eq_of_lt (by omega), ite_eq_left rfl]
    push_cast; ring
  | succ i =>
    have e : k + 1 + (i + 1) = (i + (k + 1)) + 1 := by ring
    rw [e, partialSum, partialSum, resid, Nat.add_mod_right, Nat.add_div_right _ (by omega)]
    push_cast; ring

theorem partialSum_tail (k m l : ℕ) (hm : 0 < m) (hl : l < k + 1) :
    partialSum (k + 1) m (m + l) = 1 - total (k + 1) m := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have e : m + 1 + l = (m + l) + 1 := by ring
  rw [e, partialSum]
  set i := m + l with hi
  have hd := Nat.div_add_mod i (k + 1)
  have hr := Nat.mod_lt i (Nat.succ_pos k)
  have hc : count (k + 1) (m + 1) (i % (k + 1) + 1) = i / (k + 1) + 1 := by
    unfold count
    rw [Nat.add_comm 1]
    congr 1
    have : k + 1 + (m + 1) - 1 - (i % (k + 1) + 1) = (k - l) + (k + 1) * (i / (k + 1)) := by omega
    rw [this, Nat.add_mul_div_left _ _ (Nat.succ_pos k), Nat.div_eq_of_lt (by omega), zero_add]
  have hc' : (count (k + 1) (m + 1) (i % (k + 1) + 1) : ℝ) = ((i / (k + 1) : ℕ) : ℝ) + 1 := by
    rw [hc]; push_cast; ring
  have hpos := count_pos (k + 1) (m + 1) (i % (k + 1) + 1)
  rw [← hc', period]
  by_cases h : i % (k + 1) + 1 = k + 1
  · rw [ite_eq_left h, ite_eq_left h, h]
    rw [h] at hpos
    field_simp
    ring
  · rw [ite_eq_right h, ite_eq_right h]
    field_simp

theorem loss_lt_two (n m : ℕ) : loss n m < 2 := by
  have h : recip n m / (1 + count n m n * recip n m) < 1 := by
    rw [div_lt_one (denom_pos n m)]
    nlinarith [recip_nonneg n m, one_le_count n m n]
  unfold loss; linarith

theorem one_le_loss (n m : ℕ) : 1 ≤ loss n m := by
  have := div_nonneg (recip_nonneg n m) (denom_pos n m).le
  unfold loss; linarith

theorem loss_div_lt_one (n m : ℕ) (hn : 1 < n) : loss n m / n < 1 := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_lt_one (by linarith)]
  linarith [loss_lt_two n m]

theorem loss_le (n m : ℕ) (hn : 0 < n) : loss n m / n ≤ 1 := by
  rcases Nat.lt_or_ge 1 n with h | h
  · exact (loss_div_lt_one n m h).le
  · obtain rfl : n = 1 := by omega
    simp [loss, recip]

end Coefficients
section FiniteMemory

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner product of two combinations of orthogonal increments. -/
theorem inner_comb {ι : Type*} [DecidableEq ι] (z : ι → E) (s : ℝ) (K L : Finset ι) (hL : L ⊆ K)
    (a b : ι → ℝ) (h : ∀ i ∈ K, ∀ j ∈ K, ⟪z i, z j⟫_ℝ = if i = j then s else 0) :
    ⟪∑ i ∈ L, a i • z i, ∑ j ∈ K, b j • z j⟫_ℝ = s * ∑ i ∈ L, a i * b i := by
  rw [sum_inner, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [inner_sum]
  have : ∀ j ∈ K, ⟪a i • z i, b j • z j⟫_ℝ = if i = j then a i * b j * s else 0 := by
    intro j hj
    rw [real_inner_smul_left, real_inner_smul_right, h i (hL hi) j hj]
    split_ifs <;> ring
  rw [sum_congr rfl this, sum_ite_eq, ite_eq_left (hL hi)]
  ring

omit [InnerProductSpace ℝ E] in
/-- Reversal of a window sum. -/
theorem sum_window_reflect (k : ℕ) (f : ℕ → E) :
    ∑ i ∈ range (k + 1), f i = ∑ i ∈ range (k + 1), f (k - i) := by
  rw [← Finset.sum_range_reflect]
  exact sum_congr rfl fun i _ => by congr 1

section Horizon

variable (A Z : ℕ → E) (s : ℝ) (α : ℤ → ℝ) (k m T : ℕ)

/-- The projection identities behind the finite-memory constant. -/
theorem memory_projection (hm : 0 < m) (hT : m ≤ T)
    (hZ : ∀ i < T + k + 1, ∀ j < T + k + 1, ⟪Z i, Z j⟫_ℝ = if i = j then s else 0)
    (hA : ∀ i < T + k + 1, ∀ j < T + k + 1, ⟪A i, Z j⟫_ℝ = α (i - j))
    (h0 : ∀ d ≤ 0, α d = 0) (h1 : ∀ d : ℤ, m < d → α d = 0) :
    let z := ∑ i ∈ range (k + 1), Z (T + i)
    let r := ∑ j ∈ range (k + 1 + m), resid (k + 1) m j • Z (T + k - j)
    ⟪∑ i ∈ range (k + 1), A (T + i), r⟫_ℝ = 0 ∧
    ‖z - r‖ ^ 2 = Real.sqrt (1 - loss (k + 1) m / ((k + 1 : ℕ) : ℝ)) ^ 2 * ‖z‖ ^ 2 ∧
    ‖z‖ ^ 2 = ((k + 1 : ℕ) : ℝ) * s := by
  intro z r
  have hzr : z = ∑ j ∈ range (k + 1), (1 : ℝ) • Z (T + k - j) := by
    show ∑ i ∈ range (k + 1), Z (T + i) = _
    rw [sum_window_reflect k (fun i => Z (T + i))]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [one_smul]
    congr 1
    omega
  have orth : ∀ i ∈ range (k + 1 + m), ∀ j ∈ range (k + 1 + m),
      ⟪Z (T + k - i), Z (T + k - j)⟫_ℝ = if i = j then s else 0 := by
    intro i hi j hj
    rw [mem_range] at hi hj
    rw [hZ _ (by omega) _ (by omega)]
    congr 1
    apply propext
    omega
  have sub : range (k + 1) ⊆ range (k + 1 + m) := range_mono (by omega)
  have zz : ‖z‖ ^ 2 = ((k + 1 : ℕ) : ℝ) * s := by
    rw [← real_inner_self_eq_norm_sq, hzr,
      inner_comb (fun j => Z (T + k - j)) s (range (k + 1)) (range (k + 1)) Subset.rfl
        (fun _ => 1) (fun _ => 1) (fun i hi j hj => orth i (sub hi) j (sub hj))]
    simp [mul_comm]
  have zr : ⟪z, r⟫_ℝ = s * loss (k + 1) m := by
    rw [hzr, inner_comb (fun j => Z (T + k - j)) s (range (k + 1 + m)) (range (k + 1)) sub
        (fun _ => 1) (resid (k + 1) m) orth, ← resid_head]
    simp
  have rr : ‖r‖ ^ 2 = s * loss (k + 1) m := by
    rw [← real_inner_self_eq_norm_sq,
      inner_comb (fun j => Z (T + k - j)) s (range (k + 1 + m)) (range (k + 1 + m)) Subset.rfl
        (resid (k + 1) m) (resid (k + 1) m) orth, ← resid_sq k m hm]
    simp [sq]
  refine ⟨?_, ?_, zz⟩
  · have e1 : ∀ i ∈ range (k + 1), ⟪A (T + i), r⟫_ℝ =
        ∑ d ∈ range m, resid (k + 1) m (k - i + d + 1) * α (d + 1) := by
      intro i hi
      rw [mem_range] at hi
      have e2 : ⟪A (T + i), r⟫_ℝ =
          ∑ j ∈ range (k + 1 + m), resid (k + 1) m j * α (i - k + j) := by
        rw [inner_sum]
        refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        rw [real_inner_smul_right, hA _ (by omega) _ (by omega)]
        congr 2
        omega
      have e3 : k + 1 + m = (k - i + 1) + m + i := by omega
      rw [e2, e3, sum_range_add, sum_range_add]
      have z1 : ∑ x ∈ range (k - i + 1), resid (k + 1) m x * α (i - k + x) = 0 :=
        sum_eq_zero fun x hx => by
          rw [mem_range] at hx
          rw [h0 _ (by omega), mul_zero]
      have z2 : ∑ x ∈ range i, resid (k + 1) m (k - i + 1 + m + x) *
          α (i - k + ((k - i + 1 + m + x : ℕ) : ℤ)) = 0 :=
        sum_eq_zero fun x _ => by rw [h1 _ (by omega), mul_zero]
      rw [z1, z2, zero_add, add_zero]
      refine sum_congr rfl fun d _ => ?_
      congr 2
      · ring
      · omega
    rw [sum_inner, sum_congr rfl e1, sum_comm]
    refine sum_eq_zero fun d _ => ?_
    rw [← sum_mul]
    have := resid_window k m d
    rw [← Finset.sum_range_reflect] at this
    have e4 : ∑ i ∈ range (k + 1), resid (k + 1) m (k - i + d + 1) = 0 := by
      rw [← this]
      exact sum_congr rfl fun i _ => by congr 1
    rw [e4, zero_mul]
  · rw [norm_sub_sq_real, zr, rr, zz,
      Real.sq_sqrt (sub_nonneg.mpr (loss_le (k + 1) m (Nat.succ_pos k)))]
    have : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    ring

/-- The exact finite-memory bound for a window that starts at time `T ≥ m`. -/
theorem memory_horizon_bound (hm : 0 < m) (hT : m ≤ T)
    (hZ : ∀ i < T + k + 1, ∀ j < T + k + 1, ⟪Z i, Z j⟫_ℝ = if i = j then s else 0)
    (hA : ∀ i < T + k + 1, ∀ j < T + k + 1, ⟪A i, Z j⟫_ℝ = α (i - j))
    (h0 : ∀ d ≤ 0, α d = 0) (h1 : ∀ d : ℤ, m < d → α d = 0) :
    ‖∑ i ∈ range (k + 1), A (T + i) + ∑ i ∈ range (k + 1), Z (T + i)‖ ^ 2 ≤
      memFactor (k + 1) m *
        (‖∑ i ∈ range (k + 1), A (T + i)‖ ^ 2 + ((k + 1 : ℕ) : ℝ) * s) := by
  obtain ⟨p1, p2, p3⟩ := memory_projection A Z s α k m T hm hT hZ hA h0 h1
  rw [← p3]
  refine le_of_projection _ _ _ _ (Real.sqrt_nonneg _) ?_ p2
  rw [sub_sub_cancel]
  exact p1

end Horizon

namespace SecondOrder

variable {A Z : ℤ → E} {s : ℝ}

/-- **Finite memory, upper bound.** If the forecasts are orthogonal to every innovation more
than `m ≥ 1` steps back, the factor improves to `memFactor n m`. -/
theorem memory_bound (h : SecondOrder A Z s) (n m : ℕ) (hm : 0 < m)
    (hmem : ∀ t : ℤ, ∀ d : ℤ, m < d → ⟪A t, Z (t - d)⟫_ℝ = 0) :
    ‖∑ t ∈ range n, (A t + Z t)‖ ^ 2 ≤
      memFactor n m * (‖∑ t ∈ range n, A t‖ ^ 2 + n * s) := by
  cases n with
  | zero => simp
  | succ k =>
    have := memory_horizon_bound (fun i : ℕ => A (i - m)) (fun i : ℕ => Z (i - m)) s
      (fun d => ⟪A d, Z 0⟫_ℝ) k m m hm le_rfl
      (fun i _ j _ => by rw [h.innovation]; simp)
      (fun i _ j _ => by rw [h.lag]; congr 2; ring)
      (fun d hd => h.predictable d 0 hd)
      (fun d hd => by have := hmem d d hd; rwa [sub_self] at this)
    have e : ∀ i : ℕ, ((m + i : ℕ) : ℤ) - m = i := fun i => by push_cast; ring
    simp only [e] at this
    rw [sum_add_distrib]
    exact this

/-- **No memory.** If forecasts are orthogonal to all innovations the two variances agree. -/
theorem memory_zero (h : SecondOrder A Z s) (n : ℕ)
    (hmem : ∀ t : ℤ, ∀ d : ℤ, 0 < d → ⟪A t, Z (t - d)⟫_ℝ = 0) :
    ‖∑ t ∈ range n, (A t + Z t)‖ ^ 2 = ‖∑ t ∈ range n, A t‖ ^ 2 + n * s := by
  have hz : ‖∑ t ∈ range n, Z (t : ℤ)‖ ^ 2 = n * s := by
    rw [energy (fun t : ℕ => Z (t : ℤ)) s (range n)
      (fun i _ j _ => by rw [h.innovation]; simp), card_range]
  have hc : ⟪∑ t ∈ range n, A (t : ℤ), ∑ t ∈ range n, Z (t : ℤ)⟫_ℝ = 0 := by
    rw [sum_inner]
    refine sum_eq_zero fun i _ => ?_
    rw [inner_sum]
    refine sum_eq_zero fun j _ => ?_
    rcases le_or_gt (i : ℤ) j with hij | hij
    · exact h.predictable _ _ hij
    · have := hmem i (i - j) (by omega)
      rwa [sub_sub_cancel] at this
  rw [sum_add_distrib, norm_add_sq_real, hc, hz]
  ring

end SecondOrder

/-! ### Attainment -/

/-- The causal moving-average forecast with coefficients `a 1, …, a m`. -/
def forecast (a : ℕ → ℝ) (m : ℕ) (Z : ℤ → E) (t : ℤ) : E :=
  ∑ i ∈ range m, a (i + 1) • Z (t - (i + 1))

theorem inner_forecast (a : ℕ → ℝ) (m : ℕ) (Z : ℤ → E) (s : ℝ)
    (hZ : ∀ i j, ⟪Z i, Z j⟫_ℝ = if i = j then s else 0) (t j : ℤ) :
    ⟪forecast a m Z t, Z j⟫_ℝ = s * ∑ i ∈ range m, if t - j = i + 1 then a (i + 1) else 0 := by
  rw [forecast, sum_inner, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, hZ]
  by_cases h : t - j = i + 1
  · rw [ite_eq_left h, ite_eq_left (by omega)]; ring
  · rw [ite_eq_right h, ite_eq_right (by omega)]; ring

/-- Finite causal filters of orthogonal innovations are second-order data with memory `m`. -/
theorem forecast_secondOrder (a : ℕ → ℝ) (m : ℕ) (Z : ℤ → E) (s : ℝ)
    (hZ : ∀ i j, ⟪Z i, Z j⟫_ℝ = if i = j then s else 0) :
    SecondOrder (forecast a m Z) Z s where
  innovation := hZ
  predictable := by
    intro i j hij
    rw [inner_forecast a m Z s hZ, sum_eq_zero, mul_zero]
    intro l _
    exact ite_eq_right (by omega)
  stationary := by
    intro i j
    rw [inner_forecast a m Z s hZ, inner_forecast a m Z s hZ]
    congr 1
    refine sum_congr rfl fun l _ => ?_
    rw [add_sub_add_right_eq_sub]

theorem forecast_memory (a : ℕ → ℝ) (m : ℕ) (Z : ℤ → E) (s : ℝ)
    (hZ : ∀ i j, ⟪Z i, Z j⟫_ℝ = if i = j then s else 0) (t d : ℤ) (hd : m < d) :
    ⟪forecast a m Z t, Z (t - d)⟫_ℝ = 0 := by
  rw [inner_forecast a m Z s hZ, sum_eq_zero, mul_zero]
  intro l hl
  rw [mem_range] at hl
  exact ite_eq_right (by omega)

/-- Summation by parts for a window of a causal filter. -/
theorem abel (S : ℕ → ℝ) (h0 : S 0 = 0) (Z : ℤ → E) (k m : ℕ) :
    ∑ i ∈ range m, (S (i + 1) - S i) • ∑ t ∈ range (k + 1), Z ((t : ℤ) - (i + 1)) =
      S m • ∑ t ∈ range (k + 1), Z ((t : ℤ) - m) +
        ∑ i ∈ range m, S i • (Z ((k : ℤ) - i) - Z (-1 - (i : ℤ))) := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => S i • (Z ((k : ℤ) - i) - Z (-1 - (i : ℤ))))]
    have tele : ∑ t ∈ range (k + 1), Z ((t : ℤ) - (m + 1)) + Z ((k : ℤ) - m) =
        ∑ t ∈ range (k + 1), Z ((t : ℤ) - m) + Z (-1 - (m : ℤ)) := by
      rw [sum_range_succ', sum_range_succ (fun t : ℕ => Z ((t : ℤ) - m))]
      have : ∑ t ∈ range k, Z (((t + 1 : ℕ) : ℤ) - (m + 1)) = ∑ t ∈ range k, Z ((t : ℤ) - m) :=
        sum_congr rfl fun t _ => by congr 1; push_cast; ring
      rw [this]
      have e : ((0 : ℕ) : ℤ) - (m + 1) = -1 - (m : ℤ) := by push_cast; ring
      rw [e]
      abel
    have tele' : ∑ t ∈ range (k + 1), Z ((t : ℤ) - m) =
        ∑ t ∈ range (k + 1), Z ((t : ℤ) - (m + 1)) + Z ((k : ℤ) - m) - Z (-1 - (m : ℤ)) := by
      rw [tele]; abel
    push_cast
    rw [tele']
    module

/-- The window sum of the unnormalised optimal forecast is the projection. -/
theorem optimal_window (Z : ℤ → E) (k m : ℕ) (hm : 0 < m) :
    ∑ i ∈ range m, (partialSum (k + 1) m (i + 1) - partialSum (k + 1) m i) •
        ∑ t ∈ range (k + 1), Z ((t : ℤ) - (i + 1)) =
      ∑ t ∈ range (k + 1), Z t - ∑ j ∈ range (k + 1 + m), resid (k + 1) m j • Z ((k : ℤ) - j) := by
  rw [abel (partialSum (k + 1) m) rfl]
  set S := partialSum (k + 1) m with hS
  have refl : ∀ f : ℤ → E, ∑ t ∈ range (k + 1), f t = ∑ j ∈ range (k + 1), f ((k : ℤ) - j) := by
    intro f
    rw [sum_window_reflect k (fun i => f i)]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    congr 1
    omega
  have w : S m • ∑ t ∈ range (k + 1), Z ((t : ℤ) - m) =
      ∑ l ∈ range (k + 1), S (m + l) • Z ((k : ℤ) - (m + l : ℕ)) := by
    rw [refl (fun t => Z (t - m)), smul_sum]
    refine sum_congr rfl fun l hl => ?_
    rw [mem_range] at hl
    have a := partialSum_tail k m l hm hl
    have b := partialSum_tail k m 0 hm (Nat.succ_pos k)
    rw [add_zero] at b
    rw [hS, a, b]
    congr 2
    push_cast; ring
  have split : S m • ∑ t ∈ range (k + 1), Z ((t : ℤ) - m) + ∑ i ∈ range m, S i • Z ((k : ℤ) - i) =
      ∑ j ∈ range (k + 1), S j • Z ((k : ℤ) - j) +
        ∑ i ∈ range m, S (k + 1 + i) • Z ((k : ℤ) - (k + 1 + i : ℕ)) := by
    rw [w, add_comm, ← sum_range_add (fun j => S j • Z ((k : ℤ) - (j : ℕ))) m (k + 1),
      add_comm m, sum_range_add]
  simp only [smul_sub, sum_sub_distrib]
  rw [← add_sub_assoc, split,
    sum_range_add (fun j => resid (k + 1) m j • Z ((k : ℤ) - (j : ℕ))) (k + 1) m, refl Z]
  have h1 : ∑ j ∈ range (k + 1), S j • Z ((k : ℤ) - j) =
      ∑ j ∈ range (k + 1), Z ((k : ℤ) - j) -
        ∑ j ∈ range (k + 1), resid (k + 1) m j • Z ((k : ℤ) - j) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [hS, partialSum_head k m j hj, sub_smul, one_smul]
  have h2 : ∑ i ∈ range m, S (k + 1 + i) • Z ((k : ℤ) - (k + 1 + i : ℕ)) -
      ∑ i ∈ range m, S i • Z (-1 - (i : ℤ)) =
      - ∑ i ∈ range m, resid (k + 1) m (k + 1 + i) • Z ((k : ℤ) - (k + 1 + i : ℕ)) := by
    rw [← sum_sub_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    have e : (-1 - (i : ℤ)) = (k : ℤ) - (k + 1 + i : ℕ) := by push_cast; ring
    rw [e, ← sub_smul, partialSum_step k m i, neg_smul]
  rw [h1, add_sub_assoc, h2]
  abel

/-- **Finite memory, attainment.** For orthogonal innovations of positive equal size the
explicit filter `optFilter n m` turns the finite-memory bound into an equality. -/
theorem memory_attained (Z : ℤ → E) (s : ℝ)
    (hZ : ∀ i j, ⟪Z i, Z j⟫_ℝ = if i = j then s else 0) (n m : ℕ) (hn : 1 < n) (hm : 0 < m) :
    ‖∑ t ∈ range n, (forecast (optFilter n m) m Z t + Z t)‖ ^ 2 =
      memFactor n m * (‖∑ t ∈ range n, forecast (optFilter n m) m Z t‖ ^ 2 + n * s) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h := forecast_secondOrder (optFilter (k + 1) m) m Z s hZ
  have e : ∀ i : ℕ, ((m + i : ℕ) : ℤ) - m = i := fun i => by push_cast; ring
  obtain ⟨p1, p2, p3⟩ := memory_projection
    (fun i : ℕ => forecast (optFilter (k + 1) m) m Z (i - m)) (fun i : ℕ => Z (i - m)) s
    (fun d => ⟪forecast (optFilter (k + 1) m) m Z d, Z 0⟫_ℝ) k m m hm le_rfl
    (fun i _ j _ => by rw [h.innovation]; simp)
    (fun i _ j _ => by rw [h.lag]; congr 2; ring)
    (fun d hd => h.predictable d 0 hd)
    (fun d hd => by
      have := forecast_memory (optFilter (k + 1) m) m Z s hZ d d hd
      rwa [sub_self] at this)
  simp only [e] at p1 p2 p3
  have e' : ∑ j ∈ range (k + 1 + m), resid (k + 1) m j • Z (((m + k - j : ℕ) : ℤ) - m) =
      ∑ j ∈ range (k + 1 + m), resid (k + 1) m j • Z ((k : ℤ) - j) := by
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    congr 2
    omega
  rw [e'] at p1 p2
  have hc : 0 < Real.sqrt (1 - loss (k + 1) m / ((k + 1 : ℕ) : ℝ)) :=
    Real.sqrt_pos.mpr (sub_pos.mpr (loss_div_lt_one (k + 1) m hn))
  set c := Real.sqrt (1 - loss (k + 1) m / ((k + 1 : ℕ) : ℝ)) with hcdef
  have hu : c • ∑ t ∈ range (k + 1), forecast (optFilter (k + 1) m) m Z t =
      ∑ t ∈ range (k + 1), Z t - ∑ j ∈ range (k + 1 + m), resid (k + 1) m j • Z ((k : ℤ) - j) := by
    rw [← optimal_window Z k m hm]
    simp only [forecast]
    rw [sum_comm, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← smul_sum, smul_smul]
    congr 1
    rw [optFilter, Nat.add_sub_cancel, ← hcdef]
    field_simp
  have d := deficit (∑ t ∈ range (k + 1), forecast (optFilter (k + 1) m) m Z t)
    (∑ t ∈ range (k + 1), Z (t : ℤ)) _ c (by rw [sub_sub_cancel]; exact p1) p2
  rw [hu, sub_self, norm_zero, zero_pow two_ne_zero] at d
  have d' := (mul_eq_zero.mp d).resolve_left hc.ne'
  rw [p3] at d'
  rw [sum_add_distrib, memFactor, ← hcdef]
  linarith

/-- The finite-memory factor approaches the unrestricted factor. -/
theorem exists_memory (n : ℕ) (hn : 0 < n) (c : ℝ) (hc : c < factor n) :
    ∃ m, 0 < m ∧ c < memFactor n m := by
  rcases lt_or_ge (c - 1) 0 with h | h
  · refine ⟨1, one_pos, ?_⟩
    have := Real.sqrt_nonneg (1 - loss n 1 / n)
    unfold memFactor; linarith
  · have hx : c - 1 < Real.sqrt (1 - 1 / (n : ℝ)) := by unfold factor at hc; linarith
    rw [Real.lt_sqrt h] at hx
    obtain ⟨q, hq⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
    refine ⟨n * q + 1, Nat.succ_pos _, ?_⟩
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hL : (count n (n * q + 1) n : ℝ) = q + 1 := by
      have : n + (n * q + 1) - 1 - n = n * q := by omega
      rw [count, this, Nat.mul_div_cancel_left _ hn]
      push_cast; ring
    have hl : loss n (n * q + 1) - 1 ≤ 1 / ((q : ℝ) + 1) := by
      have hd := denom_pos n (n * q + 1)
      unfold loss
      rw [hL] at hd ⊢
      rw [add_sub_cancel_left, div_le_div_iff₀ hd (by positivity)]
      linarith
    have hl2 : (loss n (n * q + 1) - 1) / n ≤ loss n (n * q + 1) - 1 :=
      div_le_self (by linarith [one_le_loss n (n * q + 1)]) hn1
    have hx2 : c - 1 < Real.sqrt (1 - loss n (n * q + 1) / n) := by
      rw [Real.lt_sqrt h]
      rw [sub_div] at hl2
      linarith
    unfold memFactor; linarith

/-- For `n > 1` every finite memory gives a strictly smaller factor than the unrestricted one. -/
theorem memFactor_lt_factor (n m : ℕ) (hn : 1 < n) : memFactor n m < factor n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hH : 0 < recip n m := by
    refine sum_pos (fun r _ => one_div_pos.mpr (count_pos n m r)) ⟨1, ?_⟩
    rw [mem_Icc]; omega
  have hl : 1 < loss n m := by
    have := div_pos hH (denom_pos n m)
    unfold loss; linarith
  unfold memFactor factor
  have := Real.sqrt_lt_sqrt (sub_nonneg.mpr (loss_le n m (by omega)))
    (sub_lt_sub_left (div_lt_div_of_pos_right hl hn0) 1)
  linarith

/-- With one lag the factor is `2 - 1/n`. -/
theorem memFactor_one (n : ℕ) (hn : 0 < n) : memFactor n 1 = 2 - 1 / n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : ∀ r, 0 < r → count n 1 r = 1 := by
    intro r hr
    rw [count, Nat.div_eq_of_lt (by omega)]
  have hH : recip n 1 = n - 1 := by
    unfold recip
    rw [sum_congr rfl (fun r hr => by rw [hL r (mem_Icc.mp hr).1])]
    simp [Nat.cast_sub hn]
  have : 1 - loss n 1 / n = (1 - 1 / (n : ℝ)) ^ 2 := by
    unfold loss
    rw [hH, hL n hn]
    field_simp
    push_cast
    ring
  rw [memFactor, this, Real.sqrt_sq (sub_nonneg.mpr (div_le_one_of_le₀ hn1 (by linarith)))]
  ring

/-- For two terms the factor is `1 + √(m / (2m + 2))`. -/
theorem memFactor_two (m : ℕ) (hm : 0 < m) :
    memFactor 2 m = 1 + Real.sqrt ((m : ℝ) / (2 * m + 2)) := by
  have hc : count 2 m 1 + count 2 m 2 = m + 1 := by unfold count; omega
  have hc' : (count 2 m 1 : ℝ) + count 2 m 2 = m + 1 := by exact_mod_cast hc
  have hH : recip 2 m = 1 / count 2 m 1 := by simp [recip]
  have p := count_pos 2 m 1
  have q := count_pos 2 m 2
  have : 1 - loss 2 m / ((2 : ℕ) : ℝ) = (m : ℝ) / (2 * m + 2) := by
    have e : loss 2 m = 1 + 1 / ((m : ℝ) + 1) := by
      rw [loss, hH, ← hc']
      field_simp
    rw [e]
    push_cast
    field_simp
    ring
  rw [memFactor, this]

/-- **Sharpness by finite filters.** No constant below `factor n` works, even for finitely
supported causal filters of a given orthogonal innovation sequence. -/
theorem filter_sharp (Z : ℤ → E) (s : ℝ) (hs : 0 < s)
    (hZ : ∀ i j, ⟪Z i, Z j⟫_ℝ = if i = j then s else 0) (n : ℕ) (hn : 0 < n)
    (c : ℝ) (hc : c < factor n) :
    ∃ (m : ℕ) (a : ℕ → ℝ),
      c * (‖∑ t ∈ range n, forecast a m Z t‖ ^ 2 + n * s) <
        ‖∑ t ∈ range n, (forecast a m Z t + Z t)‖ ^ 2 := by
  rcases Nat.lt_or_ge 1 n with h | h
  · obtain ⟨m, hm, hcm⟩ := exists_memory n hn c hc
    refine ⟨m, optFilter n m, ?_⟩
    rw [memory_attained Z s hZ n m h hm]
    have : 0 < (n : ℝ) * s := by positivity
    exact mul_lt_mul_of_pos_right hcm (by positivity)
  · obtain rfl : n = 1 := by omega
    refine ⟨0, 0, ?_⟩
    have h1 : ‖Z 0‖ ^ 2 = s := by
      rw [← real_inner_self_eq_norm_sq, hZ, ite_eq_left rfl]
    simp [forecast, h1, factor] at hc ⊢
    nlinarith

end FiniteMemory

/-! ### A concrete space with infinitely many orthonormal innovations -/

/-- Finitely supported real sequences indexed by the integers, with the Euclidean form. -/
def Seq : Type := ℤ →₀ ℝ

namespace Seq

noncomputable instance : AddCommGroup Seq := inferInstanceAs (AddCommGroup (ℤ →₀ ℝ))
noncomputable instance : Module ℝ Seq := inferInstanceAs (Module ℝ (ℤ →₀ ℝ))

/-- The Euclidean form on finitely supported sequences. -/
noncomputable def form (f g : ℤ →₀ ℝ) : ℝ := f.sum fun i x => x * g i

theorem form_eq (f g : ℤ →₀ ℝ) (K : Finset ℤ) (hK : f.support ⊆ K) :
    form f g = ∑ i ∈ K, f i * g i :=
  Finsupp.sum_of_support_subset f hK _ (fun _ _ => zero_mul _)

theorem form_comm (f g : ℤ →₀ ℝ) : form g f = form f g := by
  classical
  rw [form_eq g f (f.support ∪ g.support) subset_union_right,
    form_eq f g (f.support ∪ g.support) subset_union_left]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem form_add (f g h : ℤ →₀ ℝ) : form (f + g) h = form f h + form g h := by
  classical
  rw [form_eq _ h (f.support ∪ g.support) Finsupp.support_add,
    form_eq f h (f.support ∪ g.support) subset_union_left,
    form_eq g h (f.support ∪ g.support) subset_union_right, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [add_apply]; ring

theorem form_smul (f g : ℤ →₀ ℝ) (r : ℝ) : form (r • f) g = r * form f g := by
  rw [form_eq _ g _ Finsupp.support_smul, form_eq f g _ Subset.rfl, mul_sum]
  exact sum_congr rfl fun i _ => by rw [smul_apply, smul_eq_mul]; ring

theorem form_nonneg (f : ℤ →₀ ℝ) : 0 ≤ form f f := by
  rw [form_eq f f _ Subset.rfl]
  exact sum_nonneg fun i _ => mul_self_nonneg _

theorem form_definite (f : ℤ →₀ ℝ) (h : form f f = 0) : f = 0 := by
  rw [form_eq f f _ Subset.rfl, sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _] at h
  refine Finsupp.ext fun i => ?_
  by_cases hi : i ∈ f.support
  · exact mul_self_eq_zero.mp (h i hi)
  · exact Finsupp.notMem_support_iff.mp hi

@[instance_reducible]
noncomputable def core : InnerProductSpace.Core ℝ Seq where
  inner f g := form f g
  conj_inner_symm f g := form_comm f g
  re_inner_nonneg f := form_nonneg f
  add_left f g h := form_add f g h
  smul_left f g r := form_smul f g r
  definite f hf := form_definite f hf

noncomputable instance : NormedAddCommGroup Seq := core.toNormedAddCommGroup
noncomputable instance : InnerProductSpace ℝ Seq := InnerProductSpace.ofCore core.toCore

/-- The unit sequence at `t`. -/
noncomputable def unit (t : ℤ) : Seq := Finsupp.single t (1 : ℝ)

theorem inner_unit (i j : ℤ) : ⟪unit i, unit j⟫_ℝ = if i = j then 1 else 0 := by
  show form (Finsupp.single i 1) (Finsupp.single j 1) = _
  rw [form, Finsupp.sum_single_index (zero_mul _), one_mul, Finsupp.single_apply]

end Seq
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

variable (π P)

/-- Square-integrable functions of the path as vectors of a Euclidean space. -/
noncomputable def vec (N : ℕ) (X : (Fin (N + 1) → S) → ℝ) :
    EuclideanSpace ℝ (Fin (N + 1) → S) :=
  WithLp.toLp 2 fun ω => Real.sqrt (pathWeight π P N ω) * X ω

variable {π P}

theorem inner_vec (hP : IsStochastic P) (hπ : IsStationary π P) (N : ℕ)
    (X Y : (Fin (N + 1) → S) → ℝ) :
    ⟪vec π P N X, vec π P N Y⟫_ℝ = pathE π P N fun ω => X ω * Y ω := by
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun ω _ => ?_
  have h := Real.mul_self_sqrt (pathWeight_nonneg π P hP hπ N ω)
  show (Real.sqrt (pathWeight π P N ω) * Y ω) * (Real.sqrt (pathWeight π P N ω) * X ω) = _
  linear_combination (X ω * Y ω) * h

omit [Fintype S] in
theorem vec_sum {ι : Type*} (K : Finset ι) (N : ℕ) (F : ι → (Fin (N + 1) → S) → ℝ) :
    ∑ i ∈ K, vec π P N (F i) = vec π P N fun ω => ∑ i ∈ K, F i ω := by
  ext ω
  simp [vec, mul_sum]

/-- Forecast at time `i + 1` and innovation at time `i + 1`, as vectors. -/
noncomputable def forecastVec (π : S → ℝ) (P : S → S → ℝ) (f : S → ℝ) (N i : ℕ) :
    EuclideanSpace ℝ (Fin (N + 1) → S) := vec π P N fun ω => forecastOp P f (ev ω i)

noncomputable def innovationVec (π : S → ℝ) (P : S → S → ℝ) (f : S → ℝ) (N i : ℕ) :
    EuclideanSpace ℝ (Fin (N + 1) → S) :=
  vec π P N fun ω => f (ev ω (i + 1)) - forecastOp P f (ev ω i)

/-- Common second moment of the innovations. -/
def innovationVar (π : S → ℝ) (P : S → S → ℝ) (f : S → ℝ) : ℝ :=
  corr π P f f 0 - corr π P (forecastOp P f) (forecastOp P f) 0

/-- Forecast-innovation covariance at lag `d`. -/
def lagCov (π : S → ℝ) (P : S → S → ℝ) (f : S → ℝ) (d : ℤ) : ℝ :=
  if d ≤ 0 then 0 else corr π P f (forecastOp P f) (d.toNat - 1) -
    corr π P (forecastOp P f) (forecastOp P f) d.toNat

theorem corr_shift (φ ψ : S → ℝ) (d : ℕ) :
    corr π P φ (forecastOp P ψ) d = corr π P φ ψ (d + 1) := by
  unfold corr; simp only [Function.iterate_succ_apply]

theorem innovation_cov (hP : IsStochastic P) (hπ : IsStationary π P) (f : S → ℝ) (N : ℕ)
    (i j : ℕ) (hi : i < N) (hj : j < N) :
    ⟪innovationVec π P f N i, innovationVec π P f N j⟫_ℝ =
      if i = j then innovationVar π P f else 0 := by
  have key : ∀ i j : ℕ, i ≤ j → j < N →
      ⟪innovationVec π P f N i, innovationVec π P f N j⟫_ℝ =
        if i = j then innovationVar π P f else 0 := by
    intro i j hij hj
    rw [innovationVec, innovationVec, inner_vec hP hπ]
    have e : (fun ω : Fin (N + 1) → S => (f (ev ω (i + 1)) - forecastOp P f (ev ω i)) *
        (f (ev ω (j + 1)) - forecastOp P f (ev ω j))) =
        fun ω => ((f (ev ω (i + 1)) * f (ev ω (j + 1))) -
          (forecastOp P f (ev ω i) * f (ev ω (j + 1)))) -
          (f (ev ω (i + 1)) * forecastOp P f (ev ω j) -
            forecastOp P f (ev ω i) * forecastOp P f (ev ω j)) := by
      funext ω; ring
    rw [e, pathE_sub, pathE_sub, pathE_sub,
      two_point_nat hP hπ N f f (i + 1) (j + 1) (by omega) (by omega),
      two_point_nat hP hπ N (forecastOp P f) f i (j + 1) (by omega) (by omega),
      two_point_nat hP hπ N (forecastOp P f) (forecastOp P f) i j (by omega) (by omega)]
    have e1 : j + 1 - (i + 1) = j - i := by omega
    have e2 : j + 1 - i = j - i + 1 := by omega
    rw [e1, e2, corr_shift (forecastOp P f) f]
    rcases hij.eq_or_lt with rfl | hlt
    · rw [ite_eq_left rfl]
      have sw : (fun ω : Fin (N + 1) → S => f (ev ω (i + 1)) * forecastOp P f (ev ω i)) =
          fun ω => forecastOp P f (ev ω i) * f (ev ω (i + 1)) := by funext ω; ring
      rw [sw, two_point_nat hP hπ N (forecastOp P f) f i (i + 1) (by omega) (by omega),
        Nat.add_sub_cancel_left, Nat.sub_self, innovationVar, corr_shift (forecastOp P f) f]
      ring
    · rw [ite_eq_right (by omega), two_point_nat hP hπ N f (forecastOp P f) (i + 1) j
        (by omega) (by omega), corr_shift]
      have e3 : j - (i + 1) + 1 = j - i := by omega
      rw [e3]; ring
  rcases le_total i j with h | h
  · exact key i j h hj
  · rw [real_inner_comm, key j i h hi]
    exact if_congr eq_comm rfl rfl

theorem forecast_cov (hP : IsStochastic P) (hπ : IsStationary π P) (f : S → ℝ) (N : ℕ)
    (i j : ℕ) (hi : i < N) (hj : j < N) :
    ⟪forecastVec π P f N i, innovationVec π P f N j⟫_ℝ = lagCov π P f (i - j) := by
  rw [forecastVec, innovationVec, inner_vec hP hπ]
  have e : (fun ω : Fin (N + 1) → S => forecastOp P f (ev ω i) *
      (f (ev ω (j + 1)) - forecastOp P f (ev ω j))) =
      fun ω => forecastOp P f (ev ω i) * f (ev ω (j + 1)) -
        forecastOp P f (ev ω i) * forecastOp P f (ev ω j) := by funext ω; ring
  rw [e, pathE_sub, lagCov]
  rcases le_or_gt i j with h | h
  · rw [ite_eq_left (by omega), two_point_nat hP hπ N _ _ i (j + 1) (by omega) (by omega),
      two_point_nat hP hπ N _ _ i j h (by omega), corr_shift]
    have : j + 1 - i = j - i + 1 := by omega
    rw [this, sub_self]
  · have s1 : (fun ω : Fin (N + 1) → S => forecastOp P f (ev ω i) * f (ev ω (j + 1))) =
        fun ω => f (ev ω (j + 1)) * forecastOp P f (ev ω i) := by funext ω; ring
    have s2 : (fun ω : Fin (N + 1) → S => forecastOp P f (ev ω i) * forecastOp P f (ev ω j)) =
        fun ω => forecastOp P f (ev ω j) * forecastOp P f (ev ω i) := by funext ω; ring
    rw [ite_eq_right (by omega), s1, s2, two_point_nat hP hπ N _ _ (j + 1) i (by omega) (by omega),
      two_point_nat hP hπ N _ _ j i (by omega) (by omega)]
    have a : ((i : ℤ) - j).toNat = i - j := by omega
    rw [a]
    congr 2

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

/-- The two window sums as vectors. -/
theorem window_vectors (hP : IsStochastic P) (hπ : IsStationary π P) (f : S → ℝ) (T n : ℕ) :
    ‖∑ i ∈ range n, forecastVec π P f (T + n) (T + i) +
        ∑ i ∈ range n, innovationVec π P f (T + n) (T + i)‖ ^ 2 = lagSum π P f n ∧
    ‖∑ i ∈ range n, forecastVec π P f (T + n) (T + i)‖ ^ 2 = lagSum π P (forecastOp P f) n := by
  constructor
  · rw [← sum_add_distrib]
    have : ∀ i ∈ range n, forecastVec π P f (T + n) (T + i) + innovationVec π P f (T + n) (T + i) =
        vec π P (T + n) fun ω => f (ev ω (T + 1 + i)) := by
      intro i _
      ext ω
      have : T + 1 + i = T + i + 1 := by ring
      simp only [forecastVec, innovationVec, vec, PiLp.add_apply, this]
      ring
    rw [sum_congr rfl this, vec_sum, ← real_inner_self_eq_norm_sq, inner_vec hP hπ,
      ← pathE_window_sq hP hπ f (T + n) (T + 1) n (by omega)]
    simp only [sq]
  · simp only [forecastVec]
    rw [vec_sum, ← real_inner_self_eq_norm_sq, inner_vec hP hπ,
      ← pathE_window_sq hP hπ (forecastOp P f) (T + n) T n (by omega)]
    simp only [sq]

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

theorem innovationVar_nonneg (hP : IsStochastic P) (hπ : IsStationary π P) (f : S → ℝ) :
    0 ≤ innovationVar π P f := by
  have := innovation_cov hP hπ f 1 0 0 one_pos one_pos
  rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at this
  rw [← this]; positivity

/-- Second-moment form of the bound. -/
theorem lagSum_bound (hP : IsStochastic P) (hπ : IsStationary π P) (f : S → ℝ) (n : ℕ) :
    lagSum π P f n ≤ factor n * (lagSum π P (forecastOp P f) n + n * innovationVar π P f) := by
  cases n with
  | zero => simp [lagSum]
  | succ k =>
    obtain ⟨w1, w2⟩ := window_vectors hP hπ f 0 (k + 1)
    rw [← w1, ← w2]
    exact horizon_bound _ _ _ (lagCov π P f) k 0
      (fun i hi j hj => innovation_cov hP hπ f _ i j hi hj)
      (fun i hi j hj => forecast_cov hP hπ f _ i j hi hj)
      (fun d hd => ite_eq_left hd)

theorem lagSum_strict (hP : IsStochastic P) (hπ : IsStationary π P) (f : S → ℝ) (n : ℕ)
    (hn : 1 < n) (hD : 0 < lagSum π P (forecastOp P f) n + n * innovationVar π P f) :
    lagSum π P f n < factor n * (lagSum π P (forecastOp P f) n + n * innovationVar π P f) := by
  refine lt_of_le_of_ne (lagSum_bound hP hπ f n) fun he => ?_
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rcases (innovationVar_nonneg hP hπ f).eq_or_lt with hs0 | hs0
  · obtain ⟨w1, w2⟩ := window_vectors hP hπ f 0 (k + 1)
    have hz := (horizon_projection (forecastVec π P f (0 + (k + 1)))
      (innovationVec π P f (0 + (k + 1))) (innovationVar π P f) (lagCov π P f) k 0
      (fun i hi j hj => innovation_cov hP hπ f _ i j hi hj)
      (fun i hi j hj => forecast_cov hP hπ f _ i j hi hj)
      (fun d hd => ite_eq_left hd)).2.2
    rw [← hs0, mul_zero] at hz
    have hz' := pow_eq_zero_iff two_ne_zero |>.mp hz
    have hsame : lagSum π P f (k + 1) = lagSum π P (forecastOp P f) (k + 1) := by
      rw [← w1, ← w2, norm_add_sq_real, real_inner_comm, inner_eq_zero_of_norm_eq_zero hz', hz]
      ring
    rw [hsame, ← hs0] at he
    rw [← hs0] at hD
    have hf : 0 < Real.sqrt (1 - 1 / ((k + 1 : ℕ) : ℝ)) := by
      apply Real.sqrt_pos.mpr
      rw [sub_pos, div_lt_one (by positivity)]
      exact_mod_cast hn
    unfold factor at he
    nlinarith [mul_pos hf hD]
  · set v := corr π P (forecastOp P f) (forecastOp P f) 0 with hv
    obtain ⟨Q, hQ⟩ := exists_nat_gt (v / innovationVar π P f)
    rw [div_lt_iff₀ hs0] at hQ
    obtain ⟨w1, w2⟩ := window_vectors hP hπ f (Q * (k + 1)) (k + 1)
    rw [← w1, ← w2] at he
    have := horizon_equality _ _ _ (lagCov π P f) k (Q * (k + 1)) (by omega) Q rfl
      (fun i hi j hj => innovation_cov hP hπ f _ i j hi hj)
      (fun i hi j hj => forecast_cov hP hπ f _ i j hi hj)
      (fun d hd => ite_eq_left hd) he
    have e : ‖forecastVec π P f (Q * (k + 1) + (k + 1)) (Q * (k + 1) + k)‖ ^ 2 = v := by
      rw [← real_inner_self_eq_norm_sq, forecastVec, inner_vec hP hπ,
        two_point_nat hP hπ _ _ _ _ _ le_rfl (by omega), Nat.sub_self]
    have := this.trans (le_of_eq e)
    linarith

/-- The forecast made from the state at time `d` is uncorrelated with the innovation at time
`1`, for every `d > m`: innovations more than `m` steps back do not enter the forecast. -/
def HasMemory (π : S → ℝ) (P : S → S → ℝ) (f : S → ℝ) (m : ℕ) : Prop :=
  ∀ d, m < d → pathE π P d (fun ω =>
    forecastOp P f (ω (Fin.last d)) * (f (ω 1) - forecastOp P f (ω 0))) = 0

theorem memory_lagCov (hP : IsStochastic P) (hπ : IsStationary π P) (f : S → ℝ) (d : ℕ)
    (hd : 0 < d) : pathE π P d (fun ω =>
      forecastOp P f (ω (Fin.last d)) * (f (ω 1) - forecastOp P f (ω 0))) = lagCov π P f d := by
  have e0 : ∀ ω : Fin (d + 1) → S, ω 0 = ev ω 0 := fun ω => by
    unfold ev; congr 1
  have e1 : ∀ ω : Fin (d + 1) → S, ω 1 = ev ω 1 := fun ω => by
    unfold ev; congr 1; apply Fin.ext
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    show 1 = min 1 d
    omega
  have e2 : ∀ ω : Fin (d + 1) → S, ω (Fin.last d) = ev ω d := fun ω => by
    unfold ev; congr 1; apply Fin.ext; simp
  have e : (fun ω : Fin (d + 1) → S =>
      forecastOp P f (ω (Fin.last d)) * (f (ω 1) - forecastOp P f (ω 0))) =
      fun ω => f (ev ω 1) * forecastOp P f (ev ω d) -
        forecastOp P f (ev ω 0) * forecastOp P f (ev ω d) := by
    funext ω; rw [e0 ω, e1 ω, e2 ω]; ring
  rw [e, pathE_sub, two_point_nat hP hπ d _ _ 1 d hd le_rfl,
    two_point_nat hP hπ d _ _ 0 d (Nat.zero_le _) le_rfl, lagCov, ite_eq_right (by omega)]
  simp

theorem hasMemory_centered (hP : IsStochastic P) (hπ : IsStationary π P) (f : S → ℝ) (m : ℕ)
    (h : HasMemory π P f m) (c : ℝ) : HasMemory π P (fun s => f s - c) m := by
  intro d hd
  have hd0 : 0 < d := by omega
  have key : pathE π P d (fun ω => f (ω 1) - forecastOp P f (ω 0)) = 0 := by
    have e : (fun ω : Fin (d + 1) → S => f (ω 1) - forecastOp P f (ω 0)) =
        fun ω => f (ev ω 1) - forecastOp P f (ev ω 0) := by
      funext ω
      unfold ev
      congr 3
      · apply Fin.ext
        rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
        show 1 = min 1 d
        omega
    rw [e, pathE_sub, pathE_point hP hπ d f 1 hd0,
      pathE_point hP hπ d (forecastOp P f) 0 (Nat.zero_le _)]
    have := mean_forecast hπ f
    unfold mean at this
    rw [this, sub_self]
  have split : (fun ω : Fin (d + 1) → S => forecastOp P (fun s => f s - c) (ω (Fin.last d)) *
      ((f (ω 1) - c) - forecastOp P (fun s => f s - c) (ω 0))) =
      fun ω => forecastOp P f (ω (Fin.last d)) * (f (ω 1) - forecastOp P f (ω 0)) -
        c * (f (ω 1) - forecastOp P f (ω 0)) := by
    funext ω
    rw [forecast_centered hP, forecast_centered hP]
    ring
  have pull : pathE π P d (fun ω => c * (f (ω 1) - forecastOp P f (ω 0))) =
      c * pathE π P d (fun ω => f (ω 1) - forecastOp P f (ω 0)) := by
    unfold pathE; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  show pathE π P d (fun ω : Fin (d + 1) → S => forecastOp P (fun s => f s - c) (ω (Fin.last d)) *
      ((f (ω 1) - c) - forecastOp P (fun s => f s - c) (ω 0))) = 0
  rw [split, pathE_sub, pull, key, h d hd]
  ring

theorem lagSum_memory (hP : IsStochastic P) (hπ : IsStationary π P) (f : S → ℝ) (n m : ℕ)
    (hm : 0 < m) (h : HasMemory π P f m) :
    lagSum π P f n ≤
      memFactor n m * (lagSum π P (forecastOp P f) n + n * innovationVar π P f) := by
  cases n with
  | zero => simp [lagSum]
  | succ k =>
    obtain ⟨w1, w2⟩ := window_vectors hP hπ f m (k + 1)
    rw [← w1, ← w2]
    refine memory_horizon_bound _ _ _ (lagCov π P f) k m m hm le_rfl
      (fun i hi j hj => innovation_cov hP hπ f _ i j hi hj)
      (fun i hi j hj => forecast_cov hP hπ f _ i j hi hj)
      (fun d hd => ite_eq_left hd) (fun d hd => ?_)
    obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ d)
    have he : m < e := by omega
    rw [← memory_lagCov hP hπ f e (by omega)]
    exact h e he

/-- **Markov chains, upper bound.** -/
theorem markov_bound (hP : IsStochastic P) (hπ : IsStationary π P) (f : S → ℝ) (n : ℕ) :
    varOriginal π P f n ≤ factor n * varCopy π P f n := by
  rw [varOriginal_eq hP hπ, varCopy_eq hP hπ]
  exact lagSum_bound hP hπ _ n

/-- **Markov chains, strictness.** For `n > 1` the bound is never attained unless both
variances vanish. -/
theorem markov_strict (hP : IsStochastic P) (hπ : IsStationary π P) (f : S → ℝ) (n : ℕ)
    (hn : 1 < n) (hD : 0 < varCopy π P f n) :
    varOriginal π P f n < factor n * varCopy π P f n := by
  rw [varCopy_eq hP hπ] at hD
  rw [varOriginal_eq hP hπ, varCopy_eq hP hπ]
  exact lagSum_strict hP hπ _ n hn hD

/-- **Markov chains with finite forecast memory, upper bound.** -/
theorem markov_memory_bound (hP : IsStochastic P) (hπ : IsStationary π P) (f : S → ℝ) (n m : ℕ)
    (hm : 0 < m) (h : HasMemory π P f m) :
    varOriginal π P f n ≤ memFactor n m * varCopy π P f n := by
  rw [varOriginal_eq hP hπ, varCopy_eq hP hπ]
  exact lagSum_memory hP hπ _ n m hm (hasMemory_centered hP hπ f m h _)

end ChainTheorems
/-! ### The sliding-sign chain -/

section SignChain

/-- States remember the last `m + 1` signs, newest first. -/
abbrev Signs (m : ℕ) : Type := Fin (m + 1) → Bool

/-- The numerical value of a sign. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

/-- Insert the new sign `c` and forget the oldest one. -/
def shift {m : ℕ} (c : Bool) (s : Signs m) : Signs m :=
  Fin.cons (α := fun _ => Bool) c (fun i : Fin m => s i.castSucc)

/-- Each new sign is fair. -/
noncomputable def signP (m : ℕ) : Signs m → Signs m → ℝ :=
  fun s t => ∑ c : Bool, if t = shift c s then 1 / 2 else 0

/-- The uniform law. -/
noncomputable def signπ (m : ℕ) : Signs m → ℝ := fun _ => 1 / 2 ^ (m + 1)

/-- Linear observable of the remembered signs. -/
def obs (m : ℕ) (b : ℕ → ℝ) (s : Signs m) : ℝ := ∑ i : Fin (m + 1), b i * sg (s i)

theorem signP_stochastic (m : ℕ) : IsStochastic (signP m) := by
  constructor
  · intro s t
    exact sum_nonneg fun c _ => by split_ifs <;> norm_num
  · intro s
    unfold signP
    rw [sum_comm]
    simp

theorem forecastOp_sign (m : ℕ) (ψ : Signs m → ℝ) (s : Signs m) :
    forecastOp (signP m) ψ s = 1 / 2 * ∑ c : Bool, ψ (shift c s) := by
  unfold forecastOp signP
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm, mul_sum]
  simp

theorem sum_forecastOp_sign (m : ℕ) (ψ : Signs m → ℝ) :
    ∑ s, forecastOp (signP m) ψ s = ∑ t, ψ t := by
  simp only [forecastOp_sign]
  rw [← mul_sum, ← (Fin.snocEquiv (fun _ : Fin (m + 1) => Bool)).sum_comp,
    Fintype.sum_prod_type]
  have : ∀ (x : Bool) (s : Fin m → Bool) (c : Bool),
      shift c (Fin.snocEquiv (fun _ : Fin (m + 1) => Bool) (x, s)) =
        (Fin.cons c s : Fin (m + 1) → Bool) := by
    intro x s c
    unfold shift
    congr 1
    funext i
    show (Fin.snoc (α := fun _ => Bool) s x : Fin (m + 1) → Bool) i.castSucc = s i
    rw [Fin.snoc_castSucc]
  simp only [this]
  rw [sum_const, card_univ, Fintype.card_bool, sum_cons, sum_comm]
  ring

theorem signπ_stationary (m : ℕ) : IsStationary (signπ m) (signP m) := by
  refine ⟨fun s => by unfold signπ; positivity, ?_, fun t => ?_⟩
  · simp [signπ]
  · have := sum_forecastOp_sign m fun u => if u = t then 1 else 0
    simp only [forecastOp, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at this
    simp only [signπ, ← mul_sum, this, mul_one]

theorem flip_sum (m : ℕ) (i : Fin (m + 1)) (F : Signs m → ℝ)
    (h : ∀ s, F (Function.update s i (!s i)) = - F s) : ∑ s, F s = 0 := by
  have inv : Function.Involutive fun s : Signs m => Function.update s i (!s i) := by
    intro s; simp
  let e : Equiv.Perm (Signs m) := Function.Involutive.toPerm _ inv
  have := Equiv.sum_comp e F
  have h2 : ∀ s, F (e s) = - F s := h
  simp only [h2, sum_neg_distrib] at this
  linarith

theorem sg_not (b : Bool) : sg (!b) = - sg b := by cases b <;> simp [sg]

theorem sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]

theorem sign_orthogonal (m : ℕ) (i j : Fin (m + 1)) :
    ∑ s : Signs m, sg (s i) * sg (s j) = if i = j then 2 ^ (m + 1) else 0 := by
  split_ifs with h
  · subst h
    simp [sg_sq]
  · refine flip_sum m i _ fun s => ?_
    rw [Function.update_self, Function.update_of_ne (Ne.symm h), sg_not]
    ring

theorem mean_obs (m : ℕ) (b : ℕ → ℝ) : mean (signπ m) (obs m b) = 0 := by
  unfold mean obs signπ
  rw [← mul_sum, sum_comm, sum_eq_zero, mul_zero]
  intro i _
  refine flip_sum m i _ fun s => ?_
  rw [Function.update_self, sg_not]
  ring

theorem forecastOp_obs (m : ℕ) (b : ℕ → ℝ) (hb : b (m + 1) = 0) :
    forecastOp (signP m) (obs m b) = obs m fun i => b (i + 1) := by
  funext s
  rw [forecastOp_sign, Fintype.sum_bool]
  unfold obs
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [shift, Fin.cons_zero, Fin.cons_succ, Fin.val_succ, Fin.val_castSucc, Fin.val_last,
    hb, zero_mul, add_zero]
  simp only [sg]
  norm_num
  ring

theorem iterate_obs (m : ℕ) (b : ℕ → ℝ) (hb : ∀ i, m < i → b i = 0) (d : ℕ) :
    (forecastOp (signP m))^[d] (obs m b) = obs m fun i => b (i + d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih, forecastOp_obs m (fun i => b (i + d)) (hb _ (by omega))]
    congr 1
    funext i
    congr 1; ring

theorem corr_obs (m : ℕ) (b : ℕ → ℝ) (hb : ∀ i, m < i → b i = 0) (d : ℕ) :
    corr (signπ m) (signP m) (obs m b) (obs m b) d = ∑ i ∈ range (m + 1), b i * b (i + d) := by
  unfold corr
  rw [iterate_obs m b hb]
  unfold signπ obs
  rw [← mul_sum]
  have : ∀ s : Signs m, (∑ i : Fin (m + 1), b i * sg (s i)) *
      (∑ j : Fin (m + 1), b (j + d) * sg (s j)) =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), b i * b (j + d) * (sg (s i) * sg (s j)) := by
    intro s
    rw [sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [sum_congr rfl fun s _ => this s, sum_comm,
    sum_range fun i => b i * b (i + d), mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, sign_orthogonal, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  field_simp

/-- The moving average with coefficients `b 0, …, b m` in the sequence space. -/
noncomputable def comb (m : ℕ) (b : ℕ → ℝ) (t : ℤ) : Seq :=
  ∑ i ∈ range (m + 1), b i • Seq.unit (t - i)

theorem inner_comb_lag (m : ℕ) (b : ℕ → ℝ) (hb : ∀ i, m < i → b i = 0) (t : ℤ) (d : ℕ) :
    ⟪comb m b t, comb m b (t + d)⟫_ℝ = ∑ i ∈ range (m + 1), b i * b (i + d) := by
  unfold comb
  rw [sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  have : ∀ j ∈ range (m + 1), ⟪b i • Seq.unit (t - i), b j • Seq.unit (t + d - j)⟫_ℝ =
      if i + d = j then b i * b j else 0 := by
    intro j _
    rw [real_inner_smul_left, real_inner_smul_right, Seq.inner_unit]
    by_cases h : i + d = j
    · rw [ite_eq_left h, ite_eq_left (by omega)]; ring
    · rw [ite_eq_right h, ite_eq_right (by omega)]; ring
  rw [sum_congr rfl this, sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [hb (i + d) (by rw [mem_range] at h; omega), mul_zero]

theorem lagSum_obs (m : ℕ) (b : ℕ → ℝ) (hb : ∀ i, m < i → b i = 0) (n : ℕ) (τ : ℤ) :
    lagSum (signπ m) (signP m) (obs m b) n = ‖∑ t ∈ range n, comb m b (t + τ)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner, lagSum]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [corr_obs m b hb]
  rcases le_total i j with h | h
  · rw [← inner_comb_lag m b hb (i + τ)]
    congr 2
    push_cast [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]
    ring
  · rw [← inner_comb_lag m b hb (j + τ), real_inner_comm]
    congr 2
    push_cast [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]
    ring

/-- Coefficients of the observation: the new sign plus the filtered old signs. -/
noncomputable def ext (a : ℕ → ℝ) (m i : ℕ) : ℝ :=
  if i = 0 then 1 else if i ≤ m then a i else 0

theorem ext_zero_beyond (a : ℕ → ℝ) (m : ℕ) : ∀ i, m < i → ext a m i = 0 := by
  intro i hi
  rw [ext, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem comb_ext (a : ℕ → ℝ) (m : ℕ) (t : ℤ) :
    comb m (ext a m) t = forecast a m Seq.unit t + Seq.unit t := by
  unfold comb forecast
  rw [sum_range_succ']
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [ext, ite_eq_right (by omega), ite_eq_left (by omega)]
    push_cast; rfl
  · simp [ext]

theorem comb_ext_shift (a : ℕ → ℝ) (m : ℕ) (t : ℤ) :
    comb m (fun i => ext a m (i + 1)) t = forecast a m Seq.unit (t + 1) := by
  unfold comb forecast
  rw [sum_range_succ]
  dsimp only
  rw [ext_zero_beyond a m (m + 1) (by omega), zero_smul, add_zero]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [ext, ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 2
  ring

theorem innovationVar_obs (a : ℕ → ℝ) (m : ℕ) :
    innovationVar (signπ m) (signP m) (obs m (ext a m)) = 1 := by
  have h0 := ext_zero_beyond a m
  rw [innovationVar, forecastOp_obs m _ (h0 _ (by omega)), corr_obs m _ h0,
    corr_obs m _ fun i hi => h0 _ (by omega)]
  simp only [add_zero]
  rw [sum_range_succ', sum_range_succ, h0 (m + 1) (by omega)]
  simp [ext]

/-- The two variances of the sliding-sign chain are those of the filter model. -/
theorem sign_variances (a : ℕ → ℝ) (m n : ℕ) :
    varOriginal (signπ m) (signP m) (obs m (ext a m)) n =
      ‖∑ t ∈ range n, (forecast a m Seq.unit t + Seq.unit t)‖ ^ 2 ∧
    varCopy (signπ m) (signP m) (obs m (ext a m)) n =
      ‖∑ t ∈ range n, forecast a m Seq.unit t‖ ^ 2 + n * 1 := by
  have h0 := ext_zero_beyond a m
  have hP := signP_stochastic m
  have hπ := signπ_stationary m
  rw [varOriginal_eq hP hπ, varCopy_eq hP hπ, mean_obs]
  simp only [sub_zero]
  change lagSum (signπ m) (signP m) (obs m (ext a m)) n = _ ∧
    lagSum (signπ m) (signP m) (forecastOp (signP m) (obs m (ext a m))) n +
      n * innovationVar (signπ m) (signP m) (obs m (ext a m)) = _
  rw [innovationVar_obs, forecastOp_obs m _ (h0 _ (by omega)), lagSum_obs m _ h0 n 0,
    lagSum_obs m _ (fun i hi => h0 _ (by omega)) n (-1)]
  constructor
  · simp only [comb_ext, add_zero]
  · simp only [comb_ext_shift, neg_add_cancel_right]

theorem sign_hasMemory (a : ℕ → ℝ) (m : ℕ) :
    HasMemory (signπ m) (signP m) (obs m (ext a m)) m := by
  intro d hd
  have h0 := ext_zero_beyond a m
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rw [memory_lagCov (signP_stochastic m) (signπ_stationary m) _ _ (by omega), lagCov,
    ite_eq_right (by omega)]
  have h1 : ((e + 1 : ℕ) : ℤ).toNat = e + 1 := by omega
  rw [h1, Nat.add_sub_cancel, corr_shift, corr_obs m _ h0, forecastOp_obs m _ (h0 _ (by omega)),
    corr_obs m _ fun i hi => h0 _ (by omega)]
  rw [sum_eq_zero fun i _ => by rw [h0 (i + (e + 1)) (by omega), mul_zero],
    sum_eq_zero fun i _ => by rw [h0 (i + (e + 1) + 1) (by omega), mul_zero], sub_zero]

theorem sign_reach (m : ℕ) : ∀ d ≤ m + 1, ∀ s t : Signs m,
    (∀ i j : Fin (m + 1), (i : ℕ) + d = j → t j = s i) → 0 < (Matrix.of (signP m) ^ d) s t := by
  have nn : ∀ d (s t : Signs m), 0 ≤ (Matrix.of (signP m) ^ d) s t := by
    intro d
    induction d with
    | zero => intro s t; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ d ih =>
      intro s t
      rw [pow_succ, Matrix.mul_apply]
      exact sum_nonneg fun u _ => mul_nonneg (ih s u) ((signP_stochastic m).1 u t)
  intro d
  induction d with
  | zero =>
    intro _ s t h
    have : s = t := funext fun i => (h i i (by simp)).symm
    rw [this, pow_zero, Matrix.one_apply_eq]
    exact one_pos
  | succ d ih =>
    intro hd s t h
    -- the predecessor remembers the shifted target and one more old sign
    set u : Signs m := fun i => if hi : (i : ℕ) < m then t ⟨i + 1, by omega⟩
      else s ⟨m - d, by omega⟩ with hu
    have h1 : 0 < (Matrix.of (signP m) ^ d) s u := by
      refine ih (by omega) s u fun i j hij => ?_
      rw [hu]
      dsimp only
      split_ifs with hj
      · exact h i ⟨j + 1, by omega⟩ (by simp only; omega)
      · congr 1; apply Fin.ext; simp only; omega
    have h2 : 0 < signP m u t := by
      have ht : t = shift (t 0) u := by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · rfl
        · rw [shift, Fin.cons_succ, hu]
          dsimp only
          rw [dite_eq_left (by simp)]
          congr 1
      unfold signP
      refine sum_pos' (fun c _ => by split_ifs <;> norm_num) ⟨t 0, mem_univ _, ?_⟩
      rw [ite_eq_left ht]
      norm_num
    rw [pow_succ, Matrix.mul_apply]
    exact sum_pos' (fun v _ => mul_nonneg (nn d s v) ((signP_stochastic m).1 v t))
      ⟨u, mem_univ _, mul_pos h1 h2⟩

theorem sign_primitive (m : ℕ) (s t : Signs m) : 0 < (Matrix.of (signP m) ^ (m + 1)) s t :=
  sign_reach m (m + 1) le_rfl s t fun i j hij => by omega

end SignChain

/-! ## Headline statements -/

/-- A stationary finite Markov chain with a real observable. The last field says that some
power of the transition matrix is entrywise positive, that is, the chain is irreducible and
aperiodic. -/
structure ErgodicChain where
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
  primitive : ∃ N, 0 < N ∧ ∀ s t, 0 < (Matrix.of step ^ N) s t

namespace ErgodicChain

attribute [instance] fintype decEq

/-- Variance of the original `n`-term sum. -/
def original (C : ErgodicChain) (n : ℕ) : ℝ := varOriginal C.law C.step C.observable n

/-- Variance of the tangent-copy sum. -/
def copy (C : ErgodicChain) (n : ℕ) : ℝ := varCopy C.law C.step C.observable n

/-- The sliding-sign chain observed through a filter. -/
noncomputable def signs (a : ℕ → ℝ) (m : ℕ) : ErgodicChain where
  State := Signs m
  law := signπ m
  step := signP m
  observable := obs m (ext a m)
  stochastic := signP_stochastic m
  stationary := signπ_stationary m
  primitive := ⟨m + 1, Nat.succ_pos m, sign_primitive m⟩

end ErgodicChain

/-- All ratios of original to tangent-copy variance over ergodic finite chains. -/
def ratios (n : ℕ) : Set ℝ :=
  {r | ∃ C : ErgodicChain, 0 < C.copy n ∧ r = C.original n / C.copy n}

/-- The same ratios over chains whose forecasts have linear memory at most `m`. -/
def memoryRatios (n m : ℕ) : Set ℝ :=
  {r | ∃ C : ErgodicChain, HasMemory C.law C.step C.observable m ∧
    0 < C.copy n ∧ r = C.original n / C.copy n}

/-- **Theorem 1.** Over stationary irreducible aperiodic finite Markov chains the supremum of
`Var (original sum) / Var (tangent-copy sum)` is exactly `1 + √(1 - 1/n)`. -/
theorem sharp_factor (n : ℕ) (hn : 0 < n) : IsLUB (ratios n) (factor n) := by
  constructor
  · rintro r ⟨C, hC, rfl⟩
    rw [div_le_iff₀ hC]
    exact markov_bound C.stochastic C.stationary C.observable n
  · intro c hc
    by_contra hlt
    obtain ⟨m, a, ha⟩ := filter_sharp Seq.unit 1 one_pos Seq.inner_unit n hn c (not_le.mp hlt)
    obtain ⟨h1, h2⟩ := sign_variances a m n
    rw [← h1, ← h2] at ha
    have hpos : 0 < (ErgodicChain.signs a m).copy n := by
      show 0 < varCopy (signπ m) (signP m) (obs m (ext a m)) n
      rw [h2]
      have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    have := hc ⟨ErgodicChain.signs a m, hpos, rfl⟩
    rw [div_le_iff₀ hpos] at this
    exact absurd this (not_le.mpr ha)

/-- **Theorem 2.** For `n > 1` the supremum is not attained. -/
theorem factor_not_attained (n : ℕ) (hn : 1 < n) : factor n ∉ ratios n := by
  rintro ⟨C, hC, h⟩
  have := markov_strict C.stochastic C.stationary C.observable n hn hC
  rw [eq_div_iff hC.ne'] at h
  exact absurd h this.ne'

/-- With no linear memory at all the two variances agree. -/
theorem markov_memory_zero {S : Type*} [Fintype S] {π : S → ℝ} {P : S → S → ℝ}
    (hP : IsStochastic P) (hπ : IsStationary π P) (f : S → ℝ) (n : ℕ)
    (h : HasMemory π P f 0) : varOriginal π P f n = varCopy π P f n := by
  rw [varOriginal_eq hP hπ, varCopy_eq hP hπ]
  have hc := hasMemory_centered hP hπ f 0 h (mean π f)
  set g : S → ℝ := fun s => f s - mean π f
  cases n with
  | zero => simp [lagSum]
  | succ k =>
    obtain ⟨w1, w2⟩ := window_vectors hP hπ g 0 (k + 1)
    have hz := (horizon_projection (forecastVec π P g (0 + (k + 1)))
      (innovationVec π P g (0 + (k + 1))) (innovationVar π P g) (lagCov π P g) k 0
      (fun i hi j hj => innovation_cov hP hπ g _ i j hi hj)
      (fun i hi j hj => forecast_cov hP hπ g _ i j hi hj)
      (fun d hd => ite_eq_left hd)).2.2
    have cross : ⟪∑ i ∈ range (k + 1), forecastVec π P g (0 + (k + 1)) (0 + i),
        ∑ i ∈ range (k + 1), innovationVec π P g (0 + (k + 1)) (0 + i)⟫_ℝ = 0 := by
      rw [sum_inner]
      refine sum_eq_zero fun i hi => ?_
      rw [inner_sum]
      refine sum_eq_zero fun j hj => ?_
      rw [mem_range] at hi hj
      rw [forecast_cov hP hπ g _ _ _ (by omega) (by omega)]
      rcases le_or_gt i j with hij | hij
      · exact ite_eq_left (by omega)
      · obtain ⟨d, rfl⟩ : ∃ d, i = j + d := ⟨i - j, by omega⟩
        have e : ((0 + (j + d) : ℕ) : ℤ) - ((0 + j : ℕ) : ℤ) = (d : ℤ) := by push_cast; ring
        rw [e, ← memory_lagCov hP hπ g d (by omega)]
        exact hc d (by omega)
    rw [← w1, ← w2, norm_add_sq_real, cross, hz]
    ring

/-- When the memory is a multiple `q n` of the length the factor is
`1 + √((1 - 1/n) m / (m + 1))` with `m = q n`. -/
theorem memFactor_mul (n q : ℕ) (hn : 0 < n) (hq : 0 < q) :
    memFactor n (q * n) = 1 + Real.sqrt ((1 - 1 / (n : ℝ)) * ((q * n) / (q * n + 1))) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hL : ∀ r, 0 < r → r < n → count n (q * n) r = q + 1 := by
    intro r h0 h1
    have : n + q * n - 1 - r = (n - 1 - r) + n * q := by rw [Nat.mul_comm q n]; omega
    rw [count, this, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt (by omega)]
    ring
  have hLn : count n (q * n) n = q := by
    obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have : n + (p + 1) * n - 1 - n = (n - 1) + n * p := by
      have : (p + 1) * n = n * p + n := by ring
      omega
    rw [count, this, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt (by omega)]
    ring
  have hH : recip n (q * n) = (n - 1) / (q + 1) := by
    unfold recip
    have : ∀ r ∈ Icc 1 (n - 1), 1 / (count n (q * n) r : ℝ) = 1 / ((q : ℝ) + 1) := by
      intro r hr
      rw [mem_Icc] at hr
      rw [hL r (by omega) (by omega)]
      push_cast; rfl
    rw [sum_congr rfl this, sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel,
      Nat.cast_sub hn]
    push_cast; ring
  have : 1 - loss n (q * n) / n = (1 - 1 / (n : ℝ)) * ((q * n) / (q * n + 1)) := by
    unfold loss
    rw [hH, hLn]
    have h1 : (0 : ℝ) < q * n + 1 := by positivity
    have h2 : 1 + (q : ℝ) * ((n - 1) / (q + 1)) = (q * n + 1) / (q + 1) := by
      field_simp; ring
    rw [h2]
    field_simp
    ring
  rw [memFactor, this]

/-- Closed form for every memory `m ≥ 1`, with `p = ⌈m / n⌉`. -/
theorem memFactor_closed (n m p : ℕ) (hn : 0 < n) (hm : 0 < m) (hp : p = (m + n - 1) / n) :
    memFactor n m = 1 + Real.sqrt (1 - (1 + ((p : ℝ) * (2 * n - 1) - m) /
      (p * (2 * p * n - m + 1))) / n) := by
  -- write `m = (p - 1) n + s` with `1 ≤ s ≤ n`
  obtain ⟨u, k, hk, hmk⟩ : ∃ u k, k < n ∧ m = n * u + k + 1 :=
    ⟨(m - 1) / n, (m - 1) % n, Nat.mod_lt _ hn, by have := Nat.div_add_mod (m - 1) n; omega⟩
  have hpu : p = u + 1 := by
    have : m + n - 1 = k + n * (u + 1) := by rw [Nat.mul_add, hmk]; omega
    rw [hp, this, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hk, Nat.zero_add]
  obtain ⟨l, rfl⟩ : ∃ l, n = k + l + 1 := ⟨n - k - 1, by omega⟩
  have low : ∀ r, 1 ≤ r → r ≤ k → count (k + l + 1) m r = p + 1 := by
    intro r h1 h2
    have : k + l + 1 + m - 1 - r = (k - r) + (k + l + 1) * (u + 1) := by
      rw [Nat.mul_add, hmk]; omega
    rw [count, this, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt (by omega), hpu]
    ring
  have high : ∀ r, k < r → r ≤ k + l + 1 → count (k + l + 1) m r = p := by
    intro r h1 h2
    have : k + l + 1 + m - 1 - r = (k + l + 1 + k - r) + (k + l + 1) * u := by
      rw [hmk]; omega
    rw [count, this, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt (by omega), hpu]
    ring
  have hH : recip (k + l + 1) m = k / ((p : ℝ) + 1) + l / p := by
    rw [recip_eq, sum_range_add]
    have a : ∀ ρ ∈ range k, 1 / (count (k + l + 1) m (ρ + 1) : ℝ) = 1 / ((p : ℝ) + 1) := by
      intro ρ hρ
      rw [mem_range] at hρ
      rw [low _ (by omega) (by omega)]; push_cast; rfl
    have b : ∀ ρ ∈ range l, 1 / (count (k + l + 1) m (k + ρ + 1) : ℝ) = 1 / (p : ℝ) := by
      intro ρ hρ
      rw [mem_range] at hρ
      rw [high _ (by omega) (by omega)]
    rw [sum_congr rfl a, sum_congr rfl b]
    simp [div_eq_mul_inv]
  have hp0 : (0 : ℝ) < p := by rw [hpu]; positivity
  have hmR : (m : ℝ) = (k + l + 1) * (p - 1) + k + 1 := by
    rw [hmk, hpu]; push_cast; ring
  have hloss : loss (k + l + 1) m = 1 + ((p : ℝ) * (2 * ((k + l + 1 : ℕ) : ℝ) - 1) - m) /
      (p * (2 * p * ((k + l + 1 : ℕ) : ℝ) - m + 1)) := by
    unfold loss
    rw [hH, high _ (by omega) le_rfl, hmR]
    push_cast
    have e1 : 1 + (p : ℝ) * (k / ((p : ℝ) + 1) + l / p) =
        (p * k + (p + 1) * (l + 1)) / (p + 1) := by field_simp; ring
    have e2 : 2 * (p : ℝ) * (k + l + 1) - ((k + l + 1) * (p - 1) + k + 1) + 1 =
        p * k + (p + 1) * (l + 1) := by ring
    have e3 : (0 : ℝ) < p * k + (p + 1) * (l + 1) := by positivity
    rw [e1, e2]
    field_simp
    ring
  rw [memFactor, hloss]

/-- The sliding-sign chain has `2 ^ (m + 1)` states. -/
theorem signs_card (m : ℕ) : Fintype.card (Signs m) = 2 ^ (m + 1) := by simp

/-- The explicit chain of Theorem 3: signs observed through the filter `optFilter n m`. -/
theorem signs_attain (n m : ℕ) (hn : 1 < n) (hm : 0 < m) :
    HasMemory (signπ m) (signP m) (obs m (ext (optFilter n m) m)) m ∧
    0 < varCopy (signπ m) (signP m) (obs m (ext (optFilter n m) m)) n ∧
    varOriginal (signπ m) (signP m) (obs m (ext (optFilter n m) m)) n =
      memFactor n m * varCopy (signπ m) (signP m) (obs m (ext (optFilter n m) m)) n := by
  obtain ⟨h1, h2⟩ := sign_variances (optFilter n m) m n
  refine ⟨sign_hasMemory _ m, ?_, ?_⟩
  · rw [h2]
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  · rw [h1, h2]
    exact memory_attained Seq.unit 1 Seq.inner_unit n m hn hm

/-- **Theorem 3.** With forecast memory `m ≥ 1` the best factor for `n > 1` is
`memFactor n m`, and it is attained. -/
theorem memory_factor (n m : ℕ) (hn : 1 < n) (hm : 0 < m) :
    IsGreatest (memoryRatios n m) (memFactor n m) := by
  constructor
  · obtain ⟨h1, h2, h3⟩ := signs_attain n m hn hm
    exact ⟨ErgodicChain.signs (optFilter n m) m, h1, h2, ((div_eq_iff h2.ne').mpr h3).symm⟩
  · rintro r ⟨C, hmem, hC, rfl⟩
    rw [div_le_iff₀ hC]
    exact markov_memory_bound C.stochastic C.stationary C.observable n m hm hmem

end OAMD.Tangent
