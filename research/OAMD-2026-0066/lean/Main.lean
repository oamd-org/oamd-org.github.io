import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Choose

/-!
# The lower circular von Neumann–Jordan constant of complex `ℓ_1^n`

Source of the constant: H. Li, Y. Zhao, Y. Li, arXiv:2611.29266v1. Their bounds for `ℓ_1^n` are (7.5a) and (7.5b).

* `lower_l1`, `lower_l1_eq`: for every `n ≥ 1` the smallest circular quotient of complex `ℓ_1^n` is
  `V n = (π + n sin(π/n)) / (π n² sin²(π/(2n)))`, attained by `(1,…,1)` and the `n`-th roots of unity.
* `V_two`, `V_three_lt`, `V_succ_le`: the value at `n = 2`, a strict drop at `n = 3`, and monotonicity.

Idea: each coordinate is replaced by one wave `w |sin(u - θ)|`; between two neighbouring zeros the sum of the
waves is a single cosine wave, and Cauchy–Schwarz over these arcs together with the concavity of `F` finishes.
-/

open Real MeasureTheory
namespace OAMD.CircularL1

/-! ## The arc function `F` -/

/-- `F d = 4 (1 - cos d)/(d + sin d)` -/
noncomputable def F (d : ℝ) : ℝ := 4 * (1 - cos d) / (d + sin d)

lemma sin_le' {x : ℝ} (h0 : 0 ≤ x) : sin x ≤ x := by
  have hm : MonotoneOn (fun y : ℝ => y - sin y) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (by fun_prop) (by fun_prop) ?_
    intro y _
    have : HasDerivAt (fun y : ℝ => y - sin y) (1 - cos y) y := (hasDerivAt_id y).sub (hasDerivAt_sin y)
    rw [this.deriv]; linarith [cos_le_one y]
  have := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h0) h0
  simp at this; linarith

lemma one_sub_le_cos {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π) : 1 - x^2/2 ≤ cos x := by
  have a := sin_le' (x := x/2) (by linarith)
  have b := sin_nonneg_of_nonneg_of_le_pi (x := x/2) (by linarith) (by linarith)
  have c := cos_two_mul (x/2); rw [show 2*(x/2) = x by ring] at c
  have := sin_sq_add_cos_sq (x/2)
  nlinarith

lemma mul_cos_le_sin {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π) : x * cos x ≤ sin x := by
  have hm : MonotoneOn (fun y : ℝ => sin y - y * cos y) (Set.Icc 0 π) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by fun_prop) (by fun_prop) ?_
    intro y hy
    rw [interior_Icc] at hy
    have : HasDerivAt (fun y : ℝ => sin y - y * cos y) (cos y - (1 * cos y + y * (-sin y))) y :=
      (hasDerivAt_sin y).sub ((hasDerivAt_id y).mul (hasDerivAt_cos y))
    rw [this.deriv]
    have := mul_nonneg hy.1.le (sin_nonneg_of_nonneg_of_le_pi hy.1.le hy.2.le)
    linarith
  have := hm ⟨le_rfl, pi_pos.le⟩ ⟨h0, h1⟩ h0
  simp at this; linarith

lemma cross {x y : ℝ} (h0 : 0 ≤ x) (hxy : x ≤ y) (h1 : y ≤ π) : x * sin y ≤ y * sin x := by
  have hm : MonotoneOn (fun z : ℝ => z * sin x - x * sin z) (Set.Icc x π) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by fun_prop) (by fun_prop) ?_
    intro z hz
    rw [interior_Icc] at hz
    have : HasDerivAt (fun z : ℝ => z * sin x - x * sin z) (1 * sin x - x * cos z) z :=
      ((hasDerivAt_id z).mul_const _).sub ((hasDerivAt_sin z).const_mul _)
    rw [this.deriv]
    have a := mul_cos_le_sin h0 (hxy.trans h1)
    have b := mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi h0 hz.2.le hz.1.le) h0
    linarith
  have := hm ⟨le_rfl, hxy.trans h1⟩ ⟨hxy, h1⟩ hxy
  simp only at this; linarith

lemma den_pos {d : ℝ} (h0 : 0 < d) (h1 : d ≤ π) : 0 < d + sin d := by
  have := sin_nonneg_of_nonneg_of_le_pi h0.le h1; linarith

lemma F_zero : F 0 = 0 := by simp [F]

lemma F_nonneg {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ π) : 0 ≤ F d := by
  have := sin_nonneg_of_nonneg_of_le_pi h0 h1
  have := cos_le_one d
  unfold F; apply div_nonneg <;> linarith

lemma F_deriv {d : ℝ} (h0 : 0 < d) (h1 : d ≤ π) :
    HasDerivAt F (4 * (d * sin d) / (d + sin d)^2) d := by
  have hp := (den_pos h0 h1).ne'
  refine ((((hasDerivAt_cos d).const_sub 1).const_mul 4).div
    ((hasDerivAt_id d).add (hasDerivAt_sin d)) hp).congr_deriv ?_
  simp only [Pi.add_apply, id_eq]
  rw [div_left_inj₀ (pow_ne_zero 2 hp)]
  have := sin_sq_add_cos_sq d
  linear_combination (4:ℝ) * this

lemma F_cont : ContinuousOn F (Set.Icc 0 π) := by
  intro d hd
  rcases eq_or_lt_of_le hd.1 with h | h
  · subst h
    have hb : ∀ d ∈ Set.Icc 0 π, F d ≤ 2 * d := by
      intro d hd
      rcases eq_or_lt_of_le hd.1 with h | h
      · subst h; simp [F_zero]
      · unfold F
        rw [div_le_iff₀ (den_pos h hd.2)]
        have a := one_sub_le_cos h.le hd.2
        have b := mul_nonneg h.le (sin_nonneg_of_nonneg_of_le_pi h.le hd.2)
        nlinarith
    unfold ContinuousWithinAt
    rw [F_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => 0) (h := fun d => 2 * d)
      tendsto_const_nhds ?_ ?_ ?_
    · have : Continuous fun d : ℝ => 2 * d := by fun_prop
      have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Icc 0 π))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with d hd using F_nonneg hd.1 hd.2
    · filter_upwards [self_mem_nhdsWithin] with d hd using hb d hd
  · exact (F_deriv h hd.2).continuousAt.continuousWithinAt

lemma F_concave : ConcaveOn ℝ (Set.Icc 0 π) F := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _) F_cont ?_ ?_
  · rw [interior_Icc]
    exact fun d hd => (F_deriv hd.1 hd.2.le).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [(F_deriv hx.1 hx.2.le).deriv, (F_deriv hy.1 hy.2.le).deriv,
      div_le_div_iff₀ (by have := den_pos hy.1 hy.2.le; positivity)
        (by have := den_pos hx.1 hx.2.le; positivity)]
    have c := cross hx.1.le hxy hy.2.le
    have sx := sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le
    have sy := sin_nonneg_of_nonneg_of_le_pi hy.1.le hy.2.le
    have lx : sin x ≤ x := sin_le' hx.1.le
    have ly : sin y ≤ y := sin_le' hy.1.le
    -- difference is 4 (y sin x - x sin y)(x y - sin x sin y)
    have k : sin x * sin y ≤ x * y := mul_le_mul lx ly sy hx.1.le
    have := mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 k)
    nlinarith

lemma F_sum {n : ℕ} (hn : 0 < n) {d : ℕ → ℝ} (h0 : ∀ k, 0 ≤ d k) (hs : ∑ k ∈ Finset.range n, d k = π) :
    ∑ k ∈ Finset.range n, F (d k) ≤ n * F (π / n) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have h := F_concave.le_map_sum (t := Finset.range n) (w := fun _ => (1:ℝ)/n) (p := d)
    (fun _ _ => by positivity) (by simp [n0.ne'])
    (fun i hi => ⟨h0 i, by
      rw [← hs]; exact Finset.single_le_sum (f := d) (fun j _ => h0 j) hi⟩)
  simp only [smul_eq_mul, ← Finset.mul_sum, hs] at h
  rw [show 1/(n:ℝ) * π = π / n by ring] at h
  have := mul_le_mul_of_nonneg_left h n0.le
  rwa [← mul_assoc, mul_one_div_cancel n0.ne', one_mul] at this

/-! ## One arc -/
lemma arc_int (P R m a b : ℝ) : ∫ u in a..b, (P * cos (u - m) + R * sin (u - m))
    = (P * sin (b - m) - R * cos (b - m)) - (P * sin (a - m) - R * cos (a - m)) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => P * sin (u - m) - R * cos (u - m)) ?_
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
  intro u _
  have h1 : HasDerivAt (fun u : ℝ => u - m) 1 u := (hasDerivAt_id u).sub_const m
  exact ((h1.sin.const_mul P).sub (h1.cos.const_mul R)).congr_deriv (by ring)

lemma arc_int_sq (P R m a b : ℝ) : ∫ u in a..b, (P * cos (u - m) + R * sin (u - m))^2
    = (((P^2 + R^2) * (b - m) + (P^2 - R^2) * (sin (b - m) * cos (b - m)) + 2*P*R * sin (b - m)^2)/2)
      - (((P^2 + R^2) * (a - m) + (P^2 - R^2) * (sin (a - m) * cos (a - m)) + 2*P*R * sin (a - m)^2)/2) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u =>
    ((P^2 + R^2) * (u - m) + (P^2 - R^2) * (sin (u - m) * cos (u - m)) + 2*P*R * sin (u - m)^2)/2) ?_
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
  intro u _
  have h1 : HasDerivAt (fun u : ℝ => u - m) 1 u := (hasDerivAt_id u).sub_const m
  refine (((h1.const_mul (P^2+R^2)).add ((h1.sin.mul h1.cos).const_mul (P^2-R^2))).add
    ((h1.sin.pow 2).const_mul (2*P*R))).div_const 2 |>.congr_deriv ?_
  have := sin_sq_add_cos_sq (u - m)
  push_cast
  linear_combination (-(P^2+R^2)/2) * this

lemma arc_bound {α β a b : ℝ} (hab : a ≤ b) (hpi : b - a ≤ π) :
    (∫ u in a..b, (α * cos u + β * sin u))^2
      ≤ F (b - a) * ∫ u in a..b, (α * cos u + β * sin u)^2 := by
  set m := (a + b)/2 with hm
  set P := α * cos m + β * sin m with hP
  set R := β * cos m - α * sin m with hR
  have e : ∀ u, α * cos u + β * sin u = P * cos (u - m) + R * sin (u - m) := by
    intro u
    rw [cos_sub, sin_sub, hP, hR]
    have := sin_sq_add_cos_sq m
    linear_combination (-(α * cos u + β * sin u)) * this
  simp only [e]
  rw [arc_int, arc_int_sq]
  set d := b - a with hd
  have h1 : b - m = d/2 := by rw [hm, hd]; ring
  have h2 : a - m = -(d/2) := by rw [hm, hd]; ring
  rw [h1, h2, sin_neg, cos_neg]
  rcases eq_or_lt_of_le (sub_nonneg.2 hab) with h | h
  · rw [← hd] at h; rw [← h]; simp [F_zero]
  · rw [← hd] at h
    have hp := den_pos h hpi
    have s2 : sin d = 2 * sin (d/2) * cos (d/2) := by rw [← sin_two_mul]; congr 1; ring
    have c2 : 1 - cos d = 2 * sin (d/2)^2 := by
      have := cos_two_mul (d/2); rw [show 2*(d/2) = d by ring] at this
      have := sin_sq_add_cos_sq (d/2); linarith
    have sd : sin d ≤ d := sin_le' h.le
    unfold F
    rw [div_mul_eq_mul_div, le_div_iff₀ hp, c2]
    have k : 0 ≤ sin (d/2)^2 * (R^2 * (d - sin d)) := by
      have := sub_nonneg.2 sd; positivity
    have : 4 * (2 * sin (d/2)^2) * (((P^2 + R^2) * (d/2) + (P^2 - R^2) * (sin (d/2) * cos (d/2)) + 2*P*R * sin (d/2)^2)/2
      - (((P^2 + R^2) * (-(d/2)) + (P^2 - R^2) * (-sin (d/2) * cos (d/2)) + 2*P*R * (-sin (d/2))^2)/2))
      = 4 * sin (d/2)^2 * (P^2 * (d + sin d) + R^2 * (d - sin d)) := by rw [s2]; ring
    rw [this]
    nlinarith

lemma arc_of_eq {f : ℝ → ℝ} {α β a b : ℝ} (hab : a ≤ b) (hpi : b - a ≤ π)
    (e : ∀ u ∈ Set.uIcc a b, f u = α * cos u + β * sin u) :
    (∫ u in a..b, f u)^2 ≤ F (b - a) * ∫ u in a..b, (f u)^2 := by
  have e2 : ∫ u in a..b, (f u)^2 = ∫ u in a..b, (α * cos u + β * sin u)^2 :=
    intervalIntegral.integral_congr (fun u hu => by
      show (f u)^2 = _
      rw [e u hu])
  have e1 : ∫ u in a..b, f u = ∫ u in a..b, (α * cos u + β * sin u) :=
    intervalIntegral.integral_congr e
  rw [e1, e2]
  exact arc_bound hab hpi

/-! ## Sorting the nodes -/
lemma nodes {n : ℕ} (p : Fin n → ℝ) (h0 : ∀ j, 0 ≤ p j) (h1 : ∀ j, p j < π) (j0 : Fin n)
    (hj0 : p j0 = 0) : ∃ S : ℕ → ℝ, S 0 = 0 ∧ S n = π ∧ (∀ k, S k ≤ S (k+1)) ∧
      ∀ k j, p j ≤ S k ∨ S (k+1) ≤ p j := by
  classical
  set A : Finset ℝ := Finset.univ.image p with hA
  set m := A.card with hm
  have hmn : m ≤ n := by simpa using (Finset.card_image_le (s := Finset.univ) (f := p))
  have mem : ∀ j, p j ∈ A := fun j => Finset.mem_image_of_mem p (Finset.mem_univ j)
  have m0 : 0 < m := Finset.card_pos.2 ⟨_, mem j0⟩
  let e := A.orderEmbOfFin hm.symm
  have ex : ∀ j, ∃ i : Fin m, e i = p j := by
    intro j
    have : p j ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact mem j
    exact this
  have eA : ∀ i, ∃ j, p j = e i := by
    intro i
    have := Finset.orderEmbOfFin_mem A hm.symm i
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 this
    exact ⟨j, hj⟩
  have e0 : ∀ i, 0 ≤ e i := fun i => by obtain ⟨j, hj⟩ := eA i; rw [← hj]; exact h0 j
  have e1 : ∀ i, e i < π := fun i => by obtain ⟨j, hj⟩ := eA i; rw [← hj]; exact h1 j
  refine ⟨fun k => if h : k < m then e ⟨k, h⟩ else π, ?_, ?_, ?_, ?_⟩
  · simp only [m0, dite_eq_left]
    obtain ⟨i, hi⟩ := ex j0
    have : e ⟨0, m0⟩ ≤ e i := e.monotone (Fin.mk_le_of_le_val (Nat.zero_le _))
    rw [hi, hj0] at this
    exact le_antisymm this (e0 _)
  · simp [Nat.not_lt.2 hmn]
  · intro k
    by_cases h2 : k + 1 < m
    · have h3 : k < m := by omega
      simp only [h2, h3, dite_eq_left]
      exact e.monotone (by simp [Fin.le_def])
    · simp only [h2, dite_eq_right, not_false_eq_true]
      split_ifs with h3
      · exact (e1 _).le
      · exact le_rfl
  · intro k j
    obtain ⟨i, hi⟩ := ex j
    rw [← hi]
    by_cases h2 : i.val ≤ k
    · left
      beta_reduce
      split_ifs with h3
      · exact e.monotone (by simpa [Fin.le_def] using h2)
      · exact (e1 _).le
    · right
      have h3 : k + 1 < m := by have := i.isLt; omega
      simp only [h3, dite_eq_left]
      exact e.monotone (by simp [Fin.le_def]; omega)

/-! ## The smallest `L²` norm of a sum of `n` waves -/
lemma absSin_periodic : Function.Periodic (fun u => |sin u|) π := by
  intro u; simp [sin_add_pi]

lemma int_absSin (c : ℝ) : ∫ u in (0:ℝ)..π, |sin (u - c)| = 2 := by
  have h := intervalIntegral.integral_comp_sub_right (a := 0) (b := π) (fun u => |sin u|) c
  rw [h]
  have h2 := absSin_periodic.intervalIntegral_add_eq (0 - c) 0
  rw [show 0 - c + π = π - c by ring, zero_add] at h2
  rw [h2]
  have h3 : ∫ u in (0:ℝ)..π, |sin u| = ∫ u in (0:ℝ)..π, sin u := by
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    rw [Set.uIcc_of_le pi_pos.le] at hu
    exact abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2)
  rw [h3, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => -cos u)
    (fun u _ => (hasDerivAt_cos u).neg.congr_deriv (by ring)) (continuous_sin.intervalIntegrable _ _)]
  simp; norm_num

/-- the sum of waves -/
noncomputable def H {n : ℕ} (w p : Fin n → ℝ) (u : ℝ) : ℝ := ∑ j, w j * |sin (u - p j)|

lemma H_cont {n : ℕ} (w p : Fin n → ℝ) : Continuous (H w p) := by unfold H; fun_prop

lemma H_int {n : ℕ} (w p : Fin n → ℝ) : ∫ u in (0:ℝ)..π, H w p u = 2 * ∑ j, w j := by
  unfold H
  rw [intervalIntegral.integral_finsetSum
    (fun j _ => (by fun_prop : Continuous fun u => w j * |sin (u - p j)|).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul, int_absSin]
  rw [← Finset.sum_mul]; ring

lemma H_low0 {n : ℕ} (w p : Fin n → ℝ) (h0 : ∀ j, 0 ≤ p j) (h1 : ∀ j, p j < π)
    (j0 : Fin n) (hj0 : p j0 = 0) :
    4 * (∑ j, w j)^2 ≤ n * F (π / n) * ∫ u in (0:ℝ)..π, (H w p u)^2 := by
  have hn : 0 < n := Fin.pos j0
  obtain ⟨S, S0, Sn, Sm, Sp⟩ := nodes p h0 h1 j0 hj0
  have cH := H_cont w p
  have mono : Monotone S := monotone_nat_of_le_succ Sm
  have S0' : ∀ k, 0 ≤ S k := fun k => S0 ▸ mono (Nat.zero_le k)
  have Sle : ∀ k < n, S (k+1) ≤ π := fun k hk => Sn ▸ mono hk
  have i1 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := H w p) (a := S) (n := n)
    (fun k _ => cH.intervalIntegrable _ _)
  have i2 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := fun u => (H w p u)^2)
    (a := S) (n := n) (fun k _ => (cH.pow 2).intervalIntegrable _ _)
  rw [S0, Sn] at i1 i2
  have arc : ∀ k ∈ Finset.range n, (∫ u in S k..S (k+1), H w p u)^2
      ≤ F (S (k+1) - S k) * ∫ u in S k..S (k+1), (H w p u)^2 := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    let ε : Fin n → ℝ := fun j => if p j ≤ S k then 1 else -1
    have e : ∀ u ∈ Set.uIcc (S k) (S (k+1)), H w p u
        = (-∑ j, w j * ε j * sin (p j)) * cos u + (∑ j, w j * ε j * cos (p j)) * sin u := by
      intro u hu
      rw [Set.uIcc_of_le (Sm k)] at hu
      unfold H
      rw [neg_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have key : |sin (u - p j)| = ε j * sin (u - p j) := by
        by_cases hj : p j ≤ S k
        · simp only [ε, hj, ite_true, one_mul]
          exact abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith [hu.1])
            (by linarith [hu.2, Sle k hk', h0 j]))
        · have hj' := (Sp k j).resolve_left hj
          simp only [ε, hj, ite_false, neg_one_mul]
          refine abs_of_nonpos ?_
          have := sin_nonneg_of_nonneg_of_le_pi (x := p j - u) (by linarith [hu.2])
            (by linarith [hu.1, S0' k, h1 j])
          rw [← neg_sub, sin_neg]; linarith
      rw [key, sin_sub]; ring
    exact arc_of_eq (Sm k) (by linarith [Sle k hk', S0' k]) e
  have d0 : ∀ k, 0 ≤ S (k+1) - S k := fun k => sub_nonneg.2 (Sm k)
  have ds : ∑ k ∈ Finset.range n, (S (k+1) - S k) = π := by rw [Finset.sum_range_sub, S0, Sn, sub_zero]
  have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range n)
    (r := fun k => ∫ u in S k..S (k+1), H w p u) (f := fun k => F (S (k+1) - S k))
    (g := fun k => ∫ u in S k..S (k+1), (H w p u)^2)
    (fun k hk => F_nonneg (d0 k) (by linarith [Sle k (Finset.mem_range.1 hk), S0' k]))
    (fun k _ => intervalIntegral.integral_nonneg (Sm k) (fun u _ => sq_nonneg _)) arc
  rw [i1, i2, H_int] at cs
  have fs := F_sum hn d0 ds
  have I0 : 0 ≤ ∫ u in (0:ℝ)..π, (H w p u)^2 :=
    intervalIntegral.integral_nonneg pi_pos.le (fun u _ => sq_nonneg _)
  have h4 := mul_le_mul_of_nonneg_right fs I0
  calc 4 * (∑ j, w j)^2 = (2 * ∑ j, w j)^2 := by ring
    _ ≤ _ := cs.trans h4

lemma H_periodic {n : ℕ} (w p : Fin n → ℝ) : Function.Periodic (H w p) π := by
  intro u; unfold H
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [show u + π - p j = (u - p j) + π by ring, sin_add_pi, abs_neg]

lemma H_low {n : ℕ} (hn : 0 < n) (w p : Fin n → ℝ) :
    4 * (∑ j, w j)^2 ≤ n * F (π / n) * ∫ u in (0:ℝ)..π, (H w p u)^2 := by
  set j0 : Fin n := ⟨0, hn⟩
  set q : Fin n → ℝ := fun j => toIcoMod pi_pos 0 (p j - p j0) with hq
  have q0 : ∀ j, 0 ≤ q j := fun j => (toIcoMod_mem_Ico' pi_pos _).1
  have q1 : ∀ j, q j < π := fun j => (toIcoMod_mem_Ico' pi_pos _).2
  have qj : q j0 = 0 := by simp only [hq, sub_self]; exact toIcoMod_apply_left pi_pos 0
  have h := H_low0 w q q0 q1 j0 qj
  have e : ∀ u, H w q u = H w p (u + p j0) := by
    intro u; unfold H
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have h1 : q j = (p j - p j0) - toIcoDiv pi_pos 0 (p j - p j0) • π := rfl
    rw [h1]
    generalize toIcoDiv pi_pos 0 (p j - p j0) = z
    have h2 : |sin (u + p j0 - p j + (z:ℝ) * π)| = |sin (u + p j0 - p j)| :=
      absSin_periodic.int_mul z (u + p j0 - p j)
    rw [← h2, zsmul_eq_mul, show u - (p j - p j0 - (z:ℝ) * π) = u + p j0 - p j + (z:ℝ) * π by ring]
  have per2 : Function.Periodic (fun u => (H w p u)^2) π := fun u => by
    simp only [H_periodic w p u]
  have sh : ∫ u in (0:ℝ)..π, (H w q u)^2 = ∫ u in (0:ℝ)..π, (H w p u)^2 := by
    simp only [e]
    rw [intervalIntegral.integral_comp_add_right (fun u => (H w p u)^2)]
    have := per2.intervalIntegral_add_eq (p j0) 0
    simpa [add_comm] using this
  rwa [sh] at h

/-! ## From coordinates to pure waves -/

/-- a pure wave of weight `W` -/
def Pure (W : ℝ) (g : ℝ → ℝ) : Prop := ∃ θ : ℝ, ∀ t, g t = W * |sin (t/2 - θ)|

/-- a function that lies above a mixture of two pure waves, with the same mixture of squares -/
def Mixed (W : ℝ) (g : ℝ → ℝ) : Prop := Continuous g ∧ (∀ t, 0 ≤ g t) ∧
  ∃ (ρ : ℝ) (a b : ℝ → ℝ), 0 ≤ ρ ∧ ρ ≤ 1 ∧ Pure W a ∧ Pure W b ∧
    (∀ t, ρ * a t + (1-ρ) * b t ≤ g t) ∧ (∀ t, g t^2 = ρ * a t^2 + (1-ρ) * b t^2)

lemma Pure.cont {W : ℝ} {g : ℝ → ℝ} (h : Pure W g) : Continuous g := by
  obtain ⟨θ, h⟩ := h
  rw [show g = fun t => W * |sin (t/2 - θ)| from funext h]; fun_prop

lemma Pure.nonneg {W : ℝ} (hW : 0 ≤ W) {g : ℝ → ℝ} (h : Pure W g) (t : ℝ) : 0 ≤ g t := by
  obtain ⟨θ, h⟩ := h; rw [h]; positivity

lemma mix_low {n : ℕ} {K : ℝ} (W : Fin n → ℝ) (hW : ∀ j, 0 ≤ W j)
    (base : ∀ g : Fin n → ℝ → ℝ, (∀ j, Pure (W j) (g j)) → K ≤ ∫ t in (0:ℝ)..(2*π), (∑ j, g j t)^2)
    (S : Finset (Fin n)) : ∀ g : Fin n → ℝ → ℝ, (∀ j ∈ S, Mixed (W j) (g j)) →
      (∀ j ∉ S, Pure (W j) (g j)) → K ≤ ∫ t in (0:ℝ)..(2*π), (∑ j, g j t)^2 := by
  classical
  induction S using Finset.induction_on with
  | empty => intro g _ h; exact base g (fun j => h j (Finset.notMem_empty j))
  | insert i S hi ih =>
    intro g hm hp
    obtain ⟨cg, _, ρ, a, b, h0, h1, pa, pb, low, sq⟩ := hm i (Finset.mem_insert_self i S)
    have cont : ∀ j, Continuous (g j) := fun j => by
      by_cases hj : j ∈ insert i S
      · exact (hm j hj).1
      · exact (hp j hj).cont
    have nn : ∀ j t, 0 ≤ g j t := fun j t => by
      by_cases hj : j ∈ insert i S
      · exact (hm j hj).2.1 t
      · exact (hp j hj).nonneg (hW j) t
    have step : ∀ c : ℝ → ℝ, Pure (W i) c →
        K ≤ ∫ t in (0:ℝ)..(2*π), (∑ j, (Function.update g i c) j t)^2 := by
      intro c hc
      refine ih _ ?_ ?_
      · intro j hj
        have : j ≠ i := by rintro rfl; exact hi hj
        rw [Function.update_of_ne this]; exact hm j (Finset.mem_insert_of_mem hj)
      · intro j hj
        by_cases hji : j = i
        · subst hji; rw [Function.update_self]; exact hc
        · rw [Function.update_of_ne hji]
          exact hp j (by simp [hji, hj])
    set A : ℝ → ℝ := fun t => ∑ j ∈ Finset.univ.erase i, g j t with hA
    have A0 : ∀ t, 0 ≤ A t := fun t => Finset.sum_nonneg (fun j _ => nn j t)
    have cA : Continuous A := by rw [hA]; fun_prop
    have up : ∀ (c : ℝ → ℝ) t, ∑ j, (Function.update g i c) j t = A t + c t := by
      intro c t
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have self : ∀ t, ∑ j, g j t = A t + g i t := fun t =>
      (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
    have ka := step a pa
    have kb := step b pb
    simp only [up] at ka kb
    simp only [self]
    have ca := pa.cont
    have cb := pb.cont
    have mono := intervalIntegral.integral_mono_on (μ := volume) (by positivity : (0:ℝ) ≤ 2*π)
      (f := fun t => ρ * (A t + a t)^2 + (1-ρ) * (A t + b t)^2) (g := fun t => (A t + g i t)^2)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      (fun t _ => by
        have e := sq t
        have := mul_le_mul_of_nonneg_left (low t) (A0 t)
        nlinarith)
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at mono
    have l1 := mul_le_mul_of_nonneg_left ka h0
    have l2 := mul_le_mul_of_nonneg_left kb (sub_nonneg.2 h1)
    linarith

lemma coord (z w : ℂ) : ∃ c : ℝ, ∀ t : ℝ,
    ‖z + Complex.exp (t * Complex.I) * w‖^2 = ‖z‖^2 + ‖w‖^2 + 2*‖z‖*‖w‖*cos (t - c) := by
  refine ⟨-Complex.arg ((starRingEnd ℂ) z * w), fun t => ?_⟩
  have h1 : (z * (starRingEnd ℂ) (Complex.exp (t * Complex.I) * w)).re
      = ‖z‖*‖w‖*cos (t + Complex.arg ((starRingEnd ℂ) z * w)) := by
    have e : z * (starRingEnd ℂ) (Complex.exp (t * Complex.I) * w)
        = (starRingEnd ℂ) (Complex.exp (t * Complex.I) * ((starRingEnd ℂ) z * w)) := by
      simp only [map_mul, Complex.conj_conj]; ring
    rw [e, Complex.conj_re]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I ((starRingEnd ℂ) z * w)]
    rw [show Complex.exp (t * Complex.I) * (↑‖(starRingEnd ℂ) z * w‖ *
        Complex.exp (↑(Complex.arg ((starRingEnd ℂ) z * w)) * Complex.I))
        = ↑‖(starRingEnd ℂ) z * w‖ *
        Complex.exp (((t + Complex.arg ((starRingEnd ℂ) z * w) : ℝ) : ℂ) * Complex.I) by
      push_cast; rw [add_mul, Complex.exp_add]; ring]
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, norm_mul, Complex.norm_conj]
  have h2 : ‖Complex.exp (t * Complex.I) * w‖ = ‖w‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [Complex.sq_norm, Complex.normSq_add, ← Complex.sq_norm, ← Complex.sq_norm, h2, h1, sub_neg_eq_add]
  ring

lemma split_weight {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ ∀ c, a^2 + b^2 + 2*a*b*c
      = ρ * ((a^2+b^2)*(1+c)) + (1-ρ) * ((a^2+b^2)*(1+ -c)) := by
  rcases eq_or_lt_of_le (by positivity : 0 ≤ a^2+b^2) with h | h
  · have h1 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have h2 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    subst h1; subst h2; exact ⟨1, by norm_num, le_rfl, by intro c; ring⟩
  · refine ⟨(a+b)^2/(2*(a^2+b^2)), by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (a-b)]
    · intro c; field_simp; ring

/-- weight of a coordinate -/
noncomputable def wt (z w : ℂ) : ℝ := √2 * √(‖z‖^2 + ‖w‖^2)

lemma wt_nonneg (z w : ℂ) : 0 ≤ wt z w := by unfold wt; positivity

lemma coord_mixed (z w : ℂ) :
    Mixed (wt z w) (fun t : ℝ => ‖z + Complex.exp (t * Complex.I) * w‖) := by
  obtain ⟨c, hc⟩ := coord z w
  obtain ⟨ρ, h0, h1, h⟩ := split_weight (norm_nonneg z) (norm_nonneg w)
  have W2 : wt z w^2 = 2 * (‖z‖^2 + ‖w‖^2) := by
    unfold wt; rw [mul_pow, sq_sqrt (by norm_num), sq_sqrt (by positivity)]
  have d1 : ∀ t : ℝ, 2 * sin (t/2 - (c/2 - π/2))^2 = 1 + cos (t - c) := by
    intro t
    rw [show t/2 - (c/2 - π/2) = (t-c)/2 + π/2 by ring, sin_add_pi_div_two]
    have := cos_two_mul ((t-c)/2); rw [show 2*((t-c)/2) = t - c by ring] at this; linarith
  have d2 : ∀ t : ℝ, 2 * sin (t/2 - c/2)^2 = 1 + -cos (t - c) := by
    intro t
    rw [show t/2 - c/2 = (t-c)/2 by ring]
    have := cos_two_mul ((t-c)/2); rw [show 2*((t-c)/2) = t - c by ring] at this
    have := sin_sq_add_cos_sq ((t-c)/2); linarith
  set a : ℝ → ℝ := fun t => wt z w * |sin (t/2 - (c/2 - π/2))| with ha
  set b : ℝ → ℝ := fun t => wt z w * |sin (t/2 - c/2)| with hb
  have sq : ∀ t : ℝ, ‖z + Complex.exp (t * Complex.I) * w‖^2 = ρ * a t^2 + (1-ρ) * b t^2 := by
    intro t
    simp only [ha, hb]
    rw [hc, h, mul_pow, mul_pow, sq_abs, sq_abs, W2, ← d1, ← d2]; ring
  refine ⟨by fun_prop, fun t => norm_nonneg _, ρ, a, b, h0, h1, ⟨_, fun t => rfl⟩, ⟨_, fun t => rfl⟩, ?_, sq⟩
  intro t
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [sq t]
  nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (a t - b t))]

/-- Minkowski's inequality for the plane vectors `(a j, b j)` -/
lemma plane {n : ℕ} (a b : Fin n → ℝ) :
    (∑ j, a j)^2 + (∑ j, b j)^2 ≤ (∑ j, √(a j^2 + b j^2))^2 := by
  have h := norm_sum_le Finset.univ (fun j => ((a j : ℂ) + (b j : ℂ) * Complex.I))
  simp only [Complex.norm_add_mul_I] at h
  have e : ∑ j, ((a j : ℂ) + (b j : ℂ) * Complex.I)
      = ((∑ j, a j : ℝ) : ℂ) + ((∑ j, b j : ℝ) : ℂ) * Complex.I := by
    push_cast; rw [Finset.sum_add_distrib, Finset.sum_mul]
  rw [e, Complex.norm_add_mul_I] at h
  have := pow_le_pow_left₀ (sqrt_nonneg _) h 2
  rwa [sq_sqrt (by positivity)] at this

/-! ## The constant -/

/-- the circular mean `∫ ‖x + ζ y‖² dm(ζ)` -/
noncomputable def circ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (x y : X) : ℝ :=
  (∫ t in (0:ℝ)..(2*π), ‖x + Complex.exp (t * Complex.I) • y‖^2) / (2*π)

/-- the value -/
noncomputable def V (n : ℕ) : ℝ := (π + n * sin (π/n)) / (π * n^2 * sin (π/(2*n))^2)

section
variable {n : ℕ} (hn : 0 < n)
include hn

lemma ang_pos : 0 < π/n := by have : (0:ℝ) < n := by exact_mod_cast hn
                              positivity
lemma ang_le : π/n ≤ π := by
  have : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact div_le_self pi_pos.le this
lemma half_ang : π/(2*n) = (π/n)/2 := by
  have : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
lemma sin_half_pos : 0 < sin (π/(2*n)) := by
  have a := ang_pos hn; have b := ang_le hn
  rw [half_ang hn]; exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
lemma F_ang : F (π/n) = 8 * sin (π/(2*n))^2 / (π/n + sin (π/n)) := by
  unfold F
  have : 1 - cos (π/n) = 2 * sin (π/(2*n))^2 := by
    rw [half_ang hn]
    have := cos_two_mul (π/n/2); rw [show 2*(π/n/2) = π/n by ring] at this
    have := sin_sq_add_cos_sq (π/n/2); linarith
  rw [this]; ring
lemma V_eq : V n * (π * (n * F (π/n))) = 8 := by
  have n0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 := (sin_half_pos hn).ne'
  have h2 := (den_pos (ang_pos hn) (ang_le hn)).ne'
  have e : V n = (π/n + sin (π/n)) / (π * n * sin (π/(2*n))^2) := by
    unfold V
    have e1 : π + n * sin (π/n) = n * (π/n + sin (π/n)) := by rw [mul_add, mul_div_cancel₀ _ n0]
    have e2 : π * n^2 * sin (π/(2*n))^2 = n * (π * n * sin (π/(2*n))^2) := by ring
    rw [e1, e2, mul_div_mul_left _ _ n0]
  rw [e, F_ang hn]
  have := pi_pos.ne'
  generalize π/n + sin (π/n) = q at *
  generalize sin (π/(2*n)) = s at *
  field_simp

lemma pure_low (W : Fin n → ℝ) (g : Fin n → ℝ → ℝ) (hg : ∀ j, Pure (W j) (g j)) :
    π * V n * (∑ j, W j)^2 ≤ ∫ t in (0:ℝ)..(2*π), (∑ j, g j t)^2 := by
  choose θ hθ using hg
  have e : ∀ t, (∑ j, g j t)^2 = (fun u => (H W θ u)^2) (t/2) := by
    intro t; simp only [H, hθ]
  simp only [e]
  rw [intervalIntegral.integral_comp_div (fun u => (H W θ u)^2) (by norm_num : (2:ℝ) ≠ 0),
    show (0:ℝ)/2 = 0 by ring, show 2*π/2 = π by ring, smul_eq_mul]
  have h := H_low hn W θ
  have v := V_eq hn
  have V0 : 0 ≤ V n := by
    unfold V
    have := sin_nonneg_of_nonneg_of_le_pi (ang_pos hn).le (ang_le hn)
    positivity
  have k := mul_le_mul_of_nonneg_left h (mul_nonneg pi_pos.le V0)
  have : π * V n * (↑n * F (π / ↑n) * ∫ u in (0:ℝ)..π, (H W θ u)^2)
      = 8 * ∫ u in (0:ℝ)..π, (H W θ u)^2 := by rw [← v]; ring
  rw [this] at k
  linarith

lemma circ_low (x y : PiLp 1 (fun _ : Fin n => ℂ)) :
    V n * (‖x‖^2 + ‖y‖^2) ≤ circ x y := by
  unfold circ
  rw [le_div_iff₀ (by positivity)]
  have e : ∀ t : ℝ, ‖x + Complex.exp (t * Complex.I) • y‖
      = ∑ j, ‖x j + Complex.exp (t * Complex.I) * y j‖ := by
    intro t; rw [PiLp.norm_eq_of_L1]; simp
  simp only [e]
  have h := mix_low (fun j => wt (x j) (y j)) (fun j => wt_nonneg _ _) (pure_low hn _) Finset.univ
    (fun j (t : ℝ) => ‖x j + Complex.exp (t * Complex.I) * y j‖) (fun j _ => coord_mixed _ _)
    (fun j hj => absurd (Finset.mem_univ j) hj)
  refine le_trans ?_ h
  have p := plane (fun j => ‖x j‖) (fun j => ‖y j‖)
  rw [← PiLp.norm_eq_of_L1, ← PiLp.norm_eq_of_L1] at p
  have w2 : (∑ j, wt (x j) (y j))^2 = 2 * (∑ j, √(‖x j‖^2 + ‖y j‖^2))^2 := by
    unfold wt; rw [← Finset.mul_sum, mul_pow, sq_sqrt (by norm_num)]
  rw [w2]
  have V0 : 0 ≤ V n := by
    unfold V
    have := sin_nonneg_of_nonneg_of_le_pi (ang_pos hn).le (ang_le hn)
    positivity
  have := mul_le_mul_of_nonneg_left p (mul_nonneg pi_pos.le V0)
  linarith

/-! ## The Fourier pair -/

/-- the second vector of the extremal pair: all `n`-th roots of unity -/
noncomputable def roots (n : ℕ) : PiLp 1 (fun _ : Fin n => ℂ) :=
  WithLp.toLp 1 (fun k => Complex.exp (((2*π*(k:ℕ)/n : ℝ) : ℂ) * Complex.I))
/-- the first vector: all ones -/
noncomputable def ones (n : ℕ) : PiLp 1 (fun _ : Fin n => ℂ) := WithLp.toLp 1 (fun _ => 1)

omit hn in
lemma norm_ones : ‖ones n‖ = n := by rw [PiLp.norm_eq_of_L1]; simp [ones]
omit hn in
lemma norm_roots : ‖roots n‖ = n := by
  rw [PiLp.norm_eq_of_L1]
  simp only [roots, Complex.norm_exp_ofReal_mul_I]; simp

omit hn in
lemma norm_one_add (φ : ℝ) : ‖(1:ℂ) + Complex.exp (φ * Complex.I)‖ = 2 * |cos (φ/2)| := by
  have h : ‖(1:ℂ) + Complex.exp (φ * Complex.I)‖^2 = (2 * |cos (φ/2)|)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, sq_abs]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have := cos_two_mul (φ/2); rw [show 2*(φ/2) = φ by ring] at this
    nlinarith [sin_sq_add_cos_sq φ]
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

/-- `n` equally spaced waves -/
noncomputable def E (n : ℕ) (u : ℝ) : ℝ := ∑ k ∈ Finset.range n, |sin (u + π*k/n)|

omit hn in
lemma E_cont : Continuous (E n) := by unfold E; fun_prop

lemma E_periodic : Function.Periodic (E n) (π/n) := by
  intro u
  have n0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold E
  have h1 := Finset.sum_range_succ (fun k : ℕ => |sin (u + π*k/n)|) n
  have h2 := Finset.sum_range_succ' (fun k : ℕ => |sin (u + π*k/n)|) n
  have h3 : |sin (u + π*n/n)| = |sin (u + π*(0:ℕ)/n)| := by
    rw [mul_div_cancel_right₀ _ n0, sin_add_pi, abs_neg]; simp
  rw [h1, h3] at h2
  have h4 := add_right_cancel h2
  rw [h4]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  congr 2; push_cast; ring

lemma E_arc {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ π/n) :
    E n u * sin (π/(2*n)) = cos (u - π/(2*n)) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  unfold E
  have e : ∀ k ∈ Finset.range n, |sin (u + π*k/n)| = sin (u + π*k/n) := by
    intro k hk
    have hk' : (k:ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hk
    refine abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_)
    calc u + π*k/n ≤ π/n + π*k/n := by linarith
      _ = π * (k+1) / n := by ring
      _ ≤ π := by rw [div_le_iff₀ n0]; exact mul_le_mul_of_nonneg_left hk' pi_pos.le
  rw [Finset.sum_congr rfl e, Finset.sum_mul]
  have t : ∀ k : ℕ, sin (u + π*k/n) * sin (π/(2*n))
      = -(cos (u - π/(2*n) + π*(k+1:ℕ)/n) / 2) - -(cos (u - π/(2*n) + π*k/n) / 2) := by
    intro k
    have a1 : u - π/(2*n) + π*(k+1:ℕ)/n = (u + π*k/n) + π/(2*n) := by
      push_cast; field_simp; ring
    have a2 : u - π/(2*n) + π*k/n = (u + π*k/n) - π/(2*n) := by ring
    rw [a1, a2, cos_add, cos_sub]; ring
  rw [Finset.sum_congr rfl (fun k _ => t k),
    Finset.sum_range_sub (fun k : ℕ => -(cos (u - π/(2*n) + π*k/n) / 2))]
  rw [mul_div_cancel_right₀ _ n0.ne', cos_add_pi]
  simp; ring

lemma E_int : ∫ u in (0:ℝ)..π, (E n u)^2 = n * ((π/n + sin (π/n)) / 2) / sin (π/(2*n))^2 := by
  have n0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have per : Function.Periodic (fun u => (E n u)^2) (π/n) := fun u => by simp only [E_periodic hn u]
  have h := per.intervalIntegral_add_zsmul_eq (n:ℤ) 0
    (fun a b => (E_cont.pow 2).intervalIntegrable a b)
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast] at h
  rw [mul_div_cancel₀ _ n0] at h
  rw [h]
  have sp := sin_half_pos hn
  have c : ∫ u in (0:ℝ)..(π/n), (E n u)^2
      = ∫ u in (0:ℝ)..(π/n), (1 / sin (π/(2*n)))^2 * (1 * cos (u - π/(2*n)) + 0 * sin (u - π/(2*n)))^2 := by
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    rw [Set.uIcc_of_le (ang_pos hn).le] at hu
    have := E_arc hn hu.1 hu.2
    have e : E n u = cos (u - π/(2*n)) / sin (π/(2*n)) := by rw [eq_div_iff sp.ne', this]
    simp only [e]; ring
  rw [c, intervalIntegral.integral_const_mul, arc_int_sq]
  have h1 : π/n - π/(2*n) = π/(2*n) := by rw [half_ang hn]; ring
  have h2 : sin (π/n) = 2 * sin (π/(2*n)) * cos (π/(2*n)) := by
    rw [← sin_two_mul, half_ang hn]; congr 1; ring
  rw [h1, h2, zero_sub, sin_neg, cos_neg, half_ang hn]
  field_simp; ring

lemma circ_fourier : circ (ones n) (roots n) = V n * (‖ones n‖^2 + ‖roots n‖^2) := by
  have n0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : ∀ t : ℝ, ‖ones n + Complex.exp (t * Complex.I) • roots n‖^2
      = (fun u => 4 * (E n (u + π/2))^2) (t/2) := by
    intro t
    have : ‖ones n + Complex.exp (t * Complex.I) • roots n‖ = 2 * E n (t/2 + π/2) := by
      rw [PiLp.norm_eq_of_L1]
      unfold E
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun k : ℕ => 2 * |sin (t/2 + π/2 + π*k/n)|)]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have a : (ones n + Complex.exp (t * Complex.I) • roots n) k
          = 1 + Complex.exp (((t + 2*π*(k:ℕ)/n : ℝ) : ℂ) * Complex.I) := by
        simp only [ones, roots, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [← Complex.exp_add]; congr 2; push_cast; ring
      rw [a, norm_one_add, show t/2 + π/2 + π*(k:ℕ)/n = (t + 2*π*(k:ℕ)/n)/2 + π/2 by ring,
        sin_add_pi_div_two]
    rw [this]; ring
  unfold circ
  simp only [e]
  rw [intervalIntegral.integral_comp_div (fun u => 4 * (E n (u + π/2))^2) (by norm_num : (2:ℝ) ≠ 0),
    show (0:ℝ)/2 = 0 by ring, show 2*π/2 = π by ring, smul_eq_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_right (fun u => (E n u)^2)]
  have perπ : Function.Periodic (fun u => (E n u)^2) π := by
    have per : Function.Periodic (fun u => (E n u)^2) (π/n) := fun u => by simp only [E_periodic hn u]
    have := per.nat_mul n
    rwa [mul_div_cancel₀ _ n0] at this
  have sh := perπ.intervalIntegral_add_eq (π/2) 0
  rw [zero_add] at sh
  rw [show 0 + π/2 = π/2 by ring, show π + π/2 = π/2 + π by ring, sh, E_int hn, norm_ones, norm_roots]
  unfold V
  have := (sin_half_pos hn).ne'
  have := pi_pos.ne'
  field_simp
  ring

end

/-- The set of circular quotients of `X`. -/
def quot (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] : Set ℝ :=
  {q | ∃ x y : X, (x, y) ≠ 0 ∧ q = circ x y / (‖x‖^2 + ‖y‖^2)}

lemma denom_pos {X : Type*} [NormedAddCommGroup X] {x y : X} (h : (x,y) ≠ 0) : 0 < ‖x‖^2+‖y‖^2 := by
  by_cases hx : x = 0
  · have hy : y ≠ 0 := by rintro rfl; exact h (by simp [hx])
    have := norm_pos_iff.2 hy; positivity
  · have := norm_pos_iff.2 hx; positivity

/-- For every `n ≥ 1` the number `V n` is the smallest circular quotient of complex `ℓ_1^n`. -/
theorem lower_l1 (n : ℕ) (hn : 0 < n) : IsLeast (quot (PiLp 1 (fun _ : Fin n => ℂ))) (V n) := by
  constructor
  · have hne : (ones n, roots n) ≠ 0 := by
      intro h
      have h1 : ones n = 0 := congrArg Prod.fst h
      have h2 := norm_ones (n := n)
      rw [h1, norm_zero] at h2
      exact hn.ne' (by exact_mod_cast h2.symm)
    exact ⟨_, _, hne, by rw [circ_fourier hn, mul_div_cancel_right₀ _ (denom_pos hne).ne']⟩
  · rintro q ⟨x, y, hne, rfl⟩
    rw [le_div_iff₀ (denom_pos hne)]
    exact circ_low hn x y

/-- The lower circular constant of `ℓ_1^n` as an infimum. -/
theorem lower_l1_eq (n : ℕ) (hn : 0 < n) : sInf (quot (PiLp 1 (fun _ : Fin n => ℂ))) = V n :=
  (lower_l1 n hn).csInf_eq

/-! ## Values -/
lemma V_two : V 2 = 1/2 + 1/π := by
  unfold V
  have h : sin (π/(2*(2:ℕ)))^2 = 1/2 := by
    rw [show π/(2*(2:ℕ)) = π/4 by push_cast; ring, sin_pi_div_four, div_pow, sq_sqrt (by norm_num)]; norm_num
  rw [h]
  have := pi_pos.ne'
  push_cast
  rw [sin_pi_div_two]; field_simp

/-- So the bound `1/2 + 1/π` of (7.5b) is not the value for `n = 3`. -/
lemma V_three_lt : V 3 < 1/2 + 1/π := by
  unfold V
  have h : sin (π/(2*(3:ℕ)))^2 = 1/4 := by
    rw [show π/(2*(3:ℕ)) = π/6 by push_cast; ring, sin_pi_div_six]; norm_num
  rw [h]
  push_cast
  rw [sin_pi_div_three, div_add_div _ _ two_ne_zero pi_pos.ne', div_lt_div_iff₀ (by positivity) (by positivity)]
  have s : √3 < 1.74 := by rw [sqrt_lt' (by norm_num)]; norm_num
  have p := sin_le' (x := π/6) (by positivity)
  rw [sin_pi_div_six] at p
  have k : 0 < π * (π/4 + 9/2 - 3*√3) := mul_pos pi_pos (by linarith)
  nlinarith [k]

lemma V_succ_le (n : ℕ) (hn : 0 < n) : V (n+1) ≤ V n := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have h := F_sum (n := n+1) (Nat.succ_pos n) (d := fun k => if k < n then π/n else 0)
    (fun k => by split_ifs <;> positivity)
    (by rw [Finset.sum_range_succ, Finset.sum_congr rfl (g := fun _ => π/n)
          (fun k hk => by simp [Finset.mem_range.1 hk])]
        simp; field_simp)
  rw [Finset.sum_range_succ, Finset.sum_congr rfl (g := fun _ => F (π/n))
    (fun k hk => by simp [Finset.mem_range.1 hk])] at h
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, lt_self_iff_false, ite_false, F_zero, add_zero] at h
  have v1 := V_eq (Nat.succ_pos n)
  have v0 := V_eq hn
  have p0 : 0 < n * F (π/n) := by
    rw [F_ang hn]
    have := sin_half_pos hn
    have := den_pos (ang_pos hn) (ang_le hn)
    positivity
  have q0 := lt_of_lt_of_le p0 h
  have e1 : V (n+1) = 8 / (π * (((n+1 : ℕ):ℝ) * F (π/((n+1 : ℕ):ℝ)))) := by
    rw [eq_div_iff (by positivity)]; exact v1
  have e0 : V n = 8 / (π * (n * F (π/n))) := by rw [eq_div_iff (by positivity)]; exact v0
  rw [e1, e0]
  gcongr

end OAMD.CircularL1
