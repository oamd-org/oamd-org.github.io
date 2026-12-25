import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Equality cases of the Maclaurin inequality on the faces of a simplex

J. Snellman, *A Maclaurin inequality on the faces of a simplex*, arXiv:2612.38604v1, Theorem 1:
for `r ≥ k ≥ 2` and `u ≥ 0` on the `(k-1)`-subsets of an `r`-set,
`(K(u) / C(r,k))^(1/k) ≤ (S(u) / C(r,k-1))^(1/(k-1))`. Remark 7 there leaves the equality cases
open in general; the case `k = 2` is Example 2 there. Main results:
* `equality_iff`: equality holds if and only if `u` is constant;
* `maclaurin_with_loss`: the inequality with an explicit loss term.
The inequality itself (`maclaurin_le`) is Snellman's; it is reproved here because the equality
argument needs every step of the induction. Internally `k = n + 2` and `v = u ^ (n+1)`.
-/

open Finset

namespace OAMD.FaceMaclaurin

variable {ι : Type*} [DecidableEq ι]

/-- Double counting: every `(m+1)`-subset is `insert i A'` for each of its `m+1` elements `i`. -/
lemma sum_insert_count (V : Finset ι) (m : ℕ) (g : Finset ι → ℝ) :
    ∑ i ∈ V, ∑ A' ∈ (V.erase i).powersetCard m, g (insert i A') =
      ((m : ℝ) + 1) * ∑ A ∈ V.powersetCard (m + 1), g A := by
  have h1 : ∑ A ∈ V.powersetCard (m + 1), ∑ _i ∈ A, g A =
      ((m : ℝ) + 1) * ∑ A ∈ V.powersetCard (m + 1), g A := by
    rw [mul_sum]
    refine sum_congr rfl fun A hA => ?_
    rw [sum_const, (mem_powersetCard.1 hA).2, nsmul_eq_mul]
    push_cast; ring
  rw [← h1, sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨insert p.1 p.2, p.1⟩) (fun p _ => ⟨p.2, p.1.erase p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i, A'⟩ h
    simp only [mem_sigma, mem_powersetCard] at h ⊢
    obtain ⟨hi, hs, hc⟩ := h
    have hn : i ∉ A' := fun hh => (mem_erase.1 (hs hh)).1 rfl
    refine ⟨⟨insert_subset hi (hs.trans (erase_subset _ _)), ?_⟩, mem_insert_self _ _⟩
    rw [card_insert_of_notMem hn, hc]
  · rintro ⟨A, i⟩ h
    simp only [mem_sigma, mem_powersetCard] at h ⊢
    obtain ⟨⟨hs, hc⟩, hi⟩ := h
    refine ⟨hs hi, erase_subset_erase _ hs, ?_⟩
    rw [card_erase_of_mem hi, hc]; rfl
  · rintro ⟨i, A'⟩ h
    simp only [mem_sigma, mem_powersetCard] at h
    obtain ⟨hi, hs, hc⟩ := h
    have hn : i ∉ A' := fun hh => (mem_erase.1 (hs hh)).1 rfl
    simp [erase_insert hn]
  · rintro ⟨A, i⟩ h
    simp only [mem_sigma, mem_powersetCard] at h
    simp [insert_erase h.2]
  · rintro ⟨i, A'⟩ h
    rfl

/-- The faces of `insert i A'`: the face `A'` and the faces through `i`. -/
lemma prod_faces_insert {A' : Finset ι} {i : ι} {n : ℕ} (hi : i ∉ A') (hc : #A' = n + 1)
    (f : Finset ι → ℝ) :
    ∏ B ∈ (insert i A').powersetCard (n + 1), f B =
      f A' * ∏ C ∈ A'.powersetCard n, f (insert i C) := by
  have hself : A'.powersetCard (n + 1) = {A'} := by rw [← hc, powersetCard_self]
  rw [powersetCard_succ_insert hi, prod_union, hself, prod_singleton, prod_image]
  · intro C hC D hD h
    have hC' : i ∉ C := fun hh => hi ((mem_powersetCard.1 hC).1 hh)
    have hD' : i ∉ D := fun hh => hi ((mem_powersetCard.1 hD).1 hh)
    rw [← erase_insert hC', ← erase_insert hD', h]
  · rw [disjoint_left]
    intro B hB hB'
    obtain ⟨C, _, rfl⟩ := mem_image.1 hB'
    exact hi ((mem_powersetCard.1 hB).1 (mem_insert_self _ _))

/-- The faces of `V` split into those avoiding `i` and those through `i`. -/
lemma sum_faces_split {V : Finset ι} {i : ι} (hi : i ∈ V) (n : ℕ) (v : Finset ι → ℝ) :
    ∑ B ∈ V.powersetCard (n + 1), v B =
      ∑ B ∈ (V.erase i).powersetCard (n + 1), v B +
        ∑ C ∈ (V.erase i).powersetCard n, v (insert i C) := by
  have hn : i ∉ V.erase i := notMem_erase _ _
  conv_lhs => rw [← insert_erase hi]
  rw [powersetCard_succ_insert hn, sum_union, sum_image]
  · intro C hC D hD h
    have hC' : i ∉ C := fun hh => hn ((mem_powersetCard.1 hC).1 hh)
    have hD' : i ∉ D := fun hh => hn ((mem_powersetCard.1 hD).1 hh)
    rw [← erase_insert hC', ← erase_insert hD', h]
  · rw [disjoint_left]
    intro B hB hB'
    obtain ⟨C, _, rfl⟩ := mem_image.1 hB'
    exact hn ((mem_powersetCard.1 hB).1 (mem_insert_self _ _))

omit [DecidableEq ι] in
/-- The last estimate, with its loss term: `m = n+1`, `R` the number of vertices, `s = S/c`. -/
lemma vertex_estimate (V : Finset ι) (d : ι → ℝ) {m R S s : ℝ} (hm : 1 ≤ m) (hR : m < R)
    (hS : 0 < S) (hs : 0 < s) (hcard : (#V : ℝ) = R) (hd0 : ∀ i ∈ V, 0 ≤ d i)
    (hdS : ∀ i ∈ V, d i ≤ S) (hsum : ∑ i ∈ V, d i = m * S) :
    ∑ i ∈ V, d i * (s * ((S - d i) / (S * (R - m) / R))) ^ (1 / m) ≤
      s ^ (1 / m) * (m * S - (∑ i ∈ V, (d i - m * S / R) ^ 2) / (m * (S * (R - m) / R))) := by
  have hR0 : 0 < R := by linarith
  have hm0 : 0 < m := by linarith
  set ρ := S * (R - m) / R with hρ
  have hρ0 : 0 < ρ := by
    have : 0 < R - m := by linarith
    positivity
  have hρ' : ρ = S - m * S / R := by rw [hρ]; field_simp
  have key : ∀ i ∈ V, d i * (s * ((S - d i) / ρ)) ^ (1 / m) ≤
      s ^ (1 / m) * (d i - d i * (d i - m * S / R) / (m * ρ)) := by
    intro i hi
    have h1 : 0 ≤ (S - d i) / ρ := div_nonneg (by linarith [hdS i hi]) hρ0.le
    rw [Real.mul_rpow hs.le h1]
    have h2 : (S - d i) / ρ = 1 + (-(d i - m * S / R) / ρ) := by
      have h2' : S - d i = ρ - (d i - m * S / R) := by rw [hρ']; ring
      rw [h2', sub_div, div_self hρ0.ne']; ring
    have h3 : ((S - d i) / ρ) ^ (1 / m) ≤ 1 + (1 / m) * (-(d i - m * S / R) / ρ) := by
      rw [h2]
      apply rpow_one_add_le_one_add_mul_self
      · linarith
      · positivity
      · rw [div_le_one hm0]; exact hm
    calc d i * (s ^ (1 / m) * ((S - d i) / ρ) ^ (1 / m))
        = s ^ (1 / m) * (d i * ((S - d i) / ρ) ^ (1 / m)) := by ring
      _ ≤ s ^ (1 / m) * (d i * (1 + (1 / m) * (-(d i - m * S / R) / ρ))) := by
          have := hd0 i hi
          gcongr
      _ = _ := by field_simp; ring
  refine (sum_le_sum key).trans (le_of_eq ?_)
  rw [← mul_sum, sum_sub_distrib, hsum, ← sum_div]
  congr 3
  have h4 : ∑ i ∈ V, (d i - m * S / R) = 0 := by
    rw [sum_sub_distrib, hsum, sum_const, nsmul_eq_mul, hcard]; field_simp; ring
  have h5 : ∑ i ∈ V, d i * (d i - m * S / R) =
      ∑ i ∈ V, (d i - m * S / R) ^ 2 + (m * S / R) * ∑ i ∈ V, (d i - m * S / R) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h5, h4]; ring

/-- Sum over the `(n+2)`-subsets of the products of `v B ^ (1/(n+1))` over the `(n+1)`-faces. -/
noncomputable def KK (n : ℕ) (V : Finset ι) (v : Finset ι → ℝ) : ℝ :=
  ∑ A ∈ V.powersetCard (n + 2), ∏ B ∈ A.powersetCard (n + 1), v B ^ (1 / ((n : ℝ) + 1))

noncomputable def SS (n : ℕ) (V : Finset ι) (v : Finset ι → ℝ) : ℝ :=
  ∑ B ∈ V.powersetCard (n + 1), v B

/-- The value of `KK` when `v` is constant with sum `S` on `r` vertices. -/
noncomputable def MM (n r : ℕ) (S : ℝ) : ℝ :=
  (r.choose (n + 2) : ℝ) *
    (S / r.choose (n + 1) * (S / r.choose (n + 1)) ^ (1 / ((n : ℝ) + 1)))

/-- The part of `SS` carried by the faces through `i`. -/
noncomputable def dg (n : ℕ) (V : Finset ι) (v : Finset ι → ℝ) (i : ι) : ℝ :=
  ∑ C ∈ (V.erase i).powersetCard n, v (insert i C)

noncomputable def tt (n : ℕ) (V : Finset ι) (v : Finset ι → ℝ) (i : ι) : ℝ :=
  ∑ A' ∈ (V.erase i).powersetCard (n + 1), v A' ^ (1 / ((n : ℝ) + 1)) *
    ∏ C ∈ A'.powersetCard n, v (insert i C) ^ (1 / ((n : ℝ) + 1))

/-- The bound for `tt` at a vertex with degree `x`. -/
noncomputable def bd (n r : ℕ) (S x : ℝ) : ℝ :=
  ((r - 1).choose (n + 1) : ℝ) * ((S - x) / (r - 1).choose (n + 1)) ^ (1 / ((n : ℝ) + 1)) *
    (x / (r - 1).choose n)

lemma sum_tt (n : ℕ) (V : Finset ι) (v : Finset ι → ℝ) :
    ∑ i ∈ V, tt n V v i = ((n : ℝ) + 2) * KK n V v := by
  have h := sum_insert_count V (n + 1)
    (fun A => ∏ B ∈ A.powersetCard (n + 1), v B ^ (1 / ((n : ℝ) + 1)))
  have h2 : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
  rw [h2] at h
  rw [KK, ← h]
  refine sum_congr rfl fun i _ => sum_congr rfl fun A' hA' => ?_
  obtain ⟨hs, hc⟩ := mem_powersetCard.1 hA'
  exact (prod_faces_insert (fun hh => (mem_erase.1 (hs hh)).1 rfl) hc
    (fun B => v B ^ (1 / ((n : ℝ) + 1)))).symm

lemma sum_dg (n : ℕ) (V : Finset ι) (v : Finset ι → ℝ) :
    ∑ i ∈ V, dg n V v i = ((n : ℝ) + 1) * SS n V v :=
  sum_insert_count V n v

lemma sum_avoid {n : ℕ} {V : Finset ι} {v : Finset ι → ℝ} {i : ι} (hi : i ∈ V) :
    ∑ B ∈ (V.erase i).powersetCard (n + 1), v B = SS n V v - dg n V v i := by
  rw [SS, sum_faces_split hi, dg]; ring

/-- Summation over the vertices, with the loss term and the equality case. -/
lemma sum_bounds {n : ℕ} {V : Finset ι} {v : Finset ι → ℝ} (hr : n + 2 ≤ #V)
    (hv : ∀ B, 0 ≤ v B) (hS : 0 < SS n V v)
    (hT : ∀ i ∈ V, tt n V v i ≤ bd n #V (SS n V v) (dg n V v i)) :
    KK n V v ≤ MM n #V (SS n V v) * (1 - #V *
        (∑ i ∈ V, (dg n V v i - (n + 1) * SS n V v / #V) ^ 2) /
          ((n + 1) ^ 2 * (#V - (n + 1)) * SS n V v ^ 2)) ∧
      (KK n V v = MM n #V (SS n V v) →
        ∀ i ∈ V, dg n V v i = (n + 1) * SS n V v / #V ∧
          tt n V v i = bd n #V (SS n V v) (dg n V v i)) := by
  obtain ⟨r, hr'⟩ : ∃ r, #V = r + 1 := ⟨#V - 1, by omega⟩
  have hrn : n + 1 ≤ r := by omega
  set S := SS n V v with hSdef
  have hR : ((n : ℝ) + 1) < (#V : ℝ) := by rw [hr']; push_cast; exact_mod_cast (by omega : n + 1 < r + 1)
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hR0 : (0 : ℝ) < (#V : ℝ) := by linarith
  have ha0 : (0 : ℝ) < ((#V - 1).choose (n + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hb0 : (0 : ℝ) < ((#V - 1).choose n : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hc0 : (0 : ℝ) < ((#V).choose (n + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  -- binomial relations
  have e1 : ((#V - 1).choose (n + 1) : ℝ) * #V = (#V).choose (n + 1) * (#V - (n + 1)) := by
    have h := Nat.choose_mul_succ_eq r (n + 1)
    have h' : ((r.choose (n + 1) * (r + 1) : ℕ) : ℝ) =
      (((r + 1).choose (n + 1) * (r + 1 - (n + 1)) : ℕ) : ℝ) := by rw [h]
    rw [hr', Nat.add_sub_cancel]
    rw [show r + 1 - (n + 1) = r - n by omega] at h'
    push_cast [Nat.cast_sub (show n ≤ r by omega)] at h' ⊢
    linarith
  have e2 : ((#V - 1).choose (n + 1) : ℝ) * (n + 1) = (#V - 1).choose n * (#V - (n + 1)) := by
    have h := Nat.choose_succ_right_eq r n
    have h' : ((r.choose (n + 1) * (n + 1) : ℕ) : ℝ) = ((r.choose n * (r - n) : ℕ) : ℝ) := by
      rw [h]
    rw [hr', Nat.add_sub_cancel]
    push_cast [Nat.cast_sub (show n ≤ r by omega)] at h' ⊢
    linarith
  have e3 : ((#V).choose (n + 2) : ℝ) * (n + 2) = (#V).choose (n + 1) * (#V - (n + 1)) := by
    have h := Nat.choose_succ_right_eq (#V) (n + 1)
    have h' : (((#V).choose (n + 1 + 1) * (n + 1 + 1) : ℕ) : ℝ) =
      (((#V).choose (n + 1) * (#V - (n + 1)) : ℕ) : ℝ) := by rw [h]
    push_cast [Nat.cast_sub (show n + 1 ≤ #V by omega)] at h'
    have e : n + 1 + 1 = n + 2 := rfl
    rw [e] at h'
    linarith
  set a : ℝ := ((#V - 1).choose (n + 1) : ℝ) with ha
  set b : ℝ := ((#V - 1).choose n : ℝ) with hb
  set c : ℝ := ((#V).choose (n + 1) : ℝ) with hc
  set R : ℝ := (#V : ℝ) with hRdef
  set m : ℝ := (n : ℝ) + 1 with hm
  have hRm : 0 < R - m := by linarith
  have hs0 : 0 < S / c := div_pos hS hc0
  have hρ0 : 0 < S * (R - m) / R := by positivity
  have hd0 : ∀ i ∈ V, 0 ≤ dg n V v i := fun i _ => sum_nonneg fun C _ => hv _
  have hdS : ∀ i ∈ V, dg n V v i ≤ S := fun i hi => by
    have h := sum_avoid (n := n) (v := v) hi
    have h0 : 0 ≤ ∑ B ∈ (V.erase i).powersetCard (n + 1), v B := sum_nonneg fun C _ => hv _
    rw [h] at h0; linarith
  have hsum : ∑ i ∈ V, dg n V v i = m * S := sum_dg n V v
  have hve := vertex_estimate V (dg n V v) (m := m) (R := R) (S := S) (s := S / c)
    (by rw [hm]; have := Nat.cast_nonneg (α := ℝ) n; linarith) hR hS hs0 rfl hd0 hdS hsum
  set E := ∑ i ∈ V, (dg n V v i - m * S / R) ^ 2 with hE
  have hE0 : 0 ≤ E := sum_nonneg fun i _ => sq_nonneg _
  set q := (S / c) ^ (1 / m) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hs0 _
  have hbd : ∀ i ∈ V, bd n #V S (dg n V v i) =
      (R - m) / m * (dg n V v i * (S / c * ((S - dg n V v i) / (S * (R - m) / R))) ^ (1 / m)) := by
    intro i _
    have h1 : S / c * ((S - dg n V v i) / (S * (R - m) / R)) = (S - dg n V v i) / a := by
      have : a = c * (R - m) / R := by field_simp; linarith
      rw [this]; field_simp
    have h2 : a / b = (R - m) / m := by field_simp; linarith
    rw [h1, ← h2, bd]
    ring
  have hsb : ∑ i ∈ V, bd n #V S (dg n V v i) ≤
      (R - m) / m * (q * (m * S - E / (m * (S * (R - m) / R)))) := by
    rw [sum_congr rfl hbd, ← mul_sum]
    exact mul_le_mul_of_nonneg_left hve (by positivity)
  have hM : ((n : ℝ) + 2) * MM n #V S = (R - m) / m * (q * (m * S)) := by
    have : ((n : ℝ) + 2) * MM n #V S = ((#V).choose (n + 2) * (n + 2)) * (S / c * q) := by
      rw [MM]; ring
    rw [this, e3]; field_simp
  have hKt := sum_tt n V v
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hle := sum_le_sum hT
  constructor
  · have h1 : ((n : ℝ) + 2) * KK n V v ≤
        ((n : ℝ) + 2) * (MM n #V S * (1 - R * E / (m ^ 2 * (R - m) * S ^ 2))) := by
      rw [← hKt, ← mul_assoc, hM]
      refine (hle.trans hsb).trans (le_of_eq ?_)
      field_simp
    exact le_of_mul_le_mul_left h1 hn2
  · intro hK
    rw [hK, hM] at hKt
    have h2 : (R - m) / m * (q * (m * S - E / (m * (S * (R - m) / R)))) =
        (R - m) / m * (q * (m * S)) - (R - m) / m * q * (E / (m * (S * (R - m) / R))) := by ring
    have h3 : 0 ≤ (R - m) / m * q * (E / (m * (S * (R - m) / R))) := by positivity
    have h4 : (R - m) / m * q * (E / (m * (S * (R - m) / R))) = 0 := by linarith
    have h5 : E = 0 := by
      have hpos : 0 < (R - m) / m * q := by positivity
      have h6 := (mul_eq_zero.1 h4).resolve_left hpos.ne'
      have h7 : 0 < m * (S * (R - m) / R) := by positivity
      exact (div_eq_zero_iff.1 h6).resolve_right h7.ne'
    have h8 : ∑ i ∈ V, tt n V v i = ∑ i ∈ V, bd n #V S (dg n V v i) := by linarith
    have h9 := (sum_eq_sum_iff_of_le hT).1 h8
    have h10 := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h5
    exact fun i hi => ⟨by have := pow_eq_zero_iff (two_ne_zero) |>.1 (h10 i hi); linarith, h9 i hi⟩

omit [DecidableEq ι] in
lemma SS_nonneg {n : ℕ} {V : Finset ι} {v : Finset ι → ℝ} (hv : ∀ B, 0 ≤ v B) :
    0 ≤ SS n V v := sum_nonneg fun _ _ => hv _

omit [DecidableEq ι] in
lemma KK_nonneg {n : ℕ} {V : Finset ι} {v : Finset ι → ℝ} (hv : ∀ B, 0 ≤ v B) :
    0 ≤ KK n V v :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => Real.rpow_nonneg (hv _) _

/-- Hölder at a vertex, in terms of the link. -/
lemma tt_holder {n : ℕ} {V : Finset ι} {v : Finset ι → ℝ} {i : ι} (hi : i ∈ V)
    (hv : ∀ B, 0 ≤ v B) :
    tt (n + 1) V v i ≤ (SS (n + 1) V v - dg (n + 1) V v i) ^ (1 / ((n : ℝ) + 2)) *
      KK n (V.erase i) (fun C => v (insert i C)) ^ (((n : ℝ) + 1) / ((n : ℝ) + 2)) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hpq : ((n : ℝ) + 2).HolderConjugate (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by linarith, ?_⟩
    field_simp; ring
  have hcast : (((n + 1 : ℕ) : ℝ) + 1) = (n : ℝ) + 2 := by push_cast; ring
  rw [← sum_avoid hi, tt, KK, hcast]
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg ((V.erase i).powersetCard (n + 1 + 1)) hpq
    (f := fun A' => v A' ^ (1 / ((n : ℝ) + 2)))
    (g := fun A' => ∏ C ∈ A'.powersetCard (n + 1), v (insert i C) ^ (1 / ((n : ℝ) + 2)))
    (fun A' _ => Real.rpow_nonneg (hv _) _)
    (fun A' _ => prod_nonneg fun _ _ => Real.rpow_nonneg (hv _) _)
  refine h.trans (le_of_eq ?_)
  have e1 : ∀ A' ∈ (V.erase i).powersetCard (n + 1 + 1),
      (v A' ^ (1 / ((n : ℝ) + 2))) ^ ((n : ℝ) + 2) = v A' := fun A' _ => by
    rw [← Real.rpow_mul (hv _), one_div, inv_mul_cancel₀ hn2.ne', Real.rpow_one]
  have e2 : ∀ A' ∈ (V.erase i).powersetCard (n + 1 + 1),
      (∏ C ∈ A'.powersetCard (n + 1), v (insert i C) ^ (1 / ((n : ℝ) + 2))) ^
        (((n : ℝ) + 2) / ((n : ℝ) + 1)) =
      ∏ C ∈ A'.powersetCard (n + 1), v (insert i C) ^ (1 / ((n : ℝ) + 1)) := fun A' _ => by
    rw [← Real.finsetProd_rpow _ _ fun _ _ => Real.rpow_nonneg (hv _) _]
    refine prod_congr rfl fun C _ => ?_
    rw [← Real.rpow_mul (hv _)]
    congr 1; field_simp
  rw [sum_congr rfl e1, sum_congr rfl e2]
  congr 2
  field_simp

/-- The step: the bound for the links gives the bound at each vertex, with the equality case. -/
lemma step_bound {n r : ℕ} {V : Finset ι} {v : Finset ι → ℝ} {i : ι} (hi : i ∈ V)
    (hr : n + 1 + 2 ≤ #V) (hrV : #V = r) (hv : ∀ B, 0 ≤ v B)
    (hK : KK n (V.erase i) (fun C => v (insert i C)) ≤ MM n (r - 1) (dg (n + 1) V v i)) :
    tt (n + 1) V v i ≤ bd (n + 1) r (SS (n + 1) V v) (dg (n + 1) V v i) ∧
      (tt (n + 1) V v i = bd (n + 1) r (SS (n + 1) V v) (dg (n + 1) V v i) →
        dg (n + 1) V v i < SS (n + 1) V v →
          KK n (V.erase i) (fun C => v (insert i C)) = MM n (r - 1) (dg (n + 1) V v i)) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hcast : (((n + 1 : ℕ) : ℝ) + 1) = (n : ℝ) + 2 := by push_cast; ring
  have hd0 : 0 ≤ dg (n + 1) V v i := sum_nonneg fun C _ => hv _
  have hX0 : 0 ≤ SS (n + 1) V v - dg (n + 1) V v i := by
    rw [← sum_avoid hi]; exact sum_nonneg fun _ _ => hv _
  have ha0 : (0 : ℝ) < ((r - 1).choose (n + 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hb0 : (0 : ℝ) < ((r - 1).choose (n + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hH := tt_holder (n := n) hi hv
  have hK0 : 0 ≤ KK n (V.erase i) (fun C => v (insert i C)) := KK_nonneg fun _ => hv _
  set d := dg (n + 1) V v i with hd
  set S := SS (n + 1) V v with hS
  set K := KK n (V.erase i) (fun C => v (insert i C)) with hKdef
  have hexp : (0 : ℝ) < ((n : ℝ) + 1) / ((n : ℝ) + 2) := by positivity
  have ht0 : 0 ≤ d / ((r - 1).choose (n + 1) : ℝ) := by positivity
  have hM : (S - d) ^ (1 / ((n : ℝ) + 2)) * MM n (r - 1) d ^ (((n : ℝ) + 1) / ((n : ℝ) + 2)) =
      bd (n + 1) r S d := by
    rw [MM, bd, hcast]
    have e : n + 1 + 1 = n + 2 := rfl
    rw [e]
    set a : ℝ := ((r - 1).choose (n + 2) : ℝ) with ha
    set t : ℝ := d / ((r - 1).choose (n + 1) : ℝ) with ht
    have h1 : (t * t ^ (1 / ((n : ℝ) + 1))) ^ (((n : ℝ) + 1) / ((n : ℝ) + 2)) = t := by
      have : t * t ^ (1 / ((n : ℝ) + 1)) = t ^ (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
        rw [show ((n : ℝ) + 2) / ((n : ℝ) + 1) = 1 + 1 / ((n : ℝ) + 1) by field_simp; ring,
          Real.rpow_add_of_nonneg ht0 zero_le_one (by positivity), Real.rpow_one]
      rw [this, ← Real.rpow_mul ht0]
      rw [show ((n : ℝ) + 2) / ((n : ℝ) + 1) * (((n : ℝ) + 1) / ((n : ℝ) + 2)) = 1 by field_simp,
        Real.rpow_one]
    rw [Real.mul_rpow ha0.le (mul_nonneg ht0 (Real.rpow_nonneg ht0 _)), h1,
      Real.div_rpow hX0 ha0.le]
    have h2 : a = a ^ (((n : ℝ) + 1) / ((n : ℝ) + 2)) * a ^ (1 / ((n : ℝ) + 2)) := by
      rw [← Real.rpow_add ha0, show ((n : ℝ) + 1) / ((n : ℝ) + 2) + 1 / ((n : ℝ) + 2) = 1 by
        field_simp; ring, Real.rpow_one]
    have h3 : 0 < a ^ (1 / ((n : ℝ) + 2)) := Real.rpow_pos_of_pos ha0 _
    have h4 : a * ((S - d) ^ (1 / ((n : ℝ) + 2)) / a ^ (1 / ((n : ℝ) + 2))) =
        (S - d) ^ (1 / ((n : ℝ) + 2)) * a ^ (((n : ℝ) + 1) / ((n : ℝ) + 2)) := by
      nth_rewrite 1 [h2]
      field_simp
    rw [h4]; ring
  have hle := Real.rpow_le_rpow hK0 hK hexp.le
  have hXp : 0 ≤ (S - d) ^ (1 / ((n : ℝ) + 2)) := Real.rpow_nonneg hX0 _
  refine ⟨hH.trans ((mul_le_mul_of_nonneg_left hle hXp).trans hM.le), fun he hlt => ?_⟩
  rw [he, ← hM] at hH
  have hXpos : 0 < (S - d) ^ (1 / ((n : ℝ) + 2)) := Real.rpow_pos_of_pos (by linarith) _
  have h5 := le_antisymm hle (le_of_mul_le_mul_left hH hXpos)
  exact (Real.rpow_left_inj hK0 (hK0.trans hK) hexp.ne').1 h5

lemma MM_zero (n r : ℕ) : MM n r 0 = 0 := by simp [MM]

omit [DecidableEq ι] in
/-- If the total is zero, every face has value zero and both sides vanish. -/
lemma zero_case {n : ℕ} {V : Finset ι} {v : Finset ι → ℝ} (hv : ∀ B, 0 ≤ v B)
    (hS : SS n V v = 0) : (∀ B ∈ V.powersetCard (n + 1), v B = 0) ∧ KK n V v = 0 := by
  have h := (sum_eq_zero_iff_of_nonneg fun B _ => hv B).1 hS
  refine ⟨h, sum_eq_zero fun A hA => ?_⟩
  obtain ⟨hs, hc⟩ := mem_powersetCard.1 hA
  obtain ⟨B, hB, hBc⟩ := exists_subset_card_eq (show n + 1 ≤ #A by omega)
  refine prod_eq_zero (mem_powersetCard.2 ⟨hB, hBc⟩) ?_
  rw [h B (mem_powersetCard.2 ⟨hB.trans hs, hBc⟩)]
  exact Real.zero_rpow (by positivity)

/-- For `n = 0` the bound at a vertex is an equality. -/
lemma tt_zero {V : Finset ι} {v : Finset ι → ℝ} (hr : 0 + 2 ≤ #V) {i : ι} (hi : i ∈ V) :
    tt 0 V v i = bd 0 #V (SS 0 V v) (dg 0 V v i) := by
  have h1 : ((#V - 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : #V - 1 ≠ 0)
  have hdg : dg 0 V v i = v {i} := by simp [dg]
  have h2 : tt 0 V v i = (∑ B ∈ (V.erase i).powersetCard (0 + 1), v B) * v {i} := by
    rw [tt, sum_mul]
    exact sum_congr rfl fun A' _ => by simp
  rw [h2, sum_avoid hi, hdg, bd]
  simp only [Nat.cast_zero, zero_add, Nat.choose_one_right, Nat.choose_zero_right,
    Nat.cast_one, div_one, Real.rpow_one]
  field_simp

/-- The inequality on the faces and its equality case, in the variables `v = u ^ (n+1)`. -/
theorem core (n : ℕ) : ∀ (V : Finset ι) (v : Finset ι → ℝ), n + 2 ≤ #V → (∀ B, 0 ≤ v B) →
    KK n V v ≤ MM n #V (SS n V v) ∧
      (KK n V v = MM n #V (SS n V v) →
        ∀ B ∈ V.powersetCard (n + 1), ∀ B' ∈ V.powersetCard (n + 1), v B = v B') := by
  induction n with
  | zero =>
    intro V v hr hv
    rcases (SS_nonneg (n := 0) (V := V) hv).eq_or_lt with h0 | hpos
    · obtain ⟨h1, h2⟩ := zero_case hv h0.symm
      refine ⟨by rw [h2, ← h0, MM_zero], fun _ B hB B' hB' => by rw [h1 B hB, h1 B' hB']⟩
    · have hdg : ∀ i, dg 0 V v i = v {i} := fun i => by simp [dg]
      have htt := fun i (hi : i ∈ V) => tt_zero (v := v) hr hi
      have h := sum_bounds hr hv hpos fun i hi => (htt i hi).le
      have hV0 : (0 : ℝ) < (#V : ℝ) - ((0 : ℕ) + 1) := by
        have : (2 : ℝ) ≤ (#V : ℝ) := by exact_mod_cast hr
        push_cast; linarith
      refine ⟨h.1.trans ?_, fun he B hB B' hB' => ?_⟩
      · have hM0 : 0 ≤ MM 0 #V (SS 0 V v) := by rw [MM]; positivity
        refine mul_le_of_le_one_right hM0 ?_
        have : 0 ≤ #V * (∑ i ∈ V, (dg 0 V v i - ((0 : ℕ) + 1) * SS 0 V v / #V) ^ 2) /
          ((((0 : ℕ) : ℝ) + 1) ^ 2 * (#V - ((0 : ℕ) + 1)) * SS 0 V v ^ 2) := by
          have : 0 ≤ ∑ i ∈ V, (dg 0 V v i - ((0 : ℕ) + 1) * SS 0 V v / #V) ^ 2 :=
            sum_nonneg fun _ _ => sq_nonneg _
          positivity
        linarith
      · have h3 := h.2 he
        obtain ⟨hs, hc⟩ := mem_powersetCard.1 hB
        obtain ⟨hs', hc'⟩ := mem_powersetCard.1 hB'
        obtain ⟨x, rfl⟩ := card_eq_one.1 hc
        obtain ⟨y, rfl⟩ := card_eq_one.1 hc'
        rw [← hdg, ← hdg, (h3 x (hs (mem_singleton_self x))).1,
          (h3 y (hs' (mem_singleton_self y))).1]
  | succ n ih =>
    intro V v hr hv
    rcases (SS_nonneg (n := n + 1) (V := V) hv).eq_or_lt with h0 | hpos
    · obtain ⟨h1, h2⟩ := zero_case hv h0.symm
      refine ⟨by rw [h2, ← h0, MM_zero], fun _ B hB B' hB' => by rw [h1 B hB, h1 B' hB']⟩
    · have hlink : ∀ i ∈ V, KK n (V.erase i) (fun C => v (insert i C)) ≤
            MM n (#V - 1) (dg (n + 1) V v i) ∧
          (KK n (V.erase i) (fun C => v (insert i C)) = MM n (#V - 1) (dg (n + 1) V v i) →
            ∀ B ∈ (V.erase i).powersetCard (n + 1), ∀ B' ∈ (V.erase i).powersetCard (n + 1),
              v (insert i B) = v (insert i B')) := by
        intro i hi
        have h := ih (V.erase i) (fun C => v (insert i C)) (by rw [card_erase_of_mem hi]; omega)
          fun _ => hv _
        rw [card_erase_of_mem hi] at h
        exact h
      have hstep := fun i (hi : i ∈ V) => step_bound hi hr rfl hv (hlink i hi).1
      have h := sum_bounds hr hv hpos fun i hi => (hstep i hi).1
      have hV0 : (0 : ℝ) < (#V : ℝ) - ((n + 1 : ℕ) + 1) := by
        have : ((n + 1 + 2 : ℕ) : ℝ) ≤ (#V : ℝ) := by exact_mod_cast hr
        push_cast at this ⊢; linarith
      refine ⟨h.1.trans ?_, fun he => ?_⟩
      · have hM0 : 0 ≤ MM (n + 1) #V (SS (n + 1) V v) := by rw [MM]; positivity
        refine mul_le_of_le_one_right hM0 ?_
        have : 0 ≤ #V * (∑ i ∈ V,
            (dg (n + 1) V v i - ((n + 1 : ℕ) + 1) * SS (n + 1) V v / #V) ^ 2) /
          ((((n + 1 : ℕ) : ℝ) + 1) ^ 2 * (#V - ((n + 1 : ℕ) + 1)) * SS (n + 1) V v ^ 2) := by
          have : 0 ≤ ∑ i ∈ V, (dg (n + 1) V v i - ((n + 1 : ℕ) + 1) * SS (n + 1) V v / #V) ^ 2 :=
            sum_nonneg fun _ _ => sq_nonneg _
          positivity
        linarith
      · have h3 := h.2 he
        have hR0 : (0 : ℝ) < #V := by
          have := Nat.cast_nonneg (α := ℝ) (n + 1); linarith
        have hdlt : ∀ i ∈ V, dg (n + 1) V v i < SS (n + 1) V v := fun i hi => by
          rw [(h3 i hi).1, div_lt_iff₀ hR0]
          nlinarith
        -- all faces through `i` have the same value
        have hconst : ∀ i ∈ V, ∀ B ∈ V.powersetCard (n + 1 + 1), ∀ B' ∈ V.powersetCard (n + 1 + 1),
            i ∈ B → i ∈ B' → v B = v B' := by
          intro i hi B hB B' hB' hiB hiB'
          have h4 := (hlink i hi).2 ((hstep i hi).2 (h3 i hi).2 (hdlt i hi))
          have hmem : ∀ D ∈ V.powersetCard (n + 1 + 1), i ∈ D →
              D.erase i ∈ (V.erase i).powersetCard (n + 1) := fun D hD hiD => by
            obtain ⟨hs, hc⟩ := mem_powersetCard.1 hD
            exact mem_powersetCard.2 ⟨erase_subset_erase _ hs, by rw [card_erase_of_mem hiD, hc]; rfl⟩
          have h5 := h4 _ (hmem B hB hiB) _ (hmem B' hB' hiB')
          rwa [insert_erase hiB, insert_erase hiB'] at h5
        intro B hB B' hB'
        obtain ⟨hs, hc⟩ := mem_powersetCard.1 hB
        obtain ⟨hs', hc'⟩ := mem_powersetCard.1 hB'
        obtain ⟨x, hx⟩ := card_pos.1 (show 0 < #B by omega)
        obtain ⟨y, hy⟩ := card_pos.1 (show 0 < #B' by omega)
        have hxy : #({x, y} : Finset ι) ≤ n + 1 + 1 := (card_le_two).trans (by omega)
        have hxyV : ({x, y} : Finset ι) ⊆ V := by
          intro z hz
          rcases mem_insert.1 hz with rfl | hz
          · exact hs hx
          · rw [mem_singleton.1 hz]; exact hs' hy
        obtain ⟨D, hD1, hD2, hD3⟩ := exists_subsuperset_card_eq hxyV hxy (by omega)
        have hDm : D ∈ V.powersetCard (n + 1 + 1) := mem_powersetCard.2 ⟨hD2, hD3⟩
        exact (hconst x (hs hx) B hB D hDm hx (hD1 (by simp))).trans
          (hconst y (hs' hy) D hDm B' hB' (hD1 (by simp)) hy)

/-- The bound at every vertex, for every `n`. -/
lemma vertex_bounds {n : ℕ} {V : Finset ι} {v : Finset ι → ℝ} (hr : n + 2 ≤ #V)
    (hv : ∀ B, 0 ≤ v B) : ∀ i ∈ V, tt n V v i ≤ bd n #V (SS n V v) (dg n V v i) := by
  intro i hi
  cases n with
  | zero => exact (tt_zero hr hi).le
  | succ n =>
    refine (step_bound hi hr rfl hv ?_).1
    have h := (core n (V.erase i) (fun C => v (insert i C)) (by rw [card_erase_of_mem hi]; omega)
      fun _ => hv _).1
    rw [card_erase_of_mem hi] at h
    exact h

/-! ### The statement in the notation of the paper -/

/-- `K(u)`: the sum over the `k`-subsets `A` of `V` of the product of `u` over the
`(k-1)`-subsets of `A`. -/
noncomputable def cliqueSum (V : Finset ι) (k : ℕ) (u : Finset ι → ℝ) : ℝ :=
  ∑ A ∈ V.powersetCard k, ∏ B ∈ A.powersetCard (k - 1), u B

/-- `S(u)`: the sum of `u(B)^(k-1)` over the `(k-1)`-subsets `B` of `V`. -/
noncomputable def powerSum (V : Finset ι) (k : ℕ) (u : Finset ι → ℝ) : ℝ :=
  ∑ B ∈ V.powersetCard (k - 1), u B ^ (k - 1)

omit [DecidableEq ι] in
/-- Translation between `u` and `v = u ^ (n+1)` (extended by zero off the faces of `V`). -/
lemma translate (n : ℕ) (V : Finset ι) (u : Finset ι → ℝ)
    (hu : ∀ B ∈ V.powersetCard (n + 1), 0 ≤ u B) :
    ∃ v : Finset ι → ℝ, (∀ B, 0 ≤ v B) ∧ (∀ B ∈ V.powersetCard (n + 1), v B = u B ^ (n + 1)) ∧
      KK n V v = cliqueSum V (n + 2) u ∧ SS n V v = powerSum V (n + 2) u := by
  classical
  have hv : ∀ B ∈ V.powersetCard (n + 1),
      (if B ∈ V.powersetCard (n + 1) then u B ^ (n + 1) else 0) = u B ^ (n + 1) :=
    fun B hB => ite_eq_left hB
  refine ⟨fun B => if B ∈ V.powersetCard (n + 1) then u B ^ (n + 1) else 0, fun B => ?_, hv,
    ?_, sum_congr rfl hv⟩
  · dsimp only
    split_ifs with h
    · exact pow_nonneg (hu B h) _
    · exact le_rfl
  · refine sum_congr rfl fun A hA => prod_congr rfl fun B hB => ?_
    have hB' : B ∈ V.powersetCard (n + 1) :=
      mem_powersetCard.2 ⟨(mem_powersetCard.1 hB).1.trans (mem_powersetCard.1 hA).1,
        (mem_powersetCard.1 hB).2⟩
    beta_reduce
    rw [hv B hB', ← Real.rpow_natCast, ← Real.rpow_mul (hu B hB')]
    rw [show ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1)) = 1 by push_cast; field_simp, Real.rpow_one]

lemma root_form {r n : ℕ} (hr : n + 2 ≤ r) {K S : ℝ} (hK : 0 ≤ K) (hS : 0 ≤ S) :
    (MM n r S / r.choose (n + 2)) ^ (1 / ((n : ℝ) + 2)) =
        (S / r.choose (n + 1)) ^ (1 / ((n : ℝ) + 1)) ∧
      ((K / r.choose (n + 2)) ^ (1 / ((n : ℝ) + 2)) ≤
          (S / r.choose (n + 1)) ^ (1 / ((n : ℝ) + 1)) ↔ K ≤ MM n r S) ∧
      ((K / r.choose (n + 2)) ^ (1 / ((n : ℝ) + 2)) =
          (S / r.choose (n + 1)) ^ (1 / ((n : ℝ) + 1)) ↔ K = MM n r S) := by
  have hc2 : (0 : ℝ) < (r.choose (n + 2) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hc1 : (0 : ℝ) < (r.choose (n + 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hs : 0 ≤ S / (r.choose (n + 1) : ℝ) := by positivity
  have hM : 0 ≤ MM n r S := by rw [MM]; positivity
  have hp : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  have e : (MM n r S / r.choose (n + 2)) ^ (1 / ((n : ℝ) + 2)) =
      (S / r.choose (n + 1)) ^ (1 / ((n : ℝ) + 1)) := by
    rw [MM, mul_div_cancel_left₀ _ hc2.ne']
    set s := S / (r.choose (n + 1) : ℝ)
    have h1 : s * s ^ (1 / ((n : ℝ) + 1)) = s ^ (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
      rw [show ((n : ℝ) + 2) / ((n : ℝ) + 1) = 1 + 1 / ((n : ℝ) + 1) by field_simp; ring,
        Real.rpow_add_of_nonneg hs zero_le_one (by positivity), Real.rpow_one]
    rw [h1, ← Real.rpow_mul hs]
    congr 1; field_simp
  have hKd : 0 ≤ K / (r.choose (n + 2) : ℝ) := by positivity
  have hMd : 0 ≤ MM n r S / (r.choose (n + 2) : ℝ) := by positivity
  refine ⟨e, ?_, ?_⟩
  · rw [← e, Real.rpow_le_rpow_iff hKd hMd hp, div_le_div_iff_of_pos_right hc2]
  · rw [← e, Real.rpow_left_inj hKd hMd hp.ne', div_left_inj₀ hc2.ne']

/-- Snellman's inequality (Theorem 1 of the paper). -/
theorem maclaurin_le {V : Finset ι} {k : ℕ} (hk : 2 ≤ k) (hkV : k ≤ #V) {u : Finset ι → ℝ}
    (hu : ∀ B ∈ V.powersetCard (k - 1), 0 ≤ u B) :
    (cliqueSum V k u / (#V).choose k) ^ (1 / (k : ℝ)) ≤
      (powerSum V k u / (#V).choose (k - 1)) ^ (1 / ((k : ℝ) - 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hk1 : n + 2 - 1 = n + 1 := rfl
  rw [hk1] at hu ⊢
  obtain ⟨v, hv0, -, hKK, hSS⟩ := translate n V u hu
  have c1 : (((n + 2 : ℕ) : ℝ)) = (n : ℝ) + 2 := by push_cast; ring
  have c2 : ((n : ℝ) + 2) - 1 = (n : ℝ) + 1 := by ring
  rw [c1, c2, ← hKK, ← hSS, (root_form hkV (KK_nonneg hv0) (SS_nonneg hv0)).2.1]
  exact (core n V v hkV hv0).1

/-- **Equality cases of the Maclaurin inequality on the faces of a simplex.** For `r ≥ k ≥ 2` and
nonnegative weights `u` on the `(k-1)`-subsets of an `r`-set, equality holds if and only if `u` is
constant. -/
theorem equality_iff {V : Finset ι} {k : ℕ} (hk : 2 ≤ k) (hkV : k ≤ #V) {u : Finset ι → ℝ}
    (hu : ∀ B ∈ V.powersetCard (k - 1), 0 ≤ u B) :
    (cliqueSum V k u / (#V).choose k) ^ (1 / (k : ℝ)) =
        (powerSum V k u / (#V).choose (k - 1)) ^ (1 / ((k : ℝ) - 1)) ↔
      ∀ B ∈ V.powersetCard (k - 1), ∀ B' ∈ V.powersetCard (k - 1), u B = u B' := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hk1 : n + 2 - 1 = n + 1 := rfl
  rw [hk1] at hu ⊢
  obtain ⟨v, hv0, hvu, hKK, hSS⟩ := translate n V u hu
  have c1 : (((n + 2 : ℕ) : ℝ)) = (n : ℝ) + 2 := by push_cast; ring
  have c2 : ((n : ℝ) + 2) - 1 = (n : ℝ) + 1 := by ring
  rw [c1, c2, ← hKK, ← hSS, (root_form hkV (KK_nonneg hv0) (SS_nonneg hv0)).2.2]
  constructor
  · intro h B hB B' hB'
    have h1 := (core n V v hkV hv0).2 h B hB B' hB'
    rw [hvu B hB, hvu B' hB'] at h1
    exact (pow_left_inj₀ (hu B hB) (hu B' hB') (Nat.succ_ne_zero n)).1 h1
  · intro h
    obtain ⟨B₀, hB₀⟩ : (V.powersetCard (n + 1)).Nonempty := powersetCard_nonempty.2 (by omega)
    have hc1 : (0 : ℝ) < ((#V).choose (n + 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hv1 : ∀ B ∈ V.powersetCard (n + 1), v B = u B₀ ^ (n + 1) := fun B hB => by
      rw [hvu B hB, h B hB B₀ hB₀]
    have hS1 : SS n V v / (#V).choose (n + 1) = u B₀ ^ (n + 1) := by
      rw [SS, sum_congr rfl hv1, sum_const, card_powersetCard, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hc1.ne']
    have hroot : (u B₀ ^ (n + 1)) ^ (1 / ((n : ℝ) + 1)) = u B₀ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hu B₀ hB₀),
        show ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1)) = 1 by push_cast; field_simp, Real.rpow_one]
    rw [MM, hS1, hroot, KK]
    have : ∀ A ∈ V.powersetCard (n + 2),
        ∏ B ∈ A.powersetCard (n + 1), v B ^ (1 / ((n : ℝ) + 1)) = u B₀ ^ (n + 1) * u B₀ := by
      intro A hA
      have hA' := mem_powersetCard.1 hA
      have : ∀ B ∈ A.powersetCard (n + 1), v B ^ (1 / ((n : ℝ) + 1)) = u B₀ := fun B hB => by
        rw [hv1 B (mem_powersetCard.2 ⟨(mem_powersetCard.1 hB).1.trans hA'.1,
          (mem_powersetCard.1 hB).2⟩), hroot]
      rw [prod_congr rfl this, prod_const, card_powersetCard, hA'.2,
        Nat.choose_succ_self_right, pow_succ]
    rw [sum_congr rfl this, sum_const, card_powersetCard, nsmul_eq_mul]

/-- The part of `S(u)` carried by the faces through `i`. -/
noncomputable def vertexPart (V : Finset ι) (k : ℕ) (u : Finset ι → ℝ) (i : ι) : ℝ :=
  ∑ B ∈ V.powersetCard (k - 1) with i ∈ B, u B ^ (k - 1)

/-- **The inequality with a loss term.** The loss measures how far the vertex parts `d i` are
from their mean `(k-1) S / r`. -/
theorem maclaurin_with_loss {V : Finset ι} {k : ℕ} (hk : 2 ≤ k) (hkV : k ≤ #V)
    {u : Finset ι → ℝ} (hu : ∀ B ∈ V.powersetCard (k - 1), 0 ≤ u B) (hS : 0 < powerSum V k u) :
    cliqueSum V k u / (#V).choose k ≤
      (powerSum V k u / (#V).choose (k - 1)) ^ ((k : ℝ) / ((k : ℝ) - 1)) *
        (1 - #V * (∑ i ∈ V, (vertexPart V k u i - ((k : ℝ) - 1) * powerSum V k u / #V) ^ 2) /
          (((k : ℝ) - 1) ^ 2 * (#V - ((k : ℝ) - 1)) * powerSum V k u ^ 2)) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hk1 : n + 2 - 1 = n + 1 := rfl
  rw [hk1] at hu ⊢
  obtain ⟨v, hv0, hvu, hKK, hSS⟩ := translate n V u hu
  have c1 : (((n + 2 : ℕ) : ℝ)) = (n : ℝ) + 2 := by push_cast; ring
  have c2 : ((n : ℝ) + 2) - 1 = (n : ℝ) + 1 := by ring
  have hdeg : ∀ i ∈ V, vertexPart V (n + 2) u i = dg n V v i := by
    intro i hi
    have h1 : ∑ B ∈ V.powersetCard (n + 1) with i ∉ B, v B =
        ∑ B ∈ (V.erase i).powersetCard (n + 1), v B := by
      refine sum_congr ?_ fun _ _ => rfl
      ext B
      simp only [mem_filter, mem_powersetCard, subset_erase]
      tauto
    have h2 := sum_filter_add_sum_filter_not (V.powersetCard (n + 1)) (fun B => i ∈ B) v
    rw [h1, sum_avoid hi] at h2
    have h3 : vertexPart V (n + 2) u i = ∑ B ∈ V.powersetCard (n + 1) with i ∈ B, v B :=
      sum_congr rfl fun B hB => (hvu B (mem_filter.1 hB).1).symm
    rw [h3]
    have h4 : ∑ B ∈ V.powersetCard (n + 1), v B = SS n V v := rfl
    linarith
  have hc2 : (0 : ℝ) < ((#V).choose (n + 2) : ℝ) := by exact_mod_cast Nat.choose_pos hkV
  rw [← hSS] at hS
  have h := (sum_bounds hkV hv0 hS (vertex_bounds hkV hv0)).1
  rw [c1, c2, ← hKK, ← hSS, sum_congr rfl fun i hi => by rw [hdeg i hi], div_le_iff₀ hc2]
  refine h.trans (le_of_eq ?_)
  have hs : 0 ≤ SS n V v / ((#V).choose (n + 1) : ℝ) := by positivity
  have h1 : (SS n V v / (#V).choose (n + 1)) ^ (((n : ℝ) + 2) / ((n : ℝ) + 1)) =
      SS n V v / (#V).choose (n + 1) *
        (SS n V v / (#V).choose (n + 1)) ^ (1 / ((n : ℝ) + 1)) := by
    rw [show ((n : ℝ) + 2) / ((n : ℝ) + 1) = 1 + 1 / ((n : ℝ) + 1) by field_simp; ring,
      Real.rpow_add_of_nonneg hs zero_le_one (by positivity), Real.rpow_one]
  rw [h1, MM]; ring

end OAMD.FaceMaclaurin
