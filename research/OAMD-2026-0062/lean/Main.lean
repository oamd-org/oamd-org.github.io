import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The SSP coefficient of a general linear method of order two is at most `2 s`

`core` proves the bound for a method written as a convex combination of forward Euler steps, with time
measured in units of `2 / r`. `glm_ssp_bound` translates it to the usual coefficients `A, U, B, V`.
`rk_ssp_bound` is the known Runge-Kutta case. `midpoint_sharp` shows that the bound is attained.
-/

open Finset Matrix

namespace OAMD.SSPGLM

/-- Collapsing potential: monotone, slope at most two, flat on `[a - 1/2, a]` for every level `a`,
and never more than `|S|` below `2 y`. -/
lemma exists_potential (S : Finset ℝ) :
    ∃ G : ℝ → ℝ, Monotone G ∧ (∀ x y, x ≤ y → G y - G x ≤ 2 * (y - x)) ∧
      (∀ a ∈ S, G a = G (a - 1 / 2)) ∧ (∀ y, G y ≤ 2 * y) ∧ (∀ y, 2 * y - S.card ≤ G y) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun y => 2 * y, fun x y h => ?_, fun x y _ => ?_, by simp, fun y => le_rfl, fun y => ?_⟩
    · show 2 * x ≤ 2 * y
      linarith
    · show 2 * y - 2 * x ≤ 2 * (y - x)
      linarith
    · simp
  | insert a S ha ih =>
    obtain ⟨G, hm, hs, hf, hu, hl⟩ := ih
    have hsum : ∀ x y : ℝ, x ≤ y →
        (min y (a - 1 / 2) - min x (a - 1 / 2)) + (max y a - max x a) ≤ y - x := by
      intro x y hxy
      rcases le_total y (a - 1 / 2) with h1 | h1 <;> rcases le_total x (a - 1 / 2) with h2 | h2 <;>
        rcases le_total y a with h3 | h3 <;> rcases le_total x a with h4 | h4 <;>
        simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h1, h2, h3, h4] <;> linarith
    refine ⟨fun y => G (min y (a - 1 / 2)) + G (max y a) - G a, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y h
      have h1 := hm (min_le_min_right (a - 1 / 2) h)
      have h2 := hm (max_le_max_right a h)
      show G (min x (a - 1 / 2)) + G (max x a) - G a ≤ G (min y (a - 1 / 2)) + G (max y a) - G a
      linarith
    · intro x y h
      have h1 := hs _ _ (min_le_min_right (a - 1 / 2) h)
      have h2 := hs _ _ (max_le_max_right a h)
      have h3 := hsum x y h
      show G (min y (a - 1 / 2)) + G (max y a) - G a - (G (min x (a - 1 / 2)) + G (max x a) - G a) ≤ _
      linarith
    · intro b hb
      show G (min b (a - 1 / 2)) + G (max b a) - G a
        = G (min (b - 1 / 2) (a - 1 / 2)) + G (max (b - 1 / 2) a) - G a
      rcases Finset.mem_insert.1 hb with rfl | hb
      · have e1 : min b (b - 1 / 2) = b - 1 / 2 := min_eq_right (by linarith)
        have e2 : max (b - 1 / 2) b = b := max_eq_right (by linarith)
        rw [e1, e2, min_self, max_self]
      · have hb' := hf b hb
        rcases le_total b a with h | h
        · have e1 : min (b - 1 / 2) (a - 1 / 2) = b - 1 / 2 := min_eq_left (by linarith)
          have e2 : max (b - 1 / 2) a = a := max_eq_right (by linarith)
          rw [e1, e2, max_eq_right h]
          have h1 := hm (min_le_left b (a - 1 / 2))
          have h2 : G (b - 1 / 2) ≤ G (min b (a - 1 / 2)) := hm (le_min (by linarith) (by linarith))
          linarith
        · have e1 : min (b - 1 / 2) (a - 1 / 2) = a - 1 / 2 := min_eq_right (by linarith)
          have e2 : min b (a - 1 / 2) = a - 1 / 2 := min_eq_right (by linarith)
          rw [e1, e2, max_eq_left h]
          have h1 := hm (le_max_left (b - 1 / 2) a)
          have h2 : G (max (b - 1 / 2) a) ≤ G b := hm (max_le (by linarith) h)
          linarith
    · intro y
      show G (min y (a - 1 / 2)) + G (max y a) - G a ≤ 2 * y
      rcases le_total y (a - 1 / 2) with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]
        linarith [hu y]
      · rw [min_eq_right h]
        rcases le_total y a with h' | h'
        · rw [max_eq_right h']
          linarith [hu (a - 1 / 2)]
        · rw [max_eq_left h']
          linarith [hu y, hm (show a - 1 / 2 ≤ a by linarith)]
    · intro y
      rw [Finset.card_insert_of_notMem ha]
      push_cast
      show 2 * y - (S.card + 1) ≤ G (min y (a - 1 / 2)) + G (max y a) - G a
      rcases le_total y (a - 1 / 2) with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]
        linarith [hl y]
      · rw [min_eq_right h]
        rcases le_total y a with h' | h'
        · rw [max_eq_right h']
          linarith [hl y, hs _ _ h]
        · rw [max_eq_left h']
          linarith [hl y, hs _ _ (show a - 1 / 2 ≤ a by linarith)]

/-- The jump inequality used for each transition. -/
lemma jump {G : ℝ → ℝ} (hm : Monotone G) (hs : ∀ x y, x ≤ y → G y - G x ≤ 2 * (y - x))
    {a : ℝ} (ha : G a = G (a - 1 / 2)) (y : ℝ) : G a - G y ≤ (a - y) ^ 2 := by
  rcases le_total y (a - 1 / 2) with h | h
  · nlinarith [hs _ _ h, sq_nonneg (a - y - 1)]
  · nlinarith [hm h, sq_nonneg (a - y)]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Discrete minimum principle for `1 - q`, `q` substochastic with `1 - q` nonsingular. -/
lemma nonneg_of_super (q : ι → ι → ℝ) (hq : ∀ i j, 0 ≤ q i j) (hq1 : ∀ i, ∑ j, q i j ≤ 1)
    (z : ι → ℝ) (hz : ∀ i, z i = 1 + ∑ j, q i j * z j)
    (Y : ι → ℝ) (hY : ∀ i, ∑ j, q i j * Y j ≤ Y i) (i : ι) : 0 ≤ Y i := by
  have key : ∀ ε : ℝ, 0 < ε → ∀ i, 0 ≤ Y i + ε * z i := by
    intro ε hε i
    obtain ⟨p, -, hp⟩ := Finset.exists_min_image univ (fun i => Y i + ε * z i) ⟨i, mem_univ i⟩
    by_contra hneg
    push Not at hneg
    have hpneg : Y p + ε * z p < 0 := lt_of_le_of_lt (hp i (mem_univ i)) hneg
    have h1 : ∑ j, q p j * (Y p + ε * z p) ≤ ∑ j, q p j * (Y j + ε * z j) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hp j (mem_univ j)) (hq p j)
    have h2 : ∑ j, q p j * (Y j + ε * z j) = ∑ j, q p j * Y j + ε * ∑ j, q p j * z j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [← Finset.sum_mul] at h1
    have h3 := hY p
    have h4 := hz p
    have h5 : ε * z p = ε + ε * ∑ j, q p j * z j := by rw [h4]; ring
    nlinarith [hq1 p]
  by_contra hneg
  push Not at hneg
  have hpos : 0 < |z i| + 1 := by positivity
  have hk := key (-(Y i) / (2 * (|z i| + 1))) (div_pos (by linarith) (by linarith)) i
  have h1 : -(Y i) / (2 * (|z i| + 1)) * z i ≤ -(Y i) / (2 * (|z i| + 1)) * (|z i| + 1) :=
    mul_le_mul_of_nonneg_left (by linarith [le_abs_self (z i)]) (div_pos (by linarith) (by linarith)).le
  have h2 : -(Y i) / (2 * (|z i| + 1)) * (|z i| + 1) = -(Y i) / 2 := by
    field_simp
  linarith

/-- The bound in canonical (convex combination of Euler steps) form, time measured in units `2 / r`. -/
lemma core [Nonempty κ] (q : ι → ι → ℝ) (d : ι → κ → ℝ) (Q : κ → ι → ℝ) (D : κ → κ → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hd : ∀ i l, 0 ≤ d i l) (hQ : ∀ l j, 0 ≤ Q l j) (hD : ∀ l l', 0 ≤ D l l')
    (h1 : ∀ i, ∑ l, d i l + ∑ j, q i j = 1) (H1 : ∀ l, ∑ l', D l l' + ∑ j, Q l j = 1)
    (z : ι → ℝ) (hz : ∀ i, z i = 1 + ∑ j, q i j * z j)
    (T σ : κ → ℝ) (a v : ι → ℝ) (H : ℝ)
    (ha : ∀ i, a i - 1 / 2 = ∑ l, d i l * T l + ∑ j, q i j * a j)
    (hv : ∀ i, v i - a i + 1 / 2 = ∑ l, d i l * σ l + ∑ j, q i j * v j)
    (hT : ∀ l, T l + H = ∑ l', D l l' * T l' + ∑ j, Q l j * a j)
    (hσ : ∀ l, σ l + 2 * H * T l + H ^ 2 = ∑ l', D l l' * σ l' + ∑ j, Q l j * v j) :
    H ≤ Fintype.card ι := by
  classical
  obtain ⟨G, hm, hs, hf, hu, hl⟩ := exists_potential (univ.image a)
  have hcard : ((univ.image a).card : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast (Finset.card_image_le.trans (by simp))
  have hf' : ∀ i, G (a i) = G (a i - 1 / 2) := fun i => hf _ (mem_image_of_mem a (mem_univ i))
  obtain ⟨p, -, hp⟩ := Finset.exists_min_image univ (fun l => σ l - T l ^ 2 - T l) univ_nonempty
  set m := σ p - T p ^ 2 - T p with hmdef
  have hp' : ∀ l, m ≤ σ l - T l ^ 2 - T l := fun l => hp l (mem_univ l)
  -- the comparison function on the stages
  have hX : ∀ i, 0 ≤ v i - a i ^ 2 + a i - G (a i) - m := by
    apply nonneg_of_super q hq (fun i => ?_) z hz
    · intro i
      have e1 : ∑ l, d i l * (m + (2 * a i - 1) * T l + (G (a i) - a i ^ 2)) ≤ ∑ l, d i l * σ l := by
        refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (hd i l)
        nlinarith [jump hm hs (hf' i) (T l), hu (T l), hp' l]
      have e2 : ∑ j, q i j * ((v j - a j ^ 2 + a j - G (a j) - m) + (m + (2 * a i - 1) * a j
          + (G (a i) - a i ^ 2))) ≤ ∑ j, q i j * v j := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hq i j)
        nlinarith [jump hm hs (hf' i) (a j)]
      have e3 : ∑ l, d i l * (m + (2 * a i - 1) * T l + (G (a i) - a i ^ 2))
          = (m + (G (a i) - a i ^ 2)) * ∑ l, d i l + (2 * a i - 1) * ∑ l, d i l * T l := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      have e4 : ∑ j, q i j * ((v j - a j ^ 2 + a j - G (a j) - m) + (m + (2 * a i - 1) * a j
          + (G (a i) - a i ^ 2)))
          = ∑ j, q i j * (v j - a j ^ 2 + a j - G (a j) - m)
            + ((m + (G (a i) - a i ^ 2)) * ∑ j, q i j + (2 * a i - 1) * ∑ j, q i j * a j) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have e5 := h1 i
      have e6 := ha i
      have e7 := hv i
      have e8 : (m + (G (a i) - a i ^ 2)) * ∑ l, d i l + (m + (G (a i) - a i ^ 2)) * ∑ j, q i j
          = m + (G (a i) - a i ^ 2) := by rw [← mul_add, e5, mul_one]
      have e9 : (2 * a i - 1) * ∑ l, d i l * T l + (2 * a i - 1) * ∑ j, q i j * a j
          = (2 * a i - 1) * (a i - 1 / 2) := by rw [← mul_add, ← e6]
      nlinarith
    · have := Finset.sum_nonneg fun l (_ : l ∈ univ) => hd i l
      linarith [h1 i]
  -- the step that attains the minimum
  set N : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hNd
  have hN : 0 ≤ N := Nat.cast_nonneg _
  set x := T p + H with hx
  have e1 : ∑ l, D p l * (m - N - x ^ 2 + (2 * x + 1) * T l) ≤ ∑ l, D p l * σ l := by
    refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (hD p l)
    nlinarith [hp' l, sq_nonneg (T l - x)]
  have e2 : ∑ j, Q p j * (m - N - x ^ 2 + (2 * x + 1) * a j) ≤ ∑ j, Q p j * v j := by
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hQ p j)
    nlinarith [hX j, hl (a j), sq_nonneg (a j - x)]
  have e3 : ∑ l, D p l * (m - N - x ^ 2 + (2 * x + 1) * T l)
      = (m - N - x ^ 2) * ∑ l, D p l + (2 * x + 1) * ∑ l, D p l * T l := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have e4 : ∑ j, Q p j * (m - N - x ^ 2 + (2 * x + 1) * a j)
      = (m - N - x ^ 2) * ∑ j, Q p j + (2 * x + 1) * ∑ j, Q p j * a j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e5 : (m - N - x ^ 2) * ∑ l, D p l + (m - N - x ^ 2) * ∑ j, Q p j = m - N - x ^ 2 := by
    rw [← mul_add, H1 p, mul_one]
  have e6 : (2 * x + 1) * ∑ l, D p l * T l + (2 * x + 1) * ∑ j, Q p j * a j = (2 * x + 1) * x := by
    rw [← mul_add, ← hT p]
  have e7 := hσ p
  have e8 : σ p = m + T p + T p ^ 2 := by rw [hmdef]; ring
  have e9 : σ p + 2 * H * T p + H ^ 2 = m + T p + x ^ 2 := by rw [e8, hx]; ring
  have hfin : H ≤ N := by nlinarith
  exact hfin

/-- **Theorem.** An `s`-stage general linear method in Burrage-Butcher form `Y = U x + h A F(Y)`,
`x⁺ = V x + h B F(Y)`, of order at least two (abscissae `T`, second moments `σ`), that is a convex
combination of forward Euler steps of size `h / r`, has `r ≤ 2 s`. -/
theorem glm_ssp_bound {s k : ℕ} [NeZero k]
    (A : Matrix (Fin s) (Fin s) ℝ) (U : Matrix (Fin s) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin s) ℝ) (V : Matrix (Fin k) (Fin k) ℝ) (r : ℝ) (hr : 0 < r)
    (hU : U *ᵥ 1 = 1) (hV : V *ᵥ 1 = 1)
    (hdet : IsUnit (1 + r • A).det)
    (hP : ∀ i j, 0 ≤ (r • ((1 + r • A)⁻¹ * A)) i j)
    (hR : ∀ i l, 0 ≤ ((1 + r • A)⁻¹ * U) i l)
    (hQ : ∀ l j, 0 ≤ (r • (B * (1 + r • A)⁻¹)) l j)
    (hW : ∀ l l', 0 ≤ (V - r • (B * (1 + r • A)⁻¹ * U)) l l')
    (T σ : Fin k → ℝ)
    (order1 : V *ᵥ T + B *ᵥ 1 = T + 1)
    (order2 : V *ᵥ σ + (2 : ℝ) • (B *ᵥ (U *ᵥ T + A *ᵥ 1)) = σ + (2 : ℝ) • T + 1) :
    r ≤ 2 * s := by
  have : Nonempty (Fin k) := ⟨0⟩
  set N : Matrix (Fin s) (Fin s) ℝ := 1 + r • A with hNdef
  set c : Fin s → ℝ := U *ᵥ T + A *ᵥ 1 with hc
  set w : Fin s → ℝ := U *ᵥ σ + (2 : ℝ) • (A *ᵥ c) with hw
  clear_value w
  clear_value c
  have hinv : N⁻¹ * N = 1 := nonsing_inv_mul N hdet
  have solve : ∀ x y : Fin s → ℝ, N *ᵥ x = y → x = N⁻¹ *ᵥ y := by
    rintro x y rfl
    rw [mulVec_mulVec, hinv, one_mulVec]
  have hN : ∀ x : Fin s → ℝ, N *ᵥ x = x + r • (A *ᵥ x) := by
    intro x; rw [hNdef, add_mulVec, one_mulVec, smul_mulVec]
  have back : ∀ x : Fin s → ℝ, N⁻¹ *ᵥ (N *ᵥ x) = x := fun x => (solve x _ rfl).symm
  -- stage identities
  have s1 : (1 : Fin s → ℝ) = (N⁻¹ * U) *ᵥ 1 + (r • (N⁻¹ * A)) *ᵥ 1 := by
    have := back 1
    rw [hN, mulVec_add, mulVec_smul, mulVec_mulVec] at this
    rw [← mulVec_mulVec, hU, smul_mulVec]
    exact this.symm
  have s2 : c = (N⁻¹ * U) *ᵥ T + (r • (N⁻¹ * A)) *ᵥ (c + r⁻¹ • 1) := by
    have h : N *ᵥ c = U *ᵥ T + r • (A *ᵥ (c + r⁻¹ • 1)) := by
      rw [hN, mulVec_add, mulVec_smul, smul_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      nth_rewrite 1 [hc]
      rw [add_assoc, add_comm (A *ᵥ 1)]
    have := solve _ _ h
    rw [mulVec_add, mulVec_smul, mulVec_mulVec, mulVec_mulVec] at this
    rw [smul_mulVec]; exact this
  have s3 : w = (N⁻¹ * U) *ᵥ σ + (r • (N⁻¹ * A)) *ᵥ (w + (2 * r⁻¹) • c) := by
    have h : N *ᵥ w = U *ᵥ σ + r • (A *ᵥ (w + (2 * r⁻¹) • c)) := by
      rw [hN, mulVec_add, mulVec_smul, smul_add, smul_smul,
        show r * (2 * r⁻¹) = 2 by field_simp]
      nth_rewrite 1 [hw]
      rw [add_assoc, add_comm ((2 : ℝ) • (A *ᵥ c))]
    have := solve _ _ h
    rw [mulVec_add, mulVec_smul, mulVec_mulVec, mulVec_mulVec] at this
    rw [smul_mulVec]; exact this
  have s4 : N *ᵥ 1 = 1 + (r • (N⁻¹ * A)) *ᵥ (N *ᵥ 1) := by
    have h : N *ᵥ (N *ᵥ 1) = N *ᵥ 1 + r • (A *ᵥ (N *ᵥ 1)) := hN _
    have := solve _ _ h
    rw [mulVec_add, mulVec_smul, back, mulVec_mulVec] at this
    rw [smul_mulVec]; exact this
  -- output identities
  have out : ∀ (x : Fin k → ℝ) (y y' : Fin s → ℝ), N *ᵥ y' = y - U *ᵥ x →
      (V - r • (B * N⁻¹ * U)) *ᵥ x + (r • (B * N⁻¹)) *ᵥ y = V *ᵥ x + r • (B *ᵥ y') := by
    intro x y y' h
    have h' := solve _ _ h
    rw [h', sub_mulVec, smul_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      ← mulVec_mulVec, mulVec_sub, mulVec_sub, smul_sub]
    abel
  have o1 : (V - r • (B * N⁻¹ * U)) *ᵥ 1 + (r • (B * N⁻¹)) *ᵥ 1 = 1 := by
    rw [out 1 1 0 (by rw [hU]; simp), hV]; simp
  have o2 : (V - r • (B * N⁻¹ * U)) *ᵥ T + (r • (B * N⁻¹)) *ᵥ (c + r⁻¹ • 1) = T + 1 := by
    rw [out T _ (r⁻¹ • 1) ?_, mulVec_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, order1]
    rw [hN, mulVec_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, hc]
    abel
  have o3 : (V - r • (B * N⁻¹ * U)) *ᵥ σ + (r • (B * N⁻¹)) *ᵥ (w + (2 * r⁻¹) • c)
      = σ + (2 : ℝ) • T + 1 := by
    rw [out σ _ ((2 * r⁻¹) • c) ?_, mulVec_smul, smul_smul, show r * (2 * r⁻¹) = 2 by field_simp,
      order2]
    rw [hN, mulVec_smul, smul_smul, show r * (2 * r⁻¹) = 2 by field_simp, hw]
    abel
  have key := core (fun i j => (r • (N⁻¹ * A)) i j) (fun i l => (N⁻¹ * U) i l)
    (fun l j => (r • (B * N⁻¹)) l j) (fun l l' => (V - r • (B * N⁻¹ * U)) l l')
    hP hR hQ hW ?_ ?_ (N *ᵥ 1) ?_ (fun l => r / 2 * T l) (fun l => r ^ 2 / 4 * σ l)
    (fun i => r / 2 * (c i + r⁻¹)) (fun i => r ^ 2 / 4 * (w i + 2 * r⁻¹ * c i)) (r / 2) ?_ ?_ ?_ ?_
  · rw [Fintype.card_fin] at key; linarith
  · intro i
    have := congrFun s1 i
    simp only [mulVec, dotProduct, Pi.add_apply, Pi.one_apply, mul_one] at this
    exact this.symm
  · intro l
    have := congrFun o1 l
    simpa only [mulVec, dotProduct, Pi.add_apply, Pi.one_apply, mul_one] using this
  · intro i
    exact congrFun s4 i
  · intro i
    have := congrFun s2 i
    simp only [mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
      mul_one] at this ⊢
    have e : r / 2 * (c i + r⁻¹) - 1 / 2 = r / 2 * c i := by field_simp; ring
    rw [e, this, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
  · intro i
    have := congrFun s3 i
    simp only [mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    have e : r ^ 2 / 4 * (w i + 2 * r⁻¹ * c i) - r / 2 * (c i + r⁻¹) + 1 / 2 = r ^ 2 / 4 * w i := by
      field_simp; ring
    rw [e, this, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
  · intro l
    have := congrFun o2 l
    simp only [mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
      mul_one] at this ⊢
    have e : r / 2 * T l + r / 2 = r / 2 * (T l + 1) := by ring
    rw [e, ← this, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
  · intro l
    have := congrFun o3 l
    simp only [mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul] at this ⊢
    have e : r ^ 2 / 4 * σ l + 2 * (r / 2) * (r / 2 * T l) + (r / 2) ^ 2
        = r ^ 2 / 4 * (σ l + 2 * T l + 1) := by ring
    rw [e, ← this, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring

/-- Runge-Kutta methods are the case `k = 1`: the bound of Ketcheson, Macdonald and Gottlieb. -/
theorem rk_ssp_bound {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) (b : Fin s → ℝ) (r : ℝ) (hr : 0 < r)
    (hdet : IsUnit (1 + r • A).det)
    (hP : ∀ i j, 0 ≤ (r • ((1 + r • A)⁻¹ * A)) i j)
    (hR : ∀ i, 0 ≤ ((1 + r • A)⁻¹ *ᵥ 1) i)
    (hQ : ∀ j, 0 ≤ (r • (b ᵥ* (1 + r • A)⁻¹)) j)
    (hW : r * (b ᵥ* (1 + r • A)⁻¹ ⬝ᵥ 1) ≤ 1)
    (order1 : b ⬝ᵥ 1 = 1) (order2 : b ⬝ᵥ (A *ᵥ 1) = 1 / 2) : r ≤ 2 * s := by
  refine glm_ssp_bound (k := 1) A (Matrix.of fun _ _ => 1) (Matrix.of fun _ j => b j)
    (Matrix.of fun _ _ => 1) r hr ?_ ?_ hdet hP
    ?_ ?_ ?_ 0 0 ?_ ?_
  · ext i; simp [mulVec, dotProduct]
  · ext i; simp [mulVec, dotProduct]
  · intro i l
    have := hR i
    simp only [mulVec, dotProduct, Pi.one_apply] at this
    simpa only [Matrix.mul_apply, Matrix.of_apply] using this
  · intro l j
    have := hQ j
    simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    simpa only [Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, smul_eq_mul] using this
  · intro l l'
    have := hW
    simp only [vecMul, dotProduct, Pi.one_apply] at this
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, smul_eq_mul]
    linarith
  · ext l
    simpa [mulVec, dotProduct] using order1
  · ext l
    have h : (2 : ℝ) * (b ⬝ᵥ (A *ᵥ 1)) = 1 := by rw [order2]; norm_num
    simp only [mulVec_zero, zero_add, smul_zero, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
    exact h

/-! ### Sharpness: `s` steps of the implicit midpoint rule -/

/-- Coefficients of the iterated implicit midpoint rule. -/
noncomputable def midA (s : ℕ) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun i j => if j < i then 1 / (s : ℝ) else if i = j then 1 / (2 * s) else 0

/-- The inverse of `1 + 2 s A`. -/
noncomputable def midM (s : ℕ) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun i j => (if i = j then 1 / 2 else 0) - (if (i : ℕ) = j + 1 then 1 / 2 else 0)

lemma mid_entry {s : ℕ} (hs : 0 < s) (i j : Fin s) :
    (1 + (2 * s : ℝ) • midA s) i j = if j ≤ i then 2 else 0 := by
  have h0 : (s : ℝ) ≠ 0 := by positivity
  simp only [midA, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
  rcases lt_trichotomy j i with h | h | h
  · simp only [h.ne', h, h.le, ite_true, ite_false]; field_simp; ring
  · subst h; simp; field_simp; ring
  · simp only [h.ne, not_lt.2 h.le, not_le.2 h, ite_false]; ring

lemma mid_mul {s : ℕ} (hs : 0 < s) : (1 + (2 * s : ℝ) • midA s) * midM s = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [mid_entry hs]
  simp only [midM, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ x : Fin s, (if x ≤ i then (2 : ℝ) else 0) * (if x = j then 1 / 2 else 0)
      = if j ≤ i then 1 else 0 := by
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
    by_cases h : j ≤ i <;> simp [h]
  have h2 : ∑ x : Fin s, (if x ≤ i then (2 : ℝ) else 0) * (if (x : ℕ) = j + 1 then 1 / 2 else 0)
      = if j < i then 1 else 0 := by
    by_cases h : j < i
    · have hlt : (j : ℕ) + 1 < s := lt_of_le_of_lt (Fin.lt_def.1 h) i.2
      rw [Finset.sum_eq_single (⟨j + 1, hlt⟩ : Fin s)
        (fun b _ hb => by
          have hb' : ¬ (b : ℕ) = j + 1 := fun e => hb (Fin.ext e)
          simp only [hb', ite_false, mul_zero]) (by simp)]
      have : (⟨j + 1, hlt⟩ : Fin s) ≤ i := Fin.le_def.2 (Fin.lt_def.1 h)
      simp [this, h]
    · simp only [h, ite_false]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : (x : ℕ) = j + 1
      · have : ¬ x ≤ i := fun hle => h (Fin.lt_def.2 (by have := Fin.le_def.1 hle; omega))
        simp [this]
      · simp [hx]
  rw [h1, h2, Matrix.one_apply]
  rcases lt_trichotomy j i with h | h | h
  · simp [h, h.le, h.ne']
  · subst h; simp
  · simp [not_lt.2 h.le, not_le.2 h, h.ne]

/-- `s = n + 1` steps of the implicit midpoint rule satisfy every hypothesis with `r = 2 s`. -/
theorem midpoint_sharp (n : ℕ) :
    let s := n + 1
    let r : ℝ := 2 * (s : ℕ)
    let A := midA s
    let b : Fin s → ℝ := fun _ => 1 / (s : ℕ)
    0 < r ∧ IsUnit (1 + r • A).det ∧ (∀ i j, 0 ≤ (r • ((1 + r • A)⁻¹ * A)) i j) ∧
      (∀ i, 0 ≤ ((1 + r • A)⁻¹ *ᵥ 1) i) ∧ (∀ j, 0 ≤ (r • (b ᵥ* (1 + r • A)⁻¹)) j) ∧
      r * (b ᵥ* (1 + r • A)⁻¹ ⬝ᵥ 1) ≤ 1 ∧ b ⬝ᵥ 1 = 1 ∧ b ⬝ᵥ (A *ᵥ 1) = 1 / 2 := by
  intro s r A b
  have hs : 0 < s := Nat.succ_pos n
  have hsR : (0 : ℝ) < (s : ℕ) := Nat.cast_pos.2 hs
  have hr : 0 < r := by positivity
  have hent : ∀ i j, (1 + r • A) i j = if j ≤ i then 2 else 0 := mid_entry hs
  have hNM : (1 + r • A) * midM s = 1 := mid_mul hs
  have hdet : IsUnit (1 + r • A).det := isUnit_det_of_right_inverse hNM
  have hinv : (1 + r • A)⁻¹ = midM s := inv_eq_right_inv hNM
  have hMN : midM s * (1 + r • A) = 1 := by rw [← hinv]; exact nonsing_inv_mul _ hdet
  have hR : midM s *ᵥ 1 = fun i => if i = 0 then 1 / 2 else 0 := by
    have h : (1 + r • A) *ᵥ (fun i : Fin s => if i = 0 then (1 / 2 : ℝ) else 0) = 1 := by
      ext i
      simp only [mulVec, dotProduct]
      rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp), hent]
      simp
    rw [← h, mulVec_mulVec, hMN, one_mulVec]
  have hL : b ᵥ* midM s = fun j => if j = Fin.last n then 1 / r else 0 := by
    have h : (fun j : Fin s => if j = Fin.last n then 1 / r else 0) ᵥ* (1 + r • A) = b := by
      ext j
      simp only [vecMul, dotProduct]
      rw [Finset.sum_eq_single (Fin.last n) (fun b _ hb => by simp [hb]) (by simp), hent]
      simp only [Fin.le_last, ite_true]
      show 1 / (2 * ((s : ℕ) : ℝ)) * 2 = 1 / ((s : ℕ) : ℝ)
      field_simp
    rw [← h, vecMul_vecMul, hNM, vecMul_one]
  have hsym : ∀ i j, A i j + A j i = 1 / (s : ℕ) := by
    intro i j
    simp only [A, midA, Matrix.of_apply]
    rcases lt_trichotomy j i with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · subst h; simp; field_simp; norm_num
    · simp [h, h.ne, not_lt.2 h.le]
  refine ⟨hr, hdet, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have h : r • ((1 + r • A)⁻¹ * A) = 1 - midM s := by
      have h' : r • A = (1 + r • A) - 1 := by abel
      rw [hinv, ← Matrix.mul_smul, h', Matrix.mul_sub, hMN, mul_one]
    rw [h]
    simp only [Matrix.sub_apply, Matrix.one_apply, midM, Matrix.of_apply]
    split_ifs <;> norm_num
  · intro i
    rw [hinv, hR]
    show (0 : ℝ) ≤ if i = 0 then 1 / 2 else 0
    split_ifs <;> norm_num
  · intro j
    rw [hinv, hL]
    show (0 : ℝ) ≤ r * if j = Fin.last n then 1 / r else 0
    split_ifs
    · positivity
    · simp
  · rw [hinv, hL]
    simp only [dotProduct, Pi.one_apply, mul_one]
    rw [Finset.sum_eq_single (Fin.last n) (fun b _ hb => by simp [hb]) (by simp)]
    simp only [ite_true]
    rw [mul_one_div, div_self hr.ne']
  · simp only [dotProduct, b, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · have h : ∑ i, ∑ j, A i j = (s : ℕ) / 2 := by
      have h1 : ∑ i, ∑ j, A i j = ∑ i, ∑ j, A j i := Finset.sum_comm
      have h2 : ∑ i, ∑ j, A i j + ∑ i, ∑ j, A j i = (s : ℕ) := by
        rw [← Finset.sum_add_distrib]
        simp_rw [← Finset.sum_add_distrib, hsym]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      linarith
    simp only [dotProduct, mulVec, b, Pi.one_apply, mul_one]
    rw [← Finset.mul_sum, h]
    field_simp

end OAMD.SSPGLM
