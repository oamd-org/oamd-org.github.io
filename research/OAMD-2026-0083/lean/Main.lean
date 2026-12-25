import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.OrderOfElement

/-!
# When can the entropy of a sum exceed the entropy of a difference?

`X, Y` are independent with the same finitely supported law `p` on an abelian group `G`.
`sumLaw p` and `diffLaw p` are the laws of `X + Y` and `X - Y`, and `entropy` is Shannon entropy
(natural logarithm). `SumCanExceed G` says that some such law has `H(X - Y) < H(X + Y)`.

* `sumCanExceed_iff`: this happens exactly when `G` is not an elementary abelian two-group and does
  not have exactly three elements.
* `zmod_iff`: the cyclic groups. `m = 4` is the smallest modulus (`ZMod 0` is the group of integers).
* `int_five`: five integers are enough.
* `three_le_support`, `z4_three`: over all abelian groups the smallest number of atoms is three.
-/

open Real

namespace OAMD.SumDiff

/-- `y log y - y + 1 - (y-1)^2/2` is antitone on the positive half-line. -/
lemma aux_antitone :
    AntitoneOn (fun y : ℝ => y * log y - y + 1 - (y - 1) ^ 2 / 2) (Set.Ioi 0) := by
  have hd : ∀ y ∈ Set.Ioi (0:ℝ),
      HasDerivAt (fun y : ℝ => y * log y - y + 1 - (y - 1) ^ 2 / 2) (log y - (y - 1)) y := by
    intro y hy
    have hy0 : y ≠ 0 := ne_of_gt hy
    have h1 := ((hasDerivAt_id y).mul (hasDerivAt_log hy0))
    have h2 := (((h1.sub (hasDerivAt_id y)).add_const (1:ℝ)).sub
      ((((hasDerivAt_id y).sub_const (1:ℝ)).pow 2).div_const 2))
    convert h2 using 1
    · rfl
    · have e : y * y⁻¹ = 1 := mul_inv_cancel₀ hy0
      simp only [id, e]
      norm_num
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · exact fun y hy => (hd y hy).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ioi] at hy
    exact (hd y hy).differentiableAt.differentiableWithinAt
  · intro y hy
    rw [interior_Ioi] at hy
    rw [(hd y hy).deriv]
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < y from hy)]

/-- `(y-1)²/2` is a lower bound for `y log y - y + 1` on `[0, 1]`. -/
lemma low {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : (y - 1) ^ 2 / 2 ≤ y * log y - y + 1 := by
  rcases h0.eq_or_lt with rfl | hy
  · norm_num
  · have := aux_antitone (show y ∈ Set.Ioi (0:ℝ) from hy) (show (1:ℝ) ∈ Set.Ioi (0:ℝ) by simp) h1
    simp at this
    linarith

/-- `(y-1)²/2` is an upper bound for `y log y - y + 1` on `[1, ∞)`. -/
lemma high {y : ℝ} (h1 : 1 ≤ y) : y * log y - y + 1 ≤ (y - 1) ^ 2 / 2 := by
  have := aux_antitone (show (1:ℝ) ∈ Set.Ioi (0:ℝ) by simp)
    (show y ∈ Set.Ioi (0:ℝ) from lt_of_lt_of_le one_pos h1) h1
  simp at this
  linarith

/-- The bound `log y ≥ 2 (y - 1) / (y + 1)` for `y ≥ 1`. -/
lemma log_bound {y : ℝ} (h1 : 1 ≤ y) : 2 * (y - 1) ≤ (y + 1) * log y := by
  have hd : ∀ y ∈ Set.Ioi (0:ℝ),
      HasDerivAt (fun y : ℝ => (y + 1) * log y - 2 * (y - 1)) (log y + (y + 1) * y⁻¹ - 2) y := by
    intro y hy
    have hy0 : y ≠ 0 := ne_of_gt hy
    have h := ((((hasDerivAt_id y).add_const (1:ℝ)).mul (hasDerivAt_log hy0)).sub
      (((hasDerivAt_id y).sub_const (1:ℝ)).const_mul 2))
    convert h using 1
    · rfl
    · simp only [id]
      ring
  have hm : MonotoneOn (fun y : ℝ => (y + 1) * log y - 2 * (y - 1)) (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact fun y hy => (hd y hy).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ioi] at hy
      exact (hd y hy).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ioi] at hy
      rw [(hd y hy).deriv]
      have hy0 : (0:ℝ) < y := hy
      have := one_sub_inv_le_log_of_pos hy0
      have h2 : (y + 1) * y⁻¹ = 1 + y⁻¹ := by field_simp
      rw [h2]; linarith
  have := hm (show (1:ℝ) ∈ Set.Ioi (0:ℝ) by simp)
    (show y ∈ Set.Ioi (0:ℝ) from lt_of_lt_of_le one_pos h1) h1
  simp at this
  linarith

/-- `(y log y - y + 1) / (y - 1)²` decreases on `(1, ∞)`. -/
lemma ratio_antitone :
    AntitoneOn (fun y : ℝ => (y * log y - y + 1) / (y - 1) ^ 2) (Set.Ioi 1) := by
  have hd : ∀ y ∈ Set.Ioi (1:ℝ),
      HasDerivAt (fun y : ℝ => (y * log y - y + 1) / (y - 1) ^ 2)
        ((log y * (y - 1) ^ 2 - (y * log y - y + 1) * (2 * (y - 1))) / ((y - 1) ^ 2) ^ 2) y := by
    intro y hy
    have hy1 : (1:ℝ) < y := hy
    have hy0 : y ≠ 0 := by linarith
    have h1 := (((hasDerivAt_id y).mul (hasDerivAt_log hy0)).sub (hasDerivAt_id y)).add_const (1:ℝ)
    have h2 := ((hasDerivAt_id y).sub_const (1:ℝ)).pow 2
    have hne : (y - 1) ^ 2 ≠ 0 := by have : y - 1 ≠ 0 := by linarith
                                     positivity
    have h := h1.div h2 (by simpa using hne)
    convert h using 1
    · rfl
    · have e : y * y⁻¹ = 1 := mul_inv_cancel₀ hy0
      simp only [id, e, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
      norm_num
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 1)
  · exact fun y hy => (hd y hy).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ioi] at hy
    exact (hd y hy).differentiableAt.differentiableWithinAt
  · intro y hy
    rw [interior_Ioi] at hy
    rw [(hd y hy).deriv]
    have hy1 : (1:ℝ) < y := hy
    have hb := log_bound hy1.le
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    have : log y * (y - 1) ^ 2 - (y * log y - y + 1) * (2 * (y - 1))
        = -((y - 1) * ((y + 1) * log y - 2 * (y - 1))) := by ring
    rw [this]
    have : 0 ≤ (y - 1) * ((y + 1) * log y - 2 * (y - 1)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith

/-- The Hermite comparison at a double node `1` and a simple node `z`. -/
lemma key {y z : ℝ} (h0 : 0 ≤ y) (hyz : y ≤ z) (hz : 1 < z) :
    (z * log z - z + 1) * (y - 1) ^ 2 ≤ (y * log y - y + 1) * (z - 1) ^ 2 := by
  rcases le_or_gt y 1 with hy | hy
  · have a := low h0 hy
    have b := high hz.le
    calc (z * log z - z + 1) * (y - 1) ^ 2 ≤ (z - 1) ^ 2 / 2 * (y - 1) ^ 2 := by gcongr
      _ = (y - 1) ^ 2 / 2 * (z - 1) ^ 2 := by ring
      _ ≤ _ := by gcongr
  · have h := ratio_antitone (show y ∈ Set.Ioi (1:ℝ) from hy) (show z ∈ Set.Ioi (1:ℝ) from hz) hyz
    have p1 : 0 < (y - 1) ^ 2 := by have : 0 < y - 1 := by linarith
                                    positivity
    have p2 : 0 < (z - 1) ^ 2 := by have : 0 < z - 1 := by linarith
                                    positivity
    simp only at h
    rwa [div_le_div_iff₀ p2 p1] at h

/-- The comparison `key`, scaled to a double node `q` and a simple node `S`. -/
lemma key' {q S x : ℝ} (hq : 0 < q) (hS : q < S) (h0 : 0 ≤ x) (hx : x ≤ S) :
    (S * log S - S * log q - S + q) * (x - q) ^ 2 ≤ (x * log x - x * log q - x + q) * (S - q) ^ 2 := by
  have hSp : 0 < S := hq.trans hS
  have h := key (y := x / q) (z := S / q) (by positivity) (by gcongr) (by rwa [one_lt_div hq])
  have e : ∀ t : ℝ, 0 ≤ t → t / q * log (t / q) - t / q + 1 = (t * log t - t * log q - t + q) / q := by
    intro t ht
    rcases ht.eq_or_lt with rfl | ht
    · simp [hq.ne']
    · rw [log_div ht.ne' hq.ne']; field_simp
  rw [e x h0, e S hSp.le] at h
  have e2 : ∀ t : ℝ, (t / q - 1) ^ 2 = (t - q) ^ 2 / q ^ 2 := by intro t; field_simp
  rw [e2, e2, div_mul_div_comm, div_mul_div_comm] at h
  exact (div_le_div_iff_of_pos_right (by positivity)).1 h

/-- Three nonnegative numbers with the same sum and the same sum of squares as `S, q, q`. -/
lemma three {q S x y z : ℝ} (hq : 0 < q) (hS : q < S) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z)
    (hx : x ≤ S) (hy : y ≤ S) (hz : z ≤ S) (h1 : x + y + z = S + 2 * q)
    (h2 : x ^ 2 + y ^ 2 + z ^ 2 = S ^ 2 + 2 * q ^ 2) :
    S * log S + 2 * (q * log q) ≤ x * log x + y * log y + z * log z := by
  have a := key' hq hS hx0 hx
  have b := key' hq hS hy0 hy
  have c := key' hq hS hz0 hz
  have e : (x - q) ^ 2 + (y - q) ^ 2 + (z - q) ^ 2 = (S - q) ^ 2 := by nlinarith
  have hp : 0 < (S - q) ^ 2 := by have : 0 < S - q := by linarith
                                  positivity
  have s : (S * log S - S * log q - S + q) * (S - q) ^ 2 ≤
      ((x * log x - x * log q - x + q) + (y * log y - y * log q - y + q)
        + (z * log z - z * log q - z + q)) * (S - q) ^ 2 := by
    rw [← e] at a b c ⊢
    nlinarith
  have s' := le_of_mul_le_mul_right s hp
  have hl : (x + y + z) * log q = (S + 2 * q) * log q := by rw [h1]
  nlinarith

/-- The real inequality behind the group with three elements. -/
lemma z3_real {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a ^ 2 + b ^ 2 + c ^ 2) * log (a ^ 2 + b ^ 2 + c ^ 2)
      + 2 * ((a * b + b * c + c * a) * log (a * b + b * c + c * a)) ≤
    (a ^ 2 + 2 * (b * c)) * log (a ^ 2 + 2 * (b * c))
      + (b ^ 2 + 2 * (c * a)) * log (b ^ 2 + 2 * (c * a))
      + (c ^ 2 + 2 * (a * b)) * log (c ^ 2 + 2 * (a * b)) := by
  have hab := mul_nonneg ha hb
  have hbc := mul_nonneg hb hc
  have hca := mul_nonneg hc ha
  have hq0 : 0 ≤ a * b + b * c + c * a := by positivity
  have hle : a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  rcases hq0.eq_or_lt with h | hq
  · have e1 : a * b = 0 := by linarith
    have e2 : b * c = 0 := by linarith
    have e3 : c * a = 0 := by linarith
    rw [e1, e2, e3]
    rcases mul_eq_zero.1 e1 with rfl | rfl
    · rcases mul_eq_zero.1 e2 with rfl | rfl <;> simp
    · rcases mul_eq_zero.1 e3 with rfl | rfl <;> simp
  · rcases hle.eq_or_lt with h | hS
    · have h' : (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 0 := by nlinarith
      have h1 : a - b = 0 := by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
      have h2 : b - c = 0 := by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
      have h1 : a = b := by linarith
      have h2 : b = c := by linarith
      subst h1; subst h2
      apply le_of_eq; ring_nf
    · refine three hq hS (by positivity) (by positivity) (by positivity) ?_ ?_ ?_ (by ring) (by ring)
      · nlinarith [sq_nonneg (b - c)]
      · nlinarith [sq_nonneg (c - a)]
      · nlinarith [sq_nonneg (a - b)]

noncomputable section

variable {G : Type*} [AddCommGroup G]

/-- The law of `X + Y` when `X, Y` are independent with law `p`. -/
def sumLaw (p : G →₀ ℝ) : G →₀ ℝ :=
  p.sum fun x a => p.sum fun y b => Finsupp.single (x + y) (a * b)

/-- The law of `X - Y` when `X, Y` are independent with law `p`. -/
def diffLaw (p : G →₀ ℝ) : G →₀ ℝ :=
  p.sum fun x a => p.sum fun y b => Finsupp.single (x - y) (a * b)

/-- Shannon entropy (natural logarithm). -/
def entropy (r : G →₀ ℝ) : ℝ := r.sum fun _ a => -(a * log a)

/-- A finitely supported probability law. -/
def IsLaw (p : G →₀ ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ (p.sum fun _ a => a) = 1

variable (G) in
/-- Some finitely supported i.i.d. pair has `H(X - Y) < H(X + Y)`. -/
def SumCanExceed : Prop := ∃ p : G →₀ ℝ, IsLaw p ∧ entropy (diffLaw p) < entropy (sumLaw p)

omit [AddCommGroup G] in
/-- Summing an additive function over a finite combination of point masses. -/
lemma sum_comb {n M : Type*} [Fintype n] [AddCommMonoid M] (x : n → G) (w : n → ℝ)
    (h : G → ℝ → M) (h0 : ∀ a, h a 0 = 0) (hadd : ∀ a s t, h a (s + t) = h a s + h a t) :
    (∑ i, Finsupp.single (x i) (w i)).sum h = ∑ i, h (x i) (w i) := by
  rw [Finsupp.sum_finsetSum _ _ _ h0 hadd]
  exact Finset.sum_congr rfl fun i _ => Finsupp.sum_single_index (h0 _)

omit [AddCommGroup G] in
/-- The law of `f(X, Y)` for a law that is a finite combination of point masses. -/
lemma law_comb {n : Type*} [Fintype n] (x : n → G) (w : n → ℝ) (f : G → G → G) :
    ((∑ i, Finsupp.single (x i) (w i)).sum fun a s =>
      (∑ i, Finsupp.single (x i) (w i)).sum fun b t => Finsupp.single (f a b) (s * t))
      = ∑ ij : n × n, Finsupp.single (f (x ij.1) (x ij.2)) (w ij.1 * w ij.2) := by
  rw [sum_comb x w (fun a s => (∑ i, Finsupp.single (x i) (w i)).sum
    fun b t => Finsupp.single (f a b) (s * t)), Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact sum_comb x w (fun b t => Finsupp.single (f (x i) b) (w i * t)) (by simp)
      (by intro a s t; rw [mul_add, Finsupp.single_add])
  · intro a; simp
  · intro a s t
    simp only [add_mul, Finsupp.single_add]
    exact Finsupp.sum_add

omit [AddCommGroup G] in
/-- Entropy of a combination of point masses whose places are the values of an injective map. -/
lemma entropy_eval {ι K : Type*} [Fintype ι] [DecidableEq K] (φ : K → G)
    (S : Finset K) (hφ : Set.InjOn φ (S : Set K)) (z : ι → K) (hz : ∀ i, z i ∈ S) (r : ι → ℝ) :
    entropy (∑ i, Finsupp.single (φ (z i)) (r i)) =
      ∑ u ∈ S, -((∑ i, if z i = u then r i else 0) * log (∑ i, if z i = u then r i else 0)) := by
  classical
  set f := ∑ i, Finsupp.single (φ (z i)) (r i) with hf
  have hval : ∀ u ∈ S, f (φ u) = ∑ i, if z i = u then r i else 0 := by
    intro u hu
    rw [hf, _root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.single_apply]
    by_cases h : z i = u
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hφ (hz i) hu h'.symm))]
  have hsupp : f.support ⊆ S.image φ := by
    intro g hg
    by_contra hn
    apply Finsupp.mem_support_iff.1 hg
    rw [hf, _root_.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finsupp.single_apply, ite_eq_right]
    rintro rfl
    exact hn (Finset.mem_image_of_mem _ (hz i))
  unfold entropy
  rw [Finsupp.sum_of_support_subset f hsupp _ (by intros; simp),
    Finset.sum_image (fun a ha b hb h => hφ ha hb h)]
  exact Finset.sum_congr rfl fun u hu => by rw [hval u hu]

/-- Total weight of the indices with `z i = u`. -/
def cnt {ι K : Type*} [Fintype ι] [DecidableEq K] (z : ι → K) (w : ι → ℕ) (u : K) : ℕ :=
  ∑ i, if z i = u then w i else 0

/-- The integer `∏ c(u)^c(u)`; larger means smaller entropy. -/
def cost {ι K : Type*} [Fintype ι] [DecidableEq K] (z : ι → K) (w : ι → ℕ) (S : Finset K) : ℕ :=
  ∏ u ∈ S, cnt z w u ^ cnt z w u

omit [AddCommGroup G] in
/-- The same for integer weights with total `M`. -/
lemma entropy_nat {ι K : Type*} [Fintype ι] [DecidableEq K] (φ : K → G)
    (S : Finset K) (hφ : Set.InjOn φ (S : Set K)) (z : ι → K) (hz : ∀ i, z i ∈ S)
    (w : ι → ℕ) (M : ℕ) (hM : 0 < M) (hw : ∑ i, w i = M) :
    entropy (∑ i, Finsupp.single (φ (z i)) ((w i : ℝ) / M)) =
      log M - log (cost z w S : ℝ) / M := by
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  rw [entropy_eval φ S hφ z hz]
  have hc : ∀ u, (∑ i, if z i = u then (w i : ℝ) / M else 0) = (cnt z w u : ℝ) / M := by
    intro u
    unfold cnt
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have ht : ∑ u ∈ S, cnt z w u = M := by
    unfold cnt
    rw [Finset.sum_comm, ← hw]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (hz i)]
  have hterm : ∀ u, -((cnt z w u : ℝ) / M * log ((cnt z w u : ℝ) / M)) =
      (cnt z w u : ℝ) * (log M / M) - (cnt z w u : ℝ) * log (cnt z w u) / M := by
    intro u
    rcases Nat.eq_zero_or_pos (cnt z w u) with h | h
    · simp [h]
    · have : (0:ℝ) < cnt z w u := by exact_mod_cast h
      rw [log_div this.ne' hMr.ne']; field_simp; ring
  have hlog : log (cost z w S : ℝ) = ∑ u ∈ S, (cnt z w u : ℝ) * log (cnt z w u) := by
    unfold cost
    push_cast
    rw [log_prod]
    · exact Finset.sum_congr rfl fun u _ => by rw [log_pow]
    · intro u _
      rcases Nat.eq_zero_or_pos (cnt z w u) with h | h
      · simp [h]
      · have : (0:ℝ) < cnt z w u := by exact_mod_cast h
        positivity
  simp only [hc, hterm]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← hlog]
  have : (∑ u ∈ S, (cnt z w u : ℝ)) = M := by exact_mod_cast ht
  rw [this]
  field_simp

/-- An integer inequality `∏ S^S < ∏ D^D` gives a law with `H(X - Y) < H(X + Y)` in every group
that receives a homomorphism injective on the sums and on the differences. -/
theorem witness {n K : Type*} [Fintype n] [AddCommGroup K] [DecidableEq K] (φ : K →+ G)
    (x : n → K) (w : n → ℕ) (T : ℕ) (hT : ∑ i, w i = T) (h0 : 0 < T) (S D : Finset K)
    (hS : ∀ ij : n × n, x ij.1 + x ij.2 ∈ S) (hD : ∀ ij : n × n, x ij.1 - x ij.2 ∈ D)
    (iS : Set.InjOn φ (S : Set K)) (iD : Set.InjOn φ (D : Set K))
    (h : cost (fun ij : n × n => x ij.1 + x ij.2) (fun ij => w ij.1 * w ij.2) S <
      cost (fun ij : n × n => x ij.1 - x ij.2) (fun ij => w ij.1 * w ij.2) D) :
    ∃ p : G →₀ ℝ, (IsLaw p ∧ entropy (diffLaw p) < entropy (sumLaw p)) ∧
      ∀ g ∈ p.support, ∃ i, φ (x i) = g := by
  have hTr : (0:ℝ) < T := by exact_mod_cast h0
  have hM : 0 < T * T := Nat.mul_pos h0 h0
  have hw : ∑ ij : n × n, w ij.1 * w ij.2 = T * T := by
    rw [Fintype.sum_prod_type, ← hT, Finset.sum_mul_sum]
  have hr : ∀ ij : n × n, ((w ij.1 : ℝ) / T) * ((w ij.2 : ℝ) / T) =
      ((w ij.1 * w ij.2 : ℕ) : ℝ) / ((T * T : ℕ) : ℝ) := by
    intro ij; push_cast; field_simp
  refine ⟨∑ i, Finsupp.single (φ (x i)) ((w i : ℝ) / T), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro g
    rw [_root_.sum_apply]
    refine Finset.sum_nonneg fun i _ => ?_
    classical
    rw [Finsupp.single_apply]
    split_ifs
    · positivity
    · exact le_rfl
  · rw [sum_comb (fun i => φ (x i)) _ (fun _ a => a) (by simp) (by simp), ← Finset.sum_div]
    rw [div_eq_one_iff_eq hTr.ne']
    exact_mod_cast hT
  · unfold diffLaw sumLaw
    rw [law_comb (fun i => φ (x i)) _ (fun a b => a - b),
      law_comb (fun i => φ (x i)) _ (fun a b => a + b)]
    simp only [hr, ← map_add, ← map_sub]
    rw [entropy_nat φ S iS (fun ij : n × n => x ij.1 + x ij.2) hS (fun ij => w ij.1 * w ij.2) _ hM hw,
      entropy_nat φ D iD (fun ij : n × n => x ij.1 - x ij.2) hD (fun ij => w ij.1 * w ij.2) _ hM hw]
    have hpos : 0 < cost (fun ij : n × n => x ij.1 + x ij.2) (fun ij => w ij.1 * w ij.2) S := by
      unfold cost
      refine Finset.prod_pos fun u _ => ?_
      rcases Nat.eq_zero_or_pos (cnt (fun ij : n × n => x ij.1 + x ij.2)
        (fun ij => w ij.1 * w ij.2) u) with h | h
      · simp [h]
      · positivity
    have hl := log_lt_log (by exact_mod_cast hpos)
      (show ((cost (fun ij : n × n => x ij.1 + x ij.2) (fun ij => w ij.1 * w ij.2) S : ℕ) : ℝ) <
        ((cost (fun ij : n × n => x ij.1 - x ij.2) (fun ij => w ij.1 * w ij.2) D : ℕ) : ℝ) by
        exact_mod_cast h)
    have hMr : (0:ℝ) < ((T * T : ℕ) : ℝ) := by exact_mod_cast hM
    have := div_lt_div_of_pos_right hl hMr
    linarith
  · intro g hg
    by_contra hn
    push Not at hn
    apply Finsupp.mem_support_iff.1 hg
    classical
    rw [_root_.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finsupp.single_apply, ite_eq_right (fun e => hn i e.symm)]

lemma SumCanExceed.of {P : G → Prop} (h : ∃ p : G →₀ ℝ,
    (IsLaw p ∧ entropy (diffLaw p) < entropy (sumLaw p)) ∧ ∀ g ∈ p.support, P g) :
    SumCanExceed G := by
  obtain ⟨p, hp, -⟩ := h
  exact ⟨p, hp⟩

/-- Five points of the integers, weights `3,3,1,4,1` out of `12`. -/
theorem of_int (φ : ℤ →+ G) (iS : Set.InjOn φ ((Finset.Icc 0 10 : Finset ℤ) : Set ℤ))
    (iD : Set.InjOn φ ((Finset.Icc (-5) 5 : Finset ℤ) : Set ℤ)) : SumCanExceed G :=
  .of <| witness φ (![0, 1, 3, 4, 5] : Fin 5 → ℤ) ![3, 3, 1, 4, 1] 12 (by decide) (by decide)
    (Finset.Icc 0 10) (Finset.Icc (-5) 5) (by decide) (by decide) iS iD (by decide +kernel)

theorem of_z4 (φ : ZMod 4 →+ G) (h : Function.Injective φ) : SumCanExceed G :=
  .of <| witness φ (![1, 2, 3] : Fin 3 → ZMod 4) ![1, 3, 2] 6 (by decide) (by decide)
    Finset.univ Finset.univ (by simp) (by simp) h.injOn h.injOn (by decide +kernel)

theorem of_z5 (φ : ZMod 5 →+ G) (h : Function.Injective φ) : SumCanExceed G :=
  .of <| witness φ (![0, 1, 2, 3, 4] : Fin 5 → ZMod 5) ![1, 1, 2, 7, 5] 16 (by decide) (by decide)
    Finset.univ Finset.univ (by simp) (by simp) h.injOn h.injOn (by decide +kernel)

theorem of_z6 (φ : ZMod 6 →+ G) (h : Function.Injective φ) : SumCanExceed G :=
  .of <| witness φ (![0, 1, 2, 3] : Fin 4 → ZMod 6) ![1, 3, 2, 2] 8 (by decide) (by decide)
    Finset.univ Finset.univ (by simp) (by simp) h.injOn h.injOn (by decide +kernel)

theorem of_z7 (φ : ZMod 7 →+ G) (h : Function.Injective φ) : SumCanExceed G :=
  .of <| witness φ (![0, 1, 2, 4] : Fin 4 → ZMod 7) ![5, 1, 3, 7] 16 (by decide) (by decide)
    Finset.univ Finset.univ (by simp) (by simp) h.injOn h.injOn (by decide +kernel)

theorem of_z8 (φ : ZMod 8 →+ G) (h : Function.Injective φ) : SumCanExceed G :=
  .of <| witness φ (![0, 1, 3, 4, 5] : Fin 5 → ZMod 8) ![3, 3, 1, 4, 1] 12 (by decide) (by decide)
    Finset.univ Finset.univ (by simp) (by simp) h.injOn h.injOn (by decide +kernel)

theorem of_z9 (φ : ZMod 9 →+ G) (h : Function.Injective φ) : SumCanExceed G :=
  .of <| witness φ (![0, 1, 3, 4, 5] : Fin 5 → ZMod 9) ![3, 3, 1, 4, 1] 12 (by decide) (by decide)
    Finset.univ Finset.univ (by simp) (by simp) h.injOn h.injOn (by decide +kernel)

theorem of_z10 (φ : ZMod 10 →+ G) (h : Function.Injective φ) : SumCanExceed G :=
  .of <| witness φ (![0, 1, 3, 4, 5] : Fin 5 → ZMod 10) ![3, 3, 1, 4, 1] 12 (by decide) (by decide)
    Finset.univ Finset.univ (by simp) (by simp) h.injOn h.injOn (by decide +kernel)

/-- The elementary abelian group of order nine: seven points, weights out of `21`. -/
theorem of_z33 (φ : ZMod 3 × ZMod 3 →+ G) (h : Function.Injective φ) : SumCanExceed G :=
  .of <| witness φ (![(0, 0), (1, 0), (0, 1), (1, 1), (2, 1), (1, 2), (2, 2)] : Fin 7 → ZMod 3 × ZMod 3)
    ![2, 1, 1, 8, 2, 2, 5] 21 (by decide) (by decide)
    Finset.univ Finset.univ (by simp) (by simp) h.injOn h.injOn (by decide +kernel)


lemma z3sum (f : ZMod 3 → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 := Fin.sum_univ_three f

lemma z3add (w : ZMod 3 → ℝ) (u : ZMod 3) :
    (∑ ij : ZMod 3 × ZMod 3, if ij.1 + ij.2 = u then w ij.1 * w ij.2 else 0) =
      w 0 * w (u - 0) + w 1 * w (u - 1) + w 2 * w (u - 2) := by
  rw [Fintype.sum_prod_type]
  have : ∀ i, (∑ j, if i + j = u then w i * w j else 0) = w i * w (u - i) := by
    intro i
    rw [Finset.sum_eq_single (u - i)]
    · simp
    · intro b _ hb
      rw [ite_eq_right]
      intro h
      exact hb (by rw [← h]; abel)
    · simp
  simp only [this]
  exact z3sum _

lemma z3sub (w : ZMod 3 → ℝ) (u : ZMod 3) :
    (∑ ij : ZMod 3 × ZMod 3, if ij.1 - ij.2 = u then w ij.1 * w ij.2 else 0) =
      w 0 * w (0 - u) + w 1 * w (1 - u) + w 2 * w (2 - u) := by
  rw [Fintype.sum_prod_type]
  have : ∀ i, (∑ j, if i - j = u then w i * w j else 0) = w i * w (i - u) := by
    intro i
    rw [Finset.sum_eq_single (i - u)]
    · simp
    · intro b _ hb
      rw [ite_eq_right]
      intro h
      exact hb (by rw [← h]; abel)
    · simp
  simp only [this]
  exact z3sum _

/-- In a group with three elements `H(X + Y) ≤ H(X - Y)` (Theorem 1 of Abbe, Li and Madiman). -/
theorem not_of_card_three (hcard : Nat.card G = 3) : ¬ SumCanExceed G := by
  rintro ⟨p, ⟨hp, -⟩, hlt⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcyc : IsAddCyclic G := isAddCyclic_of_prime_card hcard
  let e : ZMod 3 ≃+ G :=
    (ZMod.ringEquivCongr hcard.symm).toAddEquiv.trans (zmodAddCyclicAddEquiv hcyc)
  have hpe : p = ∑ i : ZMod 3, Finsupp.single (e i) (p (e i)) := by
    classical
    ext g
    rw [_root_.sum_apply, Finset.sum_eq_single (e.symm g)]
    · simp
    · intro b _ hb
      rw [Finsupp.single_apply, ite_eq_right]
      intro h
      exact hb (by rw [h]; simp)
    · simp
  obtain ⟨w, hw0, hpw⟩ : ∃ w : ZMod 3 → ℝ, (∀ i, 0 ≤ w i) ∧
      p = ∑ i, Finsupp.single ((e : ZMod 3 →+ G) i) (w i) :=
    ⟨fun i => p (e i), fun i => hp _, hpe⟩
  rw [hpw] at hlt
  unfold diffLaw sumLaw at hlt
  rw [law_comb (fun i => (e : ZMod 3 →+ G) i) w (fun a b => a - b),
    law_comb (fun i => (e : ZMod 3 →+ G) i) w (fun a b => a + b)] at hlt
  simp only [← map_add, ← map_sub] at hlt
  have hinj : Function.Injective (e : ZMod 3 →+ G) := e.injective
  rw [entropy_eval (e : ZMod 3 →+ G) Finset.univ hinj.injOn
      (fun ij : ZMod 3 × ZMod 3 => ij.1 - ij.2) (by simp) (fun ij => w ij.1 * w ij.2),
    entropy_eval (e : ZMod 3 →+ G) Finset.univ hinj.injOn
      (fun ij : ZMod 3 × ZMod 3 => ij.1 + ij.2) (by simp) (fun ij => w ij.1 * w ij.2)] at hlt
  simp only [z3add, z3sub] at hlt
  rw [z3sum, z3sum] at hlt
  have a0 : w 0 * w (0 - 0) + w 1 * w (0 - 1) + w 2 * w (0 - 2) = w 0 ^ 2 + 2 * (w 1 * w 2) := by
    show w 0 * w 0 + w 1 * w 2 + w 2 * w 1 = _
    ring
  have a1 : w 0 * w (1 - 0) + w 1 * w (1 - 1) + w 2 * w (1 - 2) = w 2 ^ 2 + 2 * (w 0 * w 1) := by
    show w 0 * w 1 + w 1 * w 0 + w 2 * w 2 = _
    ring
  have a2 : w 0 * w (2 - 0) + w 1 * w (2 - 1) + w 2 * w (2 - 2) = w 1 ^ 2 + 2 * (w 2 * w 0) := by
    show w 0 * w 2 + w 1 * w 1 + w 2 * w 0 = _
    ring
  have d0 : w 0 * w (0 - 0) + w 1 * w (1 - 0) + w 2 * w (2 - 0) = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
    show w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = _
    ring
  have d1 : w 0 * w (0 - 1) + w 1 * w (1 - 1) + w 2 * w (2 - 1) =
      w 0 * w 1 + w 1 * w 2 + w 2 * w 0 := by
    show w 0 * w 2 + w 1 * w 0 + w 2 * w 1 = _
    ring
  have d2 : w 0 * w (0 - 2) + w 1 * w (1 - 2) + w 2 * w (2 - 2) =
      w 0 * w 1 + w 1 * w 2 + w 2 * w 0 := by
    show w 0 * w 1 + w 1 * w 2 + w 2 * w 0 = _
    ring
  rw [a0, a1, a2, d0, d1, d2] at hlt
  have := z3_real (hw0 0) (hw0 1) (hw0 2)
  linarith

/-- If `2G = 0`, then `X + Y` and `X - Y` have the same law. -/
theorem not_of_two (h : ∀ g : G, g + g = 0) : ¬ SumCanExceed G := by
  rintro ⟨p, -, hlt⟩
  have e : ∀ x y : G, x - y = x + y := fun x y => by
    rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_left (h y)]
  have : diffLaw p = sumLaw p := by
    unfold diffLaw sumLaw
    simp only [e]
  rw [this] at hlt
  exact lt_irrefl _ hlt

/-- An element of order `m` gives an embedding of `ZMod m`. -/
lemma exists_lift (g : G) (m : ℕ) (hm : addOrderOf g = m) :
    ∃ φ : ZMod m →+ G, Function.Injective φ ∧ φ 1 = g := by
  have h0 : zmultiplesHom G g m = 0 := by
    rw [zmultiplesHom_apply, natCast_zsmul, ← hm, addOrderOf_nsmul_eq_zero]
  refine ⟨ZMod.lift m ⟨zmultiplesHom G g, h0⟩, ?_, ?_⟩
  · rw [ZMod.lift_injective]
    intro k hk
    have hk' : k • g = 0 := by simpa using hk
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← hm]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.2 hk'
  · have := ZMod.lift_coe m ⟨zmultiplesHom G g, h0⟩ 1
    simpa using this

/-- Groups with an element of infinite order or of order at least four. -/
theorem of_order (g : G) (h : addOrderOf g = 0 ∨ 4 ≤ addOrderOf g) : SumCanExceed G := by
  by_cases h11 : addOrderOf g = 0 ∨ 11 ≤ addOrderOf g
  · have key : ∀ a b : ℤ, |a - b| < 11 → zmultiplesHom G g a = zmultiplesHom G g b → a = b := by
      intro a b hab e
      rw [zmultiplesHom_apply, zmultiplesHom_apply] at e
      have e' : (a - b) • g = 0 := by rw [sub_zsmul, e, add_neg_cancel]
      have hd := addOrderOf_dvd_iff_zsmul_eq_zero.2 e'
      rcases h11 with h0 | h1
      · rw [h0] at hd
        have : a - b = 0 := by simpa using hd
        linarith
      · have : a - b = 0 := Int.eq_zero_of_abs_lt_dvd hd
          (lt_of_lt_of_le hab (by exact_mod_cast h1))
        linarith
    refine of_int (zmultiplesHom G g) ?_ ?_
    · intro a ha b hb e
      simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
      exact key a b (by rw [abs_lt]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]) e
    · intro a ha b hb e
      simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
      exact key a b (by rw [abs_lt]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]) e
  · push Not at h11
    have h4 : 4 ≤ addOrderOf g := h.resolve_left h11.1
    obtain ⟨m, hm⟩ : ∃ m, addOrderOf g = m := ⟨_, rfl⟩
    obtain ⟨φ, hφ, -⟩ := exists_lift g m hm
    have hm4 : 4 ≤ m := hm ▸ h4
    have hm11 : m < 11 := hm ▸ h11.2
    clear hm
    interval_cases m
    · exact of_z4 φ hφ
    · exact of_z5 φ hφ
    · exact of_z6 φ hφ
    · exact of_z7 φ hφ
    · exact of_z8 φ hφ
    · exact of_z9 φ hφ
    · exact of_z10 φ hφ

/-- Groups in which all orders are at most three. -/
theorem of_small_orders (hord : ∀ g : G, addOrderOf g = 1 ∨ addOrderOf g = 2 ∨ addOrderOf g = 3)
    (h2 : ¬ ∀ g : G, g + g = 0) (h3 : Nat.card G ≠ 3) : SumCanExceed G := by
  have hsm : ∀ g : G, addOrderOf g • g = 0 := addOrderOf_nsmul_eq_zero
  push Not at h2
  obtain ⟨g, hg⟩ := h2
  have hg3 : addOrderOf g = 3 := by
    rcases hord g with h | h | h
    · exact absurd (by rw [AddMonoid.addOrderOf_eq_one_iff.1 h, add_zero]) hg
    · have := hsm g
      rw [h, two_nsmul] at this
      exact absurd this hg
    · exact h
  have g3 : g + g + g = 0 := by
    have := hsm g
    rwa [hg3, show 3 = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul] at this
  have all3 : ∀ h : G, h ≠ 0 → addOrderOf h = 3 := by
    intro h h0
    rcases hord h with e | e | e
    · exact absurd (AddMonoid.addOrderOf_eq_one_iff.1 e) h0
    · exfalso
      have hh : h + h = 0 := by
        have := hsm h
        rwa [e, two_nsmul] at this
      have ex := hsm (g + h)
      have two : g + h + (g + h) = g + g := by
        have : g + h + (g + h) = g + g + (h + h) := by abel
        rw [this, hh, add_zero]
      rcases hord (g + h) with f | f | f
      · rw [f, one_nsmul] at ex
        rw [ex, add_zero] at two
        exact hg two.symm
      · rw [f, two_nsmul, two] at ex
        exact hg ex
      · rw [f, show 3 = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul, two, ← add_assoc, g3,
          zero_add] at ex
        exact h0 ex
    · exact e
  obtain ⟨φ, hφ, hφ1⟩ := exists_lift g 3 hg3
  have hr : ∀ c : ZMod 3, φ c = 0 ∨ φ c = g ∨ φ c = g + g := by
    intro c
    have : c = 0 ∨ c = 1 ∨ c = 1 + 1 := by revert c; decide
    rcases this with rfl | rfl | rfl
    · left; simp
    · right; left; exact hφ1
    · right; right; rw [map_add, hφ1]
  obtain ⟨h, hh⟩ : ∃ h : G, ∀ c, φ c ≠ h := by
    by_contra hn
    push Not at hn
    apply h3
    rw [← Nat.card_congr (Equiv.ofBijective φ ⟨hφ, hn⟩), Nat.card_zmod]
  have hh0 : h ≠ 0 := fun e => hh 0 (by simp [e])
  obtain ⟨ψ, hψ, hψ1⟩ := exists_lift h 3 (all3 h hh0)
  refine of_z33 (φ.coprod ψ) ?_
  rw [injective_iff_map_eq_zero]
  rintro ⟨a, b⟩ hab
  rw [AddMonoidHom.coprod_apply] at hab
  have hb : b = 0 ∨ b = 1 ∨ b = -1 := by clear hab; revert b; decide
  rcases hb with rfl | rfl | rfl
  · rw [map_zero, add_zero] at hab
    have : a = 0 := hφ (by rw [hab, map_zero])
    rw [this]; rfl
  · rw [hψ1] at hab
    exact absurd (by rw [map_neg]; exact neg_eq_of_add_eq_zero_right hab) (hh (-a))
  · rw [map_neg, hψ1] at hab
    exact absurd (add_neg_eq_zero.1 hab) (hh a)

/-- **Main theorem.** In an abelian group `G` the entropy of a sum of two i.i.d. variables can
exceed the entropy of their difference if and only if `G` is not an elementary abelian
two-group and does not have exactly three elements. -/
theorem sumCanExceed_iff : SumCanExceed G ↔ ¬ (∀ g : G, g + g = 0) ∧ Nat.card G ≠ 3 := by
  constructor
  · intro h
    exact ⟨fun h2 => not_of_two h2 h, fun h3 => not_of_card_three h3 h⟩
  · rintro ⟨h2, h3⟩
    by_cases H : ∃ g : G, addOrderOf g = 0 ∨ 4 ≤ addOrderOf g
    · obtain ⟨g, hg⟩ := H
      exact of_order g hg
    · push Not at H
      exact of_small_orders (fun g => by have := H g; omega) h2 h3

/-- The cyclic groups: `m = 4` is the smallest modulus (`m = 0` is the group of integers). -/
theorem zmod_iff (m : ℕ) : SumCanExceed (ZMod m) ↔ m = 0 ∨ 4 ≤ m := by
  rw [sumCanExceed_iff, Nat.card_zmod]
  constructor
  · rintro ⟨h2, h3⟩
    by_contra hn
    have : m = 1 ∨ m = 2 := by omega
    rcases this with rfl | rfl
    · exact h2 (by decide)
    · exact h2 (by decide)
  · intro h
    refine ⟨fun h2 => ?_, by omega⟩
    have h1 : ((2 : ℕ) : ZMod m) = 0 := by
      have := h2 1
      push_cast
      rw [← this]; norm_num
    rw [ZMod.natCast_eq_zero_iff] at h1
    rcases h with rfl | h
    · simp at h1
    · exact absurd (Nat.le_of_dvd (by norm_num) h1) (by omega)

/-- Five integers are enough. -/
theorem int_five : ∃ p : ℤ →₀ ℝ, IsLaw p ∧ p.support ⊆ {0, 1, 3, 4, 5} ∧
    entropy (diffLaw p) < entropy (sumLaw p) := by
  obtain ⟨p, ⟨hp, hlt⟩, hs⟩ := witness (AddMonoidHom.id ℤ) (![0, 1, 3, 4, 5] : Fin 5 → ℤ)
    ![3, 3, 1, 4, 1] 12 (by decide) (by decide) (Finset.Icc 0 10) (Finset.Icc (-5) 5)
    (by decide) (by decide) Function.injective_id.injOn Function.injective_id.injOn
    (by decide +kernel)
  refine ⟨p, hp, fun g hg => ?_, hlt⟩
  obtain ⟨i, rfl⟩ := hs g hg
  fin_cases i <;> simp

/-! ### Two values never suffice -/

lemma fin2sum {M : Type*} [AddCommMonoid M] (f : Fin 2 × Fin 2 → M) :
    ∑ ij, f ij = (f (0, 0) + f (0, 1)) + (f (1, 0) + f (1, 1)) := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]

/-- In every abelian group a law on two points has `H(X + Y) ≤ H(X - Y)`. -/
theorem two_points (x y : G) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    entropy (sumLaw (Finsupp.single x a + Finsupp.single y b)) ≤
      entropy (diffLaw (Finsupp.single x a + Finsupp.single y b)) := by
  classical
  have hp : Finsupp.single x a + Finsupp.single y b =
      ∑ i : Fin 2, Finsupp.single ((![x, y] : Fin 2 → G) i) ((![a, b] : Fin 2 → ℝ) i) := by
    simp [Fin.sum_univ_two]
  rw [hp]
  unfold sumLaw diffLaw
  rw [law_comb _ _ (fun a b => a - b), law_comb _ _ (fun a b => a + b)]
  by_cases h2 : (y - x) + (y - x) = 0
  · -- the two laws are translates of each other
    have hxy : y + y = x + x := by
      have : y + y = (y - x) + (y - x) + (x + x) := by abel
      rw [this, h2, zero_add]
    have hyx : y - x = x - y := by
      have : y - x = (y - x) + (y - x) + (x - y) := by abel
      rw [this, h2, zero_add]
    let z : Fin 2 × Fin 2 → G := fun ij => ![x, y] ij.1 - ![x, y] ij.2
    have hz : ∀ ij : Fin 2 × Fin 2, (![x, y] : Fin 2 → G) ij.1 + ![x, y] ij.2 = (x + x) + z ij := by
      rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp only [z] <;> simp
      · rw [← hyx]; abel
      · abel
      · exact hxy
    simp only [hz]
    rw [entropy_eval (fun g => (x + x) + g) (Finset.univ.image z)
        (fun u _ v _ h => add_left_cancel h) z (by simp),
      entropy_eval (fun g : G => g) (Finset.univ.image z) (fun u _ v _ h => h) z (by simp)]
  · have h1 : y - x ≠ 0 := fun h => h2 (by rw [h, add_zero])
    have hS : ∀ ij : Fin 2 × Fin 2, (![x, y] : Fin 2 → G) ij.1 + ![x, y] ij.2 =
        (![x + x, x + y, y + y] : Fin 3 → G) ((![![0, 1], ![1, 2]] : Fin 2 → Fin 2 → Fin 3) ij.1 ij.2) := by
      rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [add_comm]
    have hD : ∀ ij : Fin 2 × Fin 2, (![x, y] : Fin 2 → G) ij.1 - ![x, y] ij.2 =
        (![0, x - y, y - x] : Fin 3 → G) ((![![0, 1], ![2, 0]] : Fin 2 → Fin 2 → Fin 3) ij.1 ij.2) := by
      rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp
    simp only [hS, hD]
    have e1 : x + x ≠ x + y := fun h => h1 (by rw [add_left_cancel h]; exact sub_self _)
    have e2 : x + y ≠ y + y := fun h => h1 (by rw [add_right_cancel h]; exact sub_self _)
    have e3 : x + x ≠ y + y := fun h => h2 (by
      have : y - x + (y - x) = (y + y) - (x + x) := by abel
      rw [this, h, sub_self])
    have d1 : (0 : G) ≠ x - y := fun h => h1 (by rw [← neg_sub, ← h, neg_zero])
    have d2 : (0 : G) ≠ y - x := fun h => h1 h.symm
    have d3 : x - y ≠ y - x := fun h => h2 (by
      have : y - x + (y - x) = (y - x) - (x - y) := by abel
      rw [this, h, sub_self])
    have iS : Function.Injective (![x + x, x + y, y + y] : Fin 3 → G) := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    have iD : Function.Injective (![0, x - y, y - x] : Fin 3 → G) := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    rw [entropy_eval _ Finset.univ iS.injOn
        (fun ij : Fin 2 × Fin 2 => (![![0, 1], ![1, 2]] : Fin 2 → Fin 2 → Fin 3) ij.1 ij.2) (by simp),
      entropy_eval _ Finset.univ iD.injOn
        (fun ij : Fin 2 × Fin 2 => (![![0, 1], ![2, 0]] : Fin 2 → Fin 2 → Fin 3) ij.1 ij.2) (by simp)]
    simp only [fin2sum, Fin.sum_univ_three]
    have := z3_real ha hb le_rfl
    simp [-Real.log_pow] at this ⊢
    ring_nf at this ⊢
    linarith

/-- A law whose sum entropy exceeds its difference entropy has at least three atoms. -/
theorem three_le_support {p : G →₀ ℝ} (hp : ∀ x, 0 ≤ p x)
    (h : entropy (diffLaw p) < entropy (sumLaw p)) : 3 ≤ p.support.card := by
  classical
  by_contra hc
  have h2 : p.support.card ≤ 2 := by omega
  have key : ∃ x y : G, p = Finsupp.single x (p x) + Finsupp.single y (p y) ∨
      p = Finsupp.single x (p x) + Finsupp.single y 0 := by
    rcases Nat.lt_or_ge p.support.card 2 with h1 | h1
    · obtain ⟨x, hx⟩ := Finsupp.card_support_le_one'.1 (by omega : p.support.card ≤ 1)
      obtain ⟨b, rfl⟩ := hx
      exact ⟨x, x, Or.inr (by simp)⟩
    · obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.1 (le_antisymm h2 h1)
      refine ⟨x, y, Or.inl ?_⟩
      ext g
      by_cases hg : g ∈ p.support
      · rw [hs, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl
        · simp [hxy]
        · simp [hxy.symm]
      · have h0 : p g = 0 := Finsupp.notMem_support_iff.1 hg
        rw [hs, Finset.mem_insert, Finset.mem_singleton, not_or] at hg
        simp [h0, hg.1, hg.2]
  obtain ⟨x, y, e | e⟩ := key
  · have := two_points x y (p x) (p y) (hp x) (hp y)
    rw [← e] at this
    exact absurd h (not_lt.2 this)
  · have := two_points x y (p x) 0 (hp x) le_rfl
    rw [← e] at this
    exact absurd h (not_lt.2 this)

/-- Three atoms are enough in the cyclic group of order four. -/
theorem z4_three : ∃ p : ZMod 4 →₀ ℝ, IsLaw p ∧ p.support.card = 3 ∧
    entropy (diffLaw p) < entropy (sumLaw p) := by
  obtain ⟨p, ⟨hp, hlt⟩, hs⟩ := witness (AddMonoidHom.id (ZMod 4)) (![1, 2, 3] : Fin 3 → ZMod 4)
    ![1, 3, 2] 6 (by decide) (by decide) Finset.univ Finset.univ (by simp) (by simp)
    Function.injective_id.injOn Function.injective_id.injOn (by decide +kernel)
  refine ⟨p, hp, le_antisymm ?_ (three_le_support hp.1 hlt), hlt⟩
  have : p.support ⊆ ({1, 2, 3} : Finset (ZMod 4)) := by
    intro g hg
    obtain ⟨i, rfl⟩ := hs g hg
    fin_cases i <;> simp
  exact (Finset.card_le_card this).trans (by decide)

end

end OAMD.SumDiff
