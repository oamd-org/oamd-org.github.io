import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exact worst-case regret of follow the leader

Follow the leader plays in round `t` a point `x t` that minimises the sum of the earlier losses.
For convex `M`-Lipschitz losses on a convex set of diameter at most `D`, the largest regret after `n`
rounds is `M D V n`, where `V n = ∑_{k<n} √((k+2)/(2(k+1)))` adds up the heights of the regular
simplices of side 1 in dimensions `1, …, n`.

* `averages`: averages of the losses over the later points of the run.
* `centroid_sum`: distances to the centroid of the earlier points, for points of mutual distance `≤ D`.
* `regret_le`: the upper bound, in every real inner product space.
* `simplex_run`: a run on a regular simplex with linear losses, with a parameter that breaks ties.
* `exact_regret`, `unique_leaders`, `V_bounds`: the main statements.
-/

open scoped RealInnerProductSpace
open Finset

namespace OAMD.FTL
noncomputable section

/-! ### Averages over the later points -/

/-- Removing a point where `φ` is smallest does not lower the average. -/
lemma avg_insert {S : Finset ℕ} (hS : S.Nonempty) {a : ℕ} (ha : a ∉ S) {φ : ℕ → ℝ}
    (h : ∀ j ∈ S, φ a ≤ φ j) :
    (∑ j ∈ insert a S, φ j) / ((insert a S).card : ℝ) ≤ (∑ j ∈ S, φ j) / (S.card : ℝ) := by
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have h1 : (S.card : ℝ) * φ a ≤ ∑ j ∈ S, φ j := by
    have := Finset.card_nsmul_le_sum S φ (φ a) h
    simpa [nsmul_eq_mul] using this
  rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, div_le_div_iff₀ (by positivity) hc]
  push_cast
  nlinarith

lemma Ioc_eq_insert {t n : ℕ} (h : t + 1 ≤ n) : Ioc t n = insert (t + 1) (Ioc (t + 1) n) := by
  ext j; simp only [mem_Ioc, mem_insert]; omega

variable {X : Type*}

/-- The key inequality: `q t` minimises the sum of the losses before round `t` among the later
points `q (t+1), …, q n`. Then the averages over the later points add up to at most the total at `q n`. -/
lemma averages {n : ℕ} (f : ℕ → X → ℝ) (q : ℕ → X)
    (h : ∀ t, t < n → ∀ j ∈ Ioc t n, ∑ s ∈ range t, f s (q t) ≤ ∑ s ∈ range t, f s (q j)) :
    ∀ t, t < n → ∑ s ∈ range (t + 1), (∑ j ∈ Ioc s n, f s (q j)) / ((Ioc s n).card : ℝ)
      ≤ (∑ j ∈ Ioc t n, ∑ s ∈ range (t + 1), f s (q j)) / ((Ioc t n).card : ℝ) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have ih := ih (by omega)
    rw [Finset.sum_range_succ]
    have hne : (Ioc (t + 1) n).Nonempty := ⟨n, by simp only [mem_Ioc]; omega⟩
    have h1 := avg_insert hne (a := t + 1) (φ := fun j => ∑ s ∈ range (t + 1), f s (q j)) (by simp)
      (h (t + 1) ht)
    beta_reduce at h1
    rw [← Ioc_eq_insert (by omega : t + 1 ≤ n)] at h1
    have e : ∑ j ∈ Ioc (t + 1) n, ∑ s ∈ range (t + 1 + 1), f s (q j)
        = ∑ j ∈ Ioc (t + 1) n, ∑ s ∈ range (t + 1), f s (q j) + ∑ j ∈ Ioc (t + 1) n, f (t + 1) (q j) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_range_succ _ _
    rw [e, add_div]
    linarith

/-! ### Distances to the centroid of the earlier points -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The scatter of the first `k + 1` points. -/
def T (p : ℕ → E) (k : ℕ) : ℝ :=
  ∑ i ∈ range (k + 1), ‖p i‖ ^ 2 - ‖∑ i ∈ range (k + 1), p i‖ ^ 2 / (k + 1)

/-- The distance of the next point to the centroid of the points before it. -/
def dc (p : ℕ → E) (k : ℕ) : ℝ := ‖p (k + 1) - ((k : ℝ) + 1)⁻¹ • ∑ i ∈ range (k + 1), p i‖

lemma T_succ (p : ℕ → E) (k : ℕ) :
    T p (k + 1) = T p k + ((k : ℝ) + 1) / (k + 2) * dc p k ^ 2 := by
  unfold T dc
  rw [Finset.sum_range_succ, Finset.sum_range_succ _ (k + 1)]
  generalize ∑ i ∈ range (k + 1), p i = S
  generalize ∑ i ∈ range (k + 1), ‖p i‖ ^ 2 = N
  generalize p (k + 1) = x
  rw [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, real_inner_comm]
  push_cast
  field_simp
  ring

lemma T_le (p : ℕ → E) {D : ℝ} {k : ℕ} (h : ∀ i ≤ k, ∀ j ≤ k, ‖p i - p j‖ ≤ D) :
    T p k ≤ k * (D ^ 2 / 2) := by
  have h1 : ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1), ‖p i - p j‖ ^ 2 = 2 * ((k : ℝ) + 1) * T p k := by
    unfold T
    have e : ∀ i j, ‖p i - p j‖ ^ 2 = ‖p i‖ ^ 2 - 2 * ⟪p i, p j⟫ + ‖p j‖ ^ 2 :=
      fun i j => norm_sub_sq_real _ _
    have e2 : ‖∑ i ∈ range (k + 1), p i‖ ^ 2 = ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1), ⟪p i, p j⟫ := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      exact Finset.sum_congr rfl fun i _ => inner_sum _ _ _
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      card_range, nsmul_eq_mul]
    rw [e2]; push_cast; field_simp; ring
  have h2 : ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1), ‖p i - p j‖ ^ 2 ≤ ((k : ℝ) + 1) * (k * D ^ 2) := by
    have : ∀ i ∈ range (k + 1), ∑ j ∈ range (k + 1), ‖p i - p j‖ ^ 2 ≤ k * D ^ 2 := by
      intro i hi
      rw [← Finset.add_sum_erase _ _ hi, sub_self, norm_zero]
      have := Finset.sum_le_card_nsmul ((range (k + 1)).erase i) (fun j => ‖p i - p j‖ ^ 2) (D ^ 2)
        (fun j hj => by
          have hj := (Finset.mem_range.1 (Finset.mem_of_mem_erase hj))
          have := h i (by have := Finset.mem_range.1 hi; omega) j (by omega)
          exact pow_le_pow_left₀ (norm_nonneg _) this 2)
      rw [Finset.card_erase_of_mem hi, card_range, nsmul_eq_mul] at this
      simpa using this
    have := Finset.sum_le_card_nsmul _ _ _ this
    rw [card_range, nsmul_eq_mul] at this
    push_cast at this; exact this
  rw [h1] at h2
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  nlinarith

/-- Summation by parts for decreasing weights and nonpositive partial sums. -/
lemma abel {β y : ℕ → ℝ} (hβ : ∀ k, β (k + 1) ≤ β k) (n : ℕ)
    (hy : ∀ m ≤ n, ∑ k ∈ range m, y k ≤ 0) :
    ∀ m < n, ∑ k ∈ range (m + 1), β k * y k ≤ β m * ∑ k ∈ range (m + 1), y k := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    rw [Finset.sum_range_succ, Finset.sum_range_succ y]
    have h1 := ih (by omega)
    have h2 := hy (m + 1) (by omega)
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hβ m)) h2]

/-- The value of the game per unit of `M D`: the sum of the heights of regular simplices of side 1. -/
def V (n : ℕ) : ℝ := ∑ k ∈ range n, √(((k : ℝ) + 2) / (2 * (k + 1)))

/-- Among `n + 1` points with mutual distances at most `D`, the distances of the points to the
centroid of their predecessors add up to at most `D V n`. -/
theorem centroid_sum (p : ℕ → E) {D : ℝ} (hD : 0 ≤ D) {n : ℕ}
    (h : ∀ i ≤ n, ∀ j ≤ n, ‖p i - p j‖ ≤ D) : ∑ k ∈ range n, dc p k ≤ D * V n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [V]
  rcases hD.eq_or_lt with rfl | hD
  · have : ∀ k ∈ range n, dc p k = 0 := by
      intro k hk
      have hk := Finset.mem_range.1 hk
      have e : ∀ i ∈ range (k + 1), p i = p (k + 1) := fun i hi => by
        have := h i (by have := Finset.mem_range.1 hi; omega) (k + 1) (by omega)
        exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
      unfold dc
      rw [Finset.sum_congr rfl e, Finset.sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      push_cast
      rw [inv_mul_cancel₀ (by positivity), one_smul, sub_self, norm_zero]
    rw [Finset.sum_eq_zero this]; simp
  let β : ℕ → ℝ := fun k => √(((k : ℝ) + 2) / (k + 1))
  let a : ℕ → ℝ := fun k => ((k : ℝ) + 1) / (k + 2) * dc p k ^ 2
  have hβ0 : ∀ k, 0 < β k := fun k => Real.sqrt_pos.2 (by positivity)
  have hβ2 : ∀ k, β k ^ 2 = ((k : ℝ) + 2) / (k + 1) := fun k => Real.sq_sqrt (by positivity)
  have hβ : ∀ k, β (k + 1) ≤ β k := by
    intro k
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast; nlinarith
  have hy : ∀ m ≤ n, ∑ k ∈ range m, (a k - D ^ 2 / 2) ≤ 0 := by
    intro m hm
    have e : ∀ m, ∑ k ∈ range m, a k = T p m - T p 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih, T_succ]; ring
    have e0 : T p 0 = 0 := by simp [T]
    rw [Finset.sum_sub_distrib, e, e0, Finset.sum_const, card_range, nsmul_eq_mul]
    have := T_le p (fun i hi j hj => h i (by omega : i ≤ n) j (by omega : j ≤ n)) (k := m)
    linarith
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hab := abel hβ (m + 1) hy m (by omega)
  have hab : ∑ k ∈ range (m + 1), β k * (a k - D ^ 2 / 2) ≤ 0 :=
    hab.trans (mul_nonpos_of_nonneg_of_nonpos (hβ0 m).le (hy _ le_rfl))
  have hs2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hs : 0 < √(2 : ℝ) := by positivity
  have term : ∀ k, √2 * D * dc p k ≤ β k * (a k - D ^ 2 / 2) + β k * D ^ 2 := by
    intro k
    have e : β k * a k = dc p k ^ 2 / β k := by
      have : a k = dc p k ^ 2 / β k ^ 2 := by rw [hβ2]; simp only [a]; field_simp
      rw [this]; have := (hβ0 k).ne'; field_simp
    have e2 : β k * (a k - D ^ 2 / 2) + β k * D ^ 2 - √2 * D * dc p k
        = (dc p k - √2 / 2 * D * β k) ^ 2 / β k := by
      have h0 := (hβ0 k).ne'
      have : β k * (a k - D ^ 2 / 2) + β k * D ^ 2 = β k * a k + β k * D ^ 2 / 2 := by ring
      rw [this, e]
      field_simp
      linear_combination (-(β k ^ 2 * D ^ 2)) * hs2
    have : 0 ≤ (dc p k - √2 / 2 * D * β k) ^ 2 / β k := div_nonneg (sq_nonneg _) (hβ0 k).le
    linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ range (m + 1)) => term k
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
  have hV : V (m + 1) = (∑ k ∈ range (m + 1), β k) / √2 := by
    unfold V; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [β]
    rw [← Real.sqrt_div (by positivity)]
    congr 1; field_simp
  rw [hV]
  have : √2 * D * ∑ k ∈ range (m + 1), dc p k ≤ (∑ k ∈ range (m + 1), β k) * D ^ 2 := by linarith
  rw [mul_div_assoc', le_div_iff₀ hs]
  nlinarith

/-! ### The upper bound -/

theorem regret_le {Q : Set E} (hQ : Convex ℝ Q) {D M : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hdiam : ∀ y ∈ Q, ∀ z ∈ Q, ‖y - z‖ ≤ D) {n : ℕ} {f : ℕ → E → ℝ}
    (hf : ∀ t < n, ConvexOn ℝ Q (f t))
    (hL : ∀ t < n, ∀ y ∈ Q, ∀ z ∈ Q, |f t y - f t z| ≤ M * ‖y - z‖)
    {x : ℕ → E} (hx : ∀ t < n, x t ∈ Q)
    (hmin : ∀ t < n, ∀ y ∈ Q, ∑ s ∈ range t, f s (x t) ≤ ∑ s ∈ range t, f s y)
    {u : E} (hu : u ∈ Q) :
    ∑ t ∈ range n, (f t (x t) - f t u) ≤ M * D * V n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [V]
  let q : ℕ → E := fun j => if j < n then x j else u
  have qx : ∀ t < n, q t = x t := fun t ht => by simp [q, ht]
  have qn : q n = u := by simp [q]
  have qQ : ∀ j, q j ∈ Q := fun j => by
    by_cases h : j < n
    · rw [qx j h]; exact hx j h
    · simp [q, h, hu]
  have key := averages (n := n) f q (fun t ht j _ => by rw [qx t ht]; exact hmin t ht _ (qQ j))
    (n - 1) (by omega)
  have e1 : n - 1 + 1 = n := by omega
  have e2 : Ioc (n - 1) n = {n} := by ext j; simp only [mem_Ioc, mem_singleton]; omega
  rw [e1, e2, Finset.sum_singleton, card_singleton, Nat.cast_one, div_one, qn] at key
  -- one round
  let c : ℕ → E := fun s => ((Ioc s n).card : ℝ)⁻¹ • ∑ j ∈ Ioc s n, q j
  have round : ∀ s ∈ range n, f s (x s) - (∑ j ∈ Ioc s n, f s (q j)) / ((Ioc s n).card : ℝ)
      ≤ M * ‖q s - c s‖ := by
    intro s hs
    have hs := Finset.mem_range.1 hs
    have hc : (0 : ℝ) < ((Ioc s n).card : ℝ) := by
      rw [Nat.card_Ioc]; exact_mod_cast (by omega : 0 < n - s)
    have w : ∑ _j ∈ Ioc s n, ((Ioc s n).card : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
    have hcQ : c s ∈ Q := by
      simp only [c, Finset.smul_sum]
      exact hQ.sum_mem (fun _ _ => by positivity) w (fun j _ => qQ j)
    have hJ := (hf s hs).map_sum_le (t := Ioc s n) (w := fun _ => ((Ioc s n).card : ℝ)⁻¹) (p := q)
      (fun _ _ => by positivity) w (fun j _ => qQ j)
    rw [← Finset.smul_sum] at hJ
    simp only [smul_eq_mul] at hJ
    rw [← Finset.mul_sum, inv_mul_eq_div] at hJ
    have hl := (abs_le.1 (hL s hs (q s) (qQ s) (c s) hcQ)).2
    rw [← qx s hs]
    have hJ : f s (c s) ≤ (∑ j ∈ Ioc s n, f s (q j)) / ((Ioc s n).card : ℝ) := hJ
    linarith
  have hs := Finset.sum_le_sum round
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  rw [Finset.sum_sub_distrib]
  -- reverse the order of the points
  have hrev : ∑ s ∈ range n, ‖q s - c s‖ = ∑ k ∈ range n, dc (fun i => q (n - i)) k := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    have a1 : n - 1 - k = n - (k + 1) := by omega
    have a2 : (Ioc (n - 1 - k) n).card = k + 1 := by rw [Nat.card_Ioc]; omega
    have a3 : ∑ j ∈ Ioc (n - 1 - k) n, q j = ∑ i ∈ range (k + 1), q (n - i) := by
      refine Finset.sum_nbij' (fun j => n - j) (fun i => n - i) ?_ ?_ ?_ ?_ ?_
      · intro j hj; simp only [mem_Ioc, Finset.mem_range] at *; omega
      · intro i hi; simp only [mem_Ioc, Finset.mem_range] at *; omega
      · intro j hj; simp only [mem_Ioc] at hj; omega
      · intro i hi; simp only [Finset.mem_range] at hi; omega
      · intro j hj; simp only [mem_Ioc] at hj; congr 1; omega
    simp only [c, dc]
    rw [a2, a3, a1]
    push_cast; rfl
  have hg := centroid_sum (fun i => q (n - i)) hD (n := n) (fun i _ j _ => hdiam _ (qQ _) _ (qQ _))
  rw [hrev] at hs
  have := mul_le_mul_of_nonneg_left hg hM
  linarith

/-! ### The lower bound: a regular simplex -/

/-- The losses use an orthonormal family `b 0, …, b n`. -/
structure Frame (n : ℕ) (b : ℕ → E) : Prop where
  one : ∀ i ≤ n, ⟪b i, b i⟫ = 1
  zero : ∀ i ≤ n, ∀ j ≤ n, i ≠ j → ⟪b i, b j⟫ = 0

/-- From the centroid of the later vertices to vertex `t`. -/
def W (n : ℕ) (b : ℕ → E) (t : ℕ) : E := b t - ((n : ℝ) - t)⁻¹ • ∑ j ∈ Ioc t n, b j

lemma W_inner {n : ℕ} {b : ℕ → E} (hb : Frame n b) {t i : ℕ} (ht : t < n) (hi : i ≤ n) :
    ⟪W n b t, b i⟫ = (if i = t then 1 else 0) - (if t < i then ((n : ℝ) - t)⁻¹ else 0) := by
  have h1 : ⟪b t, b i⟫ = if i = t then 1 else 0 := by
    split_ifs with h
    · rw [h]; exact hb.one t ht.le
    · exact hb.zero t ht.le i hi (Ne.symm h)
  have h2 : ⟪∑ j ∈ Ioc t n, b j, b i⟫ = if t < i then 1 else 0 := by
    rw [sum_inner]
    split_ifs with h
    · rw [Finset.sum_eq_single_of_mem i (by simp only [mem_Ioc]; omega)
        (fun j hj hji => hb.zero j (by simp only [mem_Ioc] at hj; omega) i hi hji)]
      exact hb.one i hi
    · refine Finset.sum_eq_zero fun j hj => ?_
      simp only [mem_Ioc] at hj
      exact hb.zero j (by omega) i hi (by omega)
  rw [W, inner_sub_left, real_inner_smul_left, h1, h2]
  split_ifs <;> ring

lemma W_norm {n : ℕ} {b : ℕ → E} (hb : Frame n b) {t : ℕ} (ht : t < n) :
    ‖W n b t‖ ^ 2 = 1 + ((n : ℝ) - t)⁻¹ := by
  have hm : ((n : ℝ) - t) ≠ 0 := by
    have : (t : ℝ) < n := by exact_mod_cast ht
    linarith
  rw [← real_inner_self_eq_norm_sq]
  nth_rewrite 2 [W]
  rw [inner_sub_right, real_inner_smul_right, inner_sum, W_inner hb ht ht.le]
  have : ∀ j ∈ Ioc t n, ⟪W n b t, b j⟫ = -((n : ℝ) - t)⁻¹ := by
    intro j hj
    simp only [mem_Ioc] at hj
    rw [W_inner hb ht hj.2, ite_eq_right (by omega), ite_eq_left hj.1]; ring
  rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub ht.le]
  simp only [ite_true, lt_irrefl, ite_false]
  field_simp; ring

/-- The direction of the loss in round `t`; `δ` is a perturbation that breaks ties. -/
def G (n : ℕ) (b : ℕ → E) (δ : ℝ) (t : ℕ) : E :=
  ‖W n b t‖⁻¹ • W n b t + δ • ((if t = 0 then 0 else b t) - b (t + 1))

omit [InnerProductSpace ℝ E] in
lemma telescope (b : ℕ → E) (t : ℕ) :
    ∑ s ∈ range (t + 1), ((if s = 0 then 0 else b s) - b (s + 1)) = -b (t + 1) := by
  induction t with
  | zero => simp
  | succ t ih => rw [Finset.sum_range_succ, ih, ite_eq_right (by omega)]; abel

lemma G_norm {n : ℕ} {b : ℕ → E} (hb : Frame n b) {δ : ℝ} (hδ : 0 ≤ δ) {t : ℕ} (ht : t < n) :
    ‖G n b δ t‖ ≤ 1 + 2 * δ := by
  have nb : ∀ i ≤ n, ‖b i‖ = 1 := fun i hi => by
    have := real_inner_self_eq_norm_sq (b i)
    rw [hb.one i hi] at this
    nlinarith [norm_nonneg (b i)]
  have hW : ‖W n b t‖ ≠ 0 := by
    intro h
    have h2 := W_norm hb ht
    have : (0 : ℝ) < (n : ℝ) - t := by have : (t : ℝ) < n := by exact_mod_cast ht
                                       linarith
    have := inv_pos.2 this
    rw [h] at h2; norm_num at h2; linarith
  have h1 : ‖‖W n b t‖⁻¹ • W n b t‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hW]
  have h2 : ‖(if t = 0 then 0 else b t) - b (t + 1)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [nb (t + 1) ht]
    split_ifs
    · rw [norm_zero]; norm_num
    · rw [nb t ht.le]; norm_num
  refine (norm_add_le _ _).trans ?_
  rw [h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ]
  nlinarith

/-- Before round `t` the vertex `t` is best, by a margin `δ`. -/
lemma G_min {n : ℕ} {b : ℕ → E} (hb : Frame n b) {δ : ℝ} {t i : ℕ} (ht : t + 1 < n)
    (hi : i ≤ n) (hne : i ≠ t + 1) :
    ⟪∑ s ∈ range (t + 1), G n b δ s, b (t + 1)⟫ + δ ≤ ⟪∑ s ∈ range (t + 1), G n b δ s, b i⟫ := by
  have e : ∀ j ≤ n, ⟪∑ s ∈ range (t + 1), G n b δ s, b j⟫
      = ∑ s ∈ range (t + 1), ‖W n b s‖⁻¹ * ⟪W n b s, b j⟫ - δ * ⟪b (t + 1), b j⟫ := by
    intro j _
    simp only [G]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, telescope, inner_add_left, real_inner_smul_left,
      inner_neg_left, sum_inner]
    simp only [real_inner_smul_left]; ring
  rw [e i hi, e (t + 1) ht.le, hb.one (t + 1) ht.le, hb.zero (t + 1) ht.le i hi (Ne.symm hne)]
  have : ∑ s ∈ range (t + 1), ‖W n b s‖⁻¹ * ⟪W n b s, b (t + 1)⟫
      ≤ ∑ s ∈ range (t + 1), ‖W n b s‖⁻¹ * ⟪W n b s, b i⟫ := by
    refine Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hs := Finset.mem_range.1 hs
    have hpos : (0 : ℝ) < ((n : ℝ) - s)⁻¹ := by
      have : (s : ℝ) < n := by exact_mod_cast (by omega : s < n)
      exact inv_pos.2 (by linarith)
    rw [W_inner hb (by omega) ht.le, W_inner hb (by omega) hi, ite_eq_right (by omega), ite_eq_left (by omega)]
    split_ifs <;> linarith
  linarith

lemma G_gain {n : ℕ} {b : ℕ → E} (hb : Frame n b) {δ : ℝ} (hδ : 0 ≤ δ) {t : ℕ} (ht : t < n) :
    ‖W n b t‖ ≤ ⟪G n b δ t, b t - b n⟫ := by
  have hW := W_norm hb ht
  have hm : (0 : ℝ) < ((n : ℝ) - t)⁻¹ := by
    have : (t : ℝ) < n := by exact_mod_cast ht
    exact inv_pos.2 (by linarith)
  have hW0 : ‖W n b t‖ ≠ 0 := by intro h; rw [h] at hW; norm_num at hW; linarith
  have h1 : ⟪W n b t, b t - b n⟫ = ‖W n b t‖ ^ 2 := by
    rw [inner_sub_right, W_inner hb ht ht.le, W_inner hb ht le_rfl, hW, ite_eq_left rfl,
      ite_eq_right (lt_irrefl t), ite_eq_right (by omega), ite_eq_left ht]; ring
  have h2 : 0 ≤ ⟪(if t = 0 then 0 else b t) - b (t + 1), b t - b n⟫ := by
    have a1 : ⟪b (t + 1), b t⟫ = 0 := hb.zero _ ht _ ht.le (by omega)
    have a2 : 0 ≤ ⟪b (t + 1), b n⟫ := by
      rcases eq_or_ne (t + 1) n with h | h
      · rw [h, hb.one n le_rfl]; norm_num
      · rw [hb.zero _ ht _ le_rfl h]
    have a3 : ⟪b t, b n⟫ = 0 := hb.zero _ ht.le _ le_rfl (by omega)
    split_ifs
    · rw [zero_sub, inner_neg_left, inner_sub_right, a1]; linarith
    · rw [inner_sub_left, inner_sub_right, inner_sub_right, a1, a3, hb.one t ht.le]; linarith
  rw [G, inner_add_left, real_inner_smul_left, real_inner_smul_left, h1, pow_two, ← mul_assoc,
    inv_mul_cancel₀ hW0, one_mul]
  nlinarith

/-- One construction for both forms of the lower bound: `δ = 0` attains the value, and `δ > 0` makes
every minimiser unique. -/
theorem simplex_run {n : ℕ} {b : ℕ → E} (hb : Frame n b) {D M δ : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hδ : 0 ≤ δ) :
    ∃ (Q : Set E) (g : ℕ → E) (x : ℕ → E) (u : E), Convex ℝ Q ∧ IsCompact Q ∧
      (∀ y ∈ Q, ∀ z ∈ Q, ‖y - z‖ ≤ D) ∧ (∀ t < n, ‖g t‖ ≤ M) ∧ (∀ t, t ≤ n → x t ∈ Q) ∧ u ∈ Q ∧
      (∀ t, 0 < t → t < n → ∀ y ∈ Q, ∑ s ∈ range t, ⟪g s, x t⟫ + M * δ / (√2 * (1 + 2 * δ)) * ‖y - x t‖
        ≤ ∑ s ∈ range t, ⟪g s, y⟫) ∧
      M * D * V n / (1 + 2 * δ) ≤ ∑ t ∈ range n, (⟪g t, x t⟫ - ⟪g t, u⟫) := by
  set a : ℝ := D / √2 with ha
  have hs : 0 < √(2 : ℝ) := by positivity
  have hs2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have ha0 : 0 ≤ a := by positivity
  set θ : ℝ := (1 + 2 * δ)⁻¹ with hθ
  have hθ0 : 0 < θ := by positivity
  let v : ℕ → E := fun i => a • b i
  have hv : ∀ i ≤ n, ∀ j ≤ n, ‖v i - v j‖ ≤ D := by
    intro i hi j hj
    rcases eq_or_ne i j with rfl | h
    · rw [sub_self, norm_zero]; exact hD
    · refine (sq_le_sq₀ (norm_nonneg _) hD).1 ?_
      have e : v i - v j = a • (b i - b j) := by simp only [v]; module
      have n1 : ‖b i‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq]; exact hb.one i hi
      have n2 : ‖b j‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq]; exact hb.one j hj
      rw [e, norm_smul, mul_pow, norm_sub_sq_real, n1, n2, hb.zero i hi j hj h, Real.norm_eq_abs,
        sq_abs, ha, div_pow, hs2]
      linarith
  let S : Set E := v '' (Finset.range (n + 1) : Set ℕ)
  have hvS : ∀ i ≤ n, v i ∈ convexHull ℝ S := fun i hi =>
    subset_convexHull ℝ S ⟨i, by simpa using Nat.lt_succ_of_le hi, rfl⟩
  have hS : S.Finite := (Finset.finite_toSet _).image _
  refine ⟨convexHull ℝ S, fun t => (M * θ) • G n b δ t, v, v n, convex_convexHull ℝ S,
    hS.isCompact_convexHull (𝕜 := ℝ), ?_, ?_, fun t ht => hvS t ht, hvS n le_rfl, ?_, ?_⟩
  · intro y hy z hz
    obtain ⟨y', ⟨i, hi, rfl⟩, z', ⟨j, hj, rfl⟩, h⟩ := convexHull_exists_dist_ge2 hy hz
    rw [dist_eq_norm, dist_eq_norm] at h
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    exact h.trans (hv i (by omega) j (by omega))
  · intro t ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have := G_norm hb hδ ht
    calc M * θ * ‖G n b δ t‖ ≤ M * θ * (1 + 2 * δ) := by gcongr
      _ = M := by rw [mul_assoc, hθ, inv_mul_cancel₀ (by positivity), mul_one]
  · intro t ht0 ht y hy
    obtain ⟨t, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    set H := ∑ s ∈ range (t + 1), G n b δ s with hH
    have es : ∀ y, ∑ s ∈ range (t + 1), ⟪(M * θ) • G n b δ s, y⟫ = M * θ * ⟪H, y⟫ := by
      intro y
      rw [hH, sum_inner, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => real_inner_smul_left _ _ _
    rw [es, es]
    have hc : M * δ / (√2 * (1 + 2 * δ)) = M * θ * (δ / √2) := by rw [hθ]; field_simp
    rw [hc]
    let P : Set E := {y | δ / √2 * ‖y - v (t + 1)‖ ≤ ⟪H, y⟫ - ⟪H, v (t + 1)⟫}
    have hP : Convex ℝ P := by
      intro y hy z hz α β hα hβ hαβ
      simp only [P, Set.mem_ofPred_eq] at *
      have e : α • y + β • z - v (t + 1) = α • (y - v (t + 1)) + β • (z - v (t + 1)) := by
        have : v (t + 1) = (α + β) • v (t + 1) := by rw [hαβ, one_smul]
        nth_rewrite 1 [this]; module
      have n1 : ‖α • y + β • z - v (t + 1)‖ ≤ α * ‖y - v (t + 1)‖ + β * ‖z - v (t + 1)‖ := by
        rw [e]; refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hα, abs_of_nonneg hβ]
      have n2 := mul_le_mul_of_nonneg_left n1 (by positivity : 0 ≤ δ / √2)
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have n3 := mul_le_mul_of_nonneg_left hy hα
      have n4 := mul_le_mul_of_nonneg_left hz hβ
      have : ⟪H, v (t + 1)⟫ = α * ⟪H, v (t + 1)⟫ + β * ⟪H, v (t + 1)⟫ := by rw [← add_mul, hαβ, one_mul]
      linarith
    have hSP : S ⊆ P := by
      rintro _ ⟨i, hi, rfl⟩
      simp only [Finset.coe_range, Set.mem_Iio] at hi
      simp only [P, Set.mem_ofPred_eq]
      rcases eq_or_ne i (t + 1) with rfl | h
      · simp
      · have h1 := G_min hb (δ := δ) ht (by omega : i ≤ n) h
        have h2 := hv i (by omega) (t + 1) ht.le
        have h3 : ⟪H, v i⟫ - ⟪H, v (t + 1)⟫ = a * (⟪H, b i⟫ - ⟪H, b (t + 1)⟫) := by
          simp only [v, real_inner_smul_right]; ring
        rw [h3]
        calc δ / √2 * ‖v i - v (t + 1)‖ ≤ δ / √2 * D := by gcongr
          _ = a * δ := by rw [ha]; ring
          _ ≤ _ := by gcongr; linarith
    have h := convexHull_min hSP hP hy
    simp only [P, Set.mem_ofPred_eq] at h
    have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ M * θ)
    linarith
  · have hV : V n = ∑ t ∈ range n, ‖W n b t‖ / √2 := by
      unfold V
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht := Finset.mem_range.1 ht
      have hW := W_norm hb ht
      rw [← Real.sqrt_sq (norm_nonneg (W n b t)), hW, ← Real.sqrt_div' _ (by norm_num)]
      congr 1
      have h1 : (0 : ℝ) < (n : ℝ) - t := by
        have : (t : ℝ) < n := by exact_mod_cast ht
        linarith
      have h2 : ((n - 1 - t : ℕ) : ℝ) = (n : ℝ) - t - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [h2]
      have h3 : (n : ℝ) - t - 1 + 1 ≠ 0 := by linarith
      field_simp; ring
    rw [hV, div_eq_mul_inv, ← hθ, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun t ht => ?_
    have h := G_gain hb hδ (Finset.mem_range.1 ht)
    have e : ⟪(M * θ) • G n b δ t, v t⟫ - ⟪(M * θ) • G n b δ t, v n⟫
        = M * θ * a * ⟪G n b δ t, b t - b n⟫ := by
      simp only [v, real_inner_smul_left, real_inner_smul_right, inner_sub_right]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ M * θ * a)
    refine le_trans (le_of_eq ?_) this
    rw [ha]; ring

lemma frame_exists (n : ℕ) : ∃ b : ℕ → EuclideanSpace ℝ (Fin (n + 1)), Frame n b := by
  refine ⟨fun i => EuclideanSpace.single (Fin.ofNat (n + 1) i) 1, fun i _ => ?_, fun i hi j hj h => ?_⟩
  · simp
  · rw [EuclideanSpace.inner_single_left]
    have : Fin.ofNat (n + 1) i ≠ Fin.ofNat (n + 1) j := by
      intro e
      have := congrArg Fin.val e
      simp only [Fin.ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi),
        Nat.mod_eq_of_lt (Nat.lt_succ_of_le hj)] at this
      exact h this
    have e2 : (EuclideanSpace.single (Fin.ofNat (n + 1) j) (1 : ℝ)) (Fin.ofNat (n + 1) i) = 0 := by
      rw [PiLp.single_apply, ite_eq_right this]
    rw [e2, mul_zero]

/-! ### The main statements -/

/-- The set of regrets of follow the leader over `n` rounds in the space `E`, for convex losses that
are `M`-Lipschitz on a convex set of diameter at most `D`. -/
def Regrets (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M D : ℝ) (n : ℕ) : Set ℝ :=
  {R | ∃ (Q : Set E) (f : ℕ → E → ℝ) (x : ℕ → E) (u : E), Convex ℝ Q ∧ IsClosed Q ∧
    (∀ y ∈ Q, ∀ z ∈ Q, ‖y - z‖ ≤ D) ∧ (∀ t < n, ConvexOn ℝ Q (f t)) ∧
    (∀ t < n, ∀ y ∈ Q, ∀ z ∈ Q, |f t y - f t z| ≤ M * ‖y - z‖) ∧ (∀ t < n, x t ∈ Q) ∧
    (∀ t < n, ∀ y ∈ Q, ∑ s ∈ range t, f s (x t) ≤ ∑ s ∈ range t, f s y) ∧ u ∈ Q ∧
    R = ∑ t ∈ range n, (f t (x t) - f t u)}

lemma linear_ok {Q : Set E} (hQ : Convex ℝ Q) {g : E} {M : ℝ} (hg : ‖g‖ ≤ M) :
    ConvexOn ℝ Q (fun y => ⟪g, y⟫) ∧ ∀ y ∈ Q, ∀ z ∈ Q, |⟪g, y⟫ - ⟪g, z⟫| ≤ M * ‖y - z‖ := by
  refine ⟨⟨hQ, fun y _ z _ α β _ _ _ => ?_⟩, fun y _ z _ => ?_⟩
  · beta_reduce
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, smul_eq_mul, smul_eq_mul]
  · rw [← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))

/-- The exact worst-case regret of follow the leader. -/
theorem exact_regret {M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D) (n : ℕ) :
    IsGreatest (Regrets (EuclideanSpace ℝ (Fin (n + 1))) M D n) (M * D * V n) := by
  constructor
  · obtain ⟨b, hb⟩ := frame_exists n
    obtain ⟨Q, g, x, u, hQ, hQc, hd, hg, hx, hu, hmin, hR⟩ := simplex_run hb hD hM (δ := 0) le_rfl
    have hmin' : ∀ t < n, ∀ y ∈ Q, ∑ s ∈ range t, ⟪g s, x t⟫ ≤ ∑ s ∈ range t, ⟪g s, y⟫ := by
      intro t ht y hy
      rcases Nat.eq_zero_or_pos t with rfl | h0
      · simp
      · have := hmin t h0 ht y hy
        simpa using this
    refine ⟨Q, fun t y => ⟪g t, y⟫, x, u, hQ, hQc.isClosed, hd, fun t ht => (linear_ok hQ (hg t ht)).1,
      fun t ht => (linear_ok hQ (hg t ht)).2, fun t ht => hx t ht.le, hmin', hu, le_antisymm ?_ ?_⟩
    · simpa using hR
    · exact regret_le hQ hD hM hd (fun t ht => (linear_ok hQ (hg t ht)).1)
        (fun t ht => (linear_ok hQ (hg t ht)).2) (fun t ht => hx t ht.le) hmin' hu
  · rintro R ⟨Q, f, x, u, hQ, -, hd, hf, hL, hx, hmin, hu, rfl⟩
    exact regret_le hQ hD hM hd hf hL hx hmin hu

/-- Ties play no role: with unique leaders the regret still comes arbitrarily close to the value. -/
theorem unique_leaders {M D r : ℝ} (hM : 0 < M) (hD : 0 ≤ D) (hr : r < 1) (n : ℕ) :
    ∃ (Q : Set (EuclideanSpace ℝ (Fin (n + 1)))) (g x : ℕ → EuclideanSpace ℝ (Fin (n + 1)))
      (u : EuclideanSpace ℝ (Fin (n + 1))), Convex ℝ Q ∧ IsCompact Q ∧
      (∀ y ∈ Q, ∀ z ∈ Q, ‖y - z‖ ≤ D) ∧ (∀ t < n, ‖g t‖ ≤ M) ∧ (∀ t < n, x t ∈ Q) ∧ u ∈ Q ∧
      (∀ t, 0 < t → t < n → ∀ y ∈ Q, y ≠ x t → ∑ s ∈ range t, ⟪g s, x t⟫ < ∑ s ∈ range t, ⟪g s, y⟫) ∧
      r * (M * D * V n) ≤ ∑ t ∈ range n, (⟪g t, x t⟫ - ⟪g t, u⟫) := by
  obtain ⟨b, hb⟩ := frame_exists n
  have hVn : 0 ≤ M * D * V n := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  obtain ⟨δ, hδ, hrδ⟩ : ∃ δ : ℝ, 0 < δ ∧ r ≤ (1 + 2 * δ)⁻¹ := by
    rcases le_or_gt r 0 with h | h
    · exact ⟨1, one_pos, h.trans (by positivity)⟩
    · refine ⟨(r⁻¹ - 1) / 2, by have := (one_lt_inv₀ h).2 hr; linarith, ?_⟩
      have : 1 + 2 * ((r⁻¹ - 1) / 2) = r⁻¹ := by ring
      rw [this, inv_inv]
  obtain ⟨Q, g, x, u, hQ, hQc, hd, hg, hx, hu, hmin, hR⟩ := simplex_run hb hD hM.le hδ.le
  refine ⟨Q, g, x, u, hQ, hQc, hd, hg, fun t ht => hx t ht.le, hu, fun t h0 ht y hy hne => ?_, ?_⟩
  · have h1 := hmin t h0 ht y hy
    have h2 : 0 < ‖y - x t‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have h3 : 0 < M * δ / (√2 * (1 + 2 * δ)) * ‖y - x t‖ := by positivity
    linarith
  · refine le_trans ?_ hR
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right hrδ hVn

/-- Size of the value: `n / √2` plus a term of logarithmic size. -/
theorem V_bounds (n : ℕ) : n / √2 ≤ V n ∧
    V n ≤ (n + (∑ k ∈ range n, 1 / ((k : ℝ) + 1)) / 2) / √2 := by
  have h2 : 0 < √(2 : ℝ) := by positivity
  have e : ∀ k : ℕ, √(((k : ℝ) + 2) / (2 * (k + 1))) = √(1 + 1 / ((k : ℝ) + 1)) / √2 := by
    intro k
    rw [← Real.sqrt_div (by positivity)]; congr 1; field_simp; ring
  constructor
  · have : (n : ℝ) / √2 = ∑ _k ∈ range n, 1 / √2 := by
      rw [Finset.sum_const, card_range, nsmul_eq_mul]; ring
    rw [this]; unfold V
    refine Finset.sum_le_sum fun k _ => ?_
    rw [e]
    refine div_le_div_of_nonneg_right ?_ h2.le
    exact Real.one_le_sqrt.2 (by have : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
                                 linarith)
  · have : ((n : ℝ) + (∑ k ∈ range n, 1 / ((k : ℝ) + 1)) / 2) / √2
        = ∑ k ∈ range n, (1 + 1 / ((k : ℝ) + 1) / 2) / √2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul,
        ← Finset.sum_div]; ring
    rw [this]; unfold V
    refine Finset.sum_le_sum fun k _ => ?_
    rw [e]
    refine div_le_div_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) h2.le
    nlinarith [sq_nonneg (1 / ((k : ℝ) + 1))]

end
end OAMD.FTL
