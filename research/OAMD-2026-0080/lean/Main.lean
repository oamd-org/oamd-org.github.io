import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Choose

/-!
# Weak-Hardy means are Hardy means near zero

P. Pasteczka, *Weakening of the Hardy property for means*, Bull. Aust. Math. Soc. 101 (2020),
page 123, conjectures that a quasi-arithmetic mean on an interval `I ⊆ [0,∞)` with infimum `0` is a
weak Hardy mean if and only if its restriction to some interval `(0,ε)` is a Hardy mean.

* `exists_isHardyOn`: the open direction, for every symmetric, monotone, repetition invariant mean.
* `quasiArithmetic_isWeakHardyOn_iff`: the conjecture for `I ⊆ (0,∞)`.
* `conjecture`: the conjecture for `I ⊆ [0,∞)`, so `0 ∈ I` is allowed.
* `isHardyOn_iff_of_homogeneous`: both properties coincide for homogeneous means on `(0,∞)`.
-/

open Finset

namespace OAMD.WeakHardy

/-- `M a n` is the value of the mean on the first `n` terms of `a` (used for `n ≥ 1`).
A symmetric, monotone and repetition invariant mean on `I`. -/
structure RegularMean (I : Set ℝ) (M : (ℕ → ℝ) → ℕ → ℝ) : Prop where
  between : ∀ (a : ℕ → ℝ) (n : ℕ), 0 < n → (∀ i, a i ∈ I) → ∀ x ∈ I, ∀ y ∈ I,
    (∀ i < n, x ≤ a i ∧ a i ≤ y) → x ≤ M a n ∧ M a n ≤ y
  mono : ∀ (a b : ℕ → ℝ) (n : ℕ), 0 < n → (∀ i, a i ∈ I) → (∀ i, b i ∈ I) →
    (∀ i < n, a i ≤ b i) → M a n ≤ M b n
  symm : ∀ (a b : ℕ → ℝ) (n : ℕ) (σ : Equiv.Perm (Fin n)), 0 < n → (∀ i, a i ∈ I) →
    (∀ i, b i ∈ I) → (∀ i : Fin n, b i = a (σ i)) → M a n = M b n
  rep : ∀ (a : ℕ → ℝ) (n m : ℕ), 0 < n → 0 < m → (∀ i, a i ∈ I) →
    M (fun i => a (i / m)) (n * m) = M a n

/-- The weak Hardy property on `I`: the sum of the means is finite for every `a ∈ ℓ¹(I)`. -/
def IsWeakHardyOn (I : Set ℝ) (M : (ℕ → ℝ) → ℕ → ℝ) : Prop :=
  ∀ a : ℕ → ℝ, (∀ i, a i ∈ I) → Summable a → Summable fun n => M a (n + 1)

/-- The Hardy property on `J`: one constant works for every `a ∈ ℓ¹(J)`. -/
def IsHardyOn (J : Set ℝ) (M : (ℕ → ℝ) → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ a : ℕ → ℝ, (∀ i, a i ∈ J) → Summable a →
    Summable (fun n => M a (n + 1)) ∧ ∑' n, M a (n + 1) ≤ C * ∑' n, a n

/-! ### Dilation of a decreasing sequence -/

lemma block_sum (g : ℕ → ℝ) {p : ℕ} (hp : 0 < p) (N : ℕ) :
    ∑ i ∈ range (N * p), g (i / p) = p * ∑ i ∈ range N, g i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    rw [sum_congr rfl fun x hx => by
      rw [show (N * p + x) / p = N by
        rw [mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt (mem_range.1 hx), add_zero]]]
    simp

variable {I : Set ℝ} {M : (ℕ → ℝ) → ℕ → ℝ}

lemma dilate (hM : RegularMean I M) {b : ℕ → ℝ} (hb : Antitone b) (hbI : ∀ i, b i ∈ I)
    (φ : ℕ → ℕ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : ∀ t < n * m, φ (t / m) ≤ t / n) : M b m ≤ M (fun i => b (φ i)) n := by
  rw [← hM.rep b m n hm hn hbI, ← hM.rep (fun i => b (φ i)) n m hn hm fun i => hbI _, mul_comm m n]
  exact hM.mono _ _ _ (Nat.mul_pos hn hm) (fun i => hbI _) (fun i => hbI _)
    fun t ht => hb (h t ht)

lemma repeat_sum (hM : RegularMean I M) {b : ℕ → ℝ} (hb : Antitone b) (hbI : ∀ i, b i ∈ I)
    {p : ℕ} (hp : 0 < p) (N : ℕ) :
    p * ∑ m ∈ range N, M b (m + 1) ≤
      ∑ n ∈ range (N * p), M (fun i => b (i / p)) (n + 1) := by
  rw [← block_sum (fun m => M b (m + 1)) hp]
  refine sum_le_sum fun n _ => dilate hM hb hbI (fun i => i / p) (Nat.succ_pos _) n.succ_pos ?_
  intro t _
  show t / (n / p + 1) / p ≤ t / (n + 1)
  rw [Nat.div_div_eq_div_mul]
  refine Nat.div_le_div_left ?_ n.succ_pos
  have := Nat.lt_div_mul_add (a := n) hp
  rw [add_mul, one_mul]; omega

lemma thin_sum (hM : RegularMean I M) {b : ℕ → ℝ} (hb : Antitone b) (hbI : ∀ i, b i ∈ I)
    {L : ℕ} (hL : 0 < L) (N : ℕ) :
    ∑ j ∈ range (N * L), M b (j + L) ≤
      L * ∑ n ∈ range N, M (fun i => b (i * L)) (n + 1) := by
  rw [← block_sum (fun n => M (fun i => b (i * L)) (n + 1)) hL]
  refine sum_le_sum fun j _ => dilate hM hb hbI (fun i => i * L) (by omega) (Nat.succ_pos _) ?_
  intro t _
  show t / (j + L) * L ≤ t / (j / L + 1)
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos _)]
  have h1 : L * (j / L + 1) ≤ j + L := by
    have := Nat.mul_div_le j L
    rw [mul_add, mul_one]; omega
  calc t / (j + L) * L * (j / L + 1) = t / (j + L) * (L * (j / L + 1)) := by ring
    _ ≤ t / (j + L) * (j + L) := Nat.mul_le_mul_left _ h1
    _ ≤ t := Nat.div_mul_le_self _ _

lemma mean_pos (hM : RegularMean I M) (hpos : ∀ x ∈ I, 0 < x) {a : ℕ → ℝ} (ha : ∀ i, a i ∈ I)
    (n : ℕ) : 0 < M a (n + 1) := by
  obtain ⟨i, -, hi⟩ := exists_min_image (range (n + 1)) a nonempty_range_add_one
  obtain ⟨j, -, hj⟩ := exists_max_image (range (n + 1)) a nonempty_range_add_one
  exact (hpos _ (ha i)).trans_le (hM.between a (n + 1) n.succ_pos ha _ (ha i) _ (ha j)
    fun k hk => ⟨hi k (mem_range.2 hk), hj k (mem_range.2 hk)⟩).1

lemma mean_le_zero_term (hM : RegularMean I M) {b : ℕ → ℝ} (hb : Antitone b)
    (hbI : ∀ i, b i ∈ I) (n : ℕ) : M b (n + 1) ≤ b 0 :=
  (hM.between b (n + 1) n.succ_pos hbI _ (hbI n) _ (hbI 0)
    fun i hi => ⟨hb (Nat.lt_succ_iff.1 hi), hb (Nat.zero_le i)⟩).2

/-- Repeat every term `p` times, then keep every `L`-th term. -/
lemma rescale (hM : RegularMean I M) (hpos : ∀ x ∈ I, 0 < x) {b : ℕ → ℝ} (hb : Antitone b)
    (hbI : ∀ i, b i ∈ I) (hbs : Summable b) {p L : ℕ} (hp : 0 < p) (hL : 0 < L) (N : ℕ) :
    ∃ c : ℕ → ℝ, (∀ i, c i ∈ I) ∧ (∀ i, c i ≤ b 0) ∧
      (∀ m, L * ∑ i ∈ range m, c i ≤ L * b 0 + p * ∑' i, b i) ∧
      ∃ R, p * ∑ m ∈ range N, M b (m + 1) ≤ L * b 0 + L * ∑ n ∈ range R, M c (n + 1) := by
  set d : ℕ → ℝ := fun i => b (i / p) with hd
  have hdA : Antitone d := fun i j h => hb (Nat.div_le_div_right h)
  have hdI : ∀ i, d i ∈ I := fun i => hbI _
  have hd0 : d 0 = b 0 := by simp [hd]
  refine ⟨fun i => d (i * L), fun i => hdI _, fun i => hb (Nat.zero_le _), fun m => ?_, N * p, ?_⟩
  · have hdm : ∑ i ∈ range (m * L), d i ≤ p * ∑' i, b i := by
      calc ∑ i ∈ range (m * L), d i ≤ ∑ i ∈ range (m * L * p), d i :=
            sum_le_sum_of_subset_of_nonneg
              (range_subset_range.2 (Nat.le_mul_of_pos_right _ hp))
              fun i _ _ => (hpos _ (hdI i)).le
        _ = p * ∑ i ∈ range (m * L), b i := block_sum b hp _
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (hbs.sum_le_tsum _ fun i _ => (hpos _ (hbI i)).le) (Nat.cast_nonneg _)
    have h1 : L * ∑ i ∈ range m, d ((i + 1) * L) ≤ ∑ i ∈ range (m * L), d i := by
      rw [← block_sum (fun i => d ((i + 1) * L)) hL]
      refine sum_le_sum fun j _ => hdA ?_
      have := Nat.lt_div_mul_add (a := j) hL
      rw [add_mul, one_mul]; omega
    have h2 : ∑ i ∈ range m, d (i * L) ≤ d 0 + ∑ i ∈ range m, d ((i + 1) * L) := by
      have := sum_range_succ' (fun i => d (i * L)) m
      rw [sum_range_succ] at this
      simp only [zero_mul] at this
      linarith [hpos _ (hdI (m * L))]
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg L : (0 : ℝ) ≤ L)
    rw [mul_add, hd0] at h3
    linarith
  · have h1 := repeat_sum hM hb hbI hp N
    have h2 := thin_sum hM hdA hdI hL (N * p)
    have h3 : ∑ n ∈ range (N * p), M d (n + 1) ≤ L * b 0 + ∑ j ∈ range (N * p * L), M d (j + L) := by
      obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
      have e1 : ∑ n ∈ range (N * p), M d (n + 1) ≤ ∑ n ∈ range (l + N * p * (l + 1)), M d (n + 1) :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2
          ((Nat.le_mul_of_pos_right _ hL).trans (Nat.le_add_left _ _)))
          fun i _ _ => (mean_pos hM hpos hdI i).le
      rw [sum_range_add] at e1
      have e2 : ∑ n ∈ range l, M d (n + 1) ≤ l * b 0 := by
        calc ∑ n ∈ range l, M d (n + 1) ≤ ∑ _n ∈ range l, b 0 :=
              sum_le_sum fun n _ => hd0 ▸ mean_le_zero_term hM hdA hdI n
          _ = l * b 0 := by simp
      have e3 : ∑ j ∈ range (N * p * (l + 1)), M d (l + j + 1) =
          ∑ j ∈ range (N * p * (l + 1)), M d (j + (l + 1)) :=
        sum_congr rfl fun j _ => by congr 1; ring
      rw [e3] at e1
      push_cast
      linarith [hpos _ (hbI 0)]
    exact h1.trans (h3.trans (by linarith))

/-! ### Decreasing rearrangement -/

lemma exists_sort (a : ℕ → ℝ) (N : ℕ) :
    ∃ σ : Equiv.Perm (Fin N), Antitone fun i : Fin N => a (σ i) := by
  classical
  let r : Fin N → Fin N → Prop := fun i j => a j ≤ a i
  have : Std.Total r := ⟨fun i j => le_total (a j) (a i)⟩
  have : IsTrans (Fin N) r := ⟨fun i j k h1 h2 => le_trans h2 h1⟩
  let l := (List.finRange N).insertionSort r
  have hlen : l.length = N := by simp [l]
  have hnd : l.Nodup := (List.perm_insertionSort r _).nodup_iff.2 (List.nodup_finRange N)
  have hpw : l.Pairwise r := List.pairwise_insertionSort r _
  let f : Fin N → Fin N := fun i => l[(i : ℕ)]'(by rw [hlen]; exact i.2)
  have hf : Function.Injective f := fun i j h => Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 h)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), fun i j hij => ?_⟩
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  · exact List.pairwise_iff_getElem.1 hpw i j (by rw [hlen]; exact i.2) (by rw [hlen]; exact j.2) h

lemma sort_dominates (a : ℕ → ℝ) {n N : ℕ} (hnN : n ≤ N) (σ : Equiv.Perm (Fin N))
    (hσ : Antitone fun i : Fin N => a (σ i)) (τ : Equiv.Perm (Fin n))
    (hτ : Antitone fun i : Fin n => a (τ i)) (i : Fin n) :
    a (τ i) ≤ a (σ ⟨i, i.2.trans_le hnN⟩) := by
  by_contra hlt
  push Not at hlt
  let f : ℕ → ℕ := fun j => if h : j < n then
    ((σ.symm ⟨τ ⟨j, h⟩, (τ ⟨j, h⟩).2.trans_le hnN⟩ : Fin N) : ℕ) else 0
  have hmaps : ∀ j ∈ range (i + 1), f j ∈ range (i : ℕ) := by
    intro j hj
    have hji : j ≤ i := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have hjn : j < n := hji.trans_lt i.2
    simp only [f, dite_eq_left hjn, mem_range]
    by_contra hge
    push Not at hge
    have h1 := hσ (show (⟨i, i.2.trans_le hnN⟩ : Fin N) ≤
      σ.symm ⟨τ ⟨j, hjn⟩, (τ ⟨j, hjn⟩).2.trans_le hnN⟩ from hge)
    have h2 := hτ (show (⟨j, hjn⟩ : Fin n) ≤ i from hji)
    simp only [Equiv.apply_symm_apply] at h1 h2
    linarith
  have hinj : Set.InjOn f (range (i + 1) : Finset ℕ) := by
    intro j hj k hk hjk
    have hjn : j < n := (Nat.lt_succ_iff.1 (mem_range.1 hj)).trans_lt i.2
    have hkn : k < n := (Nat.lt_succ_iff.1 (mem_range.1 hk)).trans_lt i.2
    simp only [f, dite_eq_left hjn, dite_eq_left hkn] at hjk
    have h1 := σ.symm.injective (Fin.ext hjk)
    have h2 : τ ⟨j, hjn⟩ = τ ⟨k, hkn⟩ := Fin.ext (by simpa using congrArg Fin.val h1)
    simpa using congrArg Fin.val (τ.injective h2)
  have := card_le_card_of_injOn f hmaps hinj
  simp at this

lemma rearrange (hM : RegularMean I M) {ε : ℝ} (hsub : Set.Ioo 0 ε ⊆ I) {a : ℕ → ℝ}
    (ha : ∀ i, a i ∈ Set.Ioo 0 ε) {N : ℕ} (hN : 0 < N) :
    ∃ b : ℕ → ℝ, Antitone b ∧ (∀ i, b i ∈ Set.Ioo 0 ε) ∧ Summable b ∧
      ∑' i, b i ≤ 2 * ∑ i ∈ range N, a i ∧ ∀ n < N, M a (n + 1) ≤ M b (n + 1) := by
  obtain ⟨σ, hσ⟩ := exists_sort a N
  set l : Fin N := ⟨N - 1, by omega⟩ with hl
  set x := a (σ l) with hx
  have hx0 : 0 < x := (ha _).1
  let b : ℕ → ℝ := fun i => if h : i < N then a (σ ⟨i, h⟩) else x * (1 / 2) ^ (i + 1 - N)
  have hb1 : ∀ i (h : i < N), b i = a (σ ⟨i, h⟩) := fun i h => by simp [b, h]
  have hb2 : ∀ i, b (i + N) = x * (1 / 2) ^ (i + 1) := fun i => by
    have : i + N + 1 - N = i + 1 := by omega
    simp [b, this]
  have hbA : Antitone b := by
    refine antitone_nat_of_succ_le fun i => ?_
    rcases lt_or_ge (i + 1) N with h | h
    · rw [hb1 _ h, hb1 i (by omega)]
      exact hσ (show (⟨i, _⟩ : Fin N) ≤ ⟨i + 1, h⟩ from Nat.le_succ i)
    · rcases h.eq_or_lt with h' | h'
      · have h0 := hb2 0
        rw [zero_add, h'] at h0
        rw [h0, hb1 i (by omega)]
        have : (⟨i, by omega⟩ : Fin N) = l := Fin.ext (by simp [hl]; omega)
        rw [this, ← hx]; norm_num; linarith
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + N := ⟨i - N, by omega⟩
        rw [show j + N + 1 = (j + 1) + N by ring, hb2, hb2]
        refine mul_le_mul_of_nonneg_left ?_ hx0.le
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)
  have hb0 : ∀ i, 0 < b i := fun i => by
    rcases lt_or_ge i N with h | h
    · rw [hb1 i h]; exact (ha _).1
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + N := ⟨i - N, by omega⟩
      rw [hb2]; positivity
  have hbε : ∀ i, b i ∈ Set.Ioo 0 ε := fun i =>
    ⟨hb0 i, (hbA (Nat.zero_le i)).trans_lt (by rw [hb1 0 hN]; exact (ha _).2)⟩
  have htail : HasSum (fun i => b (i + N)) x := by
    have h := hasSum_geometric_two.mul_left (x / 2)
    have e : (fun i => b (i + N)) = fun i : ℕ => x / 2 * (1 / 2 : ℝ) ^ i := by
      funext i; rw [hb2, pow_succ]; ring
    rw [e]
    simpa using h
  have hsum : Summable b := (summable_nat_add_iff N).1 htail.summable
  have hhead : ∑ i ∈ range N, b i = ∑ i ∈ range N, a i := by
    rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range a]
    rw [← Equiv.sum_comp σ fun i : Fin N => a i]
    exact sum_congr rfl fun i _ => hb1 i i.2
  refine ⟨b, hbA, hbε, hsum, ?_, fun n hn => ?_⟩
  · rw [← hsum.sum_add_tsum_nat_add N, htail.tsum_eq, hhead]
    have : x ≤ ∑ i ∈ range N, a i :=
      single_le_sum (f := a) (fun i _ => (ha i).1.le) (mem_range.2 (σ l).2)
    linarith
  · obtain ⟨τ, hτ⟩ := exists_sort a (n + 1)
    let a' : ℕ → ℝ := fun i => if h : i < n + 1 then a (τ ⟨i, h⟩) else a 0
    have ha' : ∀ i, a' i ∈ I := fun i => by
      simp only [a']; split_ifs <;> exact hsub (ha _)
    rw [hM.symm a a' (n + 1) τ n.succ_pos (fun i => hsub (ha i)) ha' fun i => dite_eq_left i.2]
    refine hM.mono _ _ _ n.succ_pos ha' (fun i => hsub (hbε i)) fun i hi => ?_
    rw [hb1 i (by omega)]
    simp only [a', dite_eq_left hi]
    exact sort_dominates a (show n + 1 ≤ N by omega) σ hσ τ hτ ⟨i, hi⟩

/-! ### The main theorem -/

/-- If `M` is not Hardy on `(0,ε)`, there are sequences of small mass with a large sum of means. -/
lemma exists_bad (hM : RegularMean I M) (hpos : ∀ x ∈ I, 0 < x) {ε : ℝ}
    (hsub : Set.Ioo 0 ε ⊆ I) (hnot : ¬ IsHardyOn (Set.Ioo 0 ε) M) {η K : ℝ} (hη : 0 < η)
    (hεη : 2 * ε ≤ η) (hK : 0 ≤ K) :
    ∃ c : ℕ → ℝ, (∀ i, c i ∈ I) ∧ (∀ i, c i ≤ ε) ∧ (∀ m, ∑ i ∈ range m, c i ≤ η) ∧
      ∃ R, K ≤ ∑ n ∈ range R, M c (n + 1) := by
  set C : ℝ := 6 * (K + η) / η with hC
  have hC0 : 0 < C := by positivity
  obtain ⟨a, haJ, has, N, hN⟩ : ∃ a : ℕ → ℝ, (∀ i, a i ∈ Set.Ioo 0 ε) ∧ Summable a ∧
      ∃ N, C * ∑' i, a i < ∑ n ∈ range N, M a (n + 1) := by
    by_contra hcon
    push Not at hcon
    refine hnot ⟨C, fun a ha hs => ?_⟩
    have h0 : ∀ n, 0 ≤ M a (n + 1) := fun n => (mean_pos hM hpos (fun i => hsub (ha i)) n).le
    exact ⟨summable_of_sum_range_le h0 (hcon a ha hs), Real.tsum_le_of_sum_range_le h0 (hcon a ha hs)⟩
  have haT : 0 < ∑' i, a i := has.tsum_pos (fun i => (haJ i).1.le) 0 (haJ 0).1
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp at hN; nlinarith
    · exact h
  obtain ⟨b, hbA, hbJ, hbs, hbT, hbM⟩ := rearrange hM hsub haJ hN0
  set s := ∑' i, b i with hs
  have hs0 : 0 < s := hbs.tsum_pos (fun i => (hbJ i).1.le) 0 (hbJ 0).1
  have hT : C / 2 * s ≤ ∑ n ∈ range N, M b (n + 1) := by
    have h1 : ∑ i ∈ range N, a i ≤ ∑' i, a i := has.sum_le_tsum _ fun i _ => (haJ i).1.le
    have h2 : ∑ n ∈ range N, M a (n + 1) ≤ ∑ n ∈ range N, M b (n + 1) :=
      sum_le_sum fun n hn => hbM n (mem_range.1 hn)
    nlinarith
  obtain ⟨p, hp⟩ := exists_nat_gt (η / s)
  have hp0 : 0 < p := by
    have : (0 : ℝ) < p := lt_trans (by positivity) hp
    exact_mod_cast this
  have hps : η < p * s := by rwa [div_lt_iff₀ hs0] at hp
  set L := ⌈2 * (p * s) / η⌉₊ with hLdef
  have hL1 : 2 * (p * s) / η ≤ L := Nat.le_ceil _
  have hL2 : (L : ℝ) < 2 * (p * s) / η + 1 := Nat.ceil_lt_add_one (by positivity)
  have hL0' : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL1
  have hL0 : 0 < L := by exact_mod_cast hL0'
  rw [div_le_iff₀ hη] at hL1
  have hL3 : (L : ℝ) * η < 3 * (p * s) := by
    have : 2 * (p * s) / η * η = 2 * (p * s) := by field_simp
    nlinarith
  obtain ⟨c, hcI, hcb, hcm, R, hR⟩ :=
    rescale hM hpos hbA (fun i => hsub (hbJ i)) hbs hp0 hL0 N
  have hb0 := (hbJ 0).2
  refine ⟨c, hcI, fun i => (hcb i).trans hb0.le, fun m => ?_, R, ?_⟩
  · have h1 := hcm m
    have : (L : ℝ) * ∑ i ∈ range m, c i ≤ L * η := by nlinarith
    exact le_of_mul_le_mul_left this hL0'
  · have h1 : (p : ℝ) * (C / 2 * s) ≤ L * b 0 + L * ∑ n ∈ range R, M c (n + 1) :=
      (mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg p)).trans hR
    have h2 : (L : ℝ) * (K + η) ≤ p * (C / 2 * s) := by
      have e : (p : ℝ) * (C / 2 * s) = 3 * (p * s) * ((K + η) / η) := by rw [hC]; ring
      rw [e]
      have e2 : (L : ℝ) * (K + η) = L * η * ((K + η) / η) := by field_simp
      rw [e2]
      exact mul_le_mul_of_nonneg_right hL3.le (by positivity)
    have h3 : (L : ℝ) * K ≤ L * ∑ n ∈ range R, M c (n + 1) := by nlinarith
    exact le_of_mul_le_mul_left h3 hL0'

/-- **Main theorem.** Let `I` be an interval of positive numbers with infimum `0` and `M` a
symmetric, monotone, repetition invariant mean on `I`. If `M` is a weak-Hardy mean, then its
restriction to `(0,ε)` is a Hardy mean for some `ε ∈ I`. -/
theorem exists_isHardyOn (hI : I.OrdConnected) (hpos : ∀ x ∈ I, 0 < x)
    (hinf : ∀ δ > 0, ∃ x ∈ I, x < δ) (hM : RegularMean I M) (hw : IsWeakHardyOn I M) :
    ∃ ε ∈ I, IsHardyOn (Set.Ioo 0 ε) M := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x0, hx0, -⟩ := hinf 1 one_pos
  have hsub : ∀ ε ∈ I, Set.Ioo 0 ε ⊆ I := fun ε hε y hy => by
    obtain ⟨z, hz, hzy⟩ := hinf y hy.1
    exact hI.out hz hε ⟨hzy.le, hy.2.le⟩
  have key : ∀ j : ℕ, ∃ c : ℕ → ℝ, (∀ i, c i ∈ I) ∧ (∀ i, c i ≤ x0) ∧
      (∀ m, ∑ i ∈ range m, c i ≤ (1 / 2 : ℝ) ^ j) ∧ ∃ R, (j : ℝ) ≤ ∑ n ∈ range R, M c (n + 1) := by
    intro j
    have hη : (0 : ℝ) < (1 / 2) ^ j := by positivity
    obtain ⟨ε, hε, hεlt⟩ := hinf (min x0 ((1 / 2) ^ j / 2)) (lt_min (hpos _ hx0) (by positivity))
    obtain ⟨c, h1, h2, h3, h4⟩ := exists_bad hM hpos (hsub ε hε) (hcon ε hε) hη
      (by linarith [min_le_right x0 ((1 / 2 : ℝ) ^ j / 2)]) (Nat.cast_nonneg j)
    exact ⟨c, h1, fun i => (h2 i).trans (hεlt.le.trans (min_le_left _ _)), h3, h4⟩
  choose c hcI hcx hcm R hR using key
  have hbdd : ∀ i, BddAbove (Set.range fun j => c j i) := fun i =>
    ⟨x0, by rintro _ ⟨j, rfl⟩; exact hcx j i⟩
  set a : ℕ → ℝ := fun i => ⨆ j, c j i with ha
  have hle : ∀ j i, c j i ≤ a i := fun j i => le_ciSup (hbdd i) j
  have haI : ∀ i, a i ∈ I := fun i =>
    hI.out (hcI 0 i) hx0 ⟨hle 0 i, ciSup_le fun j => hcx j i⟩
  have hc0 : ∀ j i, 0 ≤ c j i := fun j i => (hpos _ (hcI j i)).le
  have hcs : ∀ i, Summable fun j => c j i := fun i => by
    refine Summable.of_nonneg_of_le (fun j => hc0 j i) (fun j => ?_) summable_geometric_two
    exact (single_le_sum (f := c j) (fun k _ => hc0 j k) (self_mem_range_succ i)).trans (hcm j _)
  have has : Summable a := by
    refine summable_of_sum_range_le (c := 2) (fun i => (hpos _ (haI i)).le) fun m => ?_
    calc ∑ i ∈ range m, a i ≤ ∑ i ∈ range m, ∑' j, c j i :=
          sum_le_sum fun i _ => ciSup_le fun j => (hcs i).le_tsum j fun k _ => hc0 k i
      _ = ∑' j, ∑ i ∈ range m, c j i := (Summable.tsum_finsetSum fun i _ => hcs i).symm
      _ ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ j :=
          (summable_sum fun i _ => hcs i).tsum_le_tsum (fun j => hcm j m) summable_geometric_two
      _ = 2 := tsum_geometric_two
  have hfin := hw a haI has
  obtain ⟨j, hj⟩ := exists_nat_gt (∑' n, M a (n + 1))
  have h1 : ∑ n ∈ range (R j), M (c j) (n + 1) ≤ ∑ n ∈ range (R j), M a (n + 1) :=
    sum_le_sum fun n _ => hM.mono _ _ _ n.succ_pos (hcI j) haI fun i _ => hle j i
  have h2 := hfin.sum_le_tsum (range (R j)) fun n _ => (mean_pos hM hpos haI n).le
  linarith [hR j]

/-! ### Homogeneous means -/

/-- For a homogeneous, symmetric, monotone, repetition invariant mean on `(0,∞)` the Hardy and the
weak Hardy properties coincide. -/
theorem isHardyOn_iff_of_homogeneous (hM : RegularMean (Set.Ioi 0) M)
    (hh : ∀ (a : ℕ → ℝ) (n : ℕ) (t : ℝ), 0 < n → 0 < t → (∀ i, 0 < a i) →
      M (fun i => t * a i) n = t * M a n) :
    IsHardyOn (Set.Ioi 0) M ↔ IsWeakHardyOn (Set.Ioi 0) M := by
  constructor
  · rintro ⟨C, hC⟩ a ha hs
    exact (hC a ha hs).1
  · intro hw
    obtain ⟨ε, hε, C, hC⟩ := exists_isHardyOn (I := Set.Ioi 0) Set.ordConnected_Ioi (fun x hx => hx)
      (fun δ hδ => ⟨δ / 2, half_pos hδ, half_lt_self hδ⟩) hM hw
    have hε' : 0 < ε := hε
    refine ⟨C, fun a ha hs => ?_⟩
    have ha' : ∀ i, 0 < a i := ha
    have hT : 0 < ∑' i, a i := hs.tsum_pos (fun i => (ha' i).le) 0 (ha' 0)
    set t := ε / (2 * ∑' i, a i) with ht
    have ht0 : 0 < t := by positivity
    have hsmall : ∀ i, t * a i ∈ Set.Ioo 0 ε := fun i => by
      refine ⟨mul_pos ht0 (ha' i), ?_⟩
      have h1 : a i ≤ ∑' i, a i := hs.le_tsum i fun j _ => (ha' j).le
      calc t * a i ≤ t * ∑' i, a i := mul_le_mul_of_nonneg_left h1 ht0.le
        _ = ε / 2 := by rw [ht]; field_simp
        _ < ε := half_lt_self hε'
    obtain ⟨h1, h2⟩ := hC _ hsmall (hs.mul_left t)
    simp only [fun n : ℕ => hh a (n + 1) t n.succ_pos ht0 ha'] at h1 h2
    rw [summable_mul_left_iff ht0.ne'] at h1
    rw [tsum_mul_left, tsum_mul_left] at h2
    exact ⟨h1, le_of_mul_le_mul_left (by linarith) ht0⟩

/-! ### Quasi-arithmetic means -/

/-- The quasi-arithmetic mean generated by `f` on `I`:
`f⁻¹((f (a 0) + ⋯ + f (a (n-1))) / n)`. -/
noncomputable def qam (f : ℝ → ℝ) (I : Set ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  Function.invFunOn f I ((∑ i ∈ range n, f (a i)) / n)

lemma qam_spec {f : ℝ → ℝ} (hI : I.OrdConnected) (hf : ContinuousOn f I) {a : ℕ → ℝ}
    (ha : ∀ i, a i ∈ I) {n : ℕ} (hn : 0 < n) :
    qam f I a n ∈ I ∧ f (qam f I a n) = (∑ i ∈ range n, f (a i)) / n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : Convex ℝ (f '' I) :=
    (hI.isPreconnected.image f hf).ordConnected.convex
  have h : (∑ i ∈ range n, f (a i)) / n ∈ f '' I := by
    have := hc.sum_mem (t := range n) (w := fun _ => (n : ℝ)⁻¹) (z := fun i => f (a i))
      (fun _ _ => by positivity) (by simp [hn']) fun i _ => ⟨a i, ha i, rfl⟩
    rwa [← smul_sum, smul_eq_mul, inv_mul_eq_div] at this
  exact ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩

lemma regularMean_qam {f : ℝ → ℝ} (hI : I.OrdConnected) (hf : ContinuousOn f I)
    (hm : StrictMonoOn f I) : RegularMean I (qam f I) := by
  have hle : ∀ (a b : ℕ → ℝ) (m n : ℕ), 0 < m → 0 < n → (∀ i, a i ∈ I) → (∀ i, b i ∈ I) →
      (∑ i ∈ range m, f (a i)) / m ≤ (∑ i ∈ range n, f (b i)) / n → qam f I a m ≤ qam f I b n := by
    intro a b m n hm0 hn0 ha hb h
    obtain ⟨h1, h2⟩ := qam_spec hI hf ha hm0
    obtain ⟨h3, h4⟩ := qam_spec hI hf hb hn0
    rwa [← hm.le_iff_le h1 h3, h2, h4]
  refine ⟨fun a n hn ha x hx y hy h => ?_, fun a b n hn ha hb h => ?_,
    fun a b n σ hn ha hb h => ?_, fun a n m hn hm0 ha => ?_⟩
  · obtain ⟨h1, h2⟩ := qam_spec hI hf ha hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    constructor
    · rw [← hm.le_iff_le hx h1, h2, le_div_iff₀ hn']
      calc f x * n = ∑ _i ∈ range n, f x := by simp [mul_comm]
        _ ≤ _ := sum_le_sum fun i hi =>
          (hm.le_iff_le hx (ha i)).2 (h i (mem_range.1 hi)).1
    · rw [← hm.le_iff_le h1 hy, h2, div_le_iff₀ hn']
      calc ∑ i ∈ range n, f (a i) ≤ ∑ _i ∈ range n, f y := sum_le_sum fun i hi =>
            (hm.le_iff_le (ha i) hy).2 (h i (mem_range.1 hi)).2
        _ = f y * n := by simp [mul_comm]
  · exact hle a b n n hn hn ha hb (div_le_div_of_nonneg_right
      (sum_le_sum fun i hi => (hm.le_iff_le (ha i) (hb i)).2 (h i (mem_range.1 hi)))
      (Nat.cast_nonneg n))
  · have e : ∑ i ∈ range n, f (a i) = ∑ i ∈ range n, f (b i) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => f (a i)), ← Fin.sum_univ_eq_sum_range (fun i => f (b i)),
        ← Equiv.sum_comp σ fun i : Fin n => f (a i)]
      exact sum_congr rfl fun i _ => by rw [h i]
    unfold qam; rw [e]
  · unfold qam
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
    rw [block_sum (fun i => f (a i)) hm0]
    congr 1
    push_cast
    rw [mul_comm (n : ℝ), mul_div_mul_left _ _ hm']

/-- Theorem 3.1 of the source (Theorem 2 of the preprint): the property on `(0,ε)` gives the weak Hardy property on `I`. -/
lemma isWeakHardyOn_of_isHardyOn {f : ℝ → ℝ} (hI : I.OrdConnected) (hpos : ∀ x ∈ I, 0 < x)
    (hinf : ∀ δ > 0, ∃ x ∈ I, x < δ) (hf : ContinuousOn f I) (hm : StrictMonoOn f I) {ε : ℝ}
    (hε : ε ∈ I) (h : IsHardyOn (Set.Ioo 0 ε) (qam f I)) : IsWeakHardyOn I (qam f I) := by
  intro a ha hs
  obtain ⟨C, hC⟩ := h
  obtain ⟨z, hz, hzε⟩ := hinf ε (hpos _ hε)
  obtain ⟨y, hy, hyz⟩ := hinf z (hpos _ hz)
  have hM := regularMean_qam hI hf hm
  have hf1 : f y < f z := hm hy hz hyz
  obtain ⟨n1, hn1⟩ : ∃ n1, ∀ i ≥ n1, a i < y := by
    have := hs.tendsto_atTop_zero.eventually (gt_mem_nhds (hpos _ hy))
    exact Filter.eventually_atTop.1 this
  set D := ∑ i ∈ range n1, (f (a i) - f y) with hD
  obtain ⟨n0, hn0⟩ := exists_nat_gt (max (n1 : ℝ) (D / (f z - f y)))
  have h01 : n1 ≤ n0 := by exact_mod_cast ((le_max_left _ _).trans_lt hn0).le
  have hDn : D < n0 * (f z - f y) := by
    rw [← div_lt_iff₀ (by linarith)]; exact (le_max_right _ _).trans_lt hn0
  have hstart : ∑ i ∈ range n0, f (a i) ≤ ∑ _i ∈ range n0, f z := by
    have e1 : ∑ i ∈ range n0, (f (a i) - f y) ≤ D := by
      rw [← sum_range_add_sum_Ico _ h01]
      have : ∑ i ∈ Ico n1 n0, (f (a i) - f y) ≤ 0 := sum_nonpos fun i hi =>
        sub_nonpos.2 (hm (ha i) hy (hn1 i (mem_Ico.1 hi).1)).le
      linarith
    rw [sum_sub_distrib] at e1
    simp only [sum_const, card_range, nsmul_eq_mul] at e1 ⊢
    linarith
  let b : ℕ → ℝ := fun i => if i < n0 then z else a i
  have hbJ : ∀ i, b i ∈ Set.Ioo 0 ε := fun i => by
    simp only [b]; split_ifs with hi
    · exact ⟨hpos _ hz, hzε⟩
    · exact ⟨hpos _ (ha i), (hn1 i (by omega)).trans (hyz.trans hzε)⟩
  have hbI : ∀ i, b i ∈ I := fun i => by simp only [b]; split_ifs; exacts [hz, ha i]
  have hbs : Summable b := by
    refine (summable_nat_add_iff n0).1 ?_
    have : (fun i => b (i + n0)) = fun i => a (i + n0) := by funext i; simp [b]
    rw [this]; exact (summable_nat_add_iff n0).2 hs
  have h1 := (hC b hbJ hbs).1
  refine (summable_nat_add_iff n0).1 (Summable.of_nonneg_of_le
    (fun n => (mean_pos hM hpos ha _).le) (fun n => ?_) ((summable_nat_add_iff n0).2 h1))
  obtain ⟨h2, h3⟩ := qam_spec hI hf ha (Nat.succ_pos (n + n0))
  obtain ⟨h4, h5⟩ := qam_spec hI hf hbI (Nat.succ_pos (n + n0))
  rw [← hm.le_iff_le h2 h4]
  erw [h3, h5]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsplit : n0 ≤ (n + n0).succ := by omega
  rw [← sum_range_add_sum_Ico _ hsplit, ← sum_range_add_sum_Ico (fun i => f (b i)) hsplit]
  refine add_le_add ?_ (le_of_eq ?_)
  · refine hstart.trans (le_of_eq (sum_congr rfl fun i hi => ?_))
    simp [b, mem_range.1 hi]
  · refine sum_congr rfl fun i hi => ?_
    simp [b, not_lt.2 (mem_Ico.1 hi).1]

lemma qam_neg {f : ℝ → ℝ} (hI : I.OrdConnected) (hf : ContinuousOn f I) (hi : Set.InjOn f I)
    {a : ℕ → ℝ} (ha : ∀ i, a i ∈ I) (n : ℕ) :
    qam (fun x => -f x) I a (n + 1) = qam f I a (n + 1) := by
  obtain ⟨h1, h2⟩ := qam_spec hI hf ha n.succ_pos
  obtain ⟨h3, h4⟩ := qam_spec (f := fun x => -f x) hI hf.neg ha n.succ_pos
  refine hi h3 h1 ?_
  rw [sum_neg_distrib, neg_div] at h4
  exact (neg_injective h4).trans h2.symm

/-- **The conjecture for positive intervals.** Let `I` be an interval of positive numbers with infimum `0`
and `f` continuous and strictly monotone on `I`. The quasi-arithmetic mean generated by `f` is a
weak-Hardy mean if and only if its restriction to some interval `(0,ε)`, `ε ∈ I`, is a Hardy
mean. -/
theorem quasiArithmetic_isWeakHardyOn_iff {f : ℝ → ℝ} (hI : I.OrdConnected)
    (hpos : ∀ x ∈ I, 0 < x) (hinf : ∀ δ > 0, ∃ x ∈ I, x < δ) (hf : ContinuousOn f I)
    (hm : StrictMonoOn f I ∨ StrictAntiOn f I) :
    IsWeakHardyOn I (qam f I) ↔ ∃ ε ∈ I, IsHardyOn (Set.Ioo 0 ε) (qam f I) := by
  have main : ∀ g : ℝ → ℝ, ContinuousOn g I → StrictMonoOn g I →
      (IsWeakHardyOn I (qam g I) ↔ ∃ ε ∈ I, IsHardyOn (Set.Ioo 0 ε) (qam g I)) := fun g hg hgm =>
    ⟨exists_isHardyOn hI hpos hinf (regularMean_qam hI hg hgm),
      fun ⟨_, hε, h⟩ => isWeakHardyOn_of_isHardyOn hI hpos hinf hg hgm hε h⟩
  rcases hm with hm | hm
  · exact main f hf hm
  · have hsub : ∀ ε ∈ I, Set.Ioo 0 ε ⊆ I := fun ε hε y hy => by
      obtain ⟨z, hz, hzy⟩ := hinf y hy.1
      exact hI.out hz hε ⟨hzy.le, hy.2.le⟩
    have e : ∀ a : ℕ → ℝ, (∀ i, a i ∈ I) →
        (fun n : ℕ => qam (fun x => -f x) I a (n + 1)) = fun n => qam f I a (n + 1) :=
      fun a ha => funext fun n => qam_neg hI hf hm.injOn ha n
    have h := main (fun x => -f x) hf.neg fun x hx y hy hxy => neg_lt_neg (hm hx hy hxy)
    have h1 : IsWeakHardyOn I (qam (fun x => -f x) I) ↔ IsWeakHardyOn I (qam f I) := by
      unfold IsWeakHardyOn
      exact forall_congr' fun a => forall_congr' fun ha => by rw [e a ha]
    have h2 : ∀ ε ∈ I, (IsHardyOn (Set.Ioo 0 ε) (qam (fun x => -f x) I) ↔
        IsHardyOn (Set.Ioo 0 ε) (qam f I)) := fun ε hε => by
      unfold IsHardyOn
      refine exists_congr fun C => forall_congr' fun a => forall_congr' fun ha => ?_
      rw [e a fun i => hsub ε hε (ha i)]
    rw [← h1, h]
    exact exists_congr fun ε => and_congr_right fun hε => h2 ε hε

/-- **The conjecture of Pasteczka.** Let `I ⊆ [0,∞)` be an interval with infimum `0` that contains
positive numbers, and let `f` be continuous and strictly monotone on `I`. The quasi-arithmetic mean
generated by `f` is a weak Hardy mean if and only if its restriction to `(0,ε)` is a Hardy mean for
some positive `ε ∈ I`. -/
theorem conjecture {f : ℝ → ℝ} (hI : I.OrdConnected) (h0 : ∀ x ∈ I, 0 ≤ x)
    (hinf : ∀ δ > 0, ∃ x ∈ I, 0 < x ∧ x < δ) (hf : ContinuousOn f I)
    (hm : StrictMonoOn f I ∨ StrictAntiOn f I) :
    IsWeakHardyOn I (qam f I) ↔ ∃ ε ∈ I, 0 < ε ∧ IsHardyOn (Set.Ioo 0 ε) (qam f I) := by
  set J : Set ℝ := I ∩ Set.Ioi 0 with hJ
  have hJI : J ⊆ I := Set.inter_subset_left
  have hJo : J.OrdConnected := hI.inter Set.ordConnected_Ioi
  have hinj : Set.InjOn f I := hm.elim StrictMonoOn.injOn StrictAntiOn.injOn
  have hsub : ∀ ε ∈ J, Set.Ioo 0 ε ⊆ J := fun ε hε y hy => by
    obtain ⟨z, hz, -, hzy⟩ := hinf y hy.1
    exact ⟨hI.out hz hε.1 ⟨hzy.le, hy.2.le⟩, hy.1⟩
  have e : ∀ a : ℕ → ℝ, (∀ i, a i ∈ J) →
      (fun n : ℕ => qam f J a (n + 1)) = fun n => qam f I a (n + 1) := fun a ha => by
    funext n
    obtain ⟨h1, h2⟩ := qam_spec hJo (hf.mono hJI) ha n.succ_pos
    obtain ⟨h3, h4⟩ := qam_spec hI hf (fun i => hJI (ha i)) n.succ_pos
    exact hinj (hJI h1) h3 (h2.trans h4.symm)
  have hpos : ∀ x ∈ J, 0 < x := fun x hx => hx.2
  have main := quasiArithmetic_isWeakHardyOn_iff hJo hpos
    (fun δ hδ => (hinf δ hδ).imp fun x hx => ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩) (hf.mono hJI)
    (hm.imp (fun h => h.mono hJI) fun h => h.mono hJI)
  have hJw : IsWeakHardyOn J (qam f J) ↔ IsWeakHardyOn I (qam f I) := by
    constructor
    · intro hw a ha hs
      obtain ⟨x, hx, hx0, -⟩ := hinf 1 one_pos
      let b : ℕ → ℝ := fun i => max (a i) (x * (1 / 2) ^ i)
      have hbpos : ∀ i, 0 < x * (1 / 2 : ℝ) ^ i := fun i => by positivity
      have hbx : ∀ i, x * (1 / 2 : ℝ) ^ i ≤ x := fun i =>
        mul_le_of_le_one_right hx0.le (pow_le_one₀ (by norm_num) (by norm_num))
      have hbJ : ∀ i, b i ∈ J := fun i => by
        have hp : 0 < b i := (hbpos i).trans_le (le_max_right _ _)
        refine ⟨?_, hp⟩
        rcases max_choice (a i) (x * (1 / 2) ^ i) with h | h
        · simp only [b, h]; exact ha i
        · rcases le_total (a i) x with h' | h'
          · exact hI.out (ha i) hx ⟨le_max_left _ _, max_le h' (hbx i)⟩
          · simp only [b, max_eq_left ((hbx i).trans h')]; exact ha i
      have hbs : Summable b := by
        refine Summable.of_nonneg_of_le (fun i => (hpos _ (hbJ i)).le) (fun i => ?_)
          (hs.add (summable_geometric_two.mul_left x))
        exact max_le (le_add_of_nonneg_right (hbpos i).le) (le_add_of_nonneg_left (h0 _ (ha i)))
      have h1 := hw b hbJ hbs
      rw [e b hbJ] at h1
      refine Summable.of_nonneg_of_le (fun n => h0 _ (qam_spec hI hf ha n.succ_pos).1)
        (fun n => ?_) h1
      have hbI : ∀ i, b i ∈ I := fun i => hJI (hbJ i)
      obtain ⟨h2, h3⟩ := qam_spec hI hf ha n.succ_pos
      obtain ⟨h4, h5⟩ := qam_spec hI hf hbI n.succ_pos
      have hn : (0 : ℝ) ≤ ((n.succ : ℕ) : ℝ) := Nat.cast_nonneg _
      rcases hm with hm | hm
      · refine (hm.le_iff_le h2 h4).1 ?_
        rw [h3, h5]
        exact div_le_div_of_nonneg_right
          (sum_le_sum fun i _ => (hm.le_iff_le (ha i) (hbI i)).2 (le_max_left _ _)) hn
      · refine (hm.le_iff_ge h4 h2).1 ?_
        rw [h3, h5]
        exact div_le_div_of_nonneg_right
          (sum_le_sum fun i _ => (hm.le_iff_ge (hbI i) (ha i)).2 (le_max_left _ _)) hn
    · intro hw a ha hs
      rw [e a ha]
      exact hw a (fun i => hJI (ha i)) hs
  rw [← hJw, main]
  constructor
  · rintro ⟨ε, hε, C, hC⟩
    refine ⟨ε, hε.1, hε.2, C, fun a ha hs => ?_⟩
    rw [← e a fun i => hsub ε hε (ha i)]
    exact hC a ha hs
  · rintro ⟨ε, hε, hε0, C, hC⟩
    refine ⟨ε, ⟨hε, hε0⟩, C, fun a ha hs => ?_⟩
    rw [e a fun i => hsub ε ⟨hε, hε0⟩ (ha i)]
    exact hC a ha hs

end OAMD.WeakHardy
