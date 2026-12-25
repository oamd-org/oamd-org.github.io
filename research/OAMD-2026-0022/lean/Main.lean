import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The slowest fair group-drawing coupon collector

A fair (uniform `l`-regular) model on a finite set `V` is a nonempty family `E` of `l`-subsets of `V`
such that all points lie in equally many blocks.  Blocks are drawn independently and uniformly from `E`;
`T` is the first time the drawn blocks cover `V`.  With `n = |V|`, `k = n - l`:

* `P(T > t) ≤ n (k/n)^t - (k-1) (k(k-1)/(n(n-1)))^(t-1)` for every `t ≥ 1`;
* `E[T] ≤ 1 + n k / l - (k-1)/(1 - k(k-1)/(n(n-1)))`;
* for `k ≥ 2`, equality in the second bound holds iff the complements of the blocks form a Steiner
  system `S(2,k,n)`.
-/

open Finset MeasureTheory
open scoped ENNReal

namespace OAMD.SlowFair

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A uniform `l`-regular ("fair") model. -/
structure IsFair (E : Finset (Finset V)) (l : ℕ) : Prop where
  nonempty : E.Nonempty
  card_eq : ∀ e ∈ E, e.card = l
  regular : ∃ r, ∀ v, (E.filter (fun e => v ∈ e)).card = r

/-- `P(T > t)`: the proportion of the sequences of `t` blocks whose union is not all of `V`. -/
noncomputable def tail (E : Finset (Finset V)) (t : ℕ) : ℝ :=
  (((Fintype.piFinset fun _ : Fin t => E).filter
    fun f => (univ.biUnion f : Finset V) ≠ univ).card : ℝ) / (E.card : ℝ) ^ t

/-- `E[T] = ∑_{t ≥ 0} P(T > t)`. -/
noncomputable def expTime (E : Finset (Finset V)) : ℝ := ∑' t, tail E t

/-- The complements of the blocks form a Steiner system `S(2, n-l, n)`. -/
def CoSteiner (E : Finset (Finset V)) : Prop :=
  ∀ u v : V, u ≠ v → ∃! e, e ∈ E ∧ u ∉ e ∧ v ∉ e

/-- The bound for `P(T > t)`, `t ≥ 1`. -/
noncomputable def bnd (n k : ℝ) (t : ℕ) : ℝ :=
  n * (k / n) ^ t - (k - 1) * (k * (k - 1) / (n * (n - 1))) ^ (t - 1)

/-- points not yet seen -/
def unseen {t : ℕ} (f : Fin t → Finset V) : Finset V := univ.filter fun v => ∀ i, v ∉ f i

/-- blocks missing `v` -/
def miss (E : Finset (Finset V)) (v : V) : ℕ := (E.filter fun e => v ∉ e).card

/-- blocks missing both points of `p` -/
def miss2 (E : Finset (Finset V)) (p : V × V) : ℕ := (E.filter fun e => p.1 ∉ e ∧ p.2 ∉ e).card

lemma bad_iff {t : ℕ} (f : Fin t → Finset V) :
    (univ.biUnion f : Finset V) ≠ univ ↔ 0 < (unseen f).card := by
  rw [card_pos, ne_eq, eq_univ_iff_forall]
  push Not
  constructor
  · rintro ⟨x, hx⟩; exact ⟨x, by simpa [unseen] using hx⟩
  · rintro ⟨x, hx⟩; exact ⟨x, by simpa [unseen] using hx⟩

lemma sum_unseen (E : Finset (Finset V)) (t : ℕ) :
    ∑ f ∈ Fintype.piFinset (fun _ : Fin t => E), (unseen f).card = ∑ v, miss E v ^ t := by
  simp_rw [unseen, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← card_filter]
  have : (Fintype.piFinset fun _ : Fin t => E).filter (fun f => ∀ i, v ∉ f i)
      = Fintype.piFinset fun _ : Fin t => E.filter fun e => v ∉ e := by
    ext f; simp [Fintype.mem_piFinset, forall_and]
  rw [this, Fintype.card_piFinset]; simp [miss]

lemma offDiag_unseen {t : ℕ} (f : Fin t → Finset V) :
    (unseen f).offDiag = (univ : Finset V).offDiag.filter
      fun p => ∀ i, p.1 ∉ f i ∧ p.2 ∉ f i := by
  ext p; simp only [unseen, mem_offDiag, mem_filter, mem_univ, true_and, forall_and]; tauto

lemma sum_pairs (E : Finset (Finset V)) (t : ℕ) :
    ∑ f ∈ Fintype.piFinset (fun _ : Fin t => E), (unseen f).offDiag.card
      = ∑ p ∈ (univ : Finset V).offDiag, miss2 E p ^ t := by
  simp_rw [offDiag_unseen, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← card_filter]
  have : (Fintype.piFinset fun _ : Fin t => E).filter (fun f => ∀ i, p.1 ∉ f i ∧ p.2 ∉ f i)
      = Fintype.piFinset fun _ : Fin t => E.filter fun e => p.1 ∉ e ∧ p.2 ∉ e := by
    ext f; simp [Fintype.mem_piFinset, forall_and]
  rw [this, Fintype.card_piFinset]; simp [miss2]

/-- the nonnegative defect `k x - x (x-1) - k 1[x>0]` -/
noncomputable def defect (k : ℝ) (x : ℕ) : ℝ :=
  k * x - ((x : ℝ) * x - x) - k * (if 0 < x then 1 else 0)

lemma defect_eq (k : ℝ) {x : ℕ} (h : 0 < x) : defect k x = ((x : ℝ) - 1) * (k - x) := by
  simp [defect, h]; ring

lemma defect_nonneg {k x : ℕ} (h : x ≤ k) : 0 ≤ defect (k : ℝ) x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [defect]
  · rw [defect_eq _ hx]
    have h1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
    have h2 : (x : ℝ) ≤ k := by exact_mod_cast h
    exact mul_nonneg (by linarith) (by linarith)

section
variable {E : Finset (Finset V)} {l k : ℕ}

lemma card_compl (h : IsFair E l) (hV : Fintype.card V = l + k) {e : Finset V} (he : e ∈ E) :
    (univ.filter fun v => v ∉ e).card = k := by
  have : (univ.filter fun v => v ∉ e) = eᶜ := by ext; simp
  rw [this, Finset.card_compl, h.card_eq e he, hV]; omega

lemma unseen_subset {t : ℕ} (f : Fin t → Finset V) (i : Fin t) :
    unseen f ⊆ univ.filter fun v => v ∉ f i := by
  intro v hv; simp only [unseen, mem_filter, mem_univ, true_and] at hv ⊢; exact hv i

lemma unseen_le (h : IsFair E l) (hV : Fintype.card V = l + k) {t : ℕ} (f : Fin (t + 1) → Finset V)
    (hf : f ∈ Fintype.piFinset fun _ : Fin (t + 1) => E) : (unseen f).card ≤ k := by
  rw [← card_compl h hV (Fintype.mem_piFinset.1 hf 0)]
  exact card_le_card (unseen_subset f 0)

lemma sum_miss (h : IsFair E l) (hV : Fintype.card V = l + k) : ∑ v, miss E v = E.card * k := by
  simp_rw [miss, card_filter]
  rw [sum_comm]
  simp_rw [← card_filter]
  rw [sum_congr rfl fun e he => card_compl h hV he]; simp

lemma sum_miss2 (h : IsFair E l) (hV : Fintype.card V = l + k) :
    ∑ p ∈ (univ : Finset V).offDiag, miss2 E p = E.card * (k * k - k) := by
  simp_rw [miss2, card_filter]
  rw [sum_comm]
  simp_rw [← card_filter]
  have : ∀ e ∈ E, ((univ : Finset V).offDiag.filter fun p => p.1 ∉ e ∧ p.2 ∉ e).card
      = k * k - k := by
    intro e he
    have h2 : ((univ : Finset V).offDiag.filter fun p => p.1 ∉ e ∧ p.2 ∉ e)
        = (univ.filter fun v => v ∉ e).offDiag := by
      ext p; simp only [mem_offDiag, mem_filter, mem_univ, true_and]; tauto
    rw [h2, offDiag_card, card_compl h hV he]
  rw [sum_congr rfl this]; simp

lemma miss_eq (h : IsFair E l) (hV : Fintype.card V = l + k) (hl : 1 ≤ l) (v : V) :
    (miss E v : ℝ) = E.card * (k / (l + k : ℝ)) := by
  obtain ⟨r, hr⟩ := h.regular
  have h1 : ∀ v, miss E v + r = E.card := by
    intro v
    rw [← hr v, miss, add_comm]; exact card_filter_add_card_filter_not _
  have h2 : ∀ w, miss E w = miss E v := fun w => by have := h1 w; have := h1 v; omega
  have h3 := sum_miss h hV
  rw [sum_congr rfl fun w _ => h2 w] at h3
  simp only [sum_const, card_univ, hV, smul_eq_mul] at h3
  have h4 : ((l : ℝ) + k) * miss E v = E.card * k := by exact_mod_cast h3
  have h5 : (0 : ℝ) < l + k := by
    have : (1 : ℝ) ≤ l := by exact_mod_cast hl
    positivity
  field_simp; linarith

/-- master identity: `k · #bad = k ∑ X - ∑ X(X-1) - ∑ defect` -/
lemma master (h : IsFair E l) (hV : Fintype.card V = l + k) (hl : 1 ≤ l) (t : ℕ) :
    (k : ℝ) * (((Fintype.piFinset fun _ : Fin t => E).filter
      fun f => (univ.biUnion f : Finset V) ≠ univ).card : ℝ)
    = k * ((l + k : ℝ) * (E.card * (k / (l + k : ℝ))) ^ t)
      - ∑ p ∈ (univ : Finset V).offDiag, (miss2 E p : ℝ) ^ t
      - ∑ f ∈ Fintype.piFinset (fun _ : Fin t => E), defect (k : ℝ) (unseen f).card := by
  have e1 : ∑ f ∈ Fintype.piFinset (fun _ : Fin t => E), ((unseen f).card : ℝ)
      = (l + k : ℝ) * (E.card * (k / (l + k : ℝ))) ^ t := by
    have := congrArg (Nat.cast : ℕ → ℝ) (sum_unseen E t)
    push_cast at this
    rw [this, sum_congr rfl fun v _ => by rw [miss_eq h hV hl v]]
    simp [hV]
  have e2 : ∑ f ∈ Fintype.piFinset (fun _ : Fin t => E),
      (((unseen f).card : ℝ) * (unseen f).card - (unseen f).card)
      = ∑ p ∈ (univ : Finset V).offDiag, (miss2 E p : ℝ) ^ t := by
    have := congrArg (Nat.cast : ℕ → ℝ) (sum_pairs E t)
    push_cast at this
    rw [← this]
    refine sum_congr rfl fun f _ => ?_
    rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring
  have e3 : (((Fintype.piFinset fun _ : Fin t => E).filter
      fun f => (univ.biUnion f : Finset V) ≠ univ).card : ℝ)
      = ∑ f ∈ Fintype.piFinset (fun _ : Fin t => E),
        (if 0 < (unseen f).card then (1 : ℝ) else 0) := by
    rw [card_filter]; push_cast
    exact sum_congr rfl fun f _ => by simp only [bad_iff]
  simp only [defect, sum_sub_distrib, ← mul_sum]
  rw [sum_sub_distrib] at e2
  rw [← e1, ← e2, e3]; ring

/-- the ratio `θ = k(k-1)/(n(n-1))`, `n = l + k` -/
noncomputable def theta (l k : ℕ) : ℝ := (k : ℝ) * (k - 1) / ((l + k : ℝ) * (l + k - 1))

lemma nn_pos (hl : 1 ≤ l) (hk : 1 ≤ k) : (0 : ℝ) < (l + k : ℝ) * (l + k - 1) := by
  have h1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have h2 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact mul_pos (by linarith) (by linarith)

lemma theta_mul (hl : 1 ≤ l) (hk : 1 ≤ k) :
    ((l + k : ℝ) * (l + k - 1)) * theta l k = (k : ℝ) * (k - 1) :=
  mul_div_cancel₀ _ (nn_pos hl hk).ne'

lemma theta_nonneg (hl : 1 ≤ l) (hk : 1 ≤ k) : 0 ≤ theta l k := by
  have h2 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (nn_pos hl hk).le

lemma theta_lt_one (hl : 1 ≤ l) (hk : 1 ≤ k) : theta l k < 1 := by
  have h1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have h2 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [theta, div_lt_one (nn_pos hl hk)]; nlinarith

omit [DecidableEq V] in
lemma card_pairs (hV : Fintype.card V = l + k) :
    (((univ : Finset V).offDiag.card : ℕ) : ℝ) = (l + k : ℝ) * (l + k - 1) := by
  rw [offDiag_card, card_univ, hV, Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring

lemma sum_miss2_real (h : IsFair E l) (hV : Fintype.card V = l + k) (hl : 1 ≤ l) (hk : 1 ≤ k) :
    ∑ p ∈ (univ : Finset V).offDiag, (miss2 E p : ℝ)
      = ((l + k : ℝ) * (l + k - 1)) * (E.card * theta l k) := by
  have := congrArg (Nat.cast : ℕ → ℝ) (sum_miss2 h hV)
  push_cast [Nat.cast_sub (Nat.le_mul_self k)] at this
  rw [this]
  have := theta_mul hl hk
  linear_combination (-(E.card : ℝ)) * this

lemma jensen (h : IsFair E l) (hV : Fintype.card V = l + k) (hl : 1 ≤ l) (hk : 1 ≤ k) (t : ℕ) :
    ((l + k : ℝ) * (l + k - 1)) * (E.card * theta l k) ^ t
      ≤ ∑ p ∈ (univ : Finset V).offDiag, (miss2 E p : ℝ) ^ t := by
  have hN := nn_pos hl hk
  have hc := card_pairs (V := V) hV
  have := Real.pow_arith_mean_le_arith_mean_pow (univ : Finset V).offDiag
    (fun _ => ((l + k : ℝ) * (l + k - 1))⁻¹) (fun p => (miss2 E p : ℝ))
    (fun _ _ => (inv_pos.2 hN).le)
    (by rw [sum_const, nsmul_eq_mul, hc]; exact mul_inv_cancel₀ hN.ne')
    (fun _ _ => Nat.cast_nonneg _) t
  rw [← mul_sum, ← mul_sum, sum_miss2_real h hV hl hk, inv_mul_cancel_left₀ hN.ne',
    inv_mul_eq_div, le_div_iff₀ hN] at this
  linarith

/-- the exact gap between the bound and `P(T > t)` -/
lemma gap_eq (h : IsFair E l) (hV : Fintype.card V = l + k) (hl : 1 ≤ l) (hk : 1 ≤ k) (s : ℕ) :
    (k : ℝ) * (E.card : ℝ) ^ (s + 1) * (bnd (l + k) k (s + 1) - tail E (s + 1))
    = (∑ p ∈ (univ : Finset V).offDiag, (miss2 E p : ℝ) ^ (s + 1)
        - ((l + k : ℝ) * (l + k - 1)) * (E.card * theta l k) ^ (s + 1))
      + ∑ f ∈ Fintype.piFinset (fun _ : Fin (s + 1) => E), defect (k : ℝ) (unseen f).card := by
  have hb : (0 : ℝ) < E.card := by exact_mod_cast h.nonempty.card_pos
  have hbt : ((E.card : ℝ) ^ (s + 1)) ≠ 0 := (pow_pos hb _).ne'
  have m := master h hV hl (s + 1)
  have ht : (E.card : ℝ) ^ (s + 1) * tail E (s + 1)
      = (((Fintype.piFinset fun _ : Fin (s + 1) => E).filter
        fun f => (univ.biUnion f : Finset V) ≠ univ).card : ℝ) := by
    rw [tail, mul_div_cancel₀ _ hbt]
  rw [← ht] at m
  have hth := theta_mul hl hk
  have hB : bnd (l + k) k (s + 1)
      = (l + k : ℝ) * (k / (l + k : ℝ)) ^ (s + 1) - (k - 1) * theta l k ^ s := by
    simp [bnd, theta]
  rw [hB]
  rw [mul_pow] at m ⊢
  rw [pow_succ (theta l k) s]
  linear_combination (-1 : ℝ) * m + (E.card : ℝ) ^ (s + 1) * theta l k ^ s * hth

lemma defect_sum_nonneg (h : IsFair E l) (hV : Fintype.card V = l + k) (s : ℕ) :
    0 ≤ ∑ f ∈ Fintype.piFinset (fun _ : Fin (s + 1) => E), defect (k : ℝ) (unseen f).card :=
  sum_nonneg fun f hf => defect_nonneg (unseen_le h hV f hf)

/-- **Pointwise bound**: `P(T > t)` for every `t ≥ 1`. -/
theorem tail_le (h : IsFair E l) (hV : Fintype.card V = l + k) (hl : 1 ≤ l) (hk : 1 ≤ k)
    {t : ℕ} (ht : 1 ≤ t) : tail E t ≤ bnd (l + k) k t := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hb : (0 : ℝ) < E.card := by exact_mod_cast h.nonempty.card_pos
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have g := gap_eq h hV hl hk s
  have j := jensen h hV hl hk (s + 1)
  have d := defect_sum_nonneg h hV s
  have : 0 ≤ (k : ℝ) * (E.card : ℝ) ^ (s + 1) * (bnd (l + k) k (s + 1) - tail E (s + 1)) := by
    rw [g]; linarith
  have := nonneg_of_mul_nonneg_right this (mul_pos hk' (pow_pos hb _))
  linarith

/-- Equality at `t = 2` forces the Steiner property. -/
theorem coSteiner_of_eq_two (h : IsFair E l) (hV : Fintype.card V = l + k) (hl : 1 ≤ l)
    (hk : 2 ≤ k) (heq : tail E 2 = bnd (l + k) k 2) : CoSteiner E := by
  have hk1 : 1 ≤ k := by omega
  have hb : (0 : ℝ) < E.card := by exact_mod_cast h.nonempty.card_pos
  have hN := nn_pos hl hk1
  have g := gap_eq h hV hl hk1 1
  have j := jensen h hV hl hk1 2
  have d := defect_sum_nonneg h hV 1
  norm_num only [heq, sub_self, mul_zero] at g
  have d0 : ∑ f ∈ Fintype.piFinset (fun _ : Fin 2 => E), defect (k : ℝ) (unseen f).card = 0 := by
    linarith
  have j0 : ∑ p ∈ (univ : Finset V).offDiag, (miss2 E p : ℝ) ^ 2
      = ((l + k : ℝ) * (l + k - 1)) * (E.card * theta l k) ^ 2 := by
    linarith
  have var : ∑ p ∈ (univ : Finset V).offDiag, ((miss2 E p : ℝ) - E.card * theta l k) ^ 2 = 0 := by
    have : ∀ p : V × V, ((miss2 E p : ℝ) - E.card * theta l k) ^ 2
        = (miss2 E p : ℝ) ^ 2 - 2 * (E.card * theta l k) * miss2 E p
          + (E.card * theta l k) ^ 2 := fun p => by ring
    simp_rw [this]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, j0, sum_miss2_real h hV hl hk1, sum_const,
      nsmul_eq_mul, card_pairs hV]
    ring
  have hth : 0 < theta l k := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    exact div_pos (mul_pos (by linarith) (by linarith)) hN
  have pos : ∀ u v : V, u ≠ v → 0 < miss2 E (u, v) := by
    intro u v huv
    have := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 var (u, v) (by simpa using huv)
    have : (miss2 E (u, v) : ℝ) = E.card * theta l k := by
      have := pow_eq_zero_iff (two_ne_zero) |>.1 this; linarith
    have : (0 : ℝ) < miss2 E (u, v) := by rw [this]; exact mul_pos hb hth
    exact_mod_cast this
  intro u v huv
  obtain ⟨e, he⟩ := card_pos.1 (pos u v huv)
  simp only [mem_filter] at he
  refine ⟨e, he, ?_⟩
  rintro e' ⟨he', hu', hv'⟩
  by_contra hne
  -- the draw `(e, e')` has a strictly positive defect
  let f : Fin 2 → Finset V := ![e, e']
  have hf : f ∈ Fintype.piFinset fun _ : Fin 2 => E := by
    rw [Fintype.mem_piFinset]; intro i; fin_cases i
    · exact he.1
    · exact he'
  have z := (sum_eq_zero_iff_of_nonneg fun f hf => defect_nonneg (unseen_le h hV f hf)).1 d0 f hf
  have mu : u ∈ unseen f := by
    simp only [unseen, mem_filter, mem_univ, true_and]; intro i; fin_cases i
    · exact he.2.1
    · exact hu'
  have mv : v ∈ unseen f := by
    simp only [unseen, mem_filter, mem_univ, true_and]; intro i; fin_cases i
    · exact he.2.2
    · exact hv'
  have two : 1 < (unseen f).card := one_lt_card.2 ⟨u, mu, v, mv, huv⟩
  have lt : (unseen f).card < k := by
    refine lt_of_le_of_ne (unseen_le h hV f hf) fun hEq => hne ?_
    have s0 := eq_of_subset_of_card_le (unseen_subset f 0)
      (by rw [card_compl h hV (Fintype.mem_piFinset.1 hf 0), hEq])
    have s1 := eq_of_subset_of_card_le (unseen_subset f 1)
      (by rw [card_compl h hV (Fintype.mem_piFinset.1 hf 1), hEq])
    ext x
    have := congrArg (x ∈ ·) (s0.symm.trans s1)
    simp only [mem_filter, mem_univ, true_and, eq_iff_iff] at this
    exact (not_iff_not.1 this).symm
  rw [defect_eq _ (by omega)] at z
  have a1 : (1 : ℝ) < (unseen f).card := by exact_mod_cast two
  have a2 : ((unseen f).card : ℝ) < k := by exact_mod_cast lt
  exact absurd z (mul_pos (by linarith) (by linarith)).ne'

/-- Steiner complements attain the bound for every `t ≥ 1`. -/
theorem tail_eq_of_coSteiner (h : IsFair E l) (hV : Fintype.card V = l + k) (hl : 1 ≤ l)
    (hk : 1 ≤ k) (hS : CoSteiner E) {t : ℕ} (ht : 1 ≤ t) : tail E t = bnd (l + k) k t := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hb : (0 : ℝ) < E.card := by exact_mod_cast h.nonempty.card_pos
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hN := nn_pos hl hk
  have g := gap_eq h hV hl hk s
  have one : ∀ p ∈ (univ : Finset V).offDiag, (miss2 E p : ℝ) = 1 := by
    intro p hp
    have hp' : p.1 ≠ p.2 := by simpa using hp
    obtain ⟨e, he, hu⟩ := hS p.1 p.2 hp'
    have : miss2 E p = 1 := by
      rw [miss2, card_eq_one]
      refine ⟨e, ?_⟩
      ext e'; simp only [mem_filter, mem_singleton]
      exact ⟨fun h' => hu e' h', fun h' => h' ▸ he⟩
    exact_mod_cast this
  have c1 : (E.card : ℝ) * theta l k = 1 := by
    have a := sum_miss2_real h hV hl hk
    rw [sum_congr rfl one, sum_const, nsmul_eq_mul, card_pairs hV] at a
    exact (mul_left_cancel₀ hN.ne' a).symm
  have d0 : ∑ f ∈ Fintype.piFinset (fun _ : Fin (s + 1) => E),
      defect (k : ℝ) (unseen f).card = 0 := by
    refine sum_eq_zero fun f hf => ?_
    rcases Nat.lt_or_ge 1 (unseen f).card with h2 | h2
    · obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 h2
      obtain ⟨e, he, hun⟩ := hS u v huv
      have all : ∀ i, f i = e := fun i => hun _
        ⟨Fintype.mem_piFinset.1 hf i, (mem_filter.1 hu).2 i, (mem_filter.1 hv).2 i⟩
      have : unseen f = univ.filter fun v => v ∉ e := by
        ext x; simp [unseen, all]
      rw [defect_eq _ (by omega), this, card_compl h hV he.1]; ring
    · have : (unseen f).card = 0 ∨ (unseen f).card = 1 := by omega
      rcases this with h0 | h0 <;> simp [defect, h0]
  rw [d0, sum_congr rfl fun p hp => by rw [one p hp], c1, sum_const, nsmul_eq_mul,
    card_pairs hV] at g
  have : (k : ℝ) * (E.card : ℝ) ^ (s + 1) * (bnd (l + k) k (s + 1) - tail E (s + 1)) = 0 := by
    rw [g]; ring
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 (mul_pos hk' (pow_pos hb _)).ne'
  · linarith

lemma tail_nonneg (t : ℕ) : 0 ≤ tail E t := by unfold tail; positivity

lemma tail_zero (hV : Fintype.card V = l + k) (hl : 1 ≤ l) : tail E 0 = 1 := by
  have hne : (∅ : Finset V) ≠ univ := by
    intro h0
    have := congrArg Finset.card h0
    rw [card_empty, card_univ, hV] at this; omega
  have : ((Fintype.piFinset fun _ : Fin 0 => E).filter
      fun f => (univ.biUnion f : Finset V) ≠ univ) = Fintype.piFinset fun _ : Fin 0 => E := by
    refine filter_true_of_mem fun f _ => ?_
    simpa using hne
  rw [tail, this, Fintype.card_piFinset]; simp

/-- The value of the bound for `E[T]`. -/
noncomputable def maxTime (l k : ℕ) : ℝ :=
  1 + (l + k : ℝ) * k / l - (k - 1) / (1 - theta l k)

lemma hasSum_bnd (hl : 1 ≤ l) (hk : 1 ≤ k) :
    HasSum (fun s : ℕ => bnd (l + k) k (s + 1)) (maxTime l k - 1) := by
  have h1 : (0 : ℝ) < l := by exact_mod_cast hl
  have h2 : (0 : ℝ) < k := by exact_mod_cast hk
  have a := (hasSum_geometric_of_lt_one (r := (k : ℝ) / (l + k)) (by positivity)
    (by rw [div_lt_one (by positivity)]; linarith)).mul_left ((k : ℝ))
  have b := (hasSum_geometric_of_lt_one (theta_nonneg hl hk) (theta_lt_one hl hk)).mul_left
    ((k : ℝ) - 1)
  convert a.sub b using 1
  · funext s
    simp only [bnd, theta, Nat.add_sub_cancel, pow_succ]
    field_simp
  · have : (1 : ℝ) - k / (l + k) = l / (l + k) := by field_simp; ring
    rw [this, maxTime]; field_simp; ring

lemma summable_tail (h : IsFair E l) (hV : Fintype.card V = l + k) (hl : 1 ≤ l) (hk : 1 ≤ k) :
    Summable (tail E) := by
  rw [← summable_nat_add_iff 1]
  exact Summable.of_nonneg_of_le (fun _ => tail_nonneg _)
    (fun s => tail_le h hV hl hk (Nat.le_add_left 1 s)) (hasSum_bnd hl hk).summable

lemma expTime_eq (h : IsFair E l) (hV : Fintype.card V = l + k) (hl : 1 ≤ l) (hk : 1 ≤ k) :
    expTime E = 1 + ∑' s, tail E (s + 1) := by
  rw [expTime, (summable_tail h hV hl hk).tsum_eq_zero_add, tail_zero hV hl]

/-- **Main theorem.**  Upper bound for the expected coverage time of a fair model. -/
theorem expTime_le (h : IsFair E l) (hV : Fintype.card V = l + k) (hl : 1 ≤ l) (hk : 1 ≤ k) :
    expTime E ≤ maxTime l k := by
  have hB := hasSum_bnd hl hk
  have hs := (summable_nat_add_iff 1).2 (summable_tail h hV hl hk)
  have := hs.tsum_le_tsum (fun s => tail_le h hV hl hk (Nat.le_add_left 1 s)) hB.summable
  rw [hB.tsum_eq] at this
  rw [expTime_eq h hV hl hk]; linarith

/-- **Main theorem, equality case.** -/
theorem expTime_eq_iff (h : IsFair E l) (hV : Fintype.card V = l + k) (hl : 1 ≤ l) (hk : 2 ≤ k) :
    expTime E = maxTime l k ↔ CoSteiner E := by
  have hk1 : 1 ≤ k := by omega
  have hB := hasSum_bnd hl hk1
  have hs := (summable_nat_add_iff 1).2 (summable_tail h hV hl hk1)
  constructor
  · intro he
    refine coSteiner_of_eq_two h hV hl hk ?_
    by_contra hne
    have lt : tail E (1 + 1) < bnd (l + k) k (1 + 1) :=
      lt_of_le_of_ne (tail_le h hV hl hk1 (by norm_num)) hne
    have := Summable.tsum_lt_tsum (i := 1)
      (fun s => tail_le h hV hl hk1 (Nat.le_add_left 1 s)) lt hs hB.summable
    rw [hB.tsum_eq] at this
    rw [expTime_eq h hV hl hk1] at he; linarith
  · intro hS
    rw [expTime_eq h hV hl hk1, tsum_congr fun s =>
      tail_eq_of_coSteiner h hV hl hk1 hS (Nat.le_add_left 1 s), hB.tsum_eq]
    ring

/-- **Extremality.**  If some fair model `E₀` has complements forming a Steiner system, then it is
slowest among all fair models with the same parameters, for every `t` and in expectation, and the
expectation is attained only by Steiner complements (`k ≥ 2`). -/
theorem slowest {E₀ : Finset (Finset V)} (h : IsFair E l) (h₀ : IsFair E₀ l)
    (hV : Fintype.card V = l + k) (hl : 1 ≤ l) (hk : 2 ≤ k) (hS : CoSteiner E₀) :
    (∀ t, tail E t ≤ tail E₀ t) ∧ expTime E ≤ expTime E₀ ∧
      (expTime E = expTime E₀ ↔ CoSteiner E) := by
  have hk1 : 1 ≤ k := by omega
  have e0 := (expTime_eq_iff h₀ hV hl hk).2 hS
  refine ⟨fun t => ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [tail_zero hV hl, tail_zero hV hl]
    · rw [tail_eq_of_coSteiner h₀ hV hl hk1 hS ht]; exact tail_le h hV hl hk1 ht
  · rw [e0]; exact expTime_le h hV hl hk1
  · rw [e0]; exact expTime_eq_iff h hV hl hk

/-- The full (batch) model: all `l`-subsets. -/
def full (V : Type*) [Fintype V] [DecidableEq V] (l : ℕ) : Finset (Finset V) :=
  powersetCard l univ

lemma full_isFair (hV : Fintype.card V = l + k) : IsFair (full V l) l where
  nonempty := by rw [full, powersetCard_nonempty, card_univ, hV]; omega
  card_eq e he := (mem_powersetCard.1 he).2
  regular := by
    -- blocks avoiding `v` are the `l`-subsets of `univ \ {v}`
    refine ⟨(full V l).card - (l + k - 1).choose l, fun v => ?_⟩
    have a := card_filter_add_card_filter_not (s := full V l) (fun e => v ∈ e)
    have b : (full V l).filter (fun e => v ∉ e) = powersetCard l (univ.erase v) := by
      ext e; simp only [full, mem_filter, mem_powersetCard, subset_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun x hx => mem_erase.2 ⟨fun hxv => h2 (hxv ▸ hx), mem_univ _⟩, h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2, fun hv => (mem_erase.1 (h1 hv)).1 rfl⟩
    rw [b, card_powersetCard, card_erase_of_mem (mem_univ v), card_univ, hV] at a
    omega

lemma full_miss2 (hV : Fintype.card V = l + k) {u v : V} (huv : u ≠ v) :
    ((full V l).filter fun e => u ∉ e ∧ v ∉ e).card = (l + k - 2).choose l := by
  have b : (full V l).filter (fun e => u ∉ e ∧ v ∉ e)
      = powersetCard l ((univ.erase u).erase v) := by
    ext e; simp only [full, mem_filter, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun x hx => mem_erase.2 ⟨fun hxv => h3 (hxv ▸ hx),
        mem_erase.2 ⟨fun hxu => h2 (hxu ▸ hx), mem_univ _⟩⟩, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, fun hu => (mem_erase.1 (mem_erase.1 (h1 hu)).2).1 rfl,
        fun hv => (mem_erase.1 (h1 hv)).1 rfl⟩
  rw [b, card_powersetCard, card_erase_of_mem (mem_erase.2 ⟨huv.symm, mem_univ v⟩),
    card_erase_of_mem (mem_univ u), card_univ, hV]
  congr 1

/-- For `l = n - 2` the full model is slowest (the Grunbaum–Yaakobi conjecture holds there). -/
theorem full_slowest_two (h : IsFair E l) (hV : Fintype.card V = l + 2) (hl : 1 ≤ l) :
    expTime E ≤ expTime (full V l) := by
  refine (slowest h (full_isFair hV) hV hl le_rfl ?_).2.1
  intro u v huv
  have := full_miss2 (l := l) (k := 2) hV huv
  rw [Nat.add_sub_cancel, Nat.choose_self, card_eq_one] at this
  obtain ⟨e, he⟩ := this
  have he' : ∀ e', (e' ∈ full V l ∧ u ∉ e' ∧ v ∉ e') ↔ e' = e := fun e' => by
    rw [← mem_singleton, ← he, mem_filter]
  exact ⟨e, (he' e).2 rfl, fun e' h' => (he' e').1 h'⟩

/-- For `n - l ≥ 3` a Steiner complement is strictly slower than the full model. -/
theorem full_lt_steiner {E₀ : Finset (Finset V)} (h₀ : IsFair E₀ l)
    (hV : Fintype.card V = l + k) (hl : 1 ≤ l) (hk : 3 ≤ k) (hS : CoSteiner E₀) :
    expTime (full V l) < expTime E₀ := by
  obtain ⟨-, hle, hiff⟩ := slowest (full_isFair hV) h₀ hV hl (by omega) hS
  refine lt_of_le_of_ne hle fun heq => ?_
  have hc := hiff.1 heq
  have : 1 < Fintype.card V := by omega
  obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card this
  obtain ⟨e, he, hu⟩ := hc u v huv
  have one : ((full V l).filter fun e => u ∉ e ∧ v ∉ e).card = 1 := by
    rw [card_eq_one]; refine ⟨e, ?_⟩
    ext e'; simp only [mem_filter, mem_singleton]
    exact ⟨fun h' => hu e' h', fun h' => h' ▸ he⟩
  rw [full_miss2 hV huv] at one
  have : l + 1 ≤ (l + k - 2).choose l := by
    calc l + 1 = (l + 1).choose l := (Nat.choose_succ_self_right l).symm
      _ ≤ (l + k - 2).choose l := Nat.choose_le_choose l (by omega)
  omega

end

/-! ### Link with the expectation on a probability space -/

/-- first time the draws `D 0 ω, D 1 ω, …` cover `V` (`∞` if never) -/
noncomputable def coverTime {Ω : Type*} (D : ℕ → Ω → Finset V) (ω : Ω) : ℝ≥0∞ :=
  ⨅ (t : ℕ) (_ : (univ.biUnion fun i : Fin t => D i ω) = (univ : Finset V)), (t : ℝ≥0∞)

lemma coverTime_eq {Ω : Type*} (D : ℕ → Ω → Finset V) (ω : Ω) :
    coverTime D ω
      = ∑' t : ℕ, {ω | (univ.biUnion fun i : Fin t => D i ω) ≠ (univ : Finset V)}.indicator 1 ω := by
  classical
  have mono : ∀ s t : ℕ, s ≤ t → (univ.biUnion fun i : Fin s => D i ω) = (univ : Finset V) →
      (univ.biUnion fun i : Fin t => D i ω) = (univ : Finset V) := by
    intro s t hst hs
    rw [eq_univ_iff_forall] at hs ⊢
    intro v
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 (hs v)
    exact mem_biUnion.2 ⟨⟨i, by omega⟩, mem_univ _, hi⟩
  by_cases hex : ∃ t : ℕ, (univ.biUnion fun i : Fin t => D i ω) = (univ : Finset V)
  · have hiff : ∀ t : ℕ, (univ.biUnion fun i : Fin t => D i ω) ≠ (univ : Finset V)
        ↔ t < Nat.find hex := by
      intro t
      rw [Nat.lt_find_iff]
      exact ⟨fun h m hm hc => h (mono m t hm hc), fun h => h t le_rfl⟩
    have a : coverTime D ω = (Nat.find hex : ℝ≥0∞) := by
      refine le_antisymm (iInf₂_le (f := fun (t : ℕ) (_ : (univ.biUnion fun i : Fin t => D i ω)
        = (univ : Finset V)) => (t : ℝ≥0∞)) (Nat.find hex) (Nat.find_spec hex))
        (le_iInf₂ fun t ht => ?_)
      exact_mod_cast Nat.find_min' hex ht
    rw [a, tsum_eq_sum (s := range (Nat.find hex))]
    · rw [sum_congr rfl fun t ht => Set.indicator_of_mem
        (s := {ω | (univ.biUnion fun i : Fin t => D i ω) ≠ (univ : Finset V)})
        ((hiff t).2 (mem_range.1 ht)) 1]
      simp
    · intro t ht
      refine Set.indicator_of_notMem (fun h => ht (mem_range.2 ((hiff t).1 h))) 1
  · push Not at hex
    have a : coverTime D ω = ⊤ := by simp [coverTime, hex]
    rw [a, tsum_congr fun t => Set.indicator_of_mem
      (s := {ω | (univ.biUnion fun i : Fin t => D i ω) ≠ (univ : Finset V)}) (hex t) 1]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm

lemma measure_bad {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {E : Finset (Finset V)} (hE : E.Nonempty) (D : ℕ → Ω → Finset V)
    (hm : ∀ i S, MeasurableSet {ω | D i ω = S})
    (hlaw : ∀ (t : ℕ) (f : Fin t → Finset V), (∀ i, f i ∈ E) →
      μ {ω | ∀ i : Fin t, D i ω = f i} = ((E.card : ℝ≥0∞) ^ t)⁻¹) (t : ℕ) :
    MeasurableSet {ω | (univ.biUnion fun i : Fin t => D i ω) ≠ (univ : Finset V)} ∧
    μ {ω | (univ.biUnion fun i : Fin t => D i ω) ≠ (univ : Finset V)}
      = (((Fintype.piFinset fun _ : Fin t => E).filter
          fun f => (univ.biUnion f : Finset V) ≠ univ).card : ℝ≥0∞) / (E.card : ℝ≥0∞) ^ t := by
  classical
  let C : (Fin t → Finset V) → Set Ω := fun f => {ω | ∀ i : Fin t, D i ω = f i}
  have hC : ∀ f, MeasurableSet (C f) := fun f => by
    have : C f = ⋂ i : Fin t, {ω | D i ω = f i} := by ext; simp [C]
    rw [this]; exact MeasurableSet.iInter fun i => hm i _
  have hdis : ∀ s : Finset (Fin t → Finset V), (s : Set (Fin t → Finset V)).PairwiseDisjoint C := by
    intro s f _ g _ hfg
    refine Set.disjoint_left.2 fun ω h1 h2 => hfg (funext fun i => ?_)
    exact (h1 i).symm.trans (h2 i)
  have hun : ∀ P : (Fin t → Finset V) → Prop, [DecidablePred P] →
      {ω | P fun i : Fin t => D i ω} = ⋃ f ∈ univ.filter P, C f := by
    intro P _; ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_filter, mem_univ, true_and, C]
    constructor
    · intro h; exact ⟨_, h, fun _ => rfl⟩
    · rintro ⟨f, hf, h⟩; rwa [show (fun i : Fin t => D i ω) = f from funext h]
  have hsum : ∀ s : Finset (Fin t → Finset V), μ (⋃ f ∈ s, C f) = ∑ f ∈ s, μ (C f) :=
    fun s => measure_biUnion_finset (hdis s) fun f _ => hC f
  set A := Fintype.piFinset fun _ : Fin t => E with hA
  have hb : (E.card : ℝ≥0∞) ^ t ≠ 0 := pow_ne_zero _ (by exact_mod_cast hE.card_pos.ne')
  have hb' : (E.card : ℝ≥0∞) ^ t ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  have hval : ∀ f ∈ A, μ (C f) = ((E.card : ℝ≥0∞) ^ t)⁻¹ := fun f hf =>
    hlaw t f (Fintype.mem_piFinset.1 hf)
  have hAone : μ (⋃ f ∈ A, C f) = 1 := by
    rw [hsum, sum_congr rfl hval, sum_const, hA, Fintype.card_piFinset]
    simp only [prod_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    exact ENNReal.mul_inv_cancel hb hb'
  have hAm : MeasurableSet (⋃ f ∈ A, C f) := A.measurableSet_biUnion fun f _ => hC f
  have hout : ∀ f ∉ A, μ (C f) = 0 := by
    intro f hf
    have h0 : μ (⋃ f ∈ A, C f)ᶜ = 0 := by rw [measure_compl hAm (by simp), hAone]; simp
    refine measure_mono_null (fun ω hω => ?_) h0
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    intro g hg hgω
    exact hf ((funext fun i => (hω i).symm.trans (hgω i) : f = g) ▸ hg)
  rw [hun fun f => (univ.biUnion f : Finset V) ≠ univ]
  refine ⟨Finset.measurableSet_biUnion _ fun f _ => hC f, ?_⟩
  rw [hsum, ← sum_filter_add_sum_filter_not _ (· ∈ A), sum_eq_zero (s := filter (· ∉ A) _)
    (fun f hf => hout f (mem_filter.1 hf).2), add_zero,
    sum_congr rfl fun f hf => hval f (mem_filter.1 hf).2, sum_const, nsmul_eq_mul, div_eq_mul_inv]
  congr 3
  ext f; simp only [mem_filter, mem_univ, true_and]; tauto

/-- **Meaning of `expTime`.**  On any probability space, if the draws `D 0, D 1, …` are independent and
uniform on `E` (every `t`-tuple of blocks has probability `|E|^{-t}`), then the expectation (Lebesgue
integral) of the covering time is `expTime E`. -/
theorem lintegral_coverTime {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {E : Finset (Finset V)} {l k : ℕ} (h : IsFair E l) (hV : Fintype.card V = l + k) (hl : 1 ≤ l)
    (hk : 1 ≤ k) (D : ℕ → Ω → Finset V) (hm : ∀ i S, MeasurableSet {ω | D i ω = S})
    (hlaw : ∀ (t : ℕ) (f : Fin t → Finset V), (∀ i, f i ∈ E) →
      μ {ω | ∀ i : Fin t, D i ω = f i} = ((E.card : ℝ≥0∞) ^ t)⁻¹) :
    ∫⁻ ω, coverTime D ω ∂μ = ENNReal.ofReal (expTime E) := by
  have hb := measure_bad μ h.nonempty D hm hlaw
  simp_rw [coverTime_eq]
  rw [lintegral_tsum fun t => (measurable_one.indicator (hb t).1).aemeasurable, expTime,
    ENNReal.ofReal_tsum_of_nonneg tail_nonneg (summable_tail h hV hl hk)]
  refine tsum_congr fun t => ?_
  rw [lintegral_indicator_one (hb t).1, (hb t).2, tail]
  have hc : (0 : ℝ) < (E.card : ℝ) ^ t := pow_pos (by exact_mod_cast h.nonempty.card_pos) t
  rw [ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_natCast, ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

/-! ### The Fano plane: complements of its seven lines, `n = 7`, `l = 4` -/

/-- complements of the lines `{i, i+1, i+3}` of the Fano plane on `ℤ/7` -/
def fanoCompl : Finset (Finset (Fin 7)) :=
  univ.image fun i : Fin 7 => univ.filter fun x => x ≠ i ∧ x ≠ i + 1 ∧ x ≠ i + 3

set_option maxRecDepth 20000 in
theorem fanoCompl_isFair : IsFair fanoCompl 4 where
  nonempty := by decide
  card_eq := by decide
  regular := ⟨4, by decide⟩

set_option maxRecDepth 20000 in
theorem fanoCompl_coSteiner : CoSteiner fanoCompl := by
  have key : ∀ u v : Fin 7, u ≠ v →
      (fanoCompl.filter fun e => u ∉ e ∧ v ∉ e).card = 1 := by decide
  intro u v huv
  obtain ⟨e, he⟩ := card_eq_one.1 (key u v huv)
  have he' : ∀ e', (e' ∈ fanoCompl ∧ u ∉ e' ∧ v ∉ e') ↔ e' = e := fun e' => by
    rw [← mem_singleton, ← he, mem_filter]
  exact ⟨e, (he' e).2 rfl, fun e' h' => (he' e').1 h'⟩

/-- The largest expected coverage time for `n = 7`, `l = 4` is `47/12`. -/
theorem fano_value : expTime fanoCompl = 47 / 12 := by
  rw [(expTime_eq_iff (k := 3) fanoCompl_isFair (by simp) (by norm_num) (by norm_num)).2
    fanoCompl_coSteiner]
  norm_num [maxTime, theta]

/-- On the parameters `n = 7`, `l = 4` the model of all `4`-subsets is strictly faster. -/
theorem full_lt_fano : expTime (full (Fin 7) 4) < 47 / 12 := by
  rw [← fano_value]
  exact full_lt_steiner (k := 3) fanoCompl_isFair (by simp) (by norm_num) (by norm_num)
    fanoCompl_coSteiner

/-- The bound for the parameters of a projective plane of order `q`: `l = q²`, `k = q + 1`. -/
theorem maxTime_projective {q : ℕ} (hq : 1 ≤ q) :
    maxTime (q ^ 2) (q + 1) = 3 + 2 / (q : ℝ) + 1 / (q : ℝ) ^ 2 - 1 / ((q : ℝ) + 1) := by
  have h : (0 : ℝ) < q := by exact_mod_cast hq
  have hn : (0 : ℝ) < (q : ℝ) ^ 2 + (q + 1) := by positivity
  have hm : (0 : ℝ) < (q : ℝ) ^ 2 + q := by positivity
  have ht : theta (q ^ 2) (q + 1) = 1 / ((q : ℝ) ^ 2 + (q + 1)) := by
    rw [theta, div_eq_div_iff]
    · push_cast; ring
    · push_cast
      have : (q : ℝ) ^ 2 + (q + 1) - 1 = (q : ℝ) ^ 2 + q := by ring
      rw [this]; positivity
    · exact hn.ne'
  have h1 : 1 - 1 / ((q : ℝ) ^ 2 + (q + 1)) = ((q : ℝ) ^ 2 + q) / ((q : ℝ) ^ 2 + (q + 1)) := by
    field_simp; ring
  rw [maxTime, ht, h1]; push_cast; field_simp; ring

end OAMD.SlowFair
