/-
The set-tuple inequality of O'Neill and Verstraëte is never tight for t ≥ 3
(J. O'Neill, J. Verstraëte, "A generalization of the Bollobás set pairs inequality",
Electron. J. Combin. 28(3) (2021) #P3.8, arXiv:1812.00537v2, Theorem 2 and first remark of Section 4).

* `tupleSum_le`        for k ≥ t ≥ 3 and m ≥ t the left side of (2) is at most m / ((m-1)² + 2).
* `tupleSum_le_half`   so it is at most 1/2, and `tupleSum_lt_half` less than 1/2 when m ≥ 4;
  `eq_half_only`: the value 1/2 forces t = m = 3.
* `perms_tuple`, `perms_sum`   the six permutations of three symbols give exactly 1/2 for t = k = m = 3.
-/
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

open Finset

namespace OAMD.SetTuples

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- `f` separates every ordered pair of indices of `I` inside `R`. -/
def Separates (R : Finset α) (I : Finset ι) (f : ι → Finset α) : Prop :=
  ∀ b ∈ I, ∀ c ∈ I, b ≠ c → ∃ x ∈ R, x ∈ f b ∧ x ∉ f c

/-- The LYM inequality for the traces of a separating family. -/
theorem lym (n : ℕ) : ∀ (R : Finset α) (I : Finset ι) (f : ι → Finset α), #R = n →
    Separates R I f → ∑ b ∈ I, ((n.choose #(R ∩ f b) : ℕ) : ℚ)⁻¹ ≤ 1 := by
  induction n with
  | zero =>
    intro R I f hR h
    have hR0 : R = ∅ := card_eq_zero.1 hR
    have hI : #I ≤ 1 := by
      rw [card_le_one]
      intro b hb c hc
      by_contra hne
      obtain ⟨x, hx, _⟩ := h b hb c hc hne
      simp [hR0] at hx
    subst hR0
    simp only [empty_inter, card_empty, Nat.choose_self, Nat.cast_one, inv_one, sum_const,
      nsmul_eq_mul, mul_one]
    exact_mod_cast hI
  | succ n ih =>
    intro R I f hR h
    by_cases hfull : ∃ b ∈ I, R ⊆ f b
    · obtain ⟨b, hb, hsub⟩ := hfull
      have hI : I = {b} := by
        ext c
        rw [mem_singleton]
        constructor
        · intro hc
          by_contra hne
          obtain ⟨x, hx, _, hx2⟩ := h c hc b hb hne
          exact hx2 (hsub hx)
        · rintro rfl; exact hb
      rw [hI, sum_singleton, inter_eq_left.2 hsub, hR]
      simp
    · push Not at hfull
      have key : ∀ x ∈ R, ∑ b ∈ I with x ∉ f b, ((n.choose #(R ∩ f b) : ℕ) : ℚ)⁻¹ ≤ 1 := by
        intro x hx
        have hc : #(R.erase x) = n := by rw [card_erase_of_mem hx, hR]; rfl
        have := ih (R.erase x) (I.filter fun b => x ∉ f b) f hc (by
          intro b hb c hc hne
          rw [mem_filter] at hb hc
          obtain ⟨y, hy, hy1, hy2⟩ := h b hb.1 c hc.1 hne
          exact ⟨y, mem_erase.2 ⟨fun e => hb.2 (e ▸ hy1), hy⟩, hy1, hy2⟩)
        refine le_trans (le_of_eq (sum_congr rfl fun b hb => ?_)) this
        rw [mem_filter] at hb
        have : R.erase x ∩ f b = R ∩ f b := by
          ext y
          simp only [mem_inter, mem_erase]
          constructor
          · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨fun e => hb.2 (e ▸ h2), h1⟩, h2⟩
        rw [this]
      have hsum : ∑ x ∈ R, ∑ b ∈ I with x ∉ f b, ((n.choose #(R ∩ f b) : ℕ) : ℚ)⁻¹ ≤ n + 1 := by
        refine le_trans (sum_le_sum key) ?_
        simp [hR]
      have hswap : ∑ x ∈ R, ∑ b ∈ I with x ∉ f b, ((n.choose #(R ∩ f b) : ℕ) : ℚ)⁻¹
          = ∑ b ∈ I, (n + 1 : ℚ) * (((n + 1).choose #(R ∩ f b) : ℕ) : ℚ)⁻¹ := by
        simp_rw [sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun b hb => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have h1 : R.filter (fun x => x ∉ f b) = R \ f b := by ext; simp
        have h2 : #(R \ f b) + #(R ∩ f b) = n + 1 := by rw [card_sdiff_add_card_inter, hR]
        have h3 : #(R \ f b) ≠ 0 := by
          rw [Ne, card_eq_zero, sdiff_eq_empty_iff_subset]
          exact hfull b hb
        rw [h1]
        set s := #(R ∩ f b)
        have h4 : #(R \ f b) = n + 1 - s := by omega
        have h5 : s ≤ n := by omega
        have h7 := Nat.choose_mul_succ_eq n s
        have p1 : (0 : ℚ) < (n.choose s : ℕ) := by exact_mod_cast Nat.choose_pos h5
        have p2 : (0 : ℚ) < ((n + 1).choose s : ℕ) := by
          exact_mod_cast Nat.choose_pos (by omega)
        rw [h4]
        have h8 : ((n.choose s : ℕ) : ℚ) * (n + 1) = ((n + 1).choose s : ℕ) * ((n + 1 - s : ℕ) : ℚ) := by
          exact_mod_cast h7
        rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff p1.ne' p2.ne']
        linarith
      rw [hswap, ← mul_sum] at hsum
      have : (0 : ℚ) < n + 1 := by positivity
      exact le_of_mul_le_mul_left (by linarith) this

/-- Sperner's bound for a separating family. -/
theorem sperner (R : Finset α) (I : Finset ι) (f : ι → Finset α) (h : Separates R I f) :
    #I ≤ (#R).choose (#R / 2) := by
  have h1 := lym (#R) R I f rfl h
  have hp : (0 : ℚ) < ((#R).choose (#R / 2) : ℕ) := by
    exact_mod_cast Nat.choose_pos (Nat.div_le_self _ _)
  have h2 : ∑ _b ∈ I, (((#R).choose (#R / 2) : ℕ) : ℚ)⁻¹ ≤ 1 := by
    refine le_trans (sum_le_sum fun b _ => ?_) h1
    have : (0 : ℚ) < ((#R).choose #(R ∩ f b) : ℕ) := by
      exact_mod_cast Nat.choose_pos (card_le_card inter_subset_left)
    apply inv_anti₀ this
    exact_mod_cast Nat.choose_le_middle _ _
  rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_one₀ hp] at h2
  exact_mod_cast h2

theorem choose_mono {u v u' v' : ℕ} (hu : u' ≤ u) (hv : v' ≤ v) :
    (u' + v').choose u' ≤ (u + v).choose u := by
  calc (u' + v').choose u' ≤ (u' + v).choose u' := Nat.choose_le_choose _ (by omega)
    _ = (u' + v).choose v := Nat.choose_symm_add
    _ ≤ (u + v).choose v := Nat.choose_le_choose _ (by omega)
    _ = (u + v).choose u := Nat.choose_symm_add.symm

theorem central (s : ℕ) (hs : 2 ≤ s) : (s.choose (s / 2)) ^ 2 + 2 ≤ (s + s).choose s := by
  rw [Nat.add_choose_eq]
  have hsub : ({(0, s), (s, 0), (s / 2, s - s / 2)} : Finset (ℕ × ℕ)) ⊆ antidiagonal s := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rw [mem_antidiagonal]
    have := Nat.div_le_self s 2
    rcases hx with rfl | rfl | rfl <;> simp only [] <;> omega
  refine le_trans ?_ (sum_le_sum_of_subset hsub)
  rw [sum_insert, sum_insert, sum_singleton]
  · have : s.choose (s - s / 2) = s.choose (s / 2) := Nat.choose_symm (Nat.div_le_self _ _)
    simp only [Nat.choose_zero_right, Nat.choose_self, this]
    nlinarith
  · simp only [mem_singleton, Prod.mk.injEq, not_and]; omega
  · simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or, not_and]; omega

/-- If both `P` and `R` carry separating families of `M ≥ 2` sets, then `C(|P|+|R|,|P|) ≥ M²+2`. -/
theorem two_sided (p r M : ℕ) (hM : 2 ≤ M) (hp : M ≤ p.choose (p / 2))
    (hr : M ≤ r.choose (r / 2)) : M ^ 2 + 2 ≤ (p + r).choose p := by
  have key : ∀ s, M ≤ s.choose (s / 2) → 2 ≤ s := by
    intro s hs
    by_contra h
    have : s = 0 ∨ s = 1 := by omega
    rcases this with rfl | rfl <;> simp at hs <;> omega
  have aux : ∀ s, 2 ≤ s → M ≤ s.choose (s / 2) → M ^ 2 + 2 ≤ (s + s).choose s := fun s h1 h2 =>
    le_trans (Nat.add_le_add_right (Nat.pow_le_pow_left h2 2) 2) (central s h1)
  rcases le_total p r with h | h
  · exact le_trans (aux p (key p hp) hp) (choose_mono le_rfl h)
  · exact le_trans (aux r (key r hr) hr) (choose_mono h le_rfl)

/-! ## Ordered blocks and their weight -/

/-- The `j`-th ordered block: points of `E j` that lie in no earlier set. -/
def block {n : ℕ} (E : Fin n → Finset α) (j : Fin n) : Finset α :=
  (E j).filter fun x => ∀ i < j, x ∉ E i

/-- The inverse multinomial coefficient `d₁!⋯d_n! / (d₁+⋯+d_n)!`. -/
def invMultinomial {n : ℕ} (d : Fin n → ℕ) : ℚ := (∏ j, ((d j).factorial : ℚ)) / ((∑ j, d j).factorial : ℚ)

/-- The term of the inequality that belongs to the ordered sets `E`. -/
def weight {n : ℕ} (E : Fin n → Finset α) : ℚ := invMultinomial fun j => #(block E j)

theorem weight_nonneg {n : ℕ} (E : Fin n → Finset α) : 0 ≤ weight E := by
  unfold weight invMultinomial; positivity

theorem block_zero {n : ℕ} (E : Fin (n + 1) → Finset α) : block E 0 = E 0 := by
  ext x; simp [block]

theorem block_succ {n : ℕ} (E : Fin (n + 1) → Finset α) (j : Fin n) :
    block E j.succ = block (fun i => E i.succ \ E 0) j := by
  ext x
  simp only [block, mem_filter, mem_sdiff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, h2 0 (Fin.succ_pos j)⟩, fun i hi h => h2 i.succ (Fin.succ_lt_succ_iff.2 hi) h.1⟩
  · rintro ⟨⟨h1, h0⟩, h2⟩
    refine ⟨h1, fun i hi => ?_⟩
    induction i using Fin.cases with
    | zero => exact h0
    | succ i => exact fun h => h2 i (Fin.succ_lt_succ_iff.1 hi) ⟨h, h0⟩

theorem invMultinomial_succ {n : ℕ} (d : Fin (n + 1) → ℕ) :
    invMultinomial d = (((d 0 + ∑ j : Fin n, d j.succ).choose (d 0) : ℕ) : ℚ)⁻¹
      * invMultinomial fun j => d j.succ := by
  unfold invMultinomial
  rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
  set s := ∑ j : Fin n, d j.succ
  have h := Nat.add_choose_mul_factorial_mul_factorial (d 0) s
  rw [← Nat.choose_symm_add] at h
  have h' : (((d 0 + s).choose (d 0) : ℕ) : ℚ) * (d 0).factorial * s.factorial
      = (d 0 + s).factorial := by exact_mod_cast h
  have p1 : (0 : ℚ) < ((d 0 + s).choose (d 0) : ℕ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)
  have p2 : (0 : ℚ) < (s.factorial : ℚ) := by positivity
  have p3 : (0 : ℚ) < ((d 0 + s).factorial : ℚ) := by positivity
  rw [← h']
  field_simp

/-- A set covered by the `E j` has at most as many points as all blocks together. -/
theorem card_le_blocks {n : ℕ} (E : Fin n → Finset α) (R : Finset α)
    (h : ∀ x ∈ R, ∃ j, x ∈ E j) : #R ≤ ∑ j, #(block E j) := by
  refine le_trans (card_le_card (t := univ.biUnion (block E)) ?_) card_biUnion_le
  intro x hx
  have hne : (univ.filter fun j => x ∈ E j).Nonempty := by
    obtain ⟨j, hj⟩ := h x hx
    exact ⟨j, by simp [hj]⟩
  obtain ⟨j, hj, hmin⟩ := exists_min_image _ (fun j => j) hne
  rw [mem_biUnion]
  refine ⟨j, mem_univ _, ?_⟩
  rw [block, mem_filter]
  refine ⟨(mem_filter.1 hj).2, fun i hi hx => ?_⟩
  exact absurd (hmin i (by simp [hx])) (not_le.2 hi)

/-- Peeling off the first set, with a lower bound for the binomial coefficient. -/
theorem weight_succ_le {n : ℕ} (E : Fin (n + 1) → Finset α) (u v : ℕ) (hu : u ≤ #(E 0))
    (hv : v ≤ ∑ j, #(block (fun i : Fin n => E i.succ \ E 0) j)) :
    weight E ≤ (((u + v).choose u : ℕ) : ℚ)⁻¹ * weight fun i : Fin n => E i.succ \ E 0 := by
  unfold weight
  rw [invMultinomial_succ]
  simp only [block_zero, block_succ]
  apply mul_le_mul_of_nonneg_right _ (weight_nonneg _)
  apply inv_anti₀
  · exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)
  · exact_mod_cast choose_mono hu hv

/-! ## The iterated LYM inequality -/

/-- Sum over injective sequences, first entry first. -/
theorem sum_injective_succ [Fintype ι] {n : ℕ} (U : Finset ι) (F : (Fin (n + 1) → ι) → ℚ) :
    ∑ s : Fin (n + 1) → ι with Function.Injective s ∧ ∀ i, s i ∉ U, F s
      = ∑ b ∈ univ \ U, ∑ g : Fin n → ι with Function.Injective g ∧ ∀ i, g i ∉ insert b U,
          F (Fin.cons b g) := by
  rw [sum_sigma']
  symm
  refine sum_bij' (fun p _ => (Fin.cons p.1 p.2 : Fin (n + 1) → ι))
    (fun s _ => ⟨s 0, Fin.tail s⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨b, g⟩ h
    simp only [mem_sigma, mem_sdiff, mem_univ, true_and, mem_filter, mem_insert, not_or] at h
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨Fin.cons_injective_iff.2 ⟨?_, h.2.1⟩, ?_⟩
    · rintro ⟨i, hi⟩; exact (h.2.2 i).1 hi
    · intro i
      induction i using Fin.cases with
      | zero => simpa using h.1
      | succ i => simpa using (h.2.2 i).2
  · intro s h
    simp only [mem_filter, mem_univ, true_and] at h
    simp only [mem_sigma, mem_sdiff, mem_univ, true_and, mem_filter, mem_insert, not_or]
    refine ⟨h.2 0, fun i j hij => Fin.succ_injective _ (h.1 (show s i.succ = s j.succ from hij)),
      fun i => ⟨fun e => ?_, h.2 i.succ⟩⟩
    exact Fin.succ_ne_zero i (h.1 (show s i.succ = s 0 from e))
  · rintro ⟨b, g⟩ _; simp
  · intro s _; simp
  · intro p _; rfl

/-- The separation property used along the induction. -/
def Chain {n : ℕ} (B : Fin n → ι → Finset α) (R : Finset α) (U : Finset ι) : Prop :=
  ∀ (j : Fin n) (g : Fin n → ι) (c : ι), (∀ i ≤ j, g i ∉ U) →
    (∀ i ≤ j, ∀ i' ≤ j, g i = g i' → i = i') → c ∉ U → (∀ i ≤ j, c ≠ g i) →
    ∃ x ∈ R, x ∈ B j (g j) ∧ x ∉ B j c ∧ ∀ i < j, x ∉ B i (g i)

omit [DecidableEq ι] in
theorem snoc_sdiff {n : ℕ} (B : Fin (n + 1) → ι → Finset α) (Q : Finset α) (b : ι) (g : Fin n → ι) :
    (fun i : Fin (n + 1) => (Fin.snoc (fun j => B j ((Fin.cons b g : Fin (n + 1) → ι) j)) Q :
        Fin (n + 2) → Finset α) i.succ \ B 0 b)
      = Fin.snoc (fun j : Fin n => B j.succ (g j) \ B 0 b) (Q \ B 0 b) := by
  funext i
  induction i using Fin.lastCases with
  | last => rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
  | cast i => rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.cons_succ]

theorem iterated_lym [Fintype ι] : ∀ (n : ℕ) (B : Fin n → ι → Finset α) (Q R : Finset α)
    (U : Finset ι), R ⊆ Q → Chain B R U →
    ∑ s : Fin n → ι with Function.Injective s ∧ ∀ i, s i ∉ U,
      weight (Fin.snoc (fun j => B j (s j)) Q : Fin (n + 1) → Finset α) ≤ 1 := by
  intro n
  induction n with
  | zero =>
    intro B Q R U _ _
    refine le_trans (sum_le_card_nsmul _ _ 1 fun s _ => ?_) ?_
    · unfold weight invMultinomial
      simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, univ_eq_empty, prod_empty, sum_empty,
        mul_one, add_zero]
      exact div_self_le_one _
    · have : #(univ.filter fun s : Fin 0 → ι => Function.Injective s ∧ ∀ i, s i ∉ U) ≤ 1 :=
        le_trans (card_le_univ _) (by simp)
      simpa using this
  | succ n ih =>
    intro B Q R U hRQ hC
    rw [sum_injective_succ]
    have hsep : Separates R (univ \ U) (B 0) := by
      intro b hb c hc hne
      simp only [mem_sdiff, mem_univ, true_and] at hb hc
      obtain ⟨x, hx, h1, h2, _⟩ := hC 0 (fun _ => b) c (fun _ _ => hb)
        (fun i hi i' hi' _ => by rw [Fin.le_zero_iff.1 hi, Fin.le_zero_iff.1 hi']) hc
        (fun _ _ => hne.symm)
      exact ⟨x, hx, h1, h2⟩
    refine le_trans (sum_le_sum fun b hb => ?_) (lym #R R (univ \ U) (B 0) rfl hsep)
    simp only [mem_sdiff, mem_univ, true_and] at hb
    have hC' : Chain (fun (j : Fin n) c => B j.succ c \ B 0 b) (R \ B 0 b) (insert b U) := by
      intro j g c h1 h2 h3 h4
      have hcb : c ≠ b := fun e => h3 (by simp [e])
      have hcU : c ∉ U := fun e => h3 (by simp [e])
      obtain ⟨x, hx, k1, k2, k3⟩ := hC j.succ (Fin.cons b g) c
        (by
          intro i hi
          induction i using Fin.cases with
          | zero => simpa using hb
          | succ i =>
            have := h1 i (Fin.succ_le_succ_iff.1 hi)
            rw [Fin.cons_succ]
            exact fun e => this (mem_insert_of_mem e))
        (by
          intro i hi i' hi' e
          induction i using Fin.cases with
          | zero =>
            induction i' using Fin.cases with
            | zero => rfl
            | succ i' =>
              rw [Fin.cons_zero, Fin.cons_succ] at e
              exact absurd (by rw [← e]; exact mem_insert_self _ _) (h1 i' (Fin.succ_le_succ_iff.1 hi'))
          | succ i =>
            induction i' using Fin.cases with
            | zero =>
              rw [Fin.cons_zero, Fin.cons_succ] at e
              exact absurd (by rw [e]; exact mem_insert_self _ _) (h1 i (Fin.succ_le_succ_iff.1 hi))
            | succ i' =>
              rw [Fin.cons_succ, Fin.cons_succ] at e
              rw [h2 i (Fin.succ_le_succ_iff.1 hi) i' (Fin.succ_le_succ_iff.1 hi') e])
        hcU
        (by
          intro i hi
          induction i using Fin.cases with
          | zero => simpa using hcb
          | succ i =>
            rw [Fin.cons_succ]
            exact h4 i (Fin.succ_le_succ_iff.1 hi))
      have k0 : x ∉ B 0 b := by simpa using k3 0 (Fin.succ_pos j)
      rw [Fin.cons_succ] at k1
      refine ⟨x, mem_sdiff.2 ⟨hx, k0⟩, mem_sdiff.2 ⟨k1, k0⟩, fun e => k2 (mem_sdiff.1 e).1, ?_⟩
      intro i hi e
      have := k3 i.succ (Fin.succ_lt_succ_iff.2 hi)
      rw [Fin.cons_succ] at this
      exact this (mem_sdiff.1 e).1
    have hin := ih (fun (j : Fin n) c => B j.succ c \ B 0 b) (Q \ B 0 b) (R \ B 0 b) (insert b U)
      (sdiff_subset_sdiff hRQ le_rfl) hC'
    have hterm : ∀ g : Fin n → ι,
        weight (Fin.snoc (fun j => B j ((Fin.cons b g : Fin (n + 1) → ι) j)) Q :
          Fin (n + 2) → Finset α)
        ≤ (((#R).choose #(R ∩ B 0 b) : ℕ) : ℚ)⁻¹ *
          weight (Fin.snoc (fun j : Fin n => B j.succ (g j) \ B 0 b) (Q \ B 0 b) :
            Fin (n + 1) → Finset α) := by
      intro g
      have h0 : (Fin.snoc (fun j => B j ((Fin.cons b g : Fin (n + 1) → ι) j)) Q :
          Fin (n + 2) → Finset α) 0 = B 0 b := by
        have e : (0 : Fin (n + 2)) = Fin.castSucc (0 : Fin (n + 1)) := rfl
        rw [e, Fin.snoc_castSucc, Fin.cons_zero]
      have := weight_succ_le (Fin.snoc (fun j => B j ((Fin.cons b g : Fin (n + 1) → ι) j)) Q :
          Fin (n + 2) → Finset α) #(R ∩ B 0 b) #(R \ B 0 b)
          (by rw [h0]; exact card_le_card inter_subset_right)
          (by
            rw [h0, snoc_sdiff]
            refine card_le_blocks _ _ fun x hx => ⟨Fin.last n, ?_⟩
            rw [Fin.snoc_last]
            exact sdiff_subset_sdiff hRQ le_rfl hx)
      rw [h0, snoc_sdiff, card_inter_add_card_sdiff] at this
      exact this
    refine le_trans (sum_le_sum fun g _ => hterm g) ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right (by positivity) hin

/-! ## Bollobás tuples -/

/-- A Bollobás `(k,t)`-tuple of size `m`: the sets `A 1 i₁, …, A k i_k` have a common point exactly
when at least `t` of the indices are distinct. -/
def IsBollobasTuple {k m : ℕ} (t : ℕ) (A : Fin k → Fin m → Finset α) : Prop :=
  ∀ i : Fin k → Fin m, (∃ x, ∀ j, x ∈ A j (i j)) ↔ t ≤ #(univ.image i)

/-- The families `⋂_{φ h = l} A h i`. -/
def merged [Fintype α] {k t m : ℕ} (φ : Fin k → Fin t) (A : Fin k → Fin m → Finset α)
    (l : Fin t) (i : Fin m) : Finset α :=
  univ.filter fun x => ∀ h, φ h = l → x ∈ A h i

/-- The left side of inequality (2) of O'Neill and Verstraëte, with `t = n + 2`: `σ` runs over the
sequences of `t - 1` distinct indices, and the last index is `σ(1)` again. -/
def tupleSum [Fintype α] {k n m : ℕ} (φ : Fin k → Fin (n + 2)) (A : Fin k → Fin m → Finset α) : ℚ :=
  ∑ s : Fin (n + 1) → Fin m with Function.Injective s,
    weight fun j => merged φ A j ((Fin.snoc s (s 0) : Fin (n + 2) → Fin m) j)

theorem extend_inj {t m : ℕ} (htm : t ≤ m) (S : Finset (Fin t)) (f : Fin t → Fin m)
    (hf : Set.InjOn f S) : ∃ g : Fin t → Fin m, Function.Injective g ∧ ∀ i ∈ S, g i = f i := by
  obtain ⟨T, hT1, hT2⟩ := exists_superset_card_eq (s := S.image f) (n := t)
    (le_trans card_image_le (le_trans (card_le_univ _) (by simp))) (by simpa using htm)
  obtain ⟨g, hg⟩ := exists_equiv_extend_of_card_eq (by simpa using hT2.symm) hT1 hf
  exact ⟨fun i => (g i : Fin m), fun i j h => g.injective (Subtype.ext h), hg⟩

section Full

variable {n m : ℕ} (A : Fin (n + 2) → Fin m → Finset α)
  (hA : ∀ i : Fin (n + 2) → Fin m, (∃ x, ∀ j, x ∈ A j (i j)) ↔ Function.Injective i)

omit [DecidableEq α] in
include hA in
theorem not_mem_of_ne {x : α} {q : Fin (n + 2) → Fin m} (hq : ∀ j, x ∈ A j (q j))
    {l l' : Fin (n + 2)} (hl : l ≠ l') : x ∉ A l (q l') := by
  intro h
  have : Function.Injective (Function.update q l (q l')) := by
    rw [← hA]
    refine ⟨x, fun j => ?_⟩
    by_cases hj : j = l
    · subst hj; simpa using h
    · simpa [Function.update_of_ne hj] using hq j
  apply hl
  apply this
  simp [Function.update_of_ne hl.symm]

/-- The points of `A l a` that lie in some set of every family. -/
def fullPoints (l : Fin (n + 2)) (a : Fin m) : Finset α :=
  (A l a).filter fun x => ∀ l', ∃ i, x ∈ A l' i

include hA in
theorem full_disjoint {a : Fin m} {x : α} (hx : x ∈ fullPoints A (Fin.last (n + 1)) a) : x ∉ A 0 a := by
  intro h0
  rw [fullPoints, mem_filter] at hx
  obtain ⟨h1, h2⟩ := hx
  choose q hq using h2
  have h3 : ∀ j, x ∈ A j (Function.update q 0 a j) := by
    intro j
    by_cases hj : j = 0
    · subst hj; simpa using h0
    · simpa [Function.update_of_ne hj] using hq j
  have h4 := not_mem_of_ne A hA h3 (l := Fin.last (n + 1)) (l' := 0) (by simp [Fin.ext_iff])
  rw [Function.update_self] at h4
  exact h4 h1

include hA in
theorem chain_full (hm : n + 2 ≤ m) (a : Fin m) :
    Chain (fun (j : Fin n) c => A j.castSucc.succ c \ A 0 a) (fullPoints A (Fin.last (n + 1)) a)
      (insert a ∅) := by
  intro j g c h1 h2 h3 h4
  have h1' : ∀ i ≤ j, g i ≠ a := fun i hi e => h1 i hi (by simp [e])
  have h3' : c ≠ a := fun e => h3 (by simp [e])
  let f : Fin (n + 2) → Fin m := fun l =>
    if h : l.val < j.val then g ⟨l.val, by omega⟩
    else if l.val = j.val then c else if l.val = j.val + 1 then g j else a
  let S : Finset (Fin (n + 2)) := univ.filter fun l => l.val ≤ j.val + 1 ∨ l.val = n + 1
  have hf : Set.InjOn f S := by
    intro l hl l' hl' e
    have hl1 : l.val ≤ j.val + 1 ∨ l.val = n + 1 := by simpa [S] using hl
    have hl2 : l'.val ≤ j.val + 1 ∨ l'.val = n + 1 := by simpa [S] using hl'
    have hj := j.2
    have lt_le : ∀ (v : ℕ) (hv : v < j.val), (⟨v, by omega⟩ : Fin n) ≤ j := fun v hv => by
      rw [Fin.le_def]; exact hv.le
    simp only [f] at e
    split_ifs at e 
    all_goals first
      | (apply Fin.ext; omega)
      | (exfalso; exact h1' _ (lt_le _ (by omega)) e)
      | (exfalso; exact h1' _ (lt_le _ (by omega)) e.symm)
      | (exfalso; exact h1' j le_rfl e)
      | (exfalso; exact h1' j le_rfl e.symm)
      | (exfalso; exact h4 _ (lt_le _ (by omega)) e)
      | (exfalso; exact h4 _ (lt_le _ (by omega)) e.symm)
      | (exfalso; exact h4 j le_rfl e)
      | (exfalso; exact h4 j le_rfl e.symm)
      | (have := h2 _ (lt_le _ (by omega)) _ (lt_le _ (by omega)) e
         rw [Fin.ext_iff] at this
         apply Fin.ext
         simpa using this)
      | (exfalso
         have := h2 _ (lt_le _ (by omega)) _ le_rfl e
         rw [Fin.ext_iff] at this
         simp only at this
         omega)
      | (exfalso
         have := h2 _ le_rfl _ (lt_le _ (by omega)) e
         rw [Fin.ext_iff] at this
         simp only at this
         omega)
  obtain ⟨q, hq, hqS⟩ := extend_inj hm S f hf
  obtain ⟨x, hx⟩ := (hA q).2 hq
  have hj := j.2
  have qlast : q (Fin.last (n + 1)) = a := by
    rw [hqS _ (by simp [S])]
    simp only [f, Fin.val_last]
    rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have qj : q j.castSucc.succ = g j := by
    rw [hqS _ (by simp [S])]
    simp [f]
  have qc : q j.castSucc.castSucc = c := by
    rw [hqS _ (by simp [S])]
    simp [f]
  have qi : ∀ i < j, q i.castSucc.castSucc = g i := by
    intro i hi
    have hi' : i.val < j.val := hi
    rw [hqS _ (by simp only [S, mem_filter, mem_univ, true_and, Fin.val_castSucc]; omega)]
    simp only [f, Fin.val_castSucc]
    rw [dite_eq_left hi']
  have x0 : x ∉ A 0 a := by
    have := not_mem_of_ne A hA hx (l := 0) (l' := Fin.last (n + 1)) (by simp [Fin.ext_iff])
    rwa [qlast] at this
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · rw [fullPoints, mem_filter]
    exact ⟨by have := hx (Fin.last (n + 1)); rwa [qlast] at this, fun l => ⟨q l, hx l⟩⟩
  · rw [mem_sdiff]
    exact ⟨by have := hx j.castSucc.succ; rwa [qj] at this, x0⟩
  · intro h
    have := not_mem_of_ne A hA hx (l := j.castSucc.succ) (l' := j.castSucc.castSucc)
      (by simp [Fin.ext_iff])
    rw [qc] at this
    exact this (mem_sdiff.1 h).1
  · intro i hi h
    have := not_mem_of_ne A hA hx (l := i.castSucc.succ) (l' := i.castSucc.castSucc)
      (by simp [Fin.ext_iff])
    rw [qi i hi] at this
    exact this (mem_sdiff.1 h).1

include hA in
theorem separates_first (hn : 1 ≤ n) (hm : n + 2 ≤ m) (a : Fin m) :
    Separates (fullPoints A 0 a) (univ.erase a) (A ⟨1, by omega⟩) := by
  intro b hb c hc hbc
  have hb' : b ≠ a := (mem_erase.1 hb).1
  have hc' : c ≠ a := (mem_erase.1 hc).1
  let f : Fin (n + 2) → Fin m := fun l => if l.val = 0 then a else if l.val = 1 then b else c
  let S : Finset (Fin (n + 2)) := univ.filter fun l => l.val ≤ 2
  have hf : Set.InjOn f S := by
    intro l hl l' hl' e
    have hl1 : l.val ≤ 2 := by simpa [S] using hl
    have hl2 : l'.val ≤ 2 := by simpa [S] using hl'
    simp only [f] at e
    split_ifs at e
    all_goals (apply Fin.ext; omega)
  obtain ⟨q, hq, hqS⟩ := extend_inj hm S f hf
  obtain ⟨x, hx⟩ := (hA q).2 hq
  have q0 : q 0 = a := by rw [hqS _ (by simp [S])]; simp [f]
  have q1 : q ⟨1, by omega⟩ = b := by rw [hqS _ (by simp [S])]; simp [f]
  have q2 : q ⟨2, by omega⟩ = c := by rw [hqS _ (by simp [S])]; simp [f]
  refine ⟨x, ?_, ?_, ?_⟩
  · rw [fullPoints, mem_filter]
    exact ⟨by have := hx 0; rwa [q0] at this, fun l => ⟨q l, hx l⟩⟩
  · have := hx ⟨1, by omega⟩; rwa [q1] at this
  · have := not_mem_of_ne A hA hx (l := ⟨1, by omega⟩) (l' := ⟨2, by omega⟩) (by simp)
    rwa [q2] at this

include hA in
theorem tupleSum_bound (hn : 1 ≤ n) (hm : n + 2 ≤ m) :
    ∑ s : Fin (n + 1) → Fin m with Function.Injective s,
      weight (fun j => A j ((Fin.snoc s (s 0) : Fin (n + 2) → Fin m) j))
      ≤ (m : ℚ) / (((m : ℚ) - 1) ^ 2 + 2) := by
  have h0 : ∑ s : Fin (n + 1) → Fin m with Function.Injective s,
      weight (fun j => A j ((Fin.snoc s (s 0) : Fin (n + 2) → Fin m) j))
      = ∑ s : Fin (n + 1) → Fin m with Function.Injective s ∧ ∀ i, s i ∉ (∅ : Finset (Fin m)),
      weight (fun j => A j ((Fin.snoc s (s 0) : Fin (n + 2) → Fin m) j)) := by
    apply sum_congr _ (fun _ _ => rfl)
    ext s; simp
  rw [h0, sum_injective_succ]
  have hD : (0 : ℚ) < ((m : ℚ) - 1) ^ 2 + 2 := by positivity
  have hterm : ∀ a ∈ (univ \ ∅ : Finset (Fin m)),
      ∑ g : Fin n → Fin m with Function.Injective g ∧ ∀ i, g i ∉ insert a (∅ : Finset (Fin m)),
        weight (fun j => A j ((Fin.snoc (Fin.cons a g : Fin (n + 1) → Fin m)
          ((Fin.cons a g : Fin (n + 1) → Fin m) 0) : Fin (n + 2) → Fin m) j))
      ≤ (((m : ℚ) - 1) ^ 2 + 2)⁻¹ := by
    intro a _
    set P := fullPoints A 0 a
    set R := fullPoints A (Fin.last (n + 1)) a
    set B : Fin n → Fin m → Finset α := fun j c => A j.castSucc.succ c \ A 0 a with hB
    set Q : Finset α := A (Fin.last (n + 1)) a \ A 0 a with hQ
    have hRQ : R ⊆ Q := fun x hx =>
      mem_sdiff.2 ⟨(mem_filter.1 hx).1, full_disjoint A hA hx⟩
    have hC : Chain B R (insert a ∅) := chain_full A hA hm a
    have hP : m - 1 ≤ (#P).choose (#P / 2) := by
      have := sperner P (univ.erase a) _ (separates_first A hA hn hm a)
      rwa [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
    have hR : m - 1 ≤ (#R).choose (#R / 2) := by
      have := sperner R (univ.erase a) (B ⟨0, hn⟩) (by
        intro b hb c hc hbc
        have hb' : b ≠ a := (mem_erase.1 hb).1
        have hc' : c ≠ a := (mem_erase.1 hc).1
        have e0 : ∀ i : Fin n, i ≤ ⟨0, hn⟩ → i = ⟨0, hn⟩ := fun i hi => by
          rw [Fin.le_def] at hi; apply Fin.ext; simpa using hi
        obtain ⟨x, hx, k1, k2, _⟩ := hC ⟨0, hn⟩ (fun _ => b) c (fun _ _ => by simpa using hb')
          (fun i hi i' hi' _ => by rw [e0 i hi, e0 i' hi']) (by simpa using hc')
          (fun _ _ => hbc.symm)
        exact ⟨x, hx, k1, k2⟩)
      rwa [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
    have hbig := two_sided #P #R (m - 1) (by omega) hP hR
    have hbig' : ((m : ℚ) - 1) ^ 2 + 2 ≤ (((#P + #R).choose #P : ℕ) : ℚ) := by
      have h1 : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [← h1]
      exact_mod_cast hbig
    have hE : ∀ g : Fin n → Fin m,
        weight (fun j => A j ((Fin.snoc (Fin.cons a g : Fin (n + 1) → Fin m)
          ((Fin.cons a g : Fin (n + 1) → Fin m) 0) : Fin (n + 2) → Fin m) j))
        ≤ (((m : ℚ) - 1) ^ 2 + 2)⁻¹ *
          weight (Fin.snoc (fun j => B j (g j)) Q : Fin (n + 1) → Finset α) := by
      intro g
      set E : Fin (n + 2) → Finset α := fun j => A j ((Fin.snoc (Fin.cons a g : Fin (n + 1) → Fin m)
          ((Fin.cons a g : Fin (n + 1) → Fin m) 0) : Fin (n + 2) → Fin m) j) with hEdef
      have e0 : E 0 = A 0 a := by
        have e : (0 : Fin (n + 2)) = Fin.castSucc (0 : Fin (n + 1)) := rfl
        have hs0 : (Fin.snoc (Fin.cons a g : Fin (n + 1) → Fin m)
          ((Fin.cons a g : Fin (n + 1) → Fin m) 0) : Fin (n + 2) → Fin m) 0 = a := by
          rw [e, Fin.snoc_castSucc, Fin.cons_zero]
        change A 0 _ = A 0 a
        rw [hs0]
      have eS : (fun i : Fin (n + 1) => E i.succ \ E 0) = Fin.snoc (fun j => B j (g j)) Q := by
        funext i
        rw [e0]
        induction i using Fin.lastCases with
        | last =>
          rw [Fin.snoc_last]
          change A (Fin.last n).succ ((Fin.snoc (Fin.cons a g : Fin (n + 1) → Fin m)
            ((Fin.cons a g : Fin (n + 1) → Fin m) 0) : Fin (n + 2) → Fin m) (Fin.last n).succ)
              \ A 0 a = A (Fin.last (n + 1)) a \ A 0 a
          rw [Fin.succ_last, Fin.snoc_last, Fin.cons_zero]
        | cast i =>
          rw [Fin.snoc_castSucc]
          change A i.castSucc.succ ((Fin.snoc (Fin.cons a g : Fin (n + 1) → Fin m)
            ((Fin.cons a g : Fin (n + 1) → Fin m) 0) : Fin (n + 2) → Fin m) i.castSucc.succ)
              \ A 0 a = A i.castSucc.succ (g i) \ A 0 a
          have hsi : (Fin.snoc (Fin.cons a g : Fin (n + 1) → Fin m)
            ((Fin.cons a g : Fin (n + 1) → Fin m) 0) : Fin (n + 2) → Fin m) i.castSucc.succ
              = g i := by
            rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.cons_succ]
          rw [hsi]
      have h1 := weight_succ_le E #P #R (by rw [e0]; exact card_le_card (filter_subset _ _))
        (by
          rw [eS]
          refine card_le_blocks _ _ fun x hx => ⟨Fin.last n, ?_⟩
          rw [Fin.snoc_last]; exact hRQ hx)
      rw [eS] at h1
      refine le_trans h1 (mul_le_mul_of_nonneg_right (inv_anti₀ hD hbig') (weight_nonneg _))
    refine le_trans (sum_le_sum fun g _ => hE g) ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right (by positivity) (iterated_lym n B Q R _ hRQ hC)
  refine le_trans (sum_le_sum hterm) ?_
  rw [sum_const, nsmul_eq_mul, sdiff_empty, card_univ, Fintype.card_fin, div_eq_mul_inv]

end Full

/-- **Main theorem.** For `t = n + 2 ≥ 3` and every Bollobás `(k,t)`-tuple of size `m ≥ t`, the left
side of inequality (2) is at most `m / ((m-1)² + 2)`. -/
theorem tupleSum_le [Fintype α] {k n m : ℕ} (hn : 1 ≤ n) (hm : n + 2 ≤ m) (φ : Fin k → Fin (n + 2))
    (hφ : Function.Surjective φ) (A : Fin k → Fin m → Finset α) (hA : IsBollobasTuple (n + 2) A) :
    tupleSum φ A ≤ (m : ℚ) / (((m : ℚ) - 1) ^ 2 + 2) := by
  apply tupleSum_bound (merged φ A) _ hn hm
  intro i
  have h1 : (∃ x, ∀ j, x ∈ merged φ A j (i j)) ↔ ∃ x, ∀ h, x ∈ A h (i (φ h)) := by
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, fun h => (mem_filter.1 (hx (φ h))).2 h rfl⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, fun j => mem_filter.2 ⟨mem_univ _, fun h e => e ▸ hx h⟩⟩
  rw [h1, hA fun h => i (φ h)]
  have h2 : univ.image (fun h => i (φ h)) = univ.image i := by
    ext y
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨h, e⟩; exact ⟨φ h, e⟩
    · rintro ⟨j, e⟩; obtain ⟨h, rfl⟩ := hφ j; exact ⟨h, e⟩
  rw [h2]
  constructor
  · intro h
    have h3 : #(univ.image i) = #(univ : Finset (Fin (n + 2))) :=
      le_antisymm card_image_le (by simpa using h)
    exact fun a b e => card_image_iff.1 h3 (by simp) (by simp) e
  · intro h
    rw [card_image_of_injective _ h]; simp

/-- The left side never exceeds `1/2` when `t ≥ 3`. -/
theorem tupleSum_le_half [Fintype α] {k n m : ℕ} (hn : 1 ≤ n) (hm : n + 2 ≤ m) (φ : Fin k → Fin (n + 2))
    (hφ : Function.Surjective φ) (A : Fin k → Fin m → Finset α) (hA : IsBollobasTuple (n + 2) A) :
    tupleSum φ A ≤ 1 / 2 := by
  refine le_trans (tupleSum_le hn hm φ hφ A hA) ?_
  have h3 : (3 : ℚ) ≤ m := by exact_mod_cast (by omega : 3 ≤ m)
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- For `t ≥ 4`, or for more than three indices, it is smaller than `1/2`. -/
theorem tupleSum_lt_half [Fintype α] {k n m : ℕ} (hn : 1 ≤ n) (hm : n + 2 ≤ m) (hm4 : 4 ≤ m)
    (φ : Fin k → Fin (n + 2)) (hφ : Function.Surjective φ) (A : Fin k → Fin m → Finset α)
    (hA : IsBollobasTuple (n + 2) A) : tupleSum φ A < 1 / 2 := by
  refine lt_of_le_of_lt (tupleSum_le hn hm φ hφ A hA) ?_
  have h3 : (4 : ℚ) ≤ m := by exact_mod_cast hm4
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- The value `1/2` forces `t = 3` and `m = 3`. -/
theorem eq_half_only [Fintype α] {k n m : ℕ} (hn : 1 ≤ n) (hm : n + 2 ≤ m) (φ : Fin k → Fin (n + 2))
    (hφ : Function.Surjective φ) (A : Fin k → Fin m → Finset α) (hA : IsBollobasTuple (n + 2) A)
    (h : tupleSum φ A = 1 / 2) : n + 2 = 3 ∧ m = 3 := by
  by_contra hne
  have := tupleSum_lt_half hn hm (by omega) φ hφ A hA
  exact absurd h this.ne

/-! ## The value `1/2` is attained at `t = k = 3` -/

/-- The six permutations of `{0,1,2}`, listed as (first, second, third) value. -/
def perm6 (x : Fin 6) (j : Fin 3) : Fin 3 :=
  (![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]] x) j

/-- `A j i` is the set of permutations with value `i` at place `j`. -/
def permsA (j : Fin 3) (i : Fin 3) : Finset (Fin 6) := univ.filter fun x => perm6 x j = i

theorem perms_tuple : IsBollobasTuple 3 permsA := by unfold IsBollobasTuple; decide +kernel

theorem perms_sum : tupleSum (n := 1) (fun j => j) permsA = 1 / 2 := by decide +kernel

end OAMD.SetTuples
