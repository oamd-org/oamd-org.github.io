/-
The random-order row factor for permanents is not minimal at the vectors (1, t, t), 0 < t ≤ 1/20.
Main results: `OAMD.RowFactor.not_minimal`, `OAMD.RowFactor.per_le`, `OAMD.RowFactor.minimal_two`.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases

open Finset

namespace OAMD.RowFactor

set_option linter.unusedSectionVars false

/-! ## Permanents of submatrices -/

section Sub
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Functions that map `S` bijectively to `T` and fix every point outside `S`. -/
def bij (S T : Finset α) : Finset (α → α) :=
  univ.filter fun f => (∀ i, i ∉ S → f i = i) ∧ (∀ i ∈ S, ∀ k ∈ S, f i = f k → i = k) ∧ S.image f = T

/-- The permanent of the submatrix with rows `S` and columns `T`. -/
def P (A : α → α → ℝ) (S T : Finset α) : ℝ := ∑ f ∈ bij S T, ∏ i ∈ S, A i (f i)

theorem mem_bij {S T : Finset α} {f : α → α} : f ∈ bij S T ↔
    (∀ i, i ∉ S → f i = i) ∧ (∀ i ∈ S, ∀ k ∈ S, f i = f k → i = k) ∧ S.image f = T := by
  simp [bij]

theorem P_nonneg {A : α → α → ℝ} (hA : ∀ i j, 0 ≤ A i j) (S T : Finset α) : 0 ≤ P A S T :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => hA _ _

theorem P_empty (A : α → α → ℝ) : P A ∅ ∅ = 1 := by
  have : bij (∅ : Finset α) ∅ = {id} := by
    ext f
    simp only [mem_bij, mem_singleton]
    constructor
    · intro h; funext i; exact h.1 i (by simp)
    · rintro rfl; simp
  simp [P, this]

theorem P_expand (A : α → α → ℝ) {S : Finset α} (T : Finset α) {i : α} (hi : i ∈ S) :
    P A S T = ∑ j ∈ T, A i j * P A (S.erase i) (T.erase j) := by
  unfold P
  simp_rw [mul_sum]
  rw [sum_sigma']
  refine sum_nbij' (fun f => (⟨f i, Function.update f i i⟩ : Σ _ : α, α → α))
    (fun x => Function.update x.2 i x.1) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    rw [mem_bij] at hf
    obtain ⟨h1, h2, h3⟩ := hf
    simp only [mem_sigma, mem_bij]
    refine ⟨h3 ▸ mem_image_of_mem f hi, ?_, ?_, ?_⟩
    · intro k hk
      by_cases hki : k = i
      · subst hki; simp
      · rw [Function.update_of_ne hki]
        exact h1 k fun hkS => hk (mem_erase.2 ⟨hki, hkS⟩)
    · intro k hk l hl hkl
      rw [mem_erase] at hk hl
      rw [Function.update_of_ne hk.1, Function.update_of_ne hl.1] at hkl
      exact h2 k hk.2 l hl.2 hkl
    · ext c
      simp only [mem_image, mem_erase]
      constructor
      · rintro ⟨k, ⟨hki, hkS⟩, rfl⟩
        rw [Function.update_of_ne hki]
        exact ⟨fun h => hki (h2 k hkS i hi h), h3 ▸ mem_image_of_mem f hkS⟩
      · rintro ⟨hc, hcT⟩
        rw [← h3, mem_image] at hcT
        obtain ⟨k, hkS, rfl⟩ := hcT
        have hki : k ≠ i := fun h => hc (by rw [h])
        exact ⟨k, ⟨hki, hkS⟩, by rw [Function.update_of_ne hki]⟩
  · rintro ⟨j, g⟩ hx
    simp only [mem_sigma, mem_bij] at hx
    obtain ⟨hj, h1, h2, h3⟩ := hx
    simp only [mem_bij]
    have hg : ∀ k ∈ S, k ≠ i → g k ∈ T.erase j := fun k hk hki =>
      h3 ▸ mem_image_of_mem g (mem_erase.2 ⟨hki, hk⟩)
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      have hki : k ≠ i := fun h => hk (h ▸ hi)
      rw [Function.update_of_ne hki]
      exact h1 k fun h => hk (mem_erase.1 h).2
    · intro k hk l hl hkl
      by_cases hki : k = i
      · by_cases hli : l = i
        · rw [hki, hli]
        · subst hki
          rw [Function.update_self, Function.update_of_ne hli] at hkl
          exact absurd hkl.symm (mem_erase.1 (hg l hl hli)).1
      · by_cases hli : l = i
        · subst hli
          rw [Function.update_self, Function.update_of_ne hki] at hkl
          exact absurd hkl (mem_erase.1 (hg k hk hki)).1
        · rw [Function.update_of_ne hki, Function.update_of_ne hli] at hkl
          exact h2 k (mem_erase.2 ⟨hki, hk⟩) l (mem_erase.2 ⟨hli, hl⟩) hkl
    · ext c
      simp only [mem_image]
      constructor
      · rintro ⟨k, hkS, rfl⟩
        by_cases hki : k = i
        · subst hki; rw [Function.update_self]; exact hj
        · rw [Function.update_of_ne hki]; exact (mem_erase.1 (hg k hkS hki)).2
      · intro hc
        by_cases hcj : c = j
        · exact ⟨i, hi, by rw [Function.update_self, hcj]⟩
        · have : c ∈ T.erase j := mem_erase.2 ⟨hcj, hc⟩
          rw [← h3, mem_image] at this
          obtain ⟨k, hk, rfl⟩ := this
          rw [mem_erase] at hk
          exact ⟨k, hk.2, by rw [Function.update_of_ne hk.1]⟩
  · intro f _
    simp
  · rintro ⟨j, g⟩ hx
    simp only [mem_sigma, mem_bij] at hx
    have : g i = i := hx.2.1 i (by simp)
    simp only [Function.update_self, Function.update_idem]
    rw [show Function.update g i i = g by
      conv_lhs => rw [← this]
      rw [this]
      nth_rewrite 2 [← this]
      exact Function.update_eq_self i g]
  · intro f _
    rw [← mul_prod_erase S _ hi]
    congr 1
    refine prod_congr rfl fun k hk => ?_
    show A k (f k) = A k (Function.update f i i k)
    rw [Function.update_of_ne (mem_erase.1 hk).1]

theorem P_univ (A : α → α → ℝ) : P A univ univ = ∑ σ : Equiv.Perm α, ∏ i, A i (σ i) := by
  symm
  unfold P
  refine sum_bij (fun σ _ => (σ : α → α)) ?_ ?_ ?_ ?_
  · intro σ _
    simp only [mem_bij]
    exact ⟨fun i h => absurd (mem_univ i) h, fun i _ k _ h => σ.injective h,
      image_univ_of_surjective σ.surjective⟩
  · intro σ _ τ _ h
    exact Equiv.ext fun i => congrFun h i
  · intro f hf
    rw [mem_bij] at hf
    have hinj : Function.Injective f := fun i k h => hf.2.1 i (mem_univ _) k (mem_univ _) h
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), mem_univ _, rfl⟩
  · intro σ _; rfl

/-! ## Rows with one entry `1` and at most two entries `t` -/

/-- `a` has the entry `1` at `h`, the entry `t` on `L` (at most two places), and `0` elsewhere. -/
structure IsRow (t : ℝ) (a : α → ℝ) (h : α) (L : Finset α) : Prop where
  eq : ∀ j, a j = if j = h then 1 else if j ∈ L then t else 0
  card : L.card ≤ 2

theorem IsRow.at_h {t : ℝ} {a : α → ℝ} {h : α} {L : Finset α} (H : IsRow t a h L) : a h = 1 := by
  simp [H.eq]

theorem IsRow.le {t : ℝ} {a : α → ℝ} {h : α} {L : Finset α} (H : IsRow t a h L) (ht : 0 ≤ t)
    {j : α} (hj : j ≠ h) : a j ≤ t := by
  rw [H.eq, ite_eq_right hj]; split_ifs <;> linarith

theorem lightsum {t c : ℝ} {a F : α → ℝ} {h : α} {L U : Finset α} (H : IsRow t a h L) (ht : 0 ≤ t)
    (hU : h ∉ U) (hF : ∀ j ∈ U, F j ≤ c) (hc : 0 ≤ c) : ∑ j ∈ U, a j * F j ≤ 2 * t * c := by
  have h1 : ∑ j ∈ U, a j * F j ≤ ∑ j ∈ U, if j ∈ L then t * c else 0 := by
    refine sum_le_sum fun j hj => ?_
    have hjh : j ≠ h := fun e => hU (e ▸ hj)
    rw [H.eq, ite_eq_right hjh]
    split_ifs
    · exact mul_le_mul_of_nonneg_left (hF j hj) ht
    · simp
  refine h1.trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h2 : ((U.filter (· ∈ L)).card : ℝ) ≤ 2 := by
    have : (U.filter (· ∈ L)).card ≤ L.card :=
      card_le_card fun x hx => (mem_filter.1 hx).2
    exact_mod_cast this.trans H.card
  have h3 : 0 ≤ t * c := mul_nonneg ht hc
  nlinarith

section Claim
variable {A : α → α → ℝ} {t ε : ℝ} {K S : Finset α} {h : α → α} {L : α → Finset α}

theorem image_erase_eq (hinj : ∀ i ∈ S, ∀ k ∈ S, h i = h k → i = k) {U : Finset α} (hU : U ⊆ S)
    {i : α} (hi : i ∈ U) : (U.image h).erase (h i) = (U.erase i).image h := by
  ext x
  simp only [mem_erase, mem_image]
  constructor
  · rintro ⟨hx, k, hk, rfl⟩
    exact ⟨k, ⟨fun e => hx (by rw [e]), hk⟩, rfl⟩
  · rintro ⟨k, ⟨hki, hk⟩, rfl⟩
    exact ⟨fun e => hki (hinj k (hU hk) i (hU hi) e), k, hk, rfl⟩

/-- The permanent of the square block with rows `U` and the columns of their large entries. -/
def Q (A : α → α → ℝ) (h : α → α) (U : Finset α) : ℝ := P A U (U.image h)

theorem Q_erase_le (hA : ∀ i j, 0 ≤ A i j) (hR : ∀ i ∈ S, IsRow t (A i) (h i) (L i))
    (hinj : ∀ i ∈ S, ∀ k ∈ S, h i = h k → i = k) {U : Finset α} (hU : U ⊆ S) {i : α} (hi : i ∈ U) :
    Q A h (U.erase i) ≤ Q A h U := by
  unfold Q
  rw [P_expand A (U.image h) hi]
  have h1 := single_le_sum (f := fun j => A i j * P A (U.erase i) ((U.image h).erase j))
    (fun j _ => mul_nonneg (hA i j) (P_nonneg hA _ _)) (mem_image_of_mem h hi)
  simp only [(hR i (hU hi)).at_h, one_mul, image_erase_eq hinj hU hi] at h1
  exact h1

theorem light_k (hA : ∀ i j, 0 ≤ A i j) (hR : ∀ i ∈ S, IsRow t (A i) (h i) (L i)) (ht : 0 ≤ t)
    (hinj : ∀ i ∈ S, ∀ k ∈ S, h i = h k → i = k) {V : Finset α} (hV : V ⊆ S) {j : α} (hj : j ∈ S)
    (hjV : j ∉ V) {F : α → ℝ} {c : ℝ} (hF : ∀ k ∈ V, F k ≤ c) (hc : 0 ≤ c) :
    ∑ k ∈ V, A j (h k) * F k ≤ 2 * t * c := by
  calc ∑ k ∈ V, A j (h k) * F k ≤ ∑ k ∈ V, A j (h k) * c :=
        sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hF k hk) (hA _ _)
    _ = ∑ x ∈ V.image h, A j x * c := by
        rw [sum_image]
        intro x hx y hy hxy
        exact hinj x (hV hx) y (hV hy) hxy
    _ ≤ 2 * t * c := by
        refine lightsum (F := fun _ => c) (hR j hj) ht ?_ (fun _ _ => le_rfl) hc
        intro hm
        obtain ⟨k, hk, hkj⟩ := mem_image.1 hm
        exact hjV (hinj k (hV hk) j hj hkj ▸ hk)

theorem offdiag (hA : ∀ i j, 0 ≤ A i j) (hR : ∀ i ∈ S, IsRow t (A i) (h i) (L i)) (ht : 0 ≤ t)
    (hε : 0 ≤ ε) (hεt : 2 * t * (t + ε) = ε) (hinj : ∀ i ∈ S, ∀ k ∈ S, h i = h k → i = k)
    (U : Finset α) : U ⊆ S → ∀ i ∈ U, ∀ j ∈ U, i ≠ j →
      P A (U.erase i) ((U.image h).erase (h j)) ≤ (A j (h i) + ε) * Q A h (U.erase i) := by
  induction U using Finset.strongInduction with
  | H U ih =>
    intro hU i hi j hj hij
    have hjU : j ∈ U.erase i := mem_erase.2 ⟨hij.symm, hj⟩
    have hiU : i ∈ U.erase j := mem_erase.2 ⟨hij, hi⟩
    have hUj : U.erase j ⊆ S := (erase_subset _ _).trans hU
    have hUi : U.erase i ⊆ S := (erase_subset _ _).trans hU
    have hQ0 : 0 ≤ Q A h (U.erase i) := P_nonneg hA _ _
    have hmono : Q A h ((U.erase i).erase j) ≤ Q A h (U.erase i) := Q_erase_le hA hR hinj hUi hjU
    rw [P_expand A _ hjU, image_erase_eq hinj hU hj, sum_image
      (fun x hx y hy hxy => hinj x (hUj hx) y (hUj hy) hxy), ← add_sum_erase _ _ hiU]
    have e1 : P A ((U.erase i).erase j) (((U.erase j).image h).erase (h i))
        = Q A h ((U.erase i).erase j) := by
      rw [image_erase_eq hinj hUj hiU, erase_right_comm]; rfl
    have h2 : ∑ k ∈ (U.erase j).erase i, A j (h k) *
        P A ((U.erase i).erase j) (((U.erase j).image h).erase (h k))
        ≤ 2 * t * ((t + ε) * Q A h (U.erase i)) := by
      refine light_k hA hR ht hinj ((erase_subset _ _).trans hUj) (hU hj)
        (fun hm => (mem_erase.1 (mem_erase.1 hm).2).1 rfl) ?_ (by positivity)
      intro k hk
      rw [mem_erase] at hk
      have h3 := ih (U.erase j) (erase_ssubset hj) hUj i hiU k hk.2 hk.1.symm
      rw [erase_right_comm] at h3
      have h4 : A k (h i) ≤ t := (hR k (hUj hk.2)).le ht fun e =>
        hk.1 (hinj i (hU hi) k (hUj hk.2) e).symm
      calc _ ≤ _ := h3
        _ ≤ (t + ε) * Q A h ((U.erase i).erase j) :=
          mul_le_mul_of_nonneg_right (by linarith) (P_nonneg hA _ _)
        _ ≤ _ := mul_le_mul_of_nonneg_left hmono (by linarith)
    rw [e1]
    have h5 : A j (h i) * Q A h ((U.erase i).erase j) ≤ A j (h i) * Q A h (U.erase i) :=
      mul_le_mul_of_nonneg_left hmono (hA _ _)
    have h6 : 2 * t * ((t + ε) * Q A h (U.erase i)) = ε * Q A h (U.erase i) := by
      rw [← mul_assoc, hεt]
    calc _ ≤ _ := add_le_add h5 h2
      _ = _ := by rw [h6]; ring

theorem diag (hA : ∀ i j, 0 ≤ A i j) (hR : ∀ i ∈ S, IsRow t (A i) (h i) (L i)) (ht : 0 ≤ t)
    (hε : 0 ≤ ε) (hεt : 2 * t * (t + ε) = ε) (hinj : ∀ i ∈ S, ∀ k ∈ S, h i = h k → i = k)
    (U : Finset α) : U ⊆ S → Q A h U ≤
      Real.exp ((∑ i ∈ U, ∑ j ∈ U, if i = j then 0 else A i (h j) * A j (h i)) / 2
        + 2 * t * ε * U.card) := by
  induction U using Finset.induction_on with
  | empty => intro _; simp [Q, P_empty]
  | insert i V hiV ih =>
    intro hU
    have hiS : i ∈ S := hU (mem_insert_self _ _)
    have hV : V ⊆ S := (subset_insert _ _).trans hU
    have hmem : i ∈ insert i V := mem_insert_self _ _
    have hQ0 : 0 ≤ Q A h V := P_nonneg hA _ _
    set X := ∑ j ∈ V, A i (h j) * A j (h i) with hX
    have step : Q A h (insert i V) ≤ Q A h V * (1 + (X + 2 * t * ε)) := by
      have h0 : Q A h (insert i V) = Q A h V + ∑ j ∈ V, A i (h j) *
          P A ((insert i V).erase i) (((insert i V).image h).erase (h j)) := by
        unfold Q
        rw [P_expand A _ hmem, sum_image (fun x hx y hy hxy => hinj x (hU hx) y (hU hy) hxy),
          sum_insert hiV, (hR i hiS).at_h, one_mul, image_erase_eq hinj hU hmem, erase_insert hiV]
      have h1 : ∑ j ∈ V, A i (h j) *
          P A ((insert i V).erase i) (((insert i V).image h).erase (h j))
          ≤ ∑ j ∈ V, A i (h j) * ((A j (h i) + ε) * Q A h V) := by
        refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (hA _ _)
        have := offdiag hA hR ht hε hεt hinj (insert i V) hU i hmem j (mem_insert_of_mem hj)
          (fun e => hiV (e ▸ hj))
        rwa [show Q A h ((insert i V).erase i) = Q A h V by rw [erase_insert hiV]] at this
      have h2 : ∑ j ∈ V, A i (h j) * ((A j (h i) + ε) * Q A h V)
          = X * Q A h V + (∑ j ∈ V, A i (h j) * ε) * Q A h V := by
        rw [hX, sum_mul, sum_mul, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by ring
      have h3 : ∑ j ∈ V, A i (h j) * ε ≤ 2 * t * ε :=
        light_k (F := fun _ => ε) hA hR ht hinj hV hiS hiV (fun _ _ => le_rfl) hε
      have h4 := mul_le_mul_of_nonneg_right h3 hQ0
      rw [h0]; rw [h2] at h1; nlinarith
    have hE : (∑ a ∈ insert i V, ∑ b ∈ insert i V, if a = b then 0 else A a (h b) * A b (h a))
        = (∑ a ∈ V, ∑ b ∈ V, if a = b then 0 else A a (h b) * A b (h a)) + 2 * X := by
      rw [sum_insert hiV, sum_insert hiV]
      have e1 : ∑ b ∈ V, (if i = b then 0 else A i (h b) * A b (h i)) = X :=
        sum_congr rfl fun b hb => ite_eq_right fun e : i = b => hiV (e ▸ hb)
      have e2 : ∑ a ∈ V, ∑ b ∈ insert i V, (if a = b then 0 else A a (h b) * A b (h a))
          = X + ∑ a ∈ V, ∑ b ∈ V, if a = b then 0 else A a (h b) * A b (h a) := by
        rw [hX, ← sum_add_distrib]
        refine sum_congr rfl fun a ha => ?_
        rw [sum_insert hiV, ite_eq_right (fun e : a = i => hiV (e ▸ ha)), mul_comm]
      rw [e1, e2]; simp; ring
    have hexp : 1 + (X + 2 * t * ε) ≤ Real.exp (X + 2 * t * ε) := by
      have := Real.add_one_le_exp (X + 2 * t * ε); linarith
    calc Q A h (insert i V) ≤ Q A h V * (1 + (X + 2 * t * ε)) := step
      _ ≤ Q A h V * Real.exp (X + 2 * t * ε) := mul_le_mul_of_nonneg_left hexp hQ0
      _ ≤ _ := mul_le_mul_of_nonneg_right (ih hV) (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_add, hE, card_insert_of_notMem hiV]
        congr 1; push_cast; ring

theorem Q_le (hA : ∀ i j, 0 ≤ A i j) (hR : ∀ i ∈ S, IsRow t (A i) (h i) (L i)) (ht : 0 ≤ t)
    (hε : 0 ≤ ε) (hεt : 2 * t * (t + ε) = ε) (hinj : ∀ i ∈ S, ∀ k ∈ S, h i = h k → i = k) :
    Q A h S ≤ Real.exp (t ^ 2 + 2 * t * ε) ^ S.card := by
  refine (diag hA hR ht hε hεt hinj S subset_rfl).trans ?_
  rw [← Real.exp_natCast_mul]
  refine Real.exp_le_exp.2 ?_
  have : ∑ i ∈ S, ∑ j ∈ S, (if i = j then 0 else A i (h j) * A j (h i)) ≤ ∑ _i ∈ S, 2 * t * t := by
    refine sum_le_sum fun i hi => ?_
    rw [← add_sum_erase _ _ hi, ite_eq_left rfl, zero_add]
    rw [sum_congr rfl fun j hj => ite_eq_right (fun e : i = j => (mem_erase.1 hj).1 e.symm)]
    refine light_k (F := fun j => A j (h i)) hA hR ht hinj (erase_subset _ _) hi (by simp) ?_ ht
    intro j hj
    rw [mem_erase] at hj
    exact (hR j hj.2).le ht fun e => hj.1 (hinj i hi j hj.2 e).symm
  rw [sum_const, nsmul_eq_mul] at this
  nlinarith

/-- Every square submatrix whose rows have one entry `1` and at most two entries `t`. -/
theorem P_le (hA : ∀ i j, 0 ≤ A i j) (hR : ∀ i ∈ K, IsRow t (A i) (h i) (L i)) (ht : 0 ≤ t)
    (ht4 : 4 * t ≤ 1) (hε : 0 ≤ ε) (hεt : 2 * t * (t + ε) = ε) (S : Finset α) :
    S ⊆ K → ∀ T : Finset α, S.card = T.card →
      P A S T ≤ Real.exp (t ^ 2 + 2 * t * ε) ^ S.card := by
  set G := Real.exp (t ^ 2 + 2 * t * ε) with hG
  have hG1 : 1 ≤ G := Real.one_le_exp (by positivity)
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS T hT
    have miss : ∀ S' ⊆ S, ∀ T' : Finset α, S'.card = T'.card → ∀ i ∈ S', h i ∉ T' →
        P A S' T' ≤ 2 * t * G ^ (S'.card - 1) := by
      intro S' hS' T' hc i hi hiT
      rw [P_expand A T' hi]
      refine lightsum (hR i (hS (hS' hi))) ht hiT ?_ (by positivity)
      intro j hj
      have hlt : S'.erase i ⊂ S := (erase_ssubset hi).trans_subset hS'
      have := ih _ hlt (hlt.1.trans hS) (T'.erase j)
        (by rw [card_erase_of_mem hi, card_erase_of_mem hj, hc])
      rwa [card_erase_of_mem hi] at this
    by_cases h1 : ∃ i ∈ S, h i ∉ T
    · obtain ⟨i, hi, hiT⟩ := h1
      have hpos : 0 < S.card := card_pos.2 ⟨i, hi⟩
      calc _ ≤ _ := miss S subset_rfl T hT i hi hiT
        _ ≤ 1 * G ^ (S.card - 1) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ G ^ S.card := by rw [one_mul]; exact pow_le_pow_right₀ hG1 (by omega)
    · push Not at h1
      by_cases h2 : ∃ i ∈ S, ∃ k ∈ S, h i = h k ∧ i ≠ k
      · obtain ⟨i, hi, k, hk, hik, hne⟩ := h2
        have hkS : k ∈ S.erase i := mem_erase.2 ⟨hne.symm, hk⟩
        have hci : (S.erase i).card = S.card - 1 := card_erase_of_mem hi
        have hpos : 0 < (S.erase i).card := card_pos.2 ⟨k, hkS⟩
        rw [P_expand A T hi, ← add_sum_erase _ _ (h1 i hi), (hR i (hS hi)).at_h, one_mul]
        have b1 := miss (S.erase i) (erase_subset _ _) (T.erase (h i))
          (by rw [card_erase_of_mem hi, card_erase_of_mem (h1 i hi), hT]) k hkS (by simp [hik])
        have b2 : ∑ j ∈ T.erase (h i), A i j * P A (S.erase i) (T.erase j)
            ≤ 2 * t * G ^ (S.erase i).card := by
          refine lightsum (hR i (hS hi)) ht (by simp) ?_ (by positivity)
          intro j hj
          exact ih _ (erase_ssubset hi) ((erase_subset _ _).trans hS) (T.erase j)
            (by rw [card_erase_of_mem hi, card_erase_of_mem (mem_erase.1 hj).2, hT])
        have b3 : G ^ ((S.erase i).card - 1) ≤ G ^ (S.erase i).card :=
          pow_le_pow_right₀ hG1 (by omega)
        have b4 : G ^ (S.erase i).card ≤ G ^ S.card := pow_le_pow_right₀ hG1 (by omega)
        have b5 : 0 ≤ G ^ (S.erase i).card := by positivity
        have b6 := mul_le_mul_of_nonneg_left b3 (by linarith : 0 ≤ 2 * t)
        have b7 := mul_le_mul_of_nonneg_right ht4 b5
        linarith
      · push Not at h2
        have hinj : ∀ i ∈ S, ∀ k ∈ S, h i = h k → i = k := h2
        have hT' : S.image h = T := by
          refine eq_of_subset_of_card_le ?_ ?_
          · intro x hx
            obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
            exact h1 i hi
          · rw [card_image_of_injOn (fun x hx y hy hxy => hinj x hx y hy hxy), hT]
        rw [← hT']
        exact Q_le hA (fun i hi => hR i (hS hi)) ht hε hεt hinj

/-- Rows outside `K` are estimated by their sums. -/
theorem P_mixed (hA : ∀ i j, 0 ≤ A i j) (hR : ∀ i ∈ K, IsRow t (A i) (h i) (L i)) (ht : 0 ≤ t)
    (ht4 : 4 * t ≤ 1) (hε : 0 ≤ ε) (hεt : 2 * t * (t + ε) = ε) {N : α → ℝ}
    (hN1 : ∀ i ∈ K, N i = Real.exp (t ^ 2 + 2 * t * ε)) (hN2 : ∀ i, i ∉ K → N i = ∑ j, A i j)
    (S : Finset α) : ∀ T : Finset α, S.card = T.card → P A S T ≤ ∏ i ∈ S, N i := by
  have hN0 : ∀ i, 0 ≤ N i := by
    intro i
    by_cases hi : i ∈ K
    · rw [hN1 i hi]; positivity
    · rw [hN2 i hi]; exact sum_nonneg fun j _ => hA i j
  induction S using Finset.strongInduction with
  | H S ih =>
    intro T hT
    by_cases hS : S ⊆ K
    · refine (P_le hA hR ht ht4 hε hεt S hS T hT).trans ?_
      rw [prod_congr rfl fun i hi => hN1 i (hS hi), prod_const]
    · obtain ⟨i, hi, hiK⟩ := not_subset.1 hS
      rw [P_expand A T hi, ← mul_prod_erase S N hi, hN2 i hiK, sum_mul]
      have hp : 0 ≤ ∏ k ∈ S.erase i, N k := prod_nonneg fun k _ => hN0 k
      calc _ ≤ ∑ j ∈ T, A i j * ∏ k ∈ S.erase i, N k := by
            refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (hA i j)
            exact ih _ (erase_ssubset hi) (T.erase j)
              (by rw [card_erase_of_mem hi, card_erase_of_mem hj, hT])
        _ ≤ _ := sum_le_univ_sum_of_nonneg fun j => mul_nonneg (hA i j) hp

end Claim

end Sub
/-! ## Row factors and the random-order factor -/

/-- The permanent. -/
def per {n : ℕ} (A : Fin n → Fin n → ℝ) : ℝ := ∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i)

/-- A row factor: a nonnegative function of nonnegative vectors of every length, symmetric, unchanged
by adding a zero coordinate, whose product over the rows bounds the permanent in every dimension. -/
structure IsRowFactor (N : (n : ℕ) → (Fin n → ℝ) → ℝ) : Prop where
  nonneg : ∀ n (a : Fin n → ℝ), (∀ j, 0 ≤ a j) → 0 ≤ N n a
  symm : ∀ n (a : Fin n → ℝ) (e : Equiv.Perm (Fin n)), N n (a ∘ e) = N n a
  pad : ∀ n (a : Fin n → ℝ), N (n + 1) (Fin.snoc (α := fun _ => ℝ) a 0) = N n a
  bound : ∀ n (A : Fin n → Fin n → ℝ), (∀ i j, 0 ≤ A i j) → per A ≤ ∏ i, N n (A i)

/-- `Λ(p) = ∑ⱼ pⱼ 𝔼 log (p(π ≥ j) / pⱼ)`, where `π` runs over all orders of the coordinates;
`π j` is the position of `j`. -/
noncomputable def Lam {r : ℕ} (p : Fin r → ℝ) : ℝ :=
  (∑ π : Equiv.Perm (Fin r), ∑ j, p j * Real.log ((∑ k, if π j ≤ π k then p k else 0) / p j))
    / (r.factorial : ℝ)

/-- The values `Λ(p) + ∑ⱼ pⱼ log aⱼ`, over the probability vectors `p` supported in the support of `a`. -/
def values {r : ℕ} (a : Fin r → ℝ) : Set ℝ :=
  {v | ∃ p : Fin r → ℝ, (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧ (∀ j, a j = 0 → p j = 0) ∧
    v = Lam p + ∑ j, p j * Real.log (a j)}

/-- The random-order row factor. -/
noncomputable def RR {r : ℕ} (a : Fin r → ℝ) : ℝ := Real.exp (sSup (values a))

theorem Lam_le {r : ℕ} (p : Fin r → ℝ) (h0 : ∀ j, 0 ≤ p j) (h1 : ∑ j, p j = 1) : Lam p ≤ r := by
  unfold Lam
  rw [div_le_iff₀ (by positivity)]
  have key : ∀ π : Equiv.Perm (Fin r), ∑ j, p j *
      Real.log ((∑ k, if π j ≤ π k then p k else 0) / p j) ≤ r := by
    intro π
    have : ∀ j ∈ (univ : Finset (Fin r)), p j *
        Real.log ((∑ k, if π j ≤ π k then p k else 0) / p j) ≤ 1 := by
      intro j _
      set s := ∑ k, if π j ≤ π k then p k else 0 with hs
      have hs1 : s ≤ 1 := by
        rw [← h1]
        refine sum_le_sum fun k _ => ?_
        split_ifs
        · exact le_rfl
        · exact h0 k
      have hs0 : 0 ≤ s := sum_nonneg fun k _ => by split_ifs; exacts [h0 k, le_rfl]
      rcases (h0 j).eq_or_lt with hj | hj
      · rw [← hj]; simp
      · rcases hs0.eq_or_lt with hz | hz
        · rw [← hz]; simp
        · have h2 := Real.log_le_sub_one_of_pos (div_pos hz hj)
          have h3 := mul_le_mul_of_nonneg_left h2 hj.le
          have h4 : p j * (s / p j - 1) = s - p j := by field_simp
          linarith
    calc _ ≤ ∑ _j : Fin r, (1 : ℝ) := sum_le_sum this
      _ = r := by simp
  calc _ ≤ ∑ _π : Equiv.Perm (Fin r), (r : ℝ) := sum_le_sum fun π _ => key π
    _ = _ := by simp [Fintype.card_perm, mul_comm]

/-- The supremum in the definition of `RR` is over a set that is bounded above. -/
theorem values_bddAbove {r : ℕ} (a : Fin r → ℝ) : BddAbove (values a) := by
  refine ⟨r + ∑ j, |Real.log (a j)|, ?_⟩
  rintro v ⟨p, h0, h1, _, rfl⟩
  refine add_le_add (Lam_le p h0 h1) (sum_le_sum fun j _ => ?_)
  have hj1 : p j ≤ 1 := by rw [← h1]; exact single_le_sum (fun k _ => h0 k) (mem_univ j)
  calc p j * Real.log (a j) ≤ p j * |Real.log (a j)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (h0 j)
    _ ≤ 1 * |Real.log (a j)| := mul_le_mul_of_nonneg_right hj1 (abs_nonneg _)
    _ = _ := one_mul _

theorem Lam_three (x y z : ℝ) : Lam ![x, y, z] =
    (x * (2 * Real.log ((x + y + z) / x) + Real.log ((x + y) / x) + Real.log ((x + z) / x)
        + 2 * Real.log (x / x))
      + y * (2 * Real.log ((x + y + z) / y) + Real.log ((x + y) / y) + Real.log ((y + z) / y)
        + 2 * Real.log (y / y))
      + z * (2 * Real.log ((x + y + z) / z) + Real.log ((x + z) / z) + Real.log ((y + z) / z)
        + 2 * Real.log (z / z))) / 6 := by
  have hu : (univ : Finset (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1, Equiv.swap 0 2,
      Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by
    decide
  unfold Lam
  rw [hu, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton]
  have hf : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hf]
  congr 1
  simp [Fin.sum_univ_three, Equiv.swap_apply_def]
  ring_nf

/-- A lower estimate for `RR` at `(1, t, t)`, by one trial vector. -/
theorem RR_lower {t q : ℝ} (ht : 0 < t) (hq : 0 < q) (hq4 : q ≤ 1 / 4)
    (hc : q ^ 3 = 2 * (t ^ 2) ^ 3) : Real.exp (q - 8 / 3 * q ^ 2) ≤ RR ![1, t, t] := by
  have hmem : Lam ![1 - 2 * q, q, q] + ∑ j, (![1 - 2 * q, q, q] : Fin 3 → ℝ) j *
      Real.log ((![1, t, t] : Fin 3 → ℝ) j) ∈ values ![1, t, t] := by
    refine ⟨![1 - 2 * q, q, q], ?_, ?_, ?_, rfl⟩
    · intro j; fin_cases j <;> simp <;> linarith
    · simp [Fin.sum_univ_three]; ring
    · intro j; fin_cases j <;> simp [ht.ne']
  refine le_trans (Real.exp_le_exp.2 ?_) (Real.exp_le_exp.2 (le_csSup (values_bddAbove _) hmem))
  rw [Lam_three]
  have hx : 0 < 1 - 2 * q := by linarith
  have hy : 0 < 1 - q := by linarith
  have e1 : 1 - q + q = 1 := by ring
  have e2 : 1 - 2 * q + q = 1 - q := by ring
  have e3 : q + q = 2 * q := by ring
  have hl : 3 * Real.log q = Real.log 2 + 6 * Real.log t := by
    have := congrArg Real.log hc
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at this
    push_cast at this; linarith
  simp only [e1, e2, e3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Real.log_one, mul_zero, zero_add]
  rw [Real.log_div one_ne_zero hx.ne', Real.log_div hy.ne' hx.ne', Real.log_div one_ne_zero hq.ne',
    Real.log_div hy.ne' hq.ne', Real.log_div (mul_ne_zero two_ne_zero hq.ne') hq.ne', div_self hx.ne', div_self hq.ne',
    Real.log_one, Real.log_mul two_ne_zero hq.ne']
  have b1 : -q ≤ (1 - q) * Real.log (1 - q) := by
    have := Real.one_sub_inv_le_log_of_pos hy
    have h2 := mul_le_mul_of_nonneg_left this hy.le
    have h3 : (1 - q) * (1 - (1 - q)⁻¹) = -q := by field_simp; ring
    linarith
  have b2 : (1 - 2 * q) * Real.log (1 - 2 * q) ≤ -(2 * q) * (1 - 2 * q) := by
    have := Real.log_le_sub_one_of_pos hx
    have h2 := mul_le_mul_of_nonneg_left this hx.le
    linarith
  have hl' : Real.log t = (3 * Real.log q - Real.log 2) / 6 := by linarith
  rw [hl']
  linarith

/-! ## A row factor that is smaller at `(1, t, t)` -/

/-- `a` is a rearrangement of `(1, t, t)` with zeros added. -/
def IsArr (t : ℝ) {n : ℕ} (a : Fin n → ℝ) : Prop :=
  (∑ j, if a j = 1 then 1 else 0) = 1 ∧ (∑ j, if a j = t then 1 else 0) = 2 ∧
    ∀ j, a j = 0 ∨ a j = 1 ∨ a j = t

open Classical in
/-- The new row factor: `exp (t² + 4t³/(1-2t))` on rearrangements of `(1,t,t)`, the sum elsewhere. -/
noncomputable def NN (t : ℝ) (n : ℕ) (a : Fin n → ℝ) : ℝ :=
  if IsArr t a then Real.exp (t ^ 2 + 4 * t ^ 3 / (1 - 2 * t)) else ∑ j, a j

theorem isArr_symm {t : ℝ} {n : ℕ} (a : Fin n → ℝ) (e : Equiv.Perm (Fin n)) :
    IsArr t (a ∘ e) ↔ IsArr t a := by
  unfold IsArr
  have h1 := Equiv.sum_comp e (fun j => if a j = 1 then 1 else 0)
  have h2 := Equiv.sum_comp e (fun j => if a j = t then 1 else 0)
  simp only [Function.comp_apply]
  rw [h1, h2]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h j => ?_, fun h j => h (e j)⟩)
  simpa using h (e.symm j)

theorem isArr_pad {t : ℝ} (ht : 0 < t) {n : ℕ} (a : Fin n → ℝ) :
    IsArr t (Fin.snoc (α := fun _ => ℝ) a 0 : Fin (n + 1) → ℝ) ↔ IsArr t a := by
  unfold IsArr
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.forall_fin_succ']
  simp [ht.ne]

theorem isArr_row {t : ℝ} (ht : 0 < t) {n : ℕ} {a : Fin n → ℝ} (H : IsArr t a) :
    ∃ h L, IsRow t a h L := by
  obtain ⟨h1, h2, h3⟩ := H
  rw [← card_filter] at h1 h2
  obtain ⟨h, hh⟩ := card_eq_one.1 h1
  refine ⟨h, univ.filter (fun j => a j = t), ⟨fun j => ?_, h2.le⟩⟩
  have hj : a j = 1 ↔ j = h := by
    have : j ∈ univ.filter (fun j => a j = 1) ↔ j ∈ ({h} : Finset (Fin n)) := by rw [hh]
    simpa using this
  by_cases e : j = h
  · rw [ite_eq_left e]; exact hj.2 e
  · rw [ite_eq_right e]
    simp only [mem_filter, mem_univ, true_and]
    rcases h3 j with h0 | h0 | h0
    · rw [h0]; simp [ht.ne]
    · exact absurd (hj.1 h0) e
    · simp [h0]

theorem NN_isRowFactor {t : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) : IsRowFactor (NN t) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n a ha
    unfold NN
    split_ifs
    · positivity
    · exact sum_nonneg fun j _ => ha j
  · intro n a e
    unfold NN
    simp only [isArr_symm, Function.comp_apply]
    rw [Equiv.sum_comp e a]
  · intro n a
    unfold NN
    simp only [isArr_pad ht, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, add_zero]
  · intro n A hA
    have hd : 0 < 1 - 2 * t := by linarith
    have hrow : ∀ i, ∃ h L, IsArr t (A i) → IsRow t (A i) h L := by
      intro i
      by_cases H : IsArr t (A i)
      · obtain ⟨h, L, hL⟩ := isArr_row ht H
        exact ⟨h, L, fun _ => hL⟩
      · exact ⟨i, ∅, fun h => absurd h H⟩
    choose h L hL using hrow
    have hexp : t ^ 2 + 4 * t ^ 3 / (1 - 2 * t) = t ^ 2 + 2 * t * (2 * t ^ 2 / (1 - 2 * t)) := by
      field_simp; ring
    have := P_mixed (A := A) (t := t) (ε := 2 * t ^ 2 / (1 - 2 * t))
      (K := univ.filter fun i => IsArr t (A i)) (h := h) (L := L) (N := fun i => NN t n (A i)) hA
      (fun i hi => hL i (mem_filter.1 hi).2) ht.le (by linarith) (by positivity)
      (by field_simp; ring)
      (fun i hi => by
        show NN t n (A i) = _
        unfold NN; rw [ite_eq_left (mem_filter.1 hi).2, hexp])
      (fun i hi => by
        show NN t n (A i) = _
        unfold NN; rw [ite_eq_right fun H => hi (mem_filter.2 ⟨mem_univ _, H⟩)])
      univ univ rfl
    rw [P_univ] at this
    exact this

/-- **Theorem.** For every `0 < t ≤ 1/20` the random-order row factor is not minimal at `(1, t, t)`:
some row factor has a smaller value there. -/
theorem not_minimal {t : ℝ} (ht : 0 < t) (ht20 : t ≤ 1 / 20) :
    ∃ N, IsRowFactor N ∧ N 3 ![1, t, t] = Real.exp (t ^ 2 + 4 * t ^ 3 / (1 - 2 * t)) ∧
      N 3 ![1, t, t] < RR ![1, t, t] := by
  have harr : IsArr t (![1, t, t] : Fin 3 → ℝ) := by
    have h1 : t ≠ 1 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [Fin.sum_univ_three]; simp [h1]
    · rw [Fin.sum_univ_three]; simp [h1.symm]
    · intro j; fin_cases j <;> simp
  have hN : NN t 3 ![1, t, t] = Real.exp (t ^ 2 + 4 * t ^ 3 / (1 - 2 * t)) := by
    unfold NN; rw [ite_eq_left harr]
  refine ⟨NN t, NN_isRowFactor ht (by linarith), hN, ?_⟩
  obtain ⟨κ, hκ0, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ^ 3 = 2 :=
    ⟨2 ^ ((1 : ℝ) / 3), by positivity, by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num⟩
  have k1 : 1.2599 < κ := by
    by_contra hk
    have := pow_le_pow_left₀ hκ0.le (not_lt.1 hk) 3
    rw [hκ] at this; norm_num at this
  have k2 : κ < 1.26 := by
    by_contra hk
    have := pow_le_pow_left₀ (by norm_num) (not_lt.1 hk) 3
    rw [hκ] at this; norm_num at this
  have hd : 0 < 1 - 2 * t := by linarith
  have ht2 : 0 < t ^ 2 := by positivity
  have ht3 : t ^ 2 ≤ 1 / 400 := by nlinarith
  rw [hN]
  refine lt_of_lt_of_le (Real.exp_lt_exp.2 ?_)
    (RR_lower (q := κ * t ^ 2) ht (by positivity) (by nlinarith) (by rw [mul_pow, hκ]))
  have m1 : 4 * t ^ 3 / (1 - 2 * t) ≤ 2 / 9 * t ^ 2 := by
    rw [div_le_iff₀ hd]
    nlinarith [mul_nonneg ht2.le (by linarith : 0 ≤ 1 / 20 - t)]
  have m2 : κ ^ 2 ≤ 1.6 := by nlinarith
  have m3 : 8 / 3 * (κ * t ^ 2) ^ 2 ≤ 0.011 * t ^ 2 := by
    have : (κ * t ^ 2) ^ 2 = κ ^ 2 * t ^ 2 * t ^ 2 := by ring
    rw [this]
    have h1 : κ ^ 2 * t ^ 2 ≤ 1.6 * (1 / 400) := by
      exact mul_le_mul m2 ht3 ht2.le (by norm_num)
    nlinarith
  nlinarith

/-- Every matrix whose rows are rearrangements of `(1, t, t)` with zeros. -/
theorem per_le {t : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hA : ∀ i, IsArr t (A i)) :
    per A ≤ Real.exp (t ^ 2 + 4 * t ^ 3 / (1 - 2 * t)) ^ n := by
  have h0 : ∀ i j, 0 ≤ A i j := by
    intro i j
    rcases (hA i).2.2 j with h | h | h <;> rw [h]
    · exact zero_le_one
    · exact ht.le
  have h1 := (NN_isRowFactor ht ht4).bound n A h0
  have h2 : ∀ i ∈ (univ : Finset (Fin n)), NN t n (A i) =
      Real.exp (t ^ 2 + 4 * t ^ 3 / (1 - 2 * t)) := by
    intro i _
    unfold NN; rw [ite_eq_left (hA i)]
  rw [prod_congr rfl h2, prod_const] at h1
  simpa using h1

/-! ## Two nonzero entries: the random-order factor is minimal -/

theorem Lam_two (x y : ℝ) : Lam ![x, y] =
    (x * (Real.log ((x + y) / x) + Real.log (x / x))
      + y * (Real.log ((x + y) / y) + Real.log (y / y))) / 2 := by
  have hu : (univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  unfold Lam
  rw [hu, sum_insert (by decide), sum_singleton]
  have hf : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [hf]
  congr 1
  simp [Fin.sum_univ_two, Equiv.swap_apply_def]

theorem gibbs {p a S : ℝ} (hp : 0 ≤ p) (ha : 0 < a) (hS : 0 < S) :
    p * Real.log (1 / p) + 2 * (p * Real.log a) ≤ p * Real.log S + a ^ 2 / S - p := by
  rcases hp.eq_or_lt with h | h
  · have h0 : 0 ≤ a ^ 2 / S := by positivity
    rw [← h]; simpa using h0
  · have h1 := Real.log_le_sub_one_of_pos (show 0 < a ^ 2 / (p * S) by positivity)
    rw [Real.log_div (pow_ne_zero 2 ha.ne') (mul_ne_zero h.ne' hS.ne'),
      Real.log_mul h.ne' hS.ne', Real.log_pow] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hp
    have h3 : p * (a ^ 2 / (p * S) - 1) = a ^ 2 / S - p := by field_simp
    rw [Real.log_div one_ne_zero h.ne', Real.log_one]
    push_cast at h2
    linarith

/-- With two nonzero entries every row factor is at least `RR`. -/
theorem minimal_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {N : (n : ℕ) → (Fin n → ℝ) → ℝ}
    (hN : IsRowFactor N) : RR ![a, b] ≤ N 2 ![a, b] := by
  have hS : 0 < a ^ 2 + b ^ 2 := by positivity
  have hsw : (![a, b] : Fin 2 → ℝ) ∘ (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) = ![b, a] := by
    funext i; fin_cases i <;> simp
  have h1 := hN.bound 2 ![![a, b], ![b, a]] (by
    intro i j; fin_cases i <;> fin_cases j <;> simp [ha.le, hb.le])
  have h2 : per (![![a, b], ![b, a]] : Fin 2 → Fin 2 → ℝ) = a ^ 2 + b ^ 2 := by
    unfold per
    rw [show (univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
      sum_insert (by decide), sum_singleton]
    simp [Fin.prod_univ_two]; ring
  rw [h2, Fin.prod_univ_two] at h1
  have h3 : N 2 ![b, a] = N 2 ![a, b] := by rw [← hsw, hN.symm]
  have h1' : a ^ 2 + b ^ 2 ≤ N 2 ![a, b] * N 2 ![a, b] := by
    have := h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rwa [h3] at this
  have hN0 : 0 ≤ N 2 ![a, b] := hN.nonneg 2 _ (by intro j; fin_cases j <;> simp [ha.le, hb.le])
  have hNp : 0 < N 2 ![a, b] := by
    rcases hN0.eq_or_lt with h | h
    · rw [← h] at h1'; linarith
    · exact h
  have hlog : Real.log (a ^ 2 + b ^ 2) ≤ 2 * Real.log (N 2 ![a, b]) := by
    have := Real.log_le_log hS h1'
    rw [Real.log_mul hNp.ne' hNp.ne'] at this
    linarith
  unfold RR
  rw [← Real.le_log_iff_exp_le hNp]
  refine csSup_le ?_ ?_
  · refine ⟨_, ![1, 0], ?_, ?_, ?_, rfl⟩
    · intro j; fin_cases j <;> simp
    · simp
    · intro j; fin_cases j <;> simp [ha.ne']
  · rintro v ⟨p, h0, hs, _, rfl⟩
    have hp : p = ![p 0, p 1] := by funext i; fin_cases i <;> rfl
    rw [Fin.sum_univ_two] at hs
    rw [hp, Lam_two, hs, Fin.sum_univ_two]
    have g1 := gibbs (h0 0) ha hS
    have g2 := gibbs (h0 1) hb hS
    have g3 : ∀ x : ℝ, x * Real.log (x / x) = 0 := by
      intro x
      by_cases hx : x = 0
      · simp [hx]
      · rw [div_self hx]; simp
    have g4 : a ^ 2 / (a ^ 2 + b ^ 2) + b ^ 2 / (a ^ 2 + b ^ 2) = 1 := by
      field_simp
    have g5 : p 0 * Real.log (a ^ 2 + b ^ 2) + p 1 * Real.log (a ^ 2 + b ^ 2)
        = Real.log (a ^ 2 + b ^ 2) := by rw [← add_mul, hs, one_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_add, mul_add, g3, g3]
    linarith

end OAMD.RowFactor
