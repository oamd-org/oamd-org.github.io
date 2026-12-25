import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edges of a bipartite graph with a unique minimum dominating set

A graph is a Mathlib `SimpleGraph` on a finite type. Bipartite is `SimpleGraph.IsBipartite`,
that is, colourable with two colours. The conjecture mentioned here is Conjecture 1 of
G. Koch and D. Narayan, arXiv:2511.01719v1. Demonstrandum Research refuted it in June 2026, and
the repository FlareZ123/sniper posted the exact maximum for all n >= 3g in December 2026. The
first part of the proof of `upper_bound` follows Lemma 3.1 of S. Ferneyhough, R. Haas, D. Hanson
and G. MacGillivray, Discrete Mathematics 245 (2002).
-/

open Finset

set_option linter.unusedSectionVars false

namespace OAMD.UniqueDom

variable {V : Type*}

/-- `S` dominates `G`: every vertex is in `S` or has a neighbour in `S`. -/
def IsDom (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, v ∈ S ∨ ∃ u ∈ S, G.Adj u v

/-- `D` is the unique minimum dominating set of `G`. -/
def IsUMD (G : SimpleGraph V) (D : Finset V) : Prop :=
  IsDom G D ∧ ∀ S : Finset V, IsDom G S → S.card ≤ D.card → S = D

section upper
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {P Q D : Finset V}

/-- every non-isolated vertex of `D` has a neighbour outside `D` -/
lemma exists_nbr_not_mem (hD : IsUMD G D) {d v : V} (hd : d ∈ D) (hv : G.Adj d v) :
    ∃ w, G.Adj d w ∧ w ∉ D := by
  by_contra hcon
  push Not at hcon
  have hdom : IsDom G (D.erase d) := by
    intro z
    by_cases hz : z = d
    · subst hz
      exact Or.inr ⟨v, mem_erase.2 ⟨hv.ne', hcon v hv⟩, hv.symm⟩
    · by_cases hzD : z ∈ D
      · exact Or.inl (mem_erase.2 ⟨hz, hzD⟩)
      · rcases hD.1 z with h | ⟨y, hy, hyz⟩
        · exact absurd h hzD
        · refine Or.inr ⟨y, mem_erase.2 ⟨?_, hy⟩, hyz⟩
          rintro rfl
          exact hzD (hcon z hyz)
  have := hD.2 _ hdom (card_le_card (erase_subset _ _))
  rw [← this] at hd
  simp at hd

/-- vertices of `P` having a neighbour in `Q` that is not a neighbour of `u` -/
def X (G : SimpleGraph V) [DecidableRel G.Adj] (P Q : Finset V) (u : V) : Finset V :=
  P.filter fun x => ∃ r ∈ Q, ¬ G.Adj u r ∧ G.Adj x r

/-- the vertices of `P` adjacent to `w` or lying in `X` -/
def Y (G : SimpleGraph V) [DecidableRel G.Adj] (P Q : Finset V) (u w : V) : Finset V :=
  P.filter fun x => G.Adj x w ∨ x ∈ X G P Q u

/-- the test set -/
def T (G : SimpleGraph V) [DecidableRel G.Adj] (P Q : Finset V) (u w : V) : Finset V :=
  insert u (insert w ((Q.filter fun r => ¬ G.Adj u r) ∪ (P \ Y G P Q u w)))

variable (hPQ : Disjoint P Q) (hcov : ∀ v, v ∈ P ∨ v ∈ Q)
  (hadj : ∀ a b, G.Adj a b → a ∈ P → b ∈ Q)

include hcov in
lemma T_dom {u w : V} : IsDom G (T G P Q u w) := by
  intro v
  rcases hcov v with hv | hv
  · by_cases hy : v ∈ Y G P Q u w
    · rcases (mem_filter.1 hy).2 with h | h
      · exact Or.inr ⟨w, by simp [T], h.symm⟩
      · obtain ⟨r, hr, hur, hvr⟩ := (mem_filter.1 h).2
        exact Or.inr ⟨r, by simp [T, hr, hur], hvr.symm⟩
    · left; simp [T, hv, hy]
  · by_cases huv : G.Adj u v
    · exact Or.inr ⟨u, by simp [T], huv⟩
    · left; simp [T, hv, huv]

include hadj in
lemma nbr_eq {u : V} (hu : u ∈ P) : G.neighborFinset u = Q.filter fun r => G.Adj u r := by
  ext r
  simp only [SimpleGraph.mem_neighborFinset, mem_filter]
  exact ⟨fun h => ⟨hadj _ _ h hu, h⟩, fun h => h.2⟩

include hPQ hcov hadj in
lemma T_card {u w : V} (hu : u ∈ P) :
    (T G P Q u w).card + G.degree u + (Y G P Q u w).card ≤ Fintype.card V + 2 := by
  have h1 : (T G P Q u w).card ≤ ((Q.filter fun r => ¬ G.Adj u r).card + (P \ Y G P Q u w).card) + 1 + 1 := by
    unfold T
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)) _)
  have h2 : (P \ Y G P Q u w).card + (Y G P Q u w).card = P.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have h3 : G.degree u + (Q.filter fun r => ¬ G.Adj u r).card = Q.card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, nbr_eq hadj hu]
    exact card_filter_add_card_filter_not _
  have h4 : P.card + Q.card = Fintype.card V := by
    rw [← card_union_of_disjoint hPQ, ← card_univ]
    congr 1; ext v; simpa using hcov v
  omega

include hadj in
/-- pointwise comparison used in the counting step -/
lemma deg_le {u x : V} (hx : x ∈ P) (hmax : G.degree x ≤ G.degree u) :
    G.degree x ≤ ((G.neighborFinset u).filter fun w => x ∈ Y G P Q u w).card := by
  by_cases hX : x ∈ X G P Q u
  · rw [filter_true_of_mem (fun w _ => by simp [Y, hx, hX])]
    simpa using hmax
  · rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine card_le_card fun r hr => ?_
    rw [SimpleGraph.mem_neighborFinset] at hr
    have hur : G.Adj u r := by
      by_contra h
      exact hX (mem_filter.2 ⟨hx, r, hadj _ _ hr hx, h, hr⟩)
    simp [Y, hx, hur, hr]

lemma swap_sum (u : V) :
    ∑ x ∈ P, ((G.neighborFinset u).filter fun w => x ∈ Y G P Q u w).card
      = ∑ w ∈ G.neighborFinset u, (Y G P Q u w).card := by
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := P) (t := G.neighborFinset u) (fun x w => x ∈ Y G P Q u w)
  simp only [bipartiteAbove, bipartiteBelow] at this
  rw [this]
  refine sum_congr rfl fun w _ => ?_
  congr 1
  ext x
  simp only [Y, mem_filter]
  tauto

include hadj in
lemma sum_deg_le {u : V} (hmax : ∀ x ∈ P, G.degree x ≤ G.degree u) :
    ∑ x ∈ P, G.degree x ≤ ∑ w ∈ G.neighborFinset u, (Y G P Q u w).card := by
  rw [← swap_sum]
  exact sum_le_sum fun x hx => deg_le hadj hx (hmax x hx)

lemma amgm {a c m : ℕ} (h : a + c ≤ m) : 4 * (a * c) ≤ m ^ 2 := by
  have : (a + c) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left h 2
  have h2 : 4 * (a * c) ≤ (a + c) ^ 2 := by
    zify; nlinarith [sq_nonneg ((a : ℤ) - c)]
  exact h2.trans this

lemma card_D_le (D : Finset V) : D.card ≤ Fintype.card V := card_le_univ D

include hPQ hcov hadj in
/-- Main case: no test set equals `D`. -/
lemma case_one (hD : IsUMD G D) {u : V} (hu : u ∈ P)
    (hmax : ∀ x ∈ P, G.degree x ≤ G.degree u)
    (hne : ∀ w ∈ G.neighborFinset u, T G P Q u w ≠ D) :
    4 * ∑ x ∈ P, G.degree x ≤ (Fintype.card V - D.card + 1) ^ 2 := by
  have hc := card_D_le D
  have hY : ∀ w ∈ G.neighborFinset u,
      G.degree u + (Y G P Q u w).card ≤ Fintype.card V - D.card + 1 := by
    intro w hw
    have h1 := T_card (w := w) hPQ hcov hadj hu
    have h2 : D.card < (T G P Q u w).card := by
      by_contra h
      exact hne w hw (hD.2 _ (T_dom hcov) (not_lt.1 h))
    omega
  have hs := sum_deg_le hadj hmax
  rcases (G.neighborFinset u).eq_empty_or_nonempty with h0 | ⟨w0, hw0⟩
  · rw [h0] at hs; simp only [sum_empty] at hs
    have : ∑ x ∈ P, G.degree x = 0 := by omega
    rw [this]; exact Nat.zero_le _
  · have h1 := hY w0 hw0
    have h3 : ∑ w ∈ G.neighborFinset u, (Y G P Q u w).card
        ≤ G.degree u * (Fintype.card V - D.card + 1 - G.degree u) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← smul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun w hw => ?_
      have := hY w hw
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      omega
    calc 4 * ∑ x ∈ P, G.degree x
        ≤ 4 * (G.degree u * (Fintype.card V - D.card + 1 - G.degree u)) := by omega
      _ ≤ _ := amgm (by omega)

include hPQ hcov hadj in
lemma T_card_eq {u w : V} (hu : u ∈ P) (huw : G.Adj u w) :
    (T G P Q u w).card + G.degree u + (Y G P Q u w).card = Fintype.card V + 2 := by
  have hwQ := hadj _ _ huw hu
  have hwP : w ∉ P := fun h => (disjoint_left.1 hPQ h) hwQ
  have huQ : u ∉ Q := disjoint_left.1 hPQ hu
  have h1 : (T G P Q u w).card = ((Q.filter fun r => ¬ G.Adj u r).card + (P \ Y G P Q u w).card) + 1 + 1 := by
    unfold T
    rw [card_insert_of_notMem, card_insert_of_notMem, card_union_of_disjoint]
    · exact disjoint_left.2 fun x hx hx' =>
        disjoint_left.1 hPQ (mem_sdiff.1 hx').1 (mem_filter.1 hx).1
    · simp [huw, hwP]
    · simp [huw.ne, huQ, Y, hu, huw]
  have h2 : (P \ Y G P Q u w).card + (Y G P Q u w).card = P.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have h3 : G.degree u + (Q.filter fun r => ¬ G.Adj u r).card = Q.card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, nbr_eq hadj hu]
    exact card_filter_add_card_filter_not _
  have h4 : P.card + Q.card = Fintype.card V := by
    rw [← card_union_of_disjoint hPQ, ← card_univ]
    congr 1; ext v; simpa using hcov v
  omega

lemma sum_le_of_one {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℕ} {i : ι} {c : ℕ}
    (hi : i ∈ s) (h : ∀ j ∈ s, j ≠ i → f j ≤ c) :
    ∑ j ∈ s, f j ≤ f i + (s.card - 1) * c := by
  rw [← add_sum_erase _ _ hi, ← card_erase_of_mem hi, ← smul_eq_mul]
  exact Nat.add_le_add_left (sum_le_card_nsmul _ _ _ fun j hj =>
    h j (mem_of_mem_erase hj) (ne_of_mem_erase hj)) _

lemma sum_lt_of_one {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℕ} {i k : ι} {c : ℕ}
    (hi : i ∈ s) (hk : k ∈ s) (hki : k ≠ i) (h : ∀ j ∈ s, j ≠ i → f j ≤ c) (hlt : f k < c) :
    ∑ j ∈ s, f j < f i + (s.card - 1) * c := by
  rw [← add_sum_erase _ _ hi, ← card_erase_of_mem hi, ← smul_eq_mul, ← sum_const]
  exact Nat.add_lt_add_left (sum_lt_sum (fun j hj => h j (mem_of_mem_erase hj) (ne_of_mem_erase hj))
    ⟨k, mem_erase.2 ⟨hki, hk⟩, hlt⟩) _

lemma arith_ne {a b e : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b)
    (h1 : e ≤ a + (b - 1) * (a - 1)) (h2 : e ≤ b + (a - 1) * (b - 1)) :
    4 * e ≤ (a + b - 1) ^ 2 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hb
  have h3 : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
  rw [h3]
  simp only [Nat.add_sub_cancel] at h1 h2
  rcases lt_or_gt_of_ne (show a ≠ b by omega) with h | h
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt h
    nlinarith
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt h
    nlinarith

lemma arith_eq {a e : ℕ} (ha : 1 ≤ a) (h1 : e < a + (a - 1) * (a - 1)) :
    4 * e ≤ (a + a - 1) ^ 2 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ha
  have h3 : a + 1 + (a + 1) - 1 = 2 * a + 1 := by omega
  rw [h3]
  simp only [Nat.add_sub_cancel] at h1
  nlinarith

/-- Exceptional case: some test set equals `D`. -/
lemma case_two (hPQ : Disjoint P Q) (hcov : ∀ v, v ∈ P ∨ v ∈ Q)
    (hadj : ∀ a b, G.Adj a b → a ∈ P → b ∈ Q) (hadj' : ∀ a b, G.Adj a b → a ∈ Q → b ∈ P)
    (hD : IsUMD G D) {u w0 : V} (hu : u ∈ P)
    (hmax : ∀ x ∈ P, G.degree x ≤ G.degree u)
    (hall : ∀ x ∈ P, G.degree x = G.degree u → x ∈ D)
    (huw : G.Adj u w0) (hT : T G P Q u w0 = D) :
    4 * ∑ x ∈ P, G.degree x ≤ (Fintype.card V - D.card + 1) ^ 2 := by
  have hc := card_D_le D
  have hw0Q := hadj _ _ huw hu
  have nPQ : ∀ v, v ∈ P → v ∈ Q → False := fun v h h' => disjoint_left.1 hPQ h h'
  have hw0N : w0 ∈ G.neighborFinset u := by simpa using huw
  have huD : u ∈ D := by rw [← hT]; simp [T]
  have hw0D : w0 ∈ D := by rw [← hT]; simp [T]
  have hR : ∀ r ∈ Q, ¬ G.Adj u r → r ∈ D := by
    intro r hr h; rw [← hT]; simp [T, hr, h]
  have hND : ∀ w, G.Adj u w → w ∈ D → w = w0 := by
    intro w hw hwD
    rw [← hT] at hwD
    simp only [T, mem_insert, mem_union, mem_filter, mem_sdiff] at hwD
    rcases hwD with h | h | h | h
    · exact absurd h hw.ne'
    · exact h
    · exact absurd hw h.2
    · exact (nPQ _ h.1 (hadj _ _ hw hu)).elim
  have hYw0 : (T G P Q u w0).card + G.degree u + (Y G P Q u w0).card = Fintype.card V + 2 :=
    T_card_eq hPQ hcov hadj hu huw
  rw [hT] at hYw0
  have hYne : ∀ w, G.Adj u w → w ≠ w0 →
      G.degree u + (Y G P Q u w).card ≤ Fintype.card V - D.card + 1 := by
    intro w hw hne
    have h1 := T_card (w := w) hPQ hcov hadj hu
    have h2 : D.card < (T G P Q u w).card := by
      by_contra h
      have := hD.2 _ (T_dom hcov) (not_lt.1 h)
      exact hne (hND w hw (by rw [← this]; simp [T]))
    omega
  have hdu : (G.neighborFinset u).card = G.degree u := SimpleGraph.card_neighborFinset_eq_degree _ _
  have hb : 1 ≤ G.degree u := by rw [← hdu]; exact card_pos.2 ⟨w0, hw0N⟩
  have hsumY : ∑ w ∈ G.neighborFinset u, (Y G P Q u w).card
      ≤ (Y G P Q u w0).card + (G.degree u - 1) * ((Y G P Q u w0).card - 1) := by
    rw [← hdu]
    refine sum_le_of_one hw0N fun j hj hne => ?_
    have := hYne j (by simpa using hj) hne
    omega
  have huY : u ∈ Y G P Q u w0 := by simp [Y, hu, huw]
  have ha : 1 ≤ (Y G P Q u w0).card := card_pos.2 ⟨u, huY⟩
  by_cases hXD : ∃ v ∈ X G P Q u, v ∉ D
  · -- a vertex of `X` outside `D` gives a strict saving
    obtain ⟨v, hvX, hvD⟩ := hXD
    have hvP : v ∈ P := (mem_filter.1 hvX).1
    have hvlt : G.degree v < G.degree u :=
      lt_of_le_of_ne (hmax v hvP) fun h => hvD (hall v hvP h)
    have hlt : ∑ x ∈ P, G.degree x < ∑ w ∈ G.neighborFinset u, (Y G P Q u w).card := by
      rw [← swap_sum]
      refine sum_lt_sum (fun x hx => deg_le hadj hx (hmax x hx)) ⟨v, hvP, ?_⟩
      rw [filter_true_of_mem (fun w _ => by simp [Y, hvP, hvX])]
      simpa using hvlt
    have key : ∑ x ∈ P, G.degree x ≤ G.degree u * ((Y G P Q u w0).card - 1) := by
      obtain ⟨b, hb'⟩ := Nat.exists_eq_add_of_le' hb
      obtain ⟨a, ha'⟩ := Nat.exists_eq_add_of_le' ha
      rw [hb', ha'] at hsumY ⊢
      simp only [Nat.add_sub_cancel] at hsumY ⊢
      nlinarith
    exact (Nat.mul_le_mul_left 4 key).trans (amgm (by omega))
  push Not at hXD
  have hX0 : ∀ x, x ∉ X G P Q u := by
    intro x hx
    obtain ⟨hxP, r, hr, hur, hxr⟩ := mem_filter.1 hx
    obtain ⟨v, hrv, hvD⟩ := exists_nbr_not_mem hD (hR r hr hur) hxr.symm
    exact hvD (hXD v (mem_filter.2 ⟨hadj' _ _ hrv hr, r, hr, hur, hrv.symm⟩))
  have hQN : ∀ x r, x ∈ P → G.Adj x r → G.Adj u r := by
    intro x r hx hxr
    by_contra h
    exact hX0 x (mem_filter.2 ⟨hx, r, hadj _ _ hxr hx, h, hxr⟩)
  have hYmem : ∀ x w, x ∈ Y G P Q u w ↔ x ∈ P ∧ G.Adj x w := by
    intro x w; simp [Y, hX0]
  have hPD : ∀ x ∈ P, ¬ G.Adj x w0 → x ∈ D := by
    intro x hx h
    rw [← hT]; simp [T, hx, hYmem, h]
  have hiso : ∀ x v, x ∈ P → ¬ G.Adj x w0 → ¬ G.Adj x v := by
    intro x v0 hx hxw hxv0
    obtain ⟨v, hxv, hvD⟩ := exists_nbr_not_mem hD (hPD x hx hxw) hxv0
    have hdom : IsDom G (insert v (D.erase x)) := by
      intro z
      by_cases hzx : z = x
      · subst hzx; exact Or.inr ⟨v, mem_insert_self _ _, hxv.symm⟩
      by_cases hzD : z ∈ D
      · left; simp [hzx, hzD]
      right
      rcases hcov z with hz | hz
      · have hzw : G.Adj z w0 := by by_contra h; exact hzD (hPD z hz h)
        refine ⟨w0, ?_, hzw.symm⟩
        have : w0 ≠ x := fun h => nPQ x hx (h ▸ hw0Q)
        simp [this, hw0D]
      · have huz : G.Adj u z := by by_contra h; exact hzD (hR z hz h)
        refine ⟨u, ?_, huz⟩
        have : u ≠ x := fun h => hxw (h ▸ huw)
        simp [this, huD]
    have hcard : (insert v (D.erase x)).card ≤ D.card := by
      have h1 := card_insert_le v (D.erase x)
      have h2 := card_erase_add_one (hPD x hx hxw)
      omega
    exact hvD ((hD.2 _ hdom hcard) ▸ mem_insert_self _ _)
  set A := Y G P Q u w0 with hA
  have hsumA : ∑ x ∈ P, G.degree x = ∑ x ∈ A, G.degree x := by
    symm
    refine sum_subset (filter_subset _ _) fun x hx hxA => ?_
    have h : ¬ G.Adj x w0 := fun h => hxA ((hYmem _ _).2 ⟨hx, h⟩)
    rw [← SimpleGraph.card_neighborFinset_eq_degree, card_eq_zero, eq_empty_iff_forall_notMem]
    intro v hv; exact hiso x v hx h (by simpa using hv)
  have hdA : ∀ x ∈ A, x ≠ u → G.degree x ≤ G.degree u - 1 := by
    intro x hx hxu
    obtain ⟨hxP, hxw⟩ := (hYmem _ _).1 hx
    have h1 := hmax x hxP
    have h2 : G.degree x ≠ G.degree u := by
      intro h
      have hxD := hall x hxP h
      rw [← hT] at hxD
      simp only [T, mem_insert, mem_union, mem_filter, mem_sdiff] at hxD
      rcases hxD with h | h | h | h
      · exact hxu h
      · exact nPQ x hxP (h ▸ hw0Q)
      · exact nPQ x hxP h.1
      · exact h.2 hx
    omega
  have hs1 : ∑ x ∈ P, G.degree x ≤ A.card + (G.degree u - 1) * (A.card - 1) :=
    (sum_deg_le hadj hmax).trans hsumY
  have hs2 : ∑ x ∈ P, G.degree x ≤ G.degree u + (A.card - 1) * (G.degree u - 1) := by
    rw [hsumA]; exact sum_le_of_one huY hdA
  have hm : Fintype.card V - D.card + 1 = A.card + G.degree u - 1 := by omega
  rw [hm]
  by_cases hab : A.card = G.degree u
  swap
  · exact arith_ne ha hb hab hs1 hs2
  -- balanced case
  rw [← hab] at hs1 hs2 hdA hdu ⊢
  refine arith_eq ha ?_
  by_contra hcon
  rw [not_lt] at hcon
  rcases Nat.lt_or_ge 1 A.card with h1 | h1
  · obtain ⟨x, hxA, hxu⟩ := exists_mem_ne h1 u
    obtain ⟨hxP, hxw⟩ := (hYmem _ _).1 hxA
    have hdx : G.degree x = A.card - 1 := by
      by_contra h
      have h2 : G.degree x < A.card - 1 := lt_of_le_of_ne (hdA x hxA hxu) h
      have h3 := sum_lt_of_one (f := fun x => G.degree x) huY hxA hxu hdA h2
      rw [← hsumA, ← hab] at h3
      exact absurd hcon (not_le.2 h3)
    have hsub : G.neighborFinset x ⊆ G.neighborFinset u := by
      intro r hr
      simp only [SimpleGraph.mem_neighborFinset] at hr ⊢
      exact hQN x r hxP hr
    have h4 : (G.neighborFinset u \ G.neighborFinset x).card = 1 := by
      have h5 := card_sdiff_add_card_eq_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree G x] at h5
      omega
    obtain ⟨w, hw⟩ := card_eq_one.1 h4
    have hw1 : G.Adj u w ∧ ¬ G.Adj x w := by
      have : w ∈ G.neighborFinset u \ G.neighborFinset x := by rw [hw]; simp
      simpa using this
    have hw2 : ∀ z, G.Adj u z → ¬ G.Adj x z → z = w := by
      intro z hz hz'
      have : z ∈ G.neighborFinset u \ G.neighborFinset x := by simp [hz, hz']
      rw [hw] at this; simpa using this
    have hww0 : w ≠ w0 := fun h => hw1.2 (h ▸ hxw)
    have hwQ := hadj _ _ hw1.1 hu
    have hYw : (Y G P Q u w).card = A.card - 1 := by
      by_contra h
      have h2 : (Y G P Q u w).card < A.card - 1 := by
        have := hYne w hw1.1 hww0
        omega
      have h3 := sum_lt_of_one (f := fun w => (Y G P Q u w).card) (c := A.card - 1) hw0N
        (by simpa using hw1.1) hww0
        (fun j hj hne => by
          have := hYne j (by simpa using hj) hne
          omega) h2
      rw [hdu] at h3
      exact absurd (hcon.trans (sum_deg_le hadj hmax)) (not_le.2 h3)
    have hYsub : Y G P Q u w ⊆ A := by
      intro z hz
      obtain ⟨hzP, hzw⟩ := (hYmem _ _).1 hz
      refine (hYmem _ _).2 ⟨hzP, ?_⟩
      by_contra h
      exact hiso z w hzP h hzw
    have h6 : (A \ Y G P Q u w).card = 1 := by
      have := card_sdiff_add_card_eq_card hYsub
      omega
    obtain ⟨x', hx'⟩ := card_eq_one.1 h6
    have hxx' : x = x' := by
      have : x ∈ A \ Y G P Q u w := mem_sdiff.2 ⟨hxA, fun h => hw1.2 ((hYmem _ _).1 h).2⟩
      rw [hx'] at this; simpa using this
    subst hxx'
    have hx2 : ∀ z ∈ A, ¬ G.Adj z w → z = x := by
      intro z hz hz'
      have : z ∈ A \ Y G P Q u w := mem_sdiff.2 ⟨hz, fun h => hz' ((hYmem _ _).1 h).2⟩
      rw [hx'] at this; simpa using this
    have hdom : IsDom G (insert x (insert w ((D.erase u).erase w0))) := by
      intro z
      rcases hcov z with hz | hz
      · by_cases hzw0 : G.Adj z w0
        · by_cases hzw : G.Adj z w
          · exact Or.inr ⟨w, by simp, hzw.symm⟩
          · left; rw [hx2 z ((hYmem _ _).2 ⟨hz, hzw0⟩) hzw]; simp
        · left
          have h1 : z ≠ u := fun h => hzw0 (h ▸ huw)
          have h2 : z ≠ w0 := fun h => nPQ z hz (h ▸ hw0Q)
          simp [h1, h2, hPD z hz hzw0]
      · by_cases huz : G.Adj u z
        · by_cases hxz : G.Adj x z
          · exact Or.inr ⟨x, by simp, hxz⟩
          · left; rw [hw2 z huz hxz]; simp
        · left
          have h1 : z ≠ u := fun h => nPQ u hu (h ▸ hz)
          have h2 : z ≠ w0 := fun h => huz (h ▸ huw)
          simp [h1, h2, hR z hz huz]
    have hcard : (insert x (insert w ((D.erase u).erase w0))).card ≤ D.card := by
      have h1 := card_insert_le x (insert w ((D.erase u).erase w0))
      have h2 := card_insert_le w ((D.erase u).erase w0)
      have h3 := card_erase_add_one (mem_erase.2 ⟨huw.ne', hw0D⟩)
      have h4 := card_erase_add_one huD
      omega
    have huD2 := huD
    rw [← hD.2 _ hdom hcard] at huD2
    simp only [mem_insert, mem_erase, ne_eq, not_true_eq_false, false_and, and_false,
      or_false] at huD2
    rcases huD2 with h | h
    · exact hxu h.symm
    · exact hw1.1.ne h
  · -- `A = {u}`: then `w0` is superfluous
    have hAu : ∀ z ∈ A, z = u := fun z hz => card_le_one.1 h1 z hz u huY
    have hdom : IsDom G (D.erase w0) := by
      intro z
      rcases hcov z with hz | hz
      · left
        have h2 : z ≠ w0 := fun h => nPQ z hz (h ▸ hw0Q)
        by_cases hzw0 : G.Adj z w0
        · rw [hAu z ((hYmem _ _).2 ⟨hz, hzw0⟩)]
          exact mem_erase.2 ⟨huw.ne, huD⟩
        · exact mem_erase.2 ⟨h2, hPD z hz hzw0⟩
      · by_cases huz : G.Adj u z
        · exact Or.inr ⟨u, mem_erase.2 ⟨huw.ne, huD⟩, huz⟩
        · left
          have h2 : z ≠ w0 := fun h => huz (h ▸ huw)
          exact mem_erase.2 ⟨h2, hR z hz huz⟩
    have := hD.2 _ hdom (card_le_card (erase_subset _ _))
    rw [← this] at hw0D
    simp at hw0D

/-- Degree-sum form of the upper bound. -/
lemma upper_aux (hPQ : Disjoint P Q) (hcov : ∀ v, v ∈ P ∨ v ∈ Q)
    (hadj : ∀ a b, G.Adj a b → a ∈ P → b ∈ Q) (hadj' : ∀ a b, G.Adj a b → a ∈ Q → b ∈ P)
    (hD : IsUMD G D) :
    4 * ∑ x ∈ P, G.degree x ≤ (Fintype.card V - D.card + 1) ^ 2 := by
  rcases P.eq_empty_or_nonempty with h0 | hne
  · subst h0; simp
  obtain ⟨u0, hu0, hmax0⟩ := exists_max_image P (fun x => G.degree x) hne
  by_cases hall : ∀ x ∈ P, G.degree x = G.degree u0 → x ∈ D
  · by_cases hT : ∀ w ∈ G.neighborFinset u0, T G P Q u0 w ≠ D
    · exact case_one hPQ hcov hadj hD hu0 hmax0 hT
    · push Not at hT
      obtain ⟨w0, hw0, hT⟩ := hT
      exact case_two hPQ hcov hadj hadj' hD hu0 hmax0 hall (by simpa using hw0) hT
  · push Not at hall
    obtain ⟨u, hu, hdeg, huD⟩ := hall
    refine case_one hPQ hcov hadj hD hu (fun x hx => hdeg ▸ hmax0 x hx) fun w _ h => ?_
    exact huD (h ▸ by simp [T])

end upper

/-- **Upper bound.** A bipartite graph on `n` vertices whose unique minimum dominating set has
`γ` elements has at most `(n - γ + 1)² / 4` edges. -/
theorem upper_bound [Fintype V] (G : SimpleGraph V) (hG : G.IsBipartite) (D : Finset V)
    (hD : IsUMD G D) :
    G.edgeSet.ncard ≤ (Fintype.card V - D.card + 1) ^ 2 / 4 := by
  classical
  obtain ⟨c⟩ := hG
  have hbip : G.IsBipartiteWith (↑(univ.filter fun v => c v = 0) : Set V)
      (↑(univ.filter fun v => c v ≠ 0) : Set V) := by
    constructor
    · rw [disjoint_coe]; exact disjoint_filter_filter_not _ _ _
    · intro v w h
      have := c.valid h
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      omega
  have hval : ∀ a b, G.Adj a b → c a ≠ c b := fun a b h => c.valid h
  have h1 := upper_aux (P := univ.filter fun v => c v = 0) (Q := univ.filter fun v => c v ≠ 0)
    (disjoint_filter_filter_not _ _ _) (fun v => by simp [em])
    (fun a b h ha => by
      have := hval a b h
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      omega)
    (fun a b h ha => by
      have := hval a b h
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      omega) hD
  rw [SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hbip] at h1
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  omega

/-- vertices of the extremal graph: `x`, `y j`, `a i`, `z k` -/
inductive W (q s t : ℕ) : Type
  | x : W q s t
  | y : Fin q → W q s t
  | a : Fin s → W q s t
  | z : Fin t → W q s t
  deriving DecidableEq

variable {q s t : ℕ}

/-- `W` as a sum type -/
def wEquiv : W q s t ≃ (Unit ⊕ Fin s) ⊕ (Fin q ⊕ Fin t) where
  toFun
    | .x => .inl (.inl ())
    | .a i => .inl (.inr i)
    | .y j => .inr (.inl j)
    | .z k => .inr (.inr k)
  invFun
    | .inl (.inl ()) => .x
    | .inl (.inr i) => .a i
    | .inr (.inl j) => .y j
    | .inr (.inr k) => .z k
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with (⟨⟩ | _) | (_ | _) <;> rfl

instance : Fintype (W q s t) := Fintype.ofEquiv _ wEquiv.symm

lemma card_W : Fintype.card (W q s t) = q + 1 + s + t := by
  rw [Fintype.card_congr wEquiv]; simp; ring

/-- `x ~ z k` always, `a i ~ y j` iff `i ≡ j (mod q)`, `a i ~ z k` iff `k ≠ 0`. -/
def adjL : W q s t → W q s t → Prop
  | .x, .z _ => True
  | .a i, .y j => i.val % q = j.val
  | .a _, .z k => k.val ≠ 0
  | _, _ => False

/-- the extremal graph -/
def B (q s t : ℕ) : SimpleGraph (W q s t) where
  Adj u v := adjL u v ∨ adjL v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => by cases v <;> simp [adjL] at h⟩

@[simp] lemma adj_xx : ¬ (B q s t).Adj .x .x := by simp [B, adjL]
@[simp] lemma adj_xz (k) : (B q s t).Adj .x (.z k) := by simp [B, adjL]
@[simp] lemma adj_zx (k) : (B q s t).Adj (.z k) .x := by simp [B, adjL]
@[simp] lemma adj_xy (j) : ¬ (B q s t).Adj .x (.y j) := by simp [B, adjL]
@[simp] lemma adj_yx (j) : ¬ (B q s t).Adj (.y j) .x := by simp [B, adjL]
@[simp] lemma adj_xa (i) : ¬ (B q s t).Adj .x (.a i) := by simp [B, adjL]
@[simp] lemma adj_ax (i) : ¬ (B q s t).Adj (.a i) .x := by simp [B, adjL]
@[simp] lemma adj_ay (i j) : (B q s t).Adj (.a i) (.y j) ↔ i.val % q = j.val := by simp [B, adjL]
@[simp] lemma adj_ya (i j) : (B q s t).Adj (.y j) (.a i) ↔ i.val % q = j.val := by simp [B, adjL]
@[simp] lemma adj_az (i k) : (B q s t).Adj (.a i) (.z k) ↔ k.val ≠ 0 := by simp [B, adjL]
@[simp] lemma adj_za (i k) : (B q s t).Adj (.z k) (.a i) ↔ k.val ≠ 0 := by simp [B, adjL]
@[simp] lemma adj_aa (i j) : ¬ (B q s t).Adj (.a i) (.a j) := by simp [B, adjL]
@[simp] lemma adj_zz (i j) : ¬ (B q s t).Adj (.z i) (.z j) := by simp [B, adjL]
@[simp] lemma adj_yy (i j) : ¬ (B q s t).Adj (.y i) (.y j) := by simp [B, adjL]
@[simp] lemma adj_yz (i j) : ¬ (B q s t).Adj (.y i) (.z j) := by simp [B, adjL]
@[simp] lemma adj_zy (i j) : ¬ (B q s t).Adj (.z i) (.y j) := by simp [B, adjL]

/-- the two sides -/
def L (q s t : ℕ) : Finset (W q s t) := insert .x (univ.image .a)
def M (q s t : ℕ) : Finset (W q s t) := univ.image .y ∪ univ.image .z

lemma bip : (B q s t).IsBipartiteWith (↑(L q s t) : Set (W q s t)) (↑(M q s t) : Set (W q s t)) := by
  constructor
  · rw [disjoint_coe, disjoint_left]
    intro v h h'
    cases v <;> simp [L, M] at h h'
  · intro v w h
    cases v <;> cases w <;> simp [L, M] at h ⊢

/-- the dominating set `{x, y_0, …, y_{q-1}}` -/
def D0 (q s t : ℕ) : Finset (W q s t) := insert .x (univ.image .y)

lemma card_D0 : (D0 q s t).card = q + 1 := by
  rw [D0, card_insert_of_notMem (by simp), card_image_of_injective _ (fun a b h => by injection h)]
  simp

lemma dom_D0 (hq : 1 ≤ q) : IsDom (B q s t) (D0 q s t) := by
  intro v
  cases v with
  | x => left; simp [D0]
  | y j => left; simp [D0]
  | a i => exact Or.inr ⟨.y ⟨i.val % q, Nat.mod_lt _ hq⟩, by simp [D0], by simp⟩
  | z k => exact Or.inr ⟨.x, by simp [D0], by simp⟩

/-- the closed neighbourhood of `D0` containing a vertex -/
def cls (hq : 1 ≤ q) : W q s t → Option (Fin q)
  | .x => none
  | .z _ => none
  | .y j => some j
  | .a i => some ⟨i.val % q, Nat.mod_lt _ hq⟩

lemma uniq_D0 (hq : 1 ≤ q) (hs : 2 * q ≤ s) (ht : 2 ≤ t) (S : Finset (W q s t))
    (hS : IsDom (B q s t) S) (hc : S.card ≤ (D0 q s t).card) : S = D0 q s t := by
  rw [card_D0] at hc
  have hsurj : S.image (cls hq) = univ := by
    rw [eq_univ_iff_forall]
    intro o
    rw [mem_image]
    cases o with
    | none =>
      rcases hS .x with h | ⟨u, hu, h⟩
      · exact ⟨_, h, rfl⟩
      · refine ⟨u, hu, ?_⟩
        cases u <;> simp [cls] at h ⊢
    | some j =>
      rcases hS (.y j) with h | ⟨u, hu, h⟩
      · exact ⟨_, h, rfl⟩
      · refine ⟨u, hu, ?_⟩
        cases u <;> simp [cls] at h ⊢
        exact Fin.ext h
  have hinj : Set.InjOn (cls hq) (S : Set (W q s t)) := by
    rw [← card_image_iff, hsurj]
    have := card_image_le (s := S) (f := cls hq)
    rw [hsurj] at this
    simp at this ⊢
    omega
  have hinj' : ∀ u ∈ S, ∀ v ∈ S, cls hq u = cls hq v → u = v := fun u hu v hv h => hinj hu hv h
  -- if only the leaf `z 0` could represent the class of `x`, all `y j` are in `S`
  have hy : (∀ k : Fin t, k.val ≠ 0 → W.z k ∉ S) → ∀ j, W.y j ∈ S := by
    intro hz j
    by_contra hj
    have h1 : ∀ i : Fin s, i.val % q = j.val → W.a i ∈ S := by
      intro i hi
      rcases hS (.a i) with h | ⟨u, hu, h⟩
      · exact h
      · cases u with
        | x => simp at h
        | a i' => simp at h
        | y j' =>
          simp only [adj_ya] at h
          exact absurd ((Fin.ext (h.symm.trans hi) : j' = j) ▸ hu) hj
        | z k => exact absurd hu (hz k (by simpa using h))
    have hjq := j.isLt
    have e1 := h1 ⟨j.val, by omega⟩ (Nat.mod_eq_of_lt hjq)
    have e2 := h1 ⟨j.val + q, by omega⟩ (by simp [Nat.mod_eq_of_lt hjq])
    have := hinj' _ e1 _ e2 (by simp [cls])
    injection this with h
    have := congrArg Fin.val h
    simp at this
    omega
  have hx : W.x ∈ S := by
    by_contra hx
    have h0 : (W.z ⟨0, by omega⟩ : W q s t) ∈ S := by
      rcases hS (.z ⟨0, by omega⟩) with h | ⟨u, hu, h⟩
      · exact h
      · cases u <;> simp at h
        exact absurd hu hx
    have hz : ∀ k : Fin t, k.val ≠ 0 → W.z k ∉ S := by
      intro k hk h
      have := hinj' _ h _ h0 rfl
      injection this with h'
      exact hk (congrArg Fin.val h')
    have hyS := hy hz
    rcases hS (.z ⟨1, by omega⟩) with h | ⟨u, hu, h⟩
    · exact hz _ (by simp) h
    · cases u with
      | x => exact hx hu
      | y j => simp at h
      | z k => simp at h
      | a i =>
        have := hinj' _ hu _ (hyS ⟨i.val % q, Nat.mod_lt _ hq⟩) rfl
        cases this
  have hyS := hy fun k _ h => by
    have := hinj' _ h _ hx rfl
    cases this
  symm
  refine eq_of_subset_of_card_le ?_ (by rw [card_D0]; exact hc)
  intro v hv
  cases v with
  | x => exact hx
  | y j => exact hyS j
  | a i => simp [D0] at hv
  | z k => simp [D0] at hv

lemma edges (hq : 1 ≤ q) (ht : 1 ≤ t) : (B q s t).edgeSet.ncard = (s + 1) * t := by
  classical
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    ← SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges bip]
  have h : ∀ v ∈ L q s t, (B q s t).degree v = t := by
    intro v hv
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    cases v with
    | x =>
      have : (B q s t).neighborFinset .x = univ.image .z := by
        ext w; cases w <;> simp
      rw [this, card_image_of_injective _ (fun a b h => by injection h)]; simp
    | a i =>
      have : (B q s t).neighborFinset (.a i)
          = insert (.y ⟨i.val % q, Nat.mod_lt _ hq⟩) ((univ.erase ⟨0, ht⟩).image .z) := by
        ext w; cases w <;> simp [Fin.ext_iff, eq_comm]
        exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨a, h, e⟩ => e ▸ h⟩
      rw [this, card_insert_of_notMem (by simp),
        card_image_of_injective _ (fun a b h => by injection h), card_erase_of_mem (mem_univ _)]
      simp; omega
    | y j => simp [L] at hv
    | z k => simp [L] at hv
  rw [sum_congr rfl h, sum_const, smul_eq_mul, L, card_insert_of_notMem (by simp),
    card_image_of_injective _ (fun a b h => by injection h)]
  simp

lemma no_iso (hq : 1 ≤ q) (hs : 2 * q ≤ s) (ht : 2 ≤ t) (v : W q s t) :
    ∃ w, (B q s t).Adj v w := by
  cases v with
  | x => exact ⟨.z ⟨0, by omega⟩, by simp⟩
  | y j => exact ⟨.a ⟨j.val, by have := j.isLt; omega⟩, by simp [Nat.mod_eq_of_lt j.isLt]⟩
  | a i => exact ⟨.z ⟨1, by omega⟩, by simp⟩
  | z k => exact ⟨.x, by simp⟩


/-! ### The conjectured bound of Koch and Narayan -/

/-- Conjecture 1 of arXiv:2511.01719v1, with the number `Φ` of summands left as an argument;
here `(g+1)/2 = ⌈g/2⌉`, `g/2 = ⌊g/2⌋` and `(i+1)/2 = ⌈i/2⌉`. -/
def knSum (n g Φ : ℕ) : ℕ :=
  2 * g + 2 * ((g + 1) / 2) * (g / 2)
    + min (n - 3 * g) (2 * ((g + 1) / 2) - g / 2 + 1) * (2 * ((g + 1) / 2) + 1)
    + ∑ i ∈ Icc 1 Φ, ((2 * ((g + 1) / 2) + 1) + (i + 1) / 2)

/-- the bound as printed: `Φ = max(0, n - 3g - 2⌈g/2⌉ - ⌊g/2⌋ + 1)` -/
def knPrinted (n g : ℕ) : ℕ := knSum n g (n + 1 - (3 * g + 2 * ((g + 1) / 2) + g / 2))

/-- the bound as used in the proof of tightness: `Φ = max(0, n - (3g + 2⌈g/2⌉ - ⌊g/2⌋ + 1))` -/
def kn (n g : ℕ) : ℕ := knSum n g (n - (3 * g + (2 * ((g + 1) / 2) - g / 2 + 1)))

lemma knPrinted_le (n g : ℕ) (hg : 2 ≤ g) : knPrinted n g ≤ kn n g := by
  unfold knPrinted kn knSum
  refine Nat.add_le_add_left (sum_le_sum_of_subset ?_) _
  exact Icc_subset_Icc_right (by omega)

lemma sum_half (k : ℕ) : (∑ i ∈ Icc 1 (2 * k), (i + 1) / 2 = k * (k + 1)) ∧
    (∑ i ∈ Icc 1 (2 * k + 1), (i + 1) / 2 = (k + 1) * (k + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : ∑ i ∈ Icc 1 (2 * (k + 1)), (i + 1) / 2 = (k + 1) * (k + 1 + 1) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, sum_Icc_succ_top (by omega), ih.2,
        show (2 * k + 1 + 1 + 1) / 2 = k + 1 by omega]
      ring
    refine ⟨h1, ?_⟩
    rw [sum_Icc_succ_top (by omega), h1, show (2 * (k + 1) + 1 + 1) / 2 = k + 2 by omega]
    ring

lemma sq_div (m : ℕ) : m ^ 2 / 4 = ((m + 1) / 2) * (m / 2) := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [show (2 * k + 1) / 2 = k by omega, show 2 * k / 2 = k by omega]
    rw [show (2 * k) ^ 2 = 4 * (k * k) by ring]; omega
  · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega]
    rw [show (2 * k + 1) ^ 2 = 4 * ((k + 1) * k) + 1 by ring]; omega

lemma sum_half' (Φ : ℕ) : ∑ i ∈ Icc 1 Φ, (i + 1) / 2 = (Φ + 1) ^ 2 / 4 := by
  rw [sq_div]
  rcases Nat.even_or_odd' Φ with ⟨k, rfl | rfl⟩
  · rw [(sum_half k).1, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
      show (2 * k + 1) / 2 = k by omega, mul_comm]
  · rw [(sum_half k).2, show (2 * k + 1 + 1 + 1) / 2 = k + 1 by omega,
      show (2 * k + 1 + 1) / 2 = k + 1 by omega]

lemma knSum_eq (n g Φ : ℕ) : knSum n g Φ =
    2 * g + 2 * ((g + 1) / 2) * (g / 2)
    + min (n - 3 * g) (2 * ((g + 1) / 2) - g / 2 + 1) * (2 * ((g + 1) / 2) + 1)
    + (Φ * (2 * ((g + 1) / 2) + 1) + (Φ + 1) ^ 2 / 4) := by
  rw [knSum, sum_add_distrib, sum_half']; simp

/-- For `g ≥ 4` the conjectured bound is below `⌊(n-g+1)²/4⌋` whenever `n ≥ 5g - 4`. -/
lemma kn_lt {n g : ℕ} (hg : 4 ≤ g) (hn : 5 * g ≤ n + 4) : kn n g < (n - g + 1) ^ 2 / 4 := by
  unfold kn
  rw [knSum_eq]
  rcases Nat.even_or_odd' g with ⟨f, rfl | rfl⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ f by omega)
    obtain ⟨Φ, rfl⟩ := Nat.exists_eq_add_of_le
      (show 3 * (2 * (2 + j)) + (2 + j + 1) ≤ n by omega)
    rw [show (2 * (2 + j) + 1) / 2 = 2 + j by omega, show 2 * (2 + j) / 2 = 2 + j by omega,
      show 2 * (2 + j) - (2 + j) + 1 = j + 3 by omega,
      show 3 * (2 * (2 + j)) + (2 + j + 1) + Φ - (3 * (2 * (2 + j)) + (j + 3)) = Φ by omega,
      min_eq_right (by omega),
      show 3 * (2 * (2 + j)) + (2 + j + 1) + Φ - 2 * (2 + j) + 1 = 5 * j + 12 + Φ by omega]
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by norm_num)]
    have := Nat.div_mul_le_self ((Φ + 1) ^ 2) 4
    nlinarith [Nat.zero_le (j * Φ), Nat.zero_le (j * j), Nat.zero_le j, Nat.zero_le Φ]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ f by omega)
    obtain ⟨Φ, rfl⟩ := Nat.exists_eq_add_of_le
      (show 3 * (2 * (2 + j) + 1) + (j + 5) ≤ n by omega)
    rw [show (2 * (2 + j) + 1 + 1) / 2 = 3 + j by omega,
      show (2 * (2 + j) + 1) / 2 = 2 + j by omega,
      show 2 * (3 + j) - (2 + j) + 1 = j + 5 by omega,
      show 3 * (2 * (2 + j) + 1) + (j + 5) + Φ - (3 * (2 * (2 + j) + 1) + (j + 5)) = Φ by omega,
      min_eq_right (by omega),
      show 3 * (2 * (2 + j) + 1) + (j + 5) + Φ - (2 * (2 + j) + 1) + 1 = 5 * j + 16 + Φ by omega]
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by norm_num)]
    have := Nat.div_mul_le_self ((Φ + 1) ^ 2) 4
    nlinarith [Nat.zero_le (j * Φ), Nat.zero_le (j * j), Nat.zero_le j, Nat.zero_le Φ]

/-- For `g = 3` and `n ≥ 11` the conjectured bound equals `⌊(n-2)²/4⌋`. -/
lemma kn_three {n : ℕ} (hn : 11 ≤ n) : kn n 3 = (n - 3 + 1) ^ 2 / 4 := by
  unfold kn
  rw [knSum_eq]
  norm_num
  rcases Nat.lt_or_ge n 13 with h | h
  · obtain rfl | rfl : n = 11 ∨ n = 12 := by omega
    · rfl
    · rfl
  · obtain ⟨Φ, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [min_eq_right (by omega), show 13 + Φ - 13 = Φ by omega,
      show 13 + Φ - 3 + 1 = 11 + Φ by omega]
    have : (11 + Φ) ^ 2 = (Φ + 1) ^ 2 + 4 * (5 * Φ + 30) := by ring
    rw [this, Nat.add_mul_div_left _ _ (by norm_num)]
    ring

/-! ### Main results -/

/-- `e` is the number of edges of some bipartite graph on `n` vertices, without isolated
vertices, that has a unique minimum dominating set, of size `g`. -/
def Attains (n g e : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (D : Finset V),
    Fintype.card V = n ∧ G.IsBipartite ∧ (∀ v, ∃ w, G.Adj v w) ∧
    IsUMD G D ∧ D.card = g ∧ G.edgeSet.ncard = e

theorem family (q s t : ℕ) (hq : 1 ≤ q) (hs : 2 * q ≤ s) (ht : 2 ≤ t) :
    Attains (q + 1 + s + t) (q + 1) ((s + 1) * t) :=
  ⟨W q s t, inferInstance, B q s t, D0 q s t, card_W, bip.isBipartite,
    no_iso hq hs ht, ⟨dom_D0 hq, uniq_D0 hq hs ht⟩, card_D0, edges hq (by omega)⟩

/-- **Exact maximum** for `g ≥ 2`, `n ≥ 5g - 4`. -/
theorem max_edges (n g : ℕ) (hg : 2 ≤ g) (hn : 5 * g ≤ n + 4) :
    IsGreatest {e | Attains n g e} ((n - g + 1) ^ 2 / 4) := by
  constructor
  · have h := family (g - 1) ((n - g + 1 + 1) / 2 - 1) ((n - g + 1) / 2) (by omega) (by omega)
      (by omega)
    rw [show (n - g + 1 + 1) / 2 - 1 + 1 = (n - g + 1 + 1) / 2 by omega, ← sq_div,
      show g - 1 + 1 = g by omega,
      show g + ((n - g + 1 + 1) / 2 - 1) + (n - g + 1) / 2 = n by omega] at h
    exact h
  · rintro e ⟨V, _, G, D, rfl, hG, -, hD, rfl, rfl⟩
    exact upper_bound G hG D hD

/-- The conjectured inequality for one value `g` of the domination number: for all `n ≥ 3g`,
every bipartite graph without isolated vertices on `n` vertices with a unique minimum dominating
set of size `g` has at most `bound n g` edges. -/
def Conjecture (bound : ℕ → ℕ → ℕ) (g : ℕ) : Prop :=
  ∀ n, 3 * g ≤ n → ∀ e, Attains n g e → e ≤ bound n g

/-- **The conjecture fails for every `g ≥ 4`**, for all `n ≥ 5g - 4`. -/
theorem conjecture_false (n g : ℕ) (hg : 4 ≤ g) (hn : 5 * g ≤ n + 4) :
    ∃ e, Attains n g e ∧ kn n g < e ∧ knPrinted n g < e :=
  ⟨_, (max_edges n g (by omega) hn).1, kn_lt hg hn,
    (knPrinted_le n g (by omega)).trans_lt (kn_lt hg hn)⟩

/-- The conjecture, for a single `g ≥ 4`, is false under both readings of `Φ`. -/
theorem conjecture_fails (g : ℕ) (hg : 4 ≤ g) :
    ¬ Conjecture kn g ∧ ¬ Conjecture knPrinted g := by
  obtain ⟨e, he, h1, h2⟩ := conjecture_false (5 * g) g hg (by omega)
  exact ⟨fun h => absurd (h _ (by omega) e he) (not_le.2 h1),
    fun h => absurd (h _ (by omega) e he) (not_le.2 h2)⟩

/-- For `g = 2` the conjecture is true, for all `n ≥ 6`. This case is a theorem of the source;
it is proved again here and serves as a check of the definitions. -/
theorem conjecture_two : Conjecture kn 2 ∧ Conjecture knPrinted 2 := by
  have key : ∀ n, 6 ≤ n → kn n 2 = (n - 2 + 1) ^ 2 / 4 ∧ knPrinted n 2 = kn n 2 := by
    intro n hn
    have h0 : knPrinted n 2 = kn n 2 := by
      unfold knPrinted kn
      congr 1
    refine ⟨?_, h0⟩
    unfold kn
    rw [knSum_eq]
    norm_num
    rcases Nat.lt_or_ge n 8 with h | h
    · obtain rfl | rfl : n = 6 ∨ n = 7 := by omega
      · rfl
      · rfl
    · obtain ⟨Φ, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [min_eq_right (by omega), show 8 + Φ - 8 = Φ by omega,
        show 8 + Φ - 2 + 1 = 7 + Φ by omega]
      have : (7 + Φ) ^ 2 = (Φ + 1) ^ 2 + 4 * (3 * Φ + 12) := by ring
      rw [this, Nat.add_mul_div_left _ _ (by norm_num)]
      ring
  constructor
  · intro n hn e he
    rw [(key n (by omega)).1]
    exact (max_edges n 2 le_rfl (by omega)).2 he
  · intro n hn e he
    rw [(key n (by omega)).2, (key n (by omega)).1]
    exact (max_edges n 2 le_rfl (by omega)).2 he

/-- **The conjecture holds for `g = 3`** and `n ≥ 11`, with equality attained. -/
theorem conjecture_three (n : ℕ) (hn : 11 ≤ n) : IsGreatest {e | Attains n 3 e} (kn n 3) := by
  rw [kn_three hn]; exact max_edges n 3 (by norm_num) (by omega)

/-- A 14-vertex counterexample: 28 edges, conjectured maximum 26. -/
theorem counterexample_14 : Attains 14 4 28 ∧ kn 14 4 = 26 ∧ knPrinted 14 4 = 26 :=
  ⟨family 3 6 4 (by norm_num) (by norm_num) (by norm_num), by decide, by decide⟩

end OAMD.UniqueDom
