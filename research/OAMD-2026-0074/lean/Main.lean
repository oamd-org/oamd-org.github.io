import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open Finset

/-!
# The all-random tree search game: no tree is worse for the first player than the star

The game (Boppana and Lewis): a target vertex of a finite tree is hidden. Two players take turns to guess a vertex. A correct guess
wins. After a wrong guess `v` the players learn which component of the tree without `v` contains the target, and the game goes on
there. Here both players guess uniformly at random in the current subtree.

* `firstWin G t S`: probability that the player to move wins, for the target `t` and the current vertex set `S`.
* `Sys`: the facts about subtrees and their sides that the induction uses; `treeSys` proves them for trees.
* `Sys.stepO`, `Sys.stepQ`, `Sys.stepQ'`: the three induction steps.
* `odd_lower`: the bound `1/2 + 1/(2n²)` for trees with an odd number `n` of vertices and a random target.
* `star_value`, `star_le_tree`: the value of the star, and the comparison with every tree of the same order.
-/

namespace OAMD.TreeSearch

section Graph

variable {V : Type*} [DecidableEq V]

/-- `Reach G S t v`: there is a walk from `t` to `v` in `G` all of whose vertices after `t` lie in `S` -/
def Reach (G : SimpleGraph V) (S : Finset V) (t v : V) : Prop :=
  Relation.ReflTransGen (fun a b => G.Adj a b ∧ b ∈ S) t v

open Classical in
/-- the vertices of `S` that are joined to `t` inside `S` -/
noncomputable def comp (G : SimpleGraph V) (S : Finset V) (t : V) : Finset V := S.filter fun v => Reach G S t v

omit [DecidableEq V] in
lemma comp_subset (G : SimpleGraph V) (S : Finset V) (t : V) : comp G S t ⊆ S := by
  classical exact filter_subset _ _

/-- Probability that the first player wins the all-random game with target `t` when the current tree has vertex set `S`.
The guess `v` is uniform in `S`. The guess `v = t` wins. After any other guess the game goes on with the component of `t` in
`S` without `v`, and the other player moves. -/
noncomputable def firstWin (G : SimpleGraph V) (t : V) (S : Finset V) : ℚ :=
  (1 + ∑ v ∈ (S.erase t).attach, (1 - firstWin G t (comp G (S.erase v.1) t))) / S.card
termination_by S.card
decreasing_by
  have h := (mem_erase.mp v.2).2
  exact lt_of_le_of_lt (card_le_card (comp_subset _ _ _)) (card_erase_lt_of_mem h)

lemma firstWin_eq (G : SimpleGraph V) (t : V) (S : Finset V) : firstWin G t S =
    (1 + ∑ v ∈ S.erase t, (1 - firstWin G t (comp G (S.erase v) t))) / S.card := by
  rw [firstWin, sum_attach (S.erase t) fun v => (1 - firstWin G t (comp G (S.erase v) t))]

omit [DecidableEq V] in
lemma Reach.mono {G : SimpleGraph V} {S S' : Finset V} (h : S ⊆ S') {t v : V} (r : Reach G S t v) : Reach G S' t v := by
  have r' : Relation.ReflTransGen (fun a b => G.Adj a b ∧ b ∈ S) t v := r
  clear r
  induction r' with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ x ih => exact Relation.ReflTransGen.tail ih ⟨x.1, h x.2⟩

omit [DecidableEq V] in
lemma mem_comp {G : SimpleGraph V} {S : Finset V} {t v : V} : v ∈ comp G S t ↔ v ∈ S ∧ Reach G S t v := by
  classical exact mem_filter

omit [DecidableEq V] in
lemma comp_eq {G : SimpleGraph V} {S C : Finset V} {t : V} (ht : t ∈ C) (h1 : C ⊆ S) (h2 : ∀ v ∈ C, Reach G S t v)
    (h3 : ∀ c ∈ C, ∀ b ∈ S, G.Adj c b → b ∈ C) : comp G S t = C := by
  ext v
  rw [mem_comp]
  refine ⟨fun h => ?_, fun h => ⟨h1 h, h2 v h⟩⟩
  have r : Relation.ReflTransGen (fun a b => G.Adj a b ∧ b ∈ S) t v := h.2
  clear h
  induction r with
  | refl => exact ht
  | tail _ h ih => exact h3 _ ih _ h.2 h.1

omit [DecidableEq V] in
lemma Reach.reachable {G H : SimpleGraph V} {S : Finset V} {a b : V} (r : Reach G S a b)
    (h : ∀ x y, G.Adj x y → (x = a ∨ x ∈ S) → y ∈ S → H.Adj x y) : H.Reachable a b := by
  have r' : Relation.ReflTransGen (fun a b => G.Adj a b ∧ b ∈ S) a b := r
  have : H.Reachable a b ∧ (b = a ∨ b ∈ S) := by
    clear r
    induction r' with
    | refl => exact ⟨SimpleGraph.Reachable.refl _, Or.inl rfl⟩
    | tail _ hs ih => exact ⟨ih.1.trans (h _ _ hs.1 ih.2 hs.2).reachable, Or.inr hs.2⟩
  exact this.1

end Graph

/-- What the induction needs to know about the subtrees `A` of a tree, their sides `sd A` (the two components of `A - e` for
the edges `e` of `A`), and the sum `S A` over the targets. -/
structure Sys (V : Type*) [DecidableEq V] where
  T : Finset V → Prop
  sd : Finset V → Finset (Finset V)
  S : Finset V → ℚ
  ne : ∀ {A}, T A → A.Nonempty
  sub : ∀ {A P}, T A → P ∈ sd A → P ⊂ A
  pne : ∀ {A P}, T A → P ∈ sd A → P.Nonempty
  compl : ∀ {A P}, T A → P ∈ sd A → A \ P ∈ sd A
  lam : ∀ {A P Q}, T A → P ∈ sd A → Q ∈ sd A → P ⊆ Q ∨ Q ⊆ P ∨ Disjoint P Q ∨ A \ P ⊆ Q
  cnt : ∀ {A P}, T A → P ∈ sd A → ((sd A).filter (· ⊂ P)).card + 1 = P.card
  tot : ∀ {A}, T A → (sd A).card + 2 = 2 * A.card
  del : ∀ {A P}, T A → P ∈ sd A → T (A \ P)
  tr : ∀ {A M R}, T A → T M → M ⊆ A → R ∈ sd A → (R ∩ M).Nonempty → ¬ M ⊆ R → R ∩ M ∈ sd M
  S1 : ∀ {A}, T A → A.card = 1 → S A = 1
  S2 : ∀ {A}, T A → (A.card:ℚ) * (A.card - 1) * S A =
    ∑ P ∈ sd A, ∑ Q ∈ (sd A).filter (· ⊂ A \ P), S ((A \ P) \ Q)

namespace Sys

variable {V : Type*} [DecidableEq V] (s : Sys V) {A M P Q R X Z : Finset V}

/-- even order, and every edge splits the tree into two odd parts -/
def Low (M : Finset V) : Prop := Even M.card ∧ ∀ R ∈ s.sd M, ¬ Even R.card

def B (x y : ℚ) : ℚ := (x-1)*(y-1)/(x*y*(x+y-1))

/-- the three statements of the induction, for trees with fewer than `n` vertices -/
def Below (n : ℕ) : Prop := ∀ M, s.T M → M.card < n →
  (Odd M.card → 1 ≤ (M.card:ℚ) * s.S M) ∧
  (Even M.card → (∃ R ∈ s.sd M, Even R.card) → 1 ≤ ((M.card:ℚ)-1) * s.S M) ∧
  (s.Low M → ∀ X ∈ s.sd M, B X.card (M.card - X.card) ≤ s.S M)

variable {s}

lemma sideIn (hA : s.T A) (hM : s.T M) (h : M ⊆ A) (hQ : Q ∈ s.sd A) (hQM : Q ⊂ M) : Q ∈ s.sd M := by
  have h2 := s.tr hA hM h hQ
  rw [inter_eq_left.mpr hQM.1] at h2
  exact h2 (s.pne hA hQ) hQM.2

lemma T_mid (hA : s.T A) (hP : P ∈ s.sd A) (hQ : Q ∈ s.sd A) (h : Q ⊂ A \ P) : s.T ((A \ P) \ Q) :=
  s.del (s.del hA hP) (sideIn hA (s.del hA hP) sdiff_subset hQ h)

lemma T_side (hA : s.T A) (hP : P ∈ s.sd A) : s.T P := by
  have := s.del hA (s.compl hA hP)
  rwa [Finset.sdiff_sdiff_eq_self (s.sub hA hP).1] at this

lemma T_diff (hA : s.T A) (hP : P ∈ s.sd A) (hQ : Q ∈ s.sd A) (h : P ⊂ Q) : s.T (Q \ P) :=
  s.del (T_side hA hQ) (sideIn hA (T_side hA hQ) (s.sub hA hQ).1 hP h)

lemma nonneg_aux : ∀ n, ∀ A, s.T A → A.card ≤ n → 0 ≤ s.S A := by
  intro n
  induction n with
  | zero => intro A hA h; exact absurd (card_pos.mpr (s.ne hA)) (by omega)
  | succ n ih =>
    intro A hA h
    have h0 := card_pos.mpr (s.ne hA)
    rcases Nat.lt_or_ge A.card 2 with h1 | h2
    · rw [s.S1 hA (by omega)]; norm_num
    · have e := s.S2 hA
      have h3 : 0 ≤ ∑ P ∈ s.sd A, ∑ Q ∈ (s.sd A).filter (· ⊂ A \ P), s.S ((A \ P) \ Q) := by
        refine sum_nonneg fun P hP => sum_nonneg fun Q hQ => ?_
        obtain ⟨hQ1, hQ2⟩ := mem_filter.mp hQ
        refine ih _ (T_mid hA hP hQ1 hQ2) ?_
        have c1 := card_sdiff_add_card_eq_card (s.sub hA hP).1
        have c2 := card_sdiff_add_card_eq_card hQ2.1
        have c3 := card_pos.mpr (s.pne hA hP)
        omega
      rw [← e] at h3
      have h4 : (2:ℚ) ≤ A.card := by exact_mod_cast h2
      have h5 : (0:ℚ) < A.card * (A.card - 1) := by nlinarith
      exact nonneg_of_mul_nonneg_right h3 h5

lemma nonneg (hA : s.T A) : 0 ≤ s.S A := nonneg_aux _ A hA le_rfl

lemma good {n : ℕ} (IH : s.Below n) (hM : s.T M) (hc : M.card < n) (hl : ¬ s.Low M) {k : ℚ} (hk : 0 < k)
    (h1 : Odd M.card → (M.card:ℚ) ≤ k) (h2 : Even M.card → (M.card:ℚ) ≤ k + 1) : 1/k ≤ s.S M := by
  have h0 := nonneg hM
  obtain ⟨i1, i2, _⟩ := IH M hM hc
  rw [div_le_iff₀ hk]
  rcases Nat.even_or_odd M.card with h | h
  · have : ∃ R ∈ s.sd M, Even R.card := by
      by_contra hcon
      push Not at hcon
      exact hl ⟨h, fun R hR => by simpa using hcon R hR⟩
    have := i2 h this
    nlinarith [h2 h]
  · nlinarith [i1 h, h1 h]

lemma cardle (hA : s.T A) (hP : P ∈ s.sd A) : ((s.sd A).filter (· ⊆ P)).card = P.card := by
  rw [← s.cnt hA hP]
  have : (s.sd A).filter (· ⊆ P) = insert P ((s.sd A).filter (· ⊂ P)) := by
    ext Q
    simp only [mem_filter, mem_insert, ssubset_iff_subset_ne]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : Q = P
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2, h⟩
    · rintro (rfl | h)
      · exact ⟨hP, Subset.rfl⟩
      · exact ⟨h.1, h.2.1⟩
  rw [this, card_insert_of_notMem]
  simp

/-- disjoint sides inside a side leave at least one vertex -/
lemma famcard (hA : s.T A) (hZ : Z ∈ s.sd A) (W : Finset (Finset V)) (hW : ∀ q ∈ W, q ∈ s.sd A ∧ q ⊂ Z)
    (hd : ∀ q ∈ W, ∀ q' ∈ W, q ≠ q' → Disjoint q q') : ∑ q ∈ W, q.card + 1 ≤ Z.card := by
  have h1 : (W.biUnion fun q => (s.sd A).filter (· ⊆ q)).card = ∑ q ∈ W, q.card := by
    rw [card_biUnion]
    · exact sum_congr rfl fun q hq => cardle hA (hW q hq).1
    · intro q hq q' hq' hne
      rw [Function.onFun, disjoint_left]
      intro r hr hr'
      obtain ⟨r1, r2⟩ := mem_filter.mp hr
      obtain ⟨v, hv⟩ := s.pne hA r1
      exact disjoint_left.mp (hd q hq q' hq' hne) (r2 hv) ((mem_filter.mp hr').2 hv)
  have h2 : (W.biUnion fun q => (s.sd A).filter (· ⊆ q)) ⊆ (s.sd A).filter (· ⊂ Z) := by
    intro r hr
    obtain ⟨q, hq, h⟩ := mem_biUnion.mp hr
    obtain ⟨r1, r2⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨r1, lt_of_le_of_lt r2 (hW q hq).2⟩
  have h3 := card_le_card h2
  have h4 := s.cnt hA hZ
  omega

lemma cardmid (hP : P ⊂ A) (hQ : Q ⊂ A \ P) : ((A \ P) \ Q).card + P.card + Q.card = A.card := by
  have c1 := card_sdiff_add_card_eq_card hP.1
  have c2 := card_sdiff_add_card_eq_card hQ.1
  omega

/-- at most one side in the rest of `P` leaves a middle without even edges -/
lemma uniqLow (hA : s.T A) (hP : P ∈ s.sd A) (he : Even (A \ P).card) {Q₁ Q₂ : Finset V} (h1 : Q₁ ∈ s.sd A) (h2 : Q₂ ∈ s.sd A)
    (l1 : Q₁ ⊂ A \ P) (l2 : Q₂ ⊂ A \ P) (w1 : s.Low ((A \ P) \ Q₁)) (w2 : s.Low ((A \ P) \ Q₂)) : Q₁ = Q₂ := by
  have aux : ∀ {Q₁ Q₂ : Finset V}, Q₁ ∈ s.sd A → Q₂ ∈ s.sd A → Q₁ ⊂ A \ P → Q₂ ⊂ A \ P → s.Low ((A \ P) \ Q₁) →
      s.Low ((A \ P) \ Q₂) → Q₁ ⊆ Q₂ → Q₁ = Q₂ := by
    intro Q₁ Q₂ h1 h2 l1 l2 w1 w2 hsub
    by_contra hne
    have hss : Q₁ ⊂ Q₂ := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    have ht := s.tr hA (T_mid hA hP h1 l1) (sdiff_subset.trans sdiff_subset) h2
    have e : Q₂ ∩ ((A \ P) \ Q₁) = Q₂ \ Q₁ := by
      ext v; simp only [mem_inter, mem_sdiff]
      constructor
      · rintro ⟨a, b⟩; exact ⟨a, b.2⟩
      · rintro ⟨a, b⟩; exact ⟨a, mem_sdiff.mp (l2.1 a), b⟩
    rw [e] at ht
    refine w1.2 _ (ht ?_ ?_) ?_
    · obtain ⟨v, hv, hv'⟩ := exists_of_ssubset hss
      exact ⟨v, mem_sdiff.mpr ⟨hv, hv'⟩⟩
    · intro h
      refine l2.2 fun v hv => ?_
      by_cases hv1 : v ∈ Q₁
      · exact hsub hv1
      · exact h (mem_sdiff.mpr ⟨hv, hv1⟩)
    · have c1 := cardmid (s.sub hA hP) l1
      have c2 := cardmid (s.sub hA hP) l2
      have c3 := card_sdiff_add_card_eq_card hsub
      have p1 := w1.1
      have p2 := w2.1
      rw [Nat.even_iff] at p1 p2 ⊢
      omega
  rcases s.lam hA h1 h2 with h | h | h | h
  · exact aux h1 h2 l1 l2 w1 w2 h
  · exact (aux h2 h1 l2 l1 w2 w1 h).symm
  · exfalso
    have hne : Q₁ ≠ Q₂ := by
      rintro rfl
      obtain ⟨v, hv⟩ := s.pne hA h1
      exact disjoint_left.mp h hv hv
    have hf := famcard hA (s.compl hA hP) {Q₁, Q₂} (by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact ⟨h1, l1⟩
      · rw [mem_singleton.mp hq]; exact ⟨h2, l2⟩) (by
      intro q hq q' hq' hn
      simp only [mem_insert, mem_singleton] at hq hq'
      rcases hq with rfl | rfl <;> rcases hq' with rfl | rfl
      · exact absurd rfl hn
      · exact h
      · exact h.symm
      · exact absurd rfl hn)
    rw [sum_pair hne] at hf
    have ht := s.tr hA (T_mid hA hP h1 l1) (sdiff_subset.trans sdiff_subset) h2
    have e : Q₂ ∩ ((A \ P) \ Q₁) = Q₂ := by
      refine inter_eq_left.mpr fun v hv => mem_sdiff.mpr ⟨l2.1 hv, fun hv' => disjoint_left.mp h hv' hv⟩
    rw [e] at ht
    refine w1.2 _ (ht (s.pne hA h2) ?_) ?_
    · intro hs
      have := card_le_card hs
      have := card_sdiff_add_card_eq_card l1.1
      omega
    · have c2 := card_sdiff_add_card_eq_card l2.1
      have p2 := w2.1
      rw [Nat.even_iff] at p2 he ⊢
      omega
  · obtain ⟨v, hv⟩ := s.pne hA hP
    have : v ∈ Q₂ := h (mem_sdiff.mpr ⟨(s.sub hA hP).1 hv, fun hv' => (mem_sdiff.mp (l1.1 hv')).2 hv⟩)
    exact absurd hv (mem_sdiff.mp (l2.1 this)).2

lemma sum_compl (hA : s.T A) (g : Finset V → ℚ) : ∑ P ∈ s.sd A, g (A \ P) = ∑ P ∈ s.sd A, g P := by
  refine sum_nbij' (A \ ·) (A \ ·) ?_ ?_ ?_ ?_ ?_
  · exact fun P hP => s.compl hA hP
  · exact fun P hP => s.compl hA hP
  · exact fun P hP => Finset.sdiff_sdiff_eq_self (s.sub hA hP).1
  · exact fun P hP => Finset.sdiff_sdiff_eq_self (s.sub hA hP).1
  · exact fun P hP => rfl

lemma pairsCount (hA : s.T A) : ∑ P ∈ s.sd A, ((A.card:ℚ) - P.card - 1) = ((A.card:ℚ) - 1) * (A.card - 2) := by
  have h1 := sum_compl hA fun P => ((A.card:ℚ) - P.card - 1)
  have h2 : ∑ P ∈ s.sd A, (((A.card:ℚ) - (A \ P).card - 1) + ((A.card:ℚ) - P.card - 1)) = ∑ P ∈ s.sd A, ((A.card:ℚ) - 2) := by
    refine sum_congr rfl fun P hP => ?_
    have c1 : ((A \ P).card:ℚ) + P.card = A.card := by exact_mod_cast card_sdiff_add_card_eq_card (s.sub hA hP).1
    linear_combination -c1
  rw [sum_add_distrib, h1, sum_const, nsmul_eq_mul] at h2
  have h3 : ((s.sd A).card:ℚ) + 2 = 2 * A.card := by exact_mod_cast s.tot hA
  have h4 : ((s.sd A).card:ℚ) = 2 * A.card - 2 := by linarith
  rw [h4] at h2
  linear_combination h2/2

lemma ar1 {D x y : ℚ} (hD : 0 < D) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    1/(D+x+y) + (1/(D+y) - 1/(D+x+y)) + (1/(D+x) - 1/(D+x+y)) ≤ 1/D := by
  have h1 : 0 < D+x := by linarith
  have h2 : 0 < D+y := by linarith
  have h3 : 0 < D+x+y := by linarith
  have e : 1/D - (1/(D+x+y) + (1/(D+y) - 1/(D+x+y)) + (1/(D+x) - 1/(D+x+y))) =
      x*y*(2*D+x+y)/(D*(D+x)*(D+y)*(D+x+y)) := by
    field_simp; ring
  have : 0 ≤ x*y*(2*D+x+y)/(D*(D+x)*(D+y)*(D+x+y)) := by positivity
  linarith

lemma stepO (hA : s.T A) (ho : Odd A.card) (IH : s.Below A.card) : 1 ≤ (A.card:ℚ) * s.S A := by
  classical
  rcases Nat.lt_or_ge A.card 2 with h | h2
  · have h1 : A.card = 1 := by rcases ho with ⟨k, hk⟩; omega
    rw [s.S1 hA h1, h1]; norm_num
  have h3 : 3 ≤ A.card := by rcases ho with ⟨k, hk⟩; omega
  have hn3 : (3:ℚ) ≤ A.card := by exact_mod_cast h3
  obtain ⟨n, hn⟩ : ∃ n : ℚ, n = A.card := ⟨_, rfl⟩
  rw [← hn] at hn3
  let m : Finset V → ℚ := fun P => n - P.card - 1
  let u : Finset V → Finset V → ℚ := fun P Q =>
    if Odd P.card then (1/m P - 1/(n-2) - if s.Low ((A \ P) \ Q) then 1/m P else 0) else 0
  have hm : ∀ P ∈ s.sd A, Odd P.card → 1 ≤ m P := by
    intro P hP hPo
    have c1 := card_lt_card (s.sub hA hP)
    have : P.card + 2 ≤ A.card := by
      rcases ho with ⟨k, hk⟩; rcases hPo with ⟨l, hl⟩; omega
    have : (P.card:ℚ) + 2 ≤ A.card := by exact_mod_cast this
    show 1 ≤ n - P.card - 1
    rw [hn]; linarith
  have key1 : ∀ P ∈ s.sd A, ∀ Q ∈ s.sd A, Q ⊂ A \ P → Odd P.card → Even Q.card → 1/(n-2) + u P Q + u Q P ≤ s.S ((A \ P) \ Q) := by
    intro P hP Q hQ hPQ hPo hQe
    have c0 := cardmid (s.sub hA hP) hPQ
    have c1 := card_pos.mpr (s.pne hA hP)
    have c2 := card_pos.mpr (s.pne hA hQ)
    have hT := T_mid hA hP hQ hPQ
    have hu : u Q P = 0 := ite_eq_right (Nat.not_odd_iff_even.mpr hQe)
    have hu' : u P Q = 1/m P - 1/(n-2) - if s.Low ((A \ P) \ Q) then 1/m P else 0 := ite_eq_left hPo
    rw [hu, hu']
    by_cases hl : s.Low ((A \ P) \ Q)
    · rw [ite_eq_left hl]
      have := nonneg hT
      linarith
    · rw [ite_eq_right hl]
      have := good IH hT (by omega) hl (k := m P) (by linarith [hm P hP hPo]) (fun ho' => by
        exfalso
        rw [Nat.odd_iff] at ho ho' hPo; rw [Nat.even_iff] at hQe; omega) (fun _ => by
        have c3 : (((A \ P) \ Q).card:ℚ) + P.card + Q.card = A.card := by exact_mod_cast c0
        have c4 : (1:ℚ) ≤ Q.card := by exact_mod_cast c2
        show _ ≤ n - P.card - 1 + 1
        linarith)
      linarith
  have key : ∀ P ∈ s.sd A, ∀ Q ∈ s.sd A, Q ⊂ A \ P → 1/(n-2) + u P Q + u Q P ≤ s.S ((A \ P) \ Q) := by
    intro P hP Q hQ hPQ
    have hsymm : P ⊂ A \ Q := by
      refine ⟨fun v hv => mem_sdiff.mpr ⟨(s.sub hA hP).1 hv, fun hv' => (mem_sdiff.mp (hPQ.1 hv')).2 hv⟩, fun h => ?_⟩
      refine hPQ.2 fun v hv => ?_
      by_contra hvQ
      exact (mem_sdiff.mp hv).2 (h (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, hvQ⟩))
    have c0 := cardmid (s.sub hA hP) hPQ
    have c1 := card_pos.mpr (s.pne hA hP)
    have c2 := card_pos.mpr (s.pne hA hQ)
    have hT := T_mid hA hP hQ hPQ
    have cM := card_pos.mpr (s.ne hT)
    have c3 : (((A \ P) \ Q).card:ℚ) + P.card + Q.card = n := by rw [hn]; exact_mod_cast c0
    have c4 : (1:ℚ) ≤ P.card := by exact_mod_cast c1
    have c5 : (1:ℚ) ≤ Q.card := by exact_mod_cast c2
    have c6 : (1:ℚ) ≤ ((A \ P) \ Q).card := by exact_mod_cast cM
    rcases Nat.even_or_odd P.card with hPe | hPo <;> rcases Nat.even_or_odd Q.card with hQe | hQo
    · have hu : u Q P = 0 := ite_eq_right (Nat.not_odd_iff_even.mpr hQe)
      have hu' : u P Q = 0 := ite_eq_right (Nat.not_odd_iff_even.mpr hPe)
      rw [hu, hu', add_zero, add_zero]
      refine good IH hT (by omega) (fun hl => ?_) (by linarith) (fun _ => by linarith) (fun _ => by linarith)
      have := hl.1
      rw [Nat.odd_iff] at ho; rw [Nat.even_iff] at hQe hPe this; omega
    · have := key1 Q hQ P hP hsymm hQo hPe
      rw [show (A \ Q) \ P = (A \ P) \ Q from sdiff_right_comm _ _ _] at this
      linarith
    · exact key1 P hP Q hQ hPQ hPo hQe
    · have hMo : Odd ((A \ P) \ Q).card := by
        rw [Nat.odd_iff] at ho hPo hQo ⊢; omega
      have hl : ¬ s.Low ((A \ P) \ Q) := fun hl => (Nat.not_even_iff_odd.mpr hMo) hl.1
      have hl' : ¬ s.Low ((A \ Q) \ P) := by rwa [show (A \ Q) \ P = (A \ P) \ Q from sdiff_right_comm _ _ _]
      have hu' : u P Q = 1/m P - 1/(n-2) - if s.Low ((A \ P) \ Q) then 1/m P else 0 := ite_eq_left hPo
      have hu : u Q P = 1/m Q - 1/(n-2) - if s.Low ((A \ Q) \ P) then 1/m Q else 0 := ite_eq_left hQo
      rw [hu, hu', ite_eq_right hl, ite_eq_right hl', sub_zero, sub_zero]
      have g1 := good IH hT (by omega) hl (k := ((A \ P) \ Q).card) (by linarith) (fun _ => le_rfl) (fun _ => by linarith)
      refine le_trans ?_ g1
      have := ar1 (D := ((A \ P) \ Q).card) (x := (P.card:ℚ) - 1) (y := (Q.card:ℚ) - 1) (by linarith) (by linarith) (by linarith)
      have e1 : (((A \ P) \ Q).card:ℚ) + (P.card - 1) + (Q.card - 1) = n - 2 := by linarith
      have e2 : (((A \ P) \ Q).card:ℚ) + (Q.card - 1) = m P := by show _ = n - P.card - 1; linarith
      have e3 : (((A \ P) \ Q).card:ℚ) + (P.card - 1) = m Q := by show _ = n - Q.card - 1; linarith
      rw [e1, e2, e3] at this
      exact this
  -- the sum over all pairs
  have hcF : ∀ P ∈ s.sd A, (((s.sd A).filter (· ⊂ A \ P)).card:ℚ) = m P := by
    intro P hP
    have h1 := s.cnt hA (s.compl hA hP)
    have h2 := card_sdiff_add_card_eq_card (s.sub hA hP).1
    have h1' : (((s.sd A).filter (· ⊂ A \ P)).card:ℚ) + 1 = (A \ P).card := by exact_mod_cast h1
    have h2' : ((A \ P).card:ℚ) + P.card = A.card := by exact_mod_cast h2
    show _ = n - P.card - 1
    rw [hn]; linarith
  have hsw : ∑ P ∈ s.sd A, ∑ Q ∈ (s.sd A).filter (· ⊂ A \ P), u Q P = ∑ P ∈ s.sd A, ∑ Q ∈ (s.sd A).filter (· ⊂ A \ P), u P Q := by
    refine sum_comm' ?_
    have aux : ∀ P ∈ s.sd A, ∀ Q ∈ s.sd A, Q ⊂ A \ P → P ⊂ A \ Q := by
      intro P hP Q hQ hPQ
      refine ⟨fun v hv => mem_sdiff.mpr ⟨(s.sub hA hP).1 hv, fun hv' => (mem_sdiff.mp (hPQ.1 hv')).2 hv⟩, fun h => ?_⟩
      refine hPQ.2 fun v hv => ?_
      by_contra hvQ
      exact (mem_sdiff.mp hv).2 (h (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, hvQ⟩))
    intro P Q
    simp only [mem_filter]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, aux P h1 Q h2 h3⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨h1, h2, aux Q h2 P h1 h3⟩
  have hsum : (n-1) + 2 * ∑ P ∈ s.sd A, ∑ Q ∈ (s.sd A).filter (· ⊂ A \ P), u P Q ≤ n * (n-1) * s.S A := by
    have h1 := s.S2 hA
    rw [← hn] at h1
    rw [h1]
    have h2 : ∑ P ∈ s.sd A, ∑ Q ∈ (s.sd A).filter (· ⊂ A \ P), (1/(n-2) + u P Q + u Q P) ≤
        ∑ P ∈ s.sd A, ∑ Q ∈ (s.sd A).filter (· ⊂ A \ P), s.S ((A \ P) \ Q) :=
      sum_le_sum fun P hP => sum_le_sum fun Q hQ => key P hP Q (mem_filter.mp hQ).1 (mem_filter.mp hQ).2
    refine le_trans (le_of_eq ?_) h2
    simp only [sum_add_distrib]
    rw [hsw]
    have h3 : ∑ P ∈ s.sd A, ∑ Q ∈ (s.sd A).filter (· ⊂ A \ P), 1/(n-2) = n - 1 := by
      have : ∑ P ∈ s.sd A, ∑ Q ∈ (s.sd A).filter (· ⊂ A \ P), 1/(n-2) = ∑ P ∈ s.sd A, (n - P.card - 1) * (1/(n-2)) := by
        refine sum_congr rfl fun P hP => ?_
        rw [sum_const, nsmul_eq_mul, hcF P hP]
      rw [this, ← sum_mul, hn, pairsCount hA, ← hn]
      have : n - 2 ≠ 0 := by intro h; linarith
      field_simp
    rw [h3]; ring
  -- the odd sides with an exceptional pair
  let bad : Finset V → Prop := fun P => ∃ Q ∈ s.sd A, Q ⊂ A \ P ∧ s.Low ((A \ P) \ Q)
  let O := (s.sd A).filter fun P => Odd P.card
  have hbad : ∀ P ∈ O.filter bad, ∃ P' ∈ O.filter (fun P => ¬ bad P), P ⊂ P' := by
    have step : ∀ P ∈ O, bad P → ∃ P' ∈ O, P ⊂ P' := by
      rintro P hP ⟨Q, hQ, hPQ, hl⟩
      obtain ⟨hP, hPo⟩ := mem_filter.mp hP
      have c0 := cardmid (s.sub hA hP) hPQ
      have c1 := card_sdiff_add_card_eq_card (s.sub hA hQ).1
      refine ⟨A \ Q, mem_filter.mpr ⟨s.compl hA hQ, ?_⟩, ?_⟩
      · have := hl.1
        rw [Nat.odd_iff] at ho hPo ⊢; rw [Nat.even_iff] at this; omega
      · refine ⟨fun v hv => mem_sdiff.mpr ⟨(s.sub hA hP).1 hv, fun hv' => (mem_sdiff.mp (hPQ.1 hv')).2 hv⟩, fun h => ?_⟩
        refine hPQ.2 fun v hv => ?_
        by_contra hvQ
        exact (mem_sdiff.mp hv).2 (h (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, hvQ⟩))
    intro P hP
    obtain ⟨hP, hPb⟩ := mem_filter.mp hP
    obtain ⟨P₁, h1, h2⟩ := step P hP hPb
    obtain ⟨P', h3, h4⟩ := exists_max_image (O.filter (P ⊂ ·)) card ⟨P₁, mem_filter.mpr ⟨h1, h2⟩⟩
    obtain ⟨h5, h6⟩ := mem_filter.mp h3
    refine ⟨P', mem_filter.mpr ⟨h5, fun hb => ?_⟩, h6⟩
    obtain ⟨P₂, h7, h8⟩ := step P' h5 hb
    have := h4 P₂ (mem_filter.mpr ⟨h7, h6.trans h8⟩)
    have := card_lt_card h8
    omega
  have hcnt : ((O.filter bad).card:ℚ) ≤ ∑ P ∈ O.filter (fun P => ¬ bad P), ((P.card:ℚ) - 1) := by
    have h1 : O.filter bad ⊆ (O.filter (fun P => ¬ bad P)).biUnion fun P' => (s.sd A).filter (· ⊂ P') := by
      intro P hP
      obtain ⟨P', h1, h2⟩ := hbad P hP
      exact mem_biUnion.mpr ⟨P', h1, mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hP).1).1, h2⟩⟩
    have h2 := (card_le_card h1).trans card_biUnion_le
    have h3 : ((O.filter bad).card:ℚ) ≤ ∑ P ∈ O.filter (fun P => ¬ bad P), (((s.sd A).filter (· ⊂ P)).card:ℚ) := by exact_mod_cast h2
    refine h3.trans (le_of_eq (sum_congr rfl fun P hP => ?_))
    have : (((s.sd A).filter (· ⊂ P)).card:ℚ) + 1 = P.card := by
      exact_mod_cast s.cnt hA (mem_filter.mp (mem_filter.mp hP).1).1
    linarith
  have hrow : ∀ P ∈ O, (if bad P then (-1:ℚ) else P.card - 1) ≤ (n-2) * ∑ Q ∈ (s.sd A).filter (· ⊂ A \ P), u P Q := by
    intro P hP
    obtain ⟨hP, hPo⟩ := mem_filter.mp hP
    have hm1 := hm P hP hPo
    have hmp : 0 < m P := by linarith
    have hP1 : (1:ℚ) ≤ P.card := by exact_mod_cast card_pos.mpr (s.pne hA hP)
    have hmd : m P = n - P.card - 1 := rfl
    have hn2 : 0 < n - 2 := by linarith
    have e1 : ∑ Q ∈ (s.sd A).filter (· ⊂ A \ P), u P Q =
        m P * (1/m P - 1/(n-2)) - (((s.sd A).filter (· ⊂ A \ P)).filter fun Q => s.Low ((A \ P) \ Q)).card * (1/m P) := by
      have : ∀ Q ∈ (s.sd A).filter (· ⊂ A \ P), u P Q = (1/m P - 1/(n-2)) - if s.Low ((A \ P) \ Q) then 1/m P else 0 :=
        fun Q _ => ite_eq_left hPo
      rw [sum_congr rfl this, sum_sub_distrib, sum_const, nsmul_eq_mul, hcF P hP, ← sum_filter, sum_const, nsmul_eq_mul]
    have e2 : (n-2) * (m P * (1/m P - 1/(n-2))) = P.card - 1 := by
      have : n - 2 ≠ 0 := hn2.ne'
      have : m P ≠ 0 := hmp.ne'
      have : (n-2) * (m P * (1/m P - 1/(n-2))) = n - 2 - m P := by field_simp
      rw [this, hmd]; ring
    rw [e1, mul_sub, e2]
    have he : Even (A \ P).card := by
      have c1 := card_sdiff_add_card_eq_card (s.sub hA hP).1
      rw [Nat.odd_iff] at ho hPo; rw [Nat.even_iff]; omega
    have hle : (((s.sd A).filter (· ⊂ A \ P)).filter fun Q => s.Low ((A \ P) \ Q)).card ≤ 1 := by
      rw [card_le_one]
      intro Q₁ h1 Q₂ h2
      obtain ⟨h1, w1⟩ := mem_filter.mp h1
      obtain ⟨h2, w2⟩ := mem_filter.mp h2
      obtain ⟨h1, l1⟩ := mem_filter.mp h1
      obtain ⟨h2, l2⟩ := mem_filter.mp h2
      exact uniqLow hA hP he h1 h2 l1 l2 w1 w2
    by_cases hb : bad P
    · rw [ite_eq_left hb]
      have hle' : (((((s.sd A).filter (· ⊂ A \ P)).filter fun Q => s.Low ((A \ P) \ Q)).card:ℕ):ℚ) ≤ 1 := by exact_mod_cast hle
      have h1 : (n-2) * (1/m P) ≤ P.card := by
        rw [mul_one_div, div_le_iff₀ hmp, hmd]; rw [hmd] at hm1; nlinarith
      have h2 : (0:ℚ) ≤ (n-2) * (1/m P) := by positivity
      nlinarith
    · rw [ite_eq_right hb]
      have : ((s.sd A).filter (· ⊂ A \ P)).filter (fun Q => s.Low ((A \ P) \ Q)) = ∅ := by
        rw [filter_eq_empty_iff]
        intro Q hQ hl
        exact hb ⟨Q, (mem_filter.mp hQ).1, (mem_filter.mp hQ).2, hl⟩
      rw [this]; simp
  have hfin : 0 ≤ (n-2) * ∑ P ∈ s.sd A, ∑ Q ∈ (s.sd A).filter (· ⊂ A \ P), u P Q := by
    have h1 : ∑ P ∈ s.sd A, ∑ Q ∈ (s.sd A).filter (· ⊂ A \ P), u P Q = ∑ P ∈ O, ∑ Q ∈ (s.sd A).filter (· ⊂ A \ P), u P Q := by
      rw [sum_filter]
      refine sum_congr rfl fun P hP => ?_
      by_cases hPo : Odd P.card
      · rw [ite_eq_left hPo]
      · rw [ite_eq_right hPo]
        exact sum_eq_zero fun Q _ => ite_eq_right hPo
    rw [h1, mul_sum]
    refine le_trans ?_ (sum_le_sum hrow)
    rw [sum_ite, sum_const, nsmul_eq_mul]
    linarith
  have hn2 : 0 < n - 2 := by linarith
  have h5 := nonneg_of_mul_nonneg_right hfin hn2
  have h6 : (n-1) * 1 ≤ (n-1) * (n * s.S A) := by linarith
  rw [← hn]
  exact le_of_mul_le_mul_left h6 (by linarith)

/-! ### Pairs of edges, seen from one edge -/

/-- `S` of the middle component for two edges, given by the sides `P`, `Q` that point away from a fixed edge -/
def h (s : Sys V) (A P Q : Finset V) : ℚ :=
  if P = Q then 0 else if P ⊂ Q then s.S (Q \ P) else if Q ⊂ P then s.S (P \ Q) else s.S ((A \ P) \ Q)

lemma h_self : s.h A P P = 0 := ite_eq_left rfl

lemma h_sub (hPQ : P ⊂ Q) : s.h A P Q = s.S (Q \ P) := by
  rw [h, ite_eq_right hPQ.ne, ite_eq_left hPQ]

lemma h_sup (hPQ : Q ⊂ P) : s.h A P Q = s.S (P \ Q) := by
  rw [h, ite_eq_right hPQ.ne', ite_eq_right (fun h => (h.trans hPQ).ne rfl), ite_eq_left hPQ]

lemma h_disj (hP : P.Nonempty) (hQ : Q.Nonempty) (hPQ : Disjoint P Q) : s.h A P Q = s.S ((A \ P) \ Q) := by
  obtain ⟨v, hv⟩ := hP
  obtain ⟨w, hw⟩ := hQ
  have h1 : ¬ P ⊆ Q := fun h => disjoint_left.mp hPQ hv (h hv)
  have h2 : ¬ Q ⊆ P := fun h => disjoint_left.mp hPQ (h hw) hw
  rw [h, ite_eq_right (fun h => h1 h.le), ite_eq_right (fun h => h1 h.1), ite_eq_right (fun h => h2 h.1)]

lemma pairs (hA : s.T A) (F : Finset (Finset V)) (hF : F ⊆ s.sd A) (h1 : ∀ P ∈ s.sd A, P ∈ F ∨ A \ P ∈ F)
    (h2 : ∀ P ∈ F, ∀ Q ∈ F, ¬ A \ P ⊆ Q) :
    (A.card:ℚ) * (A.card - 1) * s.S A = ∑ P ∈ F, ∑ Q ∈ F, s.h A P Q := by
  have split : ∀ g : Finset V → ℚ, ∑ P ∈ s.sd A, g P = ∑ P ∈ F, (g P + g (A \ P)) := by
    intro g
    rw [sum_add_distrib, ← sum_filter_add_sum_filter_not (s.sd A) (· ∈ F)]
    congr 1
    · refine sum_congr ?_ fun _ _ => rfl
      ext P; rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hF h, h⟩⟩
    · symm
      refine sum_nbij' (A \ ·) (A \ ·) ?_ ?_ ?_ ?_ ?_
      · intro P hP
        exact mem_filter.mpr ⟨s.compl hA (hF hP), fun h => h2 P hP _ h Subset.rfl⟩
      · intro P hP
        obtain ⟨h3, h4⟩ := mem_filter.mp hP
        exact (h1 P h3).resolve_left h4
      · exact fun P hP => Finset.sdiff_sdiff_eq_self (s.sub hA (hF hP)).1
      · exact fun P hP => Finset.sdiff_sdiff_eq_self (s.sub hA (mem_filter.mp hP).1).1
      · exact fun P hP => rfl
  rw [s.S2 hA]
  simp only [sum_filter]
  rw [split]
  refine sum_congr rfl fun P hP => ?_
  rw [split, split, ← sum_add_distrib]
  refine sum_congr rfl fun Q hQ => ?_
  have hPA := (s.sub hA (hF hP)).1
  have hQA := (s.sub hA (hF hQ)).1
  obtain ⟨p, hp⟩ := s.pne hA (hF hP)
  obtain ⟨q, hq⟩ := s.pne hA (hF hQ)
  rw [Finset.sdiff_sdiff_eq_self hPA]
  have n4 : ¬ A \ Q ⊂ P := fun h => h2 Q hQ P hP h.1
  rw [ite_eq_right n4, add_zero]
  by_cases e : P = Q
  · subst e
    have n1 : ¬ P ⊂ A \ P := fun h => (mem_sdiff.mp (h.1 hp)).2 hp
    rw [ite_eq_right n1, ite_eq_right (fun h => h.ne rfl), ite_eq_right (fun h => h.ne rfl), h_self]; norm_num
  by_cases h3 : P ⊆ Q
  · have h3' : P ⊂ Q := Finset.ssubset_iff_subset_ne.mpr ⟨h3, e⟩
    have n1 : ¬ Q ⊂ A \ P := fun h => (mem_sdiff.mp (h.1 (h3 hp))).2 hp
    have n2 : A \ Q ⊂ A \ P := by
      refine ⟨sdiff_subset_sdiff Subset.rfl h3, fun h => h3'.2 fun v hv => ?_⟩
      by_contra hvP
      exact (mem_sdiff.mp (h (mem_sdiff.mpr ⟨hQA hv, hvP⟩))).2 hv
    have n3 : ¬ Q ⊂ P := fun h => h.2 h3
    have e2 : (A \ P) \ (A \ Q) = Q \ P := by
      ext v; simp only [mem_sdiff]
      constructor
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨by by_contra h; exact c ⟨a, h⟩, b⟩
      · rintro ⟨a, b⟩; exact ⟨⟨hQA a, b⟩, fun h => h.2 a⟩
    rw [ite_eq_right n1, ite_eq_left n2, ite_eq_right n3, h_sub h3', e2]; ring
  by_cases h4 : Q ⊆ P
  · have h4' : Q ⊂ P := Finset.ssubset_iff_subset_ne.mpr ⟨h4, Ne.symm e⟩
    have n1 : ¬ Q ⊂ A \ P := fun h => (mem_sdiff.mp (h.1 hq)).2 (h4 hq)
    have n2 : ¬ A \ Q ⊂ A \ P := by
      refine fun h => h3 fun v hv => ?_
      by_contra hvP
      exact (mem_sdiff.mp (h.1 (mem_sdiff.mpr ⟨hPA hv, hvP⟩))).2 hv
    rw [ite_eq_right n1, ite_eq_right n2, ite_eq_left h4', h_sup h4']; ring
  have hd : Disjoint P Q := by
    rcases s.lam hA (hF hP) (hF hQ) with h | h | h | h
    · exact absurd h h3
    · exact absurd h h4
    · exact h
    · exact absurd h (h2 P hP Q hQ)
  have n1 : Q ⊂ A \ P := ⟨fun v hv => mem_sdiff.mpr ⟨hQA hv, fun h => disjoint_left.mp hd h hv⟩, h2 P hP Q hQ⟩
  have n2 : ¬ A \ Q ⊂ A \ P := by
    refine fun h => h3 fun v hv => ?_
    by_contra hvP
    exact (mem_sdiff.mp (h.1 (mem_sdiff.mpr ⟨hPA hv, hvP⟩))).2 hv
  rw [ite_eq_left n1, ite_eq_right n2, ite_eq_right (fun h => h4 h.1), h_disj ⟨p, hp⟩ ⟨q, hq⟩ hd]; ring

/-- the sides strictly inside `Z` -/
def fam (s : Sys V) (A Z : Finset V) : Finset (Finset V) := (s.sd A).filter (· ⊂ Z)

lemma mem_fam : P ∈ s.fam A Z ↔ P ∈ s.sd A ∧ P ⊂ Z := mem_filter

lemma compl_sub (h : P ⊆ A) (hQ : Q ⊂ A \ P) : P ⊂ A \ Q := by
  refine ⟨fun v hv => mem_sdiff.mpr ⟨h hv, fun hv' => (mem_sdiff.mp (hQ.1 hv')).2 hv⟩, fun h => ?_⟩
  refine hQ.2 fun v hv => ?_
  by_contra hvQ
  exact (mem_sdiff.mp hv).2 (h (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, hvQ⟩))

lemma fam_disj (hP : P ⊆ X) (hQ : Q ⊆ A \ X) : Disjoint P Q :=
  disjoint_left.mpr fun _ hv hv' => (mem_sdiff.mp (hQ hv')).2 (hP hv)

lemma dec (hA : s.T A) (hX : X ∈ s.sd A) : (A.card:ℚ) * (A.card - 1) * s.S A =
    2 * ∑ p ∈ s.fam A X, s.S (X \ p) + 2 * ∑ q ∈ s.fam A (A \ X), s.S ((A \ X) \ q) +
    2 * ∑ p ∈ s.fam A X, ∑ q ∈ s.fam A (A \ X), s.S ((A \ p) \ q) +
    ∑ p ∈ s.fam A X, ∑ p' ∈ s.fam A X, s.h A p p' +
    ∑ q ∈ s.fam A (A \ X), ∑ q' ∈ s.fam A (A \ X), s.h A q q' := by
  have hXA := (s.sub hA hX).1
  obtain ⟨x, hx⟩ := s.pne hA hX
  obtain ⟨y, hy⟩ := s.pne hA (s.compl hA hX)
  have hXa : X ∉ s.fam A X := fun h => (mem_fam.mp h).2.ne rfl
  have hXb : X ∉ s.fam A (A \ X) := fun h => (mem_sdiff.mp ((mem_fam.mp h).2.1 hx)).2 hx
  have hdis : Disjoint (s.fam A X) (s.fam A (A \ X)) := by
    rw [disjoint_left]
    intro P h1 h2
    obtain ⟨v, hv⟩ := s.pne hA (mem_fam.mp h1).1
    exact (mem_sdiff.mp ((mem_fam.mp h2).2.1 hv)).2 ((mem_fam.mp h1).2.1 hv)
  have hmem : ∀ P ∈ insert X (s.fam A X ∪ s.fam A (A \ X)), P ∈ s.sd A ∧ (P ⊆ X ∨ P ⊂ A \ X) := by
    intro P hP
    rcases mem_insert.mp hP with rfl | hP
    · exact ⟨hX, Or.inl Subset.rfl⟩
    rcases mem_union.mp hP with h | h
    · exact ⟨(mem_fam.mp h).1, Or.inl (mem_fam.mp h).2.1⟩
    · exact ⟨(mem_fam.mp h).1, Or.inr (mem_fam.mp h).2⟩
  have hins : ∀ P ∈ s.sd A, P ⊆ X → P ∈ insert X (s.fam A X ∪ s.fam A (A \ X)) := by
    intro P hP h
    by_cases e : P = X
    · rw [e]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_union_left _ (mem_fam.mpr ⟨hP, Finset.ssubset_iff_subset_ne.mpr ⟨h, e⟩⟩))
  have hins' : ∀ P ∈ s.sd A, P ⊂ A \ X → P ∈ insert X (s.fam A X ∪ s.fam A (A \ X)) := by
    intro P hP h
    exact mem_insert_of_mem (mem_union_right _ (mem_fam.mpr ⟨hP, h⟩))
  rw [pairs hA (insert X (s.fam A X ∪ s.fam A (A \ X))) (fun P hP => (hmem P hP).1) ?_ ?_]
  · have hnot : X ∉ s.fam A X ∪ s.fam A (A \ X) := by
      rw [mem_union]; rintro (h | h)
      · exact hXa h
      · exact hXb h
    simp only [sum_insert hnot, sum_union hdis, h_self, sum_add_distrib]
    have e1 : ∑ p ∈ s.fam A X, s.h A X p = ∑ p ∈ s.fam A X, s.S (X \ p) :=
      sum_congr rfl fun p hp => h_sup (mem_fam.mp hp).2
    have e1' : ∑ p ∈ s.fam A X, s.h A p X = ∑ p ∈ s.fam A X, s.S (X \ p) :=
      sum_congr rfl fun p hp => h_sub (mem_fam.mp hp).2
    have e2 : ∑ q ∈ s.fam A (A \ X), s.h A X q = ∑ q ∈ s.fam A (A \ X), s.S ((A \ X) \ q) :=
      sum_congr rfl fun q hq => h_disj ⟨x, hx⟩ (s.pne hA (mem_fam.mp hq).1) (fam_disj Subset.rfl (mem_fam.mp hq).2.1)
    have e2' : ∑ q ∈ s.fam A (A \ X), s.h A q X = ∑ q ∈ s.fam A (A \ X), s.S ((A \ X) \ q) := by
      refine sum_congr rfl fun q hq => ?_
      rw [h_disj (s.pne hA (mem_fam.mp hq).1) ⟨x, hx⟩ (fam_disj Subset.rfl (mem_fam.mp hq).2.1).symm, sdiff_right_comm]
    have e3 : ∑ p ∈ s.fam A X, ∑ q ∈ s.fam A (A \ X), s.h A p q =
        ∑ p ∈ s.fam A X, ∑ q ∈ s.fam A (A \ X), s.S ((A \ p) \ q) :=
      sum_congr rfl fun p hp => sum_congr rfl fun q hq =>
        h_disj (s.pne hA (mem_fam.mp hp).1) (s.pne hA (mem_fam.mp hq).1) (fam_disj (mem_fam.mp hp).2.1 (mem_fam.mp hq).2.1)
    have e3' : ∑ q ∈ s.fam A (A \ X), ∑ p ∈ s.fam A X, s.h A q p =
        ∑ p ∈ s.fam A X, ∑ q ∈ s.fam A (A \ X), s.S ((A \ p) \ q) := by
      rw [sum_comm]
      refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
      rw [h_disj (s.pne hA (mem_fam.mp hq).1) (s.pne hA (mem_fam.mp hp).1)
        (fam_disj (mem_fam.mp hp).2.1 (mem_fam.mp hq).2.1).symm, sdiff_right_comm]
    rw [e1, e1', e2, e2', e3, e3']; ring
  · intro P hP
    rcases s.lam hA hP hX with h | h | h | h
    · exact Or.inl (hins P hP h)
    · by_cases e : X = P
      · rw [← e]; exact Or.inl (mem_insert_self _ _)
      · refine Or.inr (hins' _ (s.compl hA hP) ⟨sdiff_subset_sdiff Subset.rfl h, fun h' => e (Subset.antisymm h fun v hv => ?_)⟩)
        by_contra hvX
        exact (mem_sdiff.mp (h' (mem_sdiff.mpr ⟨(s.sub hA hP).1 hv, hvX⟩))).2 hv
    · have h1 : P ⊆ A \ X := fun v hv => mem_sdiff.mpr ⟨(s.sub hA hP).1 hv, fun h' => disjoint_left.mp h hv h'⟩
      by_cases e : P = A \ X
      · right; rw [e, Finset.sdiff_sdiff_eq_self hXA]; exact mem_insert_self _ _
      · exact Or.inl (hins' P hP (Finset.ssubset_iff_subset_ne.mpr ⟨h1, e⟩))
    · exact Or.inr (hins _ (s.compl hA hP) h)
  · intro P hP Q hQ hPQ
    have hyA := mem_sdiff.mp hy
    obtain ⟨hP1, hP2⟩ := hmem P hP
    obtain ⟨hQ1, hQ2⟩ := hmem Q hQ
    rcases hP2 with hP2 | hP2 <;> rcases hQ2 with hQ2 | hQ2
    · exact hyA.2 (hQ2 (hPQ (mem_sdiff.mpr ⟨hyA.1, fun h => hyA.2 (hP2 h)⟩)))
    · exact hQ2.2 fun v hv => hPQ (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, fun h => (mem_sdiff.mp hv).2 (hP2 h)⟩)
    · refine hP2.2 fun v hv => ?_
      by_contra hvP
      exact (mem_sdiff.mp hv).2 (hQ2 (hPQ (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, hvP⟩)))
    · exact (mem_sdiff.mp (hQ2.1 (hPQ (mem_sdiff.mpr ⟨hXA hx, fun h => (mem_sdiff.mp (hP2.1 h)).2 hx⟩)))).2 hx

lemma card_fam (hA : s.T A) (hZ : Z ∈ s.sd A) : ((s.fam A Z).card:ℚ) = Z.card - 1 := by
  have : ((s.fam A Z).card:ℚ) + 1 = Z.card := by exact_mod_cast s.cnt hA hZ
  linarith

/-- a side of even trace in `M` shows that `M` has an even edge -/
lemma not_low (hA : s.T A) (hM : s.T M) (hMA : M ⊆ A) (hR : R ∈ s.sd A) {v w : V} (hv : v ∈ R) (hv' : v ∈ M) (hw : w ∈ M)
    (hw' : w ∉ R) (he : Even (R ∩ M).card) : ¬ s.Low M :=
  fun hl => hl.2 _ (s.tr hA hM hMA hR ⟨v, mem_inter.mpr ⟨hv, hv'⟩⟩ fun h => hw' (h hw)) he

/-- for a side `q` there is at most one side `q'` above it, inside `Z`, such that the middle has no even edge -/
lemma uniqNest (hA : s.T A) (hZ : Z ∈ s.sd A) {q q₁ q₂ : Finset V} (h0 : q ∈ s.sd A) (h1 : q₁ ∈ s.sd A) (h2 : q₂ ∈ s.sd A)
    (l1 : q ⊂ q₁) (l2 : q ⊂ q₂) (z1 : q₁ ⊂ Z) (z2 : q₂ ⊂ Z) (w1 : s.Low (q₁ \ q)) (w2 : s.Low (q₂ \ q)) : q₁ = q₂ := by
  have aux : ∀ {q₁ q₂ : Finset V}, q₁ ∈ s.sd A → q₂ ∈ s.sd A → q ⊂ q₁ → q ⊂ q₂ → s.Low (q₁ \ q) → s.Low (q₂ \ q) →
      q₁ ⊆ q₂ → q₁ = q₂ := by
    intro q₁ q₂ h1 h2 l1 l2 w1 w2 hsub
    by_contra hne
    have hss : q₁ ⊂ q₂ := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    obtain ⟨v, hv, hv'⟩ := exists_of_ssubset l1
    obtain ⟨w, hw, hw'⟩ := exists_of_ssubset hss
    refine not_low hA (T_diff hA h0 h2 l2) (sdiff_subset.trans (s.sub hA h2).1) h1 hv (mem_sdiff.mpr ⟨hsub hv, hv'⟩)
      (mem_sdiff.mpr ⟨hw, fun h => hw' (l1.1 h)⟩) hw' ?_ w2
    have : q₁ ∩ (q₂ \ q) = q₁ \ q := by
      ext x; simp only [mem_inter, mem_sdiff]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hsub h.1, h.2⟩⟩
    rw [this]; exact w1.1
  rcases s.lam hA h1 h2 with h | h | h | h
  · exact aux h1 h2 l1 l2 w1 w2 h
  · exact (aux h2 h1 l2 l1 w2 w1 h).symm
  · obtain ⟨v, hv⟩ := s.pne hA h0
    exact absurd (l2.1 hv) (disjoint_left.mp h (l1.1 hv))
  · obtain ⟨v, hv⟩ := s.pne hA (s.compl hA hZ)
    exact absurd (z2.1 (h (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, fun h' => (mem_sdiff.mp hv).2 (z1.1 h')⟩))) (mem_sdiff.mp hv).2

/-- sides inside a proper side `Z` are nested or disjoint -/
lemma laminar (hA : s.T A) (hZ : Z ∈ s.sd A) (hP : P ∈ s.fam A Z) (hQ : Q ∈ s.fam A Z) : P ⊆ Q ∨ Q ⊆ P ∨ Disjoint P Q := by
  obtain ⟨p1, p2⟩ := mem_fam.mp hP
  obtain ⟨q1, q2⟩ := mem_fam.mp hQ
  rcases s.lam hA p1 q1 with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exfalso
    obtain ⟨y, hy⟩ := s.pne hA (s.compl hA hZ)
    exact (mem_sdiff.mp hy).2 (q2.1 (h (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, fun h' => (mem_sdiff.mp hy).2 (p2.1 h')⟩)))

/-- disjoint sides inside a proper side `Z` have a middle that contains the complement of `Z` -/
lemma disj_mid (hA : s.T A) (hZ : Z ∈ s.sd A) (hP : P ∈ s.fam A Z) (hQ : Q ∈ s.fam A Z) (hd : Disjoint P Q) :
    Q ⊂ A \ P ∧ A \ Z ⊆ (A \ P) \ Q := by
  obtain ⟨p1, p2⟩ := mem_fam.mp hP
  obtain ⟨q1, q2⟩ := mem_fam.mp hQ
  have h2 : A \ Z ⊆ (A \ P) \ Q := fun y hy =>
    mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, fun h => (mem_sdiff.mp hy).2 (p2.1 h)⟩, fun h => (mem_sdiff.mp hy).2 (q2.1 h)⟩
  refine ⟨⟨fun v hv => mem_sdiff.mpr ⟨(s.sub hA q1).1 hv, fun h => disjoint_left.mp hd h hv⟩, fun h => ?_⟩, h2⟩
  obtain ⟨y, hy⟩ := s.pne hA (s.compl hA hZ)
  exact (mem_sdiff.mp (h2 hy)).2 (h (mem_sdiff.mp (h2 hy)).1)

/-! ### The step for even trees without even edges -/

lemma arB1 {T y : ℚ} (hT : 1 ≤ T) (hy : 1 ≤ y) : 1/(T+y-1) = B T y + 1/(T*y) := by
  have h1 : T ≠ 0 := by linarith
  have h2 : y ≠ 0 := by linarith
  have h3 : T + y - 1 ≠ 0 := by linarith
  rw [B]; field_simp; ring

lemma arB2 {T t y : ℚ} (ht : 1 ≤ t) (hT : t ≤ T) (hy : 1 ≤ y) : B T y - (T-t) * (1/(T*y)) ≤ B t y := by
  have h1 : 0 < T := by linarith
  have h2 : 0 < y := by linarith
  have h3 : 0 < T + y - 1 := by linarith
  have h4 : 0 < t := by linarith
  have h5 : 0 < t + y - 1 := by linarith
  have e1 : B T y = 1/(T+y-1) - 1/(T*y) := by linarith [arB1 (by linarith : 1 ≤ T) hy]
  have e2 : B t y = 1/(t+y-1) - 1/(t*y) := by linarith [arB1 ht hy]
  have a1 : 1/(T+y-1) ≤ 1/(t+y-1) := one_div_le_one_div_of_le h5 (by linarith)
  have a2 : 1/(t*y) - 1/(T*y) = (T-t) * (1/(T*y)) * (1/t) := by field_simp
  have a3 : 1/t ≤ 1 := by rw [div_le_one h4]; exact ht
  have a4 : 0 ≤ (T-t) * (1/(T*y)) := mul_nonneg (by linarith) (by positivity)
  have a5 := mul_le_mul_of_nonneg_left a3 a4
  linarith

lemma qpPart (hA : s.T A) (hl : s.Low A) (hX : X ∈ s.sd A) (hx3 : 3 ≤ X.card) (IH : s.Below A.card) :
    ((X.card:ℚ) - 1) * (X.card - 2) * B (X.card - 2) (A.card - X.card) ≤
      2 * ∑ p ∈ s.fam A X, s.S (X \ p) + ∑ p ∈ s.fam A X, ∑ p' ∈ s.fam A X, s.h A p p' := by
  classical
  have hXA := s.sub hA hX
  have cX := card_lt_card hXA
  have hodd : ∀ P ∈ s.sd A, P.card % 2 = 1 := fun P hP => Nat.odd_iff.mp (Nat.not_even_iff_odd.mp (hl.2 P hP))
  have hne : A.card % 2 = 0 := Nat.even_iff.mp hl.1
  obtain ⟨n, hn⟩ : ∃ n : ℚ, n = A.card := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℚ, x = X.card := ⟨_, rfl⟩
  have hx3' : (3:ℚ) ≤ x := by rw [hx]; exact_mod_cast hx3
  have hy1 : 1 ≤ n - x := by
    have : (X.card:ℚ) + 1 ≤ A.card := by exact_mod_cast cX
    rw [hn, hx]; linarith
  rw [← hn, ← hx]
  obtain ⟨β, hβ⟩ : ∃ β, β = B (x-2) (n-x) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = 1/((x-2)*(n-x)) := ⟨_, rfl⟩
  rw [← hβ]
  have hw : 1/(n-3) = β + d := by
    rw [hβ, hd, ← arB1 (by linarith) hy1]; congr 1; ring
  have hd0 : 0 ≤ d := by
    rw [hd]; have : 0 < (x-2)*(n-x) := mul_pos (by linarith) (by linarith)
    positivity
  have hβ0 : 0 ≤ β := by
    rw [hβ, B]
    refine div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
  have hn4 : 4 ≤ A.card := by omega
  have hn4' : (4:ℚ) ≤ n := by rw [hn]; exact_mod_cast hn4
  obtain ⟨F, hF⟩ : ∃ F, F = s.fam A X := ⟨_, rfl⟩
  rw [← hF]
  have lamF : ∀ p ∈ F, ∀ p' ∈ F, p ⊆ p' ∨ p' ⊆ p ∨ Disjoint p p' := by
    rw [hF]; exact fun p hp p' hp' => laminar hA hX hp hp'
  have midF : ∀ p ∈ F, ∀ p' ∈ F, Disjoint p p' → p' ⊂ A \ p ∧ A \ X ⊆ (A \ p) \ p' := by
    rw [hF]; exact fun p hp p' hp' h => disj_mid hA hX hp hp' h
  have memF : ∀ {p}, p ∈ F ↔ p ∈ s.sd A ∧ p ⊂ X := by rw [hF]; exact mem_fam
  let N : Finset V → Finset V → Prop := fun p p' => p ⊂ p' ∧ s.Low (p' \ p)
  let γ : Finset V → Finset V → ℚ := fun p p' =>
    if Disjoint p p' then 1 - (if s.Low ((A \ p) \ p') then (p.card:ℚ) * p'.card else 0) else 0
  obtain ⟨y, hy⟩ := s.pne hA (s.compl hA hX)
  have hy' := mem_sdiff.mp hy
  have nestlb : ∀ p ∈ F, ∀ p' ∈ F, p ⊂ p' → β - (if N p p' then β else 0) ≤ s.S (p' \ p) := by
    intro p hp p' hp' hpp
    obtain ⟨p1, p2⟩ := memF.mp hp
    obtain ⟨p3, p4⟩ := memF.mp hp'
    have hT := T_diff hA p1 p3 hpp
    by_cases hN : s.Low (p' \ p)
    · rw [ite_eq_left (show N p p' from ⟨hpp, hN⟩)]
      have := nonneg hT; linarith
    · rw [ite_eq_right (show ¬ N p p' from fun h => hN h.2)]
      have c1 := card_sdiff_add_card_eq_card hpp.1
      have c2 := card_pos.mpr (s.pne hA p1)
      have c3 := card_lt_card p4
      have c4 : ((p' \ p).card:ℚ) + 3 ≤ A.card := by exact_mod_cast (by omega : (p' \ p).card + 3 ≤ A.card)
      have := good IH hT (by omega) hN (k := n-3) (by linarith) (fun _ => by linarith) (fun _ => by linarith)
      linarith
  have key : ∀ p ∈ F, ∀ p' ∈ F, β - (if p = p' then β else 0) - (if N p p' then β else 0) - (if N p' p then β else 0) +
      d * γ p p' ≤ s.h A p p' := by
    intro p hp p' hp'
    obtain ⟨p1, p2⟩ := memF.mp hp
    obtain ⟨p3, p4⟩ := memF.mp hp'
    obtain ⟨v, hv⟩ := s.pne hA p1
    obtain ⟨v', hv'⟩ := s.pne hA p3
    by_cases e : p = p'
    · subst e
      have h1 : ¬ N p p := fun h => h.1.ne rfl
      have h2 : γ p p = 0 := ite_eq_right fun h => disjoint_left.mp h hv hv
      rw [ite_eq_left rfl, ite_eq_right h1, h2, h_self]; linarith
    rw [ite_eq_right e]
    by_cases h3 : p ⊆ p'
    · have h3' : p ⊂ p' := Finset.ssubset_iff_subset_ne.mpr ⟨h3, e⟩
      have h1 : ¬ N p' p := fun h => h.1.2 h3
      have h2 : γ p p' = 0 := ite_eq_right fun h => disjoint_left.mp h hv (h3 hv)
      rw [ite_eq_right h1, h2, h_sub h3']
      have := nestlb p hp p' hp' h3'; linarith
    by_cases h4 : p' ⊆ p
    · have h4' : p' ⊂ p := Finset.ssubset_iff_subset_ne.mpr ⟨h4, Ne.symm e⟩
      have h1 : ¬ N p p' := fun h => h.1.2 h4
      have h2 : γ p p' = 0 := ite_eq_right fun h => disjoint_left.mp h (h4 hv') hv'
      rw [ite_eq_right h1, h2, h_sup h4']
      have := nestlb p' hp' p hp h4'; linarith
    have hdis : Disjoint p p' := ((lamF p hp p' hp').resolve_left h3).resolve_left h4
    obtain ⟨hpp, hYM⟩ := midF p hp p' hp' hdis
    have hT := T_mid hA p1 p3 hpp
    have c0 := cardmid (s.sub hA p1) hpp
    have c1 := card_pos.mpr (s.pne hA p1)
    have c2 := card_pos.mpr (s.pne hA p3)
    have c0' : (((A \ p) \ p').card:ℚ) + p.card + p'.card = n := by rw [hn]; exact_mod_cast c0
    have c1' : (1:ℚ) ≤ p.card := by exact_mod_cast c1
    have c2' : (1:ℚ) ≤ p'.card := by exact_mod_cast c2
    have o1 := hodd p p1
    have o2 := hodd p' p3
    rw [ite_eq_right (show ¬ N p p' from fun h => h3 h.1.1), ite_eq_right (show ¬ N p' p from fun h => h4 h.1.1),
      h_disj ⟨v, hv⟩ ⟨v', hv'⟩ hdis]
    have hg : γ p p' = 1 - (if s.Low ((A \ p) \ p') then (p.card:ℚ) * p'.card else 0) := ite_eq_left hdis
    rw [hg]
    by_cases hL : s.Low ((A \ p) \ p')
    · rw [ite_eq_left hL]
      have o3 := hodd X hX
      have cu : (p ∪ p').card = p.card + p'.card := card_union_of_disjoint hdis
      have hsub : p ∪ p' ⊆ X := union_subset p2.1 p4.1
      have cs := card_sdiff_add_card_eq_card hsub
      have cpos : 0 < (X \ (p ∪ p')).card := by omega
      have hint : X ∩ ((A \ p) \ p') = X \ (p ∪ p') := by
        ext v; simp only [mem_inter, mem_sdiff, mem_union]
        constructor
        · rintro ⟨a, ⟨_, b⟩, c⟩; exact ⟨a, fun h => h.elim b c⟩
        · rintro ⟨a, b⟩; exact ⟨a, ⟨hXA.1 a, fun h => b (Or.inl h)⟩, fun h => b (Or.inr h)⟩
      have hside := s.tr hA hT (sdiff_subset.trans sdiff_subset) hX (by rw [hint]; exact card_pos.mp cpos)
        (fun h => hy'.2 (h (hYM hy)))
      rw [hint] at hside
      have := (IH _ hT (by omega)).2.2 hL _ hside
      have cs' : ((X \ (p ∪ p')).card:ℚ) + (p.card + p'.card) = x := by
        rw [hx]; exact_mod_cast (by omega : (X \ (p ∪ p')).card + (p.card + p'.card) = X.card)
      have cp' : (1:ℚ) ≤ (X \ (p ∪ p')).card := by exact_mod_cast cpos
      have e4 : (((A \ p) \ p').card:ℚ) - (X \ (p ∪ p')).card = n - x := by linarith
      rw [e4] at this
      refine le_trans ?_ this
      have h7 := arB2 (T := x-2) (t := (X \ (p ∪ p')).card) (y := n-x) cp' (by linarith) hy1
      refine le_trans ?_ h7
      have h8 : x - 2 - (X \ (p ∪ p')).card = p.card + p'.card - 2 := by linarith
      rw [h8, ← hβ, ← hd]
      nlinarith [mul_nonneg hd0 (mul_nonneg (sub_nonneg.mpr c1') (sub_nonneg.mpr c2'))]
    · rw [ite_eq_right hL]
      have := good IH hT (by omega) hL (k := n-3) (by linarith) (fun h => by
        exfalso
        rw [Nat.odd_iff] at h; omega) (fun _ => by linarith)
      linarith
  have hFc : (F.card:ℚ) = x - 1 := by rw [hx, hF]; exact card_fam hA hX
  -- the exceptional disjoint pairs are paid by the pairs below them
  have hγ : 0 ≤ ∑ p ∈ F, ∑ p' ∈ F, γ p p' := by
    let D := (F ×ˢ F).filter fun z => Disjoint z.1 z.2
    let E := D.filter fun z => s.Low ((A \ z.1) \ z.2)
    have e1 : ∑ p ∈ F, ∑ p' ∈ F, γ p p' = (D.card:ℚ) - ∑ z ∈ E, (z.1.card:ℚ) * z.2.card := by
      rw [← sum_product' F F γ]
      show ∑ z ∈ F ×ˢ F, (if Disjoint z.1 z.2 then 1 - (if s.Low ((A \ z.1) \ z.2) then (z.1.card:ℚ) * z.2.card else 0) else 0) = _
      rw [← sum_filter, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_filter]
    have cb : ∀ p ∈ F, (F.filter (· ⊆ p)).card = p.card := by
      intro p hp
      obtain ⟨p1, p2⟩ := memF.mp hp
      rw [← cardle hA p1]
      congr 1
      ext r
      simp only [mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨(memF.mp h1).1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨memF.mpr ⟨h1, lt_of_le_of_lt h2 p2⟩, h2⟩
    have step : ∀ p ∈ F, ∀ p' ∈ F, ∀ r ∈ F, ∀ r' ∈ F, Disjoint p p' → Disjoint r r' → s.Low ((A \ p) \ p') →
        ∀ g ∈ F, g ⊆ p → g ⊆ r → ∀ g' ∈ F, g' ⊆ p' → g' ⊆ r' → r ⊆ p := by
      intro p hp p' hp' r hr r' hr' dp dr hL g hg gp gr g' hg' gp' gr'
      obtain ⟨v, hv⟩ := s.pne hA (memF.mp hg).1
      obtain ⟨v', hv'⟩ := s.pne hA (memF.mp hg').1
      rcases lamF p hp r hr with h | h | h
      · by_contra hne
        obtain ⟨w, hw, hw'⟩ := not_subset.mp hne
        have dis : Disjoint r p' := by
          rcases lamF r hr p' hp' with h1 | h1 | h1
          · exact absurd (h1 (gr hv)) (disjoint_left.mp dp (gp hv))
          · exact absurd (gr' hv') (disjoint_left.mp dr (h1 (gp' hv')))
          · exact h1
        obtain ⟨p1, p2⟩ := memF.mp hp
        obtain ⟨p3, p4⟩ := memF.mp hp'
        obtain ⟨r1, r2⟩ := memF.mp hr
        obtain ⟨hpp, hYM⟩ := midF p hp p' hp' dp
        refine not_low hA (T_mid hA p1 p3 hpp) (sdiff_subset.trans sdiff_subset) r1 hw
          (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(s.sub hA r1).1 hw, hw'⟩, disjoint_left.mp dis hw⟩)
          (hYM hy) (fun h' => hy'.2 (r2.1 h')) ?_ hL
        have : r ∩ ((A \ p) \ p') = r \ p := by
          ext x; simp only [mem_inter, mem_sdiff]
          exact ⟨fun h => ⟨h.1, h.2.1.2⟩, fun h => ⟨h.1, ⟨(s.sub hA r1).1 h.1, h.2⟩, disjoint_left.mp dis h.1⟩⟩
        rw [this, Nat.even_iff]
        have := card_sdiff_add_card_eq_card h
        have := hodd p p1
        have := hodd r r1
        omega
      · exact h
      · exact absurd (gr hv) (disjoint_left.mp h (gp hv))
    have e2 : ∑ z ∈ E, z.1.card * z.2.card ≤ D.card := by
      have h1 : (E.biUnion fun z => (F.filter (· ⊆ z.1)) ×ˢ (F.filter (· ⊆ z.2))).card = ∑ z ∈ E, z.1.card * z.2.card := by
        rw [card_biUnion]
        · refine sum_congr rfl fun z hz => ?_
          obtain ⟨h1, h2⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hz).1).1
          rw [card_product, cb _ h1, cb _ h2]
        · intro z hz z' hz' hne
          rw [Function.onFun, disjoint_left]
          rintro ⟨g, g'⟩ h1 h2
          refine hne ?_
          obtain ⟨hz1, hzL⟩ := mem_filter.mp hz
          obtain ⟨hz1, hzD⟩ := mem_filter.mp hz1
          obtain ⟨z1, z2⟩ := mem_product.mp hz1
          obtain ⟨hz1', hzL'⟩ := mem_filter.mp hz'
          obtain ⟨hz1', hzD'⟩ := mem_filter.mp hz1'
          obtain ⟨z1', z2'⟩ := mem_product.mp hz1'
          obtain ⟨a1, a2⟩ := mem_product.mp h1
          obtain ⟨b1, b2⟩ := mem_product.mp h2
          obtain ⟨a1, a3⟩ := mem_filter.mp a1
          obtain ⟨a2, a4⟩ := mem_filter.mp a2
          obtain ⟨_, b3⟩ := mem_filter.mp b1
          obtain ⟨_, b4⟩ := mem_filter.mp b2
          have sw : ∀ P Q : Finset V, s.Low ((A \ P) \ Q) → s.Low ((A \ Q) \ P) := by
            intro P Q h; rwa [sdiff_right_comm]
          refine Prod.ext (Subset.antisymm ?_ ?_) (Subset.antisymm ?_ ?_)
          · exact step _ z1' _ z2' _ z1 _ z2 hzD' hzD hzL' g a1 b3 a3 g' a2 b4 a4
          · exact step _ z1 _ z2 _ z1' _ z2' hzD hzD' hzL g a1 a3 b3 g' a2 a4 b4
          · exact step _ z2' _ z1' _ z2 _ z1 hzD'.symm hzD.symm (sw _ _ hzL') g' a2 b4 a4 g a1 b3 a3
          · exact step _ z2 _ z1 _ z2' _ z1' hzD.symm hzD'.symm (sw _ _ hzL) g' a2 a4 b4 g a1 a3 b3
      rw [← h1]
      refine card_le_card fun z hz => ?_
      obtain ⟨y, hy, hzy⟩ := mem_biUnion.mp hz
      obtain ⟨a1, a2⟩ := mem_product.mp hzy
      obtain ⟨a1, a3⟩ := mem_filter.mp a1
      obtain ⟨a2, a4⟩ := mem_filter.mp a2
      exact mem_filter.mpr ⟨mem_product.mpr ⟨a1, a2⟩,
        disjoint_of_subset_left a3 (disjoint_of_subset_right a4 (mem_filter.mp (mem_filter.mp hy).1).2)⟩
    have e2' : ∑ z ∈ E, (z.1.card:ℚ) * z.2.card ≤ D.card := by exact_mod_cast e2
    rw [e1]; linarith
  -- the exceptional nested pairs are paid by the pairs with the edge of `X`
  have hnest : ∀ p ∈ F, ∑ p' ∈ F, (if N p p' then β else 0) ≤ s.S (X \ p) := by
    intro p hp
    obtain ⟨p1, p2⟩ := memF.mp hp
    have hT := T_diff hA p1 hX p2
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hle : (F.filter (N p)).card ≤ 1 := by
      rw [card_le_one]
      intro q₁ h1 q₂ h2
      obtain ⟨h1, l1, w1⟩ := mem_filter.mp h1
      obtain ⟨h2, l2, w2⟩ := mem_filter.mp h2
      exact uniqNest hA hX p1 (memF.mp h1).1 (memF.mp h2).1 l1 l2 (memF.mp h1).2 (memF.mp h2).2 w1 w2
    rcases (F.filter (N p)).eq_empty_or_nonempty with he | ⟨q, hq⟩
    · rw [he]; simpa using nonneg hT
    · obtain ⟨h1, l1, w1⟩ := mem_filter.mp hq
      obtain ⟨q1, q2⟩ := memF.mp h1
      obtain ⟨v, hv, hv'⟩ := exists_of_ssubset l1
      obtain ⟨w, hw, hw'⟩ := exists_of_ssubset q2
      have hL : ¬ s.Low (X \ p) := by
        refine not_low hA hT (sdiff_subset.trans hXA.1) q1 hv (mem_sdiff.mpr ⟨q2.1 hv, hv'⟩)
          (mem_sdiff.mpr ⟨hw, fun h => hw' (l1.1 h)⟩) hw' ?_
        have : q ∩ (X \ p) = q \ p := by
          ext x; simp only [mem_inter, mem_sdiff]
          exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, q2.1 h.1, h.2⟩⟩
        rw [this]; exact w1.1
      have c1 := card_sdiff_add_card_eq_card p2.1
      have c2 := card_pos.mpr (s.pne hA p1)
      have o1 := hodd p p1
      have o2 := hodd X hX
      have c4 : ((X \ p).card:ℚ) + 2 ≤ A.card := by exact_mod_cast (by omega : (X \ p).card + 2 ≤ A.card)
      have := good IH hT (by omega) hL (k := n-3) (by linarith) (fun h => by
        exfalso
        rw [Nat.odd_iff] at h; omega) (fun _ => by linarith)
      have hle' : ((F.filter (N p)).card:ℚ) ≤ 1 := by exact_mod_cast hle
      have := mul_le_mul_of_nonneg_right hle' hβ0
      linarith
  have total := sum_le_sum fun p hp => sum_le_sum (key p hp)
  have hsum : ∑ p ∈ F, ∑ p' ∈ F, (β - (if p = p' then β else 0) - (if N p p' then β else 0) - (if N p' p then β else 0) + d * γ p p') =
      (x-1)*(x-1)*β - (x-1)*β - 2 * (∑ p ∈ F, ∑ p' ∈ F, (if N p p' then β else 0)) + d * ∑ p ∈ F, ∑ p' ∈ F, γ p p' := by
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
    have e1 : ∑ p ∈ F, ∑ p' ∈ F, β = (x-1)*(x-1)*β := by
      simp only [sum_const, nsmul_eq_mul]; rw [hFc]; ring
    have e2 : ∑ p ∈ F, ∑ p' ∈ F, (if p = p' then β else 0) = (x-1)*β := by
      have : ∀ p ∈ F, ∑ p' ∈ F, (if p = p' then β else 0) = β := fun p hp => by rw [sum_ite_eq, ite_eq_left hp]
      rw [sum_congr rfl this, sum_const, nsmul_eq_mul, hFc]
    rw [e1, e2, sum_comm (f := fun p p' => if N p' p then β else 0)]; ring
  have h9 := sum_le_sum hnest
  have h10 : 0 ≤ d * ∑ p ∈ F, ∑ p' ∈ F, γ p p' := mul_nonneg hd0 hγ
  have h11 : (x-1)*(x-2)*β = (x-1)*(x-1)*β - (x-1)*β := by ring
  rw [h11]
  rw [hsum] at total
  linarith

lemma stepQ' (hA : s.T A) (hl : s.Low A) (hX : X ∈ s.sd A) (IH : s.Below A.card) :
    B X.card (A.card - X.card) ≤ s.S A := by
  have h0 := nonneg hA
  have hXA := s.sub hA hX
  have cX := card_lt_card hXA
  have cX0 := card_pos.mpr (s.pne hA hX)
  have cY := card_sdiff_add_card_eq_card hXA.1
  have hY := s.compl hA hX
  have o1 : X.card % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp (hl.2 X hX))
  have o2 : (A \ X).card % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp (hl.2 _ hY))
  have cY' : ((A \ X).card:ℚ) = A.card - X.card := by
    have : ((A \ X).card:ℚ) + X.card = A.card := by exact_mod_cast cY
    linarith
  by_cases h1 : X.card = 1
  · rw [B, h1]; simpa using h0
  by_cases h2 : (A \ X).card = 1
  · rw [B, ← cY', h2]; simpa using h0
  have hx3 : 3 ≤ X.card := by omega
  have hy3 : 3 ≤ (A \ X).card := by omega
  have p1 := qpPart hA hl hX hx3 IH
  have p2 := qpPart hA hl hY hy3 IH
  have hd := dec hA hX
  have cross : ∑ p ∈ s.fam A X, ∑ q ∈ s.fam A (A \ X), 1/((A.card:ℚ) - 3) ≤
      ∑ p ∈ s.fam A X, ∑ q ∈ s.fam A (A \ X), s.S ((A \ p) \ q) := by
    refine sum_le_sum fun p hp => sum_le_sum fun q hq => ?_
    obtain ⟨a1, a2⟩ := mem_fam.mp hp
    obtain ⟨b1, b2⟩ := mem_fam.mp hq
    obtain ⟨v, hv, hv'⟩ := exists_of_ssubset a2
    obtain ⟨w, hw, hw'⟩ := exists_of_ssubset b2
    have hw2 := mem_sdiff.mp hw
    have hpq : q ⊂ A \ p := lt_of_lt_of_le b2 (sdiff_subset_sdiff Subset.rfl a2.1)
    have hT := T_mid hA a1 b1 hpq
    have c0 := cardmid (s.sub hA a1) hpq
    have c1 := card_pos.mpr (s.pne hA a1)
    have c2 := card_pos.mpr (s.pne hA b1)
    have q1 : p.card % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp (hl.2 p a1))
    have q2 : q.card % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp (hl.2 q b1))
    have hL : ¬ s.Low ((A \ p) \ q) := by
      refine not_low hA hT (sdiff_subset.trans sdiff_subset) hX hv
        (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hXA.1 hv, hv'⟩, fun h => (mem_sdiff.mp (b2.1 h)).2 hv⟩)
        (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hw2.1, fun h => hw2.2 (a2.1 h)⟩, hw'⟩) hw2.2 ?_
      have : X ∩ ((A \ p) \ q) = X \ p := by
        ext x; simp only [mem_inter, mem_sdiff]
        exact ⟨fun h => ⟨h.1, h.2.1.2⟩, fun h => ⟨h.1, ⟨hXA.1 h.1, h.2⟩, fun h' => (mem_sdiff.mp (b2.1 h')).2 h.1⟩⟩
      rw [this, Nat.even_iff]
      have := card_sdiff_add_card_eq_card a2.1
      omega
    have c0' : (((A \ p) \ q).card:ℚ) + 2 ≤ A.card := by exact_mod_cast (by omega : ((A \ p) \ q).card + 2 ≤ A.card)
    have hn : (6:ℚ) ≤ A.card := by exact_mod_cast (by omega : 6 ≤ A.card)
    refine good IH hT (by omega) hL (by linarith) (fun h => ?_) (fun _ => by linarith)
    exfalso
    have := hl.1
    rw [Nat.odd_iff] at h; rw [Nat.even_iff] at this; omega
  simp only [sum_const, nsmul_eq_mul] at cross
  rw [card_fam hA hX, card_fam hA hY] at cross
  have ey : (A.card:ℚ) - (A \ X).card = X.card := by linarith
  rw [ey] at p2
  obtain ⟨x, hx⟩ : ∃ x : ℚ, x = X.card := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℚ, y = (A \ X).card := ⟨_, rfl⟩
  have en : (A.card:ℚ) = x + y := by rw [hx, hy]; linarith
  have hx3' : (3:ℚ) ≤ x := by rw [hx]; exact_mod_cast hx3
  have hy3' : (3:ℚ) ≤ y := by rw [hy]; exact_mod_cast hy3
  rw [← hx, ← hy] at cross p2
  rw [← hx] at p1 ⊢
  rw [en] at cross hd p1 ⊢
  have ez : x + y - x = y := by ring
  rw [ez] at p1 ⊢
  have main : (x+y)*(x+y-1)*B x y ≤ (x+y)*(x+y-1)*s.S A := by
    rw [hd]
    have e : (x+y)*(x+y-1)*B x y = (x-1)*(x-2)*B (x-2) y + (y-1)*(y-2)*B (y-2) x + 2*((x-1)*((y-1)*(1/(x+y-3)))) := by
      have a1 : x ≠ 0 := by linarith
      have a2 : y ≠ 0 := by linarith
      have a3 : x - 2 ≠ 0 := by intro h; linarith
      have a4 : y - 2 ≠ 0 := by intro h; linarith
      have a5 : x + y - 1 ≠ 0 := by intro h; linarith
      have a6 : x + y - 3 ≠ 0 := by intro h; linarith
      have b1 : x - 2 + y - 1 = x + y - 3 := by ring
      have b2 : y - 2 + x - 1 = x + y - 3 := by ring
      rw [B, B, B, b1, b2]
      field_simp
      ring
    rw [e]; linarith
  exact le_of_mul_le_mul_left main (mul_pos (by linarith) (by linarith))

/-! ### The step for even trees with an even edge -/

/-- two disjoint sides do not fill a side -/
lemma no3 (hA : s.T A) (hZ : Z ∈ s.sd A) (hP : P ∈ s.fam A Z) (hQ : Q ∈ s.fam A Z) (hd : Disjoint P Q) :
    P.card + Q.card + 1 ≤ Z.card := by
  obtain ⟨p1, p2⟩ := mem_fam.mp hP
  obtain ⟨q1, q2⟩ := mem_fam.mp hQ
  have hne : P ≠ Q := by
    rintro rfl
    obtain ⟨v, hv⟩ := s.pne hA p1
    exact disjoint_left.mp hd hv hv
  have hf := famcard hA hZ {P, Q} (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact ⟨p1, p2⟩
    · rw [mem_singleton.mp hq]; exact ⟨q1, q2⟩) (by
    intro q hq q' hq' hn
    simp only [mem_insert, mem_singleton] at hq hq'
    rcases hq with rfl | rfl <;> rcases hq' with rfl | rfl
    · exact absurd rfl hn
    · exact hd
    · exact hd.symm
    · exact absurd rfl hn)
  rwa [sum_pair hne] at hf

open Classical in
/-- sides in `Z` with no exceptional side above them -/
noncomputable def bu (s : Sys V) (A Z : Finset V) : Finset (Finset V) :=
  (s.fam A Z).filter fun p => ∀ p' ∈ s.fam A Z, p ⊂ p' → ¬ s.Low (p' \ p)

open Classical in
/-- sides in `Z` that leave no even edge in `Z` -/
noncomputable def zs (s : Sys V) (A Z : Finset V) : Finset (Finset V) := (s.fam A Z).filter fun q => s.Low (Z \ q)

open Classical in
/-- odd sides in `Z` with only even sides above them -/
noncomputable def ws (s : Sys V) (A Z : Finset V) : Finset (Finset V) :=
  (s.fam A Z).filter fun q => Odd q.card ∧ ∀ q' ∈ s.fam A Z, q ⊂ q' → Even q'.card

lemma zs_above (hA : s.T A) (hZ : Z ∈ s.sd A) (hq : Q ∈ s.zs A Z) (hP : P ∈ s.fam A Z) (h : Q ⊂ P) : ¬ Even (P \ Q).card := by
  classical
  obtain ⟨h1, hL⟩ := mem_filter.mp hq
  obtain ⟨q1, q2⟩ := mem_fam.mp h1
  obtain ⟨p1, p2⟩ := mem_fam.mp hP
  intro he
  obtain ⟨v, hv, hv'⟩ := exists_of_ssubset h
  obtain ⟨w, hw, hw'⟩ := exists_of_ssubset p2
  refine not_low hA (T_diff hA q1 hZ q2) (sdiff_subset.trans (s.sub hA hZ).1) p1 hv (mem_sdiff.mpr ⟨p2.1 hv, hv'⟩)
    (mem_sdiff.mpr ⟨hw, fun h' => hw' (h.1 h')⟩) hw' ?_ hL
  have : P ∩ (Z \ Q) = P \ Q := by
    ext x; simp only [mem_inter, mem_sdiff]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, p2.1 h.1, h.2⟩⟩
  rwa [this]

lemma zs_even (hZe : Even Z.card) (hq : Q ∈ s.zs A Z) : Even Q.card := by
  classical
  obtain ⟨h1, hL⟩ := mem_filter.mp hq
  have h2 := hL.1
  have := card_sdiff_add_card_eq_card (mem_fam.mp h1).2.1
  rw [Nat.even_iff] at *; omega

lemma zs_uniq (hA : s.T A) (hZ : Z ∈ s.sd A) (hZe : Even Z.card) (hP : P ∈ s.zs A Z) (hQ : Q ∈ s.zs A Z) : P = Q := by
  classical
  obtain ⟨h1, hL⟩ := mem_filter.mp hP
  obtain ⟨h2, hL'⟩ := mem_filter.mp hQ
  obtain ⟨p1, p2⟩ := mem_fam.mp h1
  obtain ⟨q1, q2⟩ := mem_fam.mp h2
  have e : A \ (A \ Z) = Z := Finset.sdiff_sdiff_eq_self (s.sub hA hZ).1
  exact uniqLow hA (s.compl hA hZ) (by rwa [e]) p1 q1 (by rwa [e]) (by rwa [e]) (by rwa [e]) (by rwa [e])

lemma nestPart (hA : s.T A) (he : Even A.card) (hZ : Z ∈ s.sd A) (hZe : Even Z.card) (IH : s.Below A.card) :
    (1/((A.card:ℚ)-3)) * ((Z.card:ℚ)-1) * (Z.card-2) - 2 * (1/((A.card:ℚ)-3)) * ((Z.card:ℚ) - 1 - (s.bu A Z).card) +
      2 * ∑ q ∈ s.zs A Z, ((Z.card:ℚ) - 1 - q.card) * (1/((A.card:ℚ) - q.card - 1) - 1/((A.card:ℚ)-3)) ≤
      ∑ p ∈ s.fam A Z, ∑ p' ∈ s.fam A Z, s.h A p p' := by
  classical
  have hZA := s.sub hA hZ
  have cZ := card_lt_card hZA
  have hY := s.compl hA hZ
  obtain ⟨y, hy⟩ := s.pne hA hY
  have hy' := mem_sdiff.mp hy
  have cY := card_sdiff_add_card_eq_card hZA.1
  have cY0 := card_pos.mpr (s.pne hA hY)
  have cZ0 := card_pos.mpr (s.pne hA hZ)
  have hn4 : 4 ≤ A.card := by rw [Nat.even_iff] at he hZe; omega
  obtain ⟨n, hn⟩ : ∃ n : ℚ, n = A.card := ⟨_, rfl⟩
  have hn4' : (4:ℚ) ≤ n := by rw [hn]; exact_mod_cast hn4
  rw [← hn]
  obtain ⟨w, hw⟩ : ∃ w, w = 1/(n-3) := ⟨_, rfl⟩
  rw [← hw]
  have hw0 : 0 ≤ w := by rw [hw]; exact div_nonneg zero_le_one (by linarith)
  let F := s.fam A Z
  let g : Finset V → ℚ := fun q => 1/(n - q.card - 1) - w
  let N : Finset V → Finset V → Prop := fun p p' => p ⊂ p' ∧ s.Low (p' \ p)
  let K : Finset V → Finset V → Prop := fun p p' => p ∈ s.zs A Z ∧ ¬ p' ⊆ p
  have nestlb : ∀ p ∈ F, ∀ p' ∈ F, p ⊂ p' → w - (if N p p' then w else 0) + (if K p p' then g p else 0) ≤ s.S (p' \ p) := by
    intro p hp p' hp' hpp
    obtain ⟨p1, p2⟩ := mem_fam.mp hp
    obtain ⟨p3, p4⟩ := mem_fam.mp hp'
    have hT := T_diff hA p1 p3 hpp
    have c1 := card_sdiff_add_card_eq_card hpp.1
    have c2 := card_pos.mpr (s.pne hA p1)
    have c3 := card_lt_card p4
    have c1' : ((p' \ p).card:ℚ) + p.card = p'.card := by exact_mod_cast c1
    have c3' : (p'.card:ℚ) + 2 ≤ n := by rw [hn]; exact_mod_cast (by omega : p'.card + 2 ≤ A.card)
    have c2' : (1:ℚ) ≤ p.card := by exact_mod_cast c2
    have c5 : (1:ℚ) ≤ (p' \ p).card := by exact_mod_cast card_pos.mpr (s.ne hT)
    by_cases hK : p ∈ s.zs A Z
    · have hne := zs_above hA hZ hK hp' hpp
      have hL : ¬ s.Low (p' \ p) := fun h => hne h.1
      rw [ite_eq_right (show ¬ N p p' from fun h => hL h.2), ite_eq_left (show K p p' from ⟨hK, hpp.2⟩)]
      have := good IH hT (by omega) hL (k := n - p.card - 1) (by linarith) (fun _ => by linarith) (fun _ => by linarith)
      show w - 0 + (1/(n - p.card - 1) - w) ≤ _
      linarith
    · rw [ite_eq_right (show ¬ K p p' from fun h => hK h.1)]
      by_cases hN : s.Low (p' \ p)
      · rw [ite_eq_left (show N p p' from ⟨hpp, hN⟩)]
        have := nonneg hT; linarith
      · rw [ite_eq_right (show ¬ N p p' from fun h => hN h.2)]
        have := good IH hT (by omega) hN (k := n-3) (by linarith) (fun _ => by linarith) (fun _ => by linarith)
        linarith
  have key : ∀ p ∈ F, ∀ p' ∈ F, w - (if p = p' then w else 0) - (if N p p' then w else 0) - (if N p' p then w else 0) +
      (if K p p' then g p else 0) + (if K p' p then g p' else 0) ≤ s.h A p p' := by
    intro p hp p' hp'
    obtain ⟨p1, p2⟩ := mem_fam.mp hp
    obtain ⟨p3, p4⟩ := mem_fam.mp hp'
    by_cases e : p = p'
    · subst e
      have h1 : ¬ N p p := fun h => h.1.ne rfl
      have h2 : ¬ K p p := fun h => h.2 Subset.rfl
      rw [ite_eq_left rfl, ite_eq_right h1, ite_eq_right h2, h_self]; linarith
    rw [ite_eq_right e]
    by_cases h3 : p ⊆ p'
    · have h3' : p ⊂ p' := Finset.ssubset_iff_subset_ne.mpr ⟨h3, e⟩
      rw [ite_eq_right (show ¬ N p' p from fun h => h.1.2 h3), ite_eq_right (show ¬ K p' p from fun h => h.2 h3), h_sub h3']
      have := nestlb p hp p' hp' h3'; linarith
    by_cases h4 : p' ⊆ p
    · have h4' : p' ⊂ p := Finset.ssubset_iff_subset_ne.mpr ⟨h4, Ne.symm e⟩
      rw [ite_eq_right (show ¬ N p p' from fun h => h.1.2 h4), ite_eq_right (show ¬ K p p' from fun h => h.2 h4), h_sup h4']
      have := nestlb p' hp' p hp h4'; linarith
    have hdis : Disjoint p p' := ((laminar hA hZ hp hp').resolve_left h3).resolve_left h4
    obtain ⟨hpp, hYM⟩ := disj_mid hA hZ hp hp' hdis
    have hn3 := no3 hA hZ hp hp' hdis
    have hT := T_mid hA p1 p3 hpp
    have c0 := cardmid (s.sub hA p1) hpp
    have c1 := card_pos.mpr (s.pne hA p1)
    have c2 := card_pos.mpr (s.pne hA p3)
    have c0' : (((A \ p) \ p').card:ℚ) + p.card + p'.card = n := by rw [hn]; exact_mod_cast c0
    have c1' : (1:ℚ) ≤ p.card := by exact_mod_cast c1
    have c2' : (1:ℚ) ≤ p'.card := by exact_mod_cast c2
    have c5 : (1:ℚ) ≤ ((A \ p) \ p').card := by exact_mod_cast card_pos.mpr (s.ne hT)
    have cu : (p ∪ p').card = p.card + p'.card := card_union_of_disjoint hdis
    have cs := card_sdiff_add_card_eq_card (union_subset p2.1 p4.1)
    obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < (Z \ (p ∪ p')).card)
    obtain ⟨hz1, hz2⟩ := mem_sdiff.mp hz
    have hL : ¬ s.Low ((A \ p) \ p') := by
      refine not_low hA hT (sdiff_subset.trans sdiff_subset) hY hy (hYM hy)
        (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hZA.1 hz1, fun h => hz2 (mem_union_left _ h)⟩, fun h => hz2 (mem_union_right _ h)⟩)
        (fun h => (mem_sdiff.mp h).2 hz1) ?_
      rw [inter_eq_left.mpr hYM]
      rw [Nat.even_iff] at he hZe ⊢; omega
    rw [ite_eq_right (show ¬ N p p' from fun h => h3 h.1.1), ite_eq_right (show ¬ N p' p from fun h => h4 h.1.1),
      h_disj (s.pne hA p1) (s.pne hA p3) hdis]
    by_cases k1 : p ∈ s.zs A Z
    · have k2 : p' ∉ s.zs A Z := fun h => e (zs_uniq hA hZ hZe k1 h)
      rw [ite_eq_left (show K p p' from ⟨k1, h4⟩), ite_eq_right (show ¬ K p' p from fun h => k2 h.1)]
      have := good IH hT (by omega) hL (k := n - p.card - 1) (by linarith) (fun _ => by linarith) (fun _ => by linarith)
      show w - 0 - 0 - 0 + (1/(n - p.card - 1) - w) + 0 ≤ _
      linarith
    rw [ite_eq_right (show ¬ K p p' from fun h => k1 h.1)]
    by_cases k2 : p' ∈ s.zs A Z
    · rw [ite_eq_left (show K p' p from ⟨k2, h3⟩)]
      have := good IH hT (by omega) hL (k := n - p'.card - 1) (by linarith) (fun _ => by linarith) (fun _ => by linarith)
      show w - 0 - 0 - 0 + 0 + (1/(n - p'.card - 1) - w) ≤ _
      linarith
    · rw [ite_eq_right (show ¬ K p' p from fun h => k2 h.1)]
      have := good IH hT (by omega) hL (k := n - 3) (by linarith) (fun h => by
        have : ((A \ p) \ p').card + 3 ≤ A.card := by
          rw [Nat.odd_iff] at h; rw [Nat.even_iff] at he; omega
        have : (((A \ p) \ p').card:ℚ) + 3 ≤ n := by rw [hn]; exact_mod_cast this
        linarith) (fun _ => by linarith)
      linarith
  have hFc : (F.card:ℚ) = Z.card - 1 := card_fam hA hZ
  have total := sum_le_sum fun p hp => sum_le_sum (key p hp)
  refine le_trans ?_ total
  simp only [sum_add_distrib, sum_sub_distrib]
  have e1 : ∑ p ∈ F, ∑ p' ∈ F, w = (Z.card-1)*(Z.card-1)*w := by
    simp only [sum_const, nsmul_eq_mul]; rw [hFc]; ring
  have e2 : ∑ p ∈ F, ∑ p' ∈ F, (if p = p' then w else 0) = (Z.card-1)*w := by
    have : ∀ p ∈ F, ∑ p' ∈ F, (if p = p' then w else 0) = w := fun p hp => by rw [sum_ite_eq, ite_eq_left hp]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, hFc]
  have e3 : ∑ p ∈ F, ∑ p' ∈ F, (if K p p' then g p else 0) = ∑ q ∈ s.zs A Z, ((Z.card:ℚ) - 1 - q.card) * g q := by
    have h1 : ∀ p ∈ F, ∑ p' ∈ F, (if K p p' then g p else 0) = if s.Low (Z \ p) then ((Z.card:ℚ) - 1 - p.card) * g p else 0 := by
      intro p hp
      by_cases h : s.Low (Z \ p)
      · have hz : p ∈ s.zs A Z := mem_filter.mpr ⟨hp, h⟩
        rw [ite_eq_left h, ← sum_filter, sum_const, nsmul_eq_mul]
        congr 1
        have h2 : F.filter (K p) = F.filter (fun p' => ¬ p' ⊆ p) :=
          filter_congr fun p' _ => ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩
        have h3 : (F.filter (· ⊆ p)).card = p.card := by
          rw [← cardle hA (mem_fam.mp hp).1]
          congr 1
          ext r
          simp only [mem_filter]
          exact ⟨fun h => ⟨(mem_fam.mp h.1).1, h.2⟩, fun h => ⟨mem_fam.mpr ⟨h.1, lt_of_le_of_lt h.2 (mem_fam.mp hp).2⟩, h.2⟩⟩
        have h4 : ((F.filter (· ⊆ p)).card:ℚ) + (F.filter (fun p' => ¬ p' ⊆ p)).card = F.card := by
          exact_mod_cast card_filter_add_card_filter_not (s := F) (· ⊆ p)
        rw [h2, ← hFc, ← h4, h3]; ring
      · rw [ite_eq_right h]
        exact sum_eq_zero fun p' _ => ite_eq_right fun hK : K p p' => h (mem_filter.mp hK.1).2
    rw [sum_congr rfl h1, ← sum_filter]; rfl
  have e4 : ∑ p ∈ F, ∑ p' ∈ F, (if N p p' then w else 0) ≤ w * ((Z.card:ℚ) - 1 - (s.bu A Z).card) := by
    have h1 : ∀ p ∈ F, ∑ p' ∈ F, (if N p p' then w else 0) ≤ w - if (∀ p' ∈ s.fam A Z, p ⊂ p' → ¬ s.Low (p' \ p)) then w else 0 := by
      intro p hp
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      by_cases h : ∀ p' ∈ s.fam A Z, p ⊂ p' → ¬ s.Low (p' \ p)
      · rw [ite_eq_left h, filter_eq_empty_iff.mpr (fun p' hp' hN => h p' hp' hN.1 hN.2)]; simp
      · rw [ite_eq_right h]
        have hle : (F.filter (N p)).card ≤ 1 := by
          rw [card_le_one]
          intro q₁ h1 q₂ h2
          obtain ⟨h1, l1, w1⟩ := mem_filter.mp h1
          obtain ⟨h2, l2, w2⟩ := mem_filter.mp h2
          exact uniqNest hA hZ (mem_fam.mp hp).1 (mem_fam.mp h1).1 (mem_fam.mp h2).1 l1 l2 (mem_fam.mp h1).2 (mem_fam.mp h2).2 w1 w2
        have hle' : ((F.filter (N p)).card:ℚ) ≤ 1 := by exact_mod_cast hle
        have := mul_le_mul_of_nonneg_right hle' hw0
        linarith
    refine (sum_le_sum h1).trans (le_of_eq ?_)
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hFc, ← sum_filter, sum_const, nsmul_eq_mul]
    show _ - ((s.bu A Z).card:ℚ) * w = _
    ring
  rw [e1, e2, sum_comm (f := fun p p' => if N p' p then w else 0), sum_comm (f := fun p p' => if K p' p then g p' else 0), e3]
  have e5 : ∑ q ∈ s.zs A Z, ((Z.card:ℚ) - 1 - q.card) * (1/(n - q.card - 1) - w) = ∑ q ∈ s.zs A Z, ((Z.card:ℚ) - 1 - q.card) * g q := rfl
  rw [e5]
  linarith

lemma ws_disj (hA : s.T A) (hZ : Z ∈ s.sd A) (hP : P ∈ s.ws A Z) (hQ : Q ∈ s.ws A Z) (h : P ≠ Q) : Disjoint P Q := by
  classical
  obtain ⟨h1, o1, a1⟩ := mem_filter.mp hP
  obtain ⟨h2, o2, a2⟩ := mem_filter.mp hQ
  rcases laminar hA hZ h1 h2 with h3 | h3 | h3
  · exact absurd (a1 Q h2 (Finset.ssubset_iff_subset_ne.mpr ⟨h3, h⟩)) (Nat.not_even_iff_odd.mpr o2)
  · exact absurd (a2 P h1 (Finset.ssubset_iff_subset_ne.mpr ⟨h3, h.symm⟩)) (Nat.not_even_iff_odd.mpr o1)
  · exact h3

lemma ws_sum (hA : s.T A) (hZ : Z ∈ s.sd A) (hZ2 : 2 ≤ Z.card) :
    ((s.ws A Z).card:ℚ) / (Z.card - 1) ≤ ∑ q ∈ s.ws A Z, 1/((Z.card:ℚ) - q.card) ∧
    ∑ q ∈ s.ws A Z, 1/((Z.card:ℚ) - q.card) ≤ 1 := by
  classical
  have hz : (2:ℚ) ≤ Z.card := by exact_mod_cast hZ2
  have hq : ∀ q ∈ s.ws A Z, (1:ℚ) ≤ q.card ∧ (q.card:ℚ) + 1 ≤ Z.card := by
    intro q hq
    obtain ⟨q1, q2⟩ := mem_fam.mp (mem_filter.mp hq).1
    exact ⟨by exact_mod_cast card_pos.mpr (s.pne hA q1), by exact_mod_cast card_lt_card q2⟩
  constructor
  · have : ((s.ws A Z).card:ℚ) / (Z.card - 1) = ∑ q ∈ s.ws A Z, 1/((Z.card:ℚ) - 1) := by
      rw [sum_const, nsmul_eq_mul]; ring
    rw [this]
    refine sum_le_sum fun q h => ?_
    obtain ⟨h1, h2⟩ := hq q h
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · have hf := famcard hA hZ (s.ws A Z) (fun q h => mem_fam.mp (mem_filter.mp h).1) (fun q h q' h' hn => ws_disj hA hZ h h' hn)
    have hf' : ∑ q ∈ s.ws A Z, (q.card:ℚ) + 1 ≤ Z.card := by exact_mod_cast hf
    have h1 : ∑ q ∈ s.ws A Z, 1/((Z.card:ℚ) - q.card) ≤ ∑ q ∈ s.ws A Z, (q.card:ℚ) * (1/((Z.card:ℚ) - 1)) := by
      refine sum_le_sum fun q h => ?_
      obtain ⟨h1, h2⟩ := hq q h
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
    refine h1.trans ?_
    rw [← sum_mul, mul_one_div, div_le_one (by linarith)]
    linarith

lemma ws_zs_bu (hA : s.T A) (hZ : Z ∈ s.sd A) (hZe : Even Z.card) : (s.ws A Z).card + (s.zs A Z).card ≤ (s.bu A Z).card := by
  classical
  have hd : Disjoint (s.ws A Z) (s.zs A Z) := by
    rw [disjoint_left]
    intro q h1 h2
    exact (Nat.not_even_iff_odd.mpr (mem_filter.mp h1).2.1) (zs_even hZe h2)
  rw [← card_union_of_disjoint hd]
  refine card_le_card fun q hq => ?_
  rcases mem_union.mp hq with h | h
  · obtain ⟨h1, o1, a1⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨h1, fun q' h2 h3 hL => ?_⟩
    have e1 := a1 q' h2 h3
    have e2 := hL.1
    have := card_sdiff_add_card_eq_card h3.1
    rw [Nat.even_iff] at e1 e2; rw [Nat.odd_iff] at o1; omega
  · exact mem_filter.mpr ⟨(mem_filter.mp h).1, fun q' h2 h3 hL => zs_above hA hZ h h2 h3 hL.1⟩

lemma rootPart (hA : s.T A) (hZ : Z ∈ s.sd A) (hZe : Even Z.card) (IH : s.Below A.card) :
    ∑ q ∈ s.ws A Z, 1/((Z.card:ℚ) - q.card) + ((Z.card:ℚ) - 1 - (s.ws A Z).card - (s.zs A Z).card) * (1/((Z.card:ℚ) - 1)) ≤
      ∑ q ∈ s.fam A Z, s.S (Z \ q) := by
  classical
  have cZ := card_lt_card (s.sub hA hZ)
  have cZ0 := card_pos.mpr (s.pne hA hZ)
  have hZ2 : 2 ≤ Z.card := by rw [Nat.even_iff] at hZe; omega
  have hz : (2:ℚ) ≤ Z.card := by exact_mod_cast hZ2
  obtain ⟨c, hc⟩ : ∃ c, c = 1/((Z.card:ℚ) - 1) := ⟨_, rfl⟩
  have hd : ∀ q, q ∈ s.ws A Z → q ∉ s.zs A Z := fun q h1 h2 =>
    (Nat.not_even_iff_odd.mpr (mem_filter.mp h1).2.1) (zs_even hZe h2)
  have key : ∀ q ∈ s.fam A Z, c + (if q ∈ s.ws A Z then 1/((Z.card:ℚ) - q.card) - c else 0) - (if q ∈ s.zs A Z then c else 0) ≤ s.S (Z \ q) := by
    intro q hq
    obtain ⟨q1, q2⟩ := mem_fam.mp hq
    have hT := T_diff hA q1 hZ q2
    have c1 := card_sdiff_add_card_eq_card q2.1
    have c2 := card_pos.mpr (s.pne hA q1)
    have c3 := card_pos.mpr (s.ne hT)
    have c1' : ((Z \ q).card:ℚ) + q.card = Z.card := by exact_mod_cast c1
    have c2' : (1:ℚ) ≤ q.card := by exact_mod_cast c2
    have c3' : (1:ℚ) ≤ (Z \ q).card := by exact_mod_cast c3
    by_cases h1 : q ∈ s.ws A Z
    · rw [ite_eq_left h1, ite_eq_right (hd q h1)]
      have o := (mem_filter.mp h1).2.1
      have hL : ¬ s.Low (Z \ q) := fun h => by
        have := h.1
        rw [Nat.even_iff] at this hZe; rw [Nat.odd_iff] at o; omega
      have := good IH hT (by omega) hL (k := (Z.card:ℚ) - q.card) (by linarith) (fun _ => by linarith) (fun _ => by linarith)
      linarith
    · rw [ite_eq_right h1]
      by_cases h2 : q ∈ s.zs A Z
      · rw [ite_eq_left h2]
        have := nonneg hT; linarith
      · rw [ite_eq_right h2]
        have hL : ¬ s.Low (Z \ q) := fun h => h2 (mem_filter.mpr ⟨hq, h⟩)
        have := good IH hT (by omega) hL (k := (Z.card:ℚ) - 1) (by linarith) (fun _ => by linarith) (fun _ => by linarith)
        rw [hc]; linarith
  refine le_trans (le_of_eq ?_) (sum_le_sum key)
  have f1 : (s.fam A Z).filter (· ∈ s.ws A Z) = s.ws A Z := by
    ext q; rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(mem_filter.mp h).1, h⟩⟩
  have f2 : (s.fam A Z).filter (· ∈ s.zs A Z) = s.zs A Z := by
    ext q; rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(mem_filter.mp h).1, h⟩⟩
  rw [sum_sub_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, f1, f2, sum_sub_distrib]
  simp only [sum_const, nsmul_eq_mul]
  rw [card_fam hA hZ, ← hc]; ring

lemma low_ws (hA : s.T A) (hZ : Z ∈ s.sd A) (hP : P ∈ s.fam A Z) (hQ : Q ∈ s.fam A (A \ Z)) (ho : Odd P.card)
    (hL : s.Low ((A \ P) \ Q)) : P ∈ s.ws A Z := by
  classical
  refine mem_filter.mpr ⟨hP, ho, fun P' hP' h => ?_⟩
  by_contra hodd
  obtain ⟨p1, p2⟩ := mem_fam.mp hP
  obtain ⟨r1, r2⟩ := mem_fam.mp hP'
  obtain ⟨q1, q2⟩ := mem_fam.mp hQ
  obtain ⟨v, hv, hv'⟩ := exists_of_ssubset h
  obtain ⟨w, hw, hw'⟩ := exists_of_ssubset q2
  have hw2 := mem_sdiff.mp hw
  have hpq : Q ⊂ A \ P := lt_of_lt_of_le q2 (sdiff_subset_sdiff Subset.rfl p2.1)
  have hdis : ∀ x ∈ P', x ∉ Q := fun x hx hx' => (mem_sdiff.mp (q2.1 hx')).2 (r2.1 hx)
  refine not_low hA (T_mid hA p1 q1 hpq) (sdiff_subset.trans sdiff_subset) r1 hv
    (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(s.sub hA r1).1 hv, hv'⟩, hdis v hv⟩)
    (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hw2.1, fun h => hw2.2 (p2.1 h)⟩, hw'⟩) (fun h => hw2.2 (r2.1 h)) ?_ hL
  have : P' ∩ ((A \ P) \ Q) = P' \ P := by
    ext x; simp only [mem_inter, mem_sdiff]
    exact ⟨fun h => ⟨h.1, h.2.1.2⟩, fun h => ⟨h.1, ⟨(s.sub hA r1).1 h.1, h.2⟩, hdis x h.1⟩⟩
  rw [this]
  have := card_sdiff_add_card_eq_card h.1
  have h3 := Nat.not_even_iff_odd.mp hodd
  rw [Nat.odd_iff] at ho h3; rw [Nat.even_iff]; omega

lemma crossPart (hA : s.T A) (he : Even A.card) (hX : X ∈ s.sd A) (hXe : Even X.card) (hodd : ∀ p ∈ s.fam A X, Odd p.card)
    (IH : s.Below A.card) :
    ((X.card:ℚ) - 1) * (((A \ X).card:ℚ) - 1) * (1/((A.card:ℚ)-3)) +
      ((X.card:ℚ) - 1) * ∑ q ∈ s.zs A (A \ X), (1/((A.card:ℚ) - q.card - 1) - 1/((A.card:ℚ)-3)) -
      (∑ p ∈ s.ws A X, 1/((X.card:ℚ) - p.card)) * (∑ q ∈ s.ws A (A \ X), 1/(((A \ X).card:ℚ) - q.card)) ≤
      ∑ p ∈ s.fam A X, ∑ q ∈ s.fam A (A \ X), s.S ((A \ p) \ q) := by
  classical
  have hXA := s.sub hA hX
  have hY := s.compl hA hX
  have cX := card_lt_card hXA
  have cX0 := card_pos.mpr (s.pne hA hX)
  have cY := card_sdiff_add_card_eq_card hXA.1
  have hYe : Even (A \ X).card := by rw [Nat.even_iff] at *; omega
  have cY' : ((A \ X).card:ℚ) + X.card = A.card := by exact_mod_cast cY
  have hn4 : 4 ≤ A.card := by rw [Nat.even_iff] at he hXe; omega
  obtain ⟨n, hn⟩ : ∃ n : ℚ, n = A.card := ⟨_, rfl⟩
  have hn4' : (4:ℚ) ≤ n := by rw [hn]; exact_mod_cast hn4
  rw [← hn]
  obtain ⟨w, hw⟩ : ∃ w, w = 1/(n-3) := ⟨_, rfl⟩
  rw [← hw]
  have hw0 : 0 ≤ w := by rw [hw]; exact div_nonneg zero_le_one (by linarith)
  have key : ∀ p ∈ s.fam A X, ∀ q ∈ s.fam A (A \ X), w + (if q ∈ s.zs A (A \ X) then 1/(n - q.card - 1) - w else 0) -
      (if p ∈ s.ws A X then 1/((X.card:ℚ) - p.card) else 0) * (if q ∈ s.ws A (A \ X) then 1/(((A \ X).card:ℚ) - q.card) else 0) ≤
      s.S ((A \ p) \ q) := by
    intro p hp q hq
    have po := hodd p hp
    obtain ⟨p1, p2⟩ := mem_fam.mp hp
    obtain ⟨q1, q2⟩ := mem_fam.mp hq
    have hpq : q ⊂ A \ p := lt_of_lt_of_le q2 (sdiff_subset_sdiff Subset.rfl p2.1)
    have hT := T_mid hA p1 q1 hpq
    have c0 := cardmid (s.sub hA p1) hpq
    have c1 := card_pos.mpr (s.pne hA p1)
    have c2 := card_pos.mpr (s.pne hA q1)
    have c3 := card_lt_card p2
    have c4 := card_lt_card q2
    have c0' : (((A \ p) \ q).card:ℚ) + p.card + q.card = n := by rw [hn]; exact_mod_cast c0
    have c1' : (1:ℚ) ≤ p.card := by exact_mod_cast c1
    have c2' : (1:ℚ) ≤ q.card := by exact_mod_cast c2
    have c3' : (p.card:ℚ) + 1 ≤ X.card := by exact_mod_cast c3
    have c4' : (q.card:ℚ) + 1 ≤ (A \ X).card := by exact_mod_cast c4
    by_cases hL : s.Low ((A \ p) \ q)
    · have qo : Odd q.card := by
        have := hL.1
        rw [Nat.even_iff] at this he; rw [Nat.odd_iff] at po ⊢; omega
      have w1 := low_ws hA hX hp hq po hL
      have w2 : q ∈ s.ws A (A \ X) := by
        refine low_ws (Q := p) hA hY hq ?_ qo ?_
        · rwa [Finset.sdiff_sdiff_eq_self hXA.1]
        · rwa [sdiff_right_comm]
      have w3 : q ∉ s.zs A (A \ X) := fun h => (Nat.not_even_iff_odd.mpr qo) (zs_even hYe h)
      rw [ite_eq_right w3, ite_eq_left w1, ite_eq_left w2]
      obtain ⟨v, hv, hv'⟩ := exists_of_ssubset p2
      obtain ⟨u, hu, hu'⟩ := exists_of_ssubset q2
      have hu2 := mem_sdiff.mp hu
      have hint : X ∩ ((A \ p) \ q) = X \ p := by
        ext x; simp only [mem_inter, mem_sdiff]
        exact ⟨fun h => ⟨h.1, h.2.1.2⟩, fun h => ⟨h.1, ⟨hXA.1 h.1, h.2⟩, fun h' => (mem_sdiff.mp (q2.1 h')).2 h.1⟩⟩
      have hside := s.tr hA hT (sdiff_subset.trans sdiff_subset) hX (by rw [hint]; exact ⟨v, mem_sdiff.mpr ⟨hv, hv'⟩⟩)
        (fun h => hu2.2 (h (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hu2.1, fun h => hu2.2 (p2.1 h)⟩, hu'⟩)))
      rw [hint] at hside
      have hB := (IH _ hT (by omega)).2.2 hL _ hside
      have c5 : ((X \ p).card:ℚ) = X.card - p.card := by
        have : ((X \ p).card:ℚ) + p.card = X.card := by exact_mod_cast card_sdiff_add_card_eq_card p2.1
        linarith
      have c6 : (((A \ p) \ q).card:ℚ) - (X \ p).card = (A \ X).card - q.card := by rw [c5]; linarith
      rw [c6, c5] at hB
      refine le_trans ?_ hB
      have h1 := arB1 (T := (X.card:ℚ) - p.card) (y := ((A \ X).card:ℚ) - q.card) (by linarith) (by linarith)
      have h2 : w ≤ 1/((X.card:ℚ) - p.card + (((A \ X).card:ℚ) - q.card) - 1) := by
        rw [hw]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
      rw [one_div_mul_one_div]
      linarith
    · have hneg : 0 ≤ (if p ∈ s.ws A X then 1/((X.card:ℚ) - p.card) else 0) *
          (if q ∈ s.ws A (A \ X) then 1/(((A \ X).card:ℚ) - q.card) else 0) := by
        refine mul_nonneg ?_ ?_ <;> split_ifs <;> first | exact le_rfl | exact div_nonneg zero_le_one (by linarith)
      by_cases w3 : q ∈ s.zs A (A \ X)
      · rw [ite_eq_left w3]
        have := good IH hT (by omega) hL (k := n - q.card - 1) (by linarith) (fun _ => by linarith) (fun _ => by linarith)
        linarith
      · rw [ite_eq_right w3]
        have := good IH hT (by omega) hL (k := n - 3) (by linarith) (fun h => by
          have : ((A \ p) \ q).card + 3 ≤ A.card := by
            rw [Nat.odd_iff] at h; rw [Nat.even_iff] at he; omega
          have : (((A \ p) \ q).card:ℚ) + 3 ≤ n := by rw [hn]; exact_mod_cast this
          linarith) (fun _ => by linarith)
        linarith
  refine le_trans (le_of_eq ?_) (sum_le_sum fun p hp => sum_le_sum (key p hp))
  have f1 : ∀ Z, (s.fam A Z).filter (· ∈ s.ws A Z) = s.ws A Z := by
    intro Z; ext q; rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(mem_filter.mp h).1, h⟩⟩
  have f2 : ∀ Z, (s.fam A Z).filter (· ∈ s.zs A Z) = s.zs A Z := by
    intro Z; ext q; rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(mem_filter.mp h).1, h⟩⟩
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, ← sum_filter, f1, f2]
  simp only [sum_const, nsmul_eq_mul]
  rw [card_fam hA hX, card_fam hA hY]; ring

lemma arF {a b p r : ℚ} (hp : 1 ≤ p) (hpa : p ≤ a) (hr : r = 0 ∨ 1 ≤ r) (hrb : r ≤ b) (hb : 1 ≤ b) :
    p*r/(a*b) ≤ 1/(a+b-1) * (p+r-1) := by
  have ha : 1 ≤ a := hp.trans hpa
  rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by linarith)]
  rcases hr with rfl | hr
  · have : 0 ≤ (p-1)*(a*b) := mul_nonneg (by linarith) (by positivity)
    linarith
  · have e : (p+r-1)*(a*b) - p*r*(a+b-1) = p*(b-r)*(p-1) + (a-p)*r*(r-1) + (a-p)*(b-r)*(p+r-1) := by ring
    have h1 : 0 ≤ p*(b-r)*(p-1) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have h2 : 0 ≤ (a-p)*r*(r-1) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have h3 : 0 ≤ (a-p)*(b-r)*(p+r-1) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith

lemma arG {a b d : ℚ} (ha : 1 ≤ a) (hd : a + 1 ≤ d) (hdb : d ≤ b) :
    1/b ≤ 1/(a+b-1) + (a+b-d) * (1/(a+b+2-d-1) - 1/(a+b-1)) := by
  have h1 : 0 < b := by linarith
  have h2 : 0 < a+b-1 := by linarith
  have h3 : 0 < a+b+2-d-1 := by linarith
  have e : 1/(a+b-1) + (a+b-d) * (1/(a+b+2-d-1) - 1/(a+b-1)) - 1/b =
      ((a+b-d)*(d-2)*b - (a-1)*(a+b+2-d-1)) / (b*(a+b-1)*(a+b+2-d-1)) := by
    field_simp; ring
  have h4 : 0 ≤ (a+b-d)*(d-2)*b - (a-1)*(a+b+2-d-1) := by
    have k1 : 1 ≤ a+b-d := by linarith
    have k2 : a-1 ≤ d-2 := by linarith
    have k3 : (2:ℚ) ≤ b := by linarith
    have k4 : 0 ≤ (a+b-d)*(d-2-(a-1)) := mul_nonneg (by linarith) (by linarith)
    have k5 : 0 ≤ (a+b-d)*(d-2) := mul_nonneg (by linarith) (by linarith)
    have k6 := mul_le_mul_of_nonneg_left k3 k5
    have k7 : 0 ≤ (a-1)*(a+b-d-1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have h5 : 0 ≤ ((a+b-d)*(d-2)*b - (a-1)*(a+b+2-d-1)) / (b*(a+b-1)*(a+b+2-d-1)) := div_nonneg h4 (by positivity)
  linarith

lemma arFin {SX SY C HX HY σ τ w a b p r e G g₁ g₂ BX BY pa rb eb c : ℚ}
    (t1 : σ + (1 - pa) ≤ SX) (t2 : τ + (1 - rb - e*eb) ≤ SY)
    (t3 : (a+1-1)*(b+1-1)*w + (a+1-1)*g₁ - σ*τ ≤ C)
    (t4 : w*(a+1-1)*(a+1-2) - 2*w*(a+1-1-BX) ≤ HX)
    (t5 : w*(b+1-1)*(b+1-2) - 2*w*(b+1-1-BY) + 2*(b*g₁ - g₂) ≤ HY)
    (m1 : 2*w*(a-BX) ≤ 2*w*(a-p)) (m2 : 2*w*(b-BY) ≤ 2*w*(b-r-e))
    (w2 : w*(a+b)*(a+b-1) = a+b) (w3 : w*(a+b) = 1+w) (hG : G = (a+b)*g₁ - g₂)
    (hGe : e*eb ≤ e*w + G) (hF : c ≤ w*(p+r-1)) (hst : pa + rb - c ≤ σ+τ-σ*τ) :
    a+b+2 ≤ 2*SX + 2*SY + 2*C + HX + HY := by
  subst hG
  have e1 : w*(a+1-1)*(a+1-2) - 2*w*(a+1-1-BX) = w*a*a - w*a - 2*w*(a-BX) := by ring
  have e2 : w*(b+1-1)*(b+1-2) - 2*w*(b+1-1-BY) = w*b*b - w*b - 2*w*(b-BY) := by ring
  have e3 : (a+1-1)*(b+1-1)*w + (a+1-1)*g₁ = w*a*b + a*g₁ := by ring
  rw [e1] at t4
  rw [e2] at t5
  rw [e3] at t3
  have e4 : w*(a+b)*(a+b-1) = w*a*a + w*b*b + 2*(w*a*b) - w*a - w*b := by ring
  rw [e4] at w2
  have e5 : 2*w*(a-p) + 2*w*(b-r-e) = 2*(w*(a+b)) - 2*(w*(p+r-1)) - 2*w - 2*(e*w) := by ring
  have e6 : (a+b)*g₁ - g₂ = a*g₁ + b*g₁ - g₂ := by ring
  rw [e6] at hGe
  linarith

lemma stepQ (hA : s.T A) (he : Even A.card) (hex : ∃ R ∈ s.sd A, Even R.card) (IH : s.Below A.card) :
    1 ≤ ((A.card:ℚ) - 1) * s.S A := by
  classical
  obtain ⟨X, hX', hmin⟩ := exists_min_image ((s.sd A).filter fun R => Even R.card) card
    (by obtain ⟨R, h1, h2⟩ := hex; exact ⟨R, mem_filter.mpr ⟨h1, h2⟩⟩)
  obtain ⟨hX, hXe⟩ := mem_filter.mp hX'
  have hXA := s.sub hA hX
  have hY := s.compl hA hX
  have cX := card_lt_card hXA
  have cX0 := card_pos.mpr (s.pne hA hX)
  have cY0 := card_pos.mpr (s.pne hA hY)
  have cY := card_sdiff_add_card_eq_card hXA.1
  have hYe : Even (A \ X).card := by rw [Nat.even_iff] at *; omega
  have hodd : ∀ p ∈ s.fam A X, Odd p.card := by
    intro p hp
    obtain ⟨p1, p2⟩ := mem_fam.mp hp
    by_contra h
    have := hmin p (mem_filter.mpr ⟨p1, Nat.not_odd_iff_even.mp h⟩)
    have := card_lt_card p2
    omega
  have hX2 : 2 ≤ X.card := by rw [Nat.even_iff] at hXe; omega
  have hY2 : 2 ≤ (A \ X).card := by rw [Nat.even_iff] at hYe; omega
  have zsX : s.zs A X = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro q hq
    exact (Nat.not_even_iff_odd.mpr (hodd q (mem_filter.mp hq).1)) (zs_even hXe hq)
  have wsX : 1 ≤ (s.ws A X).card := by
    have hne : (s.fam A X).Nonempty := by
      rw [← card_pos]
      have := s.cnt hA hX
      show 0 < ((s.sd A).filter (· ⊂ X)).card
      omega
    obtain ⟨p, hp, hpm⟩ := exists_max_image (s.fam A X) card hne
    refine card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hodd p hp, fun q hq h => ?_⟩⟩
    have := hpm q hq
    have := card_lt_card h
    omega
  have t1 := rootPart hA hX hXe IH
  have t2 := rootPart hA hY hYe IH
  have t3 := crossPart hA he hX hXe hodd IH
  have t4 := nestPart hA he hX hXe IH
  have t5 := nestPart hA he hY hYe IH
  have t6 := dec hA hX
  obtain ⟨u1, u2⟩ := ws_sum hA hX hX2
  obtain ⟨u3, u4⟩ := ws_sum hA hY hY2
  have b1 := ws_zs_bu hA hX hXe
  have b2 := ws_zs_bu hA hY hYe
  have r1 : (s.ws A X).card + 1 ≤ X.card := by
    have h1 : (s.ws A X).card ≤ (s.fam A X).card := card_le_card (filter_subset _ _)
    have h2 := s.cnt hA hX
    have h3 : (s.fam A X).card + 1 = X.card := h2
    omega
  have r2 : (s.ws A (A \ X)).card + 1 ≤ (A \ X).card := by
    have h1 : (s.ws A (A \ X)).card ≤ (s.fam A (A \ X)).card := card_le_card (filter_subset _ _)
    have h3 : (s.fam A (A \ X)).card + 1 = (A \ X).card := s.cnt hA hY
    omega
  rw [zsX] at t1 t4 b1
  simp only [sum_empty, card_empty, Nat.cast_zero, mul_zero, add_zero, sub_zero] at t1 t4 b1
  -- names
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ∑ q ∈ s.ws A X, 1/((X.card:ℚ) - q.card) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = ∑ q ∈ s.ws A (A \ X), 1/(((A \ X).card:ℚ) - q.card) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℚ, a = X.card - 1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℚ, b = (A \ X).card - 1 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℚ, p = (s.ws A X).card := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℚ, r = (s.ws A (A \ X)).card := ⟨_, rfl⟩
  obtain ⟨e, hee⟩ : ∃ e : ℚ, e = (s.zs A (A \ X)).card := ⟨_, rfl⟩
  have hXq : (X.card:ℚ) = a + 1 := by linarith
  have hYq : ((A \ X).card:ℚ) = b + 1 := by linarith
  have hAq : (A.card:ℚ) = a + b + 2 := by
    have : ((A \ X).card:ℚ) + X.card = A.card := by exact_mod_cast cY
    linarith
  have b1' : p ≤ (s.bu A X).card := by rw [hp]; exact_mod_cast b1
  have b2' : r + e ≤ (s.bu A (A \ X)).card := by rw [hr, hee]; exact_mod_cast b2
  have p1 : 1 ≤ p := by rw [hp]; exact_mod_cast wsX
  have pa : p ≤ a := by
    have : ((s.ws A X).card:ℚ) + 1 ≤ X.card := by exact_mod_cast r1
    linarith
  have rb : r ≤ b := by
    have : ((s.ws A (A \ X)).card:ℚ) + 1 ≤ (A \ X).card := by exact_mod_cast r2
    linarith
  have rz : r = 0 ∨ 1 ≤ r := by
    rcases Nat.eq_zero_or_pos (s.ws A (A \ X)).card with h | h
    · left; rw [hr, h]; simp
    · right; rw [hr]; exact_mod_cast h
  have b1q : 1 ≤ b := by
    have : (2:ℚ) ≤ (A \ X).card := by exact_mod_cast hY2
    linarith
  have a1q : 1 ≤ a := p1.trans pa
  obtain ⟨G, hG⟩ : ∃ G, G = (a+b) * ∑ q ∈ s.zs A (A \ X), (1/(a+b+2 - q.card - 1) - 1/(a+b-1)) -
      ∑ q ∈ s.zs A (A \ X), (q.card:ℚ) * (1/(a+b+2 - q.card - 1) - 1/(a+b-1)) := ⟨_, rfl⟩
  have e3 : a + b + 2 - 3 = a + b - 1 := by ring
  rw [← hσ, ← hp, hXq] at t1 u1
  rw [← hσ] at u2
  rw [← hτ, ← hr, ← hee, hYq] at t2
  rw [← hτ, ← hr, hYq] at u3
  rw [← hτ] at u4
  rw [← hσ, ← hτ, hXq, hYq, hAq, e3] at t3
  rw [hXq, hAq, e3] at t4
  rw [hYq, hAq, e3] at t5
  have h6 : ∑ q ∈ s.zs A (A \ X), (b + 1 - 1 - (q.card:ℚ)) * (1/(a+b+2 - q.card - 1) - 1/(a+b-1)) =
      b * ∑ q ∈ s.zs A (A \ X), (1/(a+b+2 - q.card - 1) - 1/(a+b-1)) -
      ∑ q ∈ s.zs A (A \ X), (q.card:ℚ) * (1/(a+b+2 - q.card - 1) - 1/(a+b-1)) := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun q _ => by ring
  rw [h6] at t5
  -- the gain of the side `z`
  have hGe : e * (1/b) ≤ e * (1/(a+b-1)) + G := by
    rcases (s.zs A (A \ X)).eq_empty_or_nonempty with h | ⟨z, hz⟩
    · rw [hG, hee, h]; simp
    · have h1 : s.zs A (A \ X) = {z} := eq_singleton_iff_unique_mem.mpr ⟨hz, fun q hq => zs_uniq hA hY hYe hq hz⟩
      have h2 := zs_even hYe hz
      obtain ⟨z1, z2⟩ := mem_fam.mp (mem_filter.mp hz).1
      have h3 : (X.card:ℚ) ≤ z.card := by exact_mod_cast hmin z (mem_filter.mpr ⟨z1, h2⟩)
      have h4 : (z.card:ℚ) + 1 ≤ (A \ X).card := by exact_mod_cast card_lt_card z2
      have h5 := arG (a := a) (b := b) (d := z.card) a1q (by linarith) (by linarith)
      rw [hG, hee, h1]
      simp only [sum_singleton, card_singleton, Nat.cast_one, one_mul]
      linarith
  have hF := arF p1 pa rz rb b1q
  obtain ⟨w, hw⟩ : ∃ w, w = 1/(a+b-1) := ⟨_, rfl⟩
  rw [← hw] at t3 t4 t5 h6 hG hGe hF
  have hab : 0 < a + b - 1 := by linarith
  have hw1 : w * (a+b-1) = 1 := by rw [hw]; exact one_div_mul_cancel hab.ne'
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  -- the two sums at the root
  have hst : p/a + r/b - p*r/(a*b) ≤ σ + τ - σ*τ := by
    have u1' : p/a ≤ σ := by have : a + 1 - 1 = a := by ring
                             rwa [this] at u1
    have u3' : r/b ≤ τ := by have : b + 1 - 1 = b := by ring
                             rwa [this] at u3
    have h1 : 0 ≤ (1-σ)*(τ - r/b) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (1 - r/b)*(σ - p/a) := by
      refine mul_nonneg ?_ (by linarith)
      have : r/b ≤ 1 := by rw [div_le_one (by linarith)]; exact rb
      linarith
    have h3 : p*r/(a*b) = p/a*(r/b) := by rw [div_mul_div_comm]
    rw [h3]; nlinarith
  have k1 : (a + 1 - 1 - p) * (1/(a+1-1)) = 1 - p/a := by
    have : a ≠ 0 := by linarith
    have h : a + 1 - 1 = a := by ring
    rw [h]; field_simp
  have k2 : (b + 1 - 1 - r - e) * (1/(b+1-1)) = 1 - r/b - e*(1/b) := by
    have : b ≠ 0 := by linarith
    have h : b + 1 - 1 = b := by ring
    rw [h]; field_simp
  rw [k1] at t1
  rw [k2] at t2
  have m1 : 2*w*(a - (s.bu A X).card) ≤ 2*w*(a - p) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have m2 : 2*w*(b - (s.bu A (A \ X)).card) ≤ 2*w*(b - r - e) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  rw [hAq] at t6 ⊢
  have w2 : w*(a+b)*(a+b-1) = a+b := by linear_combination (a+b)*hw1
  have w3 : w*(a+b) = 1 + w := by linear_combination hw1
  have fin : (a+b+2)*1 ≤ (a+b+2) * ((a+b+2-1) * s.S A) := by
    rw [← mul_assoc, t6, mul_one]
    exact arFin t1 t2 t3 t4 t5 m1 m2 w2 w3 hG hGe hF hst
  exact le_of_mul_le_mul_left fin (by linarith)

/-! ### The induction -/

lemma below : ∀ n, s.Below n := by
  intro n
  induction n with
  | zero => intro M _ h; omega
  | succ n ih =>
    intro M hM hc
    rcases Nat.lt_or_ge M.card n with h | h
    · exact ih M hM h
    · have e : M.card = n := by omega
      rw [← e] at ih
      exact ⟨fun ho => stepO hM ho ih, fun he hex => stepQ hM he hex ih, fun hl X hX => stepQ' hM hl hX ih⟩

/-- the star bound for odd order -/
theorem odd_bound (hA : s.T A) (ho : Odd A.card) : 1 ≤ (A.card:ℚ) * s.S A :=
  (below (A.card + 1) A hA (Nat.lt_succ_self _)).1 ho

end Sys

/-! ### Sides of the edges of a tree -/

section Sides

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S M P Q : Finset V} {a b t u v w x : V}

omit [DecidableEq V] in
lemma Reach.mem (r : Reach G S t v) (ht : t ∈ S) : v ∈ S := by
  rcases Relation.ReflTransGen.cases_tail r with h | ⟨_, _, h⟩
  · rw [h]; exact ht
  · exact h.2

omit [DecidableEq V] in
lemma Reach.symm' (r : Reach G S t v) (ht : t ∈ S) : Reach G S v t := by
  have r' : Relation.ReflTransGen (fun a b => G.Adj a b ∧ b ∈ S) t v := r
  have : v ∈ S ∧ Reach G S v t := by
    clear r
    induction r' with
    | refl => exact ⟨ht, Relation.ReflTransGen.refl⟩
    | tail _ h ih => exact ⟨h.2, Relation.ReflTransGen.head ⟨h.1.symm, ih.1⟩ ih.2⟩
  exact this.2

omit [DecidableEq V] in
lemma Reach.trans' (r₁ : Reach G S a b) (r₂ : Reach G S b x) : Reach G S a x := Relation.ReflTransGen.trans r₁ r₂

/-- `S` is not empty and connected -/
def Conn (G : SimpleGraph V) (S : Finset V) : Prop := S.Nonempty ∧ ∀ u ∈ S, ∀ v ∈ S, Reach G S u v

omit [DecidableEq V] in
lemma self_mem_comp (ht : t ∈ S) : t ∈ comp G S t := mem_comp.mpr ⟨ht, Relation.ReflTransGen.refl⟩

omit [DecidableEq V] in
lemma comp_eq_of_mem (ht : t ∈ S) (h : w ∈ comp G S t) : comp G S w = comp G S t := by
  have r := (mem_comp.mp h).2
  ext x
  rw [mem_comp, mem_comp]
  exact and_congr_right fun _ => ⟨fun r' => r.trans' r', fun r' => (r.symm' ht).trans' r'⟩

omit [DecidableEq V] in
lemma conn_comp (ht : t ∈ S) : Conn G (comp G S t) := by
  have key : ∀ v, Reach G S t v → Reach G (comp G S t) t v := by
    intro v r
    have r' : Relation.ReflTransGen (fun a b => G.Adj a b ∧ b ∈ S) t v := r
    clear r
    induction r' with
    | refl => exact Relation.ReflTransGen.refl
    | tail h0 h ih => exact Relation.ReflTransGen.tail ih ⟨h.1, mem_comp.mpr ⟨h.2, Relation.ReflTransGen.tail h0 h⟩⟩
  exact ⟨⟨t, self_mem_comp ht⟩, fun u hu v hv =>
    ((key u (mem_comp.mp hu).2).symm' (self_mem_comp ht)).trans' (key v (mem_comp.mp hv).2)⟩

/-- the component of `u` in `S` when the edge `uv` is removed -/
noncomputable def side (G : SimpleGraph V) (S : Finset V) (u v : V) : Finset V := comp G (S.erase v) u

lemma no_cycle (hG : G.IsAcyclic) (h : G.Adj u v) (h1 : Reach G (S.erase v) u x) (h2 : Reach G (S.erase u) v x) : False := by
  have hbr := (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hG) h
  rw [SimpleGraph.isBridge_iff] at hbr
  apply hbr
  have r1 : (G.deleteEdges {s(u, v)}).Reachable u x := by
    refine h1.reachable fun a b hab ha hb => ?_
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hab, fun h' => ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at h'
    rcases h' with ⟨_, h'⟩ | ⟨h', _⟩
    · exact (mem_erase.mp hb).1 h'
    · rcases ha with rfl | ha
      · exact h.ne h'
      · exact (mem_erase.mp ha).1 h'
  have r2 : (G.deleteEdges {s(u, v)}).Reachable v x := by
    refine h2.reachable fun a b hab ha hb => ?_
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hab, fun h' => ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at h'
    rcases h' with ⟨h', _⟩ | ⟨_, h'⟩
    · rcases ha with rfl | ha
      · exact h.ne h'.symm
      · exact (mem_erase.mp ha).1 h'
    · exact (mem_erase.mp hb).1 h'
  exact r1.trans r2.symm

lemma side_cases (hS : Conn G S) (hu : u ∈ S) (hv : v ∈ S) (h : G.Adj u v) (hx : x ∈ S) :
    x ∈ side G S u v ∨ x ∈ side G S v u := by
  have hu' : u ∈ S.erase v := mem_erase.mpr ⟨h.ne, hu⟩
  have hv' : v ∈ S.erase u := mem_erase.mpr ⟨h.ne', hv⟩
  have r : Relation.ReflTransGen (fun a b => G.Adj a b ∧ b ∈ S) u x := hS.2 u hu x hx
  clear hx
  induction r with
  | refl => exact Or.inl (self_mem_comp hu')
  | tail _ h1 ih =>
    rename_i a b _
    rcases ih with h2 | h2
    · by_cases e : b = v
      · rw [e]; exact Or.inr (self_mem_comp hv')
      · have hb : b ∈ S.erase v := mem_erase.mpr ⟨e, h1.2⟩
        exact Or.inl (mem_comp.mpr ⟨hb, Relation.ReflTransGen.tail (mem_comp.mp h2).2 ⟨h1.1, hb⟩⟩)
    · by_cases e : b = u
      · rw [e]; exact Or.inl (self_mem_comp hu')
      · have hb : b ∈ S.erase u := mem_erase.mpr ⟨e, h1.2⟩
        exact Or.inr (mem_comp.mpr ⟨hb, Relation.ReflTransGen.tail (mem_comp.mp h2).2 ⟨h1.1, hb⟩⟩)

lemma side_disj (hG : G.IsAcyclic) (h : G.Adj u v) (h1 : x ∈ side G S u v) (h2 : x ∈ side G S v u) : False :=
  no_cycle hG h (mem_comp.mp h1).2 (mem_comp.mp h2).2

lemma side_sub : side G S u v ⊆ S := (comp_subset _ _ _).trans (erase_subset _ _)

lemma side_compl (hG : G.IsAcyclic) (hS : Conn G S) (hu : u ∈ S) (hv : v ∈ S) (h : G.Adj u v) :
    S \ side G S u v = side G S v u := by
  ext x
  rw [mem_sdiff]
  exact ⟨fun hx => (side_cases hS hu hv h hx.1).resolve_left hx.2, fun hx => ⟨side_sub hx, fun h' => side_disj hG h h' hx⟩⟩

lemma side_or (hS : Conn G S) (hu : u ∈ S) (hv : v ∈ S) (h : G.Adj u v) (hM : Conn G M)
    (hMS : M ⊆ S) (hn : ¬ (u ∈ M ∧ v ∈ M)) : M ⊆ side G S u v ∨ M ⊆ side G S v u := by
  have aux : ∀ u v, u ∈ S → v ∈ S → G.Adj u v → v ∉ M → M ⊆ side G S u v ∨ M ⊆ side G S v u := by
    intro u v hu hv h hvM
    have hMe : M ⊆ S.erase v := fun z hz => mem_erase.mpr ⟨fun e => hvM (e ▸ hz), hMS hz⟩
    by_cases hx : ∃ x ∈ M, x ∈ side G S u v
    · obtain ⟨x, hx, hx'⟩ := hx
      exact Or.inl fun y hy => mem_comp.mpr ⟨hMe hy, (mem_comp.mp hx').2.trans' ((hM.2 x hx y hy).mono hMe)⟩
    · exact Or.inr fun y hy => (side_cases hS hu hv h (hMS hy)).resolve_left fun h' => hx ⟨y, hy, h'⟩
  by_cases hvM : v ∈ M
  · exact (aux v u hv hu h.symm fun hu' => hn ⟨hu', hvM⟩).symm
  · exact aux u v hu hv h hvM

lemma side_mono (hMS : M ⊆ S) : side G M u v ⊆ side G S u v := fun _ hx =>
  mem_comp.mpr ⟨erase_subset_erase _ hMS (mem_comp.mp hx).1, (mem_comp.mp hx).2.mono (erase_subset_erase _ hMS)⟩

lemma side_trace (hG : G.IsAcyclic) (hM : Conn G M) (hMS : M ⊆ S) (hu : u ∈ M) (hv : v ∈ M) (h : G.Adj u v) :
    side G S u v ∩ M = side G M u v := by
  ext x
  rw [mem_inter]
  refine ⟨fun hx => ?_, fun hx => ⟨side_mono hMS hx, side_sub hx⟩⟩
  exact (side_cases hM hu hv h hx.2).resolve_right fun h' => side_disj hG h hx.1 (side_mono hMS h')

open Classical in
/-- the sides of `S`: the two components of `S` without one edge, for all edges -/
noncomputable def sides (G : SimpleGraph V) (S : Finset V) : Finset (Finset V) :=
  ((S ×ˢ S).filter fun z => G.Adj z.1 z.2).image fun z => side G S z.1 z.2

lemma mem_sides : P ∈ sides G S ↔ ∃ u ∈ S, ∃ v ∈ S, G.Adj u v ∧ side G S u v = P := by
  classical
  rw [sides, mem_image]
  constructor
  · rintro ⟨⟨u, v⟩, h, e⟩
    obtain ⟨h1, h2⟩ := mem_filter.mp h
    obtain ⟨h3, h4⟩ := mem_product.mp h1
    exact ⟨u, h3, v, h4, h2, e⟩
  · rintro ⟨u, hu, v, hv, h, e⟩
    exact ⟨(u, v), mem_filter.mpr ⟨mem_product.mpr ⟨hu, hv⟩, h⟩, e⟩

lemma side_self (hu : u ∈ S) (h : G.Adj u v) : u ∈ side G S u v := self_mem_comp (mem_erase.mpr ⟨h.ne, hu⟩)

lemma side_not : v ∉ side G S u v := fun h => (mem_erase.mp (mem_comp.mp h).1).1 rfl

lemma conn_side (hu : u ∈ S) (h : G.Adj u v) : Conn G (side G S u v) := conn_comp (mem_erase.mpr ⟨h.ne, hu⟩)

lemma sides_ssub (hP : P ∈ sides G S) : P ⊂ S := by
  obtain ⟨u, hu, v, hv, h, rfl⟩ := mem_sides.mp hP
  exact ⟨side_sub, fun h' => side_not (h' hv)⟩

lemma sides_ne (hP : P ∈ sides G S) : P.Nonempty := by
  obtain ⟨u, hu, v, hv, h, rfl⟩ := mem_sides.mp hP
  exact ⟨u, side_self hu h⟩

lemma sides_compl (hG : G.IsAcyclic) (hS : Conn G S) (hP : P ∈ sides G S) : S \ P ∈ sides G S := by
  obtain ⟨u, hu, v, hv, h, rfl⟩ := mem_sides.mp hP
  rw [side_compl hG hS hu hv h]
  exact mem_sides.mpr ⟨v, hv, u, hu, h.symm, rfl⟩

lemma sides_conn (hP : P ∈ sides G S) : Conn G P := by
  obtain ⟨u, hu, v, hv, h, rfl⟩ := mem_sides.mp hP
  exact conn_side hu h

lemma sides_lam (hG : G.IsAcyclic) (hS : Conn G S) (hP : P ∈ sides G S) (hQ : Q ∈ sides G S) :
    P ⊆ Q ∨ Q ⊆ P ∨ Disjoint P Q ∨ S \ P ⊆ Q := by
  have hP' := sides_compl hG hS hP
  have cP := sides_conn hP
  have cP' := sides_conn hP'
  have hPS := (sides_ssub hP).1
  obtain ⟨u, hu, v, hv, h, rfl⟩ := mem_sides.mp hQ
  have e := side_compl hG hS hu hv h
  by_cases h1 : u ∈ P ∧ v ∈ P
  · rcases side_or hS hu hv h cP' sdiff_subset (fun h2 => (mem_sdiff.mp h2.1).2 h1.1) with h3 | h3
    · exact Or.inr (Or.inr (Or.inr h3))
    · refine Or.inr (Or.inl fun x hx => ?_)
      by_contra hxP
      exact side_disj hG h hx (h3 (mem_sdiff.mpr ⟨side_sub hx, hxP⟩))
  · rcases side_or hS hu hv h cP hPS h1 with h3 | h3
    · exact Or.inl h3
    · exact Or.inr (Or.inr (Or.inl (disjoint_left.mpr fun x hx hx' => side_disj hG h hx' (h3 hx))))

lemma sides_tr (hG : G.IsAcyclic) (hS : Conn G S) (hM : Conn G M) (hMS : M ⊆ S) (hP : P ∈ sides G S)
    (h1 : (P ∩ M).Nonempty) (h2 : ¬ M ⊆ P) : P ∩ M ∈ sides G M := by
  obtain ⟨u, hu, v, hv, h, rfl⟩ := mem_sides.mp hP
  have h3 : u ∈ M ∧ v ∈ M := by
    by_contra hn
    rcases side_or hS hu hv h hM hMS hn with h3 | h3
    · exact h2 h3
    · obtain ⟨x, hx⟩ := h1
      obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
      exact side_disj hG h hx1 (h3 hx2)
  rw [side_trace hG hM hMS h3.1 h3.2 h]
  exact mem_sides.mpr ⟨u, h3.1, v, h3.2, h, rfl⟩

/-- the part of `S` that is cut off from `t` when `w` is deleted, together with `w` -/
noncomputable def away (G : SimpleGraph V) (S : Finset V) (t w : V) : Finset V := S \ comp G (S.erase w) t

lemma away_side (hG : G.IsAcyclic) (hS : Conn G S) (ht : t ∈ S) (hw : w ∈ S) (hne : w ≠ t) :
    ∃ b ∈ comp G (S.erase w) t, G.Adj w b ∧ side G S w b = away G S t w := by
  have ht' : t ∈ S.erase w := mem_erase.mpr ⟨hne.symm, ht⟩
  have key : w ∈ comp G (S.erase w) t ∨ ∃ b ∈ comp G (S.erase w) t, G.Adj b w := by
    have r : Relation.ReflTransGen (fun a b => G.Adj a b ∧ b ∈ S) t w := hS.2 t ht w hw
    have : ∀ x, Relation.ReflTransGen (fun a b => G.Adj a b ∧ b ∈ S) t x →
        x ∈ comp G (S.erase w) t ∨ ∃ b ∈ comp G (S.erase w) t, G.Adj b w := by
      intro x r
      induction r with
      | refl => exact Or.inl (self_mem_comp ht')
      | tail _ h ih =>
        rename_i a b _
        rcases ih with h1 | h1
        · by_cases e : b = w
          · rw [e] at h; exact Or.inr ⟨a, h1, h.1⟩
          · have hb : b ∈ S.erase w := mem_erase.mpr ⟨e, h.2⟩
            exact Or.inl (mem_comp.mpr ⟨hb, Relation.ReflTransGen.tail (mem_comp.mp h1).2 ⟨h.1, hb⟩⟩)
        · exact Or.inr h1
    exact this w r
  have hwn : w ∉ comp G (S.erase w) t := fun h => (mem_erase.mp (mem_comp.mp h).1).1 rfl
  obtain ⟨b, hb, hbw⟩ := key.resolve_left hwn
  have hbS : b ∈ S := (mem_erase.mp (mem_comp.mp hb).1).2
  refine ⟨b, hb, hbw.symm, ?_⟩
  have e : side G S b w = comp G (S.erase w) t := comp_eq_of_mem ht' hb
  rw [away, ← e, side_compl hG hS hbS hw hbw]

lemma away_self (hw : w ∈ S) : w ∈ away G S t w :=
  mem_sdiff.mpr ⟨hw, fun h => (mem_erase.mp (mem_comp.mp h).1).1 rfl⟩

lemma away_compl : S \ away G S t w = comp G (S.erase w) t :=
  Finset.sdiff_sdiff_eq_self ((comp_subset _ _ _).trans (erase_subset _ _))

lemma image_away (hG : G.IsAcyclic) (hS : Conn G S) (ht : t ∈ S) :
    (S.erase t).image (away G S t) = (sides G S).filter (t ∉ ·) := by
  ext P
  rw [mem_image, mem_filter]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨hne, hwS⟩ := mem_erase.mp hw
    obtain ⟨b, hb, h, e⟩ := away_side hG hS ht hwS hne
    refine ⟨mem_sides.mpr ⟨w, hwS, b, (mem_erase.mp (mem_comp.mp hb).1).2, h, e⟩, fun h' => ?_⟩
    exact (mem_sdiff.mp h').2 (self_mem_comp (mem_erase.mpr ⟨hne.symm, ht⟩))
  · rintro ⟨hP, htP⟩
    obtain ⟨u, hu, v, hv, h, rfl⟩ := mem_sides.mp hP
    have h1 := (side_cases hS hu hv h ht).resolve_left htP
    have hut : u ≠ t := by rintro rfl; exact htP (side_self hu h)
    refine ⟨u, mem_erase.mpr ⟨hut, hu⟩, ?_⟩
    have hv' : v ∈ S.erase u := mem_erase.mpr ⟨h.ne', hv⟩
    have e : comp G (S.erase u) t = side G S v u := comp_eq_of_mem hv' h1
    rw [away, e, side_compl hG hS hv hu h.symm]

lemma away_inj (hG : G.IsAcyclic) (hS : Conn G S) (ht : t ∈ S) : Set.InjOn (away G S t) (S.erase t : Finset V) := by
  intro w hw w' hw' e
  obtain ⟨hne, hwS⟩ := mem_erase.mp (mem_coe.mp hw)
  obtain ⟨hne', hwS'⟩ := mem_erase.mp (mem_coe.mp hw')
  by_contra hww
  have e' : comp G (S.erase w) t = comp G (S.erase w') t := by
    rw [← away_compl, ← away_compl (w := w'), e]
  obtain ⟨b, hb, h, _⟩ := away_side hG hS ht hwS hne
  have hb' := hb
  rw [e'] at hb'
  have hw1 : w ∈ S.erase w' := mem_erase.mpr ⟨hww, hwS⟩
  have h1 : w ∈ comp G (S.erase w') t := mem_comp.mpr ⟨hw1, Relation.ReflTransGen.tail (mem_comp.mp hb').2 ⟨h.symm, hw1⟩⟩
  rw [← e'] at h1
  exact (mem_erase.mp (mem_comp.mp h1).1).1 rfl

lemma card_not_mem (hG : G.IsAcyclic) (hS : Conn G S) (ht : t ∈ S) : ((sides G S).filter (t ∉ ·)).card + 1 = S.card := by
  rw [← image_away hG hS ht, card_image_of_injOn (away_inj hG hS ht), card_erase_add_one ht]

lemma card_below (hG : G.IsAcyclic) (hS : Conn G S) (hP : P ∈ sides G S) : ((sides G S).filter (· ⊆ P)).card = P.card := by
  obtain ⟨t, ht⟩ := sides_ne (sides_compl hG hS hP)
  obtain ⟨htS, htP⟩ := mem_sdiff.mp ht
  have hPS := (sides_ssub hP).1
  have hsub : P ⊆ S.erase t := fun x hx => mem_erase.mpr ⟨fun e => htP (e ▸ hx), hPS hx⟩
  have : (sides G S).filter (· ⊆ P) = P.image (away G S t) := by
    ext Q
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : Q ∈ (sides G S).filter (t ∉ ·) := mem_filter.mpr ⟨h1, fun h => htP (h2 h)⟩
      rw [← image_away hG hS htS] at h3
      obtain ⟨w, hw, rfl⟩ := mem_image.mp h3
      exact ⟨w, h2 (away_self (mem_erase.mp hw).2), rfl⟩
    · rintro ⟨w, hw, rfl⟩
      have h3 : away G S t w ∈ (sides G S).filter (t ∉ ·) := by
        rw [← image_away hG hS htS]; exact mem_image_of_mem _ (hsub hw)
      refine ⟨(mem_filter.mp h3).1, fun x hx => ?_⟩
      by_contra hxP
      obtain ⟨hx1, hx2⟩ := mem_sdiff.mp hx
      have hc := sides_conn (sides_compl hG hS hP)
      have hm : S \ P ⊆ S.erase w := fun y hy => mem_erase.mpr ⟨fun e => (mem_sdiff.mp hy).2 (e ▸ hw), (mem_sdiff.mp hy).1⟩
      have hxm : x ∈ S \ P := mem_sdiff.mpr ⟨hx1, hxP⟩
      exact hx2 (mem_comp.mpr ⟨hm hxm, (hc.2 t ht x hxm).mono hm⟩)
  rw [this, card_image_of_injOn ((away_inj hG hS htS).mono (by exact_mod_cast hsub))]

lemma card_sbelow (hG : G.IsAcyclic) (hS : Conn G S) (hP : P ∈ sides G S) :
    ((sides G S).filter (· ⊂ P)).card + 1 = P.card := by
  rw [← card_below hG hS hP]
  have : (sides G S).filter (· ⊆ P) = insert P ((sides G S).filter (· ⊂ P)) := by
    ext Q
    simp only [mem_filter, mem_insert, Finset.ssubset_iff_subset_ne]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : Q = P
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2, h⟩
    · rintro (rfl | h)
      · exact ⟨hP, Subset.rfl⟩
      · exact ⟨h.1, h.2.1⟩
  rw [this, card_insert_of_notMem]
  simp

lemma card_sides (hG : G.IsAcyclic) (hS : Conn G S) : (sides G S).card + 2 = 2 * S.card := by
  obtain ⟨t, ht⟩ := hS.1
  have h1 := card_not_mem hG hS ht
  have h2 : ((sides G S).filter (fun P => ¬ t ∉ P)).card = ((sides G S).filter (t ∉ ·)).card := by
    refine card_nbij' (S \ ·) (S \ ·) ?_ ?_ ?_ ?_
    · intro P hP
      obtain ⟨h1, h2⟩ := mem_filter.mp (mem_coe.mp hP)
      exact mem_coe.mpr (mem_filter.mpr ⟨sides_compl hG hS h1, fun h => (mem_sdiff.mp h).2 (not_not.mp h2)⟩)
    · intro P hP
      obtain ⟨h1, h2⟩ := mem_filter.mp (mem_coe.mp hP)
      exact mem_coe.mpr (mem_filter.mpr ⟨sides_compl hG hS h1, not_not.mpr (mem_sdiff.mpr ⟨ht, h2⟩)⟩)
    · intro P hP
      exact Finset.sdiff_sdiff_eq_self (sides_ssub (mem_filter.mp (mem_coe.mp hP)).1).1
    · intro P hP
      exact Finset.sdiff_sdiff_eq_self (sides_ssub (mem_filter.mp (mem_coe.mp hP)).1).1
  have h3 := card_filter_add_card_filter_not (s := sides G S) (t ∉ ·)
  omega

/-! ### The recursions of the game -/

/-- twice the winning probability minus one -/
noncomputable def exc (G : SimpleGraph V) (S : Finset V) (t : V) : ℚ := 2 * firstWin G t S - 1

lemma exc_rec (hG : G.IsAcyclic) (hS : Conn G S) (ht : t ∈ S) :
    (S.card:ℚ) * exc G S t = 1 - ∑ P ∈ (sides G S).filter (t ∉ ·), exc G (S \ P) t := by
  have hc : (S.card:ℚ) ≠ 0 := by
    have := card_pos.mpr hS.1
    exact_mod_cast this.ne'
  have hce : ((S.erase t).card:ℚ) + 1 = S.card := by exact_mod_cast card_erase_add_one ht
  rw [← image_away hG hS ht, sum_image (away_inj hG hS ht)]
  simp only [away_compl, exc]
  rw [firstWin_eq, sum_sub_distrib, sum_sub_distrib, ← mul_sum]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  have : (S.card:ℚ) * (2 * ((1 + (((S.erase t).card:ℚ) - ∑ x ∈ S.erase t, firstWin G t (comp G (S.erase x) t))) / S.card) - 1) =
      2 * (1 + (((S.erase t).card:ℚ) - ∑ x ∈ S.erase t, firstWin G t (comp G (S.erase x) t))) - S.card := by
    field_simp
  rw [this, ← hce]; ring

lemma sub_sum (hG : G.IsAcyclic) (hS : Conn G S) (ht : t ∈ S) (hP : P ∈ sides G S) (htP : t ∉ P) :
    ∑ Q ∈ (sides G (S \ P)).filter (t ∉ ·), exc G ((S \ P) \ Q) t =
      ∑ Q ∈ ((sides G S).filter (t ∉ ·)).filter (P ⊂ ·), exc G (S \ Q) t +
      ∑ Q ∈ ((sides G S).filter (t ∉ ·)).filter (· ⊂ S \ P), exc G ((S \ P) \ Q) t := by
  classical
  have hPS := (sides_ssub hP).1
  have hM := sides_conn (sides_compl hG hS hP)
  have htM : t ∈ S \ P := mem_sdiff.mpr ⟨ht, htP⟩
  let F := ((sides G S).filter (t ∉ ·)).filter (fun Q => ¬ Q ⊆ P)
  have himg : (sides G (S \ P)).filter (t ∉ ·) = F.image (· \ P) := by
    ext R
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨u, hu, v, hv, h, rfl⟩ := mem_sides.mp h1
      have e := side_trace hG hM sdiff_subset hu hv h
      have hu' := mem_sdiff.mp hu
      refine ⟨side G S u v, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sides.mpr ⟨u, hu'.1, v, (mem_sdiff.mp hv).1, h, rfl⟩, fun h' => ?_⟩,
        fun h' => hu'.2 (h' (side_self hu'.1 h))⟩, ?_⟩
      · exact h2 (e ▸ mem_inter.mpr ⟨h', htM⟩)
      · show side G S u v \ P = _
        rw [← e]
        ext x; simp only [mem_inter, mem_sdiff]
        exact ⟨fun h => ⟨h.1, side_sub h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    · rintro ⟨Q, hQ, rfl⟩
      obtain ⟨h1, h2⟩ := mem_filter.mp hQ
      obtain ⟨h1, h3⟩ := mem_filter.mp h1
      have e : Q ∩ (S \ P) = Q \ P := by
        ext x; simp only [mem_inter, mem_sdiff]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (sides_ssub h1).1 h.1, h.2⟩⟩
      obtain ⟨x, hx, hx'⟩ := not_subset.mp h2
      have := sides_tr hG hS hM sdiff_subset h1 (by rw [e]; exact ⟨x, mem_sdiff.mpr ⟨hx, hx'⟩⟩) (fun h => h3 (h htM))
      rw [e] at this
      exact ⟨this, fun h => h3 (mem_sdiff.mp h).1⟩
  have hcF : F.card + P.card + 1 = S.card := by
    have h1 := card_not_mem hG hS ht
    have h2 := card_filter_add_card_filter_not (s := (sides G S).filter (t ∉ ·)) (· ⊆ P)
    have h3 : ((sides G S).filter (t ∉ ·)).filter (· ⊆ P) = (sides G S).filter (· ⊆ P) := by
      ext Q
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun h' => htP (h.2 h')⟩, h.2⟩⟩
    rw [h3, card_below hG hS hP] at h2
    show (((sides G S).filter (t ∉ ·)).filter (fun Q => ¬ Q ⊆ P)).card + P.card + 1 = S.card
    omega
  have hinj : Set.InjOn (· \ P) (F : Set (Finset V)) := by
    rw [← card_image_iff, ← himg]
    have h1 := card_not_mem hG hM htM
    have h2 := card_sdiff_add_card_eq_card hPS
    omega
  rw [himg, sum_image hinj]
  have e1 : ∀ Q ∈ F, exc G ((S \ P) \ (Q \ P)) t = exc G ((S \ P) \ Q) t := by
    intro Q _
    congr 1
    ext x; simp only [mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 ⟨h, h1.2⟩⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 h.1⟩
  rw [sum_congr rfl e1, ← sum_filter_add_sum_filter_not F (P ⊂ ·)]
  congr 1
  · have : F.filter (P ⊂ ·) = ((sides G S).filter (t ∉ ·)).filter (P ⊂ ·) := by
      ext Q
      simp only [F, mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2⟩⟩
    rw [this]
    refine sum_congr rfl fun Q hQ => ?_
    have h1 := (mem_filter.mp hQ).2.1
    congr 1
    ext x; simp only [mem_sdiff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun h' => h.2 (h1 h')⟩, h.2⟩⟩
  · refine sum_congr ?_ fun _ _ => rfl
    ext Q
    simp only [F, mem_filter]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      refine ⟨⟨h1, h2⟩, ?_, fun h => h2 (h htM)⟩
      rcases sides_lam hG hS hP h1 with h | h | h | h
      · exact absurd (Finset.ssubset_iff_subset_ne.mpr ⟨h, fun e => h3 (e ▸ Subset.rfl)⟩) h4
      · exact absurd h h3
      · exact fun x hx => mem_sdiff.mpr ⟨(sides_ssub h1).1 hx, fun h' => disjoint_left.mp h h' hx⟩
      · exact absurd (h htM) h2
    · rintro ⟨⟨h1, h2⟩, h3⟩
      obtain ⟨x, hx⟩ := sides_ne h1
      obtain ⟨y, hy⟩ := sides_ne hP
      exact ⟨⟨⟨h1, h2⟩, fun h => (mem_sdiff.mp (h3.1 hx)).2 (h hx)⟩, fun h => (mem_sdiff.mp (h3.1 (h.1 hy))).2 hy⟩

lemma exc_rec2 (hG : G.IsAcyclic) (hS : Conn G S) (ht : t ∈ S) : (S.card:ℚ) * (S.card - 1) * exc G S t =
    ∑ P ∈ (sides G S).filter (t ∉ ·), ∑ Q ∈ ((sides G S).filter (t ∉ ·)).filter (· ⊂ S \ P), exc G ((S \ P) \ Q) t := by
  classical
  have h1 : ∀ P ∈ (sides G S).filter (t ∉ ·), ((S.card:ℚ) - P.card) * exc G (S \ P) t =
      1 - (∑ Q ∈ ((sides G S).filter (t ∉ ·)).filter (P ⊂ ·), exc G (S \ Q) t +
        ∑ Q ∈ ((sides G S).filter (t ∉ ·)).filter (· ⊂ S \ P), exc G ((S \ P) \ Q) t) := by
    intro P hP
    obtain ⟨hP, htP⟩ := mem_filter.mp hP
    rw [← sub_sum hG hS ht hP htP, ← exc_rec hG (sides_conn (sides_compl hG hS hP)) (mem_sdiff.mpr ⟨ht, htP⟩)]
    have : ((S \ P).card:ℚ) + P.card = S.card := by exact_mod_cast card_sdiff_add_card_eq_card (sides_ssub hP).1
    rw [← this]; ring
  have h2 := sum_congr rfl h1
  rw [sum_sub_distrib, sum_add_distrib] at h2
  have h3 : ∑ P ∈ (sides G S).filter (t ∉ ·), ∑ Q ∈ ((sides G S).filter (t ∉ ·)).filter (P ⊂ ·), exc G (S \ Q) t =
      ∑ Q ∈ (sides G S).filter (t ∉ ·), ((Q.card:ℚ) - 1) * exc G (S \ Q) t := by
    rw [sum_comm' (s' := fun Q => ((sides G S).filter (t ∉ ·)).filter (· ⊂ Q)) (t' := (sides G S).filter (t ∉ ·))
      (fun P Q => by
        rw [mem_filter (s := (sides G S).filter (t ∉ ·)), mem_filter (s := (sides G S).filter (t ∉ ·))]
        exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩)]
    refine sum_congr rfl fun Q hQ => ?_
    obtain ⟨hQ, htQ⟩ := mem_filter.mp hQ
    rw [sum_const, nsmul_eq_mul]
    congr 1
    have e : ((sides G S).filter (t ∉ ·)).filter (· ⊂ Q) = (sides G S).filter (· ⊂ Q) := by
      ext R
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun h' => htQ (h.2.1 h')⟩, h.2⟩⟩
    have := card_sbelow hG hS hQ
    rw [e]
    have : (((sides G S).filter (· ⊂ Q)).card:ℚ) + 1 = Q.card := by exact_mod_cast this
    linarith
  have h4 : ∑ P ∈ (sides G S).filter (t ∉ ·), (1:ℚ) = S.card - 1 := by
    have : (((sides G S).filter (t ∉ ·)).card:ℚ) + 1 = S.card := by exact_mod_cast card_not_mem hG hS ht
    rw [sum_const, nsmul_eq_mul]; linarith
  rw [h3, h4] at h2
  have h5 : ∑ P ∈ (sides G S).filter (t ∉ ·), ((S.card:ℚ) - P.card) * exc G (S \ P) t +
      ∑ Q ∈ (sides G S).filter (t ∉ ·), ((Q.card:ℚ) - 1) * exc G (S \ Q) t =
      (S.card - 1) * ∑ P ∈ (sides G S).filter (t ∉ ·), exc G (S \ P) t := by
    rw [← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun P _ => by ring
  have h6 := exc_rec hG hS ht
  have h7 : ∑ P ∈ (sides G S).filter (t ∉ ·), exc G (S \ P) t = 1 - S.card * exc G S t := by linarith
  rw [h7] at h5
  linarith

/-- the sum of `exc` over all targets -/
noncomputable def total (G : SimpleGraph V) (S : Finset V) : ℚ := ∑ t ∈ S, exc G S t

lemma total_one (h : S.card = 1) : total G S = 1 := by
  obtain ⟨t, rfl⟩ := card_eq_one.mp h
  rw [total, sum_singleton, exc, firstWin_eq]; simp; norm_num

lemma total_rec (hG : G.IsAcyclic) (hS : Conn G S) : (S.card:ℚ) * (S.card - 1) * total G S =
    ∑ P ∈ sides G S, ∑ Q ∈ (sides G S).filter (· ⊂ S \ P), total G ((S \ P) \ Q) := by
  classical
  rw [total, mul_sum, sum_congr rfl fun t ht => exc_rec2 hG hS ht]
  have h1 : ∀ t ∈ S, ∑ P ∈ (sides G S).filter (t ∉ ·), ∑ Q ∈ ((sides G S).filter (t ∉ ·)).filter (· ⊂ S \ P), exc G ((S \ P) \ Q) t =
      ∑ P ∈ sides G S, ∑ Q ∈ (sides G S).filter (· ⊂ S \ P), if t ∈ (S \ P) \ Q then exc G ((S \ P) \ Q) t else 0 := by
    intro t ht
    rw [sum_filter]
    refine sum_congr rfl fun P hP => ?_
    by_cases h : t ∉ P
    · rw [ite_eq_left h, filter_comm, sum_filter]
      refine sum_congr rfl fun Q hQ => ?_
      by_cases h' : t ∉ Q
      · rw [ite_eq_left h', ite_eq_left (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ht, h⟩, h'⟩)]
      · rw [ite_eq_right h', ite_eq_right fun h2 => h' (mem_sdiff.mp h2).2]
    · rw [ite_eq_right h]
      exact (sum_eq_zero fun Q hQ => ite_eq_right fun h2 => h (mem_sdiff.mp (mem_sdiff.mp h2).1).2).symm
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun P hP => ?_
  rw [sum_comm]
  refine sum_congr rfl fun Q hQ => ?_
  rw [← sum_filter, total]
  refine sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [mem_filter, mem_sdiff]
  exact ⟨fun h => h.2, fun h => ⟨h.1.1, h⟩⟩

/-- the subtrees of a tree form such a system -/
noncomputable def treeSys (hG : G.IsAcyclic) : Sys V where
  T := Conn G
  sd := sides G
  S := total G
  ne h := h.1
  sub _ hP := sides_ssub hP
  pne _ hP := sides_ne hP
  compl hA hP := sides_compl hG hA hP
  lam hA hP hQ := sides_lam hG hA hP hQ
  cnt hA hP := card_sbelow hG hA hP
  tot hA := card_sides hG hA
  del hA hP := sides_conn (sides_compl hG hA hP)
  tr hA hM hMA hR h1 h2 := sides_tr hG hA hM hMA hR h1 h2
  S1 _ h := total_one h
  S2 hA := total_rec hG hA

end Sides

/-! ### The theorem -/

section Final

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

omit [DecidableEq V] in
lemma conn_univ [Fintype V] (hG : G.Connected) : Conn G univ := by
  have key : ∀ a b, G.Walk a b → Reach G univ a b := by
    intro a b p
    induction p with
    | nil => exact Relation.ReflTransGen.refl
    | cons h _ ih => exact Relation.ReflTransGen.head ⟨h, mem_univ _⟩ ih
  refine ⟨?_, fun u _ v _ => ?_⟩
  · obtain ⟨v⟩ := hG.nonempty
    exact ⟨v, mem_univ v⟩
  · obtain ⟨p⟩ := hG.preconnected u v
    exact key u v p

lemma total_eq [Fintype V] : total G univ = 2 * ∑ t, firstWin G t univ - Fintype.card V := by
  simp only [total, exc, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one, card_univ]

/-- For every tree and a uniformly random target, the first of two randomly guessing players wins with probability at least
one half. (Known: Stone, 2026.) -/
theorem half_le_random [Fintype V] (hG : G.IsTree) :
    1/2 ≤ (∑ t, firstWin G t univ) / (Fintype.card V : ℚ) := by
  have hc := conn_univ hG.1
  have hn : (0:ℚ) < Fintype.card V := by
    have := card_pos.mpr hc.1
    rw [card_univ] at this; exact_mod_cast this
  have h : 0 ≤ total G univ := (treeSys hG.2).nonneg hc
  rw [total_eq] at h
  rw [le_div_iff₀ hn]; linarith

/-- **Theorem.** For a tree with an odd number `n` of vertices and a uniformly random target, the first of two randomly
guessing players wins with probability at least `1/2 + 1/(2n²)`. -/
theorem odd_lower [Fintype V] (hG : G.IsTree) (ho : Odd (Fintype.card V)) :
    1/2 + 1/(2 * (Fintype.card V : ℚ)^2) ≤ (∑ t, firstWin G t univ) / (Fintype.card V : ℚ) := by
  have hc := conn_univ hG.1
  have hn : (0:ℚ) < Fintype.card V := by
    have := card_pos.mpr hc.1
    rw [card_univ] at this; exact_mod_cast this
  have h : 1 ≤ ((univ : Finset V).card:ℚ) * total G univ := Sys.odd_bound (s := treeSys hG.2) hc (by rwa [card_univ])
  rw [card_univ, total_eq] at h
  rw [le_div_iff₀ hn]
  have e : (1/2 + 1/(2 * (Fintype.card V : ℚ)^2)) * Fintype.card V = (Fintype.card V + 1/(Fintype.card V : ℚ))/2 := by
    field_simp
  have h2 : 1/(Fintype.card V : ℚ) ≤ 2 * ∑ t, firstWin G t univ - Fintype.card V := by
    rw [div_le_iff₀ hn]; linarith
  rw [e]; linarith

/-- `G` is the star with centre `c` -/
def IsStar (G : SimpleGraph V) (c : V) : Prop := ∀ a b, G.Adj a b ↔ a ≠ b ∧ (a = c ∨ b = c)

lemma star_comp {c t : V} (hG : IsStar G c) {S : Finset V} (hc : c ∈ S) (ht : t ∈ S) : comp G S t = S := by
  have h1 : ∀ v ∈ S, Reach G S c v := by
    intro v hv
    by_cases e : v = c
    · rw [e]; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨(hG c v).mpr ⟨Ne.symm e, Or.inl rfl⟩, hv⟩
  ext v
  rw [mem_comp]
  exact ⟨fun h => h.1, fun h => ⟨h, ((h1 t ht).symm' hc).trans' (h1 v h)⟩⟩

lemma star_centre {c : V} (hG : IsStar G c) : ∀ k, ∀ S : Finset V, S.card = k → c ∈ S →
    (k:ℚ) * firstWin G c S = (k + if Odd k then 1 else 0) / 2 := by
  intro k
  induction k with
  | zero => intro S h hc; exact absurd (card_pos.mpr ⟨c, hc⟩) (by omega)
  | succ k ih =>
    intro S hS hc
    have h1 : ∀ v ∈ S.erase c, (k:ℚ) * (1 - firstWin G c (comp G (S.erase v) c)) = k - (k + if Odd k then 1 else 0) / 2 := by
      intro v hv
      obtain ⟨hv1, hv2⟩ := mem_erase.mp hv
      have hc' : c ∈ S.erase v := mem_erase.mpr ⟨Ne.symm hv1, hc⟩
      rw [star_comp hG hc' hc', mul_sub, ih _ (by rw [card_erase_of_mem hv2]; omega) hc']; ring
    have hk : ((k + 1 : ℕ):ℚ) ≠ 0 := by positivity
    have h2 : ((k+1:ℕ):ℚ) * firstWin G c S = 1 + ∑ v ∈ S.erase c, (1 - firstWin G c (comp G (S.erase v) c)) := by
      rw [firstWin_eq, hS]; field_simp
    rw [h2]
    have hce : (S.erase c).card = k := by rw [card_erase_of_mem hc]; omega
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      rw [card_eq_zero.mp hce]; simp
    · have hk0 : (k:ℚ) ≠ 0 := by exact_mod_cast h0.ne'
      have h3 : ∑ v ∈ S.erase c, (1 - firstWin G c (comp G (S.erase v) c)) = k - (k + if Odd k then 1 else 0) / 2 := by
        have h4 := sum_congr rfl h1
        rw [← mul_sum, sum_const, nsmul_eq_mul, hce] at h4
        exact mul_left_cancel₀ hk0 h4
      rw [h3]
      by_cases ho : Odd k
      · have : ¬ Odd (k+1) := by rw [Nat.odd_iff] at ho ⊢; omega
        rw [ite_eq_left ho, ite_eq_right this]; push_cast; ring
      · have : Odd (k+1) := by rw [Nat.odd_iff] at ho ⊢; omega
        rw [ite_eq_right ho, ite_eq_left this]; push_cast; ring

lemma star_leaf {c l : V} (hG : IsStar G c) (hl : l ≠ c) : ∀ k, ∀ S : Finset V, S.card = k → c ∈ S → l ∈ S → firstWin G l S = 1/2 := by
  intro k
  induction k with
  | zero => intro S h hc; exact absurd (card_pos.mpr ⟨c, hc⟩) (by omega)
  | succ k ih =>
    intro S hS hc hlS
    have hcl : c ∈ S.erase l := mem_erase.mpr ⟨hl.symm, hc⟩
    have h1 : comp G (S.erase c) l = {l} := by
      refine comp_eq (mem_singleton_self _) ?_ ?_ ?_
      · exact singleton_subset_iff.mpr (mem_erase.mpr ⟨hl, hlS⟩)
      · intro v hv; rw [mem_singleton.mp hv]; exact Relation.ReflTransGen.refl
      · intro a ha b hb hab
        rw [mem_singleton.mp ha] at hab
        rcases ((hG l b).mp hab).2 with h | h
        · exact absurd h hl
        · exact absurd h (mem_erase.mp hb).1
    have h2 : firstWin G l {l} = 1 := by rw [firstWin_eq]; simp
    have h3 : ∀ v ∈ (S.erase l).erase c, 1 - firstWin G l (comp G (S.erase v) l) = 1/2 := by
      intro v hv
      obtain ⟨hv1, hv2⟩ := mem_erase.mp hv
      obtain ⟨hv2, hv3⟩ := mem_erase.mp hv2
      have hc' : c ∈ S.erase v := mem_erase.mpr ⟨Ne.symm hv1, hc⟩
      have hl' : l ∈ S.erase v := mem_erase.mpr ⟨Ne.symm hv2, hlS⟩
      rw [star_comp hG hc' hl', ih _ (by rw [card_erase_of_mem hv3]; omega) hc' hl']; norm_num
    rw [firstWin_eq, ← add_sum_erase _ _ hcl, h1, h2, sum_congr rfl h3, sum_const, nsmul_eq_mul]
    have c1 : (((S.erase l).erase c).card:ℚ) + 2 = S.card := by
      have h4 := card_erase_add_one hcl
      have h5 := card_erase_add_one hlS
      exact_mod_cast (by omega : ((S.erase l).erase c).card + 2 = S.card)
    have c2 : (S.card:ℚ) ≠ 0 := by rw [hS]; positivity
    rw [div_eq_iff c2, ← c1]; ring

/-- the value of the star -/
theorem star_value [Fintype V] {c : V} (hG : IsStar G c) :
    (∑ t, firstWin G t univ) / (Fintype.card V : ℚ) =
      1/2 + if Odd (Fintype.card V) then 1/(2 * (Fintype.card V : ℚ)^2) else 0 := by
  have hn : (0:ℚ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨c⟩
  have h1 := star_centre hG _ univ card_univ (mem_univ c)
  have h2 : ∑ t ∈ univ.erase c, firstWin G t univ = ((Fintype.card V : ℚ) - 1) * (1/2) := by
    rw [sum_congr rfl fun t ht => star_leaf hG (mem_erase.mp ht).1 _ univ rfl (mem_univ c) (mem_univ t), sum_const, nsmul_eq_mul]
    have : ((univ.erase c).card:ℚ) + 1 = Fintype.card V := by
      rw [← card_univ (α := V)]; exact_mod_cast card_erase_add_one (mem_univ c)
    rw [← this]; ring
  have h3 : firstWin G c univ = ((Fintype.card V : ℚ) + if Odd (Fintype.card V) then 1 else 0) / 2 / Fintype.card V := by
    rw [eq_div_iff hn.ne', mul_comm]; exact h1
  rw [← add_sum_erase _ _ (mem_univ c), h2, h3]
  split_ifs <;> field_simp <;> ring

/-- **The lower half of Conjecture 5.3 of Boppana and Lewis.** No tree is worse for the first player than the star with the
same number of vertices. -/
theorem star_le_tree [Fintype V] {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} {c : W} (hH : IsStar H c)
    (hG : G.IsTree) (h : Fintype.card W = Fintype.card V) :
    (∑ t, firstWin H t univ) / (Fintype.card W : ℚ) ≤ (∑ t, firstWin G t univ) / (Fintype.card V : ℚ) := by
  rw [star_value hH, h]
  by_cases ho : Odd (Fintype.card V)
  · rw [ite_eq_left ho]; exact odd_lower hG ho
  · rw [ite_eq_right ho, add_zero]; exact half_le_random hG

end Final

end OAMD.TreeSearch
