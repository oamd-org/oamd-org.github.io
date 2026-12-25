import Main

/-! Restatement from scratch. Only Mathlib notions occur in the statements. -/

open Finset

/-- The component of `t` in the subgraph of `G` induced on `S`, as a finite set (empty if `t ∉ S`). -/
noncomputable def componentOf {V : Type*} (G : SimpleGraph V) (t : V) (S : Finset V) : Finset V := by
  classical exact S.filter fun w => ∃ (ht : t ∈ (S : Set V)) (hw : w ∈ (S : Set V)),
    (G.induce (S : Set V)).Reachable ⟨t, ht⟩ ⟨w, hw⟩

/-- `W S` is the probability that the player to move wins when the current tree has vertex set `S` and the target is `t`: the
guess `v` is uniform in `S`; `v = t` wins; otherwise the opponent moves on the component of `t` in `S` without `v`. -/
def IsRandomPlayWin {V : Type*} [DecidableEq V] (G : SimpleGraph V) (t : V) (W : Finset V → ℚ) : Prop :=
  ∀ S : Finset V, t ∈ S →
    W S = ∑ v ∈ S, (1 / (S.card : ℚ)) * (if v = t then 1 else 1 - W (componentOf G t (S.erase v)))

lemma componentOf_eq {V : Type*} (G : SimpleGraph V) (t : V) (S : Finset V) (ht : t ∈ S) :
    componentOf G t S = OAMD.TreeSearch.comp G S t := by
  classical
  ext w
  rw [OAMD.TreeSearch.mem_comp, componentOf, mem_filter]
  refine and_congr_right fun hw => ?_
  constructor
  · rintro ⟨h1, h2, ⟨p⟩⟩
    have key : ∀ a b : (S : Set V), (G.induce (S : Set V)).Walk a b → OAMD.TreeSearch.Reach G S a.1 b.1 := by
      intro a b p
      induction p with
      | nil => exact Relation.ReflTransGen.refl
      | cons h _ ih => exact Relation.ReflTransGen.head ⟨h, by exact_mod_cast Subtype.property _⟩ ih
    exact key _ _ p
  · intro r
    have r' : Relation.ReflTransGen (fun a b => G.Adj a b ∧ b ∈ S) t w := r
    refine ⟨mem_coe.mpr ht, mem_coe.mpr hw, ?_⟩
    clear r
    induction r' with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail h1 h ih =>
      rename_i b c
      have hb : b ∈ S := by
        rcases Relation.ReflTransGen.cases_tail h1 with h | ⟨_, _, h⟩
        · rw [h]; exact ht
        · exact h.2
      refine (ih hb).trans (SimpleGraph.Adj.reachable ?_)
      exact h.1

lemma isRandomPlayWin_unique {V : Type*} [DecidableEq V] {G : SimpleGraph V} {t : V} {W : Finset V → ℚ}
    (hW : IsRandomPlayWin G t W) : ∀ n, ∀ S : Finset V, S.card ≤ n → t ∈ S → W S = OAMD.TreeSearch.firstWin G t S := by
  intro n
  induction n with
  | zero => intro S h ht; exact absurd (card_pos.mpr ⟨t, ht⟩) (by omega)
  | succ n ih =>
    intro S hS ht
    rw [hW S ht, OAMD.TreeSearch.firstWin_eq, ← mul_sum, ← add_sum_erase _ _ ht, ite_eq_left rfl]
    have : ∑ v ∈ S.erase t, (if v = t then (1:ℚ) else 1 - W (componentOf G t (S.erase v))) =
        ∑ v ∈ S.erase t, (1 - OAMD.TreeSearch.firstWin G t (OAMD.TreeSearch.comp G (S.erase v) t)) := by
      refine sum_congr rfl fun v hv => ?_
      obtain ⟨h1, h2⟩ := mem_erase.mp hv
      have ht' : t ∈ S.erase v := mem_erase.mpr ⟨fun h => h1 h.symm, ht⟩
      rw [ite_eq_right h1, componentOf_eq _ _ _ ht', ih]
      · have h3 := card_le_card (OAMD.TreeSearch.comp_subset G (S.erase v) t)
        have h4 := card_erase_lt_of_mem h2
        omega
      · exact OAMD.TreeSearch.mem_comp.mpr ⟨ht', Relation.ReflTransGen.refl⟩
    rw [this]; ring

/-- The win probability exists, so the main statement is not vacuous. -/
theorem audit_exists {V : Type*} [DecidableEq V] (G : SimpleGraph V) (t : V) : ∃ W, IsRandomPlayWin G t W := by
  refine ⟨OAMD.TreeSearch.firstWin G t, fun S ht => ?_⟩
  rw [OAMD.TreeSearch.firstWin_eq, ← mul_sum, ← add_sum_erase _ _ ht, ite_eq_left rfl]
  have : ∑ v ∈ S.erase t, (if v = t then (1:ℚ) else 1 - OAMD.TreeSearch.firstWin G t (componentOf G t (S.erase v))) =
      ∑ v ∈ S.erase t, (1 - OAMD.TreeSearch.firstWin G t (OAMD.TreeSearch.comp G (S.erase v) t)) := by
    refine sum_congr rfl fun v hv => ?_
    obtain ⟨h1, h2⟩ := mem_erase.mp hv
    rw [ite_eq_right h1, componentOf_eq _ _ _ (mem_erase.mpr ⟨fun h => h1 h.symm, ht⟩)]
  rw [this]; ring

/-- Probability that the first player wins on the whole tree when the target is uniformly random as well: the mean of `W t` over
the targets `t`. -/
def meanWin {V : Type*} [Fintype V] (W : V → Finset V → ℚ) : ℚ := ∑ t, (1 / (Fintype.card V : ℚ)) * W t univ

lemma meanWin_eq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {W : V → Finset V → ℚ}
    (hW : ∀ t, IsRandomPlayWin G t (W t)) :
    meanWin W = (∑ t, OAMD.TreeSearch.firstWin G t univ) / (Fintype.card V : ℚ) := by
  rw [meanWin, ← mul_sum, one_div_mul_eq_div, sum_congr rfl fun t _ => isRandomPlayWin_unique (hW t) _ univ le_rfl (mem_univ t)]

/-- **Main theorem.** On a tree with an odd number `n` of vertices the first player wins with probability at least
`1/2 + 1/(2n²)`. -/
theorem audit_odd {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : G.IsTree) (hn : Odd (Fintype.card V))
    (W : V → Finset V → ℚ) (hW : ∀ t, IsRandomPlayWin G t (W t)) :
    1 / 2 + 1 / (2 * (Fintype.card V : ℚ) ^ 2) ≤ meanWin W := by
  rw [meanWin_eq hW]; exact OAMD.TreeSearch.odd_lower hG hn

/-- On every tree the first player wins with probability at least one half. -/
theorem audit_half {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : G.IsTree)
    (W : V → Finset V → ℚ) (hW : ∀ t, IsRandomPlayWin G t (W t)) : 1 / 2 ≤ meanWin W := by
  rw [meanWin_eq hW]; exact OAMD.TreeSearch.half_le_random hG

/-- The star with centre `c` (every other vertex is adjacent to `c` and to nothing else) has exactly these values. -/
theorem audit_star {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (c : V)
    (hG : ∀ a b, G.Adj a b ↔ a ≠ b ∧ (a = c ∨ b = c)) (W : V → Finset V → ℚ) (hW : ∀ t, IsRandomPlayWin G t (W t)) :
    meanWin W = 1 / 2 + if Odd (Fintype.card V) then 1 / (2 * (Fintype.card V : ℚ) ^ 2) else 0 := by
  rw [meanWin_eq hW]; exact OAMD.TreeSearch.star_value hG

/-- **Conjecture 5.3 of Boppana and Lewis, lower half.** The first player does at least as well on a tree `G` as on the star
`H` with the same number of vertices. -/
theorem audit_star_le_tree {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    (G : SimpleGraph V) (hG : G.IsTree) (H : SimpleGraph U) (c : U) (hH : ∀ a b, H.Adj a b ↔ a ≠ b ∧ (a = c ∨ b = c))
    (hcard : Fintype.card U = Fintype.card V)
    (W : V → Finset V → ℚ) (hW : ∀ t, IsRandomPlayWin G t (W t))
    (W' : U → Finset U → ℚ) (hW' : ∀ t, IsRandomPlayWin H t (W' t)) : meanWin W' ≤ meanWin W := by
  rw [meanWin_eq hW, meanWin_eq hW']; exact OAMD.TreeSearch.star_le_tree hH hG hcard

/-- Sanity check: the star in `audit_star` is a tree, so the comparison is not about an empty class. -/
theorem audit_star_isTree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (c : V)
    (hG : ∀ a b, G.Adj a b ↔ a ≠ b ∧ (a = c ∨ b = c)) : G.IsTree := by
  have hconn : G.Connected := by
    haveI : Nonempty V := ⟨c⟩
    refine ⟨fun a b => ?_⟩
    have h : ∀ a, G.Reachable c a := by
      intro a
      by_cases e : a = c
      · rw [e]
      · exact ((hG c a).mpr ⟨Ne.symm e, Or.inl rfl⟩).reachable
    exact (h a).symm.trans (h b)
  refine ⟨hconn, ?_⟩
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro a b hab
  rw [SimpleGraph.isBridge_iff]
  have key : ∀ x y, G.Adj x y → x = c → ¬ (G.deleteEdges {s(x, y)}).Reachable x y := by
    rintro x y hxy rfl ⟨p⟩
    have hne := ((hG x y).mp hxy).1
    cases h : p.reverse with
    | nil => exact hne rfl
    | cons h' q =>
      rename_i z
      rw [SimpleGraph.deleteEdges_adj] at h'
      rcases ((hG y z).mp h'.1).2 with e | e
      · exact hne e.symm
      · subst e; exact h'.2 (by rw [Set.mem_singleton_iff, Sym2.eq_swap])
  rcases ((hG a b).mp hab).2 with e | e
  · exact key a b hab e
  · intro h
    refine key b a hab.symm e ?_
    rw [Sym2.eq_swap]; exact h.symm

#print axioms audit_exists
#print axioms audit_odd
#print axioms audit_half
#print axioms audit_star
#print axioms audit_star_le_tree
#print axioms audit_star_isTree
