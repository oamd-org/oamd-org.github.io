import Main

/-! The main statements again, written only with Mathlib's `SimpleGraph`, its distance
`SimpleGraph.dist`, finite counting and infinite sums, without the definitions of `Main.lean`.

`M` is the number of independent uniform vertices drawn, with repetition, until the drawn set
resolves `G`.  The probability `P(M > t)` is the proportion of the `n^t` sequences of `t` vertices
whose entries do not resolve `G`.  Further `E[M] = ∑ P(M > t)` and `E[M^2] = ∑ (2t+1) P(M > t)`. -/

namespace Audit

open SimpleGraph

/-- some two different vertices have equal distances from every entry of the sequence `f` -/
def Unresolved {V : Type*} (G : SimpleGraph V) {t : ℕ} (f : Fin t → V) : Prop :=
  ∃ x y : V, x ≠ y ∧ ∀ a : Fin t, G.dist (f a) x = G.dist (f a) y

/-- some two different edges have equal distances from every entry of the sequence `f` -/
def EdgeUnresolved {V : Type*} (G : SimpleGraph V) {t : ℕ} (f : Fin t → V) : Prop :=
  ∃ x y x' y' : V, G.Adj x y ∧ G.Adj x' y' ∧ s(x, y) ≠ s(x', y') ∧
    ∀ a : Fin t, min (G.dist (f a) x) (G.dist (f a) y) = min (G.dist (f a) x') (G.dist (f a) y')

/-- `P(M > t)` in the vertex version -/
noncomputable def tail {V : Type*} (G : SimpleGraph V) (t : ℕ) : ℝ :=
  (Nat.card {f : Fin t → V // Unresolved G f} : ℝ) / (Nat.card V : ℝ) ^ t

/-- `P(M > t)` in the edge version -/
noncomputable def edgeTail {V : Type*} (G : SimpleGraph V) (t : ℕ) : ℝ :=
  (Nat.card {f : Fin t → V // EdgeUnresolved G f} : ℝ) / (Nat.card V : ℝ) ^ t

/-- `E[M^2] - E[M]^2` for a time with tail probabilities `p` -/
noncomputable def var (p : ℕ → ℝ) : ℝ := ∑' t : ℕ, (2 * (t : ℝ) + 1) * p t - (∑' t : ℕ, p t) ^ 2

theorem tail_eq {V : Type*} [Fintype V] (G : SimpleGraph V) :
    tail G = OAMD.ResolvingTime.surv G := by
  classical
  funext t
  have key : ∀ f : Fin t → V, Unresolved G f ↔ ¬ OAMD.ResolvingTime.Resolves G (Set.range f) := by
    intro f
    simp only [Unresolved, OAMD.ResolvingTime.Resolves, not_forall, Set.mem_range, exists_prop,
      not_exists, not_and, not_not, forall_exists_index, forall_apply_eq_imp_iff]
  unfold tail OAMD.ResolvingTime.surv
  rw [Nat.card_congr (Equiv.subtypeEquivRight key), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem edgeTail_eq {V : Type*} [Fintype V] (G : SimpleGraph V) :
    edgeTail G = OAMD.ResolvingTime.survP (OAMD.ResolvingTime.EResolves G) := by
  classical
  funext t
  have key : ∀ f : Fin t → V,
      EdgeUnresolved G f ↔ ¬ OAMD.ResolvingTime.EResolves G (Set.range f) := by
    intro f
    simp only [EdgeUnresolved, OAMD.ResolvingTime.EResolves, not_forall, Set.mem_range, exists_prop,
      not_exists, not_and, not_not, forall_exists_index, forall_apply_eq_imp_iff]
  unfold edgeTail OAMD.ResolvingTime.survP OAMD.ResolvingTime.cnt
  rw [Nat.card_congr (Equiv.subtypeEquivRight key), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr!

/-- What it means that the graphs named in the paper are the only minimisers, for a quantity `v`
attached to `G`. -/
def LeastOnlyAt {V : Type*} [Fintype V] (G : SimpleGraph V) (v : ℝ) : Prop :=
  (Odd (Fintype.card V) →
    (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) ^ 2 ≤ v ∧
    (v = (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) ^ 2 ↔
      Nonempty (G ≃g cycleGraph (Fintype.card V)))) ∧
  (Even (Fintype.card V) → Fintype.card V ≤ 10 →
    3 * ((Fintype.card V : ℝ) - 2) / ((Fintype.card V : ℝ) - 1) ^ 2 ≤ v ∧
    (v = 3 * ((Fintype.card V : ℝ) - 2) / ((Fintype.card V : ℝ) - 1) ^ 2 ↔
      Nonempty (G ≃g pathGraph (Fintype.card V)))) ∧
  (Even (Fintype.card V) → 12 ≤ Fintype.card V →
    2 * (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 2) ^ 2 ≤ v ∧
    (v = 2 * (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 2) ^ 2 ↔
      Nonempty (G ≃g cycleGraph (Fintype.card V))))

/-- Theorem 1, with convergence of both series. -/
theorem vertices {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (hn : 4 ≤ Fintype.card V) :
    Summable (tail G) ∧ Summable (fun t : ℕ => (2 * (t : ℝ) + 1) * tail G t) ∧
      LeastOnlyAt G (var (tail G)) := by
  rw [tail_eq]
  exact ⟨(OAMD.ResolvingTime.summable_surv G hG).1, (OAMD.ResolvingTime.summable_surv G hG).2,
    OAMD.ResolvingTime.min_variance_vertices G hG hn⟩

/-- Theorem 2, with convergence of both series. -/
theorem edges {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (hn : 4 ≤ Fintype.card V) :
    Summable (edgeTail G) ∧ Summable (fun t : ℕ => (2 * (t : ℝ) + 1) * edgeTail G t) ∧
      LeastOnlyAt G (var (edgeTail G)) := by
  have := hG.nonempty
  rw [edgeTail_eq]
  have h := OAMD.ResolvingTime.summable_survP (OAMD.ResolvingTime.EResolves G)
    OAMD.ResolvingTime.eresolves_mono (OAMD.ResolvingTime.eresolves_univ hG)
  exact ⟨h.1, h.2, OAMD.ResolvingTime.min_variance_edges G hG hn⟩

/-- Theorem 3. The left side is twice the number of unordered bad pairs. -/
theorem many_bad_pairs {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (a b c d : V) (hb : G.Adj a b) (hc : G.Adj a c) (hd : G.Adj a d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) :
    2 * Fintype.card V ≤ 6 + Nat.card {p : V × V // p.1 ≠ p.2 ∧
      ∃ x y : V, x ≠ y ∧ G.dist p.1 x = G.dist p.1 y ∧ G.dist p.2 x = G.dist p.2 y} := by
  have h := OAMD.ResolvingTime.badPairs_ge hG fun h2 => by
    rcases h2 a b c d hb hc hd with h | h | h
    · exact hbc h
    · exact hcd h
    · exact hbd h
  have e : OAMD.ResolvingTime.badPairs G = Nat.card {p : V × V // p.1 ≠ p.2 ∧
      ∃ x y : V, x ≠ y ∧ G.dist p.1 x = G.dist p.1 y ∧ G.dist p.2 x = G.dist p.2 y} := by
    unfold OAMD.ResolvingTime.badPairs
    refine Nat.card_congr (Equiv.subtypeEquivRight fun p => and_congr_right fun _ => ?_)
    unfold OAMD.ResolvingTime.Resolves
    push Not
    refine exists_congr fun x => exists_congr fun y => and_congr_right fun _ => ?_
    constructor
    · exact fun h => ⟨h _ (Or.inl rfl), h _ (Or.inr rfl)⟩
    · rintro ⟨h1, h2⟩ s (rfl | hs)
      · exact h1
      · rw [Set.mem_singleton_iff.1 hs]; exact h2
  omega

/-- The definitions give the right numbers in small cases: `P_4`, `C_5` and `C_12`. -/
theorem small_values : var (tail (pathGraph 4)) = 2 / 3 ∧ var (tail (cycleGraph 5)) = 5 / 16 ∧
    var (tail (cycleGraph 12)) = 6 / 25 := by
  have p := (vertices (pathGraph 4) (connected_pathGraph_add_one 3) (by simp)).2.2.2.1
    (by rw [Fintype.card_fin]; exact ⟨2, rfl⟩) (by simp)
  have c := (vertices (cycleGraph 5) connected_cycleGraph_add_one (by simp)).2.2.1
    (by rw [Fintype.card_fin]; exact ⟨2, rfl⟩)
  have e := (vertices (cycleGraph 12) connected_cycleGraph_add_one (by simp)).2.2.2.2
    (by rw [Fintype.card_fin]; exact ⟨6, rfl⟩) (by simp)
  rw [Fintype.card_fin] at p c e
  refine ⟨(p.2.2 ⟨Iso.refl⟩).trans ?_, (c.2.2 ⟨Iso.refl⟩).trans ?_, (e.2.2 ⟨Iso.refl⟩).trans ?_⟩ <;>
    norm_num

/-- Proposition 6 in the form that matters for the question: for arbitrarily large `n` the complete
graph does not maximise the variance among connected graphs of order `n`. -/
theorem complete_graph_not_maximal (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ∃ (V : Type) (G : SimpleGraph V), Nat.card V = n ∧ G.Connected ∧
      var (tail (⊤ : SimpleGraph V)) ≤ 3 / 4 * (n : ℝ) ^ 2 ∧ 4 / 5 * (n : ℝ) ^ 2 ≤ var (tail G) := by
  obtain ⟨h1, h2, h3, h4⟩ := OAMD.ResolvingTime.complete_graph_not_maximal (N + 22) (by omega)
  refine ⟨2 * 2 ^ (N + 22) + 1, ?_, _, OAMD.ResolvingTime.Gr (N + 22),
    by rw [Nat.card_eq_fintype_card, h2], h1, ?_, ?_⟩
  · have : N + 22 < 2 ^ (N + 22) := Nat.lt_two_pow_self
    omega
  · rw [tail_eq]; exact h3
  · rw [tail_eq]; exact h4

end Audit

#print axioms Audit.vertices
#print axioms Audit.edges
#print axioms Audit.many_bad_pairs
#print axioms Audit.small_values
#print axioms Audit.complete_graph_not_maximal
