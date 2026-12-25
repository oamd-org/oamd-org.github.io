import Main

/-!
Independent restatement. Nothing below uses a definition of `Main.lean` in a statement: density
matrices, pure states, overlaps, vertex labellings and `K₄` minors are written out from Mathlib notions.
An edge weighting is a function on `G.edgeSet`.
-/

open Matrix
open scoped ComplexOrder

namespace OAMD.EventGraphAudit

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- `r` lists the overlaps `Tr (ρ_u ρ_v)` of the family `ρ` on the edges of `G`. -/
abbrev Overlaps {n : ℕ} (ρ : V → Matrix (Fin n) (Fin n) ℂ) (r : G.edgeSet → ℝ) : Prop :=
  ∀ (u v : V) (h : G.Adj u v), ((r ⟨s(u, v), G.mem_edgeSet.2 h⟩ : ℝ) : ℂ) = (ρ u * ρ v).trace

/-- All density matrices. -/
abbrev quantum : Set (G.edgeSet → ℝ) :=
  {r | ∃ (n : ℕ) (ρ : V → Matrix (Fin n) (Fin n) ℂ),
    (∀ v, (ρ v).PosSemidef ∧ (ρ v).trace = 1) ∧ Overlaps G ρ r}

/-- Projectors on unit vectors. -/
abbrev pure : Set (G.edgeSet → ℝ) :=
  {r | ∃ (n : ℕ) (ρ : V → Matrix (Fin n) (Fin n) ℂ),
    (∀ v, ∃ ψ : Fin n → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ ρ v = vecMulVec ψ (star ψ)) ∧ Overlaps G ρ r}

/-- Density matrices diagonal in one common orthonormal basis. -/
abbrev incoherent : Set (G.edgeSet → ℝ) :=
  {r | ∃ (n : ℕ) (ρ : V → Matrix (Fin n) (Fin n) ℂ),
    (∀ v, (ρ v).PosSemidef ∧ (ρ v).trace = 1) ∧
    (∃ U : Matrix (Fin n) (Fin n) ℂ, Uᴴ * U = 1 ∧ ∀ v i j, i ≠ j → (U * ρ v * Uᴴ) i j = 0) ∧
    Overlaps G ρ r}

/-- The event graph polytope: hull of the `0/1` weightings "the ends have equal labels". -/
abbrev polytope : Set (G.edgeSet → ℝ) :=
  convexHull ℝ {r | ∃ c : V → V, ∀ (u v : V) (h : G.Adj u v),
    (c u = c v → r ⟨s(u, v), G.mem_edgeSet.2 h⟩ = 1) ∧
    (c u ≠ c v → r ⟨s(u, v), G.mem_edgeSet.2 h⟩ = 0)}

/-- Four disjoint connected vertex sets with an edge between any two of them. -/
abbrev K4Minor : Prop :=
  ∃ f : V → Option (Fin 4), (∀ i, (G.induce {v | f v = some i}).Connected) ∧
    ∀ i j, i ≠ j → ∃ u v, f u = some i ∧ f v = some j ∧ G.Adj u v

omit [Fintype V] in
/-- The `0/1` lists of vertex labellings are the lists of Definition 6.3 of the source: the values are
`0` and `1`, and an edge whose ends are joined by a path of edges of value `1` has the value `1`. -/
theorem labellings_iff (r : G.edgeSet → ℝ) :
    (∃ c : V → V, ∀ (u v : V) (h : G.Adj u v),
      (c u = c v → r ⟨s(u, v), G.mem_edgeSet.2 h⟩ = 1) ∧
      (c u ≠ c v → r ⟨s(u, v), G.mem_edgeSet.2 h⟩ = 0)) ↔
    (∀ e, r e = 0 ∨ r e = 1) ∧ ∀ (u v : V) (h : G.Adj u v),
      Relation.ReflTransGen (fun x y => ∃ h : G.Adj x y, r ⟨s(x, y), G.mem_edgeSet.2 h⟩ = 1) u v →
        r ⟨s(u, v), G.mem_edgeSet.2 h⟩ = 1 :=
  OAMD.EventGraph.isDeterministic_iff G r

/-- Conjecture 7.39 and the question `C(G) = Q(G)|inc`: true exactly when every edge has an endpoint
of degree one. -/
theorem incoherent_iff :
    (Convex ℝ (incoherent G) ↔
      ∀ u v, G.Adj u v → (∀ w, G.Adj u w → w = v) ∨ (∀ w, G.Adj v w → w = u)) ∧
    (incoherent G = polytope G ↔
      ∀ u v, G.Adj u v → (∀ w, G.Adj u w → w = v) ∨ (∀ w, G.Adj v w → w = u)) :=
  OAMD.EventGraph.incoherent_classification G

/-- Without `K₄` minor the quantum set and the pure quantum set are equal. -/
theorem quantum_eq_pure (h : ¬ K4Minor G) : quantum G = pure G :=
  (OAMD.EventGraph.convex_of_partialTwoTree (OAMD.EventGraph.partialTwoTree_of_no_minor h)).2.1

/-- Corollary 7.15, Conjectures 7.22 and 7.23, and `C(G) ⊆ Q(G)`: true exactly without `K₄` minor. -/
theorem quantum_iff :
    (Convex ℝ (quantum G) ↔ ¬ K4Minor G) ∧ (Convex ℝ (pure G) ↔ ¬ K4Minor G) ∧
    (quantum G = convexHull ℝ (pure G) ↔ ¬ K4Minor G) ∧ (polytope G ⊆ quantum G ↔ ¬ K4Minor G) :=
  OAMD.EventGraph.quantum_classification G

/-- The complete graph on four vertices: neither quantum set is convex. -/
theorem complete_four : ¬ Convex ℝ (quantum (⊤ : SimpleGraph (Fin 4))) ∧
    ¬ Convex ℝ (pure (⊤ : SimpleGraph (Fin 4))) := by
  have h : K4Minor (⊤ : SimpleGraph (Fin 4)) := by
    refine ⟨some, fun i => ?_, fun i j hij => ⟨i, j, rfl, rfl, by simpa using hij⟩⟩
    exact { preconnected := fun x y => by
              have : x = y := Subtype.ext ((Option.some.inj x.2).trans (Option.some.inj y.2).symm)
              rw [this]
            nonempty := ⟨⟨i, rfl⟩⟩ }
  exact ⟨fun hc => ((quantum_iff _).1.1 hc) h, fun hc => ((quantum_iff _).2.1.1 hc) h⟩

/-- The path `0 - 1 - 2 - 3`: the incoherent set is not convex. -/
theorem path_four :
    ¬ Convex ℝ (incoherent (SimpleGraph.fromRel fun i j : Fin 4 => i.val + 1 = j.val)) := by
  intro hc
  rcases (incoherent_iff _).1.1 hc 1 2 (by simp [SimpleGraph.fromRel_adj]) with h | h
  · exact absurd (h 0 (by simp [SimpleGraph.fromRel_adj])) (by decide)
  · exact absurd (h 3 (by simp [SimpleGraph.fromRel_adj])) (by decide)

/-- The four-state inequality, for density matrices of any size. -/
theorem four_states {n : ℕ} {a b c d : Matrix (Fin n) (Fin n) ℂ}
    (ha : a.PosSemidef ∧ a.trace = 1) (hb : b.PosSemidef ∧ b.trace = 1)
    (hc : c.PosSemidef ∧ c.trace = 1) (hd : d.PosSemidef ∧ d.trace = 1)
    (hac : (a * c).trace = 0) (hbd : (b * d).trace = 0) (had : (a * d).trace = 0) :
    (b * c).trace ≤ (1 - (a * b).trace) * (1 - (c * d).trace) :=
  OAMD.EventGraph.four_state_bound ha hb hc hd hac hbd had

/-- Five overlaps of four states are fixed. This is the exact range of the sixth. -/
theorem diamond :
    {x : ℝ | ∃ (n : ℕ) (a b c d : Matrix (Fin n) (Fin n) ℂ),
      (a.PosSemidef ∧ a.trace = 1) ∧ (b.PosSemidef ∧ b.trace = 1) ∧
      (c.PosSemidef ∧ c.trace = 1) ∧ (d.PosSemidef ∧ d.trace = 1) ∧
      (a * b).trace = 1 / 2 ∧ (c * d).trace = 1 / 2 ∧
      (a * c).trace = 0 ∧ (a * d).trace = 0 ∧ (b * d).trace = 0 ∧ (x : ℂ) = (b * c).trace} =
    Set.Icc 0 (1 / 4) :=
  OAMD.EventGraph.diamond_range

#print axioms labellings_iff
#print axioms incoherent_iff
#print axioms quantum_eq_pure
#print axioms quantum_iff
#print axioms complete_four
#print axioms path_four
#print axioms four_states
#print axioms diamond

end OAMD.EventGraphAudit
