import Main

/-!
Independent restatement. Nothing below uses a definition of `Main.lean` in a statement: density
matrices, pure states, overlaps and the boundary are written out from Mathlib notions.
A list of overlaps is a function on `G.edgeSet`.
-/

open Matrix
open scoped ComplexOrder

namespace OAMD.FiveStatesAudit

variable {V : Type} (G : SimpleGraph V)

/-- `r` lists the overlaps `Tr (ρ_u ρ_v)` of the family `ρ` on the edges of `G`. -/
abbrev Overlaps {n : ℕ} (ρ : V → Matrix (Fin n) (Fin n) ℂ) (r : G.edgeSet → ℝ) : Prop :=
  ∀ (u v : V) (h : G.Adj u v), ((r ⟨s(u, v), G.mem_edgeSet.2 h⟩ : ℝ) : ℂ) = (ρ u * ρ v).trace

/-- `Q(G)`: all density matrices. -/
abbrev quantum : Set (G.edgeSet → ℝ) :=
  {r | ∃ (n : ℕ) (ρ : V → Matrix (Fin n) (Fin n) ℂ),
    (∀ v, (ρ v).PosSemidef ∧ (ρ v).trace = 1) ∧ Overlaps G ρ r}

/-- `Q(G)|pure`: projectors on unit vectors. -/
abbrev pure : Set (G.edgeSet → ℝ) :=
  {r | ∃ (n : ℕ) (ρ : V → Matrix (Fin n) (Fin n) ℂ),
    (∀ v, ∃ ψ : Fin n → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ ρ v = vecMulVec ψ (star ψ)) ∧ Overlaps G ρ r}

/-- Every pure list is a list of density matrices. -/
theorem pure_subset_quantum : pure G ⊆ quantum G := by
  rintro r ⟨n, ρ, h, h'⟩
  refine ⟨n, ρ, fun v => ?_, h'⟩
  obtain ⟨ψ, h1, h2⟩ := h v
  rw [h2]
  exact ⟨posSemidef_vecMulVec_self_star ψ, by rw [trace_vecMulVec, dotProduct_comm]; exact h1⟩

/-- The complete graph on five vertices, with the value `0` on one edge and `1/2` on the nine others:
realised by density matrices, a boundary point, not realised by pure states. -/
theorem five_states (r : (⊤ : SimpleGraph (Fin 5)).edgeSet → ℝ)
    (h : ∀ e, r e = if e.1 = s(0, 1) then 0 else 1 / 2) :
    r ∈ quantum (⊤ : SimpleGraph (Fin 5)) ∧ r ∈ frontier (quantum (⊤ : SimpleGraph (Fin 5))) ∧
      r ∉ pure (⊤ : SimpleGraph (Fin 5)) :=
  OAMD.FiveStates.complete_five r h

/-- Every graph with five pairwise adjacent vertices has such a boundary point. It is also a limit of
lists with values in `[0,1]` that no density matrices realise. -/
theorem contains_five (f : Fin 5 → V) (hf : ∀ i j, i ≠ j → G.Adj (f i) (f j)) :
    ∃ r ∈ quantum G, r ∈ frontier (quantum G) ∧
      r ∈ closure ({s | ∀ e, 0 ≤ s e ∧ s e ≤ 1} \ quantum G) ∧ r ∉ pure G := by
  obtain ⟨r, _, h2, h3, h4, h5⟩ := OAMD.FiveStates.boundary_not_pure G f hf
  exact ⟨r, h2, h3, h4, h5⟩

/-- Conjecture 7.21 of the source, "for any event graph `G`, `∂Q(G) ⊆ Q(G)|pure`", is false. -/
theorem conjecture_false :
    ¬ ∀ (V : Type) [Fintype V] (G : SimpleGraph V), frontier (quantum G) ⊆ pure G := fun h => by
  obtain ⟨r, _, h2, _, h4⟩ := contains_five (⊤ : SimpleGraph (Fin 5)) id (fun i j hij => hij)
  exact h4 (h (Fin 5) ⊤ h2)

/-- The belief of the source that `Q(G)|pure = Q(G)` for all graphs is false. -/
theorem belief_false :
    ¬ ∀ (V : Type) [Fintype V] (G : SimpleGraph V), pure G = quantum G := fun h => by
  obtain ⟨r, h1, _, _, h4⟩ := contains_five (⊤ : SimpleGraph (Fin 5)) id (fun i j hij => hij)
  exact h4 (h (Fin 5) ⊤ ▸ h1)

#print axioms pure_subset_quantum
#print axioms five_states
#print axioms contains_five
#print axioms conjecture_false
#print axioms belief_false

end OAMD.FiveStatesAudit
