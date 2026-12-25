import Main
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Independent restatement with Mathlib notions only: `SimpleGraph.pathGraph`, the Cartesian product `□`, the extended graph
distance `SimpleGraph.edist` (it is infinite between different components, so `H` need not be connected), finite sets, `IsLeast`
and `IsGreatest`. A finite set `B` counts as zero forcing if every set of vertices that contains `B` and is closed under the
colour-change rule is the set of all vertices. -/

open SimpleGraph

theorem audit_adj {V : Type*} [Fintype V] (H : SimpleGraph V) (l k : ℕ) (u w : V × Fin l) :
    (u ≠ w ∧ (H □ pathGraph l).edist u w ≤ k) ↔ (OAMD.GraphPathPowers.graphPathPower H l k).Adj u w := by
  refine and_congr_right fun _ => ⟨fun h => ?_, fun ⟨p, hp⟩ => (Walk.edist_le p).trans (by exact_mod_cast hp)⟩
  have hr : (H □ pathGraph l).Reachable u w := by
    by_contra hn
    rw [edist_eq_top_of_not_reachable hn] at h
    exact absurd h (by simp)
  obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_edist
  exact ⟨q, by rw [← hq] at h; exact_mod_cast h⟩

/-- Theorem 1. `H` is any finite simple graph, `l ≥ |V(H)|` and `1 ≤ k < l`. The least size of a zero forcing set of the
`k`-th power of `H □ P_l` is `k * |V(H)|`. -/
theorem audit_theorem1 {V : Type*} [Fintype V] (H : SimpleGraph V) (l k : ℕ) (hl : Fintype.card V ≤ l)
    (hk : 1 ≤ k) (hkl : k < l) :
    let adj : V × Fin l → V × Fin l → Prop := fun u w => u ≠ w ∧ (H □ pathGraph l).edist u w ≤ k
    let forces : Finset (V × Fin l) → Prop := fun B =>
      ∀ S : Set (V × Fin l), (∀ v ∈ B, v ∈ S) →
        (∀ u ∈ S, ∀ w, adj u w → (∀ x, adj u x → x ≠ w → x ∈ S) → w ∈ S) → ∀ v, v ∈ S
    IsLeast {n | ∃ B : Finset (V × Fin l), forces B ∧ B.card = n} (k * Fintype.card V) := by
  intro adj forces
  have hadj : ∀ u w, adj u w ↔ (OAMD.GraphPathPowers.graphPathPower H l k).Adj u w := audit_adj H l k
  have hf : ∀ B : Finset (V × Fin l), forces B ↔
      OAMD.GraphPathPowers.IsZF (OAMD.GraphPathPowers.graphPathPower H l k) (B : Set (V × Fin l)) := by
    intro B
    constructor
    · intro h
      refine h {v | OAMD.GraphPathPowers.Black (OAMD.GraphPathPowers.graphPathPower H l k) (B : Set _) v}
        (fun v hv => .init (by simpa using hv)) fun u hu w huw hx => ?_
      exact .force hu ((hadj u w).1 huw) fun x h1 h2 => hx x ((hadj u x).2 h1) h2
    · intro h S hBS hS v
      induction h v with
      | init hv => exact hBS _ (by simpa using hv)
      | @force u w _ huw _ ihu ih =>
        exact hS u ihu w ((hadj u w).2 huw) fun x h1 h2 => ih x ((hadj u x).1 h1) h2
  constructor
  · obtain ⟨B, hB, hc⟩ := OAMD.GraphPathPowers.upper H hk hkl
    exact ⟨B, (hf B).2 hB, hc⟩
  · rintro n ⟨B, hB, rfl⟩
    exact OAMD.GraphPathPowers.lower H hl hkl B ((hf B).1 hB)

/-- Addition. Under the same hypotheses `k * |V(H)|` is the largest kernel dimension of a complex symmetric matrix whose
entries outside the diagonal are nonzero exactly between neighbours of the power. -/
theorem audit_kernel {V : Type*} [Fintype V] (H : SimpleGraph V) (l k : ℕ) (hl : Fintype.card V ≤ l)
    (hk : 1 ≤ k) (hkl : k < l) :
    IsGreatest {d | ∃ M : Matrix (V × Fin l) (V × Fin l) ℂ, M.transpose = M ∧
      (∀ u w, u ≠ w → (M u w ≠ 0 ↔ (H □ pathGraph l).edist u w ≤ k)) ∧
      Module.finrank ℂ (LinearMap.ker M.mulVecLin) = d} (k * Fintype.card V) := by
  have h := OAMD.GraphPathPowers.maxNullity_graphPathPower H hl hk hkl
  have e : ∀ M : Matrix (V × Fin l) (V × Fin l) ℂ,
      (∀ u w, u ≠ w → (M u w ≠ 0 ↔ (H □ pathGraph l).edist u w ≤ k)) ↔
        OAMD.GraphPathPowers.HasPattern (OAMD.GraphPathPowers.graphPathPower H l k) M := fun M =>
    forall_congr' fun u => forall_congr' fun w => forall_congr' fun huw => by
      rw [← audit_adj, and_iff_right huw]
  simp only [e]
  exact h

/-- The example of the text: `H` is a triangle, `l = 4`, `k = 2`. -/
example : OAMD.GraphPathPowers.zeroForcingNumber
    (OAMD.GraphPathPowers.graphPathPower (⊤ : SimpleGraph (Fin 3)) 4 2) = 6 := by
  have := OAMD.GraphPathPowers.zeroForcingNumber_graphPathPower (⊤ : SimpleGraph (Fin 3)) (l := 4) (k := 2)
    (by simp) (by omega) (by omega)
  simpa using this

/-- The same number for three separate points in place of the triangle. -/
example : OAMD.GraphPathPowers.zeroForcingNumber
    (OAMD.GraphPathPowers.graphPathPower (⊥ : SimpleGraph (Fin 3)) 4 2) = 6 := by
  have := OAMD.GraphPathPowers.zeroForcingNumber_graphPathPower (⊥ : SimpleGraph (Fin 3)) (l := 4) (k := 2)
    (by simp) (by omega) (by omega)
  simpa using this

#print axioms audit_theorem1
#print axioms audit_kernel
