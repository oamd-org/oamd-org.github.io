import Main
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
Statements written with Mathlib's own graphs, cliques and neighbour sets, or
written out in full. The definitions of Main.lean appear only in proofs
and in the statement about complete graphs.
-/

open Finset

section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem same_cliques (j : ℕ) : OAMD.Local.cliques univ G.Adj j = G.cliqueFinset j := by
  classical
  ext R
  unfold OAMD.Local.cliques
  rw [mem_filter,mem_powersetCard,SimpleGraph.mem_cliqueFinset_iff,SimpleGraph.isNClique_iff]
  constructor
  · rintro ⟨⟨_,h⟩,c⟩
    exact ⟨fun a ha b hb hab => c a ha b hb hab,h⟩
  · rintro ⟨c,h⟩
    exact ⟨⟨subset_univ _,h⟩,fun a ha b hb hab => c ha hb hab⟩

/-- The theorem for a Mathlib graph. It holds for every nonnegative eigenvalue μ of the
adjacency matrix, and so for the largest one. The equation says that the values of z on
the neighbours of i add up to μ times z i. The label c S may be any upper bound on the
order of the cliques containing S. -/
theorem bound_with_labels (μ : ℝ) (hμ : 0 ≤ μ) (z : V → ℝ) (hz : z ≠ 0)
    (eigen : ∀ i, ∑ j ∈ G.neighborFinset i, z j = μ * z i) (s : ℕ) (hs : 2 ≤ s)
    (c : Finset V → ℕ)
    (hc : ∀ S ∈ G.cliqueFinset s, ∀ T : Finset V, S ⊆ T → G.IsClique (T : Set V) →
      T.card ≤ c S) :
    μ^s ≤ (∑ j ∈ Ico 2 s, ((j:ℝ)-1) * (G.cliqueFinset j).card * μ^(s-j)) +
      ∑ S ∈ G.cliqueFinset s, (s:ℝ) * (1 - 1/(c S:ℝ)) := by
  classical
  have valid : OAMD.Local.valid G.Adj := ⟨fun a => G.loopless.irrefl a,fun _ _ h => h.symm⟩
  have nonzero : ∃ i ∈ (univ : Finset V), z i ≠ 0 := by
    by_contra! h
    exact hz (funext fun i => h i (mem_univ i))
  have value : ∀ i ∈ (univ : Finset V), OAMD.Local.nbr univ G.Adj z i = μ * z i := by
    intro i _
    rw [← eigen i]
    unfold OAMD.Local.nbr
    rw [SimpleGraph.neighborFinset_eq_filter,sum_filter]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> rfl
  have h := OAMD.Local.localEigenvalue valid hμ nonzero value hs
  simp only [same_cliques] at h
  refine h.trans (add_le_add le_rfl (sum_le_sum fun S hS => ?_))
  obtain ⟨clique,card⟩ := (SimpleGraph.isNClique_iff G).mp (SimpleGraph.mem_cliqueFinset_iff.mp hS)
  have low : S.card ≤ OAMD.Local.maxSize univ G.Adj S := by
    unfold OAMD.Local.maxSize
    exact le_sup (f := Finset.card) (mem_filter.mpr
      ⟨mem_powerset.mpr (subset_univ _),fun a ha b hb hab => clique ha hb hab,Subset.rfl⟩)
  have high : OAMD.Local.maxSize univ G.Adj S ≤ c S := by
    unfold OAMD.Local.maxSize
    apply Finset.sup_le
    intro T hT
    obtain ⟨_,k,sub⟩ := mem_filter.mp hT
    exact hc S hS T sub fun a ha b hb hab => k a ha b hb hab
  have pos : (0:ℝ) < OAMD.Local.maxSize univ G.Adj S := by
    exact_mod_cast (show 0 < OAMD.Local.maxSize univ G.Adj S by omega)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (one_div_le_one_div_of_le pos (by exact_mod_cast high)) 1) (Nat.cast_nonneg _)

/-- The theorem as printed. Here c S is exactly the largest order of a clique containing S. -/
example (μ : ℝ) (hμ : 0 ≤ μ) (z : V → ℝ) (hz : z ≠ 0)
    (eigen : ∀ i, ∑ j ∈ G.neighborFinset i, z j = μ * z i) (s : ℕ) (hs : 2 ≤ s)
    (c : Finset V → ℕ)
    (hc : ∀ S ∈ G.cliqueFinset s,
      IsGreatest {k | ∃ T : Finset V, S ⊆ T ∧ G.IsClique (T : Set V) ∧ T.card = k} (c S)) :
    μ^s ≤ (∑ j ∈ Ico 2 s, ((j:ℝ)-1) * (G.cliqueFinset j).card * μ^(s-j)) +
      ∑ S ∈ G.cliqueFinset s, (s:ℝ) * (1 - 1/(c S:ℝ)) :=
  bound_with_labels G μ hμ z hz eigen s hs c
    fun S hS T sub clique => (hc S hS).2 ⟨T,sub,clique,rfl⟩
end

/-- The theorem with the largest Rayleigh quotient r, written out for a symmetric and
irreflexive relation E on a finite vertex set U. -/
example {V : Type} [DecidableEq V] (U : Finset V) (E : V → V → Prop)
    (loopless : ∀ i, ¬ E i i) (sym : ∀ i j, E i j → E j i)
    (r : ℝ) (hr : 0 ≤ r) (s : ℕ) (hs : 2 ≤ s)
    (upper : ∀ z, (∑ i ∈ U, z i * OAMD.Local.nbr U E z i) ≤ r * ∑ i ∈ U, (z i)^2)
    (attain : ∃ z, 0 < ∑ i ∈ U, (z i:ℝ)^2 ∧
      (∑ i ∈ U, z i * OAMD.Local.nbr U E z i) = r * ∑ i ∈ U, (z i)^2) :
    r^s ≤ (∑ j ∈ Ico 2 s, ((j:ℝ)-1)*(OAMD.Local.cliques U E j).card*r^(s-j)) +
      ∑ S ∈ OAMD.Local.cliques U E s, (s:ℝ)*(1-1/(OAMD.Local.maxSize U E S:ℝ)) :=
  OAMD.Local.localSpectral ⟨loopless,sym⟩ ⟨hr,upper,attain⟩ hs

/-- On the complete graph with n vertices no smaller coefficient d works. -/
example (n s : ℕ) (hs : 2 ≤ s) (hn : s ≤ n) (d : ℝ) (hd : d < s*(1-1/(n:ℝ))) :
    let U := (univ : Finset (Fin n))
    OAMD.Local.valid (@Ne (Fin n)) ∧ OAMD.Local.isRadius U Ne ((n:ℝ)-1) ∧
      (∀ S ∈ OAMD.Local.cliques U Ne s, OAMD.Local.maxSize U Ne S = n) ∧
      (∑ j ∈ Ico 2 s, ((j:ℝ)-1)*(OAMD.Local.cliques U Ne j).card*((n:ℝ)-1)^(s-j)) +
        (∑ _S ∈ OAMD.Local.cliques U Ne s, d) < ((n:ℝ)-1)^s := by
  have h := OAMD.Local.localSharp (U:=(univ : Finset (Fin n))) hs (by simpa using hn)
    (d:=d) (by simpa using hd)
  simpa only [card_univ,Fintype.card_fin] using h

/-- The same comparison as a statement about binomial coefficients. -/
example (n s : ℕ) (hs : 2 ≤ s) (hn : s ≤ n) (d : ℝ) (hd : d < s*(1-1/(n:ℝ))) :
    (∑ j ∈ Ico 2 s, ((j:ℝ)-1)*(n.choose j)*((n:ℝ)-1)^(s-j)) + (n.choose s)*d
      < ((n:ℝ)-1)^s := by
  have h := (OAMD.Local.localSharp (U:=(univ : Finset (Fin n))) hs (by simpa using hn)
    (d:=d) (by simpa using hd)).2.2.2
  simpa only [OAMD.Local.fullCliques,card_powersetCard,card_univ,Fintype.card_fin,
    sum_const,nsmul_eq_mul] using h

#print axioms OAMD.Local.localSpectral
#print axioms OAMD.Local.localEigenvalue
#print axioms OAMD.Local.weightedBound
#print axioms OAMD.Local.localSharp
