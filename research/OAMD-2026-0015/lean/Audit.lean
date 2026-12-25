import Main
import Mathlib.Data.Fin.VecNotation

/-! The main statements written out from scratch. They use Mathlib's `SimpleGraph`, `edgeSet`,
`Set.ncard` (number of elements), `Nat.card` and `Nat.choose`, and no definition of this study.
"No induced four-cycle", "clique", "clique number", "triangle" and the densities are spelled out. -/

/-- No induced four-cycle: a four-cycle on distinct vertices has at least one diagonal. -/
def NoInducedC4 {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a →
    G.Adj a c ∨ G.Adj b d

/-- Any two different vertices of `s` are adjacent. -/
def Clique {V : Type} (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → G.Adj x y

/-- `w` is the largest size of a clique. -/
def CliqueNumber {V : Type} (G : SimpleGraph V) (w : ℕ) : Prop :=
  (∃ s : Finset V, Clique G s ∧ s.card = w) ∧ ∀ s : Finset V, Clique G s → s.card ≤ w

/-- `n` vertices, clique number density `κ`, edge density `ε`, triangle density `τ`. -/
def Densities {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ) (κ ε τ : ℝ) : Prop :=
  n = Fintype.card V ∧ (∃ w : ℕ, CliqueNumber G w ∧ κ = (w : ℝ) / n) ∧
  ε = (G.edgeSet.ncard : ℝ) / (n.choose 2 : ℕ) ∧
  τ = ({s : Finset V | s.card = 3 ∧ Clique G s}.ncard : ℝ) / (n.choose 3 : ℕ)

/-! ### Translation -/

lemma clique_iff {V : Type} (G : SimpleGraph V) (s : Finset V) : Clique G s ↔ G.IsClique s :=
  ⟨fun h x hx y hy hxy => h x hx y hy hxy, fun h _ hx _ hy hxy => h hx hy hxy⟩

lemma triangles_eq {V : Type} (G : SimpleGraph V) :
    {s : Finset V | s.card = 3 ∧ Clique G s} = G.cliqueSet 3 := by
  ext s
  simp only [Set.mem_ofPred_eq, SimpleGraph.mem_cliqueSet_iff, SimpleGraph.isNClique_iff,
    clique_iff]
  exact and_comm

lemma cliqueNumber_of {V : Type} [Fintype V] (G : SimpleGraph V) : CliqueNumber G G.cliqueNum := by
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  exact ⟨⟨s, (clique_iff G s).2 hs.isClique, hs.card_eq⟩,
    fun s hs => ((clique_iff G s).1 hs).card_le_cliqueNum⟩

lemma noInducedC4_of {V : Type} (G : SimpleGraph V)
    (h4 : IsEmpty (SimpleGraph.cycleGraph 4 ↪g G)) : NoInducedC4 G := by
  intro a b c d hac hbd e1 e2 e3 e4
  by_contra hn
  obtain ⟨n1, n2⟩ := not_or.mp hn
  have hab := e1.ne
  have hbc := e2.ne
  have hcd := e3.ne
  have had := e4.ne.symm
  refine h4.false ⟨⟨![a, b, c, d], ?_⟩, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd h hab
      | exact absurd h hac
      | exact absurd h had
      | exact absurd h hbc
      | exact absurd h hbd
      | exact absurd h hcd
      | exact absurd h.symm hab
      | exact absurd h.symm hac
      | exact absurd h.symm had
      | exact absurd h.symm hbc
      | exact absurd h.symm hbd
      | exact absurd h.symm hcd
  · intro i j
    fin_cases i <;> fin_cases j <;> first
      | exact iff_of_true e1 (by decide)
      | exact iff_of_true e2 (by decide)
      | exact iff_of_true e3 (by decide)
      | exact iff_of_true e4 (by decide)
      | exact iff_of_true e1.symm (by decide)
      | exact iff_of_true e2.symm (by decide)
      | exact iff_of_true e3.symm (by decide)
      | exact iff_of_true e4.symm (by decide)
      | exact iff_of_false n1 (by decide)
      | exact iff_of_false n2 (by decide)
      | exact iff_of_false (fun h => n1 h.symm) (by decide)
      | exact iff_of_false (fun h => n2 h.symm) (by decide)
      | exact iff_of_false (G.irrefl) (by decide)

lemma densities_of {V : Type} [Fintype V] (G : SimpleGraph V) :
    Densities G (Fintype.card V) (OAMD.TriangleDensity.kap G) (OAMD.TriangleDensity.eps G)
      (OAMD.TriangleDensity.tau G) :=
  ⟨rfl, ⟨_, cliqueNumber_of G, rfl⟩, rfl, by rw [triangles_eq]; rfl⟩

/-! ### The statements -/

/-- Theorem 1: the graphs, for every finite field in which `2 ≠ 0`. -/
theorem audit_family (K : Type) [Field K] [Finite K] (h2 : (2 : K) ≠ 0) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      NoInducedC4 G ∧ CliqueNumber G 3 ∧ Fintype.card V = 3 * Nat.card K ^ 5 ∧
      G.edgeSet.ncard = 3 * Nat.card K ^ 7 ∧
      {s : Finset V | s.card = 3 ∧ Clique G s}.ncard = Nat.card K ^ 8 := by
  obtain ⟨V, hV, G, h4, hw, hn, hE, hT⟩ := OAMD.TriangleDensity.exact_family K h2
  exact ⟨V, hV, G, noInducedC4_of G h4, hw ▸ cliqueNumber_of G, hn, hE, by rw [triangles_eq, hT]⟩

/-- Corollary 2: inequality (6) of arXiv:2608.19686v1 is false for some graph with 483153
vertices and no induced four-cycle. -/
theorem audit_question_four :
    ¬ ∀ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (n : ℕ) (κ ε τ : ℝ),
      n = 483153 → NoInducedC4 G → Densities G n κ ε τ →
      τ ≤ (3 - κ ^ 2) * κ * ε / (1 + 2 * κ - κ ^ 2) := by
  intro H
  obtain ⟨V, hV, G, hn, h4, hw, hlt⟩ := OAMD.TriangleDensity.upper_bound_fails
  have key := H V hV G _ _ _ _ hn (noInducedC4_of G h4) (densities_of G)
  have hk : OAMD.TriangleDensity.kap G = 3 / 483153 := by
    unfold OAMD.TriangleDensity.kap; rw [hw, hn]; norm_num
  have hden : 0 < 1 + 2 * OAMD.TriangleDensity.kap G - OAMD.TriangleDensity.kap G ^ 2 := by
    rw [hk]; norm_num
  rw [le_div_iff₀ hden] at key
  linarith

/-- Corollary 3: no constant `C` gives `τ ≤ C κ ε` for all graphs without induced four-cycle,
even if the clique number is three. -/
theorem audit_no_constant :
    ¬ ∃ C : ℝ, ∀ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (n : ℕ) (κ ε τ : ℝ),
      3 ≤ n → NoInducedC4 G → CliqueNumber G 3 → Densities G n κ ε τ → τ ≤ C * κ * ε := by
  rintro ⟨C, H⟩
  obtain ⟨V, hV, G, h3, h4, hw, hlt⟩ := OAMD.TriangleDensity.no_linear_bound C
  exact absurd (H V hV G _ _ _ _ h3 (noInducedC4_of G h4) (hw ▸ cliqueNumber_of G)
    (densities_of G)) (not_le.mpr hlt)

#print axioms audit_family
#print axioms audit_question_four
#print axioms audit_no_constant
#print axioms OAMD.TriangleDensity.bound_fails
#print axioms OAMD.TriangleDensity.power_lower
