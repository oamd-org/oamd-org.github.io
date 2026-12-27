import Main

/-! The main statements written out from scratch. They use Mathlib's `SimpleGraph`, `edgeSet`,
`Set.ncard` (number of elements), `Nat.choose` and real powers, and no definition of this study.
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

/-- the number of triangles, that is, of sets of three pairwise adjacent vertices -/
noncomputable def triangles {V : Type} (G : SimpleGraph V) : ℕ :=
  {s : Finset V | s.card = 3 ∧ Clique G s}.ncard

/-- the number of edges -/
noncomputable def edges {V : Type} (G : SimpleGraph V) : ℕ := G.edgeSet.ncard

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

lemma cliqueNumber_eq {V : Type} [Fintype V] {G : SimpleGraph V} {w : ℕ}
    (h : CliqueNumber G w) : w = G.cliqueNum := by
  obtain ⟨⟨s, hs, hsw⟩, hmax⟩ := h
  obtain ⟨⟨t, ht, htw⟩, hmax'⟩ := cliqueNumber_of G
  exact le_antisymm (hsw ▸ hmax' s hs) (htw ▸ hmax t ht)

lemma translate {V : Type} {G : SimpleGraph V} (h : NoInducedC4 G) :
    OAMD.CliqueTriangles.NoInducedC4 G :=
  fun a b c d e1 e2 e3 e4 hac hbd => h a b c d hac hbd e1 e2 e3 e4

/-! ### The statements -/

/-- Theorem 1. -/
theorem audit_triangles {V : Type} [Fintype V] (G : SimpleGraph V) (h4 : NoInducedC4 G) (w : ℕ)
    (hw : CliqueNumber G w) :
    (triangles G : ℝ)
      ≤ 9 * (w : ℝ) ^ (3 / 4 : ℝ) * (Fintype.card V : ℝ) ^ (1 / 4 : ℝ) * (edges G : ℝ) := by
  rw [cliqueNumber_eq hw, triangles, triangles_eq]
  exact OAMD.CliqueTriangles.triangles_le G (translate h4)

/-- Theorem 1 without roots. -/
theorem audit_triangles_pow {V : Type} [Fintype V] (G : SimpleGraph V) (h4 : NoInducedC4 G)
    (w : ℕ) (hw : CliqueNumber G w) :
    triangles G ^ 4 ≤ 6561 * w ^ 3 * Fintype.card V * edges G ^ 4 := by
  rw [cliqueNumber_eq hw, triangles, triangles_eq]
  exact OAMD.CliqueTriangles.triangles_pow_le G (translate h4)

/-- Theorem 1 for densities, for `n ≥ 3` with `κ = w / n`, `ε = E / C(n,2)` and `τ = T / C(n,3)`. -/
theorem audit_densities {V : Type} [Fintype V] (G : SimpleGraph V) (h4 : NoInducedC4 G)
    (n w : ℕ) (hn : n = Fintype.card V) (hn3 : 3 ≤ n) (hw : CliqueNumber G w) (κ ε τ : ℝ)
    (hκ : κ = (w : ℝ) / n) (hε : ε = (edges G : ℝ) / (n.choose 2 : ℕ))
    (hτ : τ = (triangles G : ℝ) / (n.choose 3 : ℕ)) :
    τ ≤ 27 * κ ^ (3 / 4 : ℝ) * ε * ((n : ℝ) / ((n : ℝ) - 2)) ∧ τ ≤ 81 * κ ^ (3 / 4 : ℝ) * ε := by
  subst hn hκ hε hτ
  rw [cliqueNumber_eq hw, triangles, triangles_eq]
  exact ⟨OAMD.CliqueTriangles.density_le G (translate h4) hn3,
    OAMD.CliqueTriangles.admissible G (translate h4) hn3⟩

/-- Corollary 3: without induced four-cycles and with `E > 0`, a clique of size `≥ t^(4/3) / (81 n^(1/3))` for `t = 3T/E`. -/
theorem audit_clique {V : Type} [Fintype V] (G : SimpleGraph V) (h4 : NoInducedC4 G)
    (hE : 0 < edges G) :
    ∃ s : Finset V, Clique G s ∧
      (3 * (triangles G : ℝ) / (edges G : ℝ)) ^ (4 / 3 : ℝ)
        / (81 * (Fintype.card V : ℝ) ^ (1 / 3 : ℝ)) ≤ s.card := by
  obtain ⟨s, hs, hsw⟩ := (cliqueNumber_of G).1
  refine ⟨s, hs, ?_⟩
  rw [hsw, triangles, triangles_eq]
  exact OAMD.CliqueTriangles.clique_ge G (translate h4) hE
