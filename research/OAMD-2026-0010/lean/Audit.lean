import Main
open Finset

/-! The statements below are written out from scratch. Apart from the two
edge lists they use no definition of this study. -/

/-- The ten-vertex hypergraph: eleven edges, four vertices each, connected. -/
example :
    let F : Finset (Finset (Fin 10)) :=
      {{0,1,2,3}, {0,1,2,4}, {0,1,3,4}, {0,2,3,4}, {1,2,3,4},
       {5,6,7,8}, {5,6,7,9}, {5,6,8,9}, {5,7,8,9}, {6,7,8,9}, {0,1,5,6}}
    F.card = 11 ∧ (∀ e ∈ F, e.card = 4) ∧
    (∀ U : Finset (Fin 10), U.Nonempty → (∃ y, y ∉ U) →
      ∃ e ∈ F, (∃ x ∈ e, x ∈ U) ∧ ∃ y ∈ e, y ∉ U) ∧
    -- {0,1,5,6} is the only edge with a vertex in {0,1,2,3,4} and a vertex outside it
    (∀ e ∈ F, ((∃ x ∈ e, x ∈ ({0,1,2,3,4} : Finset (Fin 10))) ∧
      ∃ y ∈ e, y ∉ ({0,1,2,3,4} : Finset (Fin 10))) ↔ e = {0,1,5,6}) ∧
    -- every other nontrivial cut is crossed by two different edges
    (∀ U : Finset (Fin 10), U.Nonempty → (∃ y, y ∉ U) →
      U ≠ {0,1,2,3,4} → U ≠ {5,6,7,8,9} →
      ∃ e ∈ F, ∃ g ∈ F, e ≠ g ∧ ((∃ x ∈ e, x ∈ U) ∧ ∃ y ∈ e, y ∉ U) ∧
        ((∃ x ∈ g, x ∈ U) ∧ ∃ y ∈ g, y ∉ U)) := by
  refine ⟨OAMD.TightHosts.ten_shape.1, OAMD.TightHosts.ten_shape.2,
    OAMD.TightHosts.ten_connected, by decide +kernel, ?_⟩
  intro U hx hy h1 h2
  obtain ⟨e, he, hc⟩ := OAMD.TightHosts.ten_connected U hx hy
  by_contra h
  have := OAMD.TightHosts.ten_cut (e := e) hx hy (fun g hg hgc => by
    by_contra hne
    exact h ⟨g, hg, e, he, hne, hgc, hc⟩)
  exact this.elim h1 h2

/-- Ten-vertex theorem: in every saturated host, every proper vertex set `U` that
contains an edge is crossed by an edge. -/
example {α : Type*} [DecidableEq α] (G : Finset (Finset α)) :
    let F : Finset (Finset (Fin 10)) :=
      {{0,1,2,3}, {0,1,2,4}, {0,1,3,4}, {0,2,3,4}, {1,2,3,4},
       {5,6,7,8}, {5,6,7,9}, {5,6,8,9}, {5,7,8,9}, {6,7,8,9}, {0,1,5,6}}
    (∀ e ∈ G, e.card = 4) →
    (¬ ∃ f : Fin 10 ↪ α, ∀ e ∈ F, e.map f ∈ G) →
    (∀ m : Finset α, m.card = 4 → m ∉ G → ∃ f : Fin 10 ↪ α, ∀ e ∈ F, e.map f ∈ insert m G) →
    ∀ U : Finset α, (∃ b, b ∉ U) → (∃ a ∈ G, a ⊆ U) →
      ∃ e ∈ G, 1 ≤ (e ∩ U).card ∧ (e ∩ U).card ≤ 3 :=
  fun uniform free maximal => OAMD.TightHosts.ten_tight uniform ⟨free, maximal⟩

/-- General theorem. For all `r ≥ 4` and `1 ≤ k ≤ r - 2` some connected `r`-uniform
hypergraph `F` has a `k`-bridge, although every saturated host of `F` is `k`-tight. -/
example (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) (hkr : k ≤ r - 2) :
    ∃ F : Finset (Finset (Fin (2 * r + 2))),
      (∀ e ∈ F, e.card = r) ∧
      (∀ U : Finset (Fin (2 * r + 2)), U.Nonempty → (∃ y, y ∉ U) →
        ∃ e ∈ F, (∃ x ∈ e, x ∈ U) ∧ ∃ y ∈ e, y ∉ U) ∧
      (∃ e ∈ F, ∃ A : Finset (Fin (2 * r + 2)),
        (k ≤ (e ∩ A).card ∧ ∃ y ∈ e, y ∉ A) ∧
        ∀ g ∈ F, (k ≤ (g ∩ A).card ∧ ∃ y ∈ g, y ∉ A) → g = e) ∧
      ∀ (n : ℕ) (G : Finset (Finset (Fin n))), (∀ e ∈ G, e.card = r) →
        (¬ ∃ f : Fin (2 * r + 2) ↪ Fin n, ∀ e ∈ F, e.map f ∈ G) →
        (∀ m : Finset (Fin n), m.card = r → m ∉ G →
          ∃ f : Fin (2 * r + 2) ↪ Fin n, ∀ e ∈ F, e.map f ∈ insert m G) →
        ∀ U : Finset (Fin n), (∃ b, b ∉ U) → (∃ a ∈ G, a ⊆ U) →
          ∃ e ∈ G, k ≤ (e ∩ U).card ∧ (e ∩ U).card ≤ r - 1 :=
  ⟨OAMD.TightHosts.H r k, OAMD.TightHosts.uniform_H r k,
    OAMD.TightHosts.connected_H hr hk hkr,
    ⟨_, (OAMD.TightHosts.bridge_H hr hkr).1, (OAMD.TightHosts.bridge_H hr hkr).2⟩,
    fun _ _ uniform free maximal => OAMD.TightHosts.tight_H hr hk hkr uniform ⟨free, maximal⟩⟩

/-- The conjectured equivalence, written out for one pair `(r, k)`, is false. -/
example (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) (hkr : k ≤ r - 2) :
    ¬ ∀ (n : ℕ) (F : Finset (Finset (Fin n))), (∀ e ∈ F, e.card = r) →
      (∀ U : Finset (Fin n), U.Nonempty → (∃ y, y ∉ U) →
        ∃ e ∈ F, (∃ x ∈ e, x ∈ U) ∧ ∃ y ∈ e, y ∉ U) →
      ((¬ ∃ e, e ∈ F ∧ ∃ A : Finset (Fin n), (k ≤ (e ∩ A).card ∧ ∃ y ∈ e, y ∉ A) ∧
          ∀ g ∈ F, (k ≤ (g ∩ A).card ∧ ∃ y ∈ g, y ∉ A) → g = e) ↔
        ∀ (m : ℕ) (G : Finset (Finset (Fin m))), r ≤ m → (∀ e ∈ G, e.card = r) →
          ((¬ ∃ f : Fin n ↪ Fin m, ∀ e ∈ F, e.map f ∈ G) ∧
            ∀ a : Finset (Fin m), a.card = r → a ∉ G →
              ∃ f : Fin n ↪ Fin m, ∀ e ∈ F, e.map f ∈ insert a G) →
          G.Nonempty ∧ ∀ U : Finset (Fin m), (∃ b, b ∉ U) → (∃ a ∈ G, a ⊆ U) →
            ∃ e ∈ G, k ≤ (e ∩ U).card ∧ (e ∩ U).card ≤ r - 1) :=
  OAMD.TightHosts.conjecture_false hr hk hkr
