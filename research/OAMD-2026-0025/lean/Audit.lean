import Main

/-! The statements below are written out from scratch. They use only Mathlib notions and no
definition of this study. In all of them

* `e v` is the eccentricity of `v`: some vertex is at distance `e v` from `v`, and none is further;
* `E` is the eccentricity matrix: `E u v = d(u,v)` if `d(u,v) = min (e u) (e v)`, and `0` otherwise;
* `E.charpoly.rootMultiplicity ξ` is the multiplicity of `ξ` as an eigenvalue of `E`. -/

/-- Conjecture 1 of arXiv 2409.07198v1, with one bound `N` for all `i` in its range, is false. -/
example : ¬ ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (e : V → ℕ) (E : Matrix V V ℝ), G.Connected →
    (∀ v, (∃ w, G.dist v w = e v) ∧ ∀ w, G.dist v w ≤ e v) →
    (∀ u v, E u v = if G.dist u v = min (e u) (e v) then (G.dist u v : ℝ) else 0) →
    N ≤ Fintype.card V → ∀ (ξ : ℝ) (i : ℕ), 1 ≤ i →
      i ≤ Fintype.card V - ⌈((Fintype.card V : ℚ) + 1) / 2⌉₊ →
      E.charpoly.rootMultiplicity ξ = Fintype.card V - i → ξ = -2 ∨ ξ = -1 ∨ ξ = 0 := by
  rintro ⟨N, h⟩
  refine OAMD.Eccentricity.conjecture_false ⟨N, fun V _ _ G hG hN ξ i h1 h2 h3 => ?_⟩
  have := hG.nonempty
  refine h V G (OAMD.Eccentricity.ecc G) (OAMD.Eccentricity.eccMatrix G) hG (fun v => ⟨?_, ?_⟩)
    (fun u v => rfl) hN ξ i h1 h2 h3
  · obtain ⟨w, -, hw⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun u => G.dist v u
    exact ⟨w, hw.symm⟩
  · exact OAMD.Eccentricity.dist_le_ecc G v

/-- The rook's graph on a board with `m + 1` rows and columns: `x` and `y` are adjacent when they
differ and share a row or a column. The eigenvalue `2` has multiplicity at least `m²`. -/
example (m : ℕ) (hm : 1 ≤ m) (G : SimpleGraph (Fin (m + 1) × Fin (m + 1)))
    (hG : ∀ x y, G.Adj x y ↔ x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2))
    (e : Fin (m + 1) × Fin (m + 1) → ℕ)
    (E : Matrix (Fin (m + 1) × Fin (m + 1)) (Fin (m + 1) × Fin (m + 1)) ℝ)
    (he : ∀ v, (∃ w, G.dist v w = e v) ∧ ∀ w, G.dist v w ≤ e v)
    (hE : ∀ u v, E u v = if G.dist u v = min (e u) (e v) then (G.dist u v : ℝ) else 0) :
    m ^ 2 ≤ E.charpoly.rootMultiplicity 2 := by
  have : G = OAMD.Eccentricity.rook (m + 1) := by
    ext x y
    rw [hG, SimpleGraph.boxProd_adj, SimpleGraph.top_adj, SimpleGraph.top_adj, Ne, Prod.ext_iff]
    tauto
  subst this
  rw [OAMD.Eccentricity.eq_eccMatrix he hE]
  exact OAMD.Eccentricity.rook_mult m hm

/-- On the 4 by 4 board (`m = 3`) this is `9` of `16`, exactly the threshold of the conjecture. -/
example : (3 : ℕ) ^ 2 = 9 ∧ Fintype.card (Fin (3 + 1) × Fin (3 + 1)) = 16 ∧
    ⌈((16 : ℚ) + 1) / 2⌉₊ = 9 := by
  refine ⟨by norm_num, by simp, ?_⟩
  rw [Nat.ceil_eq_iff (by norm_num)]
  norm_num

/-- Every integer other than `0` and `1` can fill almost the whole spectrum. -/
example (a : ℤ) (h0 : a ≠ 0) (h1 : a ≠ 1) (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (e : V → ℕ) (E : Matrix V V ℝ), G.Connected ∧
      (∀ v, (∃ w, G.dist v w = e v) ∧ ∀ w, G.dist v w ≤ e v) ∧
      (∀ u v, E u v = if G.dist u v = min (e u) (e v) then (G.dist u v : ℝ) else 0) ∧
      N ≤ Fintype.card V ∧ (1 - ε) * Fintype.card V ≤ E.charpoly.rootMultiplicity (a : ℝ) := by
  obtain ⟨V, i, j, G, hG, hN, h⟩ := OAMD.Eccentricity.every_integer a h0 h1 ε hε N
  have := hG.nonempty
  refine ⟨V, i, j, G, OAMD.Eccentricity.ecc G, OAMD.Eccentricity.eccMatrix G, hG,
    fun v => ⟨?_, OAMD.Eccentricity.dist_le_ecc G v⟩, fun u v => rfl, hN, h⟩
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun u => G.dist v u
  exact ⟨w, hw.symm⟩

/-- The bound: a value outside `{-2,-1,0}` with multiplicity at least `n - i` forces
`n ≤ (i+1)⁴`. -/
example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (e : V → ℕ) (E : Matrix V V ℝ)
    (hG : G.Connected) (he : ∀ v, (∃ w, G.dist v w = e v) ∧ ∀ w, G.dist v w ≤ e v)
    (hE : ∀ u v, E u v = if G.dist u v = min (e u) (e v) then (G.dist u v : ℝ) else 0)
    (ξ : ℝ) (hξ : ¬ (ξ = -2 ∨ ξ = -1 ∨ ξ = 0)) (i : ℕ)
    (hi : Fintype.card V ≤ E.charpoly.rootMultiplicity ξ + i) :
    Fintype.card V ≤ (i + 1) ^ 4 := by
  rw [OAMD.Eccentricity.eq_eccMatrix he hE] at hi
  exact OAMD.Eccentricity.order_bound G hG ξ i hξ hi

/-- The conjecture read with `i` fixed first is true. -/
example (i : ℕ) : ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (e : V → ℕ) (E : Matrix V V ℝ), G.Connected →
    (∀ v, (∃ w, G.dist v w = e v) ∧ ∀ w, G.dist v w ≤ e v) →
    (∀ u v, E u v = if G.dist u v = min (e u) (e v) then (G.dist u v : ℝ) else 0) →
    N ≤ Fintype.card V → ∀ ξ : ℝ,
      E.charpoly.rootMultiplicity ξ = Fintype.card V - i → ξ = -2 ∨ ξ = -1 ∨ ξ = 0 := by
  obtain ⟨N, h⟩ := OAMD.Eccentricity.conjecture_fixed i
  refine ⟨N, fun V _ _ G e E hG he hE hN ξ hm => ?_⟩
  rw [OAMD.Eccentricity.eq_eccMatrix he hE] at hm
  exact h V G hG hN ξ hm

#print axioms OAMD.Eccentricity.conjecture_false
#print axioms OAMD.Eccentricity.rook_mult
#print axioms OAMD.Eccentricity.every_integer
#print axioms OAMD.Eccentricity.order_bound
#print axioms OAMD.Eccentricity.conjecture_fixed
