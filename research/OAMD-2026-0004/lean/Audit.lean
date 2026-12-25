import Main

/-!
The main statements written out again without using any definition from `Main.lean`.
Only Mathlib's `SimpleGraph`, `cliqueNum`, `edgeFinset`, `cliqueFinset` and `Nat.choose` occur.
-/

open Finset

namespace Audit
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `r` new vertices, each adjacent to every other vertex. -/
def addUniversal (G : SimpleGraph V) (r : ℕ) : SimpleGraph (V ⊕ Fin r) where
  Adj x y := x ≠ y ∧ ∀ u v, x = .inl u → y = .inl v → G.Adj u v
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun u v a b => (h.2 v u b a).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Four vertices `a, b, c, d` forming a cycle in this order with both diagonals missing. -/
def InducedSquare (G : SimpleGraph V) : Prop :=
  ∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧
    ¬ G.Adj a c ∧ ¬ G.Adj b d

/-- Triangles divided by `n` choose `3`. -/
def tau (G : SimpleGraph V) [DecidableRel G.Adj] : ℚ :=
  (#(G.cliqueFinset 3) : ℚ) / (Fintype.card V).choose 3

/-- `(3 - κ²) κ ε / (1 + 2 κ - κ²)` with `κ = ω / n` and `ε` the edge density. -/
noncomputable def upper (G : SimpleGraph V) [DecidableRel G.Adj] : ℚ :=
  let κ : ℚ := G.cliqueNum / Fintype.card V
  let ε : ℚ := (#G.edgeFinset : ℚ) / (Fintype.card V).choose 2
  (3 - κ ^ 2) * κ * ε / (1 + 2 * κ - κ ^ 2)

omit [Fintype V] [DecidableEq V] in
theorem same (G : SimpleGraph V) (r : ℕ) : addUniversal G r = OAMD.Simple.join G (Fin r) := by
  ext x y
  rcases x with x|x <;> rcases y with y|y <;> simp [addUniversal, OAMD.Simple.join]
  exact fun h => h.ne

omit [Fintype V] [DecidableEq V] in
theorem square (G : SimpleGraph V) :
    (SimpleGraph.cycleGraph 4).IsIndContained G ↔ InducedSquare G := by
  classical
  constructor
  · rintro ⟨g⟩
    have k : ∀ i j, G.Adj (g i) (g j) ↔ (SimpleGraph.cycleGraph 4).Adj i j :=
      fun i j => g.map_rel_iff
    exact ⟨g 0, g 1, g 2, g 3, fun h => absurd (g.injective h) (by decide),
      fun h => absurd (g.injective h) (by decide), (k _ _).mpr (by decide),
      (k _ _).mpr (by decide), (k _ _).mpr (by decide), (k _ _).mpr (by decide),
      fun h => absurd ((k _ _).mp h) (by decide), fun h => absurd ((k _ _).mp h) (by decide)⟩
  · rintro ⟨a, b, c, d, ac, bd, ab, bc, cd, da, nac, nbd⟩
    by_contra free
    exact nbd (OAMD.Simple.freeOf free {a, b, c, d} a (by simp) c (by simp) ac nac
      b (by simp [ab, bc.symm]) d (by simp [da.symm, cd]) bd)

theorem tauOf {G H : SimpleGraph V} [i : DecidableRel G.Adj] [j : DecidableRel H.Adj]
    (e : G = H) : tau G = OAMD.Simple.triangleDensity H := by
  subst e; cases Subsingleton.elim i j; rfl

omit [DecidableEq V] in
theorem upperOf {G H : SimpleGraph V} [i : DecidableRel G.Adj] [j : DecidableRel H.Adj]
    (e : G = H) : upper G = OAMD.Simple.ceiling H := by
  subst e; cases Subsingleton.elim i j; rfl

/-- Theorem 1. -/
example (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) [DecidableRel (addUniversal G r).Adj]
    (three : 3 ≤ Fintype.card V) (free : ¬ InducedSquare G) (bound : tau G ≤ upper G) :
    ¬ InducedSquare (addUniversal G r) ∧
    (addUniversal G r).cliqueNum = G.cliqueNum + r ∧
    tau (addUniversal G r) ≤ upper (addUniversal G r) ∧
    (G ≠ ⊤ → 1 ≤ r → tau (addUniversal G r) < upper (addUniversal G r)) := by
  obtain ⟨a, b, c, d⟩ := OAMD.Simple.universalVertices G (OAMD.Simple.join G (Fin r))
    (OAMD.Simple.inJoin G (Fin r)) (OAMD.Simple.joinUniversal G (Fin r)) three
    (fun h => free ((square G).mp h)) bound
  rw [Fintype.card_sum, Fintype.card_fin] at b d
  rw [tauOf (same G r), upperOf (same G r), same G r]
  exact ⟨fun h => a ((square _).mpr h), by omega, c, fun ne one => d ne (by omega)⟩

/-- The missing-edge lemma. -/
example (G : SimpleGraph V) [DecidableRel G.Adj] (free : ¬ InducedSquare G) :
    (Fintype.card V - G.cliqueNum) * (Fintype.card V - G.cliqueNum + 2) ≤
      4 * #Gᶜ.edgeFinset :=
  OAMD.Simple.missingEdges G fun h => free ((square G).mp h)

/-- Theorem 2, Part 1, for arbitrary graphs. -/
example (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) [DecidableRel (addUniversal G r).Adj]
    (three : 3 ≤ Fintype.card V) (ne : G ≠ ⊤)
    (many : (Fintype.card V - G.cliqueNum) ^ 2 ≤ 4 * #Gᶜ.edgeFinset)
    (bound : tau G ≤ upper G) (one : 1 ≤ r) :
    tau (addUniversal G r) < upper (addUniversal G r) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [tauOf (same G _), upperOf (same G _)]
  exact OAMD.Simple.strictJoins G three ne many bound k

/-- Theorem 2, Part 2, for arbitrary graphs. -/
example (G : SimpleGraph V) [DecidableRel G.Adj]
    [∀ r, DecidableRel (addUniversal G r).Adj] (three : 3 ≤ Fintype.card V) (ne : G ≠ ⊤) :
    (∀ r, tau (addUniversal G r) ≤ upper (addUniversal G r)) ↔
    tau G ≤ upper G ∧ (Fintype.card V - G.cliqueNum) ^ 2 ≤ 4 * #Gᶜ.edgeFinset := by
  refine Iff.trans (forall_congr' fun r => ?_) (OAMD.Simple.allJoins G three ne)
  rw [tauOf (same G r), upperOf (same G r)]

/-- Theorem 2, Part 3, for arbitrary graphs. -/
example (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) [DecidableRel (addUniversal G r).Adj]
    (three : 3 ≤ Fintype.card V) (ne : G ≠ ⊤)
    (many : (Fintype.card V - G.cliqueNum) ^ 2 ≤ 4 * #Gᶜ.edgeFinset)
    (large : let n : ℤ := Fintype.card V
      let m : ℤ := #Gᶜ.edgeFinset
      let h : ℤ := n - G.cliqueNum
      let b : ℤ := #(G.cliqueFinset 3) + m * (n - 2) - (Fintype.card V).choose 3
      6 * b ≤ (4 * m - h ^ 2) * (n + r - 2)) :
    tau (addUniversal G r) < upper (addUniversal G r) := by
  rw [tauOf (same G r), upperOf (same G r)]
  exact OAMD.Simple.threshold G three ne many r large

/-- Corollary 3, explicit condition: `n + r ≥ 2 + 3 b / h`. -/
example (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) [DecidableRel (addUniversal G r).Adj]
    (three : 3 ≤ Fintype.card V) (ne : G ≠ ⊤) (free : ¬ InducedSquare G)
    (large : let n : ℚ := Fintype.card V
      let m : ℚ := #Gᶜ.edgeFinset
      let h : ℚ := n - G.cliqueNum
      let b : ℚ := #(G.cliqueFinset 3) + m * (n - 2) - (Fintype.card V).choose 3
      2 + 3 * b / h ≤ n + r) :
    tau (addUniversal G r) < upper (addUniversal G r) := by
  rw [tauOf (same G r), upperOf (same G r)]
  refine OAMD.Simple.explicit G three ne (fun h => free ((square G).mp h)) r ?_
  have hd : (0 : ℚ) < Fintype.card V - G.cliqueNum :=
    sub_pos.mpr (by exact_mod_cast OAMD.Simple.deficitPos ne)
  have z := (div_le_iff₀ hd).mp (le_sub_iff_add_le'.mpr large)
  have q : (3 : ℚ) * ((#(G.cliqueFinset 3) : ℚ) + #Gᶜ.edgeFinset * (Fintype.card V - 2) -
        (Fintype.card V).choose 3) ≤
      ((Fintype.card V : ℚ) - G.cliqueNum) * (Fintype.card V + r - 2) := by
    linarith only [z]
  rw [← Int.cast_le (R := ℚ)]
  push_cast
  exact q

/-- Corollary 3, first sentence. -/
example (G : SimpleGraph V) [DecidableRel G.Adj]
    [∀ r, DecidableRel (addUniversal G r).Adj] (three : 3 ≤ Fintype.card V) (ne : G ≠ ⊤)
    (free : ¬ InducedSquare G) :
    ∃ r₀, ∀ r ≥ r₀, tau (addUniversal G r) < upper (addUniversal G r) := by
  obtain ⟨k, hk⟩ := OAMD.Simple.eventually G three ne fun h => free ((square G).mp h)
  refine ⟨k, fun r hr => ?_⟩
  rw [tauOf (same G r), upperOf (same G r)]
  exact hk r hr

/-- The threshold `B`. -/
def threshold (n h m : ℚ) : ℚ :=
  (n - 2) / 3 * (2 * m - h ^ 2 * (2 * n - h) / (n * (2 * n ^ 2 - h ^ 2)) * (n * (n - 1) / 2 - m))

/-- Formula (3). -/
example (n h m : ℚ) (hh : 0 < h) (hn : h < n) :
    let x := h / n
    let f := (2 - x) / (2 - x ^ 2)
    let g := 4 * m - h ^ 2
    12 * threshold n h m = (1 - 2 / n) * (g * (2 * n + h * x * f) + h ^ 2 * (h + 2 * f)) :=
  OAMD.Growth.splitB hh hn m

/-- The claim in Step 5: growth of the threshold. -/
example (n h m : ℚ) (three : 3 ≤ n) (hh : 0 < h) (hn : h < n) (many : h ^ 2 ≤ 4 * m) :
    threshold n h m < threshold (n + 1) h m :=
  OAMD.Growth.growth three hh hn many

/-! ## The definitions evaluated on the worked example -/

abbrev path : SimpleGraph (Fin 3) := SimpleGraph.fromRel fun x y => x.val + 1 = y.val

instance (r : ℕ) : DecidableRel (addUniversal path r).Adj := fun x y =>
  decidable_of_iff ((OAMD.Simple.join path (Fin r)).Adj x y) (by rw [same])

example : #path.edgeFinset = 2 ∧ #(path.cliqueFinset 3) = 0 := by decide
example : #(addUniversal path 1).edgeFinset = 5 ∧
    #((addUniversal path 1).cliqueFinset 3) = 2 := by decide

end Audit
