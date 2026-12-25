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

/-- Triangles divided by `n` choose `3`. -/
def tau (G : SimpleGraph V) [DecidableRel G.Adj] : ℚ :=
  (#(G.cliqueFinset 3) : ℚ) / (Fintype.card V).choose 3

/-- `(3 - κ²) κ ε / (1 + 2 κ - κ²)` with `κ = ω / n` and `ε` the edge density. -/
noncomputable def upper (G : SimpleGraph V) [DecidableRel G.Adj] : ℚ :=
  let κ : ℚ := G.cliqueNum / Fintype.card V
  let ε : ℚ := (#G.edgeFinset : ℚ) / (Fintype.card V).choose 2
  (3 - κ ^ 2) * κ * ε / (1 + 2 * κ - κ ^ 2)

/-- The bound for `G` with `r` universal vertices added. -/
def Holds (G : SimpleGraph V) [∀ r, DecidableRel (addUniversal G r).Adj] (r : ℕ) : Prop :=
  tau (addUniversal G r) ≤ upper (addUniversal G r)

/-- The strict bound for `G` with `r` universal vertices added. -/
def Strict (G : SimpleGraph V) [∀ r, DecidableRel (addUniversal G r).Adj] (r : ℕ) : Prop :=
  tau (addUniversal G r) < upper (addUniversal G r)

/-- Vertices outside a largest clique. -/
noncomputable def h (G : SimpleGraph V) : ℕ := Fintype.card V - G.cliqueNum
/-- Missing edges. -/
def m (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ := #Gᶜ.edgeFinset
/-- Triples of vertices containing exactly `i` missing edges. -/
def triplesWith (G : SimpleGraph V) [DecidableRel G.Adj] (i : ℕ) : ℕ :=
  #{s ∈ (univ : Finset V).powersetCard 3 | #{e ∈ Gᶜ.edgeFinset | ∀ v ∈ e, v ∈ s} = i}
/-- Triples with exactly two missing edges plus twice the triples with three. -/
def b (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ := triplesWith G 2 + 2 * triplesWith G 3

omit [Fintype V] [DecidableEq V] in
theorem same (G : SimpleGraph V) (r : ℕ) : addUniversal G r = OAMD.Simple.join G (Fin r) := by
  ext x y
  rcases x with x|x <;> rcases y with y|y <;> simp [addUniversal, OAMD.Simple.join]
  exact fun h => h.ne

theorem tauOf {G H : SimpleGraph V} [i : DecidableRel G.Adj] [j : DecidableRel H.Adj]
    (e : G = H) : tau G = OAMD.Simple.triangleDensity H := by
  subst e; cases Subsingleton.elim i j; rfl

omit [DecidableEq V] in
theorem upperOf {G H : SimpleGraph V} [i : DecidableRel G.Adj] [j : DecidableRel H.Adj]
    (e : G = H) : upper G = OAMD.Simple.ceiling H := by
  subst e; cases Subsingleton.elim i j; rfl

theorem weightOf (G : SimpleGraph V) [DecidableRel G.Adj] (three : 3 ≤ Fintype.card V) :
    OAMD.Simple.weight G = b G := by
  rw [OAMD.Simple.weightMeaning G three]; unfold b triplesWith OAMD.Simple.missingIn; push_cast; rfl

section
variable (G : SimpleGraph V) [DecidableRel G.Adj] [∀ r, DecidableRel (addUniversal G r).Adj]

theorem holdsOf (r : ℕ) : Holds G r ↔ OAMD.Simple.triangleDensity (OAMD.Simple.join G (Fin r)) ≤
    OAMD.Simple.ceiling (OAMD.Simple.join G (Fin r)) := by
  unfold Holds; rw [tauOf (same G r), upperOf (same G r)]
theorem strictOf (r : ℕ) : Strict G r ↔ OAMD.Simple.triangleDensity (OAMD.Simple.join G (Fin r)) <
    OAMD.Simple.ceiling (OAMD.Simple.join G (Fin r)) := by
  unfold Strict; rw [tauOf (same G r), upperOf (same G r)]

omit [∀ r, DecidableRel (addUniversal G r).Adj] in
theorem conditionOf (three : 3 ≤ Fintype.card V) (ne : G ≠ ⊤) : OAMD.Simple.Condition G ↔
    (h G ^ 2 < 4 * m G ∨ 4 * m G = h G ^ 2 ∧ 12 * b G < h G ^ 2 * (h G + 2)) := by
  have hd := OAMD.Simple.deficitPos ne
  unfold OAMD.Simple.Condition
  rw [weightOf G three]
  unfold h m
  zify [hd.le]

/-- Theorem 1: the set has no gaps. -/
example (three : 3 ≤ Fintype.card V) (ne : G ≠ ⊤) (i j k : ℕ) (ij : i < j) (jk : j < k)
    (hi : Holds G i) (hk : Holds G k) : Strict G j :=
  (strictOf G j).mpr (OAMD.Simple.interval G three ne ij jk ((holdsOf G i).mp hi)
    ((holdsOf G k).mp hk))

/-- Theorem 2: the bound holds, strictly, for all large `r` exactly under this condition. -/
example (three : 3 ≤ Fintype.card V) (ne : G ≠ ⊤) :
    (∃ r₀, ∀ r ≥ r₀, Strict G r) ↔
      (h G ^ 2 < 4 * m G ∨ 4 * m G = h G ^ 2 ∧ 12 * b G < h G ^ 2 * (h G + 2)) := by
  rw [← conditionOf G three ne, ← OAMD.Simple.repaired G three ne]
  simp only [strictOf]

/-- Theorem 2, with "for infinitely many `r`". -/
example (three : 3 ≤ Fintype.card V) (ne : G ≠ ⊤) :
    (∀ r₀, ∃ r ≥ r₀, Holds G r) ↔
      (h G ^ 2 < 4 * m G ∨ 4 * m G = h G ^ 2 ∧ 12 * b G < h G ^ 2 * (h G + 2)) := by
  rw [← conditionOf G three ne, ← OAMD.Simple.infinitely G three ne]
  simp only [holdsOf]

/-- Theorem 3, case `4m = h²` with many triples: the bound never holds. -/
example (three : 3 ≤ Fintype.card V) (ne : G ≠ ⊤) (even : 4 * m G = h G ^ 2)
    (large : h G ^ 2 * (h G + 2) ≤ 12 * b G) (r : ℕ) : ¬ Holds G r := by
  rw [holdsOf, not_le]
  refine OAMD.Simple.neverRepaired G three ne even ?_ r
  have hd := OAMD.Simple.deficitPos ne
  rw [weightOf G three]
  unfold h at large
  zify [hd.le] at large
  exact large

/-- Theorem 3, case `4m < h²`: the set is bounded. -/
example (three : 3 ≤ Fintype.card V) (ne : G ≠ ⊤) (few : 4 * m G < h G ^ 2) (r : ℕ)
    (hr : Holds G r) : 2 * (Fintype.card V + r) ≤ h G ^ 2 * (h G + 2) :=
  OAMD.Simple.bounded G three ne few ((holdsOf G r).mp hr)

/-- Theorem 3, case `4m ≥ h²`: the set is closed upwards. -/
example (three : 3 ≤ Fintype.card V) (ne : G ≠ ⊤) (many : h G ^ 2 ≤ 4 * m G) (i j : ℕ)
    (ij : i < j) (hi : Holds G i) : Strict G j :=
  (strictOf G j).mpr (OAMD.Simple.upward G three ne many ij ((holdsOf G i).mp hi))
end

/-! ## The two examples, given by their missing edges -/

/-- Missing edges: `0–1`; `2` to each of `3, …, 17`; the triangles `18 19 20`, `21 22 23`,
`24 25 26`; the five-cycle `27 28 29 30 31`. -/
def missingWindow : List (ℕ × ℕ) :=
  [(0,1), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (2,14),
   (2,15), (2,16), (2,17), (18,19), (18,20), (19,20), (21,22), (21,23), (22,23), (24,25), (24,26),
   (25,26), (27,28), (28,29), (29,30), (30,31), (27,31)]
/-- Missing edges: `0` to each of `1, …, 16`, and `17–18`, `19–20`, …, `33–34`. -/
def missingHopeless : List (ℕ × ℕ) :=
  [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13),
   (0,14), (0,15), (0,16), (17,18), (19,20), (21,22), (23,24), (25,26), (27,28), (29,30), (31,32),
   (33,34)]
/-- All pairs of distinct vertices are edges, except the listed ones. -/
def allBut (n : ℕ) (l : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ (x.val, y.val) ∉ l ∧ (y.val, x.val) ∉ l
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem windowSame : allBut 32 missingWindow = OAMD.Examples.window := by
  have k : ∀ x y : Fin 32, ((x.val, y.val) ∉ missingWindow) ↔ OAMD.Examples.pieces x y = false := by
    decide +kernel
  ext x y
  exact and_congr Iff.rfl (and_congr (k x y) (k y x))
theorem hopelessSame : allBut 35 missingHopeless = OAMD.Examples.hopeless := by
  have k : ∀ x y : Fin 35, ((x.val, y.val) ∉ missingHopeless) ↔
      OAMD.Examples.starAndEdges x y = false := by decide +kernel
  ext x y
  exact and_congr Iff.rfl (and_congr (k x y) (k y x))

/-- The first graph satisfies the bound exactly after 9 to 16 additions. -/
example [∀ r, DecidableRel (addUniversal (allBut 32 missingWindow) r).Adj] (r : ℕ) :
    Holds (allBut 32 missingWindow) r ↔ 9 ≤ r ∧ r ≤ 16 := by
  rw [← OAMD.Examples.windowExactly r]
  unfold Holds
  rw [tauOf (H := OAMD.Simple.join OAMD.Examples.window (Fin r)) (by rw [same, windowSame]),
    upperOf (H := OAMD.Simple.join OAMD.Examples.window (Fin r)) (by rw [same, windowSame])]

/-- The second graph never satisfies it. -/
example [∀ r, DecidableRel (addUniversal (allBut 35 missingHopeless) r).Adj] (r : ℕ) :
    ¬ Holds (allBut 35 missingHopeless) r := by
  have := OAMD.Examples.hopelessNever r
  unfold Holds
  rw [tauOf (H := OAMD.Simple.join OAMD.Examples.hopeless (Fin r)) (by rw [same, hopelessSame]),
    upperOf (H := OAMD.Simple.join OAMD.Examples.hopeless (Fin r)) (by rw [same, hopelessSame])]
  exact not_le.mpr this

end Audit

#print axioms OAMD.Simple.interval
#print axioms OAMD.Simple.repaired
#print axioms OAMD.Simple.infinitely
#print axioms OAMD.Simple.neverRepaired
#print axioms OAMD.Simple.bounded
#print axioms OAMD.Simple.upward
#print axioms OAMD.Simple.weightMeaning
#print axioms OAMD.Examples.hopelessNever
#print axioms OAMD.Examples.windowExactly
