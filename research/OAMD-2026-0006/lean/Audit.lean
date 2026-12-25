import Main

/-!
The main statements written out again without the definitions of `Main.lean`.
Graphs, trees, connectedness, degree and distance are Mathlib's.
`L i` are the eigenvalues and `V i` the eigenvectors, one row for each index `i`.
-/

open Finset

-- Every finite graph Laplacian has an orthonormal eigenbasis.
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∃ (L : Fin n → ℝ) (V : Fin n → Fin n → ℝ),
      (∀ i j, (∑ a, V i a * V j a) = if i = j then 1 else 0) ∧
      ∀ i a, (G.degree a : ℝ) * V i a - (∑ b ∈ G.neighborFinset a, V i b) = L i * V i a :=
  OAMD.CoreEnergy.laplacianBasis G

-- Bounds (1) and (2). Here A and B are the vertices at distance one and two from the core.
example {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (tree : G.IsTree) (C : Finset (Fin n)) (core : (G.induce (C : Set (Fin n))).Connected)
    (radius : ∀ x, ∃ c ∈ C, G.dist x c ≤ 2)
    (L : Fin n → ℝ) (V : Fin n → Fin n → ℝ)
    (rows : ∀ i j, (∑ a, V i a * V j a) = if i = j then 1 else 0)
    (eig : ∀ i a, (G.degree a : ℝ) * V i a - (∑ b ∈ G.neighborFinset a, V i b) = L i * V i a) :
    let A := univ.filter fun a => a ∉ C ∧ ∃ c ∈ C, G.dist a c = 1
    let B := univ.filter fun b => (∀ c ∈ C, 1 < G.dist b c) ∧ ∃ c ∈ C, G.dist b c = 2
    let k := (A.filter fun a => ∃ b ∈ B, G.Adj a b).card
    let p := n - C.card - k
    let d := (∑ i, L i) / (n : ℝ)
    let φ := (Real.sqrt 5 - 1)/2
    let H := (∑ i, |L i - d|)/2
    d = 2 - 2/(n:ℝ) ∧ k ≤ p ∧
      (p:ℝ)*(d-1) + φ*k + (1-φ) ≤ H ∧
      (6 ≤ n → ((1+φ)/2 - 1/(n:ℝ))*((n:ℝ)-C.card) + (1-φ) ≤ H) :=
  OAMD.CoreEnergy.coreBound hn G tree C core radius L V rows eig

-- Bound (3), for every order.
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (tree : G.IsTree) (C : Finset (Fin n)) (core : (G.induce (C : Set (Fin n))).Connected)
    (radius : ∀ x, ∃ c ∈ C, G.dist x c ≤ 2)
    (L : Fin n → ℝ) (V : Fin n → Fin n → ℝ)
    (rows : ∀ i j, (∑ a, V i a * V j a) = if i = j then 1 else 0)
    (eig : ∀ i a, (G.degree a : ℝ) * V i a - (∑ b ∈ G.neighborFinset a, V i b) = L i * V i a) :
    ((1 + Real.sqrt 5)/4 - 1/(n:ℝ))*((n:ℝ)-C.card) ≤
      (∑ i, |L i - (∑ i, L i)/(n:ℝ)|)/2 := by
  have h := OAMD.CoreEnergy.weakBound G tree C core radius L V rows eig
  have e : (1 + OAMD.CoreEnergy.phi)/2 = (1 + Real.sqrt 5)/4 := by
    unfold OAMD.CoreEnergy.phi; ring
  rwa [e] at h

-- Bound (4), for a core without leaves.
example {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (tree : G.IsTree) (C : Finset (Fin n)) (core : (G.induce (C : Set (Fin n))).Connected)
    (radius : ∀ x, ∃ c ∈ C, G.dist x c ≤ 2) (noLeaf : ∀ c ∈ C, G.degree c ≠ 1)
    (L : Fin n → ℝ) (V : Fin n → Fin n → ℝ)
    (rows : ∀ i j, (∑ a, V i a * V j a) = if i = j then 1 else 0)
    (eig : ∀ i a, (G.degree a : ℝ) * V i a - (∑ b ∈ G.neighborFinset a, V i b) = L i * V i a) :
    let A := univ.filter fun a => a ∉ C ∧ ∃ c ∈ C, G.dist a c = 1
    let B := univ.filter fun b => (∀ c ∈ C, 1 < G.dist b c) ∧ ∃ c ∈ C, G.dist b c = 2
    let k := (A.filter fun a => ∃ b ∈ B, G.Adj a b).card
    let l := (univ.filter fun v => G.degree v = 1).card
    (1 - 2/(n:ℝ))*l + 1 + (Real.sqrt 5 - 1)/2*((k:ℝ)-1) ≤
      (∑ i, |L i - (∑ i, L i)/(n:ℝ)|)/2 :=
  OAMD.CoreEnergy.leafBound hn G tree C core radius noLeaf L V rows eig

-- The leaf form for every tree of diameter at least four. Here l counts the leaves, and l' counts
-- the vertices that are not leaves and have exactly one neighbour that is not a leaf.
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (tree : G.IsTree) (diameter : ∃ x y, 4 ≤ G.dist x y)
    (L : Fin n → ℝ) (V : Fin n → Fin n → ℝ)
    (rows : ∀ i j, (∑ a, V i a * V j a) = if i = j then 1 else 0)
    (eig : ∀ i a, (G.degree a : ℝ) * V i a - (∑ b ∈ G.neighborFinset a, V i b) = L i * V i a) :
    let l := (univ.filter fun v => G.degree v = 1).card
    let l' := (univ.filter fun v => G.degree v ≠ 1 ∧
      ((G.neighborFinset v).filter fun u => G.degree u ≠ 1).card = 1).card
    2 ≤ l' ∧
      (1 - 2/(n:ℝ))*l + 1 + (Real.sqrt 5 - 1)/2*((l':ℝ)-1) ≤
        (∑ i, |L i - (∑ i, L i)/(n:ℝ)|)/2 :=
  OAMD.CoreEnergy.diameterBound G tree diameter L V rows eig

-- The additive term is best possible, on arbitrarily large trees with a one-vertex core.
example (ε : ℝ) (he : 0 < ε) (M : ℕ) :
    ∃ n : ℕ, M ≤ n ∧ 6 ≤ n ∧ ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), G.IsTree ∧
      ∃ c : Fin n, (∀ x, G.dist x c ≤ 2) ∧
      ∀ (L : Fin n → ℝ) (V : Fin n → Fin n → ℝ),
        (∀ i j, (∑ a, V i a * V j a) = if i = j then 1 else 0) →
        (∀ i a, (G.degree a : ℝ) * V i a - (∑ b ∈ G.neighborFinset a, V i b) = L i * V i a) →
        (∑ i, |L i - (∑ i, L i)/(n:ℝ)|)/2 <
          ((1 + Real.sqrt 5)/4 - 1/(n:ℝ))*((n:ℝ)-1) + (3 - Real.sqrt 5)/2 + ε := by
  obtain ⟨m, h3, hM, tree, _, near, h⟩ := OAMD.CoreEnergy.sharpTree ε he M
  refine ⟨2*m+1, by omega, by omega, OAMD.CoreEnergy.subStar m, inferInstance, tree,
    OAMD.CoreEnergy.hub m, fun x => ?_, fun L V rows eig => ?_⟩
  · obtain ⟨c, hc, hx⟩ := near x
    rwa [mem_singleton.mp hc] at hx
  · have h := h L V rows eig
    dsimp only at h
    refine h.trans_le (le_of_eq ?_)
    unfold OAMD.CoreEnergy.phi
    ring

-- The coefficient of n - t is best possible.
example (c : ℝ) (hc : (1 + Real.sqrt 5)/4 < c) :
    ∃ n : ℕ, 6 ≤ n ∧ ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), G.IsTree ∧
      ∃ z : Fin n, (∀ x, G.dist x z ≤ 2) ∧
      ∀ (L : Fin n → ℝ) (V : Fin n → Fin n → ℝ),
        (∀ i j, (∑ a, V i a * V j a) = if i = j then 1 else 0) →
        (∀ i a, (G.degree a : ℝ) * V i a - (∑ b ∈ G.neighborFinset a, V i b) = L i * V i a) →
        (∑ i, |L i - (∑ i, L i)/(n:ℝ)|)/2 < (c - 1/(n:ℝ))*((n:ℝ)-1) := by
  obtain ⟨m, h3, tree, h⟩ := OAMD.CoreEnergy.sharpLeading c hc
  exact ⟨2*m+1, by omega, OAMD.CoreEnergy.subStar m, inferInstance, tree,
    OAMD.CoreEnergy.hub m, fun x => (OAMD.CoreEnergy.starDist x).2, h⟩

#print axioms OAMD.CoreEnergy.laplacianBasis
#print axioms OAMD.CoreEnergy.coreBound
#print axioms OAMD.CoreEnergy.weakBound
#print axioms OAMD.CoreEnergy.leafBound
#print axioms OAMD.CoreEnergy.diameterBound
#print axioms OAMD.CoreEnergy.starSpectrum
#print axioms OAMD.CoreEnergy.sharpTree
#print axioms OAMD.CoreEnergy.sharpLeading
