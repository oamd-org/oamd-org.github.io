import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Eigenvalue multiplicities of the eccentricity matrix of a connected graph.
-/

open Finset

namespace OAMD.Eccentricity

variable {V : Type*} [Fintype V]

/-- Eccentricity: the largest distance from `v`. -/
noncomputable def ecc (G : SimpleGraph V) (v : V) : ℕ := univ.sup fun u => G.dist v u

/-- The eccentricity matrix: keep `d(u,v)` when it equals the smaller eccentricity, else `0`. -/
noncomputable def eccMatrix (G : SimpleGraph V) (u v : V) : ℝ :=
  if G.dist u v = min (ecc G u) (ecc G v) then (G.dist u v : ℝ) else 0

/-- The eigenspace of the (real symmetric) eccentricity matrix at `ξ`. -/
def eigenspace (G : SimpleGraph V) (ξ : ℝ) : Submodule ℝ (V → ℝ) where
  carrier := {x | ∀ u, ∑ v, eccMatrix G u v * x v = ξ * x u}
  add_mem' := by
    intro x y hx hy u
    simp only [Set.mem_ofPred_eq] at hx hy
    simp only [Pi.add_apply, mul_add, sum_add_distrib, hx u, hy u]
  zero_mem' := by intro u; simp
  smul_mem' := by
    intro c x hx u
    simp only [Set.mem_ofPred_eq] at hx
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show ξ * (c * x u) = c * (ξ * x u) by ring, ← hx u, mul_sum]
    exact sum_congr rfl fun v _ => by ring

/-- The dimension of the eigenspace at `ξ`. -/
noncomputable def dimEig (G : SimpleGraph V) (ξ : ℝ) : ℕ := Module.finrank ℝ (eigenspace G ξ)

/-- Multiplicity of `ξ` as an eigenvalue of the eccentricity matrix: its multiplicity as a root of
the characteristic polynomial. -/
noncomputable def mult [DecidableEq V] (G : SimpleGraph V) (ξ : ℝ) : ℕ :=
  (Matrix.charpoly (eccMatrix G)).rootMultiplicity ξ

/-! ### The two notions of multiplicity agree -/

section Alg
open Polynomial

/-- For a real symmetric matrix, the multiplicity of `ξ` as a root of the characteristic
polynomial is the dimension of the eigenspace. -/
theorem rootMultiplicity_charpoly {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.transpose = A) (ξ : ℝ) :
    A.charpoly.rootMultiplicity ξ =
      Module.finrank ℝ (LinearMap.ker (A.mulVecLin - ξ • LinearMap.id)) := by
  set f : (V → ℝ) →ₗ[ℝ] (V → ℝ) := A.mulVecLin with hf
  set T : (V → ℝ) →ₗ[ℝ] (V → ℝ) := f - ξ • LinearMap.id with hT
  have hTf : ∀ x, f x = ξ • x + T x := fun x => by simp [hT]
  have symf : ∀ x y, f x ⬝ᵥ y = x ⬝ᵥ f y := fun x y => by
    simp only [hf, Matrix.mulVecLin_apply]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA]
  have sym : ∀ x y, T x ⬝ᵥ y = x ⬝ᵥ T y := fun x y => by
    have := symf x y
    simp only [hTf, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul] at this
    exact add_left_cancel this
  have disj : ∀ x, T x = 0 → x ∈ LinearMap.range T → x = 0 := by
    rintro x hx ⟨y, rfl⟩
    refine dotProduct_self_eq_zero.mp ?_
    rw [sym, hx, dotProduct_zero]
  have hdis : Disjoint (LinearMap.ker T) (LinearMap.range T) :=
    Submodule.disjoint_def.mpr fun x hx hr => disj x (LinearMap.mem_ker.mp hx) hr
  have hcompl : IsCompl (LinearMap.ker T) (LinearMap.range T) := by
    refine ⟨hdis, codisjoint_iff.mpr (Submodule.eq_top_of_disjoint _ _ ?_ hdis)⟩
    have := LinearMap.finrank_range_add_finrank_ker T
    omega
  let bK := Module.finBasis ℝ (LinearMap.ker T)
  let bR := Module.finBasis ℝ (LinearMap.range T)
  let b := (bK.prod bR).map (Submodule.prodEquivOfIsCompl _ _ hcompl)
  have hbl : ∀ j, b (Sum.inl j) = bK j := fun j => by simp [b]
  have hbr : ∀ j, b (Sum.inr j) = bR j := fun j => by simp [b]
  have hreprR : ∀ x ∈ LinearMap.range T, ∀ i, b.repr x (Sum.inl i) = 0 := by
    intro x hx i
    have := Submodule.prodEquivOfIsCompl_symm_apply_right _ _ hcompl ⟨x, hx⟩
    simp only at this
    simp [b, this]
  have hfR : ∀ x ∈ LinearMap.range T, f x ∈ LinearMap.range T := fun x hx => by
    rw [hTf]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx) (LinearMap.mem_range_self _ _)
  let e : V ≃ (Fin (Module.finrank ℝ (LinearMap.ker T)) ⊕ Fin (Module.finrank ℝ (LinearMap.range T))) :=
    Fintype.equivOfCardEq (by
      have := LinearMap.finrank_range_add_finrank_ker T
      rw [Module.finrank_fintype_fun_eq_card] at this
      simp; omega)
  let c := (Pi.basisFun ℝ V).reindex e
  let D : Matrix (Fin (Module.finrank ℝ (LinearMap.range T))) (Fin (Module.finrank ℝ (LinearMap.range T))) ℝ :=
    fun i j => b.repr (f (bR j)) (Sum.inr i)
  have h1 : LinearMap.toMatrix c c f = Matrix.reindex e e A := by
    ext i j
    simp [LinearMap.toMatrix_apply, c, hf]
  have h2 : LinearMap.toMatrix b b f = Matrix.fromBlocks (Matrix.diagonal fun _ => ξ) 0 0 D := by
    have hK : ∀ j, f (bK j : V → ℝ) = ξ • b (Sum.inl j) := fun j => by
      rw [hTf, LinearMap.mem_ker.mp (bK j).2, add_zero, hbl]
    ext i j
    rw [LinearMap.toMatrix_apply]
    rcases i with i | i <;> rcases j with j | j
    · rw [hbl, hK, map_smul, Module.Basis.repr_self]
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    · rw [hbr, hreprR _ (hfR _ (bR j).2)]; simp
    · rw [hbl, hK, map_smul, Module.Basis.repr_self]; simp
    · rw [hbr]; rfl
  have h3 : A.charpoly = (X - C ξ) ^ Module.finrank ℝ (LinearMap.ker T) * D.charpoly := by
    rw [← Matrix.charpoly_reindex e A, ← h1]
    have := Matrix.charpoly_eq_of_mul_eq_mul (A := LinearMap.toMatrix c c f)
      (B := LinearMap.toMatrix b b f) (P := c.toMatrix b) ?_ ?_
    · rw [this, h2, Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_diagonal]; simp
    · have : Invertible (c.toMatrix b) := c.invertibleToMatrix b
      exact (Matrix.isUnit_det_of_invertible (c.toMatrix b)).ne_zero
    · rw [linearMap_toMatrix_mul_basis_toMatrix, basis_toMatrix_mul_linearMap_toMatrix]
  have h4 : ¬ IsRoot D.charpoly ξ := by
    intro h
    rw [IsRoot, Matrix.eval_charpoly] at h
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    let x : LinearMap.range T := ∑ j, v j • bR j
    have hx : T x = 0 := by
      have hmem : T (x : V → ℝ) ∈ LinearMap.range T := LinearMap.mem_range_self _ _
      apply b.repr.injective
      rw [map_zero]
      ext i
      rcases i with i | i
      · rw [hreprR _ hmem]; rfl
      · have hTx : T (x : V → ℝ) = ∑ j, v j • f (bR j) - ξ • ∑ j, v j • b (Sum.inr j) := by
          have : (x : V → ℝ) = ∑ j, v j • (bR j : V → ℝ) := by simp [x]
          rw [eq_sub_iff_add_eq, add_comm, show ∑ j, v j • b (Sum.inr j) = (x : V → ℝ) by
            rw [this]; exact sum_congr rfl fun j _ => by rw [hbr], ← hTf, this, map_sum]
          exact sum_congr rfl fun j _ => map_smul _ _ _
        have h5 := congrFun hv0 i
        rw [Matrix.sub_mulVec] at h5
        simp only [Pi.sub_apply, Pi.zero_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal] at h5
        change b.coord (Sum.inr i) (T (x : V → ℝ)) = 0
        rw [hTx, map_sub, map_smul, map_sum, map_sum]
        simp only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul]
        have h6 : ∑ j, v j * (Finsupp.single (Sum.inr j : Fin (Module.finrank ℝ (LinearMap.ker T)) ⊕ _) (1 : ℝ)) (Sum.inr i) = v i := by
          rw [sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]; simp
        have h7 : ∑ j, v j * (b.repr (f (bR j))) (Sum.inr i) = (Matrix.mulVec D v) i :=
          sum_congr rfl fun j _ => mul_comm _ _
        rw [h6, h7]
        linarith
    have h0 : x = 0 := Subtype.ext (disj _ hx x.2)
    exact hv (funext fun j => (Fintype.linearIndependent_iff.mp bR.linearIndependent) v h0 j)
  have hX : ((X - C ξ) ^ Module.finrank ℝ (LinearMap.ker T) : ℝ[X]) ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero ξ)
  rw [h3, rootMultiplicity_mul (mul_ne_zero hX (Matrix.charpoly_monic D).ne_zero),
    rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero h4, add_zero]

end Alg

theorem eccMatrix_symm (G : SimpleGraph V) (u v : V) : eccMatrix G u v = eccMatrix G v u := by
  unfold eccMatrix
  rw [G.dist_comm, min_comm]

theorem mult_eq_dimEig [DecidableEq V] (G : SimpleGraph V) (ξ : ℝ) : mult G ξ = dimEig G ξ := by
  have h := rootMultiplicity_charpoly (A := eccMatrix G)
    (Matrix.ext fun u v => eccMatrix_symm G v u) ξ
  have hk : LinearMap.ker (Matrix.mulVecLin (eccMatrix G) - ξ • LinearMap.id) = eigenspace G ξ := by
    ext x
    rw [LinearMap.mem_ker]
    constructor
    · intro h u; exact sub_eq_zero.mp (congrFun h u)
    · intro h; funext u; exact sub_eq_zero.mpr (h u)
  rw [hk] at h
  exact h

/-! ### Factorisations of bounded inner size -/

/-- `A` factors through a space of dimension `k`. -/
def Fac {S : Type*} (A : S → S → ℝ) (k : ℕ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (P : S → K → ℝ) (Q : K → S → ℝ),
    Fintype.card K = k ∧ ∀ u v, A u v = ∑ j, P u j * Q j v

theorem Fac.restrict {S T : Type*} {A : S → S → ℝ} {k : ℕ} (h : Fac A k) (f : T → S) :
    Fac (fun u v => A (f u) (f v)) k := by
  obtain ⟨K, i, P, Q, hk, h⟩ := h
  exact ⟨K, i, fun u => P (f u), fun j v => Q j (f v), hk, fun u v => h _ _⟩

theorem Fac.mul {S : Type*} {A B : S → S → ℝ} {k l : ℕ} (h : Fac A k) (h' : Fac B l) :
    Fac (fun u v => A u v * B u v) (k * l) := by
  obtain ⟨K, i, P, Q, hk, h⟩ := h
  obtain ⟨L, i', P', Q', hl, h'⟩ := h'
  refine ⟨K × L, inferInstance, fun u j => P u j.1 * P' u j.2, fun j v => Q j.1 v * Q' j.2 v,
    by rw [Fintype.card_prod, hk, hl], fun u v => ?_⟩
  beta_reduce
  rw [h, h', sum_mul_sum, Fintype.sum_prod_type]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

theorem Fac.sub_const {S : Type*} {A : S → S → ℝ} {k : ℕ} (h : Fac A k) (c : ℝ) :
    Fac (fun u v => A u v - c) (k + 1) := by
  obtain ⟨K, i, P, Q, hk, h⟩ := h
  refine ⟨Option K, inferInstance, fun u j => j.elim 1 (P u), fun j v => j.elim (-c) (fun a => Q a v),
    by rw [Fintype.card_option, hk], fun u v => ?_⟩
  beta_reduce
  rw [Fintype.sum_option, h]
  simp only [Option.elim]
  ring

/-- A matrix with nonzero diagonal and zero off-diagonal entries has full rank. -/
theorem Fac.card_le {S : Type*} [Fintype S] {A : S → S → ℝ} {k : ℕ} (h : Fac A k)
    (off : ∀ u v, u ≠ v → A u v = 0) (dia : ∀ u, A u u ≠ 0) : Fintype.card S ≤ k := by
  classical
  obtain ⟨K, i, P, Q, hk, h⟩ := h
  let T : (S → ℝ) →ₗ[ℝ] (K → ℝ) :=
    { toFun := fun x j => ∑ v, Q j v * x v
      map_add' := by intro x y; ext j; simp [mul_add, sum_add_distrib]
      map_smul' := by
        intro c x; ext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        exact sum_congr rfl fun v _ => by ring }
  have inj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    ext u
    have h1 : ∑ v, A u v * x v = 0 := by
      calc ∑ v, A u v * x v = ∑ v, ∑ j, P u j * (Q j v * x v) :=
            sum_congr rfl fun v _ => by
              rw [h, sum_mul]; exact sum_congr rfl fun j _ => by ring
        _ = ∑ j, P u j * T x j := by
              rw [sum_comm]; exact sum_congr rfl fun j _ => by rw [← mul_sum]; rfl
        _ = 0 := by simp [hx]
    rw [sum_eq_single u (fun v _ hv => by rw [off u v (Ne.symm hv), zero_mul])
      (fun h => absurd (mem_univ u) h)] at h1
    exact (mul_eq_zero.mp h1).resolve_left (dia u)
  have := LinearMap.finrank_le_finrank_of_injective inj
  rwa [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, hk] at this

/-- If `ξ` has multiplicity `n - r`, then `E - ξ I` factors through dimension `r`. -/
theorem fac_of_dimEig [DecidableEq V] (G : SimpleGraph V) (ξ : ℝ) :
    ∃ r, r + dimEig G ξ = Fintype.card V ∧
      Fac (fun u v => eccMatrix G u v - if u = v then ξ else 0) r := by
  let T : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun x u => ∑ v, eccMatrix G u v * x v - ξ * x u
      map_add' := by intro x y; ext j; simp only [Pi.add_apply, mul_add, sum_add_distrib]; ring
      map_smul' := by
        intro c x; ext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, mul_sum]
        congr 1
        · exact sum_congr rfl fun v _ => by ring
        · ring }
  have hker : LinearMap.ker T = eigenspace G ξ := by
    ext x
    rw [LinearMap.mem_ker]
    constructor
    · intro h u; exact sub_eq_zero.mp (congrFun h u)
    · intro h; ext u; exact sub_eq_zero.mpr (h u)
  refine ⟨Module.finrank ℝ (LinearMap.range T), ?_, ?_⟩
  · have := LinearMap.finrank_range_add_finrank_ker T
    rw [hker, Module.finrank_fintype_fun_eq_card] at this
    exact this
  · let b := Module.finBasis ℝ (LinearMap.range T)
    let c : V → LinearMap.range T := fun v => ⟨T (Pi.single v 1), LinearMap.mem_range_self _ _⟩
    refine ⟨Fin (Module.finrank ℝ (LinearMap.range T)), inferInstance,
      fun u j => (b j : V → ℝ) u, fun j v => b.repr (c v) j, Fintype.card_fin _, fun u v => ?_⟩
    have h1 : (c v : V → ℝ) u = eccMatrix G u v - if u = v then ξ else 0 := by
      change ∑ w, eccMatrix G u w * (Pi.single v 1 : V → ℝ) w - ξ * (Pi.single v 1 : V → ℝ) u = _
      rw [sum_eq_single v (fun w _ hw => by simp [Pi.single_eq_of_ne hw])
        (fun h => absurd (mem_univ v) h)]
      by_cases huv : u = v
      · subst huv; simp
      · simp [huv]
    beta_reduce
    rw [← h1]
    conv_lhs => rw [← b.sum_repr (c v)]
    rw [Submodule.coe_sum, Finset.sum_apply]
    exact sum_congr rfl fun j _ => by simp [mul_comm]

/-! ### Distances -/

theorem dist_le_ecc (G : SimpleGraph V) (u v : V) : G.dist u v ≤ ecc G u :=
  le_sup (f := fun w => G.dist u w) (mem_univ v)

theorem ecc_le {G : SimpleGraph V} {u : V} {k : ℕ} (h : ∀ v, G.dist u v ≤ k) : ecc G u ≤ k :=
  Finset.sup_le fun v _ => h v

omit [Fintype V] in
/-- A vertex at distance at most `a + b` is reached through one at distance at most `a`. -/
theorem exists_between {G : SimpleGraph V} (hG : G.Connected) {z v : V} {a b : ℕ}
    (h : G.dist z v ≤ a + b) : ∃ u, G.dist z u ≤ a ∧ G.dist u v ≤ b := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist z v
  refine ⟨p.getVert a, ?_, ?_⟩
  · refine (SimpleGraph.dist_le (p.take a)).trans ?_
    simp
  · refine (SimpleGraph.dist_le (p.drop a)).trans ?_
    simp; omega

/-- Balls of radius `a + b` are small when balls of radius `a` and `b` are. -/
theorem ball_mul [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected) {a b A B : ℕ}
    (ha : ∀ z, (univ.filter fun v => G.dist z v ≤ a).card ≤ A)
    (hb : ∀ z, (univ.filter fun v => G.dist z v ≤ b).card ≤ B) (z : V) :
    (univ.filter fun v => G.dist z v ≤ a + b).card ≤ A * B := by
  have : (univ.filter fun v => G.dist z v ≤ a + b) ⊆
      (univ.filter fun u => G.dist z u ≤ a).biUnion
        fun u => univ.filter fun v => G.dist u v ≤ b := by
    intro v hv
    obtain ⟨u, h1, h2⟩ := exists_between hG (mem_filter.mp hv).2
    exact mem_biUnion.mpr ⟨u, by simp [h1], by simp [h2]⟩
  calc _ ≤ _ := card_le_card this
    _ ≤ (univ.filter fun u => G.dist z u ≤ a).card * B := card_biUnion_le_card_mul _ _ _ fun u _ => hb u
    _ ≤ A * B := Nat.mul_le_mul_right _ (ha z)

/-! ### Small sets on which the matrix takes few values -/

section Small
variable [DecidableEq V] {G : SimpleGraph V} {ξ : ℝ} {r : ℕ}

omit [DecidableEq V] in
theorem eccMatrix_self (u : V) : eccMatrix G u u = 0 := by simp [eccMatrix]

/-- A set on which the matrix vanishes off the diagonal has at most `r` elements. -/
theorem card_zero (hf : Fac (fun u v => eccMatrix G u v - if u = v then ξ else 0) r)
    (h0 : ξ ≠ 0) (S : Finset V) (hS : ∀ u ∈ S, ∀ v ∈ S, eccMatrix G u v = 0) : S.card ≤ r := by
  have := (hf.restrict (fun u : S => (u : V))).card_le ?_ ?_
  · simpa using this
  · intro u v huv
    have : (u : V) ≠ v := fun h => huv (Subtype.ext h)
    simp [hS u u.2 v v.2, this]
  · intro u; simp [eccMatrix_self, h0]

/-- A set on which the matrix takes only the values `0, 2` has at most `r (r + 1)` elements. -/
theorem card_zero_two (hf : Fac (fun u v => eccMatrix G u v - if u = v then ξ else 0) r)
    (h0 : ξ ≠ 0) (h2 : ξ ≠ -2) (S : Finset V)
    (hS : ∀ u ∈ S, ∀ v ∈ S, eccMatrix G u v = 0 ∨ eccMatrix G u v = 2) :
    S.card ≤ r * (r + 1) := by
  have := ((hf.mul (hf.sub_const 2)).restrict (fun u : S => (u : V))).card_le ?_ ?_
  · simpa using this
  · intro u v huv
    have : (u : V) ≠ v := fun h => huv (Subtype.ext h)
    rcases hS u u.2 v v.2 with h | h <;> simp [h, this]
  · intro u
    simp only [eccMatrix_self, ite_true]
    refine mul_ne_zero (by simpa using h0) fun h => h2 (by linarith)

/-- If the whole matrix takes only the values `0, 1, 2`, there are at most `r (r+1)^2` vertices. -/
theorem card_zero_one_two (hf : Fac (fun u v => eccMatrix G u v - if u = v then ξ else 0) r)
    (h0 : ξ ≠ 0) (h1 : ξ ≠ -1) (h2 : ξ ≠ -2)
    (hS : ∀ u v, eccMatrix G u v = 0 ∨ eccMatrix G u v = 1 ∨ eccMatrix G u v = 2) :
    Fintype.card V ≤ r * (r + 1) * (r + 1) := by
  refine ((hf.mul (hf.sub_const 2)).mul (hf.sub_const 1)).card_le ?_ ?_
  · intro u v huv
    rcases hS u v with h | h | h <;> simp [h, huv]
  · intro u
    simp only [eccMatrix_self, ite_true]
    refine mul_ne_zero (mul_ne_zero (by simpa using h0) fun h => h2 (by linarith)) fun h => h1 (by linarith)

end Small

theorem eccMatrix_eq_zero_of_lt {G : SimpleGraph V} {u v : V}
    (h : G.dist u v < min (ecc G u) (ecc G v)) : eccMatrix G u v = 0 := by
  rw [eccMatrix, ite_eq_right h.ne]

/-- **Main bound.** If `ξ ∉ {-2,-1,0}` has multiplicity at least `n - i` in the eccentricity matrix
of a connected graph on `n` vertices, then `n ≤ (i + 1)^4`. -/
theorem card_le_of_dimEig (G : SimpleGraph V) (hG : G.Connected) (ξ : ℝ) (i : ℕ)
    (h0 : ξ ≠ 0) (h1 : ξ ≠ -1) (h2 : ξ ≠ -2) (hi : Fintype.card V ≤ dimEig G ξ + i) :
    Fintype.card V ≤ (i + 1) ^ 4 := by
  classical
  obtain ⟨r, hr, hf⟩ := fac_of_dimEig G ξ
  have hri : r ≤ i := by omega
  suffices h : Fintype.card V ≤ (r + 1) ^ 4 from
    h.trans (Nat.pow_le_pow_left (by omega) 4)
  have := hG.nonempty
  obtain ⟨z, -, hz⟩ := exists_min_image univ (fun v => ecc G v) univ_nonempty
  have hz : ∀ v, ecc G z ≤ ecc G v := fun v => hz v (mem_univ v)
  have hball : ∀ k, ecc G z ≤ k → (univ.filter fun v => G.dist z v ≤ k) = univ := by
    intro k hk
    exact filter_true_of_mem fun v _ => (dist_le_ecc G z v).trans hk
  have hdiam : ∀ k u v w, G.dist w u ≤ k → G.dist w v ≤ k → G.dist u v ≤ k + k := by
    intro k u v w hu hv
    have := hG.dist_triangle (u := u) (v := w) (w := v)
    rw [G.dist_comm (u := u) (v := w)] at this
    omega
  rcases Nat.lt_or_ge 2 (ecc G z) with h3 | h3
  · -- radius at least three
    set ρ := (ecc G z - 1) / 2 with hρ
    have hb : ∀ w, (univ.filter fun v => G.dist w v ≤ ρ).card ≤ r := by
      intro w
      refine card_zero hf h0 _ fun u hu v hv => eccMatrix_eq_zero_of_lt ?_
      have := hdiam ρ u v w (mem_filter.mp hu).2 (mem_filter.mp hv).2
      have h4 := hz u
      have h5 := hz v
      rw [lt_min_iff]
      omega
    have hb4 := ball_mul hG (ball_mul hG hb hb) (ball_mul hG hb hb) z
    rw [hball _ (by omega), card_univ] at hb4
    calc Fintype.card V ≤ r * r * (r * r) := hb4
      _ = r ^ 4 := by ring
      _ ≤ (r + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  · rcases Nat.lt_or_ge 1 (ecc G z) with h4 | h4
    · -- radius two
      have hb : ∀ w, (univ.filter fun v => G.dist w v ≤ 1).card ≤ r * (r + 1) := by
        intro w
        refine card_zero_two hf h0 h2 _ fun u hu v hv => ?_
        have h5 := hdiam 1 u v w (mem_filter.mp hu).2 (mem_filter.mp hv).2
        have h6 := hz u
        have h7 := hz v
        have h8 : 2 ≤ min (ecc G u) (ecc G v) := le_min (by omega) (by omega)
        unfold eccMatrix
        split_ifs with h
        · right
          have : G.dist u v = 2 := by omega
          rw [this]; norm_num
        · left; rfl
      have hb2 := ball_mul hG hb hb z
      rw [hball _ (by omega), card_univ] at hb2
      calc Fintype.card V ≤ r * (r + 1) * (r * (r + 1)) := hb2
        _ ≤ (r + 1) * (r + 1) * ((r + 1) * (r + 1)) := by gcongr <;> omega
        _ = (r + 1) ^ 4 := by ring
    · -- radius at most one
      have := card_zero_one_two hf h0 h1 h2 fun u v => by
        have h5 := hdiam 1 u v z ((dist_le_ecc G z u).trans h4) ((dist_le_ecc G z v).trans h4)
        unfold eccMatrix
        split_ifs with h
        · have : G.dist u v = 0 ∨ G.dist u v = 1 ∨ G.dist u v = 2 := by omega
          rcases this with h | h | h <;> simp [h]
        · left; rfl
      calc Fintype.card V ≤ r * (r + 1) * (r + 1) := this
        _ ≤ (r + 1) * (r + 1) * (r + 1) * (r + 1) := by
            calc r * (r + 1) * (r + 1) ≤ (r + 1) * (r + 1) * (r + 1) := by gcongr; omega
              _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
        _ = (r + 1) ^ 4 := by ring

/-! ### Graphs in which every vertex has the same eccentricity -/

theorem eccMatrix_of_const {G : SimpleGraph V} {d : ℕ} (hle : ∀ u v, G.dist u v ≤ d)
    (hex : ∀ u, ∃ v, G.dist u v = d) (u v : V) :
    eccMatrix G u v = if G.dist u v = d then (d : ℝ) else 0 := by
  have h : ∀ w, ecc G w = d := fun w => le_antisymm (ecc_le (hle w)) <| by
    obtain ⟨v, hv⟩ := hex w
    exact hv ▸ dist_le_ecc G w v
  rw [eccMatrix, h, h, min_self]
  split_ifs with h'
  · rw [h']
  · rfl

/-- `|K|` linear conditions that force the eigenvector equation give multiplicity `≥ n - |K|`. -/
theorem card_le_dimEig_add {G : SimpleGraph V} {ξ : ℝ} {K : Type*} [Fintype K]
    (C : (V → ℝ) →ₗ[ℝ] (K → ℝ)) (h : ∀ x, C x = 0 → x ∈ eigenspace G ξ) :
    Fintype.card V ≤ dimEig G ξ + Fintype.card K := by
  have h1 := LinearMap.finrank_range_add_finrank_ker C
  rw [Module.finrank_fintype_fun_eq_card] at h1
  have h2 : Module.finrank ℝ (LinearMap.range C) ≤ Fintype.card K := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le (LinearMap.range C)
  have h3 : Module.finrank ℝ (LinearMap.ker C) ≤ dimEig G ξ :=
    Submodule.finrank_mono fun x hx => h x (LinearMap.mem_ker.mp hx)
  omega

theorem dist_boxProd {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β} (hG : G.Connected)
    (hH : H.Connected) (x y : α × β) :
    (G □ H).dist x y = G.dist x.1 y.1 + H.dist x.2 y.2 := by
  have h := SimpleGraph.edist_boxProd (G := G) (H := H) x y
  rw [← (hG.boxProd hH x y).coe_dist_eq_edist, ← (hG x.1 y.1).coe_dist_eq_edist,
    ← (hH x.2 y.2).coe_dist_eq_edist] at h
  exact_mod_cast h

/-- The rook's graph: the Cartesian product of two complete graphs. -/
abbrev rook (m : ℕ) : SimpleGraph (Fin m × Fin m) := (⊤ : SimpleGraph (Fin m)) □ (⊤ : SimpleGraph (Fin m))

theorem sum_ne {m : ℕ} (f : Fin m → ℝ) (i : Fin m) :
    ∑ j, (if i = j then 0 else f j) = ∑ j, f j - f i := by
  rw [eq_sub_iff_add_eq, ← sum_erase_add _ f (mem_univ i), ← sum_erase_add _ _ (mem_univ i)]
  simp only [ite_true, add_zero]
  congr 1
  exact sum_congr rfl fun j hj => by simp [Ne.symm (ne_of_mem_erase hj)]

theorem rook_connected (m : ℕ) : (rook (m + 1)).Connected :=
  SimpleGraph.connected_top.boxProd SimpleGraph.connected_top

theorem rook_dist (m : ℕ) (x y : Fin (m + 1) × Fin (m + 1)) :
    (rook (m + 1)).dist x y = (if x.1 = y.1 then 0 else 1) + (if x.2 = y.2 then 0 else 1) := by
  rw [dist_boxProd SimpleGraph.connected_top SimpleGraph.connected_top, SimpleGraph.dist_top,
    SimpleGraph.dist_top]

/-- **Counterexample.** `2` has multiplicity at least `m^2` for the rook's graph on `(m+1)^2` vertices. -/
theorem rook_dimEig (m : ℕ) (hm : 1 ≤ m) : m ^ 2 ≤ dimEig (rook (m + 1)) 2 := by
  let C : (Fin (m + 1) × Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) ⊕ Fin m → ℝ) :=
    { toFun := fun x => Sum.elim (fun a => ∑ b, x (a, b)) (fun b => ∑ a, x (a, b.castSucc))
      map_add' := by
        intro x y; ext j; rcases j with j | j <;> simp [sum_add_distrib]
      map_smul' := by
        intro c x; ext j; rcases j with j | j <;> simp [mul_sum] }
  have hne : ∀ a : Fin (m + 1), ∃ b, a ≠ b := by
    have : Nontrivial (Fin (m + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    intro a
    obtain ⟨b, hb⟩ := exists_ne a
    exact ⟨b, hb.symm⟩
  have key := card_le_dimEig_add (G := rook (m + 1)) (ξ := 2) C ?_
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum] at key
    nlinarith
  intro x hx u
  have hrow : ∀ a, ∑ b, x (a, b) = 0 := fun a => congrFun hx (Sum.inl a)
  have hcol' : ∀ b : Fin m, ∑ a, x (a, b.castSucc) = 0 := fun b => congrFun hx (Sum.inr b)
  have hcol : ∀ b, ∑ a, x (a, b) = 0 := by
    have htot : ∑ b, ∑ a, x (a, b) = 0 := by rw [sum_comm]; simp [hrow]
    intro b
    refine Fin.lastCases ?_ hcol' b
    rw [Fin.sum_univ_castSucc] at htot
    simpa [hcol'] using htot
  have hE : ∀ v, eccMatrix (rook (m + 1)) u v * x v =
      2 * (if u.1 = v.1 then 0 else if u.2 = v.2 then 0 else x v) := by
    intro v
    rw [eccMatrix_of_const (d := 2)]
    · rw [rook_dist]
      by_cases h1 : u.1 = v.1 <;> by_cases h2 : u.2 = v.2 <;> simp [h1, h2]
    · intro u v; rw [rook_dist]; split_ifs <;> omega
    · intro u
      obtain ⟨a, ha⟩ := hne u.1
      obtain ⟨b, hb⟩ := hne u.2
      exact ⟨(a, b), by rw [rook_dist]; simp [ha, hb]⟩
  rw [sum_congr rfl fun v _ => hE v, ← mul_sum, Fintype.sum_prod_type]
  congr 1
  have h1 : ∀ a, ∑ b, (if u.1 = a then 0 else if u.2 = b then 0 else x (a, b)) =
      if u.1 = a then 0 else -x (a, u.2) := by
    intro a
    split_ifs with h
    · simp
    · rw [sum_ne (fun b => x (a, b)), hrow]; ring
  rw [sum_congr rfl fun a _ => h1 a, sum_ne (fun a => -x (a, u.2)), sum_neg_distrib, hcol]
  simp

/-- The multiplicity of a nonzero eigenvalue is less than the number of vertices. -/
theorem dimEig_lt [Nonempty V] (G : SimpleGraph V) {ξ : ℝ} (h0 : ξ ≠ 0) :
    dimEig G ξ < Fintype.card V := by
  classical
  obtain ⟨r, hr, hf⟩ := fac_of_dimEig G ξ
  obtain ⟨v⟩ := ‹Nonempty V›
  have := card_zero hf h0 {v} (by simp [eccMatrix_self])
  simp only [card_singleton] at this
  omega

/-! ### Eigenvalues that fill almost the whole spectrum -/

/-- Arbitrarily large connected graphs in which every eccentricity is `d` and all but a fraction
`k / m` of the eigenvalues of the distance-`d` graph equal `s`. -/
def Good (d : ℕ) (s : ℝ) (k : ℕ) : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (K : Type) (_ : Fintype K)
    (C : (V → ℝ) →ₗ[ℝ] (K → ℝ)), G.Connected ∧ (∀ u v, G.dist u v ≤ d) ∧
      (∀ u, ∃ v, G.dist u v = d) ∧ m ≤ Fintype.card V ∧
      m * Fintype.card K ≤ k * Fintype.card V ∧
      ∀ x, C x = 0 → ∀ u, ∑ v, (if G.dist u v = d then x v else 0) = s * x u

theorem exists_ne_fin {m : ℕ} (hm : 2 ≤ m) (a : Fin m) : ∃ b, a ≠ b := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  obtain ⟨b, hb⟩ := exists_ne a
  exact ⟨b, hb.symm⟩

theorem top_connected {m : ℕ} (hm : 2 ≤ m) : (⊤ : SimpleGraph (Fin m)).Connected := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  exact SimpleGraph.connected_top

/-- Complete graphs. -/
theorem good_complete : Good 1 (-1) 1 := by
  intro m hm
  let C : (Fin m → ℝ) →ₗ[ℝ] (Unit → ℝ) :=
    { toFun := fun x _ => ∑ b, x b
      map_add' := by intro x y; ext; simp [sum_add_distrib]
      map_smul' := by intro c x; ext; simp [mul_sum] }
  refine ⟨Fin m, inferInstance, ⊤, Unit, inferInstance, C, top_connected hm, ?_, ?_, by simp,
    by simp, ?_⟩
  · intro u v; rw [SimpleGraph.dist_top]; split_ifs <;> omega
  · intro u
    obtain ⟨v, hv⟩ := exists_ne_fin hm u
    exact ⟨v, by rw [SimpleGraph.dist_top]; simp [hv]⟩
  · intro x hx u
    have h0 : ∑ b, x b = 0 := congrFun hx ()
    have : ∀ v, (if (⊤ : SimpleGraph (Fin m)).dist u v = 1 then x v else 0) =
        if u = v then 0 else x v := by
      intro v; rw [SimpleGraph.dist_top]; by_cases h : u = v <;> simp [h]
    rw [sum_congr rfl fun v _ => this v, sum_ne, h0]; ring

/-- The complete bipartite graph with parts of size `m`. -/
abbrev bip (m : ℕ) : SimpleGraph (Fin 2 × Fin m) := (⊤ : SimpleGraph (Fin 2)).comap Prod.fst

theorem bip_adj {m : ℕ} (u v : Fin 2 × Fin m) : (bip m).Adj u v ↔ u.1 ≠ v.1 := by
  simp [bip]

theorem bip_connected {m : ℕ} (hm : 2 ≤ m) : (bip m).Connected := by
  have : Nonempty (Fin 2 × Fin m) := ⟨(0, ⟨0, by omega⟩)⟩
  refine ⟨fun u v => ?_⟩
  by_cases h : u.1 = v.1
  · obtain ⟨c, hc⟩ := exists_ne_fin le_rfl u.1
    exact (((bip_adj u (c, u.2)).mpr hc).reachable).trans
      ((bip_adj (c, u.2) v).mpr (by rw [← h]; exact hc.symm)).reachable
  · exact ((bip_adj u v).mpr h).reachable

theorem bip_dist {m : ℕ} (hm : 2 ≤ m) (u v : Fin 2 × Fin m) :
    (bip m).dist u v = if u = v then 0 else if u.1 = v.1 then 2 else 1 := by
  have hc := bip_connected hm
  split_ifs with h1 h2
  · rw [h1, SimpleGraph.dist_self]
  · obtain ⟨c, hc'⟩ := exists_ne_fin le_rfl u.1
    have h3 : (bip m).dist u (c, u.2) = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr ((bip_adj _ _).mpr hc')
    have h4 : (bip m).dist (c, u.2) v = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr ((bip_adj _ _).mpr (by rw [← h2]; exact hc'.symm))
    have h5 := hc.dist_triangle (u := u) (v := (c, u.2)) (w := v)
    have h6 := hc.pos_dist_of_ne h1
    have h7 : (bip m).dist u v ≠ 1 := fun h => (bip_adj _ _).mp (SimpleGraph.dist_eq_one_iff_adj.mp h) h2
    omega
  · exact SimpleGraph.dist_eq_one_iff_adj.mpr ((bip_adj _ _).mpr h2)

theorem good_bip : Good 2 (-1) 1 := by
  intro m hm
  let C : (Fin 2 × Fin m → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x a => ∑ b, x (a, b)
      map_add' := by intro x y; ext; simp [sum_add_distrib]
      map_smul' := by intro c x; ext; simp [mul_sum] }
  refine ⟨Fin 2 × Fin m, inferInstance, bip m, Fin 2, inferInstance, C, bip_connected hm,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro u v; rw [bip_dist hm]; split_ifs <;> omega
  · intro u
    obtain ⟨b, hb⟩ := exists_ne_fin hm u.2
    refine ⟨(u.1, b), ?_⟩
    rw [bip_dist hm, ite_eq_right (fun h => hb (congrArg Prod.snd h))]; simp
  · simp; omega
  · simp [mul_comm]
  · intro x hx u
    have h0 : ∀ a, ∑ b, x (a, b) = 0 := fun a => congrFun hx a
    have : ∀ a b, (if (bip m).dist u (a, b) = 2 then x (a, b) else 0) =
        if u.1 = a then (if u.2 = b then 0 else x (a, b)) else 0 := by
      intro a b
      rw [bip_dist hm]
      by_cases h1 : u.1 = a <;> by_cases h2 : u.2 = b <;> simp [Prod.ext_iff, h1, h2]
    rw [Fintype.sum_prod_type, sum_congr rfl fun a _ => sum_congr rfl fun b _ => this a b]
    have h1 : ∀ a, ∑ b, (if u.1 = a then (if u.2 = b then 0 else x (a, b)) else 0) =
        if u.1 = a then -x (a, u.2) else 0 := by
      intro a
      split_ifs with h
      · rw [sum_ne (fun b => x (a, b)), h0]; ring
      · simp
    rw [sum_congr rfl fun a _ => h1 a, sum_ite_eq]
    simp

/-- Taking the Cartesian product with a complete graph. -/
theorem good_step {d : ℕ} {s : ℝ} {k : ℕ} (h : Good d s k) : Good (d + 1) (-s) (k + 1) := by
  intro m hm
  obtain ⟨V, _, G, K, _, C, hG, hle, hex, hV, hK, hC⟩ := h m hm
  have hT := top_connected hm
  have hd : ∀ u v : V × Fin m, (G □ (⊤ : SimpleGraph (Fin m))).dist u v =
      G.dist u.1 v.1 + if u.2 = v.2 then 0 else 1 := by
    intro u v; rw [dist_boxProd hG hT, SimpleGraph.dist_top]
  let D : (V × Fin m → ℝ) →ₗ[ℝ] ((K × Fin m) ⊕ V → ℝ) :=
    { toFun := fun x => Sum.elim (fun p => C (fun v => x (v, p.2)) p.1) (fun v => ∑ j, x (v, j))
      map_add' := by
        intro x y; ext j
        rcases j with j | j
        · exact congrFun (C.map_add (fun v => x (v, j.2)) (fun v => y (v, j.2))) j.1
        · simp [sum_add_distrib]
      map_smul' := by
        intro c x; ext j
        rcases j with j | j
        · exact congrFun (C.map_smul c (fun v => x (v, j.2))) j.1
        · simp [mul_sum] }
  refine ⟨V × Fin m, inferInstance, G □ ⊤, (K × Fin m) ⊕ V, inferInstance, D, hG.boxProd hT,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro u v; rw [hd]; have := hle u.1 v.1; split_ifs <;> omega
  · intro u
    obtain ⟨v, hv⟩ := hex u.1
    obtain ⟨b, hb⟩ := exists_ne_fin hm u.2
    exact ⟨(v, b), by rw [hd]; simp [hv, hb]⟩
  · rw [Fintype.card_prod, Fintype.card_fin]; nlinarith
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul_right m hK]
  · intro x hx u
    have h1 : ∀ j, C (fun v => x (v, j)) = 0 := fun j => funext fun a => congrFun hx (Sum.inl (a, j))
    have h2 : ∀ v, ∑ j, x (v, j) = 0 := fun v => congrFun hx (Sum.inr v)
    have h3 : ∀ v j, (if (G □ (⊤ : SimpleGraph (Fin m))).dist u (v, j) = d + 1 then x (v, j) else 0) =
        if u.2 = j then 0 else if G.dist u.1 v = d then x (v, j) else 0 := by
      intro v j
      rw [hd]
      have := hle u.1 v
      by_cases h : u.2 = j
      · simp only [h, ite_true, add_zero]
        rw [ite_eq_right (by omega)]
      · simp [h]
    rw [Fintype.sum_prod_type, sum_congr rfl fun v _ => sum_congr rfl fun j _ => h3 v j]
    have h4 : ∀ v, ∑ j, (if u.2 = j then 0 else if G.dist u.1 v = d then x (v, j) else 0) =
        -(if G.dist u.1 v = d then x (v, u.2) else 0) := by
      intro v
      rw [sum_ne (fun j => if G.dist u.1 v = d then x (v, j) else 0)]
      split_ifs
      · rw [h2]; ring
      · simp
    rw [sum_congr rfl fun v _ => h4 v, sum_neg_distrib, hC _ (h1 u.2) u.1]
    ring

theorem good_pow (d : ℕ) : Good (d + 1) ((-1) ^ (d + 1)) (d + 1) := by
  induction d with
  | zero => simpa using good_complete
  | succ d ih => simpa [pow_succ] using good_step ih

theorem good_pow' (d : ℕ) : Good (d + 2) ((-1) ^ (d + 1)) (d + 1) := by
  induction d with
  | zero => simpa using good_bip
  | succ d ih => simpa [pow_succ] using good_step ih

theorem Good.exists_dimEig {d : ℕ} {s : ℝ} {k : ℕ} (h : Good d s k) (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.Connected ∧ N ≤ Fintype.card V ∧
      (1 - ε) * Fintype.card V ≤ dimEig G (d * s) := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (k / ε)
  obtain ⟨V, _, G, K, _, C, hG, hle, hex, hV, hK, hC⟩ := h (max (max 2 N) m₀) (by omega)
  refine ⟨V, inferInstance, G, hG, by omega, ?_⟩
  have h1 := card_le_dimEig_add (G := G) (ξ := d * s) C fun x hx u => by
    have : ∀ v, eccMatrix G u v * x v = d * (if G.dist u v = d then x v else 0) := by
      intro v; rw [eccMatrix_of_const hle hex]; split_ifs <;> simp
    rw [sum_congr rfl fun v _ => this v, ← mul_sum, hC x hx u]; ring
  set m := max (max 2 N) m₀
  have h2 : (k : ℝ) ≤ ε * m := by
    have : (m₀ : ℝ) ≤ m := by exact_mod_cast le_max_right _ _
    calc (k : ℝ) = ε * (k / ε) := by field_simp
      _ ≤ ε * m := by gcongr; exact hm₀.trans this
  have h3 : (m : ℝ) * Fintype.card K ≤ k * Fintype.card V := by exact_mod_cast hK
  have h4 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have h5 : (Fintype.card K : ℝ) ≤ ε * Fintype.card V := by
    refine le_of_mul_le_mul_left ?_ h4
    calc (m : ℝ) * Fintype.card K ≤ k * Fintype.card V := h3
      _ ≤ ε * m * Fintype.card V := by gcongr
      _ = m * (ε * Fintype.card V) := by ring
  have h6 : (Fintype.card V : ℝ) ≤ dimEig G (d * s) + Fintype.card K := by exact_mod_cast h1
  linarith

/-! ### Main statements -/

/-- The matrix of the source, described by its defining properties, is `eccMatrix`. -/
theorem eq_eccMatrix {G : SimpleGraph V} {e : V → ℕ} {E : Matrix V V ℝ}
    (he : ∀ v, (∃ w, G.dist v w = e v) ∧ ∀ w, G.dist v w ≤ e v)
    (hE : ∀ u v, E u v = if G.dist u v = min (e u) (e v) then (G.dist u v : ℝ) else 0) :
    E = eccMatrix G := by
  have h : ∀ v, e v = ecc G v := fun v => le_antisymm
    (by obtain ⟨w, hw⟩ := (he v).1; exact hw ▸ dist_le_ecc G v w) (ecc_le (he v).2)
  funext u v
  rw [hE, h, h]
  rfl

/-- **The counterexample.** In the rook's graph on an `(m+1)` by `(m+1)` board the eigenvalue `2`
has multiplicity at least `m^2`. -/
theorem rook_mult (m : ℕ) (hm : 1 ≤ m) : m ^ 2 ≤ mult (rook (m + 1)) 2 := by
  rw [mult_eq_dimEig]; exact rook_dimEig m hm

/-- **The conjecture is false as written**: Conjecture 1 of arXiv 2409.07198v1, with one bound `N`
for all `i` in the stated range. -/
theorem conjecture_false :
    ¬ ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.Connected →
      N ≤ Fintype.card V → ∀ (ξ : ℝ) (i : ℕ), 1 ≤ i →
        i ≤ Fintype.card V - ⌈((Fintype.card V : ℚ) + 1) / 2⌉₊ →
        mult G ξ = Fintype.card V - i → ξ = -2 ∨ ξ = -1 ∨ ξ = 0 := by
  rintro ⟨N, h⟩
  let m := N + 3
  have hc : Fintype.card (Fin (m + 1) × Fin (m + 1)) = (m + 1) ^ 2 := by
    simp [Fintype.card_prod, sq]
  have h1 := rook_mult m (by omega)
  have h2 : mult (rook (m + 1)) 2 < _ := (mult_eq_dimEig _ _).trans_lt
    (dimEig_lt (rook (m + 1)) (ξ := 2) two_ne_zero)
  have h3 : ⌈((Fintype.card (Fin (m + 1) × Fin (m + 1)) : ℚ) + 1) / 2⌉₊ ≤ mult (rook (m + 1)) 2 := by
    refine Nat.ceil_le.mpr (le_trans ?_ (Nat.cast_le.mpr h1))
    rw [hc]
    have : (3 : ℚ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
    push_cast
    nlinarith
  have := h _ (rook (m + 1)) (rook_connected m) (by rw [hc]; nlinarith [show N ≤ m by omega]) 2
    (Fintype.card (Fin (m + 1) × Fin (m + 1)) - mult (rook (m + 1)) 2) (by omega) (by omega) (by omega)
  norm_num at this

/-- **Every integer other than `0` and `1`** has multiplicity at least `(1 - ε) n` in the
eccentricity matrix of arbitrarily large connected graphs. -/
theorem every_integer (a : ℤ) (h0 : a ≠ 0) (h1 : a ≠ 1) (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V), G.Connected ∧
      N ≤ Fintype.card V ∧ (1 - ε) * Fintype.card V ≤ mult G a := by
  classical
  suffices h : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.Connected ∧
      N ≤ Fintype.card V ∧ (1 - ε) * Fintype.card V ≤ dimEig G a by
    obtain ⟨V, i, G, hG, hN, h⟩ := h
    exact ⟨V, i, Classical.decEq V, G, hG, hN, by rw [mult_eq_dimEig]; exact h⟩
  by_cases ha : a = -1
  · subst ha
    simpa using good_complete.exists_dimEig ε hε N
  have hn := abs_nonneg a
  obtain ⟨d, hd⟩ : ∃ d : ℕ, |a| = d + 2 := ⟨(|a| - 2).toNat, by
    rcases abs_choice a with h | h <;> omega⟩
  have g1 := (good_pow (d + 1)).exists_dimEig ε hε N
  have g2 := (good_pow' d).exists_dimEig ε hε N
  have h3 : a = d + 2 ∨ a = -(d + 2 : ℤ) := by
    rcases abs_choice a with h | h <;> omega
  have e1 : (((d + 1 + 1 : ℕ) : ℝ)) * (-1) ^ (d + 1 + 1) = (d + 2) * (-1) ^ d := by
    push_cast; ring
  have e2 : (((d + 2 : ℕ) : ℝ)) * (-1) ^ (d + 1) = -((d + 2) * (-1) ^ d) := by
    push_cast; ring
  rw [e1] at g1
  rw [e2] at g2
  clear h0 h1 ha hn hd e1 e2
  rcases h3 with h | h <;> rcases neg_one_pow_eq_or ℝ d with h' | h' <;> rw [h'] at g1 g2 <;>
    subst h <;> push_cast
  · simpa using g1
  · simpa using g2
  · simpa using g2
  · simpa using g1

/-- **The bound.** If `ξ ∉ {-2,-1,0}` has multiplicity at least `n - i` in the eccentricity matrix
of a connected graph on `n` vertices, then `n ≤ (i + 1)^4`. -/
theorem order_bound [DecidableEq V] (G : SimpleGraph V) (hG : G.Connected) (ξ : ℝ) (i : ℕ)
    (hξ : ¬ (ξ = -2 ∨ ξ = -1 ∨ ξ = 0)) (hi : Fintype.card V ≤ mult G ξ + i) :
    Fintype.card V ≤ (i + 1) ^ 4 := by
  rw [mult_eq_dimEig] at hi
  exact card_le_of_dimEig G hG ξ i (fun h => hξ (by simp [h])) (fun h => hξ (by simp [h]))
    (fun h => hξ (by simp [h])) hi

/-- **The conjecture is true for each fixed `i`**, as soon as `n > (i + 1)^4`. -/
theorem conjecture_fixed (i : ℕ) :
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.Connected →
      N ≤ Fintype.card V → ∀ ξ : ℝ, mult G ξ = Fintype.card V - i → ξ = -2 ∨ ξ = -1 ∨ ξ = 0 := by
  refine ⟨(i + 1) ^ 4 + 1, fun V _ _ G hG hN ξ h => ?_⟩
  by_contra hξ
  have := order_bound G hG ξ i hξ (by omega)
  omega

end OAMD.Eccentricity
