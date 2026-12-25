import Main

set_option linter.deprecated false

/-!
Independent restatement, from scratch, of the main results.
-/

namespace Audit

/-- `A` is symmetric, entrywise nonnegative, and all rows (hence columns) sum to one. -/
def SymDoublyStochastic {V : Type} [Fintype V] (A : V → V → ℝ) : Prop :=
  (∀ i j, A i j = A j i) ∧ (∀ i j, 0 ≤ A i j) ∧ ∀ i, ∑ j, A i j = 1

/-- `X A = B X` for an invertible `X`; for symmetric matrices this says that `A` and `B` have the same spectrum. -/
def SameSpectrum {V : Type} [Fintype V] [DecidableEq V] (A B : V → V → ℝ) : Prop :=
  ∃ X Y : V → V → ℝ, (∀ i j, ∑ l, X i l * Y l j = if i = j then 1 else 0) ∧
    (∀ i j, ∑ l, Y i l * X l j = if i = j then 1 else 0) ∧
    ∀ i j, B i j = ∑ b, (∑ a, X i a * A a b) * Y b j

/-- Determined by the spectrum among symmetric doubly stochastic matrices. -/
def DeterminedMatrix {V : Type} [Fintype V] [DecidableEq V] (A : V → V → ℝ) : Prop :=
  ∀ B : V → V → ℝ, SymDoublyStochastic B → SameSpectrum A B → ∃ σ : Equiv.Perm V, ∀ i j, B i j = A (σ i) (σ j)

open Classical in
/-- Determined by the spectrum among graphs on the same vertex set. -/
def DeterminedGraph {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ H : SimpleGraph V, SameSpectrum (fun i j => if G.Adj i j then 1 else 0) (fun i j => if H.Adj i j then 1 else 0) →
    ∃ e : Equiv.Perm V, ∀ i j, H.Adj i j ↔ G.Adj (e i) (e j)

lemma sds_iff {V : Type} [Fintype V] (A : Matrix V V ℝ) : DSGraph.SDS A ↔ SymDoublyStochastic A := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun i j => (congrFun (congrFun h1 j) i), h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by ext i j; exact h1 j i, h2, h3⟩

lemma sim_iff {V : Type} [Fintype V] [DecidableEq V] (A B : Matrix V V ℝ) : DSGraph.Similar A B ↔ SameSpectrum A B := by
  constructor
  · rintro ⟨X, Y, h1, h2, h3⟩
    refine ⟨X, Y, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
    · have := congrFun (congrFun h1 i) j
      rwa [Matrix.mul_apply, Matrix.one_apply] at this
    · have := congrFun (congrFun h2 i) j
      rwa [Matrix.mul_apply, Matrix.one_apply] at this
    · rw [h3, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun b _ => by rw [Matrix.mul_apply]
  · rintro ⟨X, Y, h1, h2, h3⟩
    refine ⟨Matrix.of X, Matrix.of Y, ?_, ?_, ?_⟩
    · ext i j; rw [Matrix.mul_apply, Matrix.one_apply]; exact h1 i j
    · ext i j; rw [Matrix.mul_apply, Matrix.one_apply]; exact h2 i j
    · ext i j; rw [h3, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.mul_apply]
      first | done | rfl

/-- A vertex of the polytope: a symmetric doubly stochastic matrix that is not the midpoint of two different ones. -/
def Vertex {V : Type} [Fintype V] (P : V → V → ℝ) : Prop :=
  SymDoublyStochastic P ∧ ∀ Q R : V → V → ℝ, SymDoublyStochastic Q → SymDoublyStochastic R →
    (∀ i j, P i j = (Q i j + R i j) / 2) → Q = R

lemma vertex_iff {V : Type} [Fintype V] (P : Matrix V V ℝ) : Vertex P → DSGraph.IsVertex P := by
  rintro ⟨h1, h2⟩
  exact ⟨(sds_iff _).2 h1, fun Q R hQ hR h => h2 Q R ((sds_iff _).1 hQ) ((sds_iff _).1 hR) h⟩

lemma det_iff {V : Type} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) : DSGraph.MatrixDS A ↔ DeterminedMatrix A := by
  constructor
  · intro h B hB hs
    obtain ⟨σ, hσ⟩ := h B ((sds_iff _).2 hB) ((sim_iff _ _).2 hs)
    exact ⟨σ, fun i j => congrFun (congrFun hσ i) j⟩
  · intro h B hB hs
    obtain ⟨σ, hσ⟩ := h B ((sds_iff _).1 hB) ((sim_iff _ _).1 hs)
    exact ⟨σ, by ext i j; exact hσ i j⟩

lemma adj_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    DSGraph.adj G i j = @ite ℝ (G.Adj i j) (Classical.propDecidable _) 1 0 := by
  by_cases h : G.Adj i j <;> simp [DSGraph.adj, h]

/-- Question (1) has a negative answer: for `m ≥ 3`, `r ≥ 2` there is a connected `r(m-1)`-regular graph on `mr` vertices that is
determined by its spectrum although `A(G)/(r(m-1))` is not determined by its spectrum. -/
theorem question_one (m r : ℕ) (hm : 3 ≤ m) (hr : 2 ≤ r) :
    ∃ (G : SimpleGraph (Fin m × Fin r)) (_ : DecidableRel G.Adj), G.Connected ∧
      (∀ p, (Finset.univ.filter fun q => G.Adj p q).card = r * (m - 1)) ∧ DeterminedGraph G ∧
      ¬ DeterminedMatrix (fun p q => if G.Adj p q then 1 / ((r : ℝ) * (m - 1)) else 0) := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := DSGraph.question_one_negative (m := m) (r := r) hm hr
  refine ⟨DSGraph.K m r, inferInstance, h2, h1, ?_, ?_⟩
  · intro H hH
    obtain ⟨X, Y, a, b, c⟩ := hH
    have h5 : DSGraph.Similar (DSGraph.adj (DSGraph.K m r)) (DSGraph.adj H) := by
      refine (sim_iff _ _).2 ⟨X, Y, fun i j => (a i j).trans (by by_cases h : i = j <;> simp [h]),
        fun i j => (b i j).trans (by by_cases h : i = j <;> simp [h]), fun i j => ?_⟩
      simp only [adj_eq]
      exact c i j
    obtain ⟨e⟩ := h3 H h5
    exact ⟨e.toEquiv, fun i j => e.map_rel_iff.symm⟩
  · intro h
    apply h4
    have h6 : ((1 / ((r : ℝ) * (m - 1))) • DSGraph.adj (DSGraph.K m r) : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ) =
        fun p q => if (DSGraph.K m r).Adj p q then 1 / ((r : ℝ) * (m - 1)) else 0 := by
      ext p q
      change 1 / ((r : ℝ) * (m - 1)) * DSGraph.adj (DSGraph.K m r) p q = _
      by_cases h7 : (DSGraph.K m r).Adj p q <;> simp [DSGraph.adj, h7]
    rw [h6]
    exact (det_iff _).2 h

/-- No set of places is cut off from the rest. For symmetric matrices this is irreducibility. -/
def Connected {V : Type} [Fintype V] (A : V → V → ℝ) : Prop :=
  ∀ S : Set V, (∃ i, i ∈ S) → (∃ j, j ∉ S) → ∃ i j, i ∈ S ∧ j ∉ S ∧ A i j ≠ 0

/-- The conjecture claims that a matrix `A` which is determined by its spectrum and has positive trace is a point `u X + (1 - u) Y` with
`0 ≤ u ≤ 1`, where `X, Y` are `I, C_n` or `I, P` or `C_n, P` and `P` is a vertex.  Here `A` is irreducible and violates this. -/
def Counterexample {V : Type} [Fintype V] [DecidableEq V] (A : V → V → ℝ) : Prop :=
  SymDoublyStochastic A ∧ 0 < ∑ i, A i i ∧ Connected A ∧ DeterminedMatrix A ∧
  ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
    (¬ ∀ i j, A i j = u * (if i = j then 1 else 0) + (1 - u) * (if i = j then 0 else 1 / ((Fintype.card V : ℝ) - 1))) ∧
    ∀ P : V → V → ℝ, Vertex P →
      (¬ ∀ i j, A i j = u * (if i = j then 1 else 0) + (1 - u) * P i j) ∧
      ¬ ∀ i j, A i j = u * (if i = j then 0 else 1 / ((Fintype.card V : ℝ) - 1)) + (1 - u) * P i j

lemma counter {V : Type} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (h : DSGraph.IrreducibleCounterexample A) : Counterexample A := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨(sds_iff _).1 h1, h2, ?_, (det_iff _).1 h4, ?_⟩
  · classical
    rintro S ⟨i, hi⟩ ⟨j, hj⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := h3 (Finset.univ.filter fun x => x ∈ S) ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩
    exact ⟨x, y, by simpa using hx, by simpa using hy, hxy⟩
  · intro u hu0 hu1
    refine ⟨fun h => h5 ⟨u, hu0, hu1, Or.inl ?_⟩, fun P hP => ⟨fun h => h5 ⟨u, hu0, hu1, Or.inr ⟨P, vertex_iff P hP, Or.inl ?_⟩⟩,
      fun h => h5 ⟨u, hu0, hu1, Or.inr ⟨P, vertex_iff P hP, Or.inr ?_⟩⟩⟩⟩
    · ext i j
      rw [h i j]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, DSGraph.Cn]
    · ext i j
      rw [h i j]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]; rfl
    · ext i j
      rw [h i j]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, DSGraph.Cn]; rfl

/-- Theorem 1: in every order `n ≥ 4` there is an irreducible counterexample. -/
theorem every_order (n : ℕ) (hn : 4 ≤ n) : ∃ A : Fin n → Fin n → ℝ, Counterexample A := by
  obtain ⟨A, hA⟩ := DSGraph.every_order n hn
  exact ⟨A, counter A hA⟩

/-- Theorem 1(a), odd order `n = 2s + 1 ≥ 5`, `0 < t ≤ 1/n`.  The places are `none` and the pairs `(b, k)`, where the bit `b` names one of the
two sets of size `s`. -/
noncomputable def Odd (s : ℕ) (t : ℝ) : Option (Bool × Fin s) → Option (Bool × Fin s) → ℝ
  | none, none => t
  | none, some _ => (1 - t) / (2 * s)
  | some _, none => (1 - t) / (2 * s)
  | some p, some q => if p = q then 0 else if p.1 = q.1 then (1 - (2 * s + 1) * t) / (2 * s) else (1 + (2 * s - 1) * t) / (2 * s)

theorem odd_order (s : ℕ) (hs : 2 ≤ s) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1 / (2 * s + 1)) :
    Counterexample (Odd s t) ∧ ∑ i, Odd s t i i = t := by
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have ht2 : (2 * s + 1) * t ≤ 1 := by
    have := mul_le_mul_of_nonneg_left ht1 (by linarith : (0 : ℝ) ≤ 2 * s + 1)
    rwa [mul_one_div_cancel (by linarith : (2 * (s : ℝ) + 1) ≠ 0)] at this
  let z : Fin s := ⟨0, by omega⟩
  let z' : Fin s := ⟨1, by omega⟩
  have hz : z ≠ z' := by simp [z, z']
  have hE : Odd s t = DSGraph.Fam ((1 - t) / (2 * s)) (((2 * s + 1) * t - 1) / (2 * s)) (-t) (DSGraph.wodd s) := by
    have h0 : (2 * (s : ℝ)) ≠ 0 := by linarith
    funext p q
    rcases p with _ | ⟨b, k⟩ <;> rcases q with _ | ⟨b', k'⟩
    · simp only [Odd, DSGraph.Fam, DSGraph.wodd, if_true]; field_simp; ring
    · simp [Odd, DSGraph.Fam, DSGraph.wodd]
    · simp [Odd, DSGraph.Fam, DSGraph.wodd]
    · by_cases hk : k = k'
      · subst hk
        cases b <;> cases b' <;> simp [Odd, DSGraph.Fam, DSGraph.wodd] <;> field_simp <;> ring
      · cases b <;> cases b' <;> simp [Odd, DSGraph.Fam, DSGraph.wodd, hk] <;> field_simp <;> ring
  have := DSGraph.odd_family s (by omega) (by simp) t ht ht2 (DSGraph.wodd s)
    (by rintro (_ | ⟨b, k⟩)
        · left; rfl
        · cases b
          · right; right; rfl
          · right; left; rfl)
    (by rw [Fintype.sum_option, Fintype.sum_prod_type]; simp [DSGraph.wodd])
    (by rw [Fintype.sum_option, Fintype.sum_prod_type]; simp [DSGraph.wodd]; ring)
    none (some (true, z)) (some (true, z')) (some (false, z)) (some (false, z')) rfl (by simpa using hz) (by simpa using hz) rfl rfl rfl rfl
  rw [hE]
  exact ⟨counter _ this.1, this.2⟩

/-- The vector for even order: `ρ, 1, …, 1, -ρ, -1, …, -1`. -/
noncomputable def vec (s : ℕ) (ρ : ℝ) (p : Bool × Fin s) : ℝ := (if p.1 then 1 else -1) * (if p.2.val = 0 then ρ else 1)

/-- Theorem 1(b), even order `n = 2s ≥ 4`, `ρ > n - 2`. -/
theorem even_order (s : ℕ) (hs : 2 ≤ s) (ρ : ℝ) (hρ : 2 * s - 2 < ρ) :
    Counterexample (fun p q : Bool × Fin s =>
      1 / (ρ + 2 * s - 1) * (1 + (if p = q then ρ - 1 else 0) - vec s ρ p * vec s ρ q / ρ)) := by
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  let z : Fin s := ⟨0, by omega⟩
  let z' : Fin s := ⟨1, by omega⟩
  have hz : z ≠ z' := by simp [z, z']
  have hc : (Fintype.card (Bool × Fin s) : ℝ) = 2 * s := by simp
  have hb : ∀ k : Fin s, (1 : ℝ) ≤ (if k.val = 0 then ρ else 1) ∧ (if k.val = 0 then ρ else 1) ≤ ρ := by
    intro k; split_ifs <;> constructor <;> linarith
  have sq : ∀ k : Fin s, (if k.val = 0 then ρ else 1) * (if k.val = 0 then ρ else 1) = 1 + (ρ * ρ - 1) * (if k = z then 1 else 0) := by
    intro k
    by_cases hk : k = z
    · have : k.val = 0 := by rw [hk]
      rw [if_pos this, if_pos hk]; ring
    · have : k.val ≠ 0 := fun h => hk (Fin.ext h)
      rw [if_neg this, if_neg hk]; ring
  have := DSGraph.even_family (V := Bool × Fin s) ρ (by simp; omega) (by rw [hc]; linarith) (vec s ρ)
    (by rintro ⟨b, k⟩; have := hb k; cases b <;> simp only [vec] <;> simp only [if_true, Bool.false_eq_true, if_false] <;> nlinarith)
    (by rintro ⟨b, k⟩ ⟨b', k'⟩ hne
        have h3 := hb k
        have h4 := hb k'
        have h5 : b = b' → (if k.val = 0 then ρ else 1) * (if k'.val = 0 then ρ else 1) ≤ ρ := by
          intro hbb
          have hkk : k ≠ k' := by rintro rfl; exact hne (by rw [hbb])
          by_cases h6 : k.val = 0
          · have h7 : k'.val ≠ 0 := fun h => hkk (Fin.ext (h6.trans h.symm))
            rw [if_pos h6, if_neg h7]; linarith
          · rw [if_neg h6, one_mul]; exact h4.2
        cases b <;> cases b' <;> simp only [vec, if_true, Bool.false_eq_true, if_false]
        · have := h5 rfl; linarith
        · nlinarith
        · nlinarith
        · have := h5 rfl; linarith)
    (by rw [Fintype.sum_prod_type, Fintype.sum_bool]
        simp only [vec, if_true, Bool.false_eq_true, if_false, one_mul, neg_one_mul, Finset.sum_neg_distrib, add_neg_cancel])
    (by have h7 : ∀ p : Bool × Fin s, vec s ρ p * vec s ρ p = 1 + (ρ * ρ - 1) * (if p.2 = z then 1 else 0) := by
          rintro ⟨b, k⟩
          rw [← sq k]
          cases b <;> simp only [vec, if_true, Bool.false_eq_true, if_false] <;> ring
        simp only [h7]
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, if_true, hc]
        simp
        ring)
    (by rintro ⟨b, k⟩; have := hb k
        cases b <;> simp only [vec, if_true, Bool.false_eq_true, if_false] <;> intro h <;> linarith)
    (true, z) (true, z') (false, z) (false, z') (by simpa using hz) (by simpa using hz) (by simp [vec, z]) (by simp [vec, z'])
    (by simp [vec, z]; linarith) (by simp [vec, z'])
  have hF : (fun p q : Bool × Fin s => 1 / (ρ + 2 * s - 1) * (1 + (if p = q then ρ - 1 else 0) - vec s ρ p * vec s ρ q / ρ)) =
      DSGraph.Fam (1 / (ρ + Fintype.card (Bool × Fin s) - 1)) ((ρ - 1) / (ρ + Fintype.card (Bool × Fin s) - 1))
        (-(1 / (ρ * (ρ + Fintype.card (Bool × Fin s) - 1)))) (vec s ρ) := by
    funext p q
    rw [DSGraph.Fam, hc]
    have h1 : ρ + 2 * s - 1 ≠ 0 := by linarith
    have h2 : ρ ≠ 0 := by linarith
    split_ifs <;> field_simp <;> ring
  rw [hF]
  exact counter _ this

/-- The two examples printed in the paper. -/
theorem order_four : Counterexample ((1 / 9 : ℝ) • !![0, 6, 0, 3; 6, 0, 3, 0; 0, 3, 4, 2; 3, 0, 2, 4] : Matrix (Fin 4) (Fin 4) ℝ) :=
  counter _ DSGraph.A4_counterexample

theorem order_five :
    Counterexample ((1 / 9 : ℝ) • !![1, 2, 2, 2, 2; 2, 0, 1, 3, 3; 2, 1, 0, 3, 3; 2, 3, 3, 0, 1; 2, 3, 3, 1, 0] : Matrix (Fin 5) (Fin 5) ℝ) :=
  counter _ DSGraph.A5_counterexample

end Audit

#print axioms Audit.question_one
#print axioms Audit.every_order
#print axioms Audit.odd_order
#print axioms Audit.even_order
#print axioms Audit.order_four
#print axioms Audit.order_five
