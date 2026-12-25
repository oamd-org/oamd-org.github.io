import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A triangle-density bound that fails for graphs without induced four-cycles

For a finite field `K` with `2 ≠ 0` and `q` elements we build a graph on `3 q⁵` vertices with
no induced four-cycle, clique number three, `3 q⁷` edges and `q⁸` triangles. For `q ≥ 9` it
violates inequality (6) of Fløystad and Holmsen, arXiv:2608.19686v1.
-/

namespace OAMD.TriangleDensity

/-! ### The graph -/


/-- the data `(a, b, c, h, k)` of a vertex -/
@[ext] structure Pt (K : Type) where
  a : K
  b : K
  c : K
  h : K
  k : K

variable {K : Type} [Field K]

/-- weights `1, 1, -2`: nonzero for odd characteristic, with sum zero -/
def lam (i : Fin 3) : K := if i = 2 then -2 else 1

/-- the relation between a point of type `i` and a point of type `i+1` -/
def R (i : Fin 3) (u v : Pt K) : Prop :=
  v.b = u.a * v.a - u.c ∧
  v.h = u.h + lam i * u.a * v.c + lam (i + 1) * v.a * u.b ∧
  v.k = u.k + u.b * (v.c + u.a * v.a - v.a ^ 2) + u.c * v.c - u.a ^ 2 * v.c

lemma lam_ne (h2 : (2 : K) ≠ 0) (i : Fin 3) : (lam i : K) ≠ 0 := by
  unfold lam; split_ifs
  · exact neg_ne_zero.mpr h2
  · exact one_ne_zero

lemma lam_sum (i : Fin 3) : (lam i : K) + lam (i + 1) + lam (i + 1 + 1) = 0 := by
  fin_cases i <;> simp [lam] <;> ring

/-- two points of one type have at most one common neighbour of the next type -/
lemma no_square (h2 : (2 : K) ≠ 0) {i : Fin 3} {u u' v v' : Pt K}
    (h1 : R i u v) (h3 : R i u v') (h4 : R i u' v) (h5 : R i u' v') : u = u' ∨ v = v' := by
  obtain ⟨b1, H1, k1⟩ := h1
  obtain ⟨b2, H2, k2⟩ := h3
  obtain ⟨b3, H3, k3⟩ := h4
  obtain ⟨b4, H4, k4⟩ := h5
  have l0 := lam_ne h2 i
  have l1 := lam_ne h2 (i + 1)
  have e1 : (u.a - u'.a) * (v.a - v'.a) = 0 := by linear_combination -b1 + b2 + b3 - b4
  have e2 : lam i * ((u.a - u'.a) * (v.c - v'.c)) + lam (i+1) * ((v.a - v'.a) * (u.b - u'.b)) = 0 := by
    linear_combination -H1 + H2 + H3 - H4
  rcases mul_eq_zero.mp e1 with ha | hA
  · have ha' : u.a = u'.a := sub_eq_zero.mp ha
    have hc : u.c = u'.c := by linear_combination b1 - b3 + v.a * ha'
    rw [ha, zero_mul, mul_zero, zero_add] at e2
    rcases mul_eq_zero.mp ((mul_eq_zero.mp e2).resolve_left l1) with hA | hb
    · have hA' : v.a = v'.a := sub_eq_zero.mp hA
      have e3 : (u.b - u'.b) * (v.c - v'.c) = 0 := by
        rw [← ha', ← hc] at k3 k4
        rw [← hA'] at k2 k4
        linear_combination -k1 + k2 + k3 - k4
      rcases mul_eq_zero.mp e3 with hb | hC
      · left
        have hb' : u.b = u'.b := sub_eq_zero.mp hb
        rw [← ha', ← hb'] at H3
        rw [← ha', ← hb', ← hc] at k3
        exact Pt.ext ha' hb' hc (by linear_combination H3 - H1) (by linear_combination k3 - k1)
      · right
        have hC' : v.c = v'.c := sub_eq_zero.mp hC
        rw [← hA'] at b2
        rw [← hA', ← hC'] at H2 k2
        exact Pt.ext hA' (b1.trans b2.symm) hC' (H1.trans H2.symm) (k1.trans k2.symm)
    · left
      have hb' : u.b = u'.b := sub_eq_zero.mp hb
      rw [← ha', ← hb'] at H3
      rw [← ha', ← hb', ← hc] at k3
      exact Pt.ext ha' hb' hc (by linear_combination H3 - H1) (by linear_combination k3 - k1)
  · have hA' : v.a = v'.a := sub_eq_zero.mp hA
    rw [hA, zero_mul, mul_zero, add_zero] at e2
    rcases mul_eq_zero.mp ((mul_eq_zero.mp e2).resolve_left l0) with ha | hC
    · have ha' : u.a = u'.a := sub_eq_zero.mp ha
      have hc : u.c = u'.c := by linear_combination b1 - b3 + v.a * ha'
      have e3 : (u.b - u'.b) * (v.c - v'.c) = 0 := by
        rw [← ha', ← hc] at k3 k4
        rw [← hA'] at k2 k4
        linear_combination -k1 + k2 + k3 - k4
      rcases mul_eq_zero.mp e3 with hb | hC
      · left
        have hb' : u.b = u'.b := sub_eq_zero.mp hb
        rw [← ha', ← hb'] at H3
        rw [← ha', ← hb', ← hc] at k3
        exact Pt.ext ha' hb' hc (by linear_combination H3 - H1) (by linear_combination k3 - k1)
      · right
        have hC' : v.c = v'.c := sub_eq_zero.mp hC
        rw [← hA'] at b2
        rw [← hA', ← hC'] at H2 k2
        exact Pt.ext hA' (b1.trans b2.symm) hC' (H1.trans H2.symm) (k1.trans k2.symm)
    · right
      have hC' : v.c = v'.c := sub_eq_zero.mp hC
      rw [← hA'] at b2
      rw [← hA', ← hC'] at H2 k2
      exact Pt.ext hA' (b1.trans b2.symm) hC' (H1.trans H2.symm) (k1.trans k2.symm)

/-- if two points `u ≠ u'` of type `i` have a common neighbour `v` of type `i+1` and a common
neighbour `w` of type `i+2`, then `v` and `w` are related -/
lemma link (h2 : (2 : K) ≠ 0) {i : Fin 3} {u u' v w : Pt K} (hne : u ≠ u')
    (h1 : R i u v) (h3 : R i u' v) (h4 : R (i+1+1) w u) (h5 : R (i+1+1) w u') : R (i+1) v w := by
  have hi : i + 1 + 1 + 1 = i := by fin_cases i <;> rfl
  obtain ⟨b1, H1, k1⟩ := h1
  obtain ⟨b2, H2, k2⟩ := h3
  obtain ⟨b3, H3, k3⟩ := h4
  obtain ⟨b4, H4, k4⟩ := h5
  rw [hi] at H3 H4
  have hs := lam_sum (K := K) i
  have hc : u.c - u'.c = v.a * (u.a - u'.a) := by linear_combination b1 - b2
  have hb : u.b - u'.b = w.a * (u.a - u'.a) := by linear_combination b3 - b4
  have ha : u.a - u'.a ≠ 0 := by
    intro ha
    have ha' : u.a = u'.a := sub_eq_zero.mp ha
    rw [ha, mul_zero] at hc hb
    have hc' : u.c = u'.c := sub_eq_zero.mp hc
    have hb' : u.b = u'.b := sub_eq_zero.mp hb
    rw [← ha', ← hb'] at H2
    rw [← ha', ← hb', ← hc'] at k2
    exact hne (Pt.ext ha' hb' hc' (by linear_combination H2 - H1) (by linear_combination k2 - k1))
  have hB : w.b = v.a * w.a - v.c := by
    have : lam i * ((u.a - u'.a) * (v.c + w.b - v.a * w.a)) = 0 := by
      linear_combination -H1 + H2 - H3 + H4 - lam (i+1) * v.a * hb - lam (i+1+1) * w.a * hc
        - v.a * w.a * (u.a - u'.a) * hs
    have := (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (lam_ne h2 i))).resolve_left ha
    linear_combination this
  refine ⟨hB, ?_, ?_⟩
  · linear_combination -H1 - H3 - lam (i+1) * v.a * b3 - lam (i+1+1) * w.a * b1 - lam i * u.a * hB
      - u.a * v.a * w.a * hs
  · have hwc : w.c = w.a * u.a - u.b := by linear_combination b3
    rw [hB, hwc] at k3
    rw [b1, hwc]
    linear_combination -k1 - k3

abbrev Vtx (K : Type) := Fin 3 × Pt K

/-- the tripartite graph -/
def Gr (K : Type) [Field K] : SimpleGraph (Vtx K) where
  Adj x y := (y.1 = x.1 + 1 ∧ R x.1 x.2 y.2) ∨ (x.1 = y.1 + 1 ∧ R y.1 y.2 x.2)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by
    have : x.1 ≠ x.1 + 1 := by generalize x.1 = i; revert i; decide
    rcases h with h | h <;> exact this h.1⟩

lemma adj_iff {x y : Vtx K} : (Gr K).Adj x y ↔
    (y.1 = x.1 + 1 ∧ R x.1 x.2 y.2) ∨ (x.1 = y.1 + 1 ∧ R y.1 y.2 x.2) := Iff.rfl

lemma fst_ne {x y : Vtx K} (h : (Gr K).Adj x y) : x.1 ≠ y.1 := by
  have key : ∀ i : Fin 3, i ≠ i + 1 := by decide
  rcases h with h | h
  · rw [h.1]; exact key _
  · rw [h.1]; exact (key _).symm

/-- common neighbours of two distinct vertices in one part are pairwise adjacent -/
lemma common (h2 : (2 : K) ≠ 0) {x x' y y' : Vtx K} (ht : x.1 = x'.1) (hx : x ≠ x') (hy : y ≠ y')
    (h1 : (Gr K).Adj x y) (h3 : (Gr K).Adj x y') (h4 : (Gr K).Adj x' y) (h5 : (Gr K).Adj x' y') :
    (Gr K).Adj y y' := by
  obtain ⟨i, u⟩ := x
  obtain ⟨i', u'⟩ := x'
  obtain ⟨j, v⟩ := y
  obtain ⟨j', v'⟩ := y'
  simp only at ht
  subst ht
  have hu : u ≠ u' := fun h => hx (by rw [h])
  have k0 : ∀ i : Fin 3, i + 1 ≠ i + 1 + 1 := by decide
  have k1 : ∀ i : Fin 3, i ≠ i + 1 + 1 := by decide
  have k2 : ∀ i j : Fin 3, i = j + 1 → j = i + 1 + 1 := by decide
  rw [adj_iff] at h1 h3 h4 h5 ⊢
  simp only at h1 h3 h4 h5 ⊢
  rcases h1 with ⟨e1, r1⟩ | ⟨e1, r1⟩ <;> rcases h3 with ⟨e3, r3⟩ | ⟨e3, r3⟩
  · subst e1; subst e3
    have r4 : R i u' v := h4.elim (·.2) (fun h => absurd h.1 (k1 i))
    have r5 : R i u' v' := h5.elim (·.2) (fun h => absurd h.1 (k1 i))
    rcases no_square h2 r1 r3 r4 r5 with h | h
    · exact absurd h hu
    · exact absurd (by rw [h]) hy
  · subst e1
    obtain rfl := k2 _ _ e3
    have r4 : R i u' v := h4.elim (·.2) (fun h => absurd h.1 (k1 i))
    have r5 : R (i+1+1) v' u' := h5.elim (fun h => absurd h.1.symm (k0 i)) (·.2)
    exact Or.inl ⟨rfl, link h2 hu r1 r4 r3 r5⟩
  · subst e3
    obtain rfl := k2 _ _ e1
    have r4 : R i u' v' := h5.elim (·.2) (fun h => absurd h.1 (k1 i))
    have r5 : R (i+1+1) v u' := h4.elim (fun h => absurd h.1.symm (k0 i)) (·.2)
    exact Or.inr ⟨rfl, link h2 hu r3 r4 r1 r5⟩
  · obtain rfl := k2 _ _ e1
    obtain rfl := k2 _ _ e3
    have r4 : R (i+1+1) v u' := h4.elim (fun h => absurd h.1.symm (k0 i)) (·.2)
    have r5 : R (i+1+1) v' u' := h5.elim (fun h => absurd h.1.symm (k0 i)) (·.2)
    rcases no_square h2 r1 r4 r3 r5 with h | h
    · exact absurd (by rw [h]) hy
    · exact absurd h hu

/-- no induced 4-cycle, stated with vertices -/
lemma no_c4 (h2 : (2 : K) ≠ 0) {a b c d : Vtx K} (hac : a ≠ c) (hbd : b ≠ d)
    (h1 : (Gr K).Adj a b) (h3 : (Gr K).Adj b c) (h4 : (Gr K).Adj c d) (h5 : (Gr K).Adj d a) :
    (Gr K).Adj a c ∨ (Gr K).Adj b d := by
  have key : ∀ i j k l : Fin 3, i ≠ j → j ≠ k → k ≠ l → l ≠ i → i = k ∨ j = l := by decide
  rcases key _ _ _ _ (fst_ne h1) (fst_ne h3) (fst_ne h4) (fst_ne h5) with h | h
  · exact Or.inr (common h2 h hac hbd h1 h5.symm h3.symm h4)
  · exact Or.inl (common h2 h hbd hac h1.symm h3 h5 h4.symm)

lemma c4_free (h2 : (2 : K) ≠ 0) : IsEmpty (SimpleGraph.cycleGraph 4 ↪g Gr K) := by
  refine ⟨fun f => ?_⟩
  have e : ∀ i j : Fin 4, (Gr K).Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph 4).Adj i j :=
    fun i j => f.map_rel_iff
  have n : ∀ i j : Fin 4, i ≠ j → f i ≠ f j := fun i j h h' => h (f.injective h')
  have := no_c4 h2 (n 0 2 (by decide)) (n 1 3 (by decide))
    ((e 0 1).2 (by decide)) ((e 1 2).2 (by decide)) ((e 2 3).2 (by decide)) ((e 3 0).2 (by decide))
  rw [e, e] at this
  revert this
  decide

/-! ### Counting -/

/-- the out-neighbour of `u` with prescribed first and third coordinate -/
def nxt (i : Fin 3) (u : Pt K) (A C : K) : Pt K where
  a := A
  b := u.a * A - u.c
  c := C
  h := u.h + lam i * u.a * C + lam (i + 1) * A * u.b
  k := u.k + u.b * (C + u.a * A - A ^ 2) + u.c * C - u.a ^ 2 * C

lemma R_nxt (i : Fin 3) (u : Pt K) (A C : K) : R i u (nxt i u A C) := ⟨rfl, rfl, rfl⟩

lemma eq_nxt {i : Fin 3} {u v : Pt K} (h : R i u v) : v = nxt i u v.a v.c :=
  Pt.ext rfl h.1 rfl h.2.1 h.2.2

/-- the cocycle identity: triangles close up -/
lemma close {i : Fin 3} {u v w : Pt K} (h1 : R i u v) (h3 : R (i+1) v w)
    (hc : w.c = u.a * w.a - u.b) : R (i+1+1) w u := by
  have hi : i + 1 + 1 + 1 = i := by fin_cases i <;> rfl
  obtain ⟨b1, H1, k1⟩ := h1
  obtain ⟨b2, H2, k2⟩ := h3
  have hs := lam_sum (K := K) i
  refine ⟨by linear_combination hc, ?_, ?_⟩
  · rw [hi]
    linear_combination -H1 - H2 - lam (i+1+1) * w.a * b1 - lam i * u.a * b2 - lam (i+1) * v.a * hc
      - u.a * v.a * w.a * hs
  · rw [b1, hc] at k2
    rw [b2, hc]
    linear_combination -k1 - k2

def ptEquiv (K : Type) : Pt K ≃ K × K × K × K × K where
  toFun u := (u.a, u.b, u.c, u.h, u.k)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance [Fintype K] : Fintype (Pt K) := Fintype.ofEquiv _ (ptEquiv K).symm

omit [Field K] in
lemma card_pt : Nat.card (Pt K) = Nat.card K ^ 5 := by
  rw [Nat.card_congr (ptEquiv K)]
  simp only [Nat.card_prod]
  ring

def edgeMap (t : Fin 3 × Pt K × K × K) : Sym2 (Vtx K) :=
  s((t.1, t.2.1), (t.1 + 1, nxt t.1 t.2.1 t.2.2.1 t.2.2.2))

lemma edgeMap_inj : Function.Injective (edgeMap (K := K)) := by
  rintro ⟨i, u, A, C⟩ ⟨i', u', A', C'⟩ h
  have key : ∀ i j : Fin 3, i = j + 1 → i + 1 = j → False := by decide
  simp only [edgeMap, Sym2.eq_iff, Prod.mk.injEq] at h
  rcases h with ⟨⟨h1, h2⟩, _, h4⟩ | ⟨⟨h1, _⟩, h3, _⟩
  · have hA : A = A' := congrArg Pt.a h4
    have hC : C = C' := congrArg Pt.c h4
    rw [h1, h2, hA, hC]
  · exact (key _ _ h1 h3).elim

lemma edgeMap_range : (Gr K).edgeSet = Set.range (edgeMap (K := K)) := by
  ext e
  constructor
  · induction e using Sym2.ind with
    | _ x y =>
      intro h
      rw [SimpleGraph.mem_edgeSet, adj_iff] at h
      obtain ⟨i, u⟩ := x
      obtain ⟨j, v⟩ := y
      rcases h with ⟨h1, h⟩ | ⟨h1, h⟩ <;> simp only at h1 h <;> subst h1
      · exact ⟨(i, u, v.a, v.c), by simp only [edgeMap]; rw [← eq_nxt h]⟩
      · exact ⟨(j, v, u.a, u.c), by simp only [edgeMap]; rw [← eq_nxt h, Sym2.eq_swap]⟩
  · rintro ⟨⟨i, u, A, C⟩, rfl⟩
    exact Or.inl ⟨rfl, R_nxt _ _ _ _⟩

lemma card_edges : (Gr K).edgeSet.ncard = 3 * Nat.card K ^ 7 := by
  rw [edgeMap_range, ← Set.image_univ, Set.ncard_image_of_injective _ edgeMap_inj, Set.ncard_univ]
  simp only [Nat.card_prod, card_pt, Nat.card_eq_fintype_card, Fintype.card_fin]
  ring

/-- third vertex of the triangle on `u`, `nxt 0 u A C` with first coordinate `s` -/
def third (u : Pt K) (A C s : K) : Pt K := nxt 1 (nxt 0 u A C) s (u.a * s - u.b)

lemma third_close (u : Pt K) (A C s : K) : R 2 (third u A C s) u :=
  close (i := 0) (R_nxt 0 u A C) (R_nxt 1 _ s _) rfl

open Classical in
noncomputable def triMap (t : Pt K × K × K × K) : Finset (Vtx K) :=
  {(0, t.1), (1, nxt 0 t.1 t.2.1 t.2.2.1), (2, third t.1 t.2.1 t.2.2.1 t.2.2.2)}

lemma triMap_inj : Function.Injective (triMap (K := K)) := by
  classical
  rintro ⟨u, A, C, s⟩ ⟨u', A', C', s'⟩ h
  have m0 : ((0 : Fin 3), u) ∈ triMap (u', A', C', s') := by rw [← h]; simp [triMap]
  have m1 : ((1 : Fin 3), nxt 0 u A C) ∈ triMap (u', A', C', s') := by rw [← h]; simp [triMap]
  have m2 : ((2 : Fin 3), third u A C s) ∈ triMap (u', A', C', s') := by rw [← h]; simp [triMap]
  simp only [triMap, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at m0 m1 m2
  have h0 : u = u' := by
    rcases m0 with h | h | h
    · exact h.2
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
  have h1 : nxt 0 u A C = nxt 0 u' A' C' := by
    rcases m1 with h | h | h
    · exact absurd h.1 (by decide)
    · exact h.2
    · exact absurd h.1 (by decide)
  have h2 : third u A C s = third u' A' C' s' := by
    rcases m2 with h | h | h
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact h.2
  have hA : A = A' := congrArg Pt.a h1
  have hC : C = C' := congrArg Pt.c h1
  have hs : s = s' := congrArg Pt.a h2
  rw [h0, hA, hC, hs]

lemma triMap_clique (t : Pt K × K × K × K) : (Gr K).IsNClique 3 (triMap t) := by
  classical
  obtain ⟨u, A, C, s⟩ := t
  rw [SimpleGraph.is3Clique_iff]
  exact ⟨_, _, _, Or.inl ⟨rfl, R_nxt 0 u A C⟩, Or.inr ⟨rfl, third_close u A C s⟩,
    Or.inl ⟨rfl, R_nxt 1 _ s _⟩, rfl⟩

lemma clique_injOn {s : Finset (Vtx K)} (hs : (Gr K).IsClique s) :
    Set.InjOn Prod.fst (s : Set (Vtx K)) := by
  intro x hx y hy h
  by_contra hne
  exact fst_ne (hs hx hy hne) h

lemma clique_card_le {s : Finset (Vtx K)} (hs : (Gr K).IsClique s) : s.card ≤ 3 := by
  have := Finset.card_le_card_of_injOn (t := Finset.univ) Prod.fst (fun _ _ => Finset.mem_univ _)
    (clique_injOn hs)
  simpa using this

lemma triMap_range : (Gr K).cliqueSet 3 = Set.range (triMap (K := K)) := by
  classical
  ext s
  constructor
  · intro h
    have h : (Gr K).IsNClique 3 s := h
    have hinj := clique_injOn h.isClique
    have himg : s.image Prod.fst = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injOn hinj, h.card_eq]; rfl
    have get : ∀ i : Fin 3, ∃ u : Pt K, (i, u) ∈ s := by
      intro i
      have : i ∈ s.image Prod.fst := by rw [himg]; exact Finset.mem_univ _
      obtain ⟨⟨j, u⟩, hx, rfl⟩ := Finset.mem_image.mp this
      exact ⟨u, hx⟩
    obtain ⟨x, hx⟩ := get 0
    obtain ⟨y, hy⟩ := get 1
    obtain ⟨z, hz⟩ := get 2
    have a1 : (Gr K).Adj (0, x) (1, y) := h.isClique hx hy (by simp)
    have a2 : (Gr K).Adj (1, y) (2, z) := h.isClique hy hz (by simp)
    have a3 : (Gr K).Adj (2, z) (0, x) := h.isClique hz hx (by simp)
    have r1 : R 0 x y := a1.elim (·.2) (fun h => absurd h.1 (show ¬ (0 : Fin 3) = 1 + 1 by decide))
    have r2 : R 1 y z := a2.elim (·.2) (fun h => absurd h.1 (show ¬ (1 : Fin 3) = 2 + 1 by decide))
    have r3 : R 2 z x := a3.elim (·.2) (fun h => absurd h.1 (show ¬ (2 : Fin 3) = 0 + 1 by decide))
    have hy' : y = nxt 0 x y.a y.c := eq_nxt r1
    have hzc : z.c = x.a * z.a - x.b := by linear_combination r3.1
    have hz' : z = third x y.a y.c z.a := by
      unfold third
      rw [← hy', ← hzc]
      exact eq_nxt r2
    refine ⟨(x, y.a, y.c, z.a), ?_⟩
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      simp only [triMap, Finset.mem_insert, Finset.mem_singleton] at hw
      rw [← hy', ← hz'] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    · rw [h.card_eq, (triMap_clique _).card_eq]
  · rintro ⟨t, rfl⟩
    exact triMap_clique t

lemma card_triangles : ((Gr K).cliqueSet 3).ncard = Nat.card K ^ 8 := by
  rw [triMap_range, ← Set.image_univ, Set.ncard_image_of_injective _ triMap_inj, Set.ncard_univ]
  simp only [Nat.card_prod, card_pt]
  ring

lemma cliqueNum_eq [Finite K] : (Gr K).cliqueNum = 3 := by
  have := Fintype.ofFinite K
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (Gr K).exists_isNClique_cliqueNum
    rw [← hs.card_eq]
    exact clique_card_le hs.isClique
  · have h := triMap_clique (K := K) (⟨0, 0, 0, 0, 0⟩, 0, 0, 0)
    rw [← h.card_eq]
    exact h.isClique.card_le_cliqueNum

/-! ### Densities and the final statements -/

variable {V : Type} [Fintype V]

/-- edge density -/
noncomputable def eps (G : SimpleGraph V) : ℝ :=
  (G.edgeSet.ncard : ℝ) / ((Fintype.card V).choose 2 : ℝ)

/-- triangle density -/
noncomputable def tau (G : SimpleGraph V) : ℝ :=
  ((G.cliqueSet 3).ncard : ℝ) / ((Fintype.card V).choose 3 : ℝ)

/-- clique-number density -/
noncomputable def kap (G : SimpleGraph V) : ℝ := (G.cliqueNum : ℝ) / (Fintype.card V : ℝ)

/-- **The graphs.** For every finite field `K` with `2 ≠ 0` and `q` elements there is a graph
without induced `C₄`, with clique number `3`, with `3q⁵` vertices, `3q⁷` edges and `q⁸`
triangles. -/
theorem exact_family (K : Type) [Field K] [Finite K] (h2 : (2 : K) ≠ 0) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      IsEmpty (SimpleGraph.cycleGraph 4 ↪g G) ∧ G.cliqueNum = 3 ∧
      Fintype.card V = 3 * Nat.card K ^ 5 ∧ G.edgeSet.ncard = 3 * Nat.card K ^ 7 ∧
      (G.cliqueSet 3).ncard = Nat.card K ^ 8 := by
  have := Fintype.ofFinite K
  refine ⟨Vtx K, inferInstance, Gr K, c4_free h2, cliqueNum_eq, ?_, card_edges, card_triangles⟩
  rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card, card_pt]

/-- the field with `p` elements, `p` an odd prime, is allowed -/
lemma prime_field (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) :
    (2 : ZMod p) ≠ 0 ∧ Nat.card (ZMod p) = p := by
  have hp : p.Prime := Fact.out
  refine ⟨?_, by rw [Nat.card_eq_fintype_card, ZMod.card]⟩
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h')

lemma choose_three (n : ℕ) (hn : 3 ≤ n) :
    ((n.choose 3 : ℕ) : ℝ) = (n : ℝ) * (n - 1) * (n - 2) / 6 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := Nat.descFactorial_eq_factorial_mul_choose (3 + m) 3
  have h' : (3 + m).descFactorial 3 = (1 + m) * ((2 + m) * (3 + m)) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]
    have e1 : 3 + m - 2 = 1 + m := by omega
    have e2 : 3 + m - 1 = 2 + m := by omega
    rw [e1, e2, Nat.sub_zero, mul_one]
  rw [h'] at h
  have h6 : Nat.factorial 3 = 6 := rfl
  rw [h6] at h
  have h'' : ((1 : ℝ) + m) * ((2 + m) * (3 + m)) = 6 * ((3 + m).choose 3 : ℕ) := by exact_mod_cast h
  push_cast
  linear_combination -h'' / 6

/-- **The densities.** `κ = q⁻⁵` and `τ = q / (3q⁵ - 2) · ε`. -/
theorem family_densities (K : Type) [Field K] [Finite K] (h2 : (2 : K) ≠ 0) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      Fintype.card V = 3 * Nat.card K ^ 5 ∧ 3 ≤ Fintype.card V ∧
      IsEmpty (SimpleGraph.cycleGraph 4 ↪g G) ∧ G.cliqueNum = 3 ∧
      kap G = 1 / (Nat.card K : ℝ) ^ 5 ∧ 0 < eps G ∧
      tau G = (Nat.card K : ℝ) / (3 * (Nat.card K : ℝ) ^ 5 - 2) * eps G := by
  obtain ⟨V, hV, G, h4, hw, hn, hE, hT⟩ := exact_family K h2
  have hq : 0 < Nat.card K := Nat.card_pos
  generalize Nat.card K = q at *
  have hq1 : 1 ≤ q ^ 5 := Nat.one_le_pow _ _ hq
  have hn3 : 3 ≤ Fintype.card V := by omega
  have hQ : (1 : ℝ) ≤ (q : ℝ) ^ 5 := by exact_mod_cast hq1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have a1 : (0 : ℝ) < 3 * (q : ℝ) ^ 5 - 1 := by linarith
  have a2 : (0 : ℝ) < 3 * (q : ℝ) ^ 5 - 2 := by linarith
  refine ⟨V, hV, G, hn, hn3, h4, hw, ?_, ?_, ?_⟩
  · rw [kap, hw, hn]; push_cast; field_simp
  · rw [eps, hE, Nat.cast_choose_two, hn]; push_cast; positivity
  · rw [eps, tau, hE, hT, Nat.cast_choose_two, choose_three _ hn3, hn]
    push_cast
    field_simp
    norm_num

/-- **The bound fails** for the graph of every field with at least nine elements. -/
theorem bound_fails (K : Type) [Field K] [Finite K] (h2 : (2 : K) ≠ 0) (h9 : 9 ≤ Nat.card K) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      Fintype.card V = 3 * Nat.card K ^ 5 ∧
      IsEmpty (SimpleGraph.cycleGraph 4 ↪g G) ∧ G.cliqueNum = 3 ∧
      (3 - kap G ^ 2) * kap G * eps G < (1 + 2 * kap G - kap G ^ 2) * tau G := by
  obtain ⟨V, hV, G, hn, -, h4, hw, hk, he, ht⟩ := family_densities K h2
  refine ⟨V, hV, G, hn, h4, hw, ?_⟩
  rw [ht, ← mul_assoc]
  apply mul_lt_mul_of_pos_right _ he
  generalize Nat.card K = q at *
  have hq : (9 : ℝ) ≤ q := by exact_mod_cast h9
  have hQ : (1 : ℝ) < (q : ℝ) ^ 5 := one_lt_pow₀ (by linarith) (by norm_num)
  have hk0 : 0 < kap G := by rw [hk]; positivity
  have hk1 : kap G < 1 := by rw [hk, div_lt_one (by linarith)]; exact hQ
  have hkq : kap G * (q : ℝ) ^ 5 = 1 := by rw [hk]; field_simp
  have a2 : (0 : ℝ) < 3 * (q : ℝ) ^ 5 - 2 := by linarith
  rw [mul_div_assoc', lt_div_iff₀ a2]
  have e1 : (3 - kap G ^ 2) * kap G * (3 * (q : ℝ) ^ 5 - 2)
      = (3 - kap G ^ 2) * (3 * (kap G * (q : ℝ) ^ 5) - 2 * kap G) := by ring
  rw [e1, hkq]
  nlinarith [mul_pos hk0 hk0, mul_pos hk0 (sub_pos.mpr hk1)]

/-- **Question 4 of Fløystad and Holmsen has a negative answer.** The field with eleven elements
gives a graph with `483153` vertices. -/
theorem upper_bound_fails :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      Fintype.card V = 483153 ∧ IsEmpty (SimpleGraph.cycleGraph 4 ↪g G) ∧ G.cliqueNum = 3 ∧
      (3 - kap G ^ 2) * kap G * eps G < (1 + 2 * kap G - kap G ^ 2) * tau G := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨h2, hc⟩ := prime_field 11 (by decide)
  obtain ⟨V, hV, G, hn, h⟩ := bound_fails (ZMod 11) h2 (by rw [hc]; decide)
  exact ⟨V, hV, G, by rw [hn, hc]; norm_num, h⟩

/-- **No smaller power.** There are graphs without induced `C₄`, with clique number `3` and `κ` as
small as we like, such that `τ > κ^(4/5) ε / 3`, written here without roots. -/
theorem power_lower (δ : ℝ) (hδ : 0 < δ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      3 ≤ Fintype.card V ∧ IsEmpty (SimpleGraph.cycleGraph 4 ↪g G) ∧ G.cliqueNum = 3 ∧
      0 < kap G ∧ kap G < δ ∧ 0 < eps G ∧ kap G ^ 4 * eps G ^ 5 < 243 * tau G ^ 5 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + 3)
  have := Fact.mk hp
  obtain ⟨h2, hc⟩ := prime_field p (by omega)
  obtain ⟨V, hV, G, -, h3, h4, hw, hk, he, ht⟩ := family_densities (ZMod p) h2
  rw [hc] at hk ht
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hP : (p : ℝ) ≤ (p : ℝ) ^ 5 := le_self_pow₀ hp1 (by norm_num)
  have hNp : (N : ℝ) ≤ p := by exact_mod_cast (by omega : N ≤ p)
  refine ⟨V, hV, G, h3, h4, hw, by rw [hk]; positivity, ?_, he, ?_⟩
  · rw [hk, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hN
    nlinarith
  · have a2 : (0 : ℝ) < 3 * (p : ℝ) ^ 5 - 2 := by linarith
    have hr : (p : ℝ) / (3 * (p : ℝ) ^ 5) < (p : ℝ) / (3 * (p : ℝ) ^ 5 - 2) :=
      div_lt_div_of_pos_left hp0 a2 (by linarith)
    have h5 := pow_lt_pow_left₀ hr (by positivity) (by norm_num : (5 : ℕ) ≠ 0)
    have hid : (1 / (p : ℝ) ^ 5) ^ 4 = 243 * ((p : ℝ) / (3 * (p : ℝ) ^ 5)) ^ 5 := by
      field_simp; norm_num
    rw [ht, hk, mul_pow, hid]
    have he5 : 0 < eps G ^ 5 := by positivity
    nlinarith

/-- **No linear bound.** For every constant `C` some graph without induced `C₄` and with clique
number `3` has `τ > C κ ε`. -/
theorem no_linear_bound (C : ℝ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      3 ≤ Fintype.card V ∧ IsEmpty (SimpleGraph.cycleGraph 4 ↪g G) ∧ G.cliqueNum = 3 ∧
      C * kap G * eps G < tau G := by
  obtain ⟨N, hN⟩ := exists_nat_gt (3 * C)
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + 3)
  have := Fact.mk hp
  obtain ⟨h2, hc⟩ := prime_field p (by omega)
  obtain ⟨V, hV, G, -, h3, h4, hw, hk, he, ht⟩ := family_densities (ZMod p) h2
  rw [hc] at hk ht
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hP : (1 : ℝ) ≤ (p : ℝ) ^ 5 := one_le_pow₀ hp1
  have hNp : (N : ℝ) ≤ p := by exact_mod_cast (by omega : N ≤ p)
  have a2 : (0 : ℝ) < 3 * (p : ℝ) ^ 5 - 2 := by linarith
  refine ⟨V, hV, G, h3, h4, hw, ?_⟩
  rw [ht, hk]
  apply mul_lt_mul_of_pos_right _ he
  have hr : (p : ℝ) / (3 * (p : ℝ) ^ 5) < (p : ℝ) / (3 * (p : ℝ) ^ 5 - 2) :=
    div_lt_div_of_pos_left hp0 a2 (by linarith)
  refine lt_trans ?_ hr
  rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-! ### A check of the definitions -/

/-- For a complete graph all three densities are `1` and the bound is an equality. -/
theorem complete_graph (n : ℕ) (hn : 3 ≤ n) :
    eps (⊤ : SimpleGraph (Fin n)) = 1 ∧ tau (⊤ : SimpleGraph (Fin n)) = 1 ∧
    kap (⊤ : SimpleGraph (Fin n)) = 1 := by
  classical
  have e1 : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have e2 : (⊤ : SimpleGraph (Fin n)).cliqueSet 3
      = ((Finset.powersetCard 3 Finset.univ : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
    ext s
    simp [SimpleGraph.mem_cliqueSet_iff, SimpleGraph.isNClique_iff, Finset.mem_powersetCard,
      SimpleGraph.isClique_iff, Set.Pairwise]
  have c2 : (0 : ℝ) < (n.choose 2 : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
  have c3 : (0 : ℝ) < (n.choose 3 : ℕ) := by exact_mod_cast Nat.choose_pos hn
  have c1 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine ⟨?_, ?_, ?_⟩
  · rw [eps, e1, Fintype.card_fin, div_self c2.ne']
  · rw [tau, e2, Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, div_self c3.ne']
  · rw [kap, SimpleGraph.cliqueNum_top, Nat.card_eq_fintype_card, Fintype.card_fin,
      div_self c1.ne']

end OAMD.TriangleDensity
