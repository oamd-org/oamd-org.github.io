import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Interval.Finset.Fin

/-!
# A counterexample to a conjecture on tight saturated hypergraphs

A hypergraph is a finite set of edges, each edge a finite set of vertices.
The vertex set is the ambient type, so isolated vertices are allowed.
The definitions follow Cooper, Desai and Sahay (arXiv:2401.10344v1,
Definitions 1.4 to 1.6; journal version Definitions 1.26, 1.31, 1.33).
-/

open Finset
namespace OAMD.TightHosts

/-! ## Definitions -/

section Definitions
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Every edge has exactly `r` vertices. -/
def Uniform (r : ℕ) (G : Finset (Finset α)) : Prop := ∀ e ∈ G, e.card = r

/-- `e` has a vertex in `U` and a vertex outside `U`. -/
def Cross (U e : Finset α) : Prop := (∃ x ∈ e, x ∈ U) ∧ (∃ y ∈ e, y ∉ U)

/-- Every cut into two nonempty sides is crossed by an edge. -/
def Connected (G : Finset (Finset α)) : Prop :=
  ∀ U : Finset α, U.Nonempty → (∃ y, y ∉ U) → ∃ e ∈ G, Cross U e

/-- `k`-tightness: each proper vertex set that contains an edge is met by some
edge in at least `k` and at most `r - 1` vertices. -/
def Tight (r k : ℕ) (G : Finset (Finset α)) : Prop :=
  ∀ U : Finset α, (∃ y, y ∉ U) → (∃ e ∈ G, e ⊆ U) →
    ∃ e ∈ G, k ≤ (e ∩ U).card ∧ (e ∩ U).card ≤ r - 1

/-- `e` is a `k`-bridge: for some `A` it is the only edge that has at least `k`
vertices in `A` and at least one vertex outside `A`. -/
def Bridge (k : ℕ) (G : Finset (Finset α)) (e : Finset α) : Prop :=
  e ∈ G ∧ ∃ A : Finset α, (k ≤ (e ∩ A).card ∧ ∃ y ∈ e, y ∉ A) ∧
    ∀ g ∈ G, (k ≤ (g ∩ A).card ∧ ∃ y ∈ g, y ∉ A) → g = e

/-- `G` contains a copy of `F`, not necessarily induced. -/
def Contains (F : Finset (Finset β)) (G : Finset (Finset α)) : Prop :=
  ∃ f : β ↪ α, ∀ e ∈ F, e.map f ∈ G

/-- Ordinary saturation: no copy of `F`, but any new edge creates one. -/
def Saturated (r : ℕ) (F : Finset (Finset β)) (G : Finset (Finset α)) : Prop :=
  ¬ Contains F G ∧ ∀ e : Finset α, e.card = r → e ∉ G → Contains F (insert e G)

/-- The literal reading of "edge-maximal": `G` is `F`-free and contains every
`F`-free `r`-uniform hypergraph on the same vertex set. -/
def Greatest (r : ℕ) (F : Finset (Finset β)) (G : Finset (Finset α)) : Prop :=
  ¬ Contains F G ∧ ∀ G' : Finset (Finset α), Uniform r G' → ¬ Contains F G' → G' ⊆ G

end Definitions

/-- The conjectured equivalence for one pair `(r, k)`, with ordinary saturation. Hosts have at
least `r` vertices, and being `k`-tight includes having an edge, as in the source. -/
def Conjecture (r k : ℕ) : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))), Uniform r F → Connected F →
    ((¬ ∃ e, Bridge k F e) ↔
      ∀ (m : ℕ) (G : Finset (Finset (Fin m))), r ≤ m → Uniform r G →
        Saturated r F G → G.Nonempty ∧ Tight r k G)

/-- The same equivalence with the literal reading of edge-maximality. -/
def ConjectureLiteral (r k : ℕ) : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))), Uniform r F → Connected F →
    ((¬ ∃ e, Bridge k F e) ↔
      ∀ (m : ℕ) (G : Finset (Finset (Fin m))), r ≤ m → Uniform r G →
        Greatest r F G → G.Nonempty ∧ Tight r k G)

/-! ## The cut that a saturated host forces -/

section Forced
variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype β]

omit [DecidableEq β] [Fintype β] in
/-- The literal reading of edge-maximality is stronger than saturation. -/
theorem greatest_saturated {r : ℕ} {F : Finset (Finset β)} {G : Finset (Finset α)}
    (hg : Uniform r G) (h : Greatest r F G) : Saturated r F G := by
  refine ⟨h.1, fun e he hn => ?_⟩
  by_contra hc
  refine hn (h.2 (insert e G) ?_ hc (mem_insert_self _ _))
  intro a ha
  rcases mem_insert.mp ha with rfl | ha
  · exact he
  · exact hg a ha

/-- A saturated host that is not `k`-tight gives a vertex set `A` of the forbidden
hypergraph for which exactly one edge has between `k` and `r - 1` vertices in `A`,
and that edge has exactly `r - 1` vertices in `A`. -/
theorem forced {r k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r - 1)
    {F : Finset (Finset β)} {G : Finset (Finset α)}
    (hg : Uniform r G) (hs : Saturated r F G) (bad : ¬ Tight r k G) :
    ∃ A : Finset β, ∃ e ∈ F, (e ∩ A).card = r - 1 ∧
      ∀ g ∈ F, k ≤ (g ∩ A).card → (g ∩ A).card ≤ r - 1 → g = e := by
  unfold Tight at bad
  push Not at bad
  obtain ⟨W, ⟨b, hb⟩, ⟨a, ha, haw⟩, hno⟩ := bad
  obtain ⟨t, hta, ht⟩ := exists_subset_card_eq (show r - 1 ≤ a.card by rw [hg a ha]; omega)
  have htw := Subset.trans hta haw
  have hbt : b ∉ t := fun h => hb (htw h)
  have hm : (insert b t).card = r := by rw [card_insert_of_notMem hbt, ht]; omega
  have hmw : insert b t ∩ W = t := by
    rw [insert_inter_of_notMem hb, inter_eq_left.mpr htw]
  have hmissing : insert b t ∉ G := fun h => by
    have := hno _ h (by rw [hmw, ht]; exact hkr)
    rw [hmw, ht] at this
    omega
  obtain ⟨f, hf⟩ := hs.2 _ hm hmissing
  obtain ⟨e, he, hem⟩ : ∃ e ∈ F, e.map f = insert b t := by
    by_contra h
    exact hs.1 ⟨f, fun e he => (mem_insert.mp (hf e he)).resolve_left
      (fun h' => h ⟨e, he, h'⟩)⟩
  have hcard (g : Finset β) :
      (g ∩ univ.filter (fun x => f x ∈ W)).card = (g.map f ∩ W).card := by
    rw [← card_map f]
    congr 1
    ext y
    simp only [mem_map, mem_inter, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨x, ⟨hx, hw⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hw⟩
    · rintro ⟨⟨x, hx, rfl⟩, hw⟩
      exact ⟨x, ⟨hx, hw⟩, rfl⟩
  refine ⟨univ.filter (fun x => f x ∈ W), e, he, by rw [hcard, hem, hmw, ht], ?_⟩
  intro g hgF h1 h2
  rw [hcard] at h1 h2
  apply map_injective f
  rw [hem]
  refine (mem_insert.mp (hf g hgF)).resolve_right (fun h => ?_)
  have := hno _ h h1
  omega

omit [DecidableEq β] [Fintype β] in
/-- On at least `r` vertices, a saturated host of a hypergraph with two edges has an edge. -/
theorem host_nonempty {r : ℕ} [Fintype α] {F : Finset (Finset β)} {G : Finset (Finset α)}
    (hcard : r ≤ Fintype.card α) (two : 1 < F.card) (hs : Saturated r F G) :
    G.Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  subst h
  obtain ⟨m, -, hm⟩ := exists_subset_card_eq (show r ≤ (univ : Finset α).card by simpa using hcard)
  obtain ⟨f, hf⟩ := hs.2 m hm (notMem_empty m)
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp two
  have h1 : a.map f = m := by simpa using hf a ha
  have h2 : b.map f = m := by simpa using hf b hb
  exact hab (map_injective f (h1.trans h2.symm))

end Forced

/-! ## The construction for all `r ≥ 4` and `1 ≤ k ≤ r - 2` -/

/-- The first block, `{0, ..., r}`. The second block is its complement. -/
def P (r : ℕ) : Finset (Fin (2 * r + 2)) := univ.filter (fun i => i.val < r + 1)

/-- The joining edge: the first `max k 2` vertices of the first block and the
first `r - max k 2` vertices of the second block. -/
def link (r k : ℕ) : Finset (Fin (2 * r + 2)) :=
  univ.filter (fun i => i.val < max k 2 ∨
    (r + 1 ≤ i.val ∧ i.val < r + 1 + (r - max k 2)))

/-- All `r`-sets inside the first block, all `r`-sets with fewer than `k` vertices
in the first block, and the joining edge. -/
def H (r k : ℕ) : Finset (Finset (Fin (2 * r + 2))) :=
  univ.filter (fun e => e.card = r ∧ (e ⊆ P r ∨ (e ∩ P r).card < k ∨ e = link r k))

section Cuts
variable {β : Type*} [DecidableEq β] [Fintype β]

omit [Fintype β] in
/-- A set inside `Y` misses `X` when `Y` and `X` are disjoint. -/
theorem meet_empty {T X : Finset β} (h : ∀ x ∈ T, x ∉ X) : T ∩ X = ∅ :=
  disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr fun x hx => h x hx)

omit [Fintype β] in
/-- A complete block of `r + 1` vertices is met by `A` in fewer than `k` vertices
or is contained in `A`. -/
theorem block {r k : ℕ} (hr : 2 ≤ r) (hkr : k ≤ r - 1) {F : Finset (Finset β)}
    {X A f : Finset β} (hX : X.card = r + 1) (hF : ∀ e ⊆ X, e.card = r → e ∈ F)
    (hu : ∀ g ∈ F, k ≤ (g ∩ A).card → (g ∩ A).card ≤ r - 1 → g = f) :
    (X ∩ A).card < k ∨ X ⊆ A := by
  by_contra h
  push Not at h
  obtain ⟨hk, hs⟩ := h
  have hsplit := card_sdiff_add_card_inter X A
  have hout : 0 < (X \ A).card := card_pos.mpr (sdiff_nonempty.mpr hs)
  have key (v w : β) (hv : v ∈ X) (hw : w ∈ X) (hvw : v ≠ w)
      (h1 : k ≤ (X.erase v ∩ A).card) (h2 : (X.erase v ∩ A).card ≤ r - 1)
      (h3 : k ≤ (X.erase w ∩ A).card) (h4 : (X.erase w ∩ A).card ≤ r - 1) : False := by
    have e1 := hu _ (hF _ (erase_subset v X) (by rw [card_erase_of_mem hv]; omega)) h1 h2
    have e2 := hu _ (hF _ (erase_subset w X) (by rw [card_erase_of_mem hw]; omega)) h3 h4
    have : v ∈ X.erase w := mem_erase.mpr ⟨hvw, hv⟩
    rw [e2, ← e1] at this
    exact notMem_erase v X this
  by_cases ht : (X ∩ A).card = r
  · obtain ⟨v, hv, w, hw, hvw⟩ := one_lt_card.mp (show 1 < (X ∩ A).card by omega)
    have hc (x : β) (hx : x ∈ X ∩ A) : (X.erase x ∩ A).card = r - 1 := by
      rw [erase_inter, card_erase_of_mem hx, ht]
    exact key v w (mem_inter.mp hv).1 (mem_inter.mp hw).1 hvw
      (by rw [hc v hv]; exact hkr) (hc v hv).le (by rw [hc w hw]; exact hkr) (hc w hw).le
  · obtain ⟨v, hv, w, hw, hvw⟩ := one_lt_card.mp (show 1 < (X \ A).card by omega)
    have hc (x : β) (hx : x ∈ X \ A) : (X.erase x ∩ A).card = (X ∩ A).card := by
      rw [erase_inter, erase_eq_of_notMem (fun h => (mem_sdiff.mp hx).2 (mem_inter.mp h).2)]
    exact key v w (mem_sdiff.mp hv).1 (mem_sdiff.mp hw).1 hvw
      (by rw [hc v hv]; exact hk) (by rw [hc v hv]; omega)
      (by rw [hc w hw]; exact hk) (by rw [hc w hw]; omega)

/-- The construction has no cut of the kind that `forced` produces. Here `X` is the
first block, its complement is the second block, and `l` is the joining edge. -/
theorem no_cut {r k : ℕ} (hr : 4 ≤ r) (hk : 1 ≤ k) (hkr : k ≤ r - 2)
    {X l : Finset β} (hX : X.card = r + 1) (hY : Xᶜ.card = r + 1)
    (hl : (l ∩ X).card = max k 2) {F : Finset (Finset β)}
    (hF : ∀ e, e ∈ F ↔ e.card = r ∧ (e ⊆ X ∨ (e ∩ X).card < k ∨ e = l))
    (A f : Finset β) (hf : f ∈ F) (hfA : (f ∩ A).card = r - 1)
    (hu : ∀ g ∈ F, k ≤ (g ∩ A).card → (g ∩ A).card ≤ r - 1 → g = f) : False := by
  have hfr := ((hF f).mp hf).1
  have small (e : Finset β) (h : e.card = r) (h' : (e ∩ X).card < k) : e ∈ F :=
    (hF e).mpr ⟨h, .inr (.inl h')⟩
  have disj {x : β} (hx : x ∈ Xᶜ) : x ∉ X := mem_compl.mp hx
  have hpart := card_sdiff_add_card_inter Xᶜ A
  rcases block (by omega) (by omega) hX (fun e he h => (hF e).mpr ⟨h, .inl he⟩) hu with p | p <;>
  rcases block (by omega) (by omega) hY (fun e he h => small e h (by
    rw [meet_empty fun x hx => disj (he hx), card_empty]
    omega)) hu with q | q
  · -- both blocks meet `A` in fewer than `k` vertices
    obtain ⟨v, hv, w, hw, hvw⟩ := one_lt_card.mp (show 1 < (Xᶜ \ A).card by omega)
    have hc (x : β) (hx : x ∈ Xᶜ \ A) : insert x (f ∩ A) = f := by
      obtain ⟨hxY, hxA⟩ := mem_sdiff.mp hx
      have hn : x ∉ f ∩ A := fun h => hxA (mem_inter.mp h).2
      have hi : insert x (f ∩ A) ∩ A = f ∩ A := by
        rw [insert_inter_of_notMem hxA, inter_assoc, inter_self]
      refine hu _ (small _ (by rw [card_insert_of_notMem hn, hfA]; omega) ?_)
        (by rw [hi, hfA]; omega) (by rw [hi, hfA])
      rw [insert_inter_of_notMem (disj hxY)]
      refine lt_of_le_of_lt (card_le_card fun y hy => ?_) p
      simp only [mem_inter] at hy ⊢
      exact ⟨hy.2, hy.1.2⟩
    have : v ∈ insert w (f ∩ A) := by rw [hc w hw, ← hc v hv]; exact mem_insert_self _ _
    rcases mem_insert.mp this with h | h
    · exact hvw h
    · exact (mem_sdiff.mp hv).2 (mem_inter.mp h).2
  · -- the second block lies in `A`
    have hpX := card_sdiff_add_card_inter X A
    obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (X \ A).card by omega)
    obtain ⟨hbX, hbA⟩ := mem_sdiff.mp hb
    by_cases h1 : k = 1
    · -- then `A` is the second block
      have hXA : X ∩ A = ∅ := card_eq_zero.mp (by omega)
      have hone : (f ∩ X).card = 1 := by
        have h2 := card_sdiff_add_card_inter f A
        have h3 : f ∩ X = f \ A := by
          ext x
          simp only [mem_inter, mem_sdiff]
          refine and_congr_right fun _ => ⟨fun hx hA => ?_, fun hA => ?_⟩
          · have : x ∈ X ∩ A := mem_inter.mpr ⟨hx, hA⟩
            simp [hXA] at this
          · by_contra hx
            exact hA (q (mem_compl.mpr hx))
        rw [h3]; omega
      rcases ((hF f).mp hf).2 with h | h | h
      · rw [inter_eq_left.mpr h] at hone; omega
      · omega
      · rw [h, hl] at hone; omega
    · have hc (T : Finset β) (hT : T ⊆ Xᶜ) (hTc : T.card = r - 1) : insert b T = f := by
        have hbT : b ∉ T := fun h => disj (hT h) hbX
        have hi : insert b T ∩ A = T := by
          rw [insert_inter_of_notMem hbA, inter_eq_left.mpr (hT.trans q)]
        refine hu _ (small _ (by rw [card_insert_of_notMem hbT, hTc]; omega) ?_)
          (by rw [hi, hTc]; omega) (by rw [hi, hTc])
        rw [insert_inter_of_mem hbX,
          meet_empty fun x hx => disj (hT hx)]
        simp
        omega
      obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (show r - 1 ≤ Xᶜ.card by omega)
      obtain ⟨v, hv⟩ := card_pos.mp (show 0 < T.card by omega)
      obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq
        (show r - 1 ≤ (Xᶜ.erase v).card by rw [card_erase_of_mem (hT hv)]; omega)
      have : v ∈ insert b S := by
        rw [hc S (hS.trans (erase_subset _ _)) hSc, ← hc T hT hTc]
        exact mem_insert_of_mem hv
      rcases mem_insert.mp this with h | h
      · exact disj (hT hv) (h ▸ hbX)
      · exact notMem_erase v _ (hS h)
  · -- the first block lies in `A`
    by_cases h0 : (Xᶜ ∩ A).card = 0
    · -- then `A` is the first block
      have hAX : A = X := by
        refine Subset.antisymm (fun x hx => ?_) p
        by_contra hn
        have : x ∈ Xᶜ ∩ A := mem_inter.mpr ⟨mem_compl.mpr hn, hx⟩
        simp [card_eq_zero.mp h0] at this
      rw [hAX] at hfA
      rcases ((hF f).mp hf).2 with h | h | h
      · rw [inter_eq_left.mpr h] at hfA; omega
      · omega
      · rw [h, hl] at hfA; omega
    · obtain ⟨c, hc⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
      obtain ⟨hcY, hcA⟩ := mem_inter.mp hc
      obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq (show k - 1 ≤ X.card by omega)
      obtain ⟨R, hR, hRc⟩ := exists_subset_card_eq (show r - k ≤ (Xᶜ \ A).card by omega)
      have hRY (x : β) (hx : x ∈ R) : x ∉ X := disj (mem_sdiff.mp (hR hx)).1
      have hRA (x : β) (hx : x ∈ R) : x ∉ A := (mem_sdiff.mp (hR hx)).2
      have hcS : c ∉ S := fun h => disj hcY (hS h)
      have hd : Disjoint (insert c S) R := by
        rw [disjoint_left]
        intro x hx hxR
        rcases mem_insert.mp hx with rfl | hx
        · exact hRA _ hxR hcA
        · exact hRY x hxR (hS hx)
      have hA : (insert c S ∪ R) ∩ A = insert c S := by
        ext x
        simp only [mem_inter, mem_union, mem_insert]
        constructor
        · rintro ⟨h | h, hx⟩
          · exact h
          · exact absurd hx (hRA x h)
        · rintro (rfl | h)
          · exact ⟨.inl (.inl rfl), hcA⟩
          · exact ⟨.inl (.inr h), p (hS h)⟩
      have hXS : (insert c S ∪ R) ∩ X = S := by
        ext x
        simp only [mem_inter, mem_union, mem_insert]
        constructor
        · rintro ⟨(rfl | h) | h, hx⟩
          · exact absurd hx (disj hcY)
          · exact h
          · exact absurd hx (hRY x h)
        · intro h
          exact ⟨.inl (.inr h), hS h⟩
      have hcc : (insert c S).card = k := by rw [card_insert_of_notMem hcS, hSc]; omega
      have := hu (insert c S ∪ R)
        (small _ (by rw [card_union_of_disjoint hd, hcc, hRc]; omega) (by rw [hXS, hSc]; omega))
        (by rw [hA, hcc]) (by rw [hA, hcc]; omega)
      rw [← this, hA, hcc] at hfA
      omega
  · -- both blocks lie in `A`
    have : f ⊆ A := fun x _ => by
      by_cases hx : x ∈ X
      · exact p hx
      · exact q (mem_compl.mpr hx)
    rw [inter_eq_left.mpr this] at hfA
    omega

end Cuts

/-! ### Basic facts about the blocks and the joining edge -/

theorem card_P (r : ℕ) : (P r).card = r + 1 := by
  have h : P r = (range (r + 1)).attachFin (fun i hi => by
      have := mem_range.mp hi; omega) := by
    ext i; simp [P]
  rw [h, card_attachFin, card_range]

theorem card_Q (r : ℕ) : (P r)ᶜ.card = r + 1 := by
  rw [card_compl, card_P, Fintype.card_fin]; omega

theorem link_inter {r k : ℕ} (hr : 4 ≤ r) (hkr : k ≤ r - 2) :
    (link r k ∩ P r).card = max k 2 := by
  have h : link r k ∩ P r = (range (max k 2)).attachFin (fun i hi => by
      have := mem_range.mp hi; omega) := by
    ext i
    simp only [link, P, mem_inter, mem_filter, mem_univ, true_and, mem_attachFin, mem_range]
    omega
  rw [h, card_attachFin, card_range]

theorem link_sdiff {r k : ℕ} (hr : 4 ≤ r) (hkr : k ≤ r - 2) :
    (link r k \ P r).card = r - max k 2 := by
  have h : link r k \ P r = (Ico (r + 1) (r + 1 + (r - max k 2))).attachFin (fun i hi => by
      have := mem_Ico.mp hi; omega) := by
    ext i
    simp only [link, P, mem_sdiff, mem_filter, mem_univ, true_and, mem_attachFin, mem_Ico]
    omega
  rw [h, card_attachFin, Nat.card_Ico]
  omega

theorem card_link {r k : ℕ} (hr : 4 ≤ r) (hkr : k ≤ r - 2) : (link r k).card = r := by
  have := card_sdiff_add_card_inter (link r k) (P r)
  rw [link_inter hr hkr, link_sdiff hr hkr] at this
  omega

theorem mem_H {r k : ℕ} (e : Finset (Fin (2 * r + 2))) :
    e ∈ H r k ↔ e.card = r ∧ (e ⊆ P r ∨ (e ∩ P r).card < k ∨ e = link r k) := by
  simp [H]

theorem link_mem {r k : ℕ} (hr : 4 ≤ r) (hkr : k ≤ r - 2) : link r k ∈ H r k :=
  (mem_H _).mpr ⟨card_link hr hkr, .inr (.inr rfl)⟩

theorem uniform_H (r k : ℕ) : Uniform r (H r k) := fun e he => ((mem_H e).mp he).1

/-- The joining edge is a `k`-bridge. -/
theorem bridge_H {r k : ℕ} (hr : 4 ≤ r) (hkr : k ≤ r - 2) : Bridge k (H r k) (link r k) := by
  refine ⟨link_mem hr hkr, P r, ⟨by rw [link_inter hr hkr]; omega, ?_⟩, ?_⟩
  · obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (link r k \ P r).card by
      rw [link_sdiff hr hkr]; omega)
    exact ⟨y, (mem_sdiff.mp hy).1, (mem_sdiff.mp hy).2⟩
  · rintro g hg ⟨h1, y, hy, hyP⟩
    rcases ((mem_H g).mp hg).2 with h | h | h
    · exact absurd (h hy) hyP
    · omega
    · exact h

theorem coherent {α : Type*} {U e : Finset α} (hn : ¬ Cross U e)
    {x y : α} (hx : x ∈ e) (hy : y ∈ e) : x ∈ U ↔ y ∈ U := by
  constructor
  · intro h
    by_contra h'
    exact hn ⟨⟨x, hx, h⟩, ⟨y, hy, h'⟩⟩
  · intro h
    by_contra h'
    exact hn ⟨⟨y, hy, h⟩, ⟨x, hx, h'⟩⟩

theorem connected_H {r k : ℕ} (hr : 4 ≤ r) (hk : 1 ≤ k) (hkr : k ≤ r - 2) :
    Connected (H r k) := by
  intro U ⟨a, ha⟩ ⟨b, hb⟩
  by_contra hno
  push Not at hno
  have side (X : Finset (Fin (2 * r + 2))) (hX : X.card = r + 1)
      (hF : ∀ e ⊆ X, e.card = r → e ∈ H r k) (x y) (hx : x ∈ X) (hy : y ∈ X) :
      x ∈ U ↔ y ∈ U := by
    have h1 : r - 1 ≤ ((X.erase x).erase y).card := by
      have := pred_card_le_card_erase (s := X.erase x) (a := y)
      rw [card_erase_of_mem hx] at this
      omega
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < ((X.erase x).erase y).card by omega)
    simp only [mem_erase] at hz
    exact coherent (hno _ (hF _ (erase_subset z X) (by rw [card_erase_of_mem hz.2.2]; omega)))
      (mem_erase.mpr ⟨hz.2.1.symm, hx⟩) (mem_erase.mpr ⟨hz.1.symm, hy⟩)
  have sP := side (P r) (card_P r) (fun e he h => (mem_H e).mpr ⟨h, .inl he⟩)
  have sQ := side (P r)ᶜ (card_Q r) (fun e he h => (mem_H e).mpr ⟨h, .inr (.inl (by
    rw [meet_empty fun x hx => mem_compl.mp (he hx), card_empty]
    omega))⟩)
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (link r k ∩ P r).card by
    rw [link_inter hr hkr]; omega)
  obtain ⟨q, hq⟩ := card_pos.mp (show 0 < (link r k \ P r).card by
    rw [link_sdiff hr hkr]; omega)
  have hpq := coherent (hno _ (link_mem hr hkr)) (mem_inter.mp hp).1 (mem_sdiff.mp hq).1
  have all (x) : x ∈ U ↔ p ∈ U := by
    by_cases hx : x ∈ P r
    · exact sP x p hx (mem_inter.mp hp).2
    · exact (sQ x q (mem_compl.mpr hx) (mem_compl.mpr (mem_sdiff.mp hq).2)).trans hpq.symm
  exact hb ((all b).mpr ((all a).mp ha))

/-- **General theorem, host side.** Every saturated host of `H r k` is `k`-tight. -/
theorem tight_H {r k : ℕ} (hr : 4 ≤ r) (hk : 1 ≤ k) (hkr : k ≤ r - 2)
    {α : Type*} [DecidableEq α] {G : Finset (Finset α)}
    (hg : Uniform r G) (hs : Saturated r (H r k) G) : Tight r k G := by
  by_contra bad
  obtain ⟨A, e, he, heA, hu⟩ := forced hk (by omega) hg hs bad
  exact no_cut hr hk hkr (card_P r) (card_Q r) (link_inter hr hkr) mem_H A e he heA hu

/-- The construction has at least two edges. -/
theorem two_edges {r k : ℕ} (hr : 4 ≤ r) (hkr : k ≤ r - 2) : 1 < (H r k).card := by
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (show r ≤ (P r).card by rw [card_P]; omega)
  refine one_lt_card.mpr ⟨T, (mem_H T).mpr ⟨hTc, .inl hT⟩, link r k, link_mem hr hkr, fun h => ?_⟩
  have h1 := link_inter hr hkr
  rw [← h, inter_eq_left.mpr hT, hTc] at h1
  omega

/-- **General theorem.** For `r ≥ 4` and `1 ≤ k ≤ r - 2` the conjectured equivalence fails. -/
theorem conjecture_false {r k : ℕ} (hr : 4 ≤ r) (hk : 1 ≤ k) (hkr : k ≤ r - 2) :
    ¬ Conjecture r k := fun h =>
  (h _ (H r k) (uniform_H r k) (connected_H hr hk hkr)).mpr
    (fun _ _ hm hg hs => ⟨host_nonempty (by simpa using hm) (two_edges hr hkr) hs,
      tight_H hr hk hkr hg hs⟩) ⟨_, bridge_H hr hkr⟩

/-- The equivalence also fails when "edge-maximal" is read literally. -/
theorem conjecture_literal_false {r k : ℕ} (hr : 4 ≤ r) (hk : 1 ≤ k) (hkr : k ≤ r - 2) :
    ¬ ConjectureLiteral r k := fun h =>
  (h _ (H r k) (uniform_H r k) (connected_H hr hk hkr)).mpr
    (fun _ _ hm hg hs => ⟨host_nonempty (by simpa using hm) (two_edges hr hkr)
      (greatest_saturated hg hs), tight_H hr hk hkr hg (greatest_saturated hg hs)⟩)
    ⟨_, bridge_H hr hkr⟩

/-! ## The ten-vertex example, `r = 4` and `k = 1` -/

/-- Two complete blocks on five vertices and one edge joining them. -/
def ten : Finset (Finset (Fin 10)) :=
  {{0,1,2,3}, {0,1,2,4}, {0,1,3,4}, {0,2,3,4}, {1,2,3,4},
   {5,6,7,8}, {5,6,7,9}, {5,6,8,9}, {5,7,8,9}, {6,7,8,9}, {0,1,5,6}}

/-- The example has eleven edges, each with four vertices. -/
theorem ten_shape : ten.card = 11 ∧ Uniform 4 ten := by
  refine ⟨by decide +kernel, ?_⟩
  unfold Uniform
  decide +kernel

/-- The ten-vertex example is the case `r = 4`, `k = 1` of the construction. -/
theorem ten_eq : ten = H 4 1 := by
  decide +kernel

/-- Each vertex lies, together with the first vertex of its block, in two edges. -/
theorem pair_cover : ∀ x : Fin 10, ∃ e ∈ ten, ∃ g ∈ ten,
    e ≠ g ∧ e ≠ {0,1,5,6} ∧ g ≠ {0,1,5,6} ∧ x ∈ e ∧ x ∈ g ∧
    (if x.val < 5 then (0 : Fin 10) else 5) ∈ e ∧
    (if x.val < 5 then (0 : Fin 10) else 5) ∈ g := by
  decide

/-- If at most one edge crosses a cut, no block is split by it. -/
theorem ten_rigid {U e : Finset (Fin 10)} (hu : ∀ g ∈ ten, Cross U g → g = e)
    (x : Fin 10) : x ∈ U ↔ (if x.val < 5 then (0 : Fin 10) else 5) ∈ U := by
  obtain ⟨a, ha, b, hb, hn, -, -, hx, hy, hp, hq⟩ := pair_cover x
  by_cases he : a = e
  · exact coherent (fun h => hn (he.trans (hu b hb h).symm)) hy hq
  · exact coherent (fun h => he (hu a ha h)) hx hp

/-- The only nontrivial cut crossed by at most one edge separates the two blocks. -/
theorem ten_cut {U e : Finset (Fin 10)} (hx : U.Nonempty) (hy : ∃ y, y ∉ U)
    (hu : ∀ g ∈ ten, Cross U g → g = e) :
    U = {0,1,2,3,4} ∨ U = {5,6,7,8,9} := by
  have h := ten_rigid hu
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  rw [h a] at ha
  rw [h b] at hb
  by_cases h0 : (0 : Fin 10) ∈ U <;> by_cases h5 : (5 : Fin 10) ∈ U
  · split at hb <;> contradiction
  · left
    ext x
    rw [h x]
    revert x
    simp only [apply_ite (· ∈ U), h0, h5]
    decide
  · right
    ext x
    rw [h x]
    revert x
    simp only [apply_ite (· ∈ U), h0, h5]
    decide
  · split at ha <;> contradiction

/-- The example is connected. -/
theorem ten_connected : Connected ten := by
  intro U hx hy
  by_contra h
  have hu : ∀ g ∈ ten, Cross U g → g = ∅ := fun g hg hc => (h ⟨g, hg, hc⟩).elim
  refine h ⟨{0,1,5,6}, by decide, ?_⟩
  unfold Cross
  rcases ten_cut hx hy hu with rfl | rfl <;> decide

/-- The joining edge is a `1`-bridge, and it is the only one. -/
theorem ten_bridge (e : Finset (Fin 10)) : Bridge 1 ten e ↔ e = {0,1,5,6} := by
  constructor
  · rintro ⟨he, A, ⟨h1, h2⟩, hu⟩
    have hc (g : Finset (Fin 10)) : Cross A g ↔ 1 ≤ (g ∩ A).card ∧ ∃ y ∈ g, y ∉ A := by
      unfold Cross
      refine and_congr_left fun _ => ?_
      rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, card_pos]
      simp only [Finset.Nonempty, mem_inter]
    obtain ⟨x, hx⟩ := card_pos.mp h1
    have hcut := ten_cut (e := e) ⟨x, (mem_inter.mp hx).2⟩ (h2.imp fun _ h => h.2)
      (fun g hg h => hu g hg ((hc g).mp h))
    refine (hu {0,1,5,6} (by decide) ?_).symm
    rcases hcut with rfl | rfl <;> decide
  · rintro rfl
    refine ⟨by decide, {0,1,2,3,4}, ?_, ?_⟩ <;> decide +kernel

/-- **Ten-vertex theorem.** Every saturated host of the example is `1`-tight. -/
theorem ten_tight {α : Type*} [DecidableEq α] {G : Finset (Finset α)}
    (hg : Uniform 4 G) (hs : Saturated 4 ten G) : Tight 4 1 G := by
  by_contra bad
  obtain ⟨A, e, he, heA, hu⟩ := forced le_rfl (by decide) hg hs bad
  have h4 := ten_shape.2
  have hc (g : Finset (Fin 10)) (hg : g ∈ ten) (h : Cross A g) : g = e := by
    obtain ⟨⟨x, hx, hxA⟩, y, hy, hyA⟩ := h
    refine hu g hg (card_pos.mpr ⟨x, mem_inter.mpr ⟨hx, hxA⟩⟩) ?_
    have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨inter_subset_left, fun h => hyA (mem_inter.mp (h.symm ▸ hy : y ∈ g ∩ A)).2⟩)
    rw [h4 g hg] at this
    omega
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (e ∩ A).card by omega)
  have hy : ∃ y, y ∉ A := by
    by_contra h
    push Not at h
    rw [inter_eq_left.mpr fun y _ => h y, h4 e he] at heA
    omega
  have hP : ∀ g ∈ ten, (g ∩ {0,1,2,3,4}).card ≠ 3 := by decide +kernel
  have hQ : ∀ g ∈ ten, (g ∩ {5,6,7,8,9}).card ≠ 3 := by decide +kernel
  rcases ten_cut ⟨x, (mem_inter.mp hx).2⟩ hy hc with rfl | rfl
  · exact hP e he heA
  · exact hQ e he heA

/-- If the vertex set is divided into parts so that every edge other than the joining
edge lies in one part, then no part contains exactly one vertex of the joining edge. -/
theorem ten_parts (U : Finset (Fin 10))
    (h : ∀ g ∈ ten, g ≠ {0,1,5,6} → g ⊆ U ∨ Disjoint g U) :
    (({0,1,5,6} : Finset (Fin 10)) ∩ U).card = 0 ∨
    (({0,1,5,6} : Finset (Fin 10)) ∩ U).card = 2 ∨
    (({0,1,5,6} : Finset (Fin 10)) ∩ U).card = 4 := by
  have hn (g : Finset (Fin 10)) (hg : g ∈ ten) (hne : g ≠ {0,1,5,6}) : ¬ Cross U g := by
    rintro ⟨⟨x, hx, hxU⟩, y, hy, hyU⟩
    rcases h g hg hne with h | h
    · exact hyU (h hy)
    · exact disjoint_left.mp h hx hxU
  have h1 : (0 : Fin 10) ∈ U ↔ (1 : Fin 10) ∈ U :=
    coherent (hn {0,1,2,3} (by decide) (by decide)) (by decide) (by decide)
  have h2 : (5 : Fin 10) ∈ U ↔ (6 : Fin 10) ∈ U :=
    coherent (hn {5,6,7,8} (by decide) (by decide)) (by decide) (by decide)
  by_cases h0 : (0 : Fin 10) ∈ U <;> by_cases h5 : (5 : Fin 10) ∈ U
  all_goals
    have h1' := h0
    have h5' := h5
    rw [h1] at h1'
    rw [h2] at h5'
    simp [insert_inter_of_mem, insert_inter_of_notMem, *]

/-! ## A check of the definition of `Conjecture` -/

/-- A single edge does not refute the conjectured equivalence. It has a `k`-bridge, and the
host with `r` vertices and no edge is saturated but not `k`-tight, so both sides are false. -/
theorem one_edge {r k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r - 1) :
    (¬ ∃ e, Bridge k ({univ} : Finset (Finset (Fin r))) e) ↔
      ∀ (m : ℕ) (G : Finset (Finset (Fin m))), r ≤ m → Uniform r G →
        Saturated r ({univ} : Finset (Finset (Fin r))) G → G.Nonempty ∧ Tight r k G := by
  refine iff_of_false (not_not_intro ⟨univ, mem_singleton_self _, ?_⟩) (fun h => ?_)
  · obtain ⟨A, -, hA⟩ := exists_subset_card_eq
      (show k ≤ (univ : Finset (Fin r)).card by rw [card_univ, Fintype.card_fin]; omega)
    refine ⟨A, ⟨by rw [univ_inter, hA], ?_⟩, fun g hg _ => mem_singleton.mp hg⟩
    by_contra hn
    push Not at hn
    have := card_le_card (fun y hy => hn y hy : (univ : Finset (Fin r)) ⊆ A)
    rw [hA, card_univ, Fintype.card_fin] at this
    omega
  · refine not_nonempty_empty (h r ∅ le_rfl (fun e he => absurd he (notMem_empty e))
      ⟨?_, fun e he _ => ⟨Function.Embedding.refl _, fun g hg => ?_⟩⟩).1
    · rintro ⟨f, hf⟩
      exact notMem_empty _ (hf univ (mem_singleton_self _))
    · rw [mem_singleton.mp hg, map_refl, (card_eq_iff_eq_univ e).mp (by rw [he, Fintype.card_fin])]
      exact mem_insert_self _ _

end OAMD.TightHosts
