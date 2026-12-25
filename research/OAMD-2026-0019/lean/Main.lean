import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Find
import Mathlib.Order.Interval.Finset.Nat

/-!
# Disconnected saturated hosts and minimum degree

Main results: `OAMD.Profile.degree_threshold` (edge size at least four, every minimum degree
`D ≥ 2`), `OAMD.Profile.middle_degrees` (the case `3 ≤ D ≤ r`), `OAMD.Profile.uniformity_three`
(edge size three), `OAMD.Profile.leaf_exact` (a degree-one vertex), and
`OAMD.Weights.weight_bound` (the bound on subset sums behind the exceptional degrees).

A hypergraph is a finite set of finite vertex sets. The first part of the file, up to the
namespace `OAMD.Weights`, is taken from the companion study OAMD-2026-0003. Some of its lemmas
are not needed here.
-/


open Finset
namespace OAMD.Profile
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable [Fintype α] [Fintype β]
variable {r j : ℕ} {H : Finset (Finset α)} {G : Finset (Finset β)}

def Uniform (r : ℕ) (F : Finset (Finset α)) := ∀ e ∈ F, e.card = r
def Cross (P e : Finset α) := (∃ x ∈ e, x ∈ P) ∧ (∃ y ∈ e, y ∉ P)
def Copy (F : Finset (Finset α)) (K : Finset (Finset β)) :=
  ∃ f : α ↪ β, ∀ e ∈ F, e.map f ∈ K
def Sat (r : ℕ) (F : Finset (Finset α)) (K : Finset (Finset β)) :=
  ¬ Copy F K ∧ ∀ m : Finset β, m.card = r → m ∉ K → Copy F (insert m K)
def Closed (G : Finset (Finset β)) (P : Finset β) :=
  (∃ e ∈ G, e ⊆ P) ∧ ∀ e ∈ G, ¬ Cross P e
def Leaf (H : Finset (Finset α)) :=
  ∃ v : α, ∃ e ∈ H, v ∈ e ∧ ∀ g ∈ H, v ∈ g → g = e
def Split (H : Finset (Finset α)) (A : Finset α) (j : ℕ) :=
  ∃ e ∈ H, Cross A e ∧ (e ∩ A).card = j ∧ ∀ g ∈ H, Cross A g → g = e

variable {P : Finset β}
omit [Fintype α] [Fintype β] in
theorem transfer (f : α ↪ β) (A : Finset α) (P : Finset β)
    (ha : ∀ x, x ∈ A ↔ f x ∈ P) (e : Finset α) :
    (Cross A e ↔ Cross P (e.map f)) ∧ (e ∩ A).card = (e.map f ∩ P).card := by
  have hi : (e ∩ A).map f = e.map f ∩ P := by
    ext y
    simp only [mem_map,mem_inter]
    constructor
    · rintro ⟨x,⟨hx,h⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,(ha x).mp h⟩
    · rintro ⟨⟨x,hx,rfl⟩,h⟩
      exact ⟨x,⟨hx,(ha x).mpr h⟩,rfl⟩
  refine ⟨?_,by rw [← hi,card_map]⟩
  constructor
  · rintro ⟨⟨x,hx,h⟩,⟨y,hy,k⟩⟩
    exact ⟨⟨f x,mem_map.mpr ⟨x,hx,rfl⟩,(ha x).mp h⟩,
      ⟨f y,mem_map.mpr ⟨y,hy,rfl⟩,fun a => k ((ha y).mpr a)⟩⟩
  · rintro ⟨⟨x,hx,h⟩,⟨y,hy,k⟩⟩
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    obtain ⟨l,hl,rfl⟩ := mem_map.mp hy
    exact ⟨⟨i,hi,(ha i).mpr h⟩,⟨l,hl,fun a => k ((ha l).mp a)⟩⟩

theorem build (hj : 0 < j) (jr : j < r) (hp : r ≤ P.card)
    (hq : r-j ≤ (Pᶜ).card) :
    ∃ m : Finset β, m.card = r ∧ Cross P m ∧ (m ∩ P).card = j := by
  obtain ⟨a,ha,ca⟩ := exists_subset_card_eq (jr.le.trans hp)
  obtain ⟨b,hb,cb⟩ := exists_subset_card_eq hq
  have hbn : ∀ x ∈ b, x ∉ P := fun x hx => mem_compl.mp (hb hx)
  have hd : Disjoint a b := disjoint_left.mpr (fun x hx hy => hbn x hy (ha hx))
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < a.card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < b.card by omega)
  have hi : (a ∪ b) ∩ P = a := by
    ext v
    simp only [mem_inter,mem_union]
    exact ⟨fun h => h.1.resolve_right (fun hb' => hbn v hb' h.2),fun h => ⟨Or.inl h,ha h⟩⟩
  refine ⟨a ∪ b,?_,⟨⟨x,mem_union.mpr (Or.inl hx),ha hx⟩,
    ⟨y,mem_union.mpr (Or.inr hy),hbn y hy⟩⟩,by rw [hi,ca]⟩
  rw [card_union_of_disjoint hd]
  omega

theorem forced (sg : Sat r H G) (ug : Uniform r G) (hp : Closed G P)
    (hj : 0 < j) (jr : j < r) (hq : r-j ≤ (Pᶜ).card) :
    ∃ A : Finset α, Split H A j ∧ A.card ≤ P.card ∧ (Aᶜ).card ≤ (Pᶜ).card := by
  obtain ⟨s,hs,hsp⟩ := hp.1
  obtain ⟨m,hm,hc,hj'⟩ := build hj jr ((ug s hs) ▸ card_le_card hsp) hq
  obtain ⟨f,hf⟩ := sg.2 m hm (fun h => hp.2 m h hc)
  have hex : ∃ e ∈ H, e.map f = m := by
    by_contra h
    exact sg.1 ⟨f,fun e he => (mem_insert.mp (hf e he)).resolve_left
      (fun h' => h ⟨e,he,h'⟩)⟩
  obtain ⟨e,he,hem⟩ := hex
  let A := univ.filter (fun x => f x ∈ P)
  have ha (x : α) : x ∈ A ↔ f x ∈ P := by simp [A]
  have hi : A.map f ⊆ P := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact (ha x).mp hx
  have ho : (Aᶜ).map f ⊆ Pᶜ := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact mem_compl.mpr (fun h => mem_compl.mp hx ((ha x).mpr h))
  obtain ⟨hx,hy⟩ := transfer f A P ha e
  rw [hem] at hx hy
  refine ⟨A,⟨e,he,hx.mpr hc,hy.trans hj',?_⟩,by simpa using card_le_card hi,
    by simpa using card_le_card ho⟩
  intro g hg hcg
  apply map_injective f
  rw [hem]
  exact (mem_insert.mp (hf g hg)).resolve_right
    (fun h => hp.2 _ h ((transfer f A P ha g).1.mp hcg))

theorem smallSide (sg : Sat r H G) (ug : Uniform r G) (uh : Uniform r H)
    (hp : Closed G P) (hr : 2 ≤ r) (hq : 0 < (Pᶜ).card) (small : (Pᶜ).card < r) :
    Leaf H := by
  obtain ⟨A,⟨e,he,hc,_,hu⟩,_,ha⟩ := forced (j := r-1) sg ug hp
    (by omega) (by omega) (by omega)
  obtain ⟨v,hv,hva⟩ := hc.2
  refine ⟨v,e,he,hv,?_⟩
  intro g hg hvg
  apply hu g hg
  refine ⟨?_,v,hvg,hva⟩
  by_contra hn
  have hs : g ⊆ Aᶜ := fun x hx => mem_compl.mpr (fun h => hn ⟨x,hx,h⟩)
  have hle := card_le_card hs
  rw [uh g hg] at hle
  omega

theorem interval (sg : Sat r H G) (ug : Uniform r G) (uh : Uniform r H)
    (hp : Closed G P) (hr : 2 ≤ r) (hq : 0 < (Pᶜ).card) (hn : ¬ Leaf H) :
    Fintype.card α ≤ Fintype.card β ∧
    ∀ i : ℕ, 0 < i → i < r → ∃ A : Finset α, Split H A i ∧
      Fintype.card α - (Pᶜ).card ≤ A.card ∧ A.card ≤ P.card := by
  have hs : r ≤ (Pᶜ).card := le_of_not_gt (fun h => hn (smallSide sg ug uh hp hr hq h))
  constructor
  · obtain ⟨A,_,ha,hac⟩ := forced (j := 1) sg ug hp (by decide) (by omega) (by omega)
    rw [card_compl,card_compl] at hac
    have := card_le_univ P
    omega
  intro i hi hir
  obtain ⟨A,h,ha,hac⟩ := forced sg ug hp hi hir (by omega)
  rw [card_compl] at hac
  exact ⟨A,h,by omega,ha⟩

theorem spread (sg : Sat r H G) (ug : Uniform r G) (uh : Uniform r H)
    (hp : Closed G P) (hr : 2 ≤ r) (hq : 0 < (Pᶜ).card) (hn : ¬ Leaf H) :
    ∃ b : ℕ, ∀ i : ℕ, 0 < i → i < r → ∃ A : Finset α, Split H A i ∧
      b ≤ A.card ∧ A.card ≤ b + (Fintype.card β - Fintype.card α) := by
  obtain ⟨hcard,h⟩ := interval sg ug uh hp hr hq hn
  refine ⟨Fintype.card α - (Pᶜ).card, ?_⟩
  intro i hi hir
  obtain ⟨A,hs,hl,hu⟩ := h i hi hir
  refine ⟨A,hs,hl,?_⟩
  rw [card_compl]
  have := card_le_univ P
  omega

def cell {ι : Type*} [DecidableEq ι] (f : α → ι) (i : ι) :=
  univ.filter (fun x => f x = i)

omit [DecidableEq α] [DecidableEq β] in
theorem matchCells {ι : Type*} [DecidableEq ι] (f : α → ι) (g : β → ι)
    (hs : ∀ i, (cell f i).card ≤ (cell g i).card) :
    ∃ u : α ↪ β, ∀ x, g (u x) = f x := by
  have h (i : ι) : Nonempty (↥(cell f i) ↪ ↥(cell g i)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hs i)
  let e (i : ι) := Classical.choice (h i)
  let val (i : ι) (x : α) (hx : f x = i) : β :=
    (e i ⟨x,by simp [cell,hx]⟩).val
  let u := fun x => val (f x) x rfl
  have hu (x : α) : g (u x) = f x := by
    exact (mem_filter.mp (e (f x) ⟨x,by simp [cell]⟩).property).2
  have hval (i : ι) (x : α) (hx : f x = i) : u x = val i x hx := by
    subst i
    rfl
  have inj : Function.Injective u := by
    intro x y hxy
    have eq : f y = f x := by rw [← hu y,← hu x,hxy]
    rw [hval (f x) y eq] at hxy
    exact congrArg Subtype.val ((e (f x)).injective (Subtype.ext hxy))
  exact ⟨⟨u,inj⟩,hu⟩

def label (A e : Finset α) (x : α) := (decide (x ∈ A), decide (x ∈ e))

theorem sizes (A e : Finset α) :
    cell (label A e) (true,true) = e ∩ A ∧
    cell (label A e) (true,false) = A \ e ∧
    cell (label A e) (false,true) = e \ A ∧
    cell (label A e) (false,false) = Aᶜ \ e := by
  refine ⟨?_,?_,?_,?_⟩ <;> ext x <;> simp [cell,label,and_comm]

theorem align (A e : Finset α) (P m : Finset β)
    (hp : A.card ≤ P.card) (hq : (Aᶜ).card ≤ (Pᶜ).card)
    (he : e.card = m.card) (hj : (e ∩ A).card = (m ∩ P).card) :
    ∃ u : α ↪ β, (∀ x, x ∈ A ↔ u x ∈ P) ∧ e.map u = m := by
  have h1 := card_inter_add_card_sdiff e A
  have h2 := card_inter_add_card_sdiff m P
  have h3 := card_inter_add_card_sdiff A e
  have h4 := card_inter_add_card_sdiff P m
  have h5 := card_inter_add_card_sdiff Aᶜ e
  have h6 := card_inter_add_card_sdiff Pᶜ m
  rw [inter_comm] at h3 h4 h5 h6
  rw [← sdiff_eq_inter_compl] at h5 h6
  obtain ⟨a,b,c,d⟩ := sizes A e
  obtain ⟨a',b',c',d'⟩ := sizes P m
  have hs : ∀ i, (cell (label A e) i).card ≤ (cell (label P m) i).card := by
    rintro ⟨i,j⟩
    cases i <;> cases j <;> simp only [a,b,c,d,a',b',c',d'] <;> omega
  obtain ⟨u,hu⟩ := matchCells _ _ hs
  have hx (x : α) : (u x ∈ P ↔ x ∈ A) ∧ (u x ∈ m ↔ x ∈ e) := by
    simpa [label] using hu x
  refine ⟨u,fun x => (hx x).1.symm,eq_of_subset_of_card_le ?_ (by rw [card_map,he])⟩
  intro y hy
  obtain ⟨x,h,rfl⟩ := mem_map.mp hy
  exact (hx x).2.mpr h

def Connected (H : Finset (Finset α)) :=
  ∀ A : Finset α, A.Nonempty → (Aᶜ).Nonempty → ∃ e ∈ H, Cross A e

noncomputable def blocks (r : ℕ) (P : Finset β) : Finset (Finset β) := by
  classical
  exact univ.filter (fun e : Finset β => e.card = r ∧ ¬ Cross P e)

omit [DecidableEq β] in
theorem member (m : Finset β) : m ∈ blocks r P ↔ m.card = r ∧ ¬ Cross P m := by
  classical
  simp [blocks]

omit [DecidableEq β] in
theorem blockCut (hp : r ≤ P.card) : Closed (blocks r P) P := by
  obtain ⟨e,he,ec⟩ := exists_subset_card_eq hp
  have h : ¬ Cross P e := by
    rintro ⟨_,v,hv,hn⟩
    exact hn (he hv)
  exact ⟨⟨e,(member _).mpr ⟨ec,h⟩,he⟩,fun e he => ((member e).mp he).2⟩

theorem blockFree (hc : Connected H) (hp : P.card < Fintype.card α)
    (hq : (Pᶜ).card < Fintype.card α) : ¬ Copy H (blocks r P) := by
  rintro ⟨f,hf⟩
  let A := univ.filter (fun x => f x ∈ P)
  have ha (x : α) : x ∈ A ↔ f x ∈ P := by simp [A]
  have inside : A.Nonempty := by
    by_contra h
    have hs : univ.map f ⊆ Pᶜ := by
      intro y hy
      obtain ⟨x,_,rfl⟩ := mem_map.mp hy
      exact mem_compl.mpr (fun hx => h ⟨x,(ha x).mpr hx⟩)
    exact hq.not_ge (by simpa using card_le_card hs)
  have outside : (Aᶜ).Nonempty := by
    by_contra h
    have hs : univ.map f ⊆ P := by
      intro y hy
      obtain ⟨x,_,rfl⟩ := mem_map.mp hy
      by_contra hx
      exact h ⟨x,mem_compl.mpr (fun a => hx ((ha x).mp a))⟩
    exact hp.not_ge (by simpa using card_le_card hs)
  obtain ⟨e,he,h⟩ := hc A inside outside
  exact ((member _).mp (hf e he)).2 ((transfer f A P ha e).1.mp h)

def Fits (r : ℕ) (H : Finset (Finset α)) (P : Finset β) :=
  ∀ j : ℕ, 0 < j → j < r → r-j ≤ (Pᶜ).card →
    ∃ A : Finset α, Split H A j ∧ A.card ≤ P.card ∧ (Aᶜ).card ≤ (Pᶜ).card

theorem completeCopy (uh : Uniform r H) (fit : Fits r H P)
    (m : Finset β) (hm : m.card = r) (miss : m ∉ blocks r P) :
    Copy H (insert m (blocks r P)) := by
  have cross : Cross P m := by
    by_contra h
    exact miss ((member _).mpr ⟨hm,h⟩)
  obtain ⟨⟨x,hx,hxp⟩,y,hy,hyp⟩ := cross
  have h1 : 0 < (m ∩ P).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,hxp⟩⟩
  have h2 : 0 < (m \ P).card := card_pos.mpr ⟨y,mem_sdiff.mpr ⟨hy,hyp⟩⟩
  have h3 := card_inter_add_card_sdiff m P
  have h4 : (m \ P).card ≤ (Pᶜ).card := card_le_card
    (fun _ h => mem_compl.mpr (mem_sdiff.mp h).2)
  obtain ⟨A,⟨e,he,_,hj,hu⟩,ha,hb⟩ := fit _ h1 (by omega) (by omega)
  obtain ⟨f,hf,heq⟩ := align A e P m ha hb ((uh e he).trans hm.symm) hj
  refine ⟨f,?_⟩
  intro g hg
  by_cases h : Cross A g
  · rw [hu g hg h,heq]
    exact mem_insert_self _ _
  · exact mem_insert_of_mem ((member _).mpr ⟨by rw [card_map,uh g hg],
      fun hc => h ((transfer f A P hf g).1.mpr hc)⟩)

theorem criterion (uh : Uniform r H) (hc : Connected H) (hpr : r ≤ P.card)
    (hp : P.card < Fintype.card α) (hq : (Pᶜ).card < Fintype.card α) :
    Uniform r (blocks r P) ∧ Closed (blocks r P) P ∧ ¬ Copy H (blocks r P) ∧
    (Sat r H (blocks r P) ↔ Fits r H P) := by
  have ug : Uniform r (blocks r P) := fun e he => ((member e).mp he).1
  have free : ¬ Copy H (blocks r P) := blockFree hc hp hq
  exact ⟨ug,blockCut hpr,free,fun hs _ hj jr h => forced hs ug (blockCut hpr) hj jr h,
    fun fit => ⟨free,completeCopy uh fit⟩⟩

def Host (r : ℕ) (H : Finset (Finset α)) (n : ℕ) :=
  ∃ m : ℕ, m ≤ n ∧ ∃ G : Finset (Finset (Fin m)), ∃ P : Finset (Fin m),
    Uniform r G ∧ Sat r H G ∧ Closed G P ∧ 0 < (Pᶜ).card

def Pair (r : ℕ) (H : Finset (Finset α)) (n : ℕ) :=
  ∃ m : ℕ, m ≤ n ∧ ∃ P : Finset (Fin m),
    Uniform r (blocks r P) ∧ Sat r H (blocks r P) ∧ Closed (blocks r P) P ∧ 0 < (Pᶜ).card

def Window (r : ℕ) (H : Finset (Finset α)) (w : ℕ) :=
  ∃ b : ℕ, ∀ j : ℕ, 0 < j → j < r →
    ∃ A : Finset α, Split H A j ∧ b ≤ A.card ∧ A.card ≤ b+w

variable {p q n : ℕ}
theorem realize (uh : Uniform r H) (hc : Connected H) (pr : r ≤ p)
    (ph : p < Fintype.card α) (qh : q < Fintype.card α) (qp : 0 < q)
    (hn : p+q ≤ n)
    (fit : ∀ j : ℕ, 0 < j → j < r → r-j ≤ q →
      ∃ A : Finset α, Split H A j ∧ A.card ≤ p ∧ (Aᶜ).card ≤ q) :
    Pair r H n := by
  obtain ⟨B,_,hb⟩ := exists_subset_card_eq
    (show p ≤ (univ : Finset (Fin (p+q))).card by simp)
  have hb' : (Bᶜ).card = q := by simp [card_compl,hb]
  obtain ⟨u,c,_,s⟩ := criterion (P := B) uh hc (by omega) (by omega) (by omega)
  refine ⟨p+q,hn,B,u,s.mpr ?_,c,by omega⟩
  unfold Fits
  rwa [hb,hb']

theorem oneSide (uh : Uniform r H) (hc : Connected H) (hr : 2 ≤ r)
    (hh : r < Fintype.card α) (hle : Fintype.card α ≤ n) (hl : Leaf H) :
    Pair r H n := by
  obtain ⟨v,e,he,hv,hu⟩ := hl
  apply realize (p := Fintype.card α - 1) (q := 1) uh hc
    (by omega) (by omega) (by omega) (by decide) (by omega)
  intro i hi hir hq
  let A : Finset α := {v}ᶜ
  have hA : Aᶜ = {v} := compl_compl _
  have ha : (Aᶜ).card = 1 := by rw [hA,card_singleton]
  have hs := card_add_card_compl A
  have hx : e \ A = {v} := by
    rw [sdiff_eq_inter_compl,hA,inter_eq_right.mpr (singleton_subset_iff.mpr hv)]
  have ht := card_inter_add_card_sdiff e A
  rw [hx,card_singleton,uh e he] at ht
  obtain ⟨x,hx'⟩ := card_pos.mp (show 0 < (e ∩ A).card by omega)
  obtain ⟨xe,xa⟩ := mem_inter.mp hx'
  refine ⟨A,⟨e,he,⟨⟨x,xe,xa⟩,v,hv,by simp [A]⟩,by omega,?_⟩,by omega,ha.le⟩
  intro g hg hg'
  obtain ⟨w,hw,hw'⟩ := hg'.2
  have hwv : w = v := by simpa [A] using hw'
  exact hu g hg (hwv ▸ hw)

theorem sideSizes (uh : Uniform r H) (hl : ¬ Leaf H) {A : Finset α}
    (hs : Split H A j) : r ≤ A.card ∧ r ≤ (Aᶜ).card := by
  obtain ⟨e,he,⟨⟨x,hx,hxa⟩,y,hy,hya⟩,_,hu⟩ := hs
  constructor
  · by_contra h
    apply hl
    refine ⟨x,e,he,hx,?_⟩
    intro g hg hgx
    apply hu g hg
    refine ⟨⟨x,hgx,hxa⟩,?_⟩
    by_contra hn
    have hsub : g ⊆ A := fun z hz => Classical.byContradiction (fun h' => hn ⟨z,hz,h'⟩)
    exact h ((uh g hg) ▸ card_le_card hsub)
  · by_contra h
    apply hl
    refine ⟨y,e,he,hy,?_⟩
    intro g hg hgy
    apply hu g hg
    refine ⟨?_,y,hgy,hya⟩
    by_contra hn
    have hsub : g ⊆ Aᶜ := fun z hz => mem_compl.mpr (fun h' => hn ⟨z,hz,h'⟩)
    exact h ((uh g hg) ▸ card_le_card hsub)

theorem twoSides (uh : Uniform r H) (hc : Connected H) (hr : 2 ≤ r)
    (hle : Fintype.card α ≤ n) (hl : ¬ Leaf H)
    (hw : Window r H (n-Fintype.card α)) : Pair r H n := by
  obtain ⟨b,hb⟩ := hw
  obtain ⟨A,hA,lo,hi⟩ := hb 1 (by decide) (by omega)
  obtain ⟨ha,hac⟩ := sideSizes uh hl hA
  have hs := card_add_card_compl A
  let p := min (Fintype.card α - r) (b + (n-Fintype.card α))
  let q := Fintype.card α - max r b
  have hp : r ≤ p := by unfold p; omega
  have hq : r ≤ q := by unfold q; omega
  apply realize (p := p) (q := q) uh hc hp (by unfold p; omega) (by unfold q; omega)
    (by omega) (by unfold p q; omega)
  intro i hi' hir _
  obtain ⟨B,hB,bl,bh⟩ := hb i hi' hir
  obtain ⟨h1,h2⟩ := sideSizes uh hl hB
  have h3 := card_add_card_compl B
  exact ⟨B,hB,by unfold p; omega,by unfold q; omega⟩

theorem necessary (uh : Uniform r H) (hr : 2 ≤ r) (exist : Host r H n) :
    Fintype.card α ≤ n ∧ (Leaf H ∨ Window r H (n-Fintype.card α)) := by
  obtain ⟨m,hm,G,B,u,s,c,qb⟩ := exist
  obtain ⟨A,_,ha,hac⟩ := forced (j := r-1) s u c (by omega) (by omega) (by omega)
  have ha' := card_add_card_compl A
  have hb' := card_add_card_compl B
  rw [Fintype.card_fin] at hb'
  refine ⟨by omega,?_⟩
  by_cases hl : Leaf H
  · exact Or.inl hl
  obtain ⟨b,hb⟩ := spread s u uh c hr qb hl
  refine Or.inr ⟨b,?_⟩
  intro i hi hir
  obtain ⟨D,hd,dl,du⟩ := hb i hi hir
  rw [Fintype.card_fin] at du
  exact ⟨D,hd,dl,by omega⟩

theorem sharp (uh : Uniform r H) (hc : Connected H) (hr : 2 ≤ r)
    (hh : r < Fintype.card α) (n : ℕ) :
    (Host r H n ↔ Fintype.card α ≤ n ∧ (Leaf H ∨ Window r H (n-Fintype.card α))) ∧
    (Host r H n ↔ Pair r H n) := by
  have suff : Fintype.card α ≤ n ∧ (Leaf H ∨ Window r H (n-Fintype.card α)) → Pair r H n := by
    rintro ⟨hle,h⟩
    by_cases hl : Leaf H
    · exact oneSide uh hc hr hh hle hl
    exact twoSides uh hc hr hle hl (h.resolve_left hl)
  have lift : Pair r H n → Host r H n := by
    rintro ⟨m,hm,B,hB⟩
    exact ⟨m,hm,blocks r B,B,hB⟩
  exact ⟨⟨necessary uh hr,lift ∘ suff⟩,⟨suff ∘ necessary uh hr,lift⟩⟩

theorem existence (uh : Uniform r H) (hc : Connected H) (hr : 2 ≤ r)
    (hh : r < Fintype.card α) :
    (∃ n, Host r H n) ↔ Leaf H ∨ (∀ j : ℕ, 0 < j → j < r → ∃ A, Split H A j) := by
  constructor
  · rintro ⟨n,hn⟩
    rcases (necessary uh hr hn).2 with hl|⟨b,hb⟩
    · exact Or.inl hl
    right
    intro j hj jr
    obtain ⟨A,hA,_⟩ := hb j hj jr
    exact ⟨A,hA⟩
  · intro h
    refine ⟨2*Fintype.card α,(sharp uh hc hr hh _).1.mpr ⟨by omega,?_⟩⟩
    rcases h with hl|hs
    · exact Or.inl hl
    right
    refine ⟨0,?_⟩
    intro j hj jr
    obtain ⟨A,hA⟩ := hs j hj jr
    exact ⟨A,hA,Nat.zero_le _,by have := card_le_univ A; omega⟩

end OAMD.Profile
namespace OAMD.Profile
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {r j : ℕ} {H : Finset (Finset α)} {A e : Finset α}

theorem strictSide (uh : Uniform r H) (hc : Connected H) (hl : ¬ Leaf H)
    (he : e ∈ H) (ce : Cross A e) (hu : ∀ g ∈ H, Cross A g → g = e)
    (ha : r ≤ A.card) : r + 1 ≤ A.card := by
  by_contra h
  obtain ⟨_,y,hy,hya⟩ := ce
  have hn : ¬ A ⊆ e := by
    intro hsub
    have eq := eq_of_subset_of_card_le hsub ((uh e he).le.trans ha)
    exact hya (eq.symm ▸ hy)
  obtain ⟨x,hx,hxe⟩ := not_subset.mp hn
  have hxy : y ≠ x := fun eq => hya (eq.symm ▸ hx)
  have only (g : Finset α) (hg : g ∈ H) (hxg : x ∈ g) : g = A := by
    apply eq_of_subset_of_card_le _ (by rw [uh g hg]; omega)
    intro z hz
    by_contra hnz
    have eq := hu g hg ⟨⟨x,hxg,hx⟩,z,hz,hnz⟩
    exact hxe (eq ▸ hxg)
  obtain ⟨g,hg,⟨z,hz,hzx⟩,_⟩ := hc {x} (singleton_nonempty x)
    ⟨y,mem_compl.mpr (by simpa using hxy)⟩
  have hxg : x ∈ g := (mem_singleton.mp hzx) ▸ hz
  exact hl ⟨x,g,hg,hxg,fun u hu' hxu => (only u hu' hxu).trans (only g hg hxg).symm⟩

theorem strictSides (uh : Uniform r H) (hc : Connected H) (hl : ¬ Leaf H)
    (hs : Split H A j) : r + 1 ≤ A.card ∧ r + 1 ≤ (Aᶜ).card := by
  obtain ⟨ha,hb⟩ := sideSizes uh hl hs
  obtain ⟨e,he,ce,_,hu⟩ := hs
  have flip (g : Finset α) : Cross Aᶜ g ↔ Cross A g := by
    simp only [Cross,mem_compl,not_not,and_comm]
  exact ⟨strictSide uh hc hl he ce hu ha,
    strictSide uh hc hl he ((flip e).mpr ce) (fun g hg h => hu g hg ((flip g).mp h)) hb⟩

theorem ceiling (uh : Uniform r H) (hc : Connected H)
    (hr : 2 ≤ r) (hh : r < Fintype.card α) (hx : ∃ n, Host r H n) :
    Host r H (max (Fintype.card α) (2 * Fintype.card α - 2*r - 2)) := by
  apply (sharp uh hc hr hh _).1.mpr
  refine ⟨le_max_left _ _, ?_⟩
  rcases (existence uh hc hr hh).mp hx with hl | ht
  · exact Or.inl hl
  by_cases hl : Leaf H
  · exact Or.inl hl
  right
  refine ⟨r+1,?_⟩
  intro i hi hir
  obtain ⟨B,hB⟩ := ht i hi hir
  obtain ⟨h1,h2⟩ := strictSides uh hc hl hB
  have h3 := card_add_card_compl B
  exact ⟨B,hB,h1,by omega⟩

end OAMD.Profile

namespace OAMD.Profile
variable {α : Type*} [DecidableEq α] [Fintype α]
variable {H : Finset (Finset α)} {A B e f : Finset α}

theorem outward_disjoint (hc : Connected H) (ha : Cross A e)
    (ua : ∀ g ∈ H, Cross A g → g = e) (ub : ∀ g ∈ H, Cross B g → g = f)
    (eb : Disjoint e B) (fa : Disjoint f A) :
    Disjoint A B := by
  rw [Finset.disjoint_left]
  intro a haA haB
  unfold Cross at ha
  rcases ha with ⟨⟨_, _, _⟩, ⟨y, _, hyA⟩⟩
  have hCne : (A ∩ B).Nonempty :=
    ⟨a, Finset.mem_inter.mpr ⟨haA, haB⟩⟩
  have hcomp : (A ∩ B)ᶜ.Nonempty := by
    refine ⟨y, ?_⟩
    simp [hyA]
  obtain ⟨g, hgH, hgCross⟩ := hc (A ∩ B) hCne hcomp
  unfold Cross at hgCross
  rcases hgCross with ⟨⟨p, hpg, hpC⟩, ⟨q, hqg, hqC⟩⟩
  have hpA : p ∈ A := (Finset.mem_inter.mp hpC).1
  have hpB : p ∈ B := (Finset.mem_inter.mp hpC).2
  by_cases hqA : q ∈ A
  · have hqB : q ∉ B := by
      intro hqB
      exact hqC (Finset.mem_inter.mpr ⟨hqA, hqB⟩)
    have hcrossB : Cross B g :=
      ⟨⟨p, hpg, hpB⟩, ⟨q, hqg, hqB⟩⟩
    have hgf : g = f := ub g hgH hcrossB
    have hpf : p ∈ f := by
      simpa [hgf] using hpg
    exact (Finset.disjoint_left.mp fa) hpf hpA
  · have hcrossA : Cross A g :=
      ⟨⟨p, hpg, hpA⟩, ⟨q, hqg, hqA⟩⟩
    have hge : g = e := ua g hgH hcrossA
    have hpe : p ∈ e := by
      simpa [hge] using hpg
    exact (Finset.disjoint_left.mp eb) hpe hpB

theorem outward_centre {r : ℕ} (hu : Uniform r H) (hl : ¬ Leaf H)
    (he : e ∈ H) (hf : f ∈ H)
    (ua : ∀ g ∈ H, Cross A g → g = e) (ub : ∀ g ∈ H, Cross B g → g = f)
    (eb : Disjoint e B) (fa : Disjoint f A)
    (different : (e ∩ A).card ≠ (f ∩ B).card) :
    r ≤ (A ∪ B)ᶜ.card := by
  let C : Finset α := (A ∪ B)ᶜ
  change r ≤ C.card
  by_contra h
  have hC : C.card < r := by omega
  have hCeq : e ∩ C = f ∩ C := by
    ext x
    constructor
    · intro hx
      rcases mem_inter.mp hx with ⟨hxe, hxC⟩
      have hxnotAB : x ∉ A ∪ B := by simpa [C] using hxC
      have hxA : x ∉ A := fun hA => hxnotAB (mem_union_left B hA)
      have hxB : x ∉ B := fun hB => hxnotAB (mem_union_right A hB)
      have hx_other : ∃ g ∈ H, x ∈ g ∧ g ≠ e := by
        by_contra hnone
        exact hl ⟨x, e, he, hxe, fun g hg hxg => by
          by_contra hne
          exact hnone ⟨g, hg, hxg, hne⟩⟩
      rcases hx_other with ⟨g, hg, hxg, hgne⟩
      have hgcard : g.card = r := hu g hg
      have hnsub : ¬ g ⊆ C := by
        intro hsub
        have : g.card ≤ C.card := card_le_card hsub
        omega
      have hy : ∃ y ∈ g, y ∉ C := by
        by_contra hnone
        apply hnsub
        intro y hyg
        by_contra hyC
        exact hnone ⟨y, hyg, hyC⟩
      rcases hy with ⟨y, hyg, hyC⟩
      have hyAB : y ∈ A ∪ B := by
        by_contra hAB
        exact hyC (by simpa [C] using hAB)
      rcases mem_union.mp hyAB with hyA | hyB
      · exfalso
        exact hgne (ua g hg ⟨⟨y, hyg, hyA⟩, ⟨x, hxg, hxA⟩⟩)
      · have hgf : g = f := ub g hg ⟨⟨y, hyg, hyB⟩, ⟨x, hxg, hxB⟩⟩
        exact mem_inter.mpr ⟨hgf ▸ hxg, hxC⟩
    · intro hx
      rcases mem_inter.mp hx with ⟨hxf, hxC⟩
      have hxnotAB : x ∉ A ∪ B := by simpa [C] using hxC
      have hxA : x ∉ A := fun hA => hxnotAB (mem_union_left B hA)
      have hxB : x ∉ B := fun hB => hxnotAB (mem_union_right A hB)
      have hx_other : ∃ g ∈ H, x ∈ g ∧ g ≠ f := by
        by_contra hnone
        exact hl ⟨x, f, hf, hxf, fun g hg hxg => by
          by_contra hne
          exact hnone ⟨g, hg, hxg, hne⟩⟩
      rcases hx_other with ⟨g, hg, hxg, hgne⟩
      have hgcard : g.card = r := hu g hg
      have hnsub : ¬ g ⊆ C := by
        intro hsub
        have : g.card ≤ C.card := card_le_card hsub
        omega
      have hy : ∃ y ∈ g, y ∉ C := by
        by_contra hnone
        apply hnsub
        intro y hyg
        by_contra hyC
        exact hnone ⟨y, hyg, hyC⟩
      rcases hy with ⟨y, hyg, hyC⟩
      have hyAB : y ∈ A ∪ B := by
        by_contra hAB
        exact hyC (by simpa [C] using hAB)
      rcases mem_union.mp hyAB with hyA | hyB
      · have hge : g = e := ua g hg ⟨⟨y, hyg, hyA⟩, ⟨x, hxg, hxA⟩⟩
        exact mem_inter.mpr ⟨hge ▸ hxg, hxC⟩
      · exfalso
        exact hgne (ub g hg ⟨⟨y, hyg, hyB⟩, ⟨x, hxg, hxB⟩⟩)
  have heC : e ∩ C = e \ A := by
    ext x
    constructor
    · intro hx
      rcases mem_inter.mp hx with ⟨hxe, hxC⟩
      have hxnotAB : x ∉ A ∪ B := by simpa [C] using hxC
      exact mem_sdiff.mpr ⟨hxe, fun hA => hxnotAB (mem_union_left B hA)⟩
    · intro hx
      rcases mem_sdiff.mp hx with ⟨hxe, hxA⟩
      have hxB : x ∉ B := fun hB => (Finset.disjoint_left.mp eb) hxe hB
      have hxC : x ∈ C := by simp [C, hxA, hxB]
      exact mem_inter.mpr ⟨hxe, hxC⟩
  have hfC : f ∩ C = f \ B := by
    ext x
    constructor
    · intro hx
      rcases mem_inter.mp hx with ⟨hxf, hxC⟩
      have hxnotAB : x ∉ A ∪ B := by simpa [C] using hxC
      exact mem_sdiff.mpr ⟨hxf, fun hB => hxnotAB (mem_union_right A hB)⟩
    · intro hx
      rcases mem_sdiff.mp hx with ⟨hxf, hxB⟩
      have hxA : x ∉ A := fun hA => (Finset.disjoint_left.mp fa) hxf hA
      have hxC : x ∈ C := by simp [C, hxA, hxB]
      exact mem_inter.mpr ⟨hxf, hxC⟩
  have hcardC : (e \ A).card = (f \ B).card := by
    rw [← heC, ← hfC, hCeq]
  have hde := card_sdiff_add_card_inter e A
  have hdf := card_sdiff_add_card_inter f B
  have hecard : e.card = r := hu e he
  have hfcard : f.card = r := hu f hf
  have hEq : (e ∩ A).card = (f ∩ B).card := by omega
  exact different hEq

theorem outward_bound {r : ℕ} (hu : Uniform r H) (hc : Connected H) (hl : ¬ Leaf H)
    (he : e ∈ H) (hf : f ∈ H) (ha : Cross A e)
    (ua : ∀ g ∈ H, Cross A g → g = e) (ub : ∀ g ∈ H, Cross B g → g = f)
    (eb : Disjoint e B) (fa : Disjoint f A)
    (different : (e ∩ A).card ≠ (f ∩ B).card) :
    A.card + B.card + r ≤ Fintype.card α := by
  have hd := outward_disjoint hc ha ua ub eb fa
  have hr := outward_centre hu hl he hf ua ub eb fa different
  have total := card_add_card_compl (A ∪ B)
  rw [card_union_of_disjoint hd] at total
  omega

theorem cut_orient (hf : f ∈ H) (ne : f ≠ e)
    (ha : Cross A e) (ua : ∀ g ∈ H, Cross A g → g = e) :
    ∃ D : Finset α, (D = A ∨ D = Aᶜ) ∧ Cross D e ∧ (∀ g ∈ H, Cross D g → g = e) ∧ Disjoint f D ∧
      ((e ∩ D).card = (e ∩ A).card ∨ (e ∩ D).card + (e ∩ A).card = e.card) := by
  have hnfa : ¬ Cross A f := by
    intro hcross
    exact ne (ua f hf hcross)
  by_cases hfi : ∃ x ∈ f, x ∈ A
  · have hfA : f ⊆ A := by
      intro x hx
      by_contra hxA
      exact hnfa ⟨hfi, ⟨x, hx, hxA⟩⟩
    refine ⟨Aᶜ, Or.inr rfl, ?_, ?_, ?_, Or.inr ?_⟩
    · simpa only [Cross, mem_compl, not_not, and_comm] using ha
    · intro g hg hcg
      apply ua g hg
      simpa only [Cross, mem_compl, not_not, and_comm] using hcg
    · rw [Finset.disjoint_left]
      intro x hxf hxAc
      exact (mem_compl.mp hxAc) (hfA hxf)
    · have hEq : e \ A = e ∩ Aᶜ := by
        ext x
        simp
      simpa [hEq] using Finset.card_sdiff_add_card_inter e A
  · refine ⟨A, Or.inl rfl, ha, ua, ?_, Or.inl rfl⟩
    rw [Finset.disjoint_left]
    intro x hxf hxA
    exact hfi ⟨x, hxf, hxA⟩

omit [Fintype α] in
theorem cut_difference (he : e ∈ H) (ha : Cross A e)
    (lt : (e ∩ A).card < (e ∩ B).card)
    (ua : ∀ g ∈ H, Cross A g → g = e) (ub : ∀ g ∈ H, Cross B g → g = e) :
    ∃ j, Split H (B \ A) j := by
  have missing : ¬ e ∩ B ⊆ e ∩ A := fun h => (not_le.mpr lt) (card_le_card h)
  obtain ⟨x,hx,hno⟩ := not_subset.mp missing
  obtain ⟨hxe,hxb⟩ := mem_inter.mp hx
  have hxa : x ∉ A := fun h => hno (mem_inter.mpr ⟨hxe,h⟩)
  obtain ⟨⟨a,hae,haa⟩,_⟩ := ha
  refine ⟨_,e,he,⟨⟨x,hxe,mem_sdiff.mpr ⟨hxb,hxa⟩⟩,⟨a,hae,fun h =>
    (mem_sdiff.mp h).2 haa⟩⟩,rfl,?_⟩
  rintro g hg ⟨⟨p,hpg,hp⟩,⟨q,hqg,hq⟩⟩
  obtain ⟨hpb,hpa⟩ := mem_sdiff.mp hp
  by_cases hqb : q ∈ B
  · have hqa : q ∈ A := by
      by_contra hn
      exact hq (mem_sdiff.mpr ⟨hqb,hn⟩)
    exact ua g hg ⟨⟨q,hqg,hqa⟩,⟨p,hpg,hpa⟩⟩
  · exact ub g hg ⟨⟨p,hpg,hpb⟩,⟨q,hqg,hqb⟩⟩

variable {r i j : ℕ}

theorem pair_below (hu : Uniform r H) (hc : Connected H) (hl : ¬ Leaf H)
    (small : Fintype.card α < 3*r+3)
    (sa : Split H A i) (sb : Split H B j) (lt : i < j) (sum : i+j < r) :
    ∃ X Y : Finset α, (X = A ∨ X = Aᶜ) ∧ (Y = B ∨ Y = Bᶜ) ∧
      Disjoint X Y ∧ X.card = r+1 ∧ Y.card = r+1 ∧ Fintype.card α = 3*r+2 := by
  have sizeA := (strictSides hu hc hl sa).1
  obtain ⟨e,he,ce,ei,ue⟩ := sa
  obtain ⟨f,hf,cf,fj,uf⟩ := sb
  have ec := hu e he
  by_cases same : e = f
  · subst f
    have flip (g : Finset α) : Cross Bᶜ g ↔ Cross B g := by
      simp only [Cross,mem_compl,not_not,and_comm]
    have ub : ∀ g ∈ H, Cross Bᶜ g → g = e := fun g hg c => uf g hg ((flip g).mp c)
    have eq : e ∩ Bᶜ = e \ B := by ext x; simp
    have left : (e ∩ A).card < (e ∩ B).card := by omega
    have right : (e ∩ A).card < (e ∩ Bᶜ).card := by
      rw [eq]
      have parts := card_sdiff_add_card_inter e B
      omega
    obtain ⟨_,s1⟩ := cut_difference he ce left ue uf
    obtain ⟨_,s2⟩ := cut_difference he ce right ue ub
    have l := (strictSides hu hc hl s1).1
    have t := (strictSides hu hc hl s2).1
    have part : (B \ A).card + (Bᶜ \ A).card = (Aᶜ).card := by
      have p : B \ A = Aᶜ ∩ B := by ext x; simp [and_comm]
      have q : Bᶜ \ A = Aᶜ \ B := by ext x; simp [and_comm]
      rw [p,q,Nat.add_comm]
      exact card_sdiff_add_card_inter _ _
    have tot := card_add_card_compl A
    omega
  · obtain ⟨X,ax,cx,ux,fx,hx⟩ := cut_orient hf (Ne.symm same) ce ue
    obtain ⟨Y,byy,cy,uy,ey,hy⟩ := cut_orient he same cf uf
    have fc := hu f hf
    have d : (e ∩ X).card ≠ (f ∩ Y).card := by omega
    have sx : Split H X (e ∩ X).card := ⟨e,he,cx,rfl,ux⟩
    have sy : Split H Y (f ∩ Y).card := ⟨f,hf,cy,rfl,uy⟩
    have bx := (strictSides hu hc hl sx).1
    have by' := (strictSides hu hc hl sy).1
    have bound := outward_bound hu hc hl he hf cx ux uy ey fx d
    exact ⟨X,Y,ax,byy,outward_disjoint hc cx ux uy ey fx,by omega,by omega,by omega⟩

theorem lower_order (hu : Uniform r H) (hc : Connected H) (hl : ¬ Leaf H)
    (hr : 4 ≤ r) (hh : r < Fintype.card α) (hx : ∃ n, Host r H n) :
    3*r+2 ≤ Fintype.card α := by
  by_contra h
  have all := ((existence hu hc (by omega) hh).mp hx).resolve_left hl
  obtain ⟨X,sx⟩ := all 1 (by omega) (by omega)
  obtain ⟨Y,sy⟩ := all 2 (by omega) (by omega)
  obtain ⟨_,_,_,_,_,_,_,eq⟩ := pair_below hu hc hl (by omega) sx sy (by omega) (by omega)
  omega

def smaller (A : Finset α) := if A.card ≤ (Aᶜ).card then A else Aᶜ

theorem unique_side {A X : Finset α} (choice : X = A ∨ X = Aᶜ)
    (gap : 2 * X.card < Fintype.card α) : smaller A = X := by
  rcases choice with hX | hX
  · rw [hX] at gap ⊢
    have hsum := card_add_card_compl A
    have hle : A.card ≤ (Aᶜ).card := by omega
    simp [smaller, hle]
  · rw [hX] at gap ⊢
    have hsum := card_add_card_compl A
    have hnot : ¬ A.card ≤ (Aᶜ).card := by omega
    simp [smaller, hnot]

theorem three_sides {A B C : Finset α} (ab : Disjoint A B) (ac : Disjoint A C)
    (bc : Disjoint B C) : A.card + B.card + C.card ≤ Fintype.card α := by
  have hABC : Disjoint (A ∪ B) C :=
    (Finset.disjoint_union_left).2 ⟨ac, bc⟩
  have hcard : A.card + B.card + C.card = (A ∪ B ∪ C).card := by
    rw [Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint ab]
  calc
    A.card + B.card + C.card = (A ∪ B ∪ C).card := hcard
    _ ≤ Fintype.card α := Finset.card_le_univ _

theorem small_pair (hu : Uniform r H) (hc : Connected H) (hl : ¬ Leaf H)
    (small : Fintype.card α < 3*r+3)
    (sa : Split H A i) (sb : Split H B j) (lt : i < j) (sum : i+j < r) :
    Disjoint (smaller A) (smaller B) ∧
      (smaller A).card = r+1 ∧ (smaller B).card = r+1 := by
  obtain ⟨X,Y,ax,byy,d,x,y,n⟩ := pair_below hu hc hl small sa sb lt sum
  rw [unique_side ax (by omega),unique_side byy (by omega)]
  exact ⟨d,x,y⟩

theorem lower_six (hu : Uniform r H) (hc : Connected H) (hl : ¬ Leaf H)
    (hr : 6 ≤ r) (hh : r < Fintype.card α) (hx : ∃ n, Host r H n) :
    3*r+3 ≤ Fintype.card α := by
  by_contra h
  have small := Nat.lt_of_not_ge h
  have all := ((existence hu hc (by omega) hh).mp hx).resolve_left hl
  obtain ⟨X,sx⟩ := all 1 (by omega) (by omega)
  obtain ⟨Y,sy⟩ := all 2 (by omega) (by omega)
  obtain ⟨Z,sz⟩ := all 3 (by omega) (by omega)
  obtain ⟨xy,x,y⟩ := small_pair hu hc hl small sx sy (by omega) (by omega)
  obtain ⟨xz,_,z⟩ := small_pair hu hc hl small sx sz (by omega) (by omega)
  have yz := (small_pair hu hc hl small sy sz (by omega) (by omega)).1
  have bound := three_sides xy xz yz
  omega

end OAMD.Profile

open Finset
namespace OAMD.Profile
variable {α : Type*} [DecidableEq α]
variable {H : Finset (Finset α)} {A B e f : Finset α} {x y : α}


def Away (H : Finset (Finset α)) (e A : Finset α) :=
  ∀ g ∈ H, Cross A g → g = e

def Same (H : Finset (Finset α)) (e : Finset α) (x y : α) :=
  ∀ A, Away H e A → (x ∈ A ↔ y ∈ A)

theorem edge_agree (hf : f ∈ H) (ne : f ≠ e) (hx : x ∈ f) (hy : y ∈ f) :
    Same H e x y := by
  intro A hA
  constructor
  · intro hxA
    by_contra hyA
    have hcross : Cross A f := ⟨⟨x, hx, hxA⟩, ⟨y, hy, hyA⟩⟩
    exact ne (hA f hf hcross)
  · intro hyA
    by_contra hxA
    have hcross : Cross A f := ⟨⟨y, hy, hyA⟩, ⟨x, hx, hxA⟩⟩
    exact ne (hA f hf hcross)

theorem restrict_away (ha : Away H e A) (hb : Away H f B) (disj : Disjoint e B) :
    Away H f (A ∩ B) := by
  intro g hg hcross
  rcases hcross with ⟨⟨x, hxg, hxAB⟩, ⟨y, hyg, hyAB⟩⟩
  have hxA : x ∈ A := (Finset.mem_inter.mp hxAB).1
  have hxB : x ∈ B := (Finset.mem_inter.mp hxAB).2
  by_cases hyA : y ∈ A
  · have hyB : y ∉ B := fun hyB => hyAB (Finset.mem_inter.mpr ⟨hyA, hyB⟩)
    exact hb g hg ⟨⟨x, hxg, hxB⟩, ⟨y, hyg, hyB⟩⟩
  · have hge : g = e := ha g hg ⟨⟨x, hxg, hxA⟩, ⟨y, hyg, hyA⟩⟩
    subst g
    exact (Finset.disjoint_left.mp disj hxg hxB).elim

omit [DecidableEq α] in
theorem same_equiv (H : Finset (Finset α)) (e : Finset α) :
    Equivalence (Same H e) := by
  constructor
  · exact fun _ _ _ => Iff.rfl
  · exact fun h A a => (h A a).symm
  · exact fun h k A a => (h A a).trans (k A a)

theorem saturated_iff : Away H e A ↔
    ∀ x y : α, Same H e x y → x ∈ A → y ∈ A := by
  constructor
  · exact fun ha _ _ rel => (rel A ha).mp
  · rintro whole g hg ⟨⟨x,hx,hxa⟩,⟨y,hy,hya⟩⟩
    by_contra ne
    exact hya (whole x y (edge_agree hg ne hx hy) hxa)

variable [Fintype α]


noncomputable def part (H : Finset (Finset α)) (e : Finset α) (x : α) : Finset α := by
  classical
  exact univ.filter (Same H e x)

omit [DecidableEq α] in
theorem part_mem : y ∈ part H e x ↔ Same H e x y := by
  classical
  simp [part]

omit [DecidableEq α] in
theorem part_eq : part H e x = part H e y ↔ Same H e x y := by
  have h := same_equiv H e
  constructor
  · intro eq
    apply part_mem.mp
    rw [eq]
    exact part_mem.mpr (h.refl y)
  · intro rel
    ext z
    rw [part_mem,part_mem]
    exact ⟨fun t => h.trans (h.symm rel) t,fun t => h.trans rel t⟩

theorem part_away (H : Finset (Finset α)) (e : Finset α) (x : α) :
    Away H e (part H e x) := by
  apply saturated_iff.mpr
  exact fun _ _ rel hy => part_mem.mpr ((same_equiv H e).trans (part_mem.mp hy) rel)

theorem part_hits (hc : Connected H) (hne : e.Nonempty) (x : α) :
    ∃ y ∈ e, Same H e x y := by
  obtain ⟨z,hz⟩ := hne
  by_cases h : z ∈ part H e x
  · exact ⟨z,hz,part_mem.mp h⟩
  obtain ⟨g,hg,cg⟩ := hc (part H e x)
    ⟨x,part_mem.mpr ((same_equiv H e).refl x)⟩ ⟨z,mem_compl.mpr h⟩
  have eq := part_away H e x g hg cg
  subst g
  obtain ⟨⟨y,hy,hyx⟩,_⟩ := cg
  exact ⟨y,hy,part_mem.mp hyx⟩

theorem away_part (rel : Same H f x y) (dis : Disjoint e (part H f x)) :
    Same H e x y := by
  intro A ha
  have r := rel _ (restrict_away ha (part_away H f x) dis)
  have hx : x ∈ part H f x := part_mem.mpr ((same_equiv H f).refl x)
  have hy : y ∈ part H f x := part_mem.mpr rel
  simpa only [mem_inter,hx,hy,and_true] using r

variable {S : Finset (Finset α)}

def Together (H S : Finset (Finset α)) (x y : α) :=
  ∀ f ∈ S, Same H f x y

omit [Fintype α] in
theorem old_one (he : e ∈ H) (fresh : e ∉ S) (hx : x ∈ e) (hy : y ∈ e) :
    Together H S x y := by
  intro f hf
  exact edge_agree he (fun h => fresh (h.symm ▸ hf)) hx hy

theorem stable (he : e ∈ H) (fresh : e ∉ S) (hz : y ∈ e)
    (sep : ¬ Together H S x y) {w : α} (old : Together H S x w) :
    Together H (insert e S) x w := by
  have exists_bad : ∃ f ∈ S, ¬ Same H f x y := by
    by_contra h
    exact sep (fun f hf => by
      by_contra no
      exact h ⟨f,hf,no⟩)
  obtain ⟨f,hf,no⟩ := exists_bad
  have dis : Disjoint e (part H f x) := by
    rw [disjoint_left]
    intro z hze hzx
    exact no ((same_equiv H f).trans (part_mem.mp hzx) (old_one he fresh hze hz f hf))
  intro g hg
  rcases mem_insert.mp hg with rfl | gs
  · exact away_part (old f hf) dis
  · exact old g gs

noncomputable def bag (H S : Finset (Finset α)) (x : α) : Finset α := by
  classical
  exact univ.filter (Together H S x)

omit [DecidableEq α] in
theorem bag_eq : bag H S x = bag H S y ↔ Together H S x y := by
  classical
  have test (a b : α) : b ∈ bag H S a ↔ Together H S a b := by simp [bag]
  constructor
  · intro eq
    apply (test x y).mp
    rw [eq]
    exact (test y y).mpr (fun f _ => (same_equiv H f).refl y)
  · intro rel
    ext z
    rw [test,test]
    constructor
    · exact fun t f hf => (same_equiv H f).trans ((same_equiv H f).symm (rel f hf)) (t f hf)
    · exact fun t f hf => (same_equiv H f).trans (rel f hf) (t f hf)

theorem incident_eq (he : e ∈ H) (sel : e ∈ S) (hx : x ∈ e) (hy : y ∈ e) :
    bag H S x = bag H S y ↔ part H e x = part H e y := by
  rw [bag_eq,part_eq]
  constructor
  · exact fun r => r e sel
  · intro r f hf
    by_cases h : e = f
    · subst f
      exact r
    exact edge_agree he h hx hy

theorem incident_count (hc : Connected H) (he : e ∈ H) (sel : e ∈ S)
    (hne : e.Nonempty) :
    (e.image (bag H S)).card = (univ.image (part H e)).card := by
  have all : univ.image (part H e) = e.image (part H e) := by
    apply Subset.antisymm
    · intro a ha
      obtain ⟨x,_,rfl⟩ := mem_image.mp ha
      obtain ⟨y,hy,r⟩ := part_hits hc hne x
      exact mem_image.mpr ⟨y,hy,(part_eq.mpr r).symm⟩
    · exact image_subset_image (subset_univ _)
  rw [all]
  let rep (b : Finset α) (hb : b ∈ e.image (bag H S)) := Classical.choose (mem_image.mp hb)
  have spec (b : Finset α) (hb : b ∈ e.image (bag H S)) :
      rep b hb ∈ e ∧ bag H S (rep b hb) = b := Classical.choose_spec (mem_image.mp hb)
  apply card_bij (fun b hb => part H e (rep b hb))
  · exact fun b hb => mem_image.mpr ⟨_,(spec b hb).1,rfl⟩
  · intro b hb c hc' eq
    exact (spec b hb).2.symm.trans (((incident_eq he sel (spec b hb).1
      (spec c hc').1).mpr eq).trans (spec c hc').2)
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    have hb := mem_image_of_mem (bag H S) hx
    exact ⟨_,hb,(incident_eq he sel (spec _ hb).1 hx).mp (spec _ hb).2⟩

end OAMD.Profile

open Finset
namespace OAMD.Profile

theorem incidence_sum {α β : Type*} [DecidableEq β]
    (E : Finset α) (B : Finset β) (F : α → Finset β)
    (sub : ∀ e ∈ E, F e ⊆ B) :
    (∑ b ∈ B, (E.filter (fun e => b ∈ F e)).card) = ∑ e ∈ E, (F e).card := by
  calc
    (∑ b ∈ B, (E.filter (fun e => b ∈ F e)).card)
        = ∑ b ∈ B, ∑ e ∈ E, if b ∈ F e then 1 else 0 := by
          simp_rw [Finset.card_filter]
    _ = ∑ e ∈ E, ∑ b ∈ B, if b ∈ F e then 1 else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ e ∈ E, (F e).card := by
          apply Finset.sum_congr rfl
          intro e he
          rw [← Finset.card_filter]
          congr 1
          ext b
          constructor
          · intro hb
            exact (Finset.mem_filter.mp hb).2
          · intro hb
            exact Finset.mem_filter.mpr ⟨sub e he hb, hb⟩

theorem refine_count {β : Type*} [DecidableEq β] (old parts next : Finset β)
    (d : β) (hd : d ∈ old) (split : next = old.erase d ∪ parts)
    (sep : Disjoint (old.erase d) parts) :
    next.card + 1 = old.card + parts.card := by
  rw [split, Finset.card_union_of_disjoint sep]
  have h := Finset.card_erase_add_one hd
  omega

variable {α : Type*} [DecidableEq α] [Fintype α]
variable {H S : Finset (Finset α)} {e : Finset α} {x y z : α}

noncomputable def groups (H S : Finset (Finset α)) := univ.image (bag H S)

omit [DecidableEq α] in
theorem group_mem : y ∈ bag H S x ↔ Together H S x y := by
  classical
  simp [bag]

omit [DecidableEq α] in
theorem group_fiber : y ∈ bag H S x ↔ bag H S y = bag H S x := by
  rw [group_mem,← bag_eq,eq_comm]

theorem group_total (H S : Finset (Finset α)) :
    (∑ b ∈ groups H S, b.card) = Fintype.card α := by
  have h := card_eq_sum_card_image (bag H S) univ
  rw [card_univ] at h
  rw [h]
  apply sum_congr rfl
  intro b hb
  obtain ⟨x,_,rfl⟩ := mem_image.mp hb
  congr 1
  ext y
  rw [group_fiber,mem_filter,and_iff_right (mem_univ _)]

theorem outside_same (he : e ∈ H) (fresh : e ∉ S) (hz : z ∈ e)
    (out : bag H S x ≠ bag H S z) :
    bag H (insert e S) x = bag H S x := by
  ext y
  rw [group_mem,group_mem]
  exact ⟨fun h f hf => h f (mem_insert_of_mem hf),
         stable he fresh hz (fun r => out (bag_eq.mpr r))⟩

theorem inside_hit (hc : Connected H) (he : e ∈ H) (fresh : e ∉ S)
    (hz : z ∈ e) (inside : bag H S x = bag H S z) :
    bag H (insert e S) x ∈ e.image (bag H (insert e S)) := by
  obtain ⟨y,hy,r⟩ := part_hits hc ⟨z,hz⟩ x
  refine mem_image.mpr ⟨y,hy,?_⟩
  symm
  apply bag_eq.mpr
  intro f hf
  rcases mem_insert.mp hf with rfl | hs
  · exact r
  · exact (same_equiv H f).trans ((bag_eq.mp inside) f hs)
      (old_one he fresh hz hy f hs)

theorem replace_one (hc : Connected H) (he : e ∈ H) (fresh : e ∉ S) (hz : z ∈ e) :
    groups H (insert e S) = (groups H S).erase (bag H S z) ∪
      e.image (bag H (insert e S)) ∧
    Disjoint ((groups H S).erase (bag H S z)) (e.image (bag H (insert e S))) := by
  constructor
  · ext b
    rw [mem_union]
    constructor
    · intro hb
      obtain ⟨x,_,rfl⟩ := mem_image.mp hb
      by_cases hx : bag H S x = bag H S z
      · exact Or.inr (inside_hit hc he fresh hz hx)
      · left
        rw [outside_same he fresh hz hx]
        exact mem_erase.mpr ⟨hx,mem_image_of_mem _ (mem_univ x)⟩
    · rintro (a|a)
      · obtain ⟨ne,hb⟩ := mem_erase.mp a
        obtain ⟨x,_,rfl⟩ := mem_image.mp hb
        exact mem_image.mpr ⟨x,mem_univ _,outside_same he fresh hz ne⟩
      · exact image_subset_image (subset_univ _) a
  · rw [disjoint_left]
    intro b hb hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨ne,old⟩ := mem_erase.mp hb
    obtain ⟨y,_,eq⟩ := mem_image.mp old
    have xm : x ∈ bag H S y := by
      rw [eq,group_fiber]
    exact ne (eq.symm.trans ((group_fiber.mp xm).symm.trans
      (bag_eq.mpr (old_one he fresh hx hz))))

theorem degree_sum [Nonempty α] (hc : Connected H)
    (sub : S ⊆ H) (pos : ∀ e ∈ S, e.Nonempty) :
    (groups H S).card + S.card = 1 + ∑ e ∈ S, (univ.image (part H e)).card := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨x⟩ := ‹Nonempty α›
    have unique : groups H ∅ = {bag H ∅ x} := by
      ext b
      rw [mem_singleton]
      constructor
      · intro hb
        obtain ⟨y,_,rfl⟩ := mem_image.mp hb
        apply bag_eq.mpr
        simp [Together]
      · rintro rfl
        exact mem_image_of_mem _ (mem_univ x)
    simp [unique]
  | @insert e S fresh ih =>
    have he := sub (mem_insert_self e S)
    have ne := pos e (mem_insert_self e S)
    obtain ⟨z,hz⟩ := ne
    have step := ih (fun _ h => sub (mem_insert_of_mem h))
      (fun g h => pos g (mem_insert_of_mem h))
    obtain ⟨eq,sep⟩ := replace_one hc he fresh hz
    have old : bag H S z ∈ groups H S := mem_image_of_mem _ (mem_univ z)
    have sizes := refine_count _ _ _ _ old eq sep
    rw [incident_count hc he (mem_insert_self e S) ⟨z,hz⟩] at sizes
    rw [card_insert_of_notMem fresh,sum_insert fresh]
    omega

theorem incidence_identity [Nonempty α] (hc : Connected H)
    (sub : S ⊆ H) (pos : ∀ e ∈ S, e.Nonempty) :
    (groups H S).card + S.card =
      1 + ∑ b ∈ groups H S, (S.filter (fun e => b ∈ e.image (bag H S))).card := by
  have h := incidence_sum S (groups H S) (fun e => e.image (bag H S))
    (fun _ _ => image_subset_image (subset_univ _))
  rw [h,degree_sum hc sub pos]
  congr 1
  exact sum_congr rfl (fun e he => (incident_count hc (sub he) he (pos e he)).symm)

end OAMD.Profile

open Finset
namespace OAMD.Profile

theorem shared_count {β : Type*} (B : Finset β) (f : β → ℕ) :
    (B.filter (fun b => 1 ≤ f b)).card + (B.filter (fun b => 2 ≤ f b)).card ≤
      ∑ b ∈ B, f b := by
  classical
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  induction B using Finset.induction_on with
  | empty =>
      simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have hpoint :
          (if 1 ≤ f a then (1 : ℕ) else 0) +
            (if 2 ≤ f a then (1 : ℕ) else 0) ≤ f a := by
        by_cases h1 : 1 ≤ f a
        · by_cases h2 : 2 ≤ f a
          · simp only [ite_eq_left h1, ite_eq_left h2]
            omega
          · simp only [ite_eq_left h1, ite_eq_right h2]
            omega
        · have h2 : ¬ 2 ≤ f a := by omega
          simp only [ite_eq_right h1, ite_eq_right h2]
          omega
      omega

variable {α : Type*} [DecidableEq α] [Fintype α]
variable {H S T : Finset (Finset α)} {x y : α}

noncomputable def touches (H S T : Finset (Finset α)) (b : Finset α) :=
  (T.filter (fun e => b ∈ e.image (bag H S))).card

theorem group_hits (hc : Connected H) (ht : T.Nonempty)
    (pos : ∀ e ∈ T, e.Nonempty) (x : α) :
    ∃ e ∈ T, ∃ y ∈ e, bag H T y = bag H T x := by
  obtain ⟨e,he⟩ := ht
  obtain ⟨y,hy⟩ := pos e he
  by_cases eq : bag H T y = bag H T x
  · exact ⟨e,he,y,hy,eq⟩
  have xin : x ∈ bag H T x := group_fiber.mpr rfl
  have yout : y ∈ (bag H T x)ᶜ := mem_compl.mpr (fun h => eq (group_fiber.mp h))
  obtain ⟨g,hg,⟨a,ha,hin⟩,⟨b,hb,hout⟩⟩ :=
    hc (bag H T x) ⟨x,xin⟩ ⟨y,yout⟩
  have sel : g ∈ T := by
    by_contra hn
    have eqa : bag H T a = bag H T b := bag_eq.mpr (old_one hg hn ha hb)
    exact hout (group_fiber.mpr (eqa.symm.trans (group_fiber.mp hin)))
  exact ⟨g,sel,a,ha,group_fiber.mp hin⟩

theorem positive_count (hc : Connected H) (ht : T.Nonempty)
    (pos : ∀ e ∈ T, e.Nonempty) (sub : T ⊆ S) :
    (groups H T).card ≤ ((groups H S).filter (fun b => 1 ≤ touches H S T b)).card := by
  classical
  have reps (b : Finset α) (hb : b ∈ groups H T) :
      ∃ y, bag H T y = b ∧ ∃ e ∈ T, y ∈ e := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hb
    obtain ⟨e,he,y,hy,eq⟩ := group_hits hc ht pos x
    exact ⟨y,eq,e,he,hy⟩
  let rep (b : Finset α) : α :=
    if h : b ∈ groups H T then Classical.choose (reps b h) else Classical.choice
      (show Nonempty α from by
        obtain ⟨e,he⟩ := ht
        obtain ⟨x,_⟩ := pos e he
        exact ⟨x⟩)
  have spec (b : Finset α) (hb : b ∈ groups H T) :
      bag H T (rep b) = b ∧ ∃ e ∈ T, rep b ∈ e := by
    simp only [rep,dite_eq_left hb]
    exact Classical.choose_spec (reps b hb)
  apply card_le_card_of_injOn (fun b => bag H S (rep b))
  · intro b hb
    obtain ⟨e,he,hy⟩ := (spec b hb).2
    apply mem_filter.mpr
    refine ⟨mem_image_of_mem _ (mem_univ _),?_⟩
    exact card_pos.mpr ⟨e,mem_filter.mpr ⟨he,mem_image_of_mem _ hy⟩⟩
  · intro a ha b hb eq
    have fine : Together H S (rep a) (rep b) := bag_eq.mp eq
    have coarse : bag H T (rep a) = bag H T (rep b) :=
      bag_eq.mpr (fun f hf => fine f (sub hf))
    exact (spec a ha).1.symm.trans (coarse.trans (spec b hb).1)

theorem shared_bound [Nonempty α] (hc : Connected H)
    (sub : S ⊆ H) (incl : T ⊆ S) (pos : ∀ e ∈ T, e.Nonempty) :
    ((groups H S).filter (fun b => 2 ≤ touches H S T b)).card ≤ T.card - 1 := by
  rcases T.eq_empty_or_nonempty with rfl|ht
  · simp [touches]
  have cap := shared_count (groups H S) (touches H S T)
  have many := positive_count hc ht pos incl
  have count : (∑ b ∈ groups H S, touches H S T b) =
      ∑ e ∈ T, (univ.image (part H e)).card := by
    have total := incidence_sum T (groups H S) (fun e => e.image (bag H S))
      (fun _ _ => image_subset_image (subset_univ _))
    exact total.trans (sum_congr rfl (fun e he =>
      incident_count hc (sub (incl he)) (incl he) (pos e he)))
  have identity := degree_sum hc (Subset.trans incl sub) pos
  omega

end OAMD.Profile

open Finset
namespace OAMD.Profile

theorem pair_exhaust {β : Type*} [DecidableEq β] {B : Finset β} {x y z : β}
    (small : B.card ≤ 2) (hx : x ∈ B) (hy : y ∈ B) (ne : x ≠ y) (hz : z ∈ B) :
    z = x ∨ z = y := by
  by_cases hzx : z = x
  · exact Or.inl hzx
  · by_cases hzy : z = y
    · exact Or.inr hzy
    · have hx' : x ∈ B.erase z := Finset.mem_erase.mpr ⟨Ne.symm hzx, hx⟩
      have hy' : y ∈ B.erase z := Finset.mem_erase.mpr ⟨Ne.symm hzy, hy⟩
      have hcardle : (B.erase z).card ≤ 1 := by
        have hle : (B.erase z).card + 1 ≤ 1 + 1 := by
          rw [Finset.card_erase_add_one hz]
          simpa using small
        exact Nat.le_of_succ_le_succ hle
      have hxy : x = y := Finset.card_le_one.mp hcardle x hx' y hy'
      exact (ne hxy).elim

theorem cut_flip {β : Type*} [DecidableEq β] {e A D : Finset β}
    (flip : e ∩ A = D ∨ e ∩ A = e \ D) (sub : D ⊆ e) :
    min (e ∩ A).card (e.card - (e ∩ A).card) =
      min D.card (e.card - D.card) := by
  have hS : e ∩ A ⊆ e := by
    intro x hx
    exact (Finset.mem_inter.mp hx).1
  rw [← Finset.card_sdiff_of_subset hS, ← Finset.card_sdiff_of_subset sub]
  rcases flip with h | h
  · rw [h]
  · have hcomp : e \ (e \ D) = D := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxe, hxnot⟩
        by_contra hxD
        exact hxnot (Finset.mem_sdiff.mpr ⟨hxe, hxD⟩)
      · intro hxD
        exact Finset.mem_sdiff.mpr
          ⟨sub hxD, fun hx => (Finset.mem_sdiff.mp hx).2 hxD⟩
    rw [h, hcomp]
    exact Nat.min_comm _ _

variable {α : Type*} [DecidableEq α] [Fintype α]
variable {H S : Finset (Finset α)} {e f A D : Finset α} {x : α} {r j : ℕ}

def Offers (H : Finset (Finset α)) (e : Finset α) (j : ℕ) :=
  ∃ A, Cross A e ∧ Away H e A ∧
    min (e ∩ A).card (e.card - (e ∩ A).card) = j

def PrivateTypes (H S : Finset (Finset α)) :=
  ∀ e ∈ S, ∃ j, Offers H e j ∧ ∀ f ∈ S, Offers H f j → f = e

noncomputable def near (H S : Finset (Finset α)) (D : Finset α) :=
  S.filter (fun e => D ∈ e.image (bag H S))

noncomputable def branches (H S : Finset (Finset α)) :=
  S.filter (fun e => 3 ≤ (univ.image (part H e)).card)

theorem all_near (hu : ∀ e ∈ H, e.card = r) (small : D.card < r)
    (dx : bag H S x = D) (he : e ∈ H) (xe : x ∈ e) :
    e ∈ near H S D := by
  refine mem_filter.mpr ⟨?_,mem_image.mpr ⟨x,xe,dx⟩⟩
  by_contra h
  have sub : e ⊆ D := by
    intro y hy
    have eq := bag_eq.mpr (old_one he h hy xe)
    rw [← dx]
    exact group_fiber.mpr eq
  have bound := card_le_card sub
  rw [hu e he] at bound
  omega

theorem small_inside (sub : S ⊆ H) (hc : Connected H) (hu : ∀ e ∈ H, e.card = r)
    (hl : ¬ ∃ v : α, ∃ g ∈ H, v ∈ g ∧ ∀ f ∈ H, v ∈ f → f = g)
    (hd : D ∈ groups H S) (small : D.card < r) (two : (near H S D).card = 2)
    (he : e ∈ near H S D) : D ⊆ e := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp hd
  intro x hx
  have dx := group_fiber.mp hx
  have sz : (bag H S z).card < e.card := by
    rw [hu e (sub (mem_filter.mp he).1)]
    exact small
  obtain ⟨y,_,hyout⟩ := exists_mem_notMem_of_card_lt_card sz
  have outside : y ∈ ({x} : Finset α)ᶜ := by
    simp only [mem_compl,mem_singleton]
    exact fun h => hyout (h.symm ▸ hx)
  obtain ⟨g,hg,⟨w,hw,wx⟩,_⟩ := hc {x} (singleton_nonempty x) ⟨y,outside⟩
  have xg : x ∈ g := (mem_singleton.mp wx) ▸ hw
  by_contra no
  apply hl
  refine ⟨x,g,hg,xg,?_⟩
  intro f hf xf
  have ng := all_near hu small dx hg xg
  have nf := all_near hu small dx hf xf
  have ne : g ≠ e := fun h => no (h ▸ xg)
  exact (pair_exhaust two.le ng he ne nf).resolve_right (fun h => no (h ▸ xf))

theorem private_branch (sub : S ⊆ H) (priv : PrivateTypes H S)
    (he : e ∈ S) (hf : f ∈ S) (ne : e ≠ f)
    (de : D ⊆ e) (df : D ⊆ f) (sameSize : f.card = e.card) (dx : bag H S x = D)
    (small : D.card < f.card) :
    3 ≤ (univ.image (part H e)).card := by
  have xd : x ∈ D := by rw [← dx]; exact group_fiber.mpr rfl
  have fiber (g : Finset α) (hg : g ∈ S) (dg : D ⊆ g) :
      g ∩ part H g x = D := by
    ext y
    constructor
    · intro hy
      obtain ⟨yg,yp⟩ := mem_inter.mp hy
      have eq := (incident_eq (sub hg) hg (dg xd) yg).mpr (part_eq.mpr (part_mem.mp yp))
      rw [← dx]
      exact group_fiber.mpr eq.symm
    · intro hy
      refine mem_inter.mpr ⟨dg hy,part_mem.mpr (part_eq.mp ?_)⟩
      apply (incident_eq (sub hg) hg (dg xd) (dg hy)).mp
      rw [← dx] at hy
      exact (group_fiber.mp hy).symm
  obtain ⟨j,⟨A,⟨⟨u,_,ua⟩,⟨v,_,va⟩⟩,away,val⟩,uniq⟩ := priv e he
  by_contra notbig
  have atmost : (univ.image (part H e)).card ≤ 2 := by omega
  have sep : part H e u ≠ part H e v :=
    fun h => va (((part_eq.mp h) A away).mp ua)
  have dich (y : α) : part H e y = part H e u ∨ part H e y = part H e v :=
    pair_exhaust atmost (mem_image_of_mem _ (mem_univ u))
      (mem_image_of_mem _ (mem_univ v)) sep (mem_image_of_mem _ (mem_univ y))
  have side (y : α) : y ∈ A ↔ part H e y = part H e u :=
    ⟨fun h => (dich y).resolve_right (fun eq => va (((part_eq.mp eq) A away).mp h)),
     fun eq => ((part_eq.mp eq) A away).mpr ua⟩
  have flip : e ∩ A = D ∨ e ∩ A = e \ D := by
    have ed := fiber e he de
    rcases dich x with xu|xv
    · left
      rw [← ed]
      ext y
      rw [mem_inter,mem_inter,side,part_mem,← part_eq,xu,
        show part H e u = part H e y ↔ part H e y = part H e u from eq_comm]
    · right
      rw [← ed]
      ext y
      rw [mem_inter,mem_sdiff,mem_inter,side,part_mem,← part_eq,xv]
      have alt := dich y
      have sides : part H e y = part H e u ↔ part H e v ≠ part H e y := by
        constructor
        · exact fun h k => sep (k.trans h).symm
        · exact fun h => alt.resolve_right (Ne.symm h)
      rw [sides]
      simp only [ne_eq]
      tauto
  have same := cut_flip flip de
  have fd := fiber f hf df
  have cd : Cross (part H f x) f := by
    obtain ⟨y,hy,out⟩ := exists_mem_notMem_of_card_lt_card small
    refine ⟨⟨x,df xd,part_mem.mpr ((same_equiv H f).refl x)⟩,y,hy,?_⟩
    exact fun h => out (fd ▸ (mem_inter.mpr ⟨hy,h⟩ : y ∈ f ∩ part H f x))
  apply ne
  symm
  apply uniq f hf
  refine ⟨part H f x,cd,part_away H f x,?_⟩
  rw [fd,← val,same,sameSize]

theorem small_two (hc : Connected H) (sub : S ⊆ H) (priv : PrivateTypes H S)
    (hu : ∀ e ∈ H, e.card = r)
    (hl : ¬ ∃ v : α, ∃ g ∈ H, v ∈ g ∧ ∀ f ∈ H, v ∈ f → f = g)
    (hd : D ∈ groups H S) (small : D.card < r) (two : touches H S S D = 2) :
    2 ≤ touches H S (branches H S) D := by
  change (near H S D).card = 2 at two
  change 2 ≤ ((branches H S).filter (fun e => D ∈ e.image (bag H S))).card
  rw [← two]
  apply card_le_card
  intro e he
  obtain ⟨f,hf,ne⟩ := exists_mem_ne (show 1 < (near H S D).card by omega) e
  have se := (mem_filter.mp he).1
  have sf := (mem_filter.mp hf).1
  have de := small_inside sub hc hu hl hd small two he
  have df := small_inside sub hc hu hl hd small two hf
  obtain ⟨x,_,dx⟩ := mem_image.mp ((mem_filter.mp he).2)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨se,private_branch sub priv se sf ne.symm de df
    ((hu f (sub sf)).trans (hu e (sub se)).symm) dx (by rw [hu f (sub sf)]; exact small)⟩,
    (mem_filter.mp he).2⟩

theorem small_bound [Nonempty α] (hc : Connected H) (sub : S ⊆ H)
    (priv : PrivateTypes H S) (hu : ∀ e ∈ H, e.card = r)
    (hl : ¬ ∃ v : α, ∃ g ∈ H, v ∈ g ∧ ∀ f ∈ H, v ∈ f → f = g) :
    ((groups H S).filter (fun D => D.card < r ∧ touches H S S D = 2)).card ≤
      (branches H S).card - 1 := by
  have incl : branches H S ⊆ S := filter_subset _ _
  have pos : ∀ e ∈ branches H S, e.Nonempty := by
    intro e he
    obtain ⟨_,⟨_,⟨⟨x,hx,_⟩,_⟩,_⟩,_⟩ := priv e (incl he)
    exact ⟨x,hx⟩
  refine le_trans (card_le_card ?_) (shared_bound hc sub incl pos)
  intro D hD
  obtain ⟨hd,small,two⟩ := mem_filter.mp hD
  exact mem_filter.mpr ⟨hd,small_two hc sub priv hu hl hd small two⟩

end OAMD.Profile

open Finset
namespace OAMD.Profile

theorem minimum_cover {β : Type*} (H : Finset β) (J : Finset ℕ) (R : β → ℕ → Prop)
    (full : ∀ j ∈ J, ∃ e ∈ H, R e j) :
    ∃ S ⊆ H, (∀ j ∈ J, ∃ e ∈ S, R e j) ∧
      ∀ U ⊆ H, (∀ j ∈ J, ∃ e ∈ U, R e j) → S.card ≤ U.card := by
  classical
  let P : ℕ → Prop := fun n =>
    ∃ S ⊆ H, S.card = n ∧ ∀ j ∈ J, ∃ e ∈ S, R e j
  have hP : ∃ n, P n :=
    ⟨H.card, H, by intro x hx; exact hx, rfl, full⟩
  obtain ⟨S, hSH, hScard, hcover⟩ := Nat.find_spec hP
  refine ⟨S, hSH, hcover, ?_⟩
  intro U hUH hUcover
  have hPU : P U.card := ⟨U, hUH, rfl, hUcover⟩
  have hle : Nat.find hP ≤ U.card := Nat.find_min' hP hPU
  rw [hScard]
  exact hle

theorem cover_sum {β : Type*} (S : Finset β) (J : Finset ℕ) (U : β → Finset ℕ)
    (cap : β → ℕ) (full : ∀ j ∈ J, ∃ e ∈ S, j ∈ U e)
    (bound : ∀ e ∈ S, (U e).card ≤ cap e) :
    J.card ≤ ∑ e ∈ S, cap e := by
  classical
  have sum_mono : ∀ (T : Finset β) (f g : β → ℕ),
      (∀ x ∈ T, f x ≤ g x) → ∑ x ∈ T, f x ≤ ∑ x ∈ T, g x := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        intro f g hfg
        simp
    | insert a T ha ih =>
        intro f g hfg
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact Nat.add_le_add (hfg a (Finset.mem_insert_self a T))
          (ih f g (fun x hx => hfg x (Finset.mem_insert_of_mem hx)))
  have hsub : J ⊆ S.biUnion (fun e => J.filter (fun j => j ∈ U e)) := by
    intro j hj
    obtain ⟨e, heS, hje⟩ := full j hj
    exact Finset.mem_biUnion.mpr
      ⟨e, heS, Finset.mem_filter.mpr ⟨hj, hje⟩⟩
  have h1 : J.card ≤
      (S.biUnion (fun e => J.filter (fun j => j ∈ U e))).card :=
    Finset.card_le_card hsub
  have h2 : (S.biUnion (fun e => J.filter (fun j => j ∈ U e))).card ≤
      ∑ e ∈ S, (J.filter (fun j => j ∈ U e)).card :=
    Finset.card_biUnion_le
  have h3 : ∑ e ∈ S, (J.filter (fun j => j ∈ U e)).card ≤
      ∑ e ∈ S, cap e := by
    apply sum_mono
    intro e he
    have hfilter : (J.filter (fun j => j ∈ U e)).card ≤ (U e).card := by
      apply Finset.card_le_card
      intro j hj
      exact (Finset.mem_filter.mp hj).2
    exact le_trans hfilter (bound e he)
  exact le_trans h1 (le_trans h2 h3)

variable {α : Type*} [DecidableEq α] [Fintype α]
variable {H S : Finset (Finset α)} {e A : Finset α} {r j : ℕ}

def Covers (H S : Finset (Finset α)) (J : Finset ℕ) :=
  ∀ j ∈ J, ∃ e ∈ S, Offers H e j

omit [Fintype α] in
theorem choose_private (J : Finset ℕ) (full : Covers H H J) :
    ∃ S ⊆ H, Covers H S J ∧ PrivateTypes H S ∧
      ∀ U ⊆ H, Covers H U J → S.card ≤ U.card := by
  obtain ⟨S,sub,cov,least⟩ := minimum_cover H J (Offers H) full
  refine ⟨S,sub,cov,?_,least⟩
  intro e he
  by_contra bad
  have smaller : Covers H (S.erase e) J := by
    intro j hj
    obtain ⟨f,hf,ofr⟩ := cov j hj
    by_contra no
    have only (g : Finset α) (hg : g ∈ S) (h : Offers H g j) : g = e := by
      by_contra ne
      exact no ⟨g,mem_erase.mpr ⟨ne,hg⟩,h⟩
    exact bad ⟨j,(only f hf ofr) ▸ ofr,only⟩
  have lo := least (S.erase e) (fun _ h => sub (mem_erase.mp h).2) smaller
  have eq := card_erase_add_one he
  omega

theorem separates (ho : Offers H e j) :
    e.Nonempty ∧ 2 ≤ (univ.image (part H e)).card := by
  obtain ⟨A,⟨⟨x,hx,xa⟩,⟨y,_,ya⟩⟩,ha,_⟩ := ho
  refine ⟨⟨x,hx⟩,one_lt_card.mpr ⟨_,mem_image_of_mem _ (mem_univ x),
    _,mem_image_of_mem _ (mem_univ y),?_⟩⟩
  exact fun eq => ya (((part_eq.mp eq) A ha).mp xa)

noncomputable def codes (H : Finset (Finset α)) (e : Finset α) (x : α) :=
  (((univ.image (part H e)).erase (part H e x)).powerset).erase ∅

noncomputable def readCode (H : Finset (Finset α)) (e : Finset α)
    (C : Finset (Finset α)) :=
  let m := (e.filter (fun y => part H e y ∈ C)).card
  min m (e.card - m)

theorem encode_offer (ho : Offers H e j) (x : α) :
    j ∈ (codes H e x).image (readCode H e) := by
  obtain ⟨A,⟨⟨a,_,ha⟩,⟨b,_,hb⟩⟩,away,rfl⟩ := ho
  let B := if x ∈ A then Aᶜ else A
  have out : x ∉ B := by by_cases h : x ∈ A <;> simp [B,h]
  have ne : B.Nonempty := by
    by_cases h : x ∈ A
    · exact ⟨b,by simp [B,h,hb]⟩
    · exact ⟨a,by simp [B,h,ha]⟩
  have eq (y z : α) (p : part H e y = part H e z) : y ∈ B ↔ z ∈ B := by
    have same := part_eq.mp p A away
    by_cases h : x ∈ A
    · simp [B,h,same]
    · simp [B,h,same]
  let C := B.image (part H e)
  have rep (y : α) : part H e y ∈ C ↔ y ∈ B := by
    constructor
    · intro h
      obtain ⟨z,hz,p⟩ := mem_image.mp h
      exact (eq z y p).mp hz
    · exact fun h => mem_image_of_mem _ h
  have hc : C ∈ codes H e x := by
    refine mem_erase.mpr ⟨(ne.image _).ne_empty,mem_powerset.mpr ?_⟩
    intro c h
    exact mem_erase.mpr ⟨fun p => out ((rep x).mp (p ▸ h)),image_subset_image (subset_univ B) h⟩
  refine mem_image.mpr ⟨C,hc,?_⟩
  have back : e.filter (fun y => part H e y ∈ C) = e ∩ B := by
    ext y
    rw [mem_filter,rep,mem_inter]
  have flip : e ∩ B = e ∩ A ∨ e ∩ B = e \ (e ∩ A) := by
    by_cases h : x ∈ A
    · right
      ext y
      simp only [B,ite_eq_left h,mem_inter,mem_compl,mem_sdiff]
      tauto
    · left
      simp [B,h]
  simp only [readCode,back]
  exact cut_flip flip (inter_subset_left)

theorem capacity (H : Finset (Finset α)) (e : Finset α) (x : α) :
    ((codes H e x).image (readCode H e)).card ≤
      2^((univ.image (part H e)).card - 1) - 1 := by
  refine le_trans card_image_le ?_
  have hx := mem_image_of_mem (part H e) (mem_univ x)
  unfold codes
  rw [card_erase_of_mem (mem_powerset.mpr (empty_subset _)),card_powerset,card_erase_of_mem hx]

theorem cover_capacity (J : Finset ℕ) (full : Covers H S J) :
    J.card ≤ ∑ e ∈ S, (2^((univ.image (part H e)).card - 1) - 1) := by
  rcases J.eq_empty_or_nonempty with rfl|hj
  · simp
  obtain ⟨j,hj⟩ := hj
  obtain ⟨e,_,ho⟩ := full j hj
  obtain ⟨x,_⟩ := (separates ho).1
  apply cover_sum S J (fun f => (codes H f x).image (readCode H f))
  · intro i hi
    obtain ⟨f,hf,offer⟩ := full i hi
    exact ⟨f,hf,encode_offer offer x⟩
  · exact fun f _ => capacity H f x

theorem split_selection (hu : ∀ e ∈ H, e.card = r)
    (every : ∀ j : ℕ, 1 ≤ j → j ≤ r/2 → ∃ e ∈ H,
      ∃ A, Cross A e ∧ Away H e A ∧ (e ∩ A).card = j) :
    ∃ S ⊆ H, (∀ j : ℕ, 1 ≤ j → j ≤ r/2 → ∃ e ∈ S, Offers H e j) ∧
      PrivateTypes H S ∧
      (∀ e ∈ S, e.Nonempty ∧ 2 ≤ (univ.image (part H e)).card) ∧
      (∀ U ⊆ H, (∀ j : ℕ, 1 ≤ j → j ≤ r/2 → ∃ e ∈ U, Offers H e j) → S.card ≤ U.card) ∧
      r/2 ≤ ∑ e ∈ S, (2^((univ.image (part H e)).card - 1) - 1) := by
  let J := (range (r/2)).image Nat.succ
  have mem (j : ℕ) : j ∈ J ↔ 1 ≤ j ∧ j ≤ r/2 := by
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have := mem_range.mp hi
      omega
    · intro h
      exact mem_image.mpr ⟨j-1,mem_range.mpr (by omega),by omega⟩
  have full : Covers H H J := by
    intro j hj
    obtain ⟨lo,hi⟩ := (mem j).mp hj
    obtain ⟨e,he,A,c,a,size⟩ := every j lo hi
    refine ⟨e,he,A,c,a,?_⟩
    rw [hu e he,size]
    omega
  obtain ⟨S,sub,cov,priv,least⟩ := choose_private J full
  refine ⟨S,sub,fun j lo hi => cov j ((mem j).mpr ⟨lo,hi⟩),priv,?_,?_,?_⟩
  · intro e he
    obtain ⟨_,ho,_⟩ := priv e he
    exact separates ho
  · intro U su c
    exact least U su (fun j hj => c j ((mem j).mp hj).1 ((mem j).mp hj).2)
  · have bound := cover_capacity J cov
    have size : J.card = r/2 := by
      rw [show J = (range (r/2)).image Nat.succ from rfl,card_image_of_injective _ Nat.succ_injective,
        card_range]
    rwa [size] at bound

end OAMD.Profile

open Finset
namespace OAMD.Profile

theorem size_budget {β : Type*} (B : Finset β) (size deg : β → ℕ) (r : ℕ)
    (bound : ∀ D ∈ B, deg D = 1 → r+1 ≤ size D) :
    (B.filter (fun D => deg D = 1)).card * (r+1) +
    (B.filter (fun D => r ≤ size D ∧ deg D = 2)).card * r ≤
      ∑ D ∈ B, size D := by
  classical
  revert bound
  induction B using Finset.induction_on with
  | empty =>
      intro bound
      simp
  | insert a s ha ih =>
      intro bound
      have hbound_s : ∀ D ∈ s, deg D = 1 → r + 1 ≤ size D := by
        intro D hD hdeg
        exact bound D (by simp [hD]) hdeg
      have hih := ih hbound_s
      simp only [Finset.card_filter] at hih ⊢
      simp only [Finset.sum_insert ha, Nat.add_mul] at hih ⊢
      have ha_bound : deg a = 1 → r + 1 ≤ size a :=
        bound a (by simp)
      by_cases hp : deg a = 1
      · by_cases hq : r ≤ size a ∧ deg a = 2
        · simp only [ite_eq_left hp, ite_eq_left hq, one_mul]
          rcases hq with ⟨_, hd2⟩
          omega
        · simp only [ite_eq_left hp, ite_eq_right hq, Nat.zero_mul, one_mul, zero_add]
          have hle := ha_bound hp
          omega
      · by_cases hq : r ≤ size a ∧ deg a = 2
        · simp only [ite_eq_right hp, ite_eq_left hq, Nat.zero_mul, one_mul, zero_add]
          have hle := hq.1
          omega
        · simp only [ite_eq_right hp, ite_eq_right hq, Nat.zero_mul, zero_add]
          omega
end OAMD.Profile

open Finset
namespace OAMD.Profile
variable {α : Type*} [DecidableEq α] [Fintype α]
variable {H S : Finset (Finset α)} {e D : Finset α} {r : ℕ}

theorem leaf_weight (hu : Uniform r H) (hc : Connected H) (hl : ¬ Leaf H)
    (sub : S ⊆ H) (priv : PrivateTypes H S) (hd : D ∈ groups H S)
    (one : touches H S S D = 1) : r+1 ≤ D.card := by
  change (near H S D).card = 1 at one
  obtain ⟨e,he⟩ := card_eq_one.mp one
  have inc : e ∈ near H S D := he.symm ▸ mem_singleton_self e
  have se := (mem_filter.mp inc).1
  obtain ⟨x,hx,dx⟩ := mem_image.mp (mem_filter.mp inc).2
  have crossing : Cross D e := by
    have inside : x ∈ D := by rw [← dx]; exact group_fiber.mpr rfl
    refine ⟨⟨x,hx,inside⟩,?_⟩
    obtain ⟨j,offer,_⟩ := priv e se
    have many := (separates offer).2
    rw [← incident_count hc (sub se) se ⟨x,hx⟩] at many
    obtain ⟨B,hB,diff⟩ := exists_mem_ne many D
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hB
    refine ⟨y,hy,?_⟩
    rw [← dx]
    exact fun h => diff ((group_fiber.mp h).trans dx)
  have sole : Away H e D := by
    intro f hf cf
    obtain ⟨z,_,dz⟩ := mem_image.mp hd
    obtain ⟨⟨u,uf,ud⟩,⟨v,vf,vd⟩⟩ := cf
    rw [← dz] at ud vd
    have sf : f ∈ S := by
      by_contra no
      exact vd (group_fiber.mpr ((bag_eq.mpr (old_one hf no vf uf)).trans (group_fiber.mp ud)))
    have fn : f ∈ near H S D := mem_filter.mpr ⟨sf,
      mem_image.mpr ⟨u,uf,(group_fiber.mp ud).trans dz⟩⟩
    rw [he] at fn
    exact mem_singleton.mp fn
  exact (strictSides hu hc hl (j:=(e ∩ D).card) ⟨e,sub se,crossing,rfl,sole⟩).1

theorem positive_touches (hc : Connected H) (sel : S.Nonempty)
    (pos : ∀ e ∈ S, e.Nonempty) (hd : D ∈ groups H S) :
    1 ≤ touches H S S D := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hd
  obtain ⟨e,he,y,hy,dy⟩ := group_hits hc sel pos x
  exact card_pos.mpr ⟨e,mem_filter.mpr ⟨he,mem_image.mpr ⟨y,hy,dy⟩⟩⟩

theorem host_weights (hu : Uniform r H) (hc : Connected H) (hl : ¬ Leaf H)
    (hr : 2 ≤ r) (hh : r < Fintype.card α) (host : ∃ n, Host r H n) :
    ∃ S ⊆ H, S.Nonempty ∧ PrivateTypes H S ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ r/2 → ∃ e ∈ S, Offers H e j) ∧
      (∀ e ∈ S, e.Nonempty ∧ 2 ≤ (univ.image (part H e)).card) ∧
      r/2 ≤ (∑ e ∈ S, (2^((univ.image (part H e)).card - 1) - 1)) ∧
      (∀ D ∈ groups H S, 1 ≤ touches H S S D ∧
        (touches H S S D = 1 → r+1 ≤ D.card)) ∧
      ((groups H S).filter (fun D => D.card < r ∧ touches H S S D = 2)).card ≤
        (branches H S).card - 1 ∧
      ((groups H S).filter (fun D => touches H S S D = 1)).card * (r+1) +
      ((groups H S).filter (fun D => r ≤ D.card ∧ touches H S S D = 2)).card * r ≤
        Fintype.card α := by
  have all := ((existence hu hc hr hh).mp host).resolve_left hl
  obtain ⟨S,sub,cov,priv,sep,_,cap⟩ := split_selection hu (by
    intro j hj jr
    obtain ⟨A,e,he,c,eq,away⟩ := all j hj (by omega)
    exact ⟨e,he,A,c,away,eq⟩)
  obtain ⟨e,he,off⟩ := cov 1 (by decide) (by omega)
  have sel : S.Nonempty := ⟨e,he⟩
  obtain ⟨x,_⟩ := (separates off).1
  let _ : Nonempty α := ⟨x⟩
  have leaf : ∀ D ∈ groups H S, touches H S S D = 1 → r+1 ≤ D.card :=
    fun _ hd one => leaf_weight hu hc hl sub priv hd one
  refine ⟨S,sub,sel,priv,cov,sep,cap,?_,small_bound hc sub priv hu hl,?_⟩
  · exact fun D hd => ⟨positive_touches hc sel (fun f hf => (sep f hf).1) hd,leaf D hd⟩
  · rw [← group_total H S]
    exact size_budget (groups H S) (fun D => D.card) (touches H S S) r leaf

end OAMD.Profile

namespace OAMD.Count

def bonus (x : ℕ) : ℕ := 2^(x+1) - 2

theorem merge {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    bonus x + bonus y + 2 ≤ bonus (x+y) := by
  have hx2 : 2 ≤ 2 ^ x := by
    cases x with
    | zero => omega
    | succ n =>
        rw [Nat.pow_succ]
        have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
        simpa using Nat.mul_le_mul_right 2 (Nat.succ_le_of_lt hpos)
  have hy2 : 2 ≤ 2 ^ y := by
    cases y with
    | zero => omega
    | succ n =>
        rw [Nat.pow_succ]
        have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
        simpa using Nat.mul_le_mul_right 2 (Nat.succ_le_of_lt hpos)
  have hsum : 2 ^ x + 2 ^ y ≤ 2 ^ x * 2 ^ y := by
    have hmul1 : 2 * 2 ^ y ≤ 2 ^ x * 2 ^ y :=
      Nat.mul_le_mul_right (2 ^ y) hx2
    have hmul2 : 2 ^ x * 2 ≤ 2 ^ x * 2 ^ y :=
      Nat.mul_le_mul_left (2 ^ x) hy2
    omega
  have hpx : 2 ^ (x + 1) = 2 ^ x * 2 := by
    rw [Nat.pow_succ]
  have hpy : 2 ^ (y + 1) = 2 ^ y * 2 := by
    rw [Nat.pow_succ]
  have hpz : 2 ^ (x + y + 1) = (2 ^ x * 2 ^ y) * 2 := by
    rw [Nat.pow_succ, Nat.pow_add]
  unfold bonus
  rw [hpx, hpy, hpz]
  omega

theorem power_gap (x y : ℕ) (hx : 0 < x) :
    2^x + 2*y ≤ 2^(x+y) := by
  induction y with
  | zero =>
      simp
  | succ y ih =>
      have hpow : 2 ≤ 2 ^ (x + y) := by
        cases x with
        | zero => omega
        | succ k =>
            rw [show k + 1 + y = (k + y) + 1 by omega, Nat.pow_succ]
            have hpos : 0 < 2 ^ (k + y) := Nat.two_pow_pos (k + y)
            omega
      rw [show x + (y + 1) = (x + y) + 1 by omega, Nat.pow_succ]
      omega

def branching (xs : List ℕ) := (xs.filter (fun x => 0 < x)).length

theorem pack (xs : List ℕ) :
    (xs.map bonus).sum + 2*(branching xs - 1) ≤ bonus xs.sum ∧
    branching xs ≤ xs.sum := by
  induction xs with
  | nil => simp [branching,bonus]
  | cons x xs ih =>
    by_cases h : x = 0
    · subst x
      simpa [branching,show bonus 0 = 0 by decide] using ih
    have hx : 0 < x := by omega
    have next : branching (x :: xs) = branching xs + 1 := by simp [branching,hx]
    rw [next,List.map_cons,List.sum_cons,List.sum_cons]
    by_cases hi : xs.sum = 0
    · have hb : bonus xs.sum = 0 := by rw [hi]; decide
      have ha : bonus (x + xs.sum) = bonus x := by rw [hi,Nat.add_zero]
      omega
    have hm := merge hx (show 0 < xs.sum by omega)
    omega

theorem type_cap (xs : List ℕ) {L t q u : ℕ}
    (forest : q ≤ branching xs - 1)
    (edges : xs.length ≤ 1+t+q+2*u) (balance : xs.sum+u+2=L) :
    xs.length + (xs.map bonus).sum + 1 ≤ 2^(L-1) + t := by
  have packed := (pack xs).1
  change (xs.map bonus).sum + 2*(branching xs - 1) ≤ 2^(xs.sum+1)-2 at packed
  have inc := power_gap (xs.sum+1) u (by omega)
  rw [show xs.sum+1+u=L-1 by omega] at inc
  have pos := Nat.two_pow_pos xs.sum
  rw [Nat.pow_succ] at packed inc
  omega

theorem endpoint {L d h t r : ℕ} (hd : 3 ≤ d)
    (lower : 2^(d-1) ≤ r)
    (small : h < d*(r+1)) (cost : L*(r+1)+t*r ≤ h)
    (leaves : 2 ≤ L) (types : r/2+1 ≤ 2^(L-1)+t) :
    L+1=d ∧ t=1 ∧ h+1=d*(r+1) ∧ (r=2^(d-1) ∨ r=2^(d-1)+1) := by
  have coarse := power_gap 1 (d-2) (by decide)
  rw [show 1+(d-2)=d-1 by omega] at coarse
  have dr : d < r := by omega
  have ld : L < d := by
    by_contra hn
    have mon := Nat.mul_le_mul_right (r+1) (show d ≤ L by omega)
    omega
  have units : L+t ≤ d := by
    by_contra hn
    have mon := Nat.mul_le_mul_right r (show d+1 ≤ L+t by omega)
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at mon
    rw [Nat.mul_add,Nat.mul_one] at cost small
    omega
  have grow := power_gap (L-1) (d-1-L) (by omega)
  rw [show L-1+(d-1-L)=d-2 by omega] at grow
  have twice : 2^(d-1) = 2^(d-2)*2 := by
    rw [show d-1=d-2+1 by omega,Nat.pow_succ]
  have leaf : L+1=d := by omega
  have one : t=1 := by omega
  have eq : h+1=d*(r+1) := by
    rw [← leaf,Nat.add_mul,Nat.one_mul] at small ⊢
    rw [one,Nat.one_mul] at cost
    omega
  exact ⟨leaf,one,eq,by omega⟩

theorem below (xs : List ℕ) {L t q u d h r : ℕ}
    (hd : 3 ≤ d) (lower : 2^(d-1) ≤ r)
    (small : h < d*(r+1)) (cost : L*(r+1)+t*r ≤ h)
    (forest : q ≤ branching xs - 1)
    (edges : xs.length ≤ 1+t+q+2*u) (balance : xs.sum+u+2=L)
    (cover : r/2 ≤ xs.length + (xs.map bonus).sum) :
    L+1=d ∧ t=1 ∧ h+1=d*(r+1) ∧ (r=2^(d-1) ∨ r=2^(d-1)+1) := by
  have bound := type_cap xs forest edges balance
  exact endpoint hd lower small cost (by omega) (by omega)

end OAMD.Count

open Finset
namespace OAMD.Profile

theorem degree_balance {β : Type*} (B : Finset β) (d : β → ℕ)
    (pos : ∀ x ∈ B, 1 ≤ d x) :
    (∑ x ∈ B, d x) + (B.filter (fun x => d x = 1)).card =
      2 * B.card + ∑ x ∈ B, (d x - 2) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | insert x B h ih =>
    have hx := pos x (mem_insert_self x B)
    have old := ih (fun y hy => pos y (mem_insert_of_mem hy))
    rw [card_filter] at old ⊢
    rw [sum_insert h,sum_insert h,sum_insert h,card_insert_of_notMem h]
    by_cases eq : d x = 1
    · rw [ite_eq_left eq]
      omega
    · rw [ite_eq_right eq]
      omega

theorem degree_budget {β : Type*} (B : Finset β) (d size : β → ℕ) (r : ℕ) :
    (∑ x ∈ B, d x) ≤ B.card +
    (B.filter (fun x => r ≤ size x ∧ d x = 2)).card +
    (B.filter (fun x => size x < r ∧ d x = 2)).card +
    2 * ∑ x ∈ B, (d x - 2) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | insert x B h ih =>
    rw [card_filter, card_filter] at ih ⊢
    simp only [sum_insert h,card_insert_of_notMem h]
    split <;> split <;> omega


open OAMD.Count

theorem excess_list {β : Type*} (S : Finset β) (a : β → ℕ)
    (sep : ∀ x ∈ S, 2 ≤ a x) :
    ∃ xs : List ℕ, xs.length = S.card ∧
      xs.sum + 2 * S.card = (∑ e ∈ S, a e) ∧
      branching xs = (S.filter (fun e => 3 ≤ a e)).card ∧
      xs.length + (xs.map bonus).sum = (∑ e ∈ S, (2^(a e-1) - 1)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp [branching]⟩
  | insert x S fresh ih =>
    have lo := sep x (mem_insert_self _ _)
    obtain ⟨xs,len,total,br,cp⟩ := ih (fun e he => sep e (mem_insert_of_mem he))
    let z := a x - 2
    have plus : bonus z + 1 = 2^(a x-1) - 1 := by
      have pos := Nat.two_pow_pos z
      unfold bonus
      rw [show a x - 1 = z+1 by unfold z; omega,Nat.pow_succ]
      omega
    refine ⟨z::xs,?_,?_,?_,?_⟩
    · rw [List.length_cons,len,card_insert_of_notMem fresh]
    · rw [List.sum_cons,card_insert_of_notMem fresh,sum_insert fresh]
      unfold z
      omega
    · rw [card_filter] at br ⊢
      rw [sum_insert fresh]
      by_cases h : 3 ≤ a x
      · have hz : 0 < z := by unfold z; omega
        have eq : branching (z::xs) = branching xs + 1 := by simp [branching,hz]
        rw [eq,br,ite_eq_left h,Nat.add_comm]
      · have hz : ¬ 0 < z := by unfold z; omega
        have eq : branching (z::xs) = branching xs := by simp [branching,hz]
        rw [eq,br,ite_eq_right h,Nat.zero_add]
    · rw [List.length_cons,List.map_cons,List.sum_cons,sum_insert fresh]
      omega

variable {α : Type*} [DecidableEq α] [Fintype α]
variable {H : Finset (Finset α)} {r d : ℕ}

theorem host_endpoint (hu : Uniform r H) (hc : Connected H) (hl : ¬ Leaf H)
    (hr : 2 ≤ r) (hh : r < Fintype.card α) (host : ∃ n, Host r H n)
    (hd : 3 ≤ d) (lo : 2^(d-1) ≤ r) (short : Fintype.card α < d*(r+1)) :
    Fintype.card α + 1 = d*(r+1) ∧ (r = 2^(d-1) ∨ r = 2^(d-1)+1) := by
  obtain ⟨S,sub,sel,_,_,sep,cap,pos,qb,cost⟩ := host_weights hu hc hl hr hh host
  let a (e : Finset α) := (univ.image (part H e)).card
  let deg := touches H S S
  let B := groups H S
  let L := (B.filter (fun D => deg D = 1)).card
  let t := (B.filter (fun D => r ≤ D.card ∧ deg D = 2)).card
  let q := (B.filter (fun D => D.card < r ∧ deg D = 2)).card
  let u := ∑ D ∈ B, (deg D - 2)
  have ne : ∀ e ∈ S, e.Nonempty := fun e he => (sep e he).1
  obtain ⟨e,he⟩ := sel
  obtain ⟨x,_⟩ := ne e he
  let _ : Nonempty α := ⟨x⟩
  obtain ⟨xs,len,total,br,cp⟩ := excess_list S a (fun e he => (sep e he).2)
  have tree : B.card + S.card = 1 + ∑ e ∈ S, a e := degree_sum hc sub ne
  have inc : B.card + S.card = 1 + ∑ D ∈ B, deg D := incidence_identity hc sub ne
  have bal : (∑ D ∈ B, deg D) + L = 2*B.card + u :=
    degree_balance B deg (fun D hD => (pos D hD).1)
  have edge : (∑ D ∈ B, deg D) ≤ B.card+t+q+2*u :=
    degree_budget B deg (fun D => D.card) r
  have forest : q ≤ branching xs - 1 := by rw [br]; exact qb
  have cover : r/2 ≤ xs.length + (xs.map bonus).sum := by rw [cp]; exact cap
  have result := below xs (L:=L) (t:=t) (u:=u) hd lo short cost forest
    (by omega) (by omega) cover
  exact result.2.2

theorem order_lower (hu : Uniform r H) (hc : Connected H) (hl : ¬ Leaf H)
    (hr : 4 ≤ r) (hh : r < Fintype.card α) (host : ∃ n, Host r H n)
    (hd : 3 ≤ d) (lo : 2^(d-1) ≤ r) :
    d*(r+1) - (if r = 2^(d-1) ∨ r = 2^(d-1)+1 then 1 else 0) ≤ Fintype.card α := by
  by_cases short : Fintype.card α < d*(r+1)
  · obtain ⟨eq,exc⟩ := host_endpoint hu hc hl (by omega) hh host hd lo short
    rw [ite_eq_left exc]
    omega
  · omega

end OAMD.Profile

namespace OAMD.Selection
variable {α : Type*} [DecidableEq α]

theorem avoidOne {r : ℕ} (hr : 3 ≤ r) (B : Finset α) (hb : r < B.card)
    (x y : α) (hx : x ∈ B) (hy : y ∈ B) (bad : Finset α) :
    ∃ g : Finset α, g ⊆ B ∧ g.card = r ∧ x ∈ g ∧ y ∈ g ∧ g ≠ bad := by
  have hpair2 : ({x, y} : Finset α).card ≤ 2 := by
    simpa using Finset.card_insert_le x ({y} : Finset α)
  have hpairr : ({x, y} : Finset α).card ≤ r := by
    omega
  have hpairB : ({x, y} : Finset α) ⊆ B := by
    intro a ha
    simp at ha
    rcases ha with rfl | rfl
    · exact hx
    · exact hy
  obtain ⟨g, hpair_g, hgB, hgcard⟩ :=
    Finset.exists_subsuperset_card_eq hpairB hpairr (le_of_lt hb)
  have hxg : x ∈ g := hpair_g (by simp)
  have hyg : y ∈ g := hpair_g (by simp)
  by_cases hgbad : g = bad
  · have hsub : ¬ g ⊆ ({x, y} : Finset α) := by
      intro hsub
      have hcard := Finset.card_le_card hsub
      omega
    have hzex : ∃ z, z ∈ g ∧ z ∉ ({x, y} : Finset α) := by
      by_contra h
      apply hsub
      intro a ha
      by_contra ha_pair
      exact h ⟨a, ha, ha_pair⟩
    obtain ⟨z, hzg, hznot⟩ := hzex
    have hzx : z ≠ x := by
      intro h
      exact hznot (by simp [h])
    have hzy : z ≠ y := by
      intro h
      exact hznot (by simp [h])
    have hzB : z ∈ B := hgB hzg
    have hx' : x ∈ B.erase z := by
      simp [hzx.symm, hx]
    have hy' : y ∈ B.erase z := by
      simp [hzy.symm, hy]
    have hpairB' : ({x, y} : Finset α) ⊆ B.erase z := by
      intro a ha
      simp at ha
      rcases ha with rfl | rfl
      · exact hx'
      · exact hy'
    have hcardB' : r ≤ (B.erase z).card := by
      rw [Finset.card_erase_of_mem hzB]
      omega
    obtain ⟨g', hpair_g', hg'B', hg'card⟩ :=
      Finset.exists_subsuperset_card_eq hpairB' hpairr hcardB'
    have hg'B : g' ⊆ B := by
      intro a ha
      exact (mem_erase.mp (hg'B' ha)).2
    have hxg' : x ∈ g' := hpair_g' (by simp)
    have hyg' : y ∈ g' := hpair_g' (by simp)
    have hz_not_g' : z ∉ g' := by
      intro hzg'
      have hmem := hg'B' hzg'
      rw [mem_erase] at hmem
      exact hmem.1 rfl
    have hz_bad : z ∈ bad := by
      rw [← hgbad]
      exact hzg
    have hg'ne : g' ≠ bad := by
      intro h
      apply hz_not_g'
      rw [h]
      exact hz_bad
    exact ⟨g', hg'B, hg'card, hxg', hyg', hg'ne⟩
  · exact ⟨g, hgB, hgcard, hxg, hyg, hgbad⟩

end OAMD.Selection

namespace OAMD.Profile
variable {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
variable {r j : ℕ} {H : Finset (Finset α)} {e A : Finset α} {f : α → ι}

def mass (f : α → ι) (e : Finset α) (i : ι) := (e.filter (fun x => f x = i)).card

noncomputable def star (f : α → ι) (r : ℕ) (e : Finset α) : Finset (Finset α) := by
  classical
  exact insert e (univ.filter (fun g => g.card = r ∧ ∃ i, g ⊆ cell f i))

theorem star_mem (g : Finset α) :
    g ∈ star f r e ↔ g = e ∨ (g.card = r ∧ ∃ i, g ⊆ cell f i) := by
  classical
  simp [star]

omit [DecidableEq α] in
theorem in_cell {x : α} {i : ι} : x ∈ cell f i ↔ f x = i := by simp [cell]

omit [DecidableEq α] [Fintype α] in
theorem contact (pos : ∀ i, 0 < mass f e i) (i : ι) :
    ∃ x ∈ e, f x = i := by
  obtain ⟨x,hx⟩ := card_pos.mp (pos i)
  exact ⟨x,mem_filter.mp hx⟩

theorem rigid (hr : 3 ≤ r) (big : ∀ i, r < (cell f i).card)
    (bad : Finset α) (only : ∀ g ∈ star f r e, Cross A g → g = bad)
    {x y : α} (h : f x = f y) (hx : x ∈ A) : y ∈ A := by
  by_contra hy
  obtain ⟨g,sub,sz,a,b,ne⟩ := OAMD.Selection.avoidOne hr (cell f (f y))
    (big _) x y (in_cell.mpr h) (in_cell.mpr rfl) bad
  exact ne (only g ((star_mem _).mpr (.inr ⟨sz,_,sub⟩)) ⟨⟨x,a,hx⟩,y,b,hy⟩)

theorem star_cut (hr : 3 ≤ r) (big : ∀ i, r < (cell f i).card)
    (pos : ∀ i, 0 < mass f e i) (ha : A.Nonempty) (hb : (Aᶜ).Nonempty)
    (bad : Finset α) (only : ∀ g ∈ star f r e, Cross A g → g = bad) :
    Cross A e := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  obtain ⟨u,hu,fu⟩ := contact pos (f x)
  obtain ⟨v,hv,fv⟩ := contact pos (f y)
  exact ⟨⟨u,hu,rigid hr big bad only fu.symm hx⟩,v,hv,
    fun h => (mem_compl.mp hy) (rigid hr big bad only fv h)⟩

theorem star_facts (hr : 3 ≤ r) (big : ∀ i, r < (cell f i).card)
    (pos : ∀ i, 0 < mass f e i) (sz : e.card = r) :
    Uniform r (star f r e) ∧ Connected (star f r e) ∧ ¬ Leaf (star f r e) := by
  refine ⟨?_,?_,?_⟩
  · intro g hg
    rcases (star_mem g).mp hg with h|h
    · exact h.symm ▸ sz
    exact h.1
  · intro U ha hb
    by_contra hn
    have only : ∀ g ∈ star f r e, Cross U g → g = e := fun g h t => (hn ⟨g,h,t⟩).elim
    exact hn ⟨e,(star_mem _).mpr (.inl rfl),star_cut hr big pos ha hb e only⟩
  · rintro ⟨x,g,_,_,hu⟩
    obtain ⟨k,sub,ct,hx,_,ne⟩ := OAMD.Selection.avoidOne hr (cell f (f x))
      (big _) x x (in_cell.mpr rfl) (in_cell.mpr rfl) g
    exact ne (hu k ((star_mem _).mpr (.inr ⟨ct,_,sub⟩)) hx)

theorem star_split (sz : e.card = r) (hj : 0 < j) (jr : j < r)
    (S : Finset ι) (weight : ∑ i ∈ S, mass f e i = j) :
    ∃ B, Split (star f r e) B j := by
  let B := univ.filter (fun x => f x ∈ S)
  have eq : (e ∩ B).card = j := by
    rw [show e ∩ B = e.filter (fun x => f x ∈ S) by ext; simp [B]]
    rw [← sum_card_fiberwise_eq_card_filter]
    exact weight
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (e ∩ B).card by omega)
  have sum := card_inter_add_card_sdiff e B
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (e \ B).card by omega)
  refine ⟨B,e,(star_mem _).mpr (.inl rfl),⟨⟨x,mem_inter.mp hx⟩,y,mem_sdiff.mp hy⟩,eq,?_⟩
  rintro g hg ⟨⟨u,hu,ub⟩,v,hv,vb⟩
  rcases (star_mem g).mp hg with h|⟨_,i,sub⟩
  · exact h
  have same := (in_cell.mp (sub hv)).trans (in_cell.mp (sub hu)).symm
  exact (vb (mem_filter.mpr ⟨mem_univ _,same.symm ▸ (mem_filter.mp ub).2⟩)).elim

theorem star_one (hr : 3 ≤ r) (big : ∀ i, r < (cell f i).card)
    (pos : ∀ i, 0 < mass f e i)
    (small : ∀ i, mass f e i = 1 → (cell f i).card = r+1)
    (hs : Split (star f r e) A 1) : A.card = r+1 := by
  obtain ⟨g,hg,cg,one,only⟩ := hs
  obtain ⟨x,hx,xa⟩ := cg.1
  obtain ⟨y,_,ya⟩ := cg.2
  have ce := star_cut hr big pos ⟨x,xa⟩ ⟨y,mem_compl.mpr ya⟩ g only
  have he := only e ((star_mem _).mpr (.inl rfl)) ce
  subst g
  obtain ⟨z,hz⟩ := card_eq_one.mp one
  have single : ∀ v ∈ e, v ∈ A → v = x := by
    intro v hv va
    have a : v ∈ e ∩ A := mem_inter.mpr ⟨hv,va⟩
    have b : x ∈ e ∩ A := mem_inter.mpr ⟨hx,xa⟩
    rw [hz,mem_singleton] at a b
    exact a.trans b.symm
  have eq : A = cell f (f x) := by
    ext v
    rw [in_cell]
    constructor
    · intro va
      obtain ⟨u,hu,fu⟩ := contact pos (f v)
      have ux := single u hu (rigid hr big e only fu.symm va)
      exact fu.symm.trans (congrArg f ux)
    · intro h
      exact rigid hr big e only h.symm xa
  rw [eq]
  apply small
  ·
    unfold mass
    rw [show e.filter (fun v => f v = f x) = e ∩ A by ext; simp [eq,in_cell]]
    exact one

theorem exact_budget (hr : 3 ≤ r) (hh : r < Fintype.card α)
    (hu : Uniform r H) (hc : Connected H) (hl : ¬ Leaf H)
    (all : ∀ j, 0 < j → j < r → ∃ B, Split H B j)
    (one : ∀ B, Split H B 1 → B.card = r+1) (n : ℕ) :
    Host r H n ↔ 2*Fintype.card α - 2*(r+1) ≤ n := by
  obtain ⟨U,hs⟩ := all 1 (by omega) (by omega)
  obtain ⟨s,t⟩ := strictSides hu hc hl hs
  have pop := card_add_card_compl U
  rw [(sharp hu hc (by omega) hh n).1]
  constructor
  · rintro ⟨hn,hw⟩
    obtain ⟨b,hb⟩ := hw.resolve_left hl
    obtain ⟨X,hx,bx,_⟩ := hb 1 (by omega) (by omega)
    obtain ⟨Y,⟨g,hg,cg,ct,only⟩,_,yb⟩ := hb (r-1) (by omega) (by omega)
    have flip (g : Finset α) : Cross Yᶜ g ↔ Cross Y g := by
      simp only [Cross,mem_compl,not_not,and_comm]
    have sy : Split H Yᶜ 1 := by
      refine ⟨g,hg,(flip g).mpr cg,?_,fun k hk c => only k hk ((flip k).mp c)⟩
      rw [← sdiff_eq_inter_compl]
      have := card_inter_add_card_sdiff g Y
      have := hu g hg
      omega
    have := one X hx
    have := one Yᶜ sy
    have := card_add_card_compl Y
    omega
  · intro hn
    refine ⟨by omega,.inr ⟨r+1,?_⟩⟩
    intro j hj jr
    obtain ⟨B,h⟩ := all j hj jr
    obtain ⟨a,b⟩ := strictSides hu hc hl h
    have := card_add_card_compl B
    exact ⟨B,h,a,by omega⟩

end OAMD.Profile

namespace OAMD.Profile

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem fibre_size (b : ι → ℕ) (i : ι) :
    (cell (fun x : Σ i, Fin (b i) => x.1) i).card = b i := by
  let f : Fin (b i) ↪ (Σ i, Fin (b i)) :=
    ⟨fun x => ⟨i,x⟩,fun x y eq => by simpa using eq⟩
  have eq : cell (fun x : Σ i, Fin (b i) => x.1) i = univ.map f := by
    ext ⟨j,y⟩
    rw [in_cell,mem_map]
    constructor
    · intro h
      change j = i at h
      subst j
      exact ⟨y,mem_univ _,rfl⟩
    · rintro ⟨x,_,h⟩
      exact (congrArg Sigma.fst h).symm
  rw [eq,card_map,card_univ,Fintype.card_fin]

theorem prescribe {α : Type} [Fintype α] [DecidableEq α]
    (f : α → ι) (w : ι → ℕ) (room : ∀ i, w i ≤ (cell f i).card) :
    ∃ e : Finset α, e.card = ∑ i, w i ∧ ∀ i, mass f e i = w i := by
  have part : ∀ i, ∃ B, B ⊆ cell f i ∧ B.card = w i :=
    fun i => exists_subset_card_eq (room i)
  let S := fun i => Classical.choose (part i)
  have spec (i) : S i ⊆ cell f i ∧ (S i).card = w i := Classical.choose_spec (part i)
  let e := univ.biUnion S
  have eq (i) : e.filter (fun x => f x = i) = S i := by
    ext x
    rw [mem_filter]
    constructor
    · rintro ⟨hx,h⟩
      obtain ⟨j,_,xj⟩ := mem_biUnion.mp hx
      have ji := (in_cell.mp ((spec j).1 xj)).symm.trans h
      exact ji ▸ xj
    · intro hx
      exact ⟨mem_biUnion.mpr ⟨i,mem_univ _,hx⟩,in_cell.mp ((spec i).1 hx)⟩
  have wt (i) : mass f e i = w i := by rw [mass,eq,(spec i).2]
  refine ⟨e,?_,wt⟩
  rw [card_eq_sum_card_fiberwise (f:=f) (t:=univ) (fun x _ => mem_univ _)]
  exact sum_congr rfl (fun i _ => wt i)

def Attains (r h : ℕ) :=
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (H : Finset (Finset α)),
      Fintype.card α = h ∧ Uniform r H ∧ Connected H ∧ ¬ Leaf H ∧
      ∀ n, Host r H n ↔ 2*h - 2*(r+1) ≤ n

theorem weighted (b w : ι → ℕ) {r h : ℕ} (hr : 3 ≤ r) (hh : r < h)
    (pop : ∑ i, b i = h) (total : ∑ i, w i = r)
    (big : ∀ i, r < b i) (pos : ∀ i, 0 < w i) (room : ∀ i, w i ≤ b i)
    (small : ∀ i, w i = 1 → b i = r+1)
    (full : ∀ j, 0 < j → j < r → ∃ S : Finset ι, ∑ i ∈ S, w i = j) : Attains r h := by
  let α := Σ i, Fin (b i)
  let f : α → ι := Sigma.fst
  have card : Fintype.card α = h := by simp [α,Fintype.card_sigma,pop]
  have sizes : ∀ i, (cell f i).card = b i := fibre_size b
  obtain ⟨e,se,wt⟩ := prescribe f w (fun i => by rw [sizes]; exact room i)
  rw [total] at se
  have sz : ∀ i, r < (cell f i).card := fun i => by rw [sizes]; exact big i
  have ne : ∀ i, 0 < mass f e i := fun i => by rw [wt]; exact pos i
  obtain ⟨hu,hc,hl⟩ := star_facts hr sz ne se
  refine ⟨α,inferInstance,inferInstance,star f r e,card,hu,hc,hl,?_⟩
  intro n
  rw [← card]
  apply exact_budget hr (by omega) hu hc hl
  · intro j hj jr
    obtain ⟨S,hs⟩ := full j hj jr
    apply star_split se hj jr S
    exact (sum_congr rfl (fun i _ => wt i)).trans hs
  · intro B hs
    apply star_one hr sz ne _ hs
    intro i hi
    rw [sizes]
    exact small i ((wt i).symm.trans hi)

theorem digits (k : ℕ) :
    (∑ i ∈ range k, 2^i) + 1 = 2^k ∧
    ∀ j : ℕ, j < 2^k → ∃ S ⊆ range k, ∑ i ∈ S, 2^i = j := by
  induction k with
  | zero =>
    refine ⟨by simp,?_⟩
    intro j hj
    exact ⟨∅,empty_subset _,by simp; omega⟩
  | succ k ih =>
    obtain ⟨sum,rep⟩ := ih
    rw [sum_range_succ,Nat.pow_succ]
    refine ⟨by omega,?_⟩
    intro j hj
    by_cases lt : j < 2^k
    · obtain ⟨S,sub,wt⟩ := rep j lt
      exact ⟨S,sub.trans (range_mono (Nat.le_succ _)),wt⟩
    obtain ⟨S,sub,wt⟩ := rep (j-2^k) (by omega)
    have fresh : k ∉ S := fun h => (Nat.lt_irrefl k) (mem_range.mp (sub h))
    refine ⟨insert k S,insert_subset (mem_range.mpr (by omega))
      (sub.trans (range_mono (Nat.le_succ _))),?_⟩
    rw [sum_insert fresh,wt]
    omega

end OAMD.Profile

namespace OAMD.Profile

theorem binary_star {k r h : ℕ} (hk : 2 ≤ k) (lo : 2^k ≤ r) (hi : r < 2^(k+1))
    (hh : (k+1)*(r+1) ≤ h) : Attains r h := by
  let t := r+1-2^k
  let z := h-(k+1)*(r+1)
  let w : Option (Fin k) → ℕ := fun i => match i with
    | none => t
    | some x => 2^x.val
  let m : Option (Fin k) := some ⟨1,hk⟩
  have wm : w m = 2 := rfl
  let b : Option (Fin k) → ℕ := fun i => r+1 + if i = m then z else 0
  rw [Nat.pow_succ] at hi
  have lower : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have lt : r < h := by rw [Nat.succ_mul] at hh; omega
  have big : ∀ i, r < b i := by intro i; unfold b; omega
  have pos : ∀ i, 0 < w i := by
    rintro (_|i)
    · change 0 < t
      unfold t
      omega
    exact Nat.two_pow_pos _
  have room : ∀ i, w i ≤ b i := by
    intro i
    have a := big i
    cases i with
    | none => change t ≤ _; unfold t; omega
    | some x =>
      change 2^x.val ≤ _
      have := Nat.pow_le_pow_right (by decide : 0 < 2) x.isLt.le
      omega
  have small : ∀ i, w i = 1 → b i = r+1 := by
    intro i hi
    have ne : i ≠ m := by rintro rfl; omega
    simp [b,ne]
  obtain ⟨total,rep⟩ := digits k
  apply weighted b w (by omega) lt _ _ big pos room small
  · intro j _ jr
    have plain (q : ℕ) (hq : q < 2^k) :
        ∃ S : Finset (Option (Fin k)), none ∉ S ∧ ∑ i ∈ S, w i = q := by
      obtain ⟨T,sub,ct⟩ := rep q hq
      let g : {i // i ∈ T} ↪ Option (Fin k) :=
        ⟨fun i => some ⟨i.val,mem_range.mp (sub i.property)⟩,
         fun x y eq => Subtype.ext (congrArg Fin.val (Option.some.inj eq))⟩
      refine ⟨T.attach.map g,?_,?_⟩
      · simp [g]
      rw [sum_map]
      exact (sum_attach T (fun i => 2^i)).trans ct
    by_cases bound : j < 2^k
    · obtain ⟨S,_,eq⟩ := plain j bound
      exact ⟨S,eq⟩
    obtain ⟨S,ne,eq⟩ := plain (j-t) (by unfold t; omega)
    refine ⟨insert none S,?_⟩
    rw [sum_insert ne,eq]
    change t+(j-t) = j
    unfold t
    omega
  · unfold b
    rw [sum_add_distrib]
    simp only [sum_const,card_univ,Fintype.card_option,Fintype.card_fin,Nat.nsmul_eq_mul]
    have sz : (∑ i : Option (Fin k), if i = m then z else 0) = z := by simp
    rw [sz]
    unfold z
    omega
  · rw [Fintype.sum_option]
    change t + (∑ i : Fin k, 2^i.val) = r
    rw [Fin.sum_univ_eq_sum_range (fun i => 2^i)]
    unfold t
    omega

theorem ordinary_attainment {d r h : ℕ} (hd : 3 ≤ d) (lo : 2^(d-1) ≤ r)
    (hi : r < 2^d) (hh : d*(r+1) ≤ h) : Attains r h := by
  apply binary_star (k:=d-1) (by omega) lo
  · rwa [Nat.sub_add_cancel (by omega : 1 ≤ d)]
  · rwa [Nat.sub_add_cancel (by omega : 1 ≤ d)]

end OAMD.Profile

namespace OAMD.Profile
variable {α ι : Type} [Fintype α] [DecidableEq α] [DecidableEq ι]
variable {r j : ℕ} {e b A : Finset α} {f : α → ι} {c : ι}

noncomputable def twin (f : α → ι) (r : ℕ) (e b : Finset α) :=
  insert b (star f r e)

theorem twin_mem (g : Finset α) :
    g ∈ twin f r e b ↔ g = b ∨ g = e ∨ (g.card = r ∧ ∃ i, g ⊆ cell f i) := by
  rw [twin,mem_insert,star_mem]


theorem twin_exchange : twin f r b e = twin f r e b := by
  ext t
  rw [twin_mem,twin_mem,or_left_comm]

theorem twin_split (sz : e.card = r) (hj : 0 < j) (jr : j < r)
    (S : Finset ι) (weight : ∑ i ∈ S, mass f e i = j)
    (avoid : ∀ x ∈ b, f x ∉ S) : ∃ B, Split (twin f r e b) B j := by
  let B := univ.filter (fun x => f x ∈ S)
  have eq : (e ∩ B).card = j := by
    rw [show e ∩ B = e.filter (fun x => f x ∈ S) by ext; simp [B]]
    rw [← sum_card_fiberwise_eq_card_filter]
    exact weight
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (e ∩ B).card by omega)
  have sum := card_inter_add_card_sdiff e B
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (e \ B).card by omega)
  refine ⟨B,e,(twin_mem _).mpr (.inr (.inl rfl)),
    ⟨⟨x,mem_inter.mp hx⟩,y,mem_sdiff.mp hy⟩,eq,?_⟩
  rintro g hg ⟨⟨u,hu,ub⟩,v,hv,vb⟩
  rcases (twin_mem g).mp hg with h|h|⟨_,i,sub⟩
  · subst g
    exact (avoid u hu (mem_filter.mp ub).2).elim
  · exact h
  have same := (in_cell.mp (sub hv)).trans (in_cell.mp (sub hu)).symm
  exact (vb (mem_filter.mpr ⟨mem_univ _,same.symm ▸ (mem_filter.mp ub).2⟩)).elim

theorem flip_split {H : Finset (Finset α)} (hu : Uniform r H)
    (hs : Split H A (r-j)) (jr : j < r) : Split H Aᶜ j := by
  obtain ⟨g,hg,cg,sz,only⟩ := hs
  have flip (k : Finset α) : Cross Aᶜ k ↔ Cross A k := by
    simp only [Cross,mem_compl,not_not,and_comm]
  refine ⟨g,hg,(flip g).mpr cg,?_,fun k hk h => only k hk ((flip k).mp h)⟩
  rw [← sdiff_eq_inter_compl]
  have := card_inter_add_card_sdiff g A
  have := hu g hg
  omega

omit [DecidableEq α] [Fintype α] in
theorem mass_point (h : 0 < mass f e c) : ∃ x ∈ e, f x = c := by
  obtain ⟨x,hx⟩ := card_pos.mp h
  exact ⟨x,mem_filter.mp hx⟩


end OAMD.Profile

open Finset
namespace OAMD.Weights
variable {ι : Type*} [DecidableEq ι]

/-- The smaller side of a subset sum. -/
def side (a : ι → ℕ) (r : ℕ) (T : Finset ι) := min (∑ i ∈ T, a i) (r - ∑ i ∈ T, a i)

theorem rigid_sums {I : Finset ι} {a : ι → ℕ} {k p r w : ℕ}
    (hp : p = 2^k) (size : I.card = k) (hw : 1 ≤ w) (wp : w ≤ p)
    (cov : ∀ j, 1 ≤ j → j ≤ p → j ≠ w → ∃ T ⊆ I, T ≠ ∅ ∧ side a r T = j) :
    (∀ T ⊆ I, T ≠ ∅ → side a r T ≠ w ∧ 1 ≤ side a r T) ∧
    ∀ T ⊆ I, ∀ U ⊆ I, T ≠ ∅ → U ≠ ∅ → side a r T = side a r U → T = U := by
  let P := I.powerset.erase ∅
  let J := (Icc 1 p).erase w
  have mP (T : Finset ι) : T ∈ P ↔ T ≠ ∅ ∧ T ⊆ I := by simp [P]
  have cP : P.card = p - 1 := by
    rw [card_erase_of_mem (mem_powerset.mpr (empty_subset _)),card_powerset,size,hp]
  have cJ : J.card = p - 1 := by
    rw [card_erase_of_mem (mem_Icc.mpr ⟨hw,wp⟩),Nat.card_Icc]
    omega
  have sub : J ⊆ P.image (side a r) := by
    intro j hj
    obtain ⟨ne,h⟩ := mem_erase.mp hj
    obtain ⟨T,ti,tn,eq⟩ := cov j (mem_Icc.mp h).1 (mem_Icc.mp h).2 ne
    exact mem_image.mpr ⟨T,(mP T).mpr ⟨tn,ti⟩,eq⟩
  have le : (P.image (side a r)).card ≤ P.card := card_image_le
  have eq : J = P.image (side a r) := eq_of_subset_of_card_le sub (by omega)
  have inj := card_image_iff.mp (show (P.image (side a r)).card = P.card by rw [← eq]; omega)
  constructor
  · intro T ti tn
    have h : side a r T ∈ J := eq ▸ mem_image_of_mem _ ((mP T).mpr ⟨tn,ti⟩)
    exact ⟨(mem_erase.mp h).1,(mem_Icc.mp (mem_erase.mp h).2).1⟩
  · intro T ti U ui tn un h
    exact inj (mem_coe.mpr ((mP T).mpr ⟨tn,ti⟩)) (mem_coe.mpr ((mP U).mpr ⟨un,ui⟩)) h

/-- Distinct subset sums cannot contain 1, 3, 5, 7 and miss 2. -/
theorem no_seven {I : Finset ι} {a : ι → ℕ}
    (uniq : ∀ T ⊆ I, ∀ U ⊆ I, ∑ i ∈ T, a i = ∑ i ∈ U, a i → T = U)
    (two : ∀ T ⊆ I, ∑ i ∈ T, a i ≠ 2)
    {A B C D : Finset ι} (ai : A ⊆ I) (bi : B ⊆ I) (ci : C ⊆ I) (di : D ⊆ I)
    (sa : ∑ i ∈ A, a i = 1) (sb : ∑ i ∈ B, a i = 3)
    (sc : ∑ i ∈ C, a i = 5) (sd : ∑ i ∈ D, a i = 7) : False := by
  have parts (X Y : Finset ι) : ∑ i ∈ X ∩ Y, a i + ∑ i ∈ X \ Y, a i = ∑ i ∈ X, a i :=
    sum_inter_add_sum_sdiff X Y a
  have join (X Y : Finset ι) : ∑ i ∈ X ∪ Y, a i + ∑ i ∈ X ∩ Y, a i =
      ∑ i ∈ X, a i + ∑ i ∈ Y, a i := sum_union_inter
  have an : A ≠ ∅ := by rintro rfl; simp at sa
  have dich (X : Finset ι) (xi : X ⊆ I) : X ∩ A = A ∨ X ∩ A = ∅ := by
    have h := parts A X
    rw [inter_comm] at h
    have xa : X ∩ A ⊆ I := inter_subset_left.trans xi
    by_cases z : ∑ i ∈ X ∩ A, a i = 0
    · exact .inr (uniq _ xa ∅ (empty_subset _) (by simpa using z))
    · exact .inl (uniq _ xa A ai (by omega))
  -- a set with odd sum n avoids A once the sum n-1 is attained only through A
  have b0 : B ∩ A = ∅ := by
    refine (dich B bi).resolve_left (fun h => ?_)
    have := parts B A
    rw [h] at this
    exact two (B \ A) (sdiff_subset.trans bi) (by omega)
  have step (X Y : Finset ι) (xi : X ⊆ I) (yi : Y ⊆ I) (x0 : X ∩ A = ∅)
      (s : ∑ i ∈ Y, a i = ∑ i ∈ X, a i + 2) : Y ∩ A = ∅ := by
    refine (dich Y yi).resolve_left (fun h => ?_)
    have h1 := parts Y A
    have h2 := join X A
    rw [h] at h1
    rw [x0,sum_empty] at h2
    have eq := uniq (Y \ A) (sdiff_subset.trans yi) (X ∪ A) (union_subset xi ai) (by omega)
    obtain ⟨z,hz⟩ := ne_empty_iff_nonempty.mp an
    have : z ∈ Y \ A := eq ▸ mem_union_right _ hz
    exact (mem_sdiff.mp this).2 hz
  have c0 := step B C bi ci b0 (by omega)
  have d0 := step C D ci di c0 (by omega)
  have bc0 : ∑ i ∈ B ∩ C, a i = 0 := by
    have h1 := parts B C
    have h2 := parts C B
    rw [inter_comm] at h2
    have n1 := two (B ∩ C) (inter_subset_left.trans bi)
    have n2 := two (C \ B) (sdiff_subset.trans ci)
    by_contra ne
    have one : ∑ i ∈ B ∩ C, a i = 1 := by omega
    have eq := uniq (B ∩ C) (inter_subset_left.trans bi) A ai (by omega)
    obtain ⟨z,hz⟩ := ne_empty_iff_nonempty.mp an
    have zb := (mem_inter.mp (eq.symm ▸ hz : z ∈ B ∩ C)).1
    have : z ∈ B ∩ A := mem_inter.mpr ⟨zb,hz⟩
    rw [b0] at this
    exact notMem_empty _ this
  have h1 := join B C
  have h2 := join D A
  rw [d0,sum_empty] at h2
  have eq := uniq (B ∪ C) (union_subset bi ci) (D ∪ A) (union_subset di ai) (by omega)
  obtain ⟨z,hz⟩ := ne_empty_iff_nonempty.mp an
  have : z ∈ B ∪ C := eq.symm ▸ mem_union_right _ hz
  rcases mem_union.mp this with h|h
  · exact notMem_empty z (b0 ▸ mem_inter.mpr ⟨h,hz⟩)
  · exact notMem_empty z (c0 ▸ mem_inter.mpr ⟨h,hz⟩)

/-- Weights whose subset sums supply all types but one are heavy. -/
theorem weight_bound {I : Finset ι} {a : ι → ℕ} {k p r w : ℕ} (hk : 1 ≤ k)
    (hp : p = 2^k) (size : I.card = k) (half : r = 2*p ∨ r = 2*p+1)
    (tot : ∑ i ∈ I, a i < r) (hw : 1 ≤ w) (wp : w ≤ p)
    (cov : ∀ j, 1 ≤ j → j ≤ p → j ≠ w → ∃ T ⊆ I, T ≠ ∅ ∧ side a r T = j) :
    3*p ≤ 2*(∑ i ∈ I, a i + w) ∨ (r = 2*p ∧ p = 8 ∧ ∑ i ∈ I, a i + w = 11) ∨
      (r = 2*p+1 ∧ p+2 ≤ ∑ i ∈ I, a i + w) := by
  obtain ⟨avoid,inj⟩ := rigid_sums hp size hw wp cov
  have two : 2 ≤ p := by
    rw [hp]; exact Nat.pow_le_pow_right (n:=2) (by decide) hk
  set s := ∑ i ∈ I, a i with hs
  let N (j : ℕ) := ∃ T ⊆ I, ∑ i ∈ T, a i = j
  have top : N s := ⟨I,Subset.refl _,rfl⟩
  have le {j} (h : N j) : j ≤ s := by
    obtain ⟨T,ti,rfl⟩ := h
    exact sum_le_sum_of_subset ti
  have flip {j} (h : N j) : N (s-j) := by
    obtain ⟨T,ti,rfl⟩ := h
    refine ⟨I \ T,sdiff_subset,?_⟩
    have := sum_sdiff (f:=a) ti
    omega
  have hit (j) (lo : 1 ≤ j) (hi : j ≤ p) (ne : j ≠ w) : N j ∨ N (r-j) := by
    obtain ⟨T,ti,_,eq⟩ := cov j lo hi ne
    have b := le ⟨T,ti,rfl⟩
    unfold side at eq
    by_cases h : ∑ i ∈ T, a i = j
    · exact .inl ⟨T,ti,h⟩
    · exact .inr ⟨T,ti,by omega⟩
  have pos {T : Finset ι} {j} (h : ∑ i ∈ T, a i = j) (hj : 1 ≤ j) : T ≠ ∅ := by
    rintro rfl; simp at h; omega
  have nw : ¬ N w := by
    rintro ⟨T,ti,h⟩
    exact (avoid T ti (pos h hw)).1 (by unfold side; omega)
  have excl (j) (lo : 1 ≤ j) (hi : j < p) : ¬ (N j ∧ N (r-j)) := by
    rintro ⟨⟨T,ti,h⟩,⟨U,ui,g⟩⟩
    have := inj T ti U ui (pos h lo) (pos g (by omega)) (by unfold side; omega)
    subst this
    omega
  have uniq : ∀ T ⊆ I, ∀ U ⊆ I, ∑ i ∈ T, a i = ∑ i ∈ U, a i → T = U := by
    intro T ti U ui h
    by_cases tn : T = ∅
    · by_contra ne
      have := (avoid U ui (fun u => ne (tn.trans u.symm))).2
      subst tn
      rw [sum_empty] at h
      unfold side at this
      omega
    · by_cases un : U = ∅
      · have := (avoid T ti tn).2
        subst un
        rw [sum_empty] at h
        unfold side at this
        omega
      · exact inj T ti U ui tn un (by unfold side; rw [h])
  by_cases small : s ≤ p
  · left
    by_cases h : w = p
    · have : p-1 ≤ s := by
        rcases hit (p-1) (by omega) (by omega) (by omega) with h|h <;> have := le h <;> omega
      omega
    have full : s = p := by
      rcases hit p (by omega) le_rfl (Ne.symm h) with h|h <;> have := le h <;> omega
    by_contra bad
    rcases hit (p-w) (by omega) (by omega) (by omega) with h|h
    · have := flip h
      rw [show s-(p-w) = w by omega] at this
      exact nw this
    · have := le h
      omega
  rcases half with even|odd
  swap
  · right; right; omega
  by_contra bad
  have light : 2*(s+w) < 3*p := by omega
  have gap (y) (lo : 2*(s-p) < y) (hi : y ≤ s) (no : ¬ N y) : y + w = s := by
    by_contra ne
    apply no
    by_cases z : y = s
    · exact z ▸ top
    rcases hit (s-y) (by omega) (by omega) (by omega) with h|h
    · have := flip h
      rwa [show s-(s-y) = y by omega] at this
    · have := le h
      omega
  have near (j) (lo : 2*(s-p) < j) (hi : j < p) (up : r-j ≤ s) : j+w = s ∨ r-j+w = s := by
    by_cases h : N j
    · exact .inr (gap _ (by omega) up (fun g => excl j (by omega) hi ⟨h,g⟩))
    · exact .inl (gap _ lo (by omega) h)
  have one := near (p-1) (by omega) (by omega) (by omega)
  have sp : s = p+1 := by
    by_contra ne
    have := near (p-2) (by omega) (by omega) (by omega)
    omega
  have w2 : w = 2 := by omega
  have big : 16 ≤ p := by
    have h8 : p ≠ 8 := by rintro h; exact bad (.inr (.inl ⟨even,h,by omega⟩))
    have : 3 ≤ k := by
      by_contra h
      have := Nat.pow_le_pow_right (n:=2) (by decide) (show k ≤ 2 by omega)
      omega
    have : k ≠ 3 := by rintro rfl; exact h8 hp
    have := Nat.pow_le_pow_right (n:=2) (by decide) (show 4 ≤ k by omega)
    omega
  have get (j) (lo : 1 ≤ j) (hi : j ≤ 7) (ne : j ≠ 2) : N j :=
    (hit j lo (by omega) (by omega)).resolve_right (fun h => by have := le h; omega)
  obtain ⟨A,ai,sa⟩ := get 1 (by omega) (by omega) (by omega)
  obtain ⟨B,bi,sb⟩ := get 3 (by omega) (by omega) (by omega)
  obtain ⟨C,ci,sc⟩ := get 5 (by omega) (by omega) (by omega)
  obtain ⟨D,di,sd⟩ := get 7 (by omega) (by omega) (by omega)
  exact no_seven uniq (fun T ti h => nw (w2 ▸ ⟨T,ti,h⟩)) ai bi ci di sa sb sc sd

end OAMD.Weights

open Finset
namespace OAMD.Profile
variable {α : Type*} [DecidableEq α] [Fintype α]
variable {H S : Finset (Finset α)} {e f A X : Finset α} {r s j D d : ℕ}

/-- Every vertex lies in at least `D` edges. -/
def MinDeg (D : ℕ) (H : Finset (Finset α)) :=
  ∀ v : α, D ≤ (H.filter (fun g => v ∈ g)).card

omit [Fintype α] in
theorem inner_count (hu : Uniform r H) {v : α} (hv : v ∈ X) (E : Finset (Finset α))
    (loc : ∀ g ∈ H, v ∈ g → g ∈ E ∨ g ⊆ X) :
    (H.filter (fun g => v ∈ g)).card ≤
      (X.card-1).choose (r-1) + (E.filter (fun g => v ∈ g)).card := by
  let I := H.filter (fun g => v ∈ g ∧ g ⊆ X)
  have inj : I.card ≤ ((X.erase v).powersetCard (r-1)).card := by
    apply card_le_card_of_injOn (fun g => g.erase v)
    · intro g hg
      obtain ⟨gh,vg,gx⟩ := mem_filter.mp (mem_coe.mp hg)
      exact mem_coe.mpr (mem_powersetCard.mpr
        ⟨erase_subset_erase _ gx,by rw [card_erase_of_mem vg,hu g gh]⟩)
    · intro a ha b hb eq
      have va := (mem_filter.mp (mem_coe.mp ha)).2.1
      have vb := (mem_filter.mp (mem_coe.mp hb)).2.1
      change a.erase v = b.erase v at eq
      rw [← insert_erase va,eq,insert_erase vb]
  rw [card_powersetCard,card_erase_of_mem hv] at inj
  have cover : H.filter (fun g => v ∈ g) ⊆ I ∪ E.filter (fun g => v ∈ g) := by
    intro g hg
    obtain ⟨gh,vg⟩ := mem_filter.mp hg
    rcases loc g gh vg with h|h
    · exact mem_union_right _ (mem_filter.mpr ⟨h,vg⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨gh,vg,h⟩)
  have := (card_le_card cover).trans (card_union_le _ _)
  omega

omit [Fintype α] in
theorem leafless (md : MinDeg D H) (hD : 2 ≤ D) : ¬ Leaf H := by
  rintro ⟨v,e,_,_,only⟩
  have sub : H.filter (fun g => v ∈ g) ⊆ {e} := fun g hg =>
    mem_singleton.mpr (only g (mem_filter.mp hg).1 (mem_filter.mp hg).2)
  have := card_le_card sub
  have := md v
  rw [card_singleton] at *
  omega

theorem order_from_choose (sig : (s-2).choose (r-1) < D) {n : ℕ}
    (h : D ≤ (n-1).choose (r-1)) : s ≤ n := by
  by_contra lt
  have := Nat.choose_le_choose (r-1) (show n-1 ≤ s-2 by omega)
  omega

theorem split_size (hu : Uniform r H) (hc : Connected H) (md : MinDeg D H) (hD : 2 ≤ D)
    (sig : (s-2).choose (r-1) < D) (hs : Split H A j) : s ≤ A.card ∧ s ≤ (Aᶜ).card := by
  have hl := leafless md hD
  have big := strictSides hu hc hl hs
  obtain ⟨e,he,ce,_,only⟩ := hs
  have core (B : Finset α) (big : r+1 ≤ B.card) (only : ∀ g ∈ H, Cross B g → g = e) :
      s ≤ B.card := by
    obtain ⟨v,vb,ve⟩ := exists_mem_notMem_of_card_lt_card
      (show e.card < B.card by rw [hu e he]; omega)
    have bound := inner_count hu vb (∅ : Finset (Finset α)) (by
      intro g hg vg
      right
      intro y hy
      by_contra no
      exact ve ((only g hg ⟨⟨v,vg,vb⟩,y,hy,no⟩) ▸ vg))
    rw [filter_empty,card_empty] at bound
    exact order_from_choose sig ((md v).trans bound)
  have flip (g : Finset α) : Cross Aᶜ g ↔ Cross A g := by
    simp only [Cross,mem_compl,not_not,and_comm]
  exact ⟨core A big.1 only,core Aᶜ big.2 (fun g hg h => only g hg ((flip g).mp h))⟩

theorem ceiling_degree (hu : Uniform r H) (hc : Connected H) (md : MinDeg D H) (hD : 2 ≤ D)
    (sig : (s-2).choose (r-1) < D) (hr : 2 ≤ r) (hh : r < Fintype.card α)
    (hx : ∃ n, Host r H n) : 2*s ≤ Fintype.card α ∧ Host r H (2*Fintype.card α - 2*s) := by
  have hl := leafless md hD
  have all := ((existence hu hc hr hh).mp hx).resolve_left hl
  obtain ⟨B,hB⟩ := all 1 (by omega) (by omega)
  have a := split_size hu hc md hD sig hB
  have b := card_add_card_compl B
  refine ⟨by omega,(sharp hu hc hr hh _).1.mpr ⟨by omega,.inr ⟨s,?_⟩⟩⟩
  intro i hi ir
  obtain ⟨B,hB⟩ := all i hi ir
  have a := split_size hu hc md hD sig hB
  have b := card_add_card_compl B
  exact ⟨B,hB,a.1,by omega⟩

/-- Edges at a vertex of a bag either touch the bag as separators or stay inside it. -/
theorem local_edges (hX : X ∈ groups H S) {v : α} (hv : v ∈ X) :
    ∀ g ∈ H, v ∈ g → g ∈ near H S X ∨ g ⊆ X := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp hX
  intro g hg vg
  by_cases sel : g ∈ S
  · exact .inl (mem_filter.mpr ⟨sel,mem_image.mpr ⟨v,vg,group_fiber.mp hv⟩⟩)
  · right
    intro y hy
    exact group_fiber.mpr ((bag_eq.mpr (old_one hg sel hy vg)).trans (group_fiber.mp hv))

theorem not_inside (hc : Connected H) (sub : S ⊆ H) (hX : X ∈ groups H S) (he : e ∈ S)
    (ne : e.Nonempty) (many : 2 ≤ (univ.image (part H e)).card) : ¬ e ⊆ X := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp hX
  rw [← incident_count hc (sub he) he ne] at many
  obtain ⟨B,hB,diff⟩ := exists_mem_ne many (bag H S z)
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hB
  exact fun h => diff (group_fiber.mp (h hy))

theorem leaf_size (hu : Uniform r H) (hc : Connected H) (md : MinDeg D H) (hD : 2 ≤ D)
    (sig : (s-2).choose (r-1) < D) (sub : S ⊆ H)
    (sep : ∀ e ∈ S, e.Nonempty ∧ 2 ≤ (univ.image (part H e)).card)
    (hX : X ∈ groups H S) (one : touches H S S X = 1) : s ≤ X.card := by
  obtain ⟨e,he⟩ := card_eq_one.mp (show (near H S X).card = 1 from one)
  have inc : e ∈ near H S X := he.symm ▸ mem_singleton_self e
  obtain ⟨se,im⟩ := mem_filter.mp inc
  obtain ⟨x,xe,dx⟩ := mem_image.mp im
  have xX : x ∈ X := dx ▸ group_fiber.mpr rfl
  obtain ⟨y,ye,yX⟩ := not_subset.mp (not_inside hc sub hX se (sep e se).1 (sep e se).2)
  refine (split_size hu hc md hD sig (j := (e ∩ X).card)
    ⟨e,sub se,⟨⟨x,xe,xX⟩,y,ye,yX⟩,rfl,?_⟩).1
  rintro g hg ⟨⟨u,ug,uX⟩,v,vg,vX⟩
  rcases local_edges hX uX g hg ug with h|h
  · rw [he] at h
    exact mem_singleton.mp h
  · exact (vX (h vg)).elim

theorem middle_size (hu : Uniform r H) (hc : Connected H) (md : MinDeg D H) (hD : 3 ≤ D)
    (sig : (s-2).choose (r-1) < D) (hr : 2 ≤ r) (rs : r < s) (sub : S ⊆ H)
    (sep : ∀ e ∈ S, e.Nonempty ∧ 2 ≤ (univ.image (part H e)).card)
    (hX : X ∈ groups H S) (two : touches H S S X = 2) :
    s-1 ≤ X.card ∧ (X.card = s-1 → D = (s-2).choose (r-1) + 1 ∧
      ∀ v ∈ X, ∃ e ∈ near H S X, v ∈ e) := by
  have two : (near H S X).card = 2 := two
  have bound (v : α) (hv : v ∈ X) := (md v).trans (inner_count hu hv _ (local_edges hX hv))
  obtain ⟨x,hx⟩ : X.Nonempty := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp hX
    exact ⟨z,group_fiber.mpr rfl⟩
  have b1 := bound x hx
  have c1 : ((near H S X).filter (fun g => x ∈ g)).card ≤ 2 := two ▸ card_filter_le _ _
  have big : r ≤ X.card := by
    by_contra no
    rw [Nat.choose_eq_zero_of_lt (by have := card_pos.mpr ⟨x,hx⟩; omega)] at b1
    omega
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (near H S X).card by omega)
  have se := (mem_filter.mp he).1
  have out := not_inside hc sub hX se (sep e se).1 (sep e se).2
  obtain ⟨v,vX,ve⟩ : ∃ v ∈ X, v ∉ e := by
    by_contra no
    have inside : X ⊆ e := fun v hv => by
      by_contra h
      exact no ⟨v,hv,h⟩
    exact out (eq_of_subset_of_card_le inside (by rw [hu e (sub se)]; exact big)).symm.subset
  have b2 := bound v vX
  have c2 : ((near H S X).filter (fun g => v ∈ g)).card ≤ 1 := by
    have : (near H S X).filter (fun g => v ∈ g) ⊆ (near H S X).erase e := fun g hg =>
      mem_erase.mpr ⟨fun h => ve (h ▸ (mem_filter.mp hg).2),(mem_filter.mp hg).1⟩
    have := card_le_card this
    rw [card_erase_of_mem he,two] at this
    exact this
  refine ⟨?_,?_⟩
  · by_contra lt
    have mono := Nat.choose_le_choose (r-1) (show X.card-1 ≤ s-3 by omega)
    have pas := Nat.choose_succ_succ (s-3) (r-2)
    rw [show (s-3).succ = s-2 by omega,show (r-2).succ = r-1 by omega] at pas
    have pos := Nat.choose_pos (show r-2 ≤ s-3 by omega)
    omega
  · intro eq
    rw [eq,show s-1-1 = s-2 by omega] at b2
    refine ⟨by omega,?_⟩
    intro u hu'
    by_contra no
    have b3 := bound u hu'
    rw [filter_eq_empty_iff.mpr (fun g hg h => no ⟨g,hg,h⟩),card_empty,eq,
      show s-1-1 = s-2 by omega] at b3
    omega

end OAMD.Profile

open Finset
namespace OAMD.Profile
open OAMD.Count OAMD.Weights

/-- Largest order of a middle bag that two joining edges can cover. -/
def reach (r d : ℕ) : ℕ :=
  if r = 2^(d-1) then (if r = 16 then 21 else 2*r - 3*2^(d-2)/2)
  else if r = 2^(d-1)+1 then 2*r - min (2^(d-2)+2) (3*2^(d-2)/2) else 0

theorem endpoint_degree {L d h t r s : ℕ} (hd : 3 ≤ d) (lower : 2^(d-1) ≤ r) (rs : r < s)
    (small : h < d*s) (cost : L*s+t*(s-1) ≤ h)
    (leaves : 2 ≤ L) (types : r/2+1 ≤ 2^(L-1)+t) :
    L+1=d ∧ t=1 ∧ h+1=d*s ∧ (r=2^(d-1) ∨ r=2^(d-1)+1) := by
  obtain ⟨z,rfl⟩ : ∃ z, s = z+1 := ⟨s-1,by omega⟩
  rw [Nat.add_sub_cancel] at cost
  have coarse := power_gap 1 (d-2) (by decide)
  rw [show 1+(d-2)=d-1 by omega] at coarse
  have ld : L < d := by
    by_contra hn
    have mon := Nat.mul_le_mul_right (z+1) (show d ≤ L by omega)
    omega
  have units : L+t ≤ d := by
    by_contra hn
    have mon := Nat.mul_le_mul_right z (show d+1 ≤ L+t by omega)
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at mon
    rw [Nat.mul_add,Nat.mul_one] at cost small
    omega
  have grow := power_gap (L-1) (d-1-L) (by omega)
  rw [show L-1+(d-1-L)=d-2 by omega] at grow
  have twice : 2^(d-1) = 2^(d-2)*2 := by
    rw [show d-1=d-2+1 by omega,Nat.pow_succ]
  have leaf : L+1=d := by omega
  have one : t=1 := by omega
  have eq : h+1=d*(z+1) := by
    rw [← leaf,Nat.add_mul,Nat.one_mul] at small ⊢
    rw [one,Nat.one_mul] at cost
    omega
  exact ⟨leaf,one,eq,by omega⟩

variable {α : Type*} [DecidableEq α] [Fintype α]
variable {H S : Finset (Finset α)} {e f A X : Finset α} {r s j D d : ℕ}

/-- Two separating edges that share one bag and supply every type leave it few vertices. -/
theorem pair_core (hu : Uniform r H) (hc : Connected H) (he : e ∈ H) (hf : f ∈ H)
    (se : e ∈ S) (sf : f ∈ S) {x y : α} (xe : x ∈ e) (yf : y ∈ f)
    (dx : bag H S x = X) (dy : bag H S y = X) {k : ℕ} (hk : 1 ≤ k) (half : r/2 = 2^k)
    (ae : (univ.image (part H e)).card = k+1) (af : (univ.image (part H f)).card = 2)
    (cov : ∀ j, 1 ≤ j → j ≤ r/2 → Offers H e j ∨ Offers H f j) :
    ∃ m w, (e ∩ X).card + m = r ∧ (f ∩ X).card + w ≤ r ∧
      (3*2^k ≤ 2*(m+w) ∨ (r = 2*2^k ∧ 2^k = 8 ∧ m+w = 11) ∨
        (r = 2*2^k+1 ∧ 2^k+2 ≤ m+w)) := by
  have two : 2 ≤ 2^k := Nat.pow_le_pow_right (n:=2) (by decide) hk
  -- the bag seen from an edge is one part of that edge
  have seen {g : Finset α} {z : α} (hg : g ∈ H) (sg : g ∈ S) (zg : z ∈ g)
      (dz : bag H S z = X) : g.filter (fun v => part H g v = part H g z) = g ∩ X := by
    ext v
    rw [mem_filter,mem_inter]
    refine and_congr_right (fun vg => ?_)
    rw [← incident_eq hg sg vg zg,← dz]
    exact group_fiber.symm
  have split {g : Finset α} {z : α} (hg : g ∈ H) (sg : g ∈ S) (zg : z ∈ g)
      (dz : bag H S z = X) :
      (g ∩ X).card + (g.filter (fun v => ¬ part H g v = part H g z)).card = r := by
    rw [← seen hg sg zg dz,card_filter_add_card_filter_not,hu g hg]
  let I := (univ.image (part H e)).erase (part H e x)
  let a (C : Finset α) := (e.filter (fun v => part H e v = C)).card
  have sum (T : Finset (Finset α)) :
      ∑ C ∈ T, a C = (e.filter (fun v => part H e v ∈ T)).card :=
    sum_card_fiberwise_eq_card_filter _ _ _
  have cI : I.card = k := by
    rw [card_erase_of_mem (mem_image_of_mem _ (mem_univ x)),ae]
    omega
  have tot : (e ∩ X).card + ∑ C ∈ I, a C = r := by
    rw [sum,← split he se xe dx]
    congr 2
    ext v
    simp [I]
  have posE : 0 < (e ∩ X).card :=
    card_pos.mpr ⟨x,mem_inter.mpr ⟨xe,dx ▸ group_fiber.mpr rfl⟩⟩
  have posF : 0 < (f ∩ X).card :=
    card_pos.mpr ⟨y,mem_inter.mpr ⟨yf,dy ▸ group_fiber.mpr rfl⟩⟩
  -- the other part of `f`
  have one : ((univ.image (part H f)).erase (part H f y)).card = 1 := by
    rw [card_erase_of_mem (mem_image_of_mem _ (mem_univ y)),af]
  obtain ⟨C,hC⟩ := card_eq_one.mp one
  have far (v : α) : part H f v ∈ ({C} : Finset (Finset α)) ↔ ¬ part H f v = part H f y := by
    rw [← hC,mem_erase]
    exact ⟨fun h => h.1,fun h => ⟨h,mem_image_of_mem _ (mem_univ v)⟩⟩
  let m := (f.filter (fun v => ¬ part H f v = part H f y)).card
  have mt : (f ∩ X).card + m = r := split hf sf yf dy
  have mp : 0 < m := by
    obtain ⟨c,cu,cy⟩ := exists_mem_ne (show 1 < (univ.image (part H f)).card by omega) (part H f y)
    obtain ⟨u,_,rfl⟩ := mem_image.mp cu
    obtain ⟨v,vf,rel⟩ := part_hits hc ⟨y,yf⟩ u
    exact card_pos.mpr ⟨v,mem_filter.mpr ⟨vf,fun h => cy ((part_eq.mpr rel).trans h)⟩⟩
  have sole (j) (h : Offers H f j) : j = min m (r-m) := by
    obtain ⟨T,ht,rfl⟩ := mem_image.mp (encode_offer h y)
    obtain ⟨tn,ts⟩ := mem_erase.mp ht
    have ts := mem_powerset.mp ts
    rw [hC,subset_singleton_iff] at ts
    have eq := ts.resolve_left tn
    subst eq
    unfold readCode
    simp only [far]
    rw [hu f hf]
  have bound := weight_bound (I:=I) (a:=a) (k:=k) (p:=2^k) (r:=r) (w:=min m (r-m)) hk rfl cI
    (by omega) (by omega) (by omega) (by omega) (by
      intro j lo hi ne
      have offer := (cov j lo (by omega)).resolve_right (fun h => ne (sole j h))
      obtain ⟨T,ht,eq⟩ := mem_image.mp (encode_offer offer x)
      obtain ⟨tn,ts⟩ := mem_erase.mp ht
      refine ⟨T,mem_powerset.mp ts,tn,?_⟩
      rw [← eq]
      unfold side readCode
      rw [sum,hu e he])
  exact ⟨_,_,tot,by omega,bound⟩

theorem lower_tight (hu : Uniform r H) (hc : Connected H) (md : MinDeg D H) (hD : 3 ≤ D)
    (sig : (s-2).choose (r-1) < D) (hr : 4 ≤ r) (rs : r < s) (hh : r < Fintype.card α)
    (host : ∃ n, Host r H n) (hd : 3 ≤ d) (lo : 2^(d-1) ≤ r)
    (short : Fintype.card α < d*s) :
    Fintype.card α + 1 = d*s ∧ D = (s-2).choose (r-1) + 1 ∧ s-1 ≤ reach r d := by
  have hl := leafless md (by omega)
  have all := ((existence hu hc (by omega) hh).mp host).resolve_left hl
  obtain ⟨S,sub,cov,_,sep,_,cap⟩ := split_selection hu (by
    intro j hj jr
    obtain ⟨A,e,he,c,eq,away⟩ := all j hj (by omega)
    exact ⟨e,he,A,c,away,eq⟩)
  obtain ⟨e0,he0,off0⟩ := cov 1 (by decide) (by omega)
  have sel : S.Nonempty := ⟨e0,he0⟩
  obtain ⟨x0,_⟩ := (separates off0).1
  let _ : Nonempty α := ⟨x0⟩
  let a (e : Finset α) := (univ.image (part H e)).card
  let deg := touches H S S
  let B := groups H S
  have ne : ∀ e ∈ S, e.Nonempty := fun e he => (sep e he).1
  have pos : ∀ X ∈ B, 1 ≤ deg X := fun X hX => positive_touches hc sel ne hX
  have leaf : ∀ X ∈ B, deg X = 1 → s ≤ X.card := fun X hX one =>
    leaf_size hu hc md (by omega) sig sub sep hX one
  have mid : ∀ X ∈ B, deg X = 2 → s-1 ≤ X.card ∧ (X.card = s-1 →
      D = (s-2).choose (r-1) + 1 ∧ ∀ v ∈ X, ∃ e ∈ near H S X, v ∈ e) := fun X hX two =>
    middle_size hu hc md hD sig (by omega) rs sub sep hX two
  let L := (B.filter (fun X => deg X = 1)).card
  let t := (B.filter (fun X => s-1 ≤ X.card ∧ deg X = 2)).card
  let u := ∑ X ∈ B, (deg X - 2)
  have q0 : (B.filter (fun X => X.card < s-1 ∧ deg X = 2)).card = 0 := by
    rw [card_eq_zero,filter_eq_empty_iff]
    rintro X hX ⟨lt,two⟩
    have := (mid X hX two).1
    omega
  have total : ∑ X ∈ B, X.card = Fintype.card α := group_total H S
  have cost : L*s + t*(s-1) ≤ Fintype.card α := by
    have h := size_budget B (fun X => X.card) deg (s-1)
      (fun X hX one => by have := leaf X hX one; omega)
    rw [show s-1+1 = s by omega,total] at h
    exact h
  obtain ⟨xs,len,tl,br,cp⟩ := excess_list S a (fun e he => (sep e he).2)
  have tree : B.card + S.card = 1 + ∑ e ∈ S, a e := degree_sum hc sub ne
  have inc : B.card + S.card = 1 + ∑ X ∈ B, deg X := incidence_identity hc sub ne
  have bal : (∑ X ∈ B, deg X) + L = 2*B.card + u := degree_balance B deg pos
  have edge := degree_budget B deg (fun X => X.card) (s-1)
  rw [q0] at edge
  have types := type_cap xs (L:=L) (t:=t) (q:=0) (u:=u) (Nat.zero_le _)
    (by omega) (by omega)
  have cover : r/2 ≤ xs.length + (xs.map bonus).sum := by rw [cp]; exact cap
  obtain ⟨lf,tw,eq,exc⟩ := endpoint_degree hd lo rs short cost (by omega) (by omega)
  -- the only bags are the leaves and one middle bag
  obtain ⟨X,hXt⟩ := card_eq_one.mp tw
  have Xm : X ∈ B.filter (fun X => s-1 ≤ X.card ∧ deg X = 2) := hXt ▸ mem_singleton_self X
  obtain ⟨XB,Xs,X2⟩ := mem_filter.mp Xm
  let B1 := B.filter (fun X => deg X = 1)
  let R := (B.filter (fun X => ¬ deg X = 1)).erase X
  have XR : X ∈ B.filter (fun X => ¬ deg X = 1) := mem_filter.mpr ⟨XB,by omega⟩
  have low : L*s ≤ ∑ Y ∈ B1, Y.card := by
    have := card_nsmul_le_sum B1 (fun Y => Y.card) s
      (fun Y hY => leaf Y (mem_filter.mp hY).1 (mem_filter.mp hY).2)
    rwa [Nat.nsmul_eq_mul] at this
  have parts : ∑ Y ∈ B1, Y.card + (X.card + ∑ Y ∈ R, Y.card) = Fintype.card α := by
    rw [add_sum_erase _ (fun Y => Y.card) XR,sum_filter_add_sum_filter_not,total]
  have ds : d*s = L*s + s := by rw [← lf,Nat.succ_mul]
  have Xc : X.card = s-1 := by omega
  have R0 : R = ∅ := by
    by_contra bad
    obtain ⟨Y,hY⟩ := ne_empty_iff_nonempty.mp bad
    have h1 := single_le_sum (f:=fun Y : Finset α => Y.card) (fun _ _ => Nat.zero_le _) hY
    obtain ⟨z,_,hz⟩ := mem_image.mp (mem_filter.mp (mem_erase.mp hY).2).1
    have h2 : 0 < Y.card := card_pos.mpr ⟨z,hz ▸ group_fiber.mpr rfl⟩
    change Y.card ≤ _ at h1
    omega
  obtain ⟨Deq,cov2⟩ := (mid X XB X2).2 Xc
  refine ⟨eq,Deq,?_⟩
  have Bc : B.card = L + 1 := by
    have h1 := card_filter_add_card_filter_not (s:=B) (fun X => deg X = 1)
    have h2 := card_erase_add_one XR
    rw [show (B.filter (fun X => ¬ deg X = 1)).erase X = ∅ from R0,card_empty] at h2
    change L + _ = _ at h1
    omega
  have u0 : u = 0 := by
    refine sum_eq_zero (fun Y hY => ?_)
    by_cases one : deg Y = 1
    · omega
    · by_cases hx : Y = X
      · subst hx; omega
      · have : Y ∈ R := mem_erase.mpr ⟨hx,mem_filter.mpr ⟨hY,one⟩⟩
        rw [R0] at this
        exact (notMem_empty _ this).elim
  have Sc : S.card = 2 := by omega
  have nearS : near H S X = S := eq_of_subset_of_card_le (filter_subset _ _)
    (by rw [Sc]; exact (show 2 ≤ (near H S X).card from X2.ge))
  obtain ⟨e,f,ef,hS⟩ := card_eq_two.mp Sc
  have eS : e ∈ S := by rw [hS]; exact mem_insert_self _ _
  have fS : f ∈ S := by rw [hS]; exact mem_insert_of_mem (mem_singleton_self _)
  have as : a e + a f = d + 1 := by
    have : ∑ g ∈ S, a g = a e + a f := by rw [hS,sum_pair ef]
    omega
  have ae := (sep e eS).2
  have af := (sep f fS).2
  change 2 ≤ a e at ae
  change 2 ≤ a f at af
  have cap2 : r/2 ≤ (2^(a e - 1) - 1) + (2^(a f - 1) - 1) := by
    have : ∑ g ∈ S, (2^(a g - 1) - 1) = (2^(a e - 1) - 1) + (2^(a f - 1) - 1) := by
      rw [hS,sum_pair ef]
    rw [← this]; exact cap
  have twice : 2^(d-1) = 2*2^(d-2) := by
    rw [show d-1=d-2+1 by omega,Nat.pow_succ,Nat.mul_comm]
  have half : r/2 = 2^(d-2) := by omega
  have which : a e = 2 ∨ a f = 2 := by
    by_contra bad
    have m := merge (x:=a e - 2) (y:=a f - 2) (by omega) (by omega)
    unfold bonus at m
    rw [show a e - 2 + 1 = a e - 1 by omega,show a f - 2 + 1 = a f - 1 by omega,
      show a e - 2 + (a f - 2) + 1 = d - 2 by omega] at m
    omega
  have meet (g) (hg : g ∈ S) : ∃ x ∈ g, bag H S x = X := by
    rw [← nearS] at hg
    exact mem_image.mp (mem_filter.mp hg).2
  obtain ⟨x,xe,dx⟩ := meet e eS
  obtain ⟨y,yf,dy⟩ := meet f fS
  have cov' (j) (lo : 1 ≤ j) (hi : j ≤ r/2) : Offers H e j ∨ Offers H f j := by
    obtain ⟨g,hg,h⟩ := cov j lo hi
    rw [hS] at hg
    rcases mem_insert.mp hg with rfl|hg
    · exact .inl h
    · exact .inr (mem_singleton.mp hg ▸ h)
  have join : X.card ≤ (e ∩ X).card + (f ∩ X).card := by
    have : X ⊆ (e ∩ X) ∪ (f ∩ X) := by
      intro v hv
      obtain ⟨g,hg,vg⟩ := cov2 v hv
      rw [nearS,hS] at hg
      rcases mem_insert.mp hg with rfl|hg
      · exact mem_union_left _ (mem_inter.mpr ⟨vg,hv⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨mem_singleton.mp hg ▸ vg,hv⟩)
    exact (card_le_card this).trans (card_union_le _ _)
  have finish : ∃ m w, X.card + (m + w) ≤ 2*r ∧
      (3*2^(d-2) ≤ 2*(m+w) ∨ (r = 2*2^(d-2) ∧ 2^(d-2) = 8 ∧ m+w = 11) ∨
        (r = 2*2^(d-2)+1 ∧ 2^(d-2)+2 ≤ m+w)) := by
    rcases which with h|h
    · obtain ⟨m,w,h1,h2,h3⟩ := pair_core hu hc (sub fS) (sub eS) fS eS yf xe dy dx
        (k:=d-2) (by omega) half (by change a f = _; omega) h
        (fun j lo hi => (cov' j lo hi).symm)
      exact ⟨m,w,by omega,h3⟩
    · obtain ⟨m,w,h1,h2,h3⟩ := pair_core hu hc (sub eS) (sub fS) eS fS xe yf dx dy
        (k:=d-2) (by omega) half (by change a e = _; omega) h cov'
      exact ⟨m,w,by omega,h3⟩
  obtain ⟨m,w,h1,h2⟩ := finish
  rw [Xc] at h1
  unfold reach
  rw [twice]
  split_ifs <;> omega

end OAMD.Profile

open Finset
namespace OAMD.Profile

section Budget
variable {α : Type*} [DecidableEq α] [Fintype α]
variable {H : Finset (Finset α)} {A X : Finset α} {r s D : ℕ}

omit [Fintype α] in
/-- All `r`-subsets of a block, and possibly one further edge, count towards the degree. -/
theorem block_degree (hr : 1 ≤ r) {v : α} (hv : v ∈ X)
    (all : ∀ g : Finset α, g.card = r → g ⊆ X → g ∈ H) :
    (X.card-1).choose (r-1) ≤ (H.filter (fun g => v ∈ g)).card ∧
    ((∃ g ∈ H, v ∈ g ∧ ¬ g ⊆ X) →
      (X.card-1).choose (r-1) + 1 ≤ (H.filter (fun g => v ∈ g)).card) := by
  let P := (X.erase v).powersetCard (r-1)
  let I := P.image (insert v)
  have out {g} (hg : g ∈ P) : v ∉ g := fun h =>
    (mem_erase.mp ((mem_powersetCard.mp hg).1 h)).1 rfl
  have cI : I.card = (X.card-1).choose (r-1) := by
    have inj : Set.InjOn (insert v : Finset α → Finset α) P := by
      intro a ha b hb eq
      change insert v a = insert v b at eq
      rw [← erase_insert (out (mem_coe.mp ha)),eq,erase_insert (out (mem_coe.mp hb))]
    rw [card_image_of_injOn inj,card_powersetCard,card_erase_of_mem hv]
  have inside : ∀ g ∈ I, g ⊆ X := by
    intro g hg
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hg
    exact insert_subset hv ((mem_powersetCard.mp ht).1.trans (erase_subset _ _))
  have sub : I ⊆ H.filter (fun g => v ∈ g) := by
    intro g hg
    have gx := inside g hg
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hg
    refine mem_filter.mpr ⟨all _ ?_ gx,mem_insert_self _ _⟩
    rw [card_insert_of_notMem (out ht),(mem_powersetCard.mp ht).2]
    omega
  refine ⟨cI ▸ card_le_card sub,?_⟩
  rintro ⟨g,gh,vg,no⟩
  have more : insert g I ⊆ H.filter (fun g => v ∈ g) :=
    insert_subset (mem_filter.mpr ⟨gh,vg⟩) sub
  have := card_le_card more
  rwa [card_insert_of_notMem (fun h => no (inside g h)),cI] at this

theorem budget_degree (hr : 3 ≤ r) (hh : r < Fintype.card α)
    (hu : Uniform r H) (hc : Connected H) (md : MinDeg D H) (hD : 2 ≤ D)
    (sig : (s-2).choose (r-1) < D)
    (all : ∀ j, 0 < j → j < r → ∃ B, Split H B j)
    (one : ∀ B, Split H B 1 → B.card = s) (n : ℕ) :
    Host r H n ↔ 2*Fintype.card α - 2*s ≤ n := by
  have hl := leafless md hD
  constructor
  · intro host
    obtain ⟨hn,hw⟩ := (sharp hu hc (by omega) hh n).1.mp host
    obtain ⟨b,hb⟩ := hw.resolve_left hl
    obtain ⟨X,hx,bx,_⟩ := hb 1 (by omega) (by omega)
    obtain ⟨Y,sy,_,yb⟩ := hb (r-1) (by omega) (by omega)
    have := one X hx
    have := one Yᶜ (flip_split' hu sy (by omega))
    have := card_add_card_compl Y
    omega
  · intro hn
    have ex : ∃ n, Host r H n := (existence hu hc (by omega) hh).mpr (.inr all)
    obtain ⟨m,hm,rest⟩ := (ceiling_degree hu hc md hD sig (by omega) hh ex).2
    exact ⟨m,by omega,rest⟩
where
  flip_split' {H : Finset (Finset α)} {A : Finset α} {j : ℕ} (hu : Uniform r H)
      (hs : Split H A (r-j)) (jr : j < r) : Split H Aᶜ j := by
    obtain ⟨g,hg,cg,sz,only⟩ := hs
    have flip (k : Finset α) : Cross Aᶜ k ↔ Cross A k := by
      simp only [Cross,mem_compl,not_not,and_comm]
    refine ⟨g,hg,(flip g).mpr cg,?_,fun k hk h => only k hk ((flip k).mp h)⟩
    rw [← sdiff_eq_inter_compl]
    have := card_inter_add_card_sdiff g A
    have := hu g hg
    omega

end Budget

/-- Some admissible hypergraph of order `h` has least host order exactly `2h-2s`. -/
def Reaches (r D s h : ℕ) :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (H : Finset (Finset α)),
    Fintype.card α = h ∧ Uniform r H ∧ Connected H ∧ MinDeg D H ∧
    ∀ n, Host r H n ↔ 2*h - 2*s ≤ n

section Star
variable {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
variable {r s D : ℕ} {e A : Finset α} {f : α → ι}

theorem star_single (hr : 3 ≤ r) (big : ∀ i, r < (cell f i).card)
    (pos : ∀ i, 0 < mass f e i) (small : ∀ i, mass f e i = 1 → (cell f i).card = s)
    (hs : Split (star f r e) A 1) : A.card = s := by
  obtain ⟨g,hg,cg,one,only⟩ := hs
  obtain ⟨x,hx,xa⟩ := cg.1
  obtain ⟨y,_,ya⟩ := cg.2
  have ce := star_cut hr big pos ⟨x,xa⟩ ⟨y,mem_compl.mpr ya⟩ g only
  have he := only e ((star_mem _).mpr (.inl rfl)) ce
  subst g
  obtain ⟨z,hz⟩ := card_eq_one.mp one
  have single : ∀ v ∈ e, v ∈ A → v = x := by
    intro v hv va
    have a : v ∈ e ∩ A := mem_inter.mpr ⟨hv,va⟩
    have b : x ∈ e ∩ A := mem_inter.mpr ⟨hx,xa⟩
    rw [hz,mem_singleton] at a b
    exact a.trans b.symm
  have eq : A = cell f (f x) := by
    ext v
    rw [in_cell]
    constructor
    · intro va
      obtain ⟨u,hu,fu⟩ := contact pos (f v)
      have ux := single u hu (rigid hr big e only fu.symm va)
      exact fu.symm.trans (congrArg f ux)
    · intro h
      exact rigid hr big e only h.symm xa
  rw [eq]
  apply small
  unfold mass
  rw [show e.filter (fun v => f v = f x) = e ∩ A by ext; simp [eq,in_cell]]
  exact one

theorem star_degree (hr : 1 ≤ r) (big : ∀ i, s ≤ (cell f i).card)
    (su : D ≤ (s-1).choose (r-1)) : MinDeg D (star f r e) := by
  intro v
  have h := (block_degree (H:=star f r e) (X:=cell f (f v)) hr (in_cell.mpr rfl)
    (fun g sz sub => (star_mem g).mpr (.inr ⟨sz,_,sub⟩))).1
  exact (su.trans (Nat.choose_le_choose _ (Nat.sub_le_sub_right (big _) 1))).trans h

end Star

theorem weighted_degree {ι : Type} [Fintype ι] [DecidableEq ι] (b w : ι → ℕ) {r s D h : ℕ}
    (hr : 3 ≤ r) (hh : r < h) (rs : r < s) (hD : 2 ≤ D)
    (sig : (s-2).choose (r-1) < D) (su : D ≤ (s-1).choose (r-1))
    (pop : ∑ i, b i = h) (total : ∑ i, w i = r)
    (big : ∀ i, s ≤ b i) (pos : ∀ i, 0 < w i) (room : ∀ i, w i ≤ b i)
    (small : ∀ i, w i = 1 → b i = s)
    (full : ∀ j, 0 < j → j < r → ∃ S : Finset ι, ∑ i ∈ S, w i = j) : Reaches r D s h := by
  let α := Σ i, Fin (b i)
  let f : α → ι := Sigma.fst
  have card : Fintype.card α = h := by simp [α,Fintype.card_sigma,pop]
  have sizes : ∀ i, (cell f i).card = b i := fibre_size b
  obtain ⟨e,se,wt⟩ := prescribe f w (fun i => by rw [sizes]; exact room i)
  rw [total] at se
  have sz : ∀ i, r < (cell f i).card := fun i => by rw [sizes]; exact rs.trans_le (big i)
  have ne : ∀ i, 0 < mass f e i := fun i => by rw [wt]; exact pos i
  obtain ⟨hu,hc,_⟩ := star_facts hr sz ne se
  have md : MinDeg D (star f r e) :=
    star_degree (s:=s) (by omega) (fun i => by rw [sizes]; exact big i) su
  refine ⟨α,inferInstance,inferInstance,star f r e,card,hu,hc,md,?_⟩
  intro n
  rw [← card]
  apply budget_degree hr (by omega) hu hc md hD sig
  · intro j hj jr
    obtain ⟨S,hs⟩ := full j hj jr
    apply star_split se hj jr S
    exact (sum_congr rfl (fun i _ => wt i)).trans hs
  · intro B hs
    apply star_single hr sz ne _ hs
    intro i hi
    rw [sizes]
    exact small i ((wt i).symm.trans hi)

theorem fin_digits (k : ℕ) : (∑ i : Fin k, 2^i.val) + 1 = 2^k ∧
    ∀ q : ℕ, q < 2^k → ∃ T : Finset (Fin k), ∑ i ∈ T, 2^i.val = q := by
  obtain ⟨total,rep⟩ := digits k
  refine ⟨by rw [Fin.sum_univ_eq_sum_range (fun i => 2^i)]; exact total,?_⟩
  intro q hq
  obtain ⟨T,sub,ct⟩ := rep q hq
  let g : {i // i ∈ T} ↪ Fin k := ⟨fun i => ⟨i.val,mem_range.mp (sub i.property)⟩,
    fun x y eq => Subtype.ext (congrArg Fin.val eq)⟩
  refine ⟨T.attach.map g,?_⟩
  rw [sum_map]
  exact (sum_attach T (fun i => 2^i)).trans ct

theorem binary_degree {k r s D h : ℕ} (hk : 1 ≤ k) (hr : 3 ≤ r) (lo : 2^k ≤ r)
    (hi : r < 2^(k+1)) (rs : r < s) (hD : 2 ≤ D)
    (sig : (s-2).choose (r-1) < D) (su : D ≤ (s-1).choose (r-1))
    (hh : (k+1)*s ≤ h) : Reaches r D s h := by
  let t := r+1-2^k
  let z := h-(k+1)*s
  let w : Option (Fin k) → ℕ := fun i => i.elim t (fun x => 2^x.val)
  obtain ⟨m,wm⟩ : ∃ m, w m ≠ 1 := by
    by_cases h2 : 2 ≤ k
    · exact ⟨some ⟨1,h2⟩,by change 2^1 ≠ 1; decide⟩
    · refine ⟨none,?_⟩
      have : k = 1 := by omega
      subst this
      change r+1-2^1 ≠ 1
      omega
  let b : Option (Fin k) → ℕ := fun i => s + if i = m then z else 0
  rw [Nat.pow_succ] at hi
  have lt : r < h := by rw [Nat.succ_mul] at hh; omega
  have big : ∀ i, s ≤ b i := by intro i; unfold b; omega
  have pos : ∀ i, 0 < w i := by
    rintro (_|i)
    · change 0 < t
      unfold t
      omega
    exact Nat.two_pow_pos _
  have room : ∀ i, w i ≤ b i := by
    intro i
    have a := big i
    cases i with
    | none => change t ≤ _; unfold t; omega
    | some x =>
      change 2^x.val ≤ _
      have := Nat.pow_le_pow_right (by decide : 0 < 2) x.isLt.le
      omega
  have small : ∀ i, w i = 1 → b i = s := by
    intro i hi
    have ne : i ≠ m := by rintro rfl; exact wm hi
    simp [b,ne]
  obtain ⟨total,rep⟩ := fin_digits k
  have plain (q : ℕ) (hq : q < 2^k) :
      ∃ S : Finset (Option (Fin k)), none ∉ S ∧ ∑ i ∈ S, w i = q := by
    obtain ⟨T,ct⟩ := rep q hq
    exact ⟨T.map Function.Embedding.some,by simp,by rw [sum_map]; exact ct⟩
  apply weighted_degree b w hr lt rs hD sig su _ _ big pos room small
  · intro j _ jr
    by_cases bound : j < 2^k
    · obtain ⟨S,_,eq⟩ := plain j bound
      exact ⟨S,eq⟩
    obtain ⟨S,ne,eq⟩ := plain (j-t) (by unfold t; omega)
    refine ⟨insert none S,?_⟩
    rw [sum_insert ne,eq]
    change t+(j-t) = j
    unfold t
    omega
  · unfold b
    rw [sum_add_distrib]
    simp only [sum_const,card_univ,Fintype.card_option,Fintype.card_fin,Nat.nsmul_eq_mul]
    have sz : (∑ i : Option (Fin k), if i = m then z else 0) = z := by simp
    rw [sz]
    unfold z
    omega
  · rw [Fintype.sum_option]
    change t + (∑ i : Fin k, 2^i.val) = r
    unfold t
    omega

section Twin
variable {α ι : Type} [Fintype α] [DecidableEq α] [DecidableEq ι]
variable {r s j D : ℕ} {e b A : Finset α} {f : α → ι} {c : ι}

theorem twin_internal (i : ι) (g : Finset α) (sz : g.card = r) (sub : g ⊆ cell f i) :
    g ∈ twin f r e b := (twin_mem _).mpr (.inr (.inr ⟨sz,i,sub⟩))

/-- Two joining edges sharing a complete central block of order at least `r`. -/
structure Frame (f : α → ι) (c : ι) (r s : ℕ) (e b : Finset α) : Prop where
  large : 3 ≤ r
  room : r < s
  centre : r ≤ (cell f c).card
  outer : ∀ i, i ≠ c → (cell f i).card = s
  left : e.card = r
  right : b.card = r
  light : 2 ≤ mass f e c
  heavy : 2 ≤ mass f b c
  outE : ∃ x ∈ e, f x ≠ c
  outB : ∃ x ∈ b, f x ≠ c
  cover : ∀ x, f x = c → x ∈ e ∨ x ∈ b
  link : (cell f c).card = r → ∃ x ∈ e, x ∈ b
  touch : ∀ i, ∃ x, (x ∈ e ∨ x ∈ b) ∧ f x = i

variable (L : Frame f c r s e b)
include L

theorem frame_uniform : Uniform r (twin f r e b) := by
  intro g hg
  rcases (twin_mem g).mp hg with h|h|h
  · rw [h,L.right]
  · rw [h,L.left]
  exact h.1

theorem frame_degree (sc : s-1 ≤ (cell f c).card) (su : D ≤ (s-1).choose (r-1))
    (sm : D ≤ (s-2).choose (r-1) + 1) : MinDeg D (twin f r e b) := by
  intro v
  have h := block_degree (H:=twin f r e b) (X:=cell f (f v)) (by have := L.large; omega)
    (in_cell.mpr rfl) (fun g sz sub => twin_internal (f v) g sz sub)
  by_cases hc : f v = c
  · refine le_trans ?_ (h.2 ?_)
    · rw [hc]
      have := Nat.choose_le_choose (r-1) (show s-2 ≤ (cell f c).card-1 by omega)
      omega
    · have far (g : Finset α) (o : ∃ x ∈ g, f x ≠ c) : ¬ g ⊆ cell f (f v) := by
        obtain ⟨x,hx,ne⟩ := o
        exact fun sub => ne ((in_cell.mp (sub hx)).trans hc)
      rcases L.cover v hc with m|m
      · exact ⟨e,(twin_mem _).mpr (.inr (.inl rfl)),m,far e L.outE⟩
      · exact ⟨b,(twin_mem _).mpr (.inl rfl),m,far b L.outB⟩
  · have := h.1
    rw [L.outer _ hc] at this
    exact su.trans this

theorem frame_rigid (bad : Finset α) (only : ∀ g ∈ twin f r e b, Cross A g → g = bad)
    {x y : α} (same : f x = f y) (hx : x ∈ A) : y ∈ A := by
  by_contra hy
  have wide (big : r < (cell f (f x)).card) : False := by
    obtain ⟨g,sub,sz,u,v,ne⟩ := OAMD.Selection.avoidOne L.large
      (cell f (f x)) big x y (in_cell.mpr rfl) (in_cell.mpr same.symm) bad
    exact ne (only g (twin_internal (f:=f) _ g sz sub) ⟨⟨x,u,hx⟩,y,v,hy⟩)
  by_cases h : f x = c
  swap
  · exact wide (by rw [L.outer _ h]; exact L.room)
  by_cases eq : (cell f c).card = r
  swap
  · exact wide (by rw [h]; have := L.centre; omega)
  have cen : cell f c = bad := only _ (twin_internal (f:=f) c _ eq (Subset.refl _))
    ⟨⟨x,in_cell.mpr h,hx⟩,y,in_cell.mpr (same.symm.trans h),hy⟩
  have rule (g : Finset α) (hg : g ∈ twin f r e b) (o : ∃ t ∈ g, f t ≠ c)
      ⦃u v : α⦄ (hu : u ∈ g) (hv : v ∈ g) (ha : u ∈ A) : v ∈ A := by
    by_contra hv'
    obtain ⟨t,ht,ne⟩ := o
    have eq := only g hg ⟨⟨u,hu,ha⟩,v,hv,hv'⟩
    rw [eq,← cen] at ht
    exact ne (in_cell.mp ht)
  obtain ⟨z,ze,zb⟩ := L.link eq
  have left := rule e ((twin_mem _).mpr (.inr (.inl rfl))) L.outE
  have right := rule b ((twin_mem _).mpr (.inl rfl)) L.outB
  have za : z ∈ A := (L.cover x h).elim (fun t => left t ze hx) (fun t => right t zb hx)
  exact hy ((L.cover y (same.symm.trans h)).elim (fun t => left ze t za) (fun t => right zb t za))

theorem frame_connected : Connected (twin f r e b) := by
  rintro P ⟨x,hx⟩ ⟨y,hy⟩
  by_contra no
  have only : ∀ g ∈ twin f r e b, Cross P g → g = e := fun g hg t => (no ⟨g,hg,t⟩).elim
  have rule (g : Finset α) (hg : g ∈ twin f r e b)
      ⦃u v : α⦄ (hu : u ∈ g) (hv : v ∈ g) (ha : u ∈ P) : v ∈ P := by
    by_contra hv'
    exact no ⟨g,hg,⟨u,hu,ha⟩,v,hv,hv'⟩
  obtain ⟨p,pe,pc⟩ := mass_point (show 0 < mass f e c by have := L.light; omega)
  obtain ⟨q,qb,qc⟩ := mass_point (show 0 < mass f b c by have := L.heavy; omega)
  obtain ⟨u,hu,fu⟩ := L.touch (f x)
  obtain ⟨v,hv,fv⟩ := L.touch (f y)
  have left := rule e ((twin_mem _).mpr (.inr (.inl rfl)))
  have right := rule b ((twin_mem _).mpr (.inl rfl))
  have up := frame_rigid L e only fu.symm hx
  have pP : p ∈ P := hu.elim (fun t => left t pe up)
    (fun t => frame_rigid L e only (qc.trans pc.symm) (right t qb up))
  have qP : q ∈ P := frame_rigid L e only (pc.trans qc.symm) pP
  have vp : v ∈ P := hv.elim (fun t => left pe t pP) (fun t => right qb t qP)
  exact (mem_compl.mp hy) (frame_rigid L e only fv vp)

theorem frame_one (hs : Split (twin f r e b) A 1) : A.card = s := by
  obtain ⟨g,hg,cg,one,only⟩ := hs
  obtain ⟨x,hx,xa⟩ := cg.1
  obtain ⟨y,hy,ya⟩ := cg.2
  have which : g = e ∨ g = b := by
    rcases (twin_mem g).mp hg with h|h|⟨_,i,sub⟩
    · exact .inr h
    · exact .inl h
    exact (ya (frame_rigid L g only ((in_cell.mp (sub hx)).trans
      (in_cell.mp (sub hy)).symm) xa)).elim
  have outside : ∀ v ∈ A, f v ≠ c := by
    intro v va vc
    have low : 2 ≤ mass f g c := which.elim (fun h => h.symm ▸ L.light) (fun h => h.symm ▸ L.heavy)
    have sub : g.filter (fun t => f t = c) ⊆ g ∩ A := by
      intro t h
      obtain ⟨ht,tc⟩ := mem_filter.mp h
      exact mem_inter.mpr ⟨ht,frame_rigid L g only (vc.trans tc.symm) va⟩
    have le := card_le_card sub
    unfold mass at low
    omega
  have touch : ∀ v ∈ A, ∃ t ∈ g, f t = f v := by
    intro v va
    obtain ⟨u,hu,fu⟩ := L.touch (f v)
    have ua := frame_rigid L g only fu.symm va
    have step (k : Finset α) (hk : k ∈ twin f r e b) (pos : 2 ≤ mass f k c)
        (m : u ∈ k) : k = g := by
      obtain ⟨z,hz⟩ := card_pos.mp (show 0 < mass f k c by omega)
      obtain ⟨zk,zc⟩ := mem_filter.mp hz
      exact only k hk ⟨⟨u,m,ua⟩,z,zk,fun za => outside z za zc⟩
    have eq : u ∈ g := by
      rcases hu with l|r'
      · rwa [← step e ((twin_mem _).mpr (.inr (.inl rfl))) L.light l]
      rwa [← step b ((twin_mem _).mpr (.inl rfl)) L.heavy r']
    exact ⟨u,eq,fu⟩
  obtain ⟨z,hz⟩ := card_eq_one.mp one
  have eq : A = cell f (f x) := by
    ext v
    rw [in_cell]
    constructor
    · intro va
      obtain ⟨t,tg,ft⟩ := touch v va
      have a : t ∈ g ∩ A := mem_inter.mpr ⟨tg,frame_rigid L g only ft.symm va⟩
      have b' : x ∈ g ∩ A := mem_inter.mpr ⟨hx,xa⟩
      rw [hz,mem_singleton] at a b'
      exact ft.symm.trans (congrArg f (a.trans b'.symm))
    · exact fun same => frame_rigid L g only same.symm xa
  rw [eq,L.outer _ (outside x xa)]

omit L in
theorem cover_edge {l : ι} (ne : l ≠ c) {q w : ℕ} (sum : w+q = r)
    (qc : q ≤ (cell f c).card) (wl : w ≤ (cell f l).card)
    (join : (cell f c).card ≤ mass f e c + q) :
    ∃ b : Finset α, b.card = r ∧ mass f b c = q ∧ mass f b l = w ∧
      (∀ x ∈ b, f x = c ∨ f x = l) ∧ (∀ x, f x = c → x ∈ e ∨ x ∈ b) ∧
      ((cell f c).card < mass f e c + q → ∃ x ∈ e, x ∈ b) := by
  let C := cell f c
  have ct : (e ∩ C).card = mass f e c := by
    rw [show e ∩ C = e.filter (fun x => f x = c) by ext; simp [C,in_cell]]
    rfl
  have rem := card_sdiff_add_card_inter C e
  rw [inter_comm,ct] at rem
  change C.card ≤ _ at join
  obtain ⟨E,sub,dc,ds⟩ := exists_subsuperset_card_eq
    (show C \ e ⊆ C from sdiff_subset) (show (C \ e).card ≤ q by omega) qc
  obtain ⟨T,tl,ts⟩ := exists_subset_card_eq wl
  have a : ∀ x ∈ E, f x = c := fun _ h => in_cell.mp (dc h)
  have z : ∀ x ∈ T, f x = l := fun _ h => in_cell.mp (tl h)
  have dis : Disjoint E T := disjoint_left.mpr (fun {x} d t => ne ((z x t).symm.trans (a x d)))
  have filterE : (E ∪ T).filter (fun x => f x = c) = E := by
    ext x
    rw [mem_filter,mem_union]
    exact ⟨fun h => h.1.resolve_right (fun t => ne ((z x t).symm.trans h.2)),
      fun d => ⟨.inl d,a x d⟩⟩
  have filterT : (E ∪ T).filter (fun x => f x = l) = T := by
    ext x
    rw [mem_filter,mem_union]
    exact ⟨fun h => h.1.resolve_left (fun d => ne (h.2.symm.trans (a x d))),
      fun t => ⟨.inr t,z x t⟩⟩
  refine ⟨E ∪ T,?_,?_,?_,?_,?_,?_⟩
  · rw [card_union_of_disjoint dis,ds,ts]
    omega
  · rw [mass,filterE,ds]
  · rw [mass,filterT,ts]
  · intro x hx
    exact (mem_union.mp hx).imp (a x) (z x)
  · intro x hx
    by_cases m : x ∈ e
    · exact .inl m
    exact .inr (mem_union_left _ (sub (mem_sdiff.mpr ⟨in_cell.mpr hx,m⟩)))
  · intro strict
    change C.card < _ at strict
    by_contra no
    have bad : E ⊆ C \ e := fun x dx => mem_sdiff.mpr
      ⟨dc dx,fun ex => no ⟨x,ex,mem_union_left _ dx⟩⟩
    have := card_le_card bad
    omega

end Twin

/-- One vertex is saved by any weight system whose subset sums miss only the type `w`. -/
theorem save_one {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (a : κ → ℕ)
    {r s D w m : ℕ} (hr : 4 ≤ r) (rs : r < s) (hD : 2 ≤ D)
    (sig : (s-2).choose (r-1) < D) (su : D ≤ (s-1).choose (r-1))
    (sm : D ≤ (s-2).choose (r-1) + 1)
    (pos : ∀ i, 0 < a i) (total : ∑ i, a i = m) (wp : 1 ≤ w) (wr : w+2 ≤ r) (mr : m+2 ≤ r)
    (join : s-1+m+w ≤ 2*r) (strict : m+w < r)
    (rep : ∀ j, 0 < j → j ≤ r/2 → j = w ∨ ∃ T : Finset κ, ∑ i ∈ T, a i = j ∨ ∑ i ∈ T, a i = r-j) :
    Reaches r D s ((Fintype.card κ+2)*s-1) := by
  let ι := Option (Option κ)
  let c : ι := none
  let l : ι := some none
  let v : ι → ℕ := fun i => match i with
    | none => r-m
    | some none => 0
    | some (some x) => a x
  let b0 : ι → ℕ := fun i => match i with
    | none => s-1
    | some _ => s
  have pop : (∑ i, b0 i) = (Fintype.card κ+2)*s-1 := by
    rw [Fintype.sum_option]
    change s-1 + (∑ _ : Option κ, s) = _
    rw [sum_const,card_univ,Fintype.card_option,Nat.nsmul_eq_mul,
      show Fintype.card κ+2 = Fintype.card κ+1+1 by omega,Nat.succ_mul (Fintype.card κ+1)]
    omega
  have sum : (∑ i, v i) = r := by
    rw [Fintype.sum_option,Fintype.sum_option]
    change (r-m) + (0 + (∑ i : κ, a i)) = r
    omega
  have each (x : κ) : a x ≤ m := total ▸ single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ x)
  have room : ∀ i, v i ≤ b0 i := by
    rintro (_|(_|x))
    · change r-m ≤ s-1
      omega
    · exact Nat.zero_le _
    change a x ≤ s
    have := each x
    omega
  let α := Σ i, Fin (b0 i)
  let f : α → ι := Sigma.fst
  have card : Fintype.card α = (Fintype.card κ+2)*s-1 := by simp [α,Fintype.card_sigma,pop]
  have sizes : ∀ i, (cell f i).card = b0 i := fibre_size b0
  have cen : (cell f c).card = s-1 := sizes c
  have last : (cell f l).card = s := sizes l
  obtain ⟨e,se,wt⟩ := prescribe f v (fun i => by rw [sizes]; exact room i)
  rw [sum] at se
  have ec : mass f e c = r-m := wt c
  have el : mass f e l = 0 := wt l
  have ea (i : κ) : mass f e (some (some i)) = a i := wt _
  obtain ⟨b,sb,bc,bl,avoid,cover,link⟩ := cover_edge (f:=f) (e:=e) (r:=r) (l:=l) (c:=c)
    (q:=r-w) (w:=w) (by simp [l,c]) (by omega) (by omega) (by omega) (by omega)
  have outer : ∀ i, i ≠ c → (cell f i).card = s := by
    rintro (_|i) h
    · exact (h rfl).elim
    exact sizes (some i)
  have lay : Frame f c r s e b := by
    refine ⟨by omega,rs,by omega,outer,se,sb,by omega,by omega,?_,?_,cover,
      fun h => link (by omega),?_⟩
    · obtain ⟨i⟩ := (inferInstance : Nonempty κ)
      obtain ⟨x,hx,fx⟩ := mass_point (show 0 < mass f e (some (some i)) by rw [ea]; exact pos i)
      exact ⟨x,hx,by rw [fx]; simp [c]⟩
    · obtain ⟨x,hx,fx⟩ := mass_point (show 0 < mass f b l by omega)
      exact ⟨x,hx,by rw [fx]; simp [l,c]⟩
    · rintro (_|(_|i))
      · obtain ⟨x,hx,fx⟩ := mass_point (show 0 < mass f e c by omega)
        exact ⟨x,.inl hx,fx⟩
      · obtain ⟨x,hx,fx⟩ := mass_point (show 0 < mass f b l by omega)
        exact ⟨x,.inr hx,fx⟩
      obtain ⟨x,hx,fx⟩ := mass_point (show 0 < mass f e (some (some i)) by rw [ea]; exact pos i)
      exact ⟨x,.inl hx,fx⟩
  let H := twin f r e b
  have hu := frame_uniform lay
  have hc := frame_connected lay
  have md : MinDeg D H := frame_degree lay (by omega) su sm
  have direct : ∀ j, 0 < j → j < r → (T : Finset κ) → ∑ i ∈ T, a i = j → ∃ B, Split H B j := by
    intro j hj jr T ct
    let g : κ ↪ ι := ⟨fun i => some (some i),fun x y h => Option.some.inj (Option.some.inj h)⟩
    apply twin_split se hj jr (T.map g)
    · rw [sum_map,← ct]
      exact sum_congr rfl (fun i _ => ea i)
    · intro x hx h
      obtain ⟨i,_,hgi⟩ := mem_map.mp h
      have hx' := avoid x hx
      rw [← hgi] at hx'
      change some (some i) = none ∨ some (some i) = some none at hx'
      simp at hx'
  have half : ∀ j, 0 < j → j ≤ r/2 → ∃ B, Split H B j := by
    intro j hj bound
    rcases rep j hj bound with rfl|⟨T,h|h⟩
    · unfold H
      rw [twin_exchange]
      apply twin_split sb hj (by omega) {l} (by rw [sum_singleton,bl])
      intro x hx h
      have : 0 < mass f e l := card_pos.mpr
        ⟨x,mem_filter.mpr ⟨hx,mem_singleton.mp h⟩⟩
      omega
    · exact direct j hj (by omega) T h
    · obtain ⟨B,hB⟩ := direct (r-j) (by omega) (by omega) T h
      exact ⟨Bᶜ,flip_split hu hB (by omega)⟩
  have full : ∀ j, 0 < j → j < r → ∃ B, Split H B j := by
    intro j hj jr
    by_cases cut : j ≤ r/2
    · exact half j hj cut
    obtain ⟨B,hB⟩ := half (r-j) (by omega) (by omega)
    exact ⟨Bᶜ,flip_split hu hB jr⟩
  have hh : r < Fintype.card α := by
    rw [card,show Fintype.card κ+2 = Fintype.card κ+1+1 by omega,
      Nat.succ_mul (Fintype.card κ+1),Nat.succ_mul (Fintype.card κ)]
    omega
  refine ⟨α,inferInstance,inferInstance,H,card,hu,hc,md,?_⟩
  intro n
  rw [← card]
  exact budget_degree (by omega) hh hu hc md hD sig full (fun _ h => frame_one lay h) n

end OAMD.Profile

open Finset
namespace OAMD.Profile

/-- The weights `1,2,4,…,p/4` together with `p/2+1`; the missing type is `p/2`. -/
theorem save_even {k r s D : ℕ} (hr : 4 ≤ r) (half : r/2 = 2*2^k) (rs : r < s) (hD : 2 ≤ D)
    (sig : (s-2).choose (r-1) < D) (su : D ≤ (s-1).choose (r-1))
    (sm : D ≤ (s-2).choose (r-1) + 1) (join : s-1+3*2^k ≤ 2*r) :
    Reaches r D s ((k+3)*s-1) := by
  have pp := Nat.two_pow_pos k
  let a : Option (Fin k) → ℕ := fun i => i.elim (2^k+1) (fun x => 2^x.val)
  obtain ⟨total,rep⟩ := fin_digits k
  have plain (q : ℕ) (hq : q < 2^k) :
      ∃ T : Finset (Option (Fin k)), none ∉ T ∧ ∑ i ∈ T, a i = q := by
    obtain ⟨T,ct⟩ := rep q hq
    exact ⟨T.map Function.Embedding.some,by simp,by rw [sum_map]; exact ct⟩
  have h := save_one a (w:=2^k) (m:=2*2^k) hr rs hD sig su sm (by
      rintro (_|x)
      · exact Nat.succ_pos _
      · exact Nat.two_pow_pos _) (by
      rw [Fintype.sum_option]
      change 2^k+1 + ∑ i : Fin k, 2^i.val = _
      omega) pp (by omega) (by omega) (by omega) (by omega) (by
      intro j hj hi
      rcases Nat.lt_trichotomy j (2^k) with lt|eq|gt
      · obtain ⟨T,_,ct⟩ := plain j lt
        exact .inr ⟨T,.inl ct⟩
      · exact .inl eq
      · obtain ⟨T,ne,ct⟩ := plain (j-(2^k+1)) (by omega)
        refine .inr ⟨insert none T,.inl ?_⟩
        rw [sum_insert ne,ct]
        change 2^k+1+(j-(2^k+1)) = j
        omega)
  rwa [Fintype.card_option,Fintype.card_fin,show k+1+2 = k+3 by omega] at h

/-- The weights `2,3,4,8,…,p/2`; the missing type is `1`. -/
theorem save_odd {k r s D : ℕ} (hr : 4 ≤ r) (odd : r = 2*(4*2^k)+1) (rs : r < s) (hD : 2 ≤ D)
    (sig : (s-2).choose (r-1) < D) (su : D ≤ (s-1).choose (r-1))
    (sm : D ≤ (s-2).choose (r-1) + 1) (join : s-1+(4*2^k+2) ≤ 2*r) :
    Reaches r D s ((k+4)*s-1) := by
  have pp := Nat.two_pow_pos k
  let a : Option (Option (Fin k)) → ℕ :=
    fun i => i.elim 2 (fun y => y.elim 3 (fun x => 4*2^x.val))
  obtain ⟨total,rep⟩ := fin_digits k
  have plain (q : ℕ) (hq : q < 2^k) :
      ∃ T : Finset (Option (Option (Fin k))), none ∉ T ∧ some none ∉ T ∧ ∑ i ∈ T, a i = 4*q := by
    obtain ⟨T,ct⟩ := rep q hq
    refine ⟨(T.map Function.Embedding.some).map Function.Embedding.some,by simp,by simp,?_⟩
    rw [sum_map,sum_map,← ct,mul_sum]
    rfl
  have all : ∑ i, a i = 4*2^k+1 := by
    rw [Fintype.sum_option,Fintype.sum_option]
    change 2 + (3 + ∑ i : Fin k, 4*2^i.val) = _
    rw [← mul_sum]
    omega
  have h := save_one a (w:=1) (m:=4*2^k+1) hr rs hD sig su sm (by
      rintro (_|_|x)
      · exact Nat.succ_pos 1
      · exact Nat.succ_pos 2
      · exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)) all
      le_rfl (by omega) (by omega) (by omega) (by omega) (by
      intro j hj hi
      by_cases one : j = 1
      · exact .inl one
      right
      by_cases last : j = 4*2^k
      · exact ⟨univ,.inr (by rw [all]; omega)⟩
      have a2 : a none = 2 := rfl
      have a3 : a (some none) = 3 := rfl
      obtain ⟨T,n2,n3,ct⟩ := plain (if j%4 = 1 then j/4-1 else j/4) (by split <;> omega)
      by_cases r0 : j%4 = 0
      · rw [ite_eq_right (by omega)] at ct
        exact ⟨T,.inl (by omega)⟩
      by_cases r2 : j%4 = 2
      · rw [ite_eq_right (by omega)] at ct
        exact ⟨insert none T,.inl (by rw [sum_insert n2,ct,a2]; omega)⟩
      by_cases r3 : j%4 = 3
      · rw [ite_eq_right (by omega)] at ct
        exact ⟨insert (some none) T,.inl (by rw [sum_insert n3,ct,a3]; omega)⟩
      rw [ite_eq_left (by omega)] at ct
      refine ⟨insert none (insert (some none) T),.inl ?_⟩
      rw [sum_insert (by simp [n2]),sum_insert n3,ct,a2,a3]
      omega)
  rwa [Fintype.card_option,Fintype.card_option,Fintype.card_fin,
    show k+1+1+2 = k+4 by omega] at h

/-- At edge size 16 the weights `1,3,5` do better. -/
theorem save_sixteen {s D : ℕ} (rs : 16 < s) (hD : 2 ≤ D)
    (sig : (s-2).choose 15 < D) (su : D ≤ (s-1).choose 15)
    (sm : D ≤ (s-2).choose 15 + 1) (join : s-1 ≤ 21) : Reaches 16 D s (5*s-1) := by
  have rep : ∀ j : Fin 9, 0 < j.val → j.val = 2 ∨ ∃ T : Finset (Fin 3),
      ∑ i ∈ T, (2*i.val+1) = j.val ∨
      ∑ i ∈ T, (2*i.val+1) = 16-j.val := by decide
  exact save_one (r:=16) (fun i : Fin 3 => 2*i.val+1) (w:=2) (m:=9) (by decide) rs hD sig su sm
    (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by decide)
    (fun j hj hi => rep ⟨j,by omega⟩ hj)

/-- Orders of connected `r`-uniform hypergraphs of minimum degree at least `D`
that have a disconnected saturated host. -/
def Possible (r D h : ℕ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (H : Finset (Finset α)),
    Fintype.card α = h ∧ Uniform r H ∧ Connected H ∧ MinDeg D H ∧ ∃ n, Host r H n

/-- The exceptional degrees, at which one vertex is saved. -/
def Saves (r D s d : ℕ) : Prop := D = (s-2).choose (r-1) + 1 ∧ s-1 ≤ reach r d

theorem save_all {r D s d : ℕ} (hr : 4 ≤ r) (hd : 3 ≤ d) (hD : 2 ≤ D)
    (sig : (s-2).choose (r-1) < D) (su : D ≤ (s-1).choose (r-1)) (rs : r < s)
    (sv : Saves r D s d) : Reaches r D s (d*s-1) := by
  obtain ⟨eq,cap⟩ := sv
  obtain ⟨k,rfl⟩ : ∃ k, d = k+3 := ⟨d-3,by omega⟩
  unfold reach at cap
  rw [show k+3-1 = k+2 by omega,show k+3-2 = k+1 by omega] at cap
  have e1 : 2^(k+1) = 2*2^k := by rw [Nat.pow_succ,Nat.mul_comm]
  have e2 : 2^(k+2) = 4*2^k := by rw [Nat.pow_succ,e1]; omega
  rw [e1,e2] at cap
  split_ifs at cap with h1 h2 h3
  · subst h2
    have : k = 2 := by
      by_contra ne
      rcases Nat.lt_or_ge k 2 with lt|ge
      · have := Nat.pow_le_pow_right (n:=2) (by decide) (show k ≤ 1 by omega)
        omega
      · have := Nat.pow_le_pow_right (n:=2) (by decide) (show 3 ≤ k by omega)
        omega
    subst this
    exact save_sixteen rs hD sig su eq.le cap
  · exact save_even hr (by omega) rs hD sig su eq.le (by omega)
  · by_cases small : k = 0
    · subst small
      exact save_even hr (by omega) rs hD sig su eq.le (by omega)
    · obtain ⟨i,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
      have e3 : 2^(i+1) = 2*2^i := by rw [Nat.pow_succ,Nat.mul_comm]
      rw [e3] at cap h3
      have := Nat.two_pow_pos i
      exact save_odd (k:=i) hr (by omega) rs hD sig su eq.le (by omega)
  · omega

/-- With a degree-one vertex the least host order is the order of `H`. -/
theorem leaf_exact {α : Type*} [Fintype α] [DecidableEq α] {H : Finset (Finset α)} {r n : ℕ}
    (hu : Uniform r H) (hc : Connected H) (hr : 2 ≤ r) (hh : r < Fintype.card α)
    (hl : Leaf H) : Host r H n ↔ Fintype.card α ≤ n :=
  (sharp hu hc hr hh n).1.trans ⟨fun h => h.1,fun h => ⟨h,.inl hl⟩⟩

theorem degree_lower {α : Type*} [Fintype α] [DecidableEq α] {H : Finset (Finset α)}
    {r D s d : ℕ} (hr : 4 ≤ r) (hd : 3 ≤ d) (lo : 2^(d-1) ≤ r) (hD : 2 ≤ D)
    (sig : (s-2).choose (r-1) < D) (rs : r < s) (hh : r < Fintype.card α)
    (hu : Uniform r H) (hc : Connected H) (md : MinDeg D H) (host : ∃ n, Host r H n)
    (short : Fintype.card α < d*s) :
    Fintype.card α + 1 = d*s ∧ Saves r D s d := by
  by_cases three : 3 ≤ D
  · exact lower_tight hu hc md three sig hr rs hh host hd lo short
  have D2 : D = 2 := by omega
  subst D2
  have hs : s = r+1 := by
    by_contra ne
    have := Nat.choose_le_choose (r-1) (show r ≤ s-2 by omega)
    have := Nat.choose_symm (n:=r) (k:=1) (by omega)
    rw [Nat.choose_one_right] at this
    omega
  subst hs
  obtain ⟨eq,exc⟩ := host_endpoint hu hc (leafless md le_rfl) (by omega) hh host hd lo short
  refine ⟨eq,?_,?_⟩
  · rw [show r+1-2 = r-1 by omega,Nat.choose_self]
  · have twice : 2^(d-1) = 2*2^(d-2) := by
      rw [show d-1=d-2+1 by omega,Nat.pow_succ,Nat.mul_comm]
    unfold reach
    split_ifs <;> omega

/-- **Main theorem.** Here `s` is the least order of an `r`-uniform hypergraph of minimum degree
at least `D`, and `d` is the number of binary digits of `r`. -/
theorem degree_threshold {r D s d h : ℕ} (hr : 4 ≤ r) (lo : 2^(d-1) ≤ r) (hi : r < 2^d)
    (hD : 2 ≤ D) (sig : (s-2).choose (r-1) < D) (su : D ≤ (s-1).choose (r-1)) (hh : r < h) :
    (Possible r D h ↔ d*s ≤ h ∨ (h+1 = d*s ∧ Saves r D s d)) ∧
    (Possible r D h → Reaches r D s h) ∧
    ∀ (α : Type) [Fintype α] [DecidableEq α] (H : Finset (Finset α)),
      Fintype.card α = h → Uniform r H → Connected H → MinDeg D H →
      (∃ n, Host r H n) → Host r H (2*h-2*s) := by
  have hd : 3 ≤ d := by
    by_contra no
    have := Nat.pow_le_pow_right (n:=2) (by decide) (show d ≤ 2 by omega)
    omega
  have rs : r < s := by
    by_contra no
    have := Nat.choose_le_choose (r-1) (show s-1 ≤ r-1 by omega)
    rw [Nat.choose_self] at this
    omega
  have down : Possible r D h → d*s ≤ h ∨ (h+1 = d*s ∧ Saves r D s d) := by
    rintro ⟨α,_,_,H,card,hu,hc,md,host⟩
    by_cases short : h < d*s
    · subst card
      exact .inr (degree_lower hr hd lo hD sig rs hh hu hc md host short)
    · exact .inl (by omega)
  have up : d*s ≤ h ∨ (h+1 = d*s ∧ Saves r D s d) → Reaches r D s h := by
    rintro (big|⟨eq,sv⟩)
    · exact binary_degree (k:=d-1) (by omega) (by omega) lo
        (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ d)]) rs hD sig su
        (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ d)])
    · rw [show h = d*s-1 by omega]
      exact save_all hr hd hD sig su rs sv
  refine ⟨⟨down,fun ok => ?_⟩,fun p => up (down p),?_⟩
  · obtain ⟨α,i,j,H,card,hu,hc,md,budget⟩ := up ok
    exact ⟨α,i,j,H,card,hu,hc,md,_,(budget _).mpr le_rfl⟩
  · intro α _ _ H card hu hc md host
    subst card
    exact (ceiling_degree hu hc md hD sig (by omega) hh host).2

/-- For minimum degree between three and `r` no vertex is ever saved. -/
theorem middle_degrees {r D d h : ℕ} (hr : 4 ≤ r) (lo : 2^(d-1) ≤ r) (hi : r < 2^d)
    (hD : 3 ≤ D) (Dr : D ≤ r) (hh : r < h) :
    (Possible r D h ↔ d*(r+1) ≤ h) ∧ (d*(r+1) ≤ h → Reaches r D (r+1) h) := by
  have c1 : (r+1-2).choose (r-1) = 1 := by
    rw [show r+1-2 = r-1 by omega,Nat.choose_self]
  have c2 : (r+1-1).choose (r-1) = r := by
    have := Nat.choose_symm (n:=r) (k:=1) (by omega)
    rwa [Nat.choose_one_right] at this
  have main := degree_threshold (s:=r+1) hr lo hi (D:=D) (by omega) (by omega) (by omega) hh
  have no : ¬ Saves r D (r+1) d := by
    rintro ⟨eq,_⟩
    omega
  have eq : Possible r D h ↔ d*(r+1) ≤ h :=
    main.1.trans ⟨fun h => h.resolve_right (fun t => no t.2),.inl⟩
  exact ⟨eq,fun h => main.2.1 (eq.mpr h)⟩

/-- Edge size three: two blocks suffice and are needed. -/
theorem uniformity_three {D s h : ℕ} (hD : 2 ≤ D) (sig : (s-2).choose 2 < D)
    (su : D ≤ (s-1).choose 2) (hh : 3 < h) :
    (Possible 3 D h ↔ 2*s ≤ h) ∧ (2*s ≤ h → Reaches 3 D s h) ∧
    ∀ (α : Type) [Fintype α] [DecidableEq α] (H : Finset (Finset α)),
      Fintype.card α = h → Uniform 3 H → Connected H → MinDeg D H →
      (∃ n, Host 3 H n) → Host 3 H (2*h-2*s) := by
  have rs : 3 < s := by
    by_contra no
    have := Nat.choose_le_choose 2 (show s-1 ≤ 2 by omega)
    rw [Nat.choose_self] at this
    omega
  have up (big : 2*s ≤ h) : Reaches 3 D s h :=
    binary_degree (k:=1) le_rfl le_rfl (by decide) (by decide) rs hD sig su big
  refine ⟨⟨?_,fun ok => ?_⟩,up,fun α _ _ H card hu hc md host => by
    subst card
    exact (ceiling_degree hu hc md hD sig (by decide) hh host).2⟩
  · rintro ⟨α,_,_,H,card,hu,hc,md,host⟩
    subst card
    exact (ceiling_degree hu hc md hD sig (by decide) hh host).1
  · obtain ⟨α,i,j,H,card,hu,hc,md,budget⟩ := up ok
    exact ⟨α,i,j,H,card,hu,hc,md,_,(budget _).mpr le_rfl⟩

end OAMD.Profile
