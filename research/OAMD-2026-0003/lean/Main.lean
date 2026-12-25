import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset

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

structure Layout (f : α → ι) (c : ι) (r : ℕ) (e b : Finset α) : Prop where
  large : 4 ≤ r
  centre : (cell f c).card = r
  outer : ∀ i, i ≠ c → (cell f i).card = r+1
  left : e.card = r
  right : b.card = r
  light : 2 ≤ mass f e c
  heavy : 2 ≤ mass f b c
  outE : ∃ x ∈ e, f x ≠ c
  outB : ∃ x ∈ b, f x ≠ c
  cover : ∀ x, f x = c → x ∈ e ∨ x ∈ b
  link : ∃ x ∈ e, x ∈ b
  touch : ∀ i, ∃ x, (x ∈ e ∨ x ∈ b) ∧ f x = i

variable (L : Layout f c r e b)
include L

theorem twin_uniform : Uniform r (twin f r e b) := by
  intro g hg
  rcases (twin_mem g).mp hg with h|h|h
  · rw [h,L.right]
  · rw [h,L.left]
  exact h.1

omit L in
theorem twin_internal (i : ι) (g : Finset α) (sz : g.card = r) (sub : g ⊆ cell f i) :
    g ∈ twin f r e b := (twin_mem _).mpr (.inr (.inr ⟨sz,i,sub⟩))

theorem twin_leafless : ¬ Leaf (twin f r e b) := by
  rintro ⟨x,t,_,_,only⟩
  by_cases h : f x = c
  · have base := only (cell f c) (twin_internal (f:=f) c _ L.centre (Subset.refl _)) (in_cell.mpr h)
    have force : ∀ g ∈ twin f r e b, x ∈ g → (∃ y ∈ g, f y ≠ c) → False := by
      rintro g hg hx ⟨y,hy,ne⟩
      rw [(only g hg hx).trans base.symm] at hy
      exact ne (in_cell.mp hy)
    rcases L.cover x h with he|hb
    · exact force e ((twin_mem _).mpr (.inr (.inl rfl))) he L.outE
    exact force b ((twin_mem _).mpr (.inl rfl)) hb L.outB
  obtain ⟨g,sub,sz,hx,_,ne⟩ := OAMD.Selection.avoidOne (r:=r) (by have := L.large; omega)
    (cell f (f x)) (by rw [L.outer _ h]; omega) x x (in_cell.mpr rfl) (in_cell.mpr rfl) t
  exact ne (only g (twin_internal (f:=f) _ g sz sub) hx)

theorem twin_rigid (bad : Finset α) (only : ∀ g ∈ twin f r e b, Cross A g → g = bad)
    {x y : α} (same : f x = f y) (hx : x ∈ A) : y ∈ A := by
  by_contra hy
  by_cases h : f x = c
  · have cen : cell f c = bad := only _ (twin_internal (f:=f) c _ L.centre (Subset.refl _))
      ⟨⟨x,in_cell.mpr h,hx⟩,y,in_cell.mpr (same.symm.trans h),hy⟩
    have rule (g : Finset α) (hg : g ∈ twin f r e b) (o : ∃ t ∈ g, f t ≠ c)
        ⦃u v : α⦄ (hu : u ∈ g) (hv : v ∈ g) (ha : u ∈ A) : v ∈ A := by
      by_contra hv'
      obtain ⟨t,ht,ne⟩ := o
      have eq := only g hg ⟨⟨u,hu,ha⟩,v,hv,hv'⟩
      rw [eq,← cen] at ht
      exact ne (in_cell.mp ht)
    obtain ⟨z,ze,zb⟩ := L.link
    have left := rule e ((twin_mem _).mpr (.inr (.inl rfl))) L.outE
    have right := rule b ((twin_mem _).mpr (.inl rfl)) L.outB
    have za : z ∈ A := (L.cover x h).elim (fun t => left t ze hx) (fun t => right t zb hx)
    exact hy ((L.cover y (same.symm.trans h)).elim (fun t => left ze t za) (fun t => right zb t za))
  obtain ⟨g,sub,sz,u,v,ne⟩ := OAMD.Selection.avoidOne (r:=r) (by have := L.large; omega)
    (cell f (f x)) (by rw [L.outer _ h]; omega) x y (in_cell.mpr rfl) (in_cell.mpr same.symm) bad
  exact ne (only g (twin_internal (f:=f) _ g sz sub) ⟨⟨x,u,hx⟩,y,v,hy⟩)

theorem twin_connected : Connected (twin f r e b) := by
  rintro P ⟨x,hx⟩ ⟨y,hy⟩
  by_contra no
  have only : ∀ g ∈ twin f r e b, Cross P g → g = e := fun g hg t => (no ⟨g,hg,t⟩).elim
  have rule (g : Finset α) (hg : g ∈ twin f r e b)
      ⦃u v : α⦄ (hu : u ∈ g) (hv : v ∈ g) (ha : u ∈ P) : v ∈ P := by
    by_contra hv'
    exact no ⟨g,hg,⟨u,hu,ha⟩,v,hv,hv'⟩
  obtain ⟨z,ze,zb⟩ := L.link
  obtain ⟨u,hu,fu⟩ := L.touch (f x)
  obtain ⟨v,hv,fv⟩ := L.touch (f y)
  have left := rule e ((twin_mem _).mpr (.inr (.inl rfl)))
  have right := rule b ((twin_mem _).mpr (.inl rfl))
  have up := twin_rigid L e only fu.symm hx
  have zp : z ∈ P := hu.elim (fun t => left t ze up) (fun t => right t zb up)
  have vp : v ∈ P := hv.elim (fun t => left ze t zp) (fun t => right zb t zp)
  exact (mem_compl.mp hy) (twin_rigid L e only fv vp)

theorem twin_one (hs : Split (twin f r e b) A 1) : A.card = r+1 := by
  obtain ⟨g,hg,cg,one,only⟩ := hs
  obtain ⟨x,hx,xa⟩ := cg.1
  obtain ⟨y,hy,ya⟩ := cg.2
  have which : g = e ∨ g = b := by
    rcases (twin_mem g).mp hg with h|h|⟨_,i,sub⟩
    · exact .inr h
    · exact .inl h
    exact (ya (twin_rigid L g only ((in_cell.mp (sub hx)).trans
      (in_cell.mp (sub hy)).symm) xa)).elim
  have outside : ∀ v ∈ A, f v ≠ c := by
    intro v va vc
    have low : 2 ≤ mass f g c := which.elim (fun h => h.symm ▸ L.light) (fun h => h.symm ▸ L.heavy)
    have sub : g.filter (fun t => f t = c) ⊆ g ∩ A := by
      intro t h
      obtain ⟨ht,tc⟩ := mem_filter.mp h
      exact mem_inter.mpr ⟨ht,twin_rigid L g only (vc.trans tc.symm) va⟩
    have le := card_le_card sub
    unfold mass at low
    omega
  have touch : ∀ v ∈ A, ∃ t ∈ g, f t = f v := by
    intro v va
    obtain ⟨u,hu,fu⟩ := L.touch (f v)
    have ua := twin_rigid L g only fu.symm va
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
      have a : t ∈ g ∩ A := mem_inter.mpr ⟨tg,twin_rigid L g only ft.symm va⟩
      have b' : x ∈ g ∩ A := mem_inter.mpr ⟨hx,xa⟩
      rw [hz,mem_singleton] at a b'
      exact ft.symm.trans (congrArg f (a.trans b'.symm))
    · exact fun same => twin_rigid L g only same.symm xa
  rw [eq,L.outer _ (outside x xa)]

end OAMD.Profile

namespace OAMD.Profile

variable {α ι : Type} [Fintype α] [DecidableEq α] [DecidableEq ι]
variable {r j : ℕ} {e b A : Finset α} {f : α → ι} {c : ι}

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

theorem second_edge {l : ι} (ne : l ≠ c) {p : ℕ}
    (lo : 2 ≤ p) (half : 2*p ≤ r)
    (cen : (cell f c).card = r) (last : (cell f l).card = r+1)
    (wt : mass f e c = r-p+1) :
    ∃ b : Finset α, b.card = r ∧ mass f b c = r-p ∧ mass f b l = p ∧
      (∀ x ∈ b, f x = c ∨ f x = l) ∧
      (∀ x, f x = c → x ∈ e ∨ x ∈ b) ∧ ∃ x ∈ e, x ∈ b := by
  let C := cell f c
  have ct : (e ∩ C).card = r-p+1 := by
    rw [show e ∩ C = e.filter (fun x => f x = c) by ext; simp [C,in_cell]]
    exact wt
  have cardC : C.card = r := cen
  have rem : (C \ e).card = p-1 := by
    rw [card_sdiff,ct,cardC]
    omega
  obtain ⟨D,sub,dc,ds⟩ := exists_subsuperset_card_eq
    (show C \ e ⊆ C from sdiff_subset) (show (C \ e).card ≤ r-p by omega) (by omega)
  obtain ⟨T,tl,ts⟩ := exists_subset_card_eq (show p ≤ (cell f l).card by omega)
  have a : ∀ x ∈ D, f x = c := fun _ h => in_cell.mp (dc h)
  have z : ∀ x ∈ T, f x = l := fun _ h => in_cell.mp (tl h)
  have dis : Disjoint D T := disjoint_left.mpr (fun {x} d t => ne ((z x t).symm.trans (a x d)))
  have filterD : (D ∪ T).filter (fun x => f x = c) = D := by
    ext x
    rw [mem_filter,mem_union]
    exact ⟨fun h => h.1.resolve_right (fun t => ne ((z x t).symm.trans h.2)),
      fun d => ⟨.inl d,a x d⟩⟩
  have filterT : (D ∪ T).filter (fun x => f x = l) = T := by
    ext x
    rw [mem_filter,mem_union]
    exact ⟨fun h => h.1.resolve_left (fun d => ne (h.2.symm.trans (a x d))),
      fun t => ⟨.inr t,z x t⟩⟩
  refine ⟨D ∪ T,?_,?_,?_,?_,?_,?_⟩
  · rw [card_union_of_disjoint dis,ds,ts]
    omega
  · rw [mass,filterD,ds]
  · rw [mass,filterT,ts]
  · intro x hx
    exact (mem_union.mp hx).imp (a x) (z x)
  · intro x hx
    by_cases m : x ∈ e
    · exact .inl m
    exact .inr (mem_union_left _ (sub (mem_sdiff.mpr ⟨in_cell.mpr hx,m⟩)))
  · by_contra no
    have bad : D ⊆ C \ e := fun x dx => mem_sdiff.mpr
      ⟨dc dx,fun ex => no ⟨x,ex,mem_union_left _ dx⟩⟩
    have := card_le_card bad
    omega

end OAMD.Profile

namespace OAMD.Profile

theorem special {k r : ℕ} (hk : 1 ≤ k) (lo : 2*2^k ≤ r)
    (hi : r ≤ 2*2^k+1) : Attains r ((k+2)*(r+1)-1) := by
  let p := 2^k
  have pp : 2 ≤ p := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  change 2*p ≤ r at lo
  change r ≤ 2*p+1 at hi
  let ι := Option (Option (Fin k))
  let c : ι := none
  let l : ι := some none
  let a : Fin k → ι := fun i => some (some i)
  let w : ι → ℕ := fun i => match i with
    | none => r-p+1
    | some none => 0
    | some (some x) => 2^x.val
  let s : ι → ℕ := fun i => match i with
    | none => r
    | some _ => r+1
  have pop : (∑ i, s i) = (k+2)*(r+1)-1 := by
    rw [Fintype.sum_option]
    change r + (∑ _ : Option (Fin k), (r+1)) = _
    rw [sum_const,card_univ,Fintype.card_option,Fintype.card_fin,Nat.nsmul_eq_mul]
    rw [show k+2 = k+1+1 by omega,Nat.succ_mul (k+1)]
    omega
  obtain ⟨total,rep⟩ := digits k
  change _ + 1 = p at total
  have sum : (∑ i, w i) = r := by
    rw [Fintype.sum_option,Fintype.sum_option]
    change (r-p+1) + (0 + (∑ i : Fin k, 2^i.val)) = r
    rw [Fin.sum_univ_eq_sum_range (fun i => 2^i)]
    omega
  have room : ∀ i, w i ≤ s i := by
    rintro (_|(_|x))
    · change r-p+1 ≤ r
      omega
    · exact Nat.zero_le _
    change 2^x.val ≤ r+1
    have h : 2^x.val ≤ p := Nat.pow_le_pow_right (by decide : 0 < 2) x.isLt.le
    omega
  let α := Σ i, Fin (s i)
  let f : α → ι := Sigma.fst
  have card : Fintype.card α = (k+2)*(r+1)-1 := by simp [α,Fintype.card_sigma,pop]
  have sizes : ∀ i, (cell f i).card = s i := fibre_size s
  have cen : (cell f c).card = r := sizes c
  have last : (cell f l).card = r+1 := sizes l
  obtain ⟨e,se,wt⟩ := prescribe f w (fun i => by rw [sizes]; exact room i)
  rw [sum] at se
  have ec : mass f e c = r-p+1 := wt c
  have el : mass f e l = 0 := wt l
  have pow (i : Fin k) : mass f e (a i) = 2^i.val := wt _
  have occur (i : Fin k) : ∃ x ∈ e, f x = a i :=
    mass_point (by rw [pow]; exact Nat.two_pow_pos _)
  obtain ⟨b,sb,bc,bl,avoid,cover,link⟩ :=
    second_edge (l:=l) (c:=c) (by simp [l,c]) pp lo cen last ec
  have outer : ∀ i, i ≠ c → (cell f i).card = r+1 := by
    rintro (_|i) h
    · exact (h rfl).elim
    exact sizes (some i)
  have lay : Layout f c r e b := by
    refine ⟨by omega,cen,outer,se,sb,by omega,by omega,?_,?_,cover,link,?_⟩
    · obtain ⟨x,hx,fx⟩ := occur ⟨0,hk⟩
      exact ⟨x,hx,by rw [fx]; simp [a,c]⟩
    · obtain ⟨x,hx,fx⟩ := mass_point (show 0 < mass f b l by omega)
      exact ⟨x,hx,by rw [fx]; simp [l,c]⟩
    · rintro (_|(_|i))
      · obtain ⟨x,hx,fx⟩ := mass_point (show 0 < mass f e c by omega)
        exact ⟨x,.inl hx,fx⟩
      · obtain ⟨x,hx,fx⟩ := mass_point (show 0 < mass f b l by omega)
        exact ⟨x,.inr hx,fx⟩
      obtain ⟨x,hx,fx⟩ := occur i
      exact ⟨x,.inl hx,fx⟩
  let H := twin f r e b
  have hu := twin_uniform lay
  have hc := twin_connected lay
  have hl := twin_leafless lay
  have half : ∀ j, 0 < j → j ≤ p → ∃ B, Split H B j := by
    intro j hj bound
    by_cases eq : j = p
    · subst j
      unfold H
      rw [twin_exchange]
      apply twin_split sb hj (by omega) {l} (by rw [sum_singleton,bl])
      intro x hx h
      have pos : 0 < mass f e l := card_pos.mpr
        ⟨x,mem_filter.mpr ⟨hx,mem_singleton.mp h⟩⟩
      omega
    obtain ⟨T,sub,ct⟩ := rep j (by change j < p; omega)
    let g : {i // i ∈ T} ↪ ι :=
      ⟨fun i => a ⟨i.val,mem_range.mp (sub i.property)⟩,
       fun x y h => Subtype.ext (congrArg Fin.val (Option.some.inj (Option.some.inj h)))⟩
    apply twin_split se hj (by omega) (T.attach.map g)
    · rw [sum_map]
      have same : ∀ i : {i // i ∈ T}, mass f e (g i) = 2^i.val :=
        fun i => pow ⟨i.val,mem_range.mp (sub i.property)⟩
      rw [sum_congr rfl (fun i _ => same i)]
      exact (sum_attach T (fun i => 2^i)).trans ct
    · intro x hx h
      obtain ⟨i,_,hgi⟩ := mem_map.mp h
      have hx' := avoid x hx
      rw [← hgi] at hx'
      change some (some (⟨i.val,mem_range.mp (sub i.property)⟩ : Fin k)) = none ∨
        some (some (⟨i.val,mem_range.mp (sub i.property)⟩ : Fin k)) = some none at hx'
      simp at hx'
  have full : ∀ j, 0 < j → j < r → ∃ B, Split H B j := by
    intro j hj jr
    by_cases cut : j ≤ p
    · exact half j hj cut
    obtain ⟨A,ha⟩ := half (r-j) (by omega) (by omega)
    exact ⟨Aᶜ,flip_split hu ha jr⟩
  have hh : r < Fintype.card α := by
    rw [card,show k+2 = k+1+1 by omega,Nat.succ_mul (k+1),Nat.succ_mul k]
    omega
  refine ⟨α,inferInstance,inferInstance,H,card,hu,hc,hl,?_⟩
  intro n
  rw [← card]
  exact exact_budget (by omega) hh hu hc hl full (fun _ h => twin_one lay h) n

theorem every_order {d r h : ℕ} (hd : 3 ≤ d) (lo : 2^(d-1) ≤ r) (hi : r < 2^d)
    (ord : d*(r+1) - (if r = 2^(d-1) ∨ r = 2^(d-1)+1 then 1 else 0) ≤ h) :
    Attains r h := by
  by_cases high : d*(r+1) ≤ h
  · exact ordinary_attainment hd lo hi high
  split at ord
  next ex =>
    have eq : h = (d-2+2)*(r+1)-1 := by rw [Nat.sub_add_cancel (by omega : 2 ≤ d)]; omega
    have pow : 2^(d-1) = 2*2^(d-2) := by
      rw [show d-1 = d-2+1 by omega,Nat.pow_succ,Nat.mul_comm]
    rw [eq]
    exact special (by omega) (by omega) (by omega)
  next => omega

end OAMD.Profile

namespace OAMD.Profile

def Admissible (r h : ℕ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (H : Finset (Finset α)),
    Fintype.card α = h ∧ Uniform r H ∧ Connected H ∧ ¬ Leaf H ∧ ∃ n, Host r H n

def Limit (r h : ℕ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (H : Finset (Finset α)),
    Fintype.card α = h → Uniform r H → Connected H → ¬ Leaf H →
    (∃ n, Host r H n) → Host r H (2*h-2*(r+1))

def threshold (r d : ℕ) := d*(r+1) - if r = 2^(d-1) ∨ r = 2^(d-1)+1 then 1 else 0

theorem power_index {r : ℕ} (hr : 4 ≤ r) :
    ∃! d : ℕ, 3 ≤ d ∧ 2^(d-1) ≤ r ∧ r < 2^d := by
  have grow : ∀ n : ℕ, n < 2^n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.pow_succ]
      omega
  have ex : ∃ d : ℕ, r < 2^d := ⟨r,grow r⟩
  let d := Nat.find ex
  have hi : r < 2^d := Nat.find_spec ex
  have hd : 3 ≤ d := by
    by_contra bad
    have le : 2^d ≤ 2^2 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  have lo : 2^(d-1) ≤ r := by
    by_contra bad
    have h : d ≤ d-1 := Nat.find_min' ex (show r < 2^(d-1) by omega)
    omega
  refine ⟨d,⟨hd,lo,hi⟩,?_⟩
  rintro a ⟨_,la,ha⟩
  have h : d ≤ a := Nat.find_min' ex ha
  by_contra ne
  have le : 2^d ≤ 2^(a-1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  omega

theorem extremal_order {r d h : ℕ} (hr : 4 ≤ r) (hh : r < h)
    (hd : 3 ≤ d) (lo : 2^(d-1) ≤ r) (hi : r < 2^d) :
    (Admissible r h ↔ threshold r d ≤ h) ∧
    (threshold r d ≤ h → Attains r h) ∧ Limit r h := by
  have construct : threshold r d ≤ h → Attains r h := every_order hd lo hi
  have necessity : Admissible r h → threshold r d ≤ h := by
    rintro ⟨α,a,b,H,card,u,c,l,host⟩
    rw [← card]
    exact order_lower u c l hr (by omega) host hd lo
  refine ⟨⟨necessity,?_⟩,construct,?_⟩
  · intro bound
    obtain ⟨α,a,b,H,card,u,c,l,budget⟩ := construct bound
    exact ⟨α,a,b,H,card,u,c,l,_,(budget _).mpr le_rfl⟩
  · intro α a b H card u c l host
    have lower := necessity ⟨α,a,b,H,card,u,c,l,host⟩
    have two : 2*(r+1) ≤ h := by
      have le := Nat.mul_le_mul_right (r+1) hd
      unfold threshold at lower
      split at lower <;> omega
    have possible := ceiling u c (by omega) (by omega) host
    rwa [card,show max h (2*h-2*r-2) = 2*h-2*(r+1) by omega] at possible

theorem all_uniformities {r : ℕ} (hr : 4 ≤ r) :
    ∃ d, 3 ≤ d ∧ 2^(d-1) ≤ r ∧ r < 2^d ∧
    ∀ h, r < h → (Admissible r h ↔ threshold r d ≤ h) ∧
      (threshold r d ≤ h → Attains r h) ∧ Limit r h := by
  obtain ⟨d,⟨hd,lo,hi⟩,_⟩ := power_index hr
  exact ⟨d,hd,lo,hi,fun _ hh => extremal_order hr hh hd lo hi⟩

end OAMD.Profile
