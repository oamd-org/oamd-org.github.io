import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Relation

/-!
# Universally free numerical semigroups: Graver basis equals universal Markov basis

Source: García-Marco, García-Sánchez, Ojeda, Tatakis, *Universally free numerical semigroups*,
arXiv:2303.06474v2 (J. Pure Appl. Algebra 228 (2024) 107551), Conjecture 5.4.

A finite set `A` of positive integers is *universally free* when every arrangement of `A` is free,
i.e. `lcm(a, gcd T) ∈ ⟨T⟩` for every `a ∈ A` and every nonempty `T ⊆ A \ {a}`.

* Supporting results (known): `UF A ↔ Ultra A` (for any three elements, two of the three pairwise
  lcms equal the lcm of the three) and the gluing characterisation `conjecture_glue`.
* Main result: `graver_iff_markov`. For universally free `A`, a binomial `x^u - x^v` of the toric
  ideal is primitive (Graver basis) iff it lies in the universal Markov basis, the latter given by
  the fibre-graph criterion (different connected components of the fibre of its degree).
-/

namespace UnivFree

open Finset

/-- Universally free (the condition is invariant under scaling, so it applies to subsets). -/
def UF (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ T ⊆ A.erase a, T.Nonempty →
    Nat.lcm a (T.gcd id) ∈ AddSubmonoid.closure (T : Set ℕ)

/-- Two of the three pairwise lcms of any three distinct elements equal their lcm. -/
def Ultra (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z →
    (x ∣ Nat.lcm y z ∧ y ∣ Nat.lcm x z) ∨ (x ∣ Nat.lcm y z ∧ z ∣ Nat.lcm x y) ∨
      (y ∣ Nat.lcm x z ∧ z ∣ Nat.lcm x y)

/-- `lcm` distributes over `gcd` in `ℕ`. -/
theorem lcm_gcd_distrib (a b c : ℕ) :
    Nat.lcm a (Nat.gcd b c) = Nat.gcd (Nat.lcm a b) (Nat.lcm a c) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  have hg : Nat.gcd b c ≠ 0 := (Nat.gcd_pos_of_pos_left c hb).ne'
  have h1 : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha.ne' hb.ne'
  have h2 : Nat.lcm a c ≠ 0 := Nat.lcm_ne_zero ha.ne' hc.ne'
  apply Nat.eq_of_factorization_eq (Nat.lcm_ne_zero ha.ne' hg)
    (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero h1)).ne'
  intro p
  rw [Nat.factorization_lcm ha.ne' hg, Nat.factorization_gcd hb.ne' hc.ne',
    Nat.factorization_gcd h1 h2, Nat.factorization_lcm ha.ne' hb.ne',
    Nat.factorization_lcm ha.ne' hc.ne']
  simp only [Finsupp.sup_apply, Finsupp.inf_apply]
  exact max_min_distrib_left _ _ _

/-- Finite version: `lcm(x, gcd T) = gcd_{t ∈ T} lcm(x, t)`. -/
theorem lcm_finset_gcd (x : ℕ) (T : Finset ℕ) :
    Nat.lcm x (T.gcd id) = T.gcd (fun t => Nat.lcm x t) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert t T ht ih =>
    rw [Finset.gcd_insert, Finset.gcd_insert, gcd_eq_nat_gcd, gcd_eq_nat_gcd, ← ih]
    exact lcm_gcd_distrib x t _

/-- The key step for `UF → Ultra`: the centre with the smallest `lcm(c, gcd(u,v))`. -/
theorem half {c u v α β : ℕ} (hα : 0 < α) (hu : 0 < u)
    (h : α * u + β * v = Nat.lcm c (Nat.gcd u v))
    (hle : Nat.lcm c (Nat.gcd u v) ≤ Nat.lcm u (Nat.gcd c v)) :
    u ∣ Nat.lcm c v ∧ c ∣ Nat.lcm u v := by
  have h1 : Nat.gcd c v ∣ α * u := by
    have hm : Nat.gcd c v ∣ α * u + β * v := by
      rw [h]; exact (Nat.gcd_dvd_left c v).trans (Nat.dvd_lcm_left c _)
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_right (Nat.gcd_dvd_right c v) β)).mp hm
  have h2 : Nat.lcm u (Nat.gcd c v) ∣ α * u := Nat.lcm_dvd (dvd_mul_left u α) h1
  have h3 : Nat.lcm u (Nat.gcd c v) ≤ α * u := Nat.le_of_dvd (Nat.mul_pos hα hu) h2
  have h4 : α * u ≤ Nat.lcm c (Nat.gcd u v) := by rw [← h]; exact Nat.le_add_right _ _
  have h5 : α * u = Nat.lcm c (Nat.gcd u v) := le_antisymm h4 (hle.trans h3)
  have h6 : Nat.lcm u (Nat.gcd c v) = Nat.lcm c (Nat.gcd u v) := le_antisymm (h3.trans h4) hle
  constructor
  · have hu' : u ∣ Nat.lcm c (Nat.gcd u v) := h5 ▸ dvd_mul_left u α
    exact hu'.trans (Nat.lcm_dvd (Nat.dvd_lcm_left c v)
      ((Nat.gcd_dvd_right u v).trans (Nat.dvd_lcm_right c v)))
  · have hc' : c ∣ Nat.lcm u (Nat.gcd c v) := h6 ▸ Nat.dvd_lcm_left c _
    exact hc'.trans (Nat.lcm_dvd (Nat.dvd_lcm_left u v)
      ((Nat.gcd_dvd_right c v).trans (Nat.dvd_lcm_right u v)))

theorem key {c u v : ℕ} (hc : 0 < c) (hu : 0 < u) (hv : 0 < v)
    (hmem : Nat.lcm c (Nat.gcd u v) ∈ AddSubmonoid.closure ({u, v} : Set ℕ))
    (hle_u : Nat.lcm c (Nat.gcd u v) ≤ Nat.lcm u (Nat.gcd c v))
    (hle_v : Nat.lcm c (Nat.gcd u v) ≤ Nat.lcm v (Nat.gcd c u)) :
    (u ∣ Nat.lcm c v ∧ c ∣ Nat.lcm u v) ∨ (v ∣ Nat.lcm c u ∧ c ∣ Nat.lcm v u) := by
  obtain ⟨α, β, h⟩ := (AddSubmonoid.mem_closure_pair _ _ _).1 hmem
  simp only [smul_eq_mul] at h
  have hpos : 0 < Nat.lcm c (Nat.gcd u v) := Nat.lcm_pos hc (Nat.gcd_pos_of_pos_left v hu)
  rcases Nat.eq_zero_or_pos α with hα | hα
  · rcases Nat.eq_zero_or_pos β with hβ | hβ
    · subst hα; subst hβ; simp at h; omega
    · right
      have h' : β * v + α * u = Nat.lcm c (Nat.gcd v u) := by rw [Nat.gcd_comm]; omega
      exact half hβ hv h' (by rw [Nat.gcd_comm]; exact hle_v)
  · left; exact half hα hu h hle_u

/-- Membership for a two-element `T`. -/
theorem pairmem {A : Finset ℕ} (hA : UF A) {a b c : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Nat.lcm a (Nat.gcd b c) ∈ AddSubmonoid.closure ({b, c} : Set ℕ) := by
  have hT : ({b, c} : Finset ℕ) ⊆ A.erase a := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_erase.2 ⟨Ne.symm hab, hb⟩
    · exact Finset.mem_erase.2 ⟨Ne.symm hac, hc⟩
  have := hA a ha {b, c} hT (Finset.insert_nonempty _ _)
  rw [Finset.gcd_insert, Finset.gcd_singleton, gcd_eq_nat_gcd] at this
  simpa using this

theorem ultra_of_uf {A : Finset ℕ} (h0 : ∀ a ∈ A, 0 < a) (hA : UF A) : Ultra A := by
  intro x hx y hy z hz hxy hxz hyz
  have px := h0 x hx; have py := h0 y hy; have pz := h0 z hz
  have mx := pairmem hA hx hy hz hxy hxz hyz
  have my := pairmem hA hy hx hz (Ne.symm hxy) hyz hxz
  have mz := pairmem hA hz hx hy (Ne.symm hxz) (Ne.symm hyz) hxy
  have gyx := Nat.gcd_comm y x; have gzx := Nat.gcd_comm z x; have gzy := Nat.gcd_comm z y
  have lzy := Nat.lcm_comm z y; have lzx := Nat.lcm_comm z x; have lyx := Nat.lcm_comm y x
  set X := Nat.lcm x (Nat.gcd y z)
  set Y := Nat.lcm y (Nat.gcd x z)
  set Z := Nat.lcm z (Nat.gcd x y)
  by_cases hX : X ≤ Y ∧ X ≤ Z
  · rcases key px py pz mx hX.1 hX.2 with h | h
    · exact Or.inl ⟨h.2, h.1⟩
    · exact Or.inr (Or.inl ⟨lzy ▸ h.2, h.1⟩)
  by_cases hY : Y ≤ X ∧ Y ≤ Z
  · have hYZ : Nat.lcm y (Nat.gcd x z) ≤ Nat.lcm z (Nat.gcd y x) := by rw [gyx]; exact hY.2
    rcases key py px pz my hY.1 hYZ with h | h
    · exact Or.inl ⟨h.1, h.2⟩
    · exact Or.inr (Or.inr ⟨lzx ▸ h.2, lyx ▸ h.1⟩)
  · have hZ : Z ≤ X ∧ Z ≤ Y := by omega
    have hZX : Nat.lcm z (Nat.gcd x y) ≤ Nat.lcm x (Nat.gcd z y) := by rw [gzy]; exact hZ.1
    have hZY : Nat.lcm z (Nat.gcd x y) ≤ Nat.lcm y (Nat.gcd z x) := by rw [gzx]; exact hZ.2
    rcases key pz px py mz hZX hZY with h | h
    · exact Or.inr (Or.inl ⟨lzy ▸ h.1, h.2⟩)
    · exact Or.inr (Or.inr ⟨lzx ▸ h.1, lyx ▸ h.2⟩)

/-- Chain property at a centre. -/
theorem chain {A : Finset ℕ} (hU : Ultra A) {a b c : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Nat.lcm a b ∣ Nat.lcm a c ∨ Nat.lcm a c ∣ Nat.lcm a b := by
  rcases hU a ha b hb c hc hab hac hbc with h | h | h
  · exact Or.inl (Nat.lcm_dvd (Nat.dvd_lcm_left a c) h.2)
  · exact Or.inr (Nat.lcm_dvd (Nat.dvd_lcm_left a b) h.2)
  · exact Or.inl (Nat.lcm_dvd (Nat.dvd_lcm_left a c) h.1)

theorem uf_of_ultra {A : Finset ℕ} (h0 : ∀ a ∈ A, 0 < a) (hU : Ultra A) : UF A := by
  intro a ha T hT hne
  obtain ⟨t0, ht0, hmin⟩ := T.exists_min_image (fun t => Nat.lcm a t) hne
  have hT' : ∀ t ∈ T, t ∈ A ∧ a ≠ t := fun t ht => by
    have h := hT ht
    rw [Finset.mem_erase] at h
    exact ⟨h.2, Ne.symm h.1⟩
  have hdiv : ∀ t ∈ T, Nat.lcm a t0 ∣ Nat.lcm a t := by
    intro t ht
    by_cases e : t0 = t
    · rw [e]
    · rcases chain hU ha (hT' t0 ht0).1 (hT' t ht).1 (hT' t0 ht0).2 (hT' t ht).2 e with h | h
      · exact h
      · have hpos : 0 < Nat.lcm a t0 := Nat.lcm_pos (h0 a ha) (h0 t0 (hT' t0 ht0).1)
        have e1 : Nat.lcm a t ≤ Nat.lcm a t0 := Nat.le_of_dvd hpos h
        have e2 : Nat.lcm a t0 ≤ Nat.lcm a t := hmin t ht
        rw [le_antisymm e1 e2]
  have hkey : Nat.lcm a (T.gcd id) = Nat.lcm a t0 := by
    rw [lcm_finset_gcd]
    exact Nat.dvd_antisymm (Finset.gcd_dvd ht0) (Finset.dvd_gcd hdiv)
  rw [hkey]
  obtain ⟨k, hk⟩ := Nat.dvd_lcm_right a t0
  rw [hk, mul_comm, ← smul_eq_mul]
  exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Finset.mem_coe.2 ht0)) k

/-- Main characterisation. -/
theorem uf_iff_ultra {A : Finset ℕ} (h0 : ∀ a ∈ A, 0 < a) : UF A ↔ Ultra A :=
  ⟨ultra_of_uf h0, uf_of_ultra h0⟩

theorem uf_mono {A B : Finset ℕ} (hBA : B ⊆ A) (hA : UF A) : UF B := fun a ha T hT hne =>
  hA a (hBA ha) T (hT.trans (Finset.erase_subset_erase a hBA)) hne

/-- Gluing ⇒ universally free (the easy direction). -/
theorem uf_of_glue {A B C : Finset ℕ} (h0 : ∀ a ∈ A, 0 < a) (hBC : B ∪ C = A)
    (hL : Nat.lcm (B.gcd id) (C.gcd id) = A.lcm id) (hB : UF B) (hC : UF C) : UF A := by
  have hBA : B ⊆ A := hBC ▸ Finset.subset_union_left
  have hCA : C ⊆ A := hBC ▸ Finset.subset_union_right
  have uB := ultra_of_uf (fun a ha => h0 a (hBA ha)) hB
  have uC := ultra_of_uf (fun a ha => h0 a (hCA ha)) hC
  have cross : ∀ b ∈ B, ∀ c ∈ C, A.lcm id ∣ Nat.lcm b c := fun b hb c hc => hL ▸
    Nat.lcm_dvd ((Finset.gcd_dvd hb).trans (Nat.dvd_lcm_left b c))
      ((Finset.gcd_dvd hc).trans (Nat.dvd_lcm_right b c))
  have cross' : ∀ b ∈ B, ∀ c ∈ C, A.lcm id ∣ Nat.lcm c b := fun b hb c hc =>
    Nat.lcm_comm b c ▸ cross b hb c hc
  have dl : ∀ w ∈ A, w ∣ A.lcm id := fun w hw => Finset.dvd_lcm (f := id) hw
  have inC : ∀ w ∈ A, w ∉ B → w ∈ C := fun w hw hnb => by
    rw [← hBC, Finset.mem_union] at hw; tauto
  apply uf_of_ultra h0
  intro x hx y hy z hz hxy hxz hyz
  by_cases bx : x ∈ B <;> by_cases by' : y ∈ B <;> by_cases bz : z ∈ B
  · exact uB x bx y by' z bz hxy hxz hyz
  · have cz := inC z hz bz
    exact Or.inl ⟨(dl x hx).trans (cross y by' z cz), (dl y hy).trans (cross x bx z cz)⟩
  · have cy := inC y hy by'
    exact Or.inr (Or.inl ⟨(dl x hx).trans (cross' z bz y cy), (dl z hz).trans (cross x bx y cy)⟩)
  · have cy := inC y hy by'; have cz := inC z hz bz
    exact Or.inr (Or.inr ⟨(dl y hy).trans (cross x bx z cz), (dl z hz).trans (cross x bx y cy)⟩)
  · have cx := inC x hx bx
    exact Or.inr (Or.inr ⟨(dl y hy).trans (cross' z bz x cx), (dl z hz).trans (cross' y by' x cx)⟩)
  · have cx := inC x hx bx; have cz := inC z hz bz
    exact Or.inr (Or.inl ⟨(dl x hx).trans (cross y by' z cz), (dl z hz).trans (cross' y by' x cx)⟩)
  · have cx := inC x hx bx; have cy := inC y hy by'
    exact Or.inl ⟨(dl x hx).trans (cross' z bz y cy), (dl y hy).trans (cross' z bz x cx)⟩
  · exact uC x (inC x hx bx) y (inC y hy by') z (inC z hz bz) hxy hxz hyz

/-- Universally free ⇒ gluing (the conjectured direction). -/
theorem glue_of_uf {A : Finset ℕ} (h0 : ∀ a ∈ A, 0 < a) (h2 : 2 ≤ A.card) (hA : UF A) :
    ∃ B C : Finset ℕ, B.Nonempty ∧ C.Nonempty ∧ Disjoint B C ∧ B ∪ C = A ∧
      Nat.lcm (B.gcd id) (C.gcd id) = A.lcm id ∧ UF B ∧ UF C := by
  classical
  have hU := ultra_of_uf h0 hA
  obtain ⟨a1, ha1, a2, ha2, h12⟩ := Finset.one_lt_card.1 (show 1 < A.card by omega)
  have hne : A.offDiag.Nonempty := ⟨(a1, a2), Finset.mem_offDiag.2 ⟨ha1, ha2, h12⟩⟩
  obtain ⟨⟨x0, y0⟩, hp, hmax⟩ := A.offDiag.exists_max_image (fun p => Nat.lcm p.1 p.2) hne
  rw [Finset.mem_offDiag] at hp
  obtain ⟨hx0, hy0, hxy⟩ := hp
  simp only at hx0 hy0 hxy
  set L := Nat.lcm x0 y0 with hLdef
  have hLpos : 0 < L := Nat.lcm_pos (h0 x0 hx0) (h0 y0 hy0)
  have hall : ∀ z ∈ A, z ∣ L := by
    intro z hz
    by_cases e1 : z = x0
    · rw [e1]; exact Nat.dvd_lcm_left _ _
    by_cases e2 : z = y0
    · rw [e2]; exact Nat.dvd_lcm_right _ _
    rcases hU x0 hx0 y0 hy0 z hz hxy (Ne.symm e1) (Ne.symm e2) with h | h | h
    · have hdz : L ∣ Nat.lcm x0 z := Nat.lcm_dvd (Nat.dvd_lcm_left x0 z) h.2
      have hle : Nat.lcm x0 z ≤ L :=
        hmax (x0, z) (Finset.mem_offDiag.2 ⟨hx0, hz, Ne.symm e1⟩)
      have hpz : 0 < Nat.lcm x0 z := Nat.lcm_pos (h0 x0 hx0) (h0 z hz)
      have : Nat.lcm x0 z = L := le_antisymm hle (Nat.le_of_dvd hpz hdz)
      exact this ▸ Nat.dvd_lcm_right x0 z
    · exact h.2
    · exact h.2
  have hAL : A.lcm id ∣ L := Finset.lcm_dvd (fun z hz => hall z hz)
  let C := (A.erase x0).filter (fun k => L ∣ Nat.lcm x0 k)
  let B := A \ C
  have hCA : C ⊆ A := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
  have hx0C : x0 ∉ C := fun h => by
    have := (Finset.mem_filter.1 h).1; simp at this
  have hy0C : y0 ∈ C := Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨Ne.symm hxy, hy0⟩, dvd_rfl⟩
  have hx0B : x0 ∈ B := Finset.mem_sdiff.2 ⟨hx0, hx0C⟩
  have cross : ∀ b ∈ B, ∀ c ∈ C, L ∣ Nat.lcm b c := by
    intro b hb c hc
    obtain ⟨hbA, hbC⟩ := Finset.mem_sdiff.1 hb
    obtain ⟨hcA', hcL⟩ := Finset.mem_filter.1 hc
    obtain ⟨hcx, hcA⟩ := Finset.mem_erase.1 hcA'
    by_cases eb : b = x0
    · rw [eb]; exact hcL
    have hbL : ¬ L ∣ Nat.lcm x0 b := fun h =>
      hbC (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨eb, hbA⟩, h⟩)
    have hbc : b ≠ c := fun h => hbC (h ▸ hc)
    rcases hU x0 hx0 b hbA c hcA (Ne.symm eb) (Ne.symm hcx) hbc with h | h | h
    · exact hcL.trans (Nat.lcm_dvd h.1 (Nat.dvd_lcm_right b c))
    · exact absurd (hcL.trans (Nat.lcm_dvd (Nat.dvd_lcm_left x0 b) h.2)) hbL
    · exact absurd (hcL.trans (Nat.lcm_dvd (Nat.dvd_lcm_left x0 b) h.2)) hbL
  refine ⟨B, C, ⟨x0, hx0B⟩, ⟨y0, hy0C⟩, Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hCA,
    ?_, uf_mono Finset.sdiff_subset hA, uf_mono hCA hA⟩
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd ((Finset.gcd_dvd hx0B).trans (Finset.dvd_lcm (f := id) hx0))
      ((Finset.gcd_dvd hy0C).trans (Finset.dvd_lcm (f := id) hy0))
  · refine hAL.trans ?_
    rw [lcm_finset_gcd]
    refine Finset.dvd_gcd (fun c hc => ?_)
    rw [Nat.lcm_comm, lcm_finset_gcd]
    exact Finset.dvd_gcd (fun b hb => Nat.lcm_comm b c ▸ cross b hb c hc)

/-- Conjecture 5.5 of arXiv:2303.06474v2 in normalised form, for sets of positive integers. -/
theorem conj_glue {A : Finset ℕ} (h0 : ∀ a ∈ A, 0 < a) (h2 : 2 ≤ A.card) :
    UF A ↔ ∃ B C : Finset ℕ, B.Nonempty ∧ C.Nonempty ∧ Disjoint B C ∧ B ∪ C = A ∧
      Nat.lcm (B.gcd id) (C.gcd id) = A.lcm id ∧ UF B ∧ UF C := by
  constructor
  · exact glue_of_uf h0 h2
  · rintro ⟨B, C, -, -, -, hBC, hL, hB, hC⟩
    exact uf_of_glue h0 hBC hL hB hC

/-! ### Arrangements, as in the paper's definition -/

/-- `S` is free for the arrangement `l = (a₁,…,aₙ)`: for every `i ≤ n-1`,
`lcm(aᵢ, gcd(aᵢ₊₁,…,aₙ)) ∈ ⟨aᵢ₊₁,…,aₙ⟩`. -/
def FreeFor (l : List ℕ) : Prop :=
  ∀ i (hi : i + 1 < l.length),
    Nat.lcm (l[i]'(by omega)) ((l.drop (i + 1)).foldr Nat.gcd 0) ∈
      AddSubmonoid.closure {x | x ∈ l.drop (i + 1)}

/-- Free for every arrangement of `A`. -/
def UniversallyFree (A : Finset ℕ) : Prop :=
  ∀ l : List ℕ, l.Nodup → l.toFinset = A → FreeFor l

theorem freeFor_cons (a : ℕ) (l : List ℕ) :
    FreeFor (a :: l) ↔ (l ≠ [] → Nat.lcm a (l.foldr Nat.gcd 0) ∈
      AddSubmonoid.closure {x | x ∈ l}) ∧ FreeFor l := by
  constructor
  · intro h
    refine ⟨fun hl => ?_, fun i hi => ?_⟩
    · have := h 0 (by simp [List.length_pos_iff.2 hl])
      simpa using this
    · have := h (i + 1) (by simp; omega)
      simpa using this
  · rintro ⟨h1, h2⟩ i hi
    cases i with
    | zero =>
      have hl : l ≠ [] := by
        intro e; subst e; simp at hi
      simpa using h1 hl
    | succ i =>
      have := h2 i (by simp at hi; omega)
      simpa using this

theorem foldr_gcd_eq (l : List ℕ) : l.foldr Nat.gcd 0 = l.toFinset.gcd id := by
  classical
  induction l with
  | nil => simp
  | cons a l ih => rw [List.foldr_cons, ih, List.toFinset_cons, Finset.gcd_insert, gcd_eq_nat_gcd]; rfl

theorem freeFor_of_uf {A : Finset ℕ} (hA : UF A) :
    ∀ l : List ℕ, l.Nodup → l.toFinset ⊆ A → FreeFor l := by
  classical
  intro l
  induction l with
  | nil => intro _ _ i hi; simp at hi
  | cons a l ih =>
    intro hnd hsub
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, Finset.insert_subset_iff] at hsub
    rw [freeFor_cons]
    refine ⟨fun hl => ?_, ih hnd.2 hsub.2⟩
    have hT : l.toFinset ⊆ A.erase a := fun x hx =>
      Finset.mem_erase.2 ⟨fun e => hnd.1 (e ▸ List.mem_toFinset.1 hx), hsub.2 hx⟩
    have hne : l.toFinset.Nonempty := by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l hl
      exact ⟨x, List.mem_toFinset.2 hx⟩
    have := hA a hsub.1 l.toFinset hT hne
    rw [foldr_gcd_eq]
    have hs : ({x | x ∈ l} : Set ℕ) = (l.toFinset : Set ℕ) := by ext x; simp
    rw [hs]; exact this

theorem freeFor_append_right (l₁ l₂ : List ℕ) (h : FreeFor (l₁ ++ l₂)) : FreeFor l₂ := by
  induction l₁ with
  | nil => simpa using h
  | cons a l ih => rw [List.cons_append, freeFor_cons] at h; exact ih h.2

theorem uf_of_universallyFree {A : Finset ℕ} (hA : UniversallyFree A) : UF A := by
  classical
  intro a ha T hT hne
  have haT : a ∉ T := fun h => by simpa using hT h
  let R := A \ insert a T
  let l := R.toList ++ a :: T.toList
  have hnd : l.Nodup := by
    rw [List.nodup_append]
    refine ⟨R.nodup_toList, List.nodup_cons.2 ⟨by simpa using haT, T.nodup_toList⟩, ?_⟩
    intro x hx y hy hxy
    subst hxy
    rw [Finset.mem_toList, Finset.mem_sdiff] at hx
    rcases List.mem_cons.1 hy with h | h
    · exact hx.2 (h ▸ Finset.mem_insert_self _ _)
    · exact hx.2 (Finset.mem_insert_of_mem (Finset.mem_toList.1 h))
  have hTA : insert a T ⊆ A := Finset.insert_subset ha (hT.trans (Finset.erase_subset _ _))
  have hfin : l.toFinset = A := by
    ext x
    simp only [l, R, List.toFinset_append, List.toFinset_cons, Finset.toList_toFinset,
      Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact hTA h
    · intro hx
      by_cases h : x ∈ insert a T
      · exact Or.inr h
      · exact Or.inl ⟨hx, h⟩
  have hfree := freeFor_append_right _ _ (hA l hnd hfin)
  rw [freeFor_cons] at hfree
  have hl : T.toList ≠ [] := by
    intro e; rw [Finset.toList_eq_nil] at e; exact hne.ne_empty e
  have := hfree.1 hl
  rw [foldr_gcd_eq, Finset.toList_toFinset] at this
  have hs : ({x | x ∈ T.toList} : Set ℕ) = (T : Set ℕ) := by ext x; simp
  rwa [hs] at this

/-- The paper's definition (all arrangements) agrees with the set form. -/
theorem universallyFree_iff (A : Finset ℕ) : UniversallyFree A ↔ UF A :=
  ⟨uf_of_universallyFree, fun hA l hnd hl => freeFor_of_uf hA l hnd (by rw [hl])⟩

/-- Conjecture 5.5 of arXiv:2303.06474v2 in normalised form (known: GitHub issue #45835):
a set `A` of at least two positive integers is universally free iff it splits as `B ⊔ C` with
`lcm(gcd B, gcd C) = lcm A` and both parts universally free. -/
theorem conjecture_glue (A : Finset ℕ) (h0 : ∀ a ∈ A, 0 < a) (h2 : 2 ≤ A.card) :
    UniversallyFree A ↔ ∃ B C : Finset ℕ, B.Nonempty ∧ C.Nonempty ∧ Disjoint B C ∧
      B ∪ C = A ∧ Nat.lcm (B.gcd id) (C.gcd id) = A.lcm id ∧
      UniversallyFree B ∧ UniversallyFree C := by
  simp only [universallyFree_iff]
  exact conj_glue h0 h2

/-- **Triple criterion.** Universally free iff any three distinct elements have two of their
three pairwise lcms equal to the lcm of all three. -/
theorem universallyFree_iff_triples (A : Finset ℕ) (h0 : ∀ a ∈ A, 0 < a) :
    UniversallyFree A ↔ ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z →
      (x ∣ Nat.lcm y z ∧ y ∣ Nat.lcm x z) ∨ (x ∣ Nat.lcm y z ∧ z ∣ Nat.lcm x y) ∨
        (y ∣ Nat.lcm x z ∧ z ∣ Nat.lcm x y) := by
  rw [universallyFree_iff]; exact uf_iff_ultra h0


/-! ### Toric bases: the Graver basis and the universal Markov basis

An exponent vector is a function `u : ℕ → ℕ`; `u a` is the exponent of the variable `x_a` attached to
the generator `a`. A binomial `x^u - x^v` of the toric ideal `I_A` is a pair `(u, v)` of vectors
supported on `A` with the same degree. -/

/-- Degree of `u` over `S`: `∑_{a ∈ S} u(a) a`. -/
def deg (S : Finset ℕ) (u : ℕ → ℕ) : ℕ := ∑ a ∈ S, u a * a

/-- `u` is supported on `S`. -/
def Supp (S : Finset ℕ) (u : ℕ → ℕ) : Prop := ∀ k, u k ≠ 0 → k ∈ S

/-- `x^u - x^v` is a primitive binomial of `I_A`, i.e. an element of the Graver basis `Gr_A`:
a nonzero binomial of `I_A` such that no other nonzero binomial `x^{u'} - x^{v'}` of `I_A` has
`x^{u'} ∣ x^u` and `x^{v'} ∣ x^v`. -/
def Graver (A : Finset ℕ) (u v : ℕ → ℕ) : Prop :=
  Supp A u ∧ Supp A v ∧ u ≠ v ∧ deg A u = deg A v ∧
    ∀ u' v' : ℕ → ℕ, u' ≤ u → v' ≤ v → u' ≠ v' → deg A u' = deg A v' → u' = u ∧ v' = v

/-- Edges of the fibre graph of `b`: two factorizations of `b` (vectors supported on `A` of degree
`b`) whose supports meet. -/
def FibreAdj (A : Finset ℕ) (b : ℕ) (w w' : ℕ → ℕ) : Prop :=
  Supp A w ∧ Supp A w' ∧ deg A w = b ∧ deg A w' = b ∧ ∃ a, w a ≠ 0 ∧ w' a ≠ 0

/-- `x^u - x^v` lies in the universal Markov basis `M_A`, through the fibre-graph criterion:
`u` and `v` are factorizations of the same degree in different connected components of the fibre
graph of that degree. -/
def Markov (A : Finset ℕ) (u v : ℕ → ℕ) : Prop :=
  Supp A u ∧ Supp A v ∧ u ≠ v ∧ deg A u = deg A v ∧
    ¬ Relation.ReflTransGen (FibreAdj A (deg A u)) u v

/-- Restriction of `u` to `S`. -/
def restr (S : Finset ℕ) (u : ℕ → ℕ) : ℕ → ℕ := fun k => if k ∈ S then u k else 0

theorem deg_add (S : Finset ℕ) (u v : ℕ → ℕ) : deg S (u + v) = deg S u + deg S v := by
  simp only [deg, Pi.add_apply, Nat.add_mul, Finset.sum_add_distrib]

theorem deg_union' {A B C : Finset ℕ} (hBC : B ∪ C = A) (hd : Disjoint B C) (u : ℕ → ℕ) :
    deg A u = deg B u + deg C u := by
  subst hBC
  simp only [deg]
  exact Finset.sum_union hd

theorem supp_zero {S : Finset ℕ} {u : ℕ → ℕ} (hu : Supp S u) {k : ℕ} (hk : k ∉ S) : u k = 0 := by
  by_contra h
  exact hk (hu k h)

theorem supp_le {S : Finset ℕ} {u u' : ℕ → ℕ} (hu : Supp S u) (h : u' ≤ u) : Supp S u' :=
  fun k hk => hu k (by have h' : u' k ≤ u k := h k; omega)

theorem deg_eq_zero_of_supp {B C : Finset ℕ} (h : Disjoint B C) {u : ℕ → ℕ} (hu : Supp B u) :
    deg C u = 0 := by
  unfold deg
  apply Finset.sum_eq_zero
  intro c hc
  have : u c = 0 := supp_zero hu (Finset.disjoint_right.1 h hc)
  simp [this]

theorem dvd_deg {S : Finset ℕ} {d : ℕ} (hd : ∀ a ∈ S, d ∣ a) (u : ℕ → ℕ) : d ∣ deg S u := by
  unfold deg
  exact Finset.dvd_sum fun a ha => Dvd.dvd.mul_left (hd a ha) _

theorem le_deg {S : Finset ℕ} {u : ℕ → ℕ} {a : ℕ} (ha : a ∈ S) (hu : u a ≠ 0) : a ≤ deg S u := by
  unfold deg
  rw [← Finset.add_sum_erase S _ ha]
  have : a ≤ u a * a := by
    calc a = 1 * a := (Nat.one_mul a).symm
      _ ≤ u a * a := Nat.mul_le_mul (Nat.one_le_iff_ne_zero.2 hu) le_rfl
  exact le_trans this (Nat.le_add_right _ _)

theorem restr_le (S : Finset ℕ) (u : ℕ → ℕ) : restr S u ≤ u := fun k => by
  simp only [restr]
  split_ifs <;> simp

theorem supp_restr (S : Finset ℕ) (u : ℕ → ℕ) : Supp S (restr S u) := fun k hk => by
  by_contra h
  simp [restr, h] at hk

theorem deg_restr_self (S : Finset ℕ) (u : ℕ → ℕ) : deg S (restr S u) = deg S u := by
  simp only [deg]
  exact Finset.sum_congr rfl fun a ha => by simp [restr, ha]

theorem deg_restr {A B C : Finset ℕ} (hBC : B ∪ C = A) (hd : Disjoint B C) (w : ℕ → ℕ) :
    deg A (restr B w) = deg B w := by
  rw [deg_union' hBC hd, deg_eq_zero_of_supp hd (supp_restr B w), Nat.add_zero, deg_restr_self]

theorem deg_single {S : Finset ℕ} {b : ℕ} (hb : b ∈ S) (q : ℕ) :
    deg S (fun k => if k = b then q else 0) = q * b := by
  unfold deg
  rw [Finset.sum_eq_single b]
  · simp
  · intro x _ hx
    simp [hx]
  · intro h
    exact absurd hb h

theorem lcm_pos {P : Finset ℕ} (h0 : ∀ a ∈ P, 0 < a) : 0 < P.lcm id := by
  rcases Nat.eq_zero_or_pos (P.lcm id) with h | h
  · rw [Finset.lcm_eq_zero_iff] at h
    obtain ⟨a, ha, ha0⟩ := h
    exact absurd ha0 (Nat.pos_iff_ne_zero.1 (h0 a ha))
  · exact h

theorem card_lt_left {B C P : Finset ℕ} (hBC : B ∪ C = P) (hd : Disjoint B C) (hC : C.Nonempty) :
    B.card < P.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨hBC ▸ Finset.subset_union_left, fun hEq => ?_⟩
  obtain ⟨c, hc⟩ := hC
  have hcP : c ∈ P := hBC ▸ Finset.mem_union_right B hc
  rw [← hEq] at hcP
  exact Finset.disjoint_left.1 hd hcP hc

theorem rtg_invariant {r : (ℕ → ℕ) → (ℕ → ℕ) → Prop} {P : (ℕ → ℕ) → Prop}
    (hP : ∀ w w', r w w' → P w → P w') {u v : ℕ → ℕ} (h : Relation.ReflTransGen r u v)
    (hu : P u) : P v := by
  induction h with
  | refl => exact hu
  | tail _ hab ih => exact hP _ _ hab ih

theorem rtg_map {r s : (ℕ → ℕ) → (ℕ → ℕ) → Prop} (f : (ℕ → ℕ) → (ℕ → ℕ))
    (hf : ∀ w w', r w w' → s (f w) (f w')) {u v : ℕ → ℕ} (h : Relation.ReflTransGen r u v) :
    Relation.ReflTransGen s (f u) (f v) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact ih.tail (hf _ _ hab)

theorem fibreAdj_symm {A : Finset ℕ} {b : ℕ} {w w' : ℕ → ℕ} (h : FibreAdj A b w w') :
    FibreAdj A b w' w := by
  obtain ⟨h1, h2, h3, h4, a, ha, ha'⟩ := h
  exact ⟨h2, h1, h4, h3, a, ha', ha⟩

theorem rtg_symm {A : Finset ℕ} {b : ℕ} {u v : ℕ → ℕ}
    (h : Relation.ReflTransGen (FibreAdj A b) u v) : Relation.ReflTransGen (FibreAdj A b) v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (fibreAdj_symm hab) ih

theorem graver_symm {A : Finset ℕ} {u v : ℕ → ℕ} (hg : Graver A u v) : Graver A v u := by
  obtain ⟨hu, hv, hne, hdeg, hprim⟩ := hg
  exact ⟨hv, hu, hne.symm, hdeg.symm, fun u' v' h1 h2 h3 h4 =>
    (hprim v' u' h2 h1 (Ne.symm h3) h4.symm).symm⟩

theorem graver_sub {A B C : Finset ℕ} (hBC : B ∪ C = A) (hd : Disjoint B C) {u v : ℕ → ℕ}
    (huB : Supp B u) (hvB : Supp B v) (hg : Graver A u v) : Graver B u v := by
  obtain ⟨-, -, hne, hdeg, hprim⟩ := hg
  have e : ∀ w, Supp B w → deg A w = deg B w := fun w hw => by
    rw [deg_union' hBC hd, deg_eq_zero_of_supp hd hw, Nat.add_zero]
  refine ⟨huB, hvB, hne, by rw [← e u huB, ← e v hvB]; exact hdeg,
    fun u' v' hu' hv' hne' hd' => ?_⟩
  apply hprim u' v' hu' hv' hne'
  rw [e u' (supp_le huB hu'), e v' (supp_le hvB hv')]
  exact hd'

/-- Arithmetic step of the gluing: if `xB + xC = yB + yC + M` with `L ∣ M`, `M > 0`, the `B`-parts
divisible by `d_B`, the `C`-parts by `d_C` and `L = lcm(d_B, d_C)`, then one part rises by a
positive multiple of `L`. -/
theorem arith {dB dC L M xB yB xC yC : ℕ} (hL : Nat.lcm dB dC = L)
    (hM : L ∣ M) (hMpos : 0 < M)
    (h1 : dB ∣ xB) (h2 : dB ∣ yB) (h3 : dC ∣ xC) (h4 : dC ∣ yC)
    (h : xB + xC = yB + yC + M) :
    (∃ s, 1 ≤ s ∧ xB = yB + L * s) ∨ (∃ s, 1 ≤ s ∧ xC = yC + L * s) := by
  have hBL : dB ∣ M := (hL ▸ Nat.dvd_lcm_left dB dC : dB ∣ L).trans hM
  have hCL : dC ∣ M := (hL ▸ Nat.dvd_lcm_right dB dC : dC ∣ L).trans hM
  obtain ⟨s, rfl⟩ := hM
  have hs : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0
      simp at hMpos
    · exact h0
  by_cases hyx : yB ≤ xB
  · have hX1 : dB ∣ xB - yB := Nat.dvd_sub h1 h2
    have hX2 : dC ∣ xB - yB := by
      have e : xB - yB = (yC + L * s) - xC := by omega
      rw [e]
      exact Nat.dvd_sub (dvd_add h4 hCL) h3
    obtain ⟨s1, hs1⟩ : L ∣ xB - yB := hL ▸ Nat.lcm_dvd hX1 hX2
    rcases Nat.eq_zero_or_pos s1 with h0 | h0
    · subst h0
      rw [Nat.mul_zero] at hs1
      exact Or.inr ⟨s, hs, by omega⟩
    · exact Or.inl ⟨s1, h0, by omega⟩
  · have hY1 : dC ∣ xC - yC := Nat.dvd_sub h3 h4
    have hY2 : dB ∣ xC - yC := by
      have e : xC - yC = (yB + L * s) - xB := by omega
      rw [e]
      exact Nat.dvd_sub (dvd_add h2 hBL) h1
    obtain ⟨s2, hs2⟩ : L ∣ xC - yC := hL ▸ Nat.lcm_dvd hY2 hY1
    rcases Nat.eq_zero_or_pos s2 with h0 | h0
    · subst h0
      rw [Nat.mul_zero] at hs2
      exfalso
      have : 0 < L * s := hMpos
      omega
    · exact Or.inr ⟨s2, h0, by omega⟩

/-- Iterating pieces of degree `L`. -/
theorem iterate_piece {P : Finset ℕ} {L : ℕ}
    (hLC : ∀ u v : ℕ → ℕ, ∀ s, 1 ≤ s → deg P u = deg P v + L * s →
      ∃ w, w ≤ u ∧ Supp P w ∧ deg P w = L) :
    ∀ k, ∀ u v : ℕ → ℕ, ∀ m, k ≤ m → deg P u = deg P v + L * m →
      ∃ w, w ≤ u ∧ Supp P w ∧ deg P w = L * k := by
  intro k
  induction k with
  | zero =>
    intro u v m _ _
    exact ⟨0, fun x => Nat.zero_le _, fun _ h => (h rfl).elim, by simp [deg]⟩
  | succ k ih =>
    intro u v m hkm h
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨w1, hw1u, hw1S, hw1d⟩ := hLC u v (m' + 1) (by omega) h
    have hsplit : u = (u - w1) + w1 := by
      funext x
      simp only [Pi.add_apply, Pi.sub_apply]
      have h' : w1 x ≤ u x := hw1u x
      omega
    have hdeg : deg P (u - w1) = deg P v + L * m' := by
      have h1 := deg_add P (u - w1) w1
      rw [← hsplit] at h1
      have h2 : L * (m' + 1) = L * m' + L := by rw [Nat.mul_add, Nat.mul_one]
      omega
    obtain ⟨w2, hw2u, hw2S, hw2d⟩ := ih (u - w1) v m' (by omega) hdeg
    refine ⟨w1 + w2, fun x => ?_, fun x hx => ?_, ?_⟩
    · have h1 : w1 x ≤ u x := hw1u x
      have h2 : w2 x ≤ (u - w1) x := hw2u x
      simp only [Pi.add_apply, Pi.sub_apply] at h2 ⊢
      omega
    · simp only [Pi.add_apply] at hx
      by_cases h1 : w1 x = 0
      · exact hw2S x (by omega)
      · exact hw1S x h1
    · rw [deg_add, hw1d, hw2d, Nat.mul_add, Nat.mul_one, Nat.add_comm]

/-- **Lemma 4 (pieces of degree `N`).** Let `P` be universally free and `N` a common multiple of
its elements. If `deg u = deg v + t N` with `t ≥ 1`, then some `w ≤ u` has degree `N`. -/
theorem claimY : ∀ n : ℕ, ∀ P : Finset ℕ, P.card = n → (∀ a ∈ P, 0 < a) → UF P →
    ∀ N, (∀ p ∈ P, p ∣ N) → ∀ u v : ℕ → ℕ, ∀ t, 1 ≤ t → deg P u = deg P v + N * t →
      ∃ w, w ≤ u ∧ Supp P w ∧ deg P w = N := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih P hcard h0 hP N hN u v t ht hdeg
  have hLC : ∀ u v : ℕ → ℕ, ∀ s, 1 ≤ s → deg P u = deg P v + P.lcm id * s →
      ∃ w, w ≤ u ∧ Supp P w ∧ deg P w = P.lcm id := by
    intro u v s hs hd
    have hpos : 0 < P.lcm id := lcm_pos h0
    by_cases h2 : 2 ≤ P.card
    · obtain ⟨B, C, hBne, hCne, hdisj, hBC, hlcm, hB, hC⟩ := glue_of_uf h0 h2 hP
      have hBP : B ⊆ P := hBC ▸ Finset.subset_union_left
      have hCP : C ⊆ P := hBC ▸ Finset.subset_union_right
      have hCB : C ∪ B = P := (Finset.union_comm C B).trans hBC
      have hsum : ∀ w, deg P w = deg B w + deg C w := deg_union' hBC hdisj
      have hdvdB : ∀ a ∈ B, B.gcd id ∣ a := fun a ha => Finset.gcd_dvd (f := id) ha
      have hdvdC : ∀ a ∈ C, C.gcd id ∣ a := fun a ha => Finset.gcd_dvd (f := id) ha
      have hNB : ∀ p ∈ B, p ∣ P.lcm id := fun p hp => Finset.dvd_lcm (f := id) (hBP hp)
      have hNC : ∀ p ∈ C, p ∣ P.lcm id := fun p hp => Finset.dvd_lcm (f := id) (hCP hp)
      have h0B : ∀ a ∈ B, 0 < a := fun a ha => h0 a (hBP ha)
      have h0C : ∀ a ∈ C, 0 < a := fun a ha => h0 a (hCP ha)
      have hd' : deg B u + deg C u = deg B v + deg C v + P.lcm id * s := by
        have := hsum u
        have := hsum v
        omega
      rcases arith hlcm (dvd_mul_right _ _) (Nat.mul_pos hpos hs) (dvd_deg hdvdB u)
          (dvd_deg hdvdB v) (dvd_deg hdvdC u) (dvd_deg hdvdC v) hd' with
        ⟨s1, hs1, e1⟩ | ⟨s1, hs1, e1⟩
      · obtain ⟨w, hwu, hwS, hwd⟩ := ih B.card (by rw [← hcard]; exact card_lt_left hBC hdisj hCne)
          B rfl h0B hB (P.lcm id) hNB u v s1 hs1 e1
        exact ⟨w, hwu, fun k hk => hBP (hwS k hk),
          by rw [hsum, hwd, deg_eq_zero_of_supp hdisj hwS, Nat.add_zero]⟩
      · obtain ⟨w, hwu, hwS, hwd⟩ := ih C.card
          (by rw [← hcard]; exact card_lt_left hCB hdisj.symm hBne)
          C rfl h0C hC (P.lcm id) hNC u v s1 hs1 e1
        exact ⟨w, hwu, fun k hk => hCP (hwS k hk),
          by rw [hsum, hwd, deg_eq_zero_of_supp hdisj.symm hwS, Nat.zero_add]⟩
    · have hc : P.card = 0 ∨ P.card = 1 := by omega
      rcases hc with hc | hc
      · rw [Finset.card_eq_zero] at hc
        subst hc
        simp only [deg, Finset.sum_empty, Finset.lcm_empty] at hd
        omega
      · obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 hc
        have hp : 0 < p := h0 p (Finset.mem_singleton_self p)
        simp only [deg, Finset.sum_singleton, Finset.lcm_singleton, id_eq, normalize_eq] at hd ⊢
        have hup : u p ≠ 0 := by
          intro h
          rw [h, Nat.zero_mul] at hd
          have : 0 < p * s := Nat.mul_pos hp hs
          omega
        refine ⟨fun k => if k = p then 1 else 0, fun k => ?_, fun k hk => ?_, by simp⟩
        · by_cases hk : k = p
          · dsimp only
            rw [ite_eq_left hk, hk]
            omega
          · dsimp only
            rw [ite_eq_right hk]
            exact Nat.zero_le _
        · by_cases hkp : k = p
          · exact Finset.mem_singleton.2 hkp
          · simp [hkp] at hk
  obtain ⟨k, rfl⟩ : P.lcm id ∣ N := Finset.lcm_dvd hN
  exact iterate_piece hLC k u v (k * t)
    (by calc k = k * 1 := (Nat.mul_one k).symm
          _ ≤ k * t := Nat.mul_le_mul le_rfl ht)
    (by rw [hdeg, Nat.mul_assoc])

/-- The projection used when a primitive binomial lives on one side `B` of a gluing: keep the
`B`-coordinates and replace the `C`-part by a power of `x_{b₀}` of the same degree. -/
def proj (B C : Finset ℕ) (b0 : ℕ) (w : ℕ → ℕ) : ℕ → ℕ :=
  fun k => (if k ∈ B then w k else 0) + (if k = b0 then deg C w / b0 else 0)

theorem deg_proj {B C : Finset ℕ} {b0 : ℕ} (hb0 : b0 ∈ B) (w : ℕ → ℕ) :
    deg B (proj B C b0 w) = deg B w + deg C w / b0 * b0 := by
  have : proj B C b0 w = restr B w + fun k => if k = b0 then deg C w / b0 else 0 := rfl
  rw [this, deg_add, deg_restr_self, deg_single hb0]

/-- A path in the fibre graph of `A` between two vectors supported on `B` projects to a path in the
fibre graph of `B`. -/
theorem inside {A B C : Finset ℕ} (h0 : ∀ a ∈ A, 0 < a) (hdisj : Disjoint B C) (hBC : B ∪ C = A)
    (hlcm : Nat.lcm (B.gcd id) (C.gcd id) = A.lcm id) (hBne : B.Nonempty)
    {u v : ℕ → ℕ} (hu : Supp B u) (hv : Supp B v)
    (hpath : Relation.ReflTransGen (FibreAdj A (deg A u)) u v) :
    Relation.ReflTransGen (FibreAdj B (deg B u)) u v := by
  obtain ⟨b0, hb0⟩ := hBne
  have hBA : B ⊆ A := hBC ▸ Finset.subset_union_left
  have hb0pos : 0 < b0 := h0 b0 (hBA hb0)
  have hsum : ∀ w, deg A w = deg B w + deg C w := deg_union' hBC hdisj
  have hAu : deg A u = deg B u := by rw [hsum, deg_eq_zero_of_supp hdisj hu, Nat.add_zero]
  have hdiv : ∀ w, deg A w = deg A u → b0 ∣ deg C w := by
    intro w hw
    have h1 : B.gcd id ∣ deg C w := by
      have e : deg C w = deg B u - deg B w := by
        have := hsum w
        omega
      rw [e]
      exact Nat.dvd_sub (dvd_deg (fun a ha => Finset.gcd_dvd (f := id) ha) u)
        (dvd_deg (fun a ha => Finset.gcd_dvd (f := id) ha) w)
    have h2 : C.gcd id ∣ deg C w := dvd_deg (fun a ha => Finset.gcd_dvd (f := id) ha) w
    have h3 : A.lcm id ∣ deg C w := hlcm ▸ Nat.lcm_dvd h1 h2
    exact (Finset.dvd_lcm (f := id) (hBA hb0)).trans h3
  have hπ : ∀ w, Supp B w → proj B C b0 w = w := by
    intro w hw
    funext k
    simp only [proj, deg_eq_zero_of_supp hdisj hw, Nat.zero_div, ite_self, Nat.add_zero]
    by_cases hk : k ∈ B
    · simp [hk]
    · simp [hk, supp_zero hw hk]
  have hsupp : ∀ z, Supp B (proj B C b0 z) := by
    intro z k hk
    by_cases hkB : k ∈ B
    · exact hkB
    · by_cases hkb : k = b0
      · rw [hkb]
        exact hb0
      · simp [proj, hkB, hkb] at hk
  have hdeg : ∀ z, deg A z = deg A u → deg B (proj B C b0 z) = deg A u := by
    intro z hz
    rw [deg_proj hb0, Nat.div_mul_cancel (hdiv z hz), ← hsum, hz]
  have hedge : ∀ w w', FibreAdj A (deg A u) w w' →
      FibreAdj B (deg A u) (proj B C b0 w) (proj B C b0 w') := by
    rintro w w' ⟨hw, hw', hdw, hdw', a, ha, ha'⟩
    refine ⟨hsupp w, hsupp w', hdeg w hdw, hdeg w' hdw', ?_⟩
    by_cases haB : a ∈ B
    · refine ⟨a, ?_, ?_⟩
      · dsimp only [proj]
        rw [ite_eq_left haB]
        omega
      · dsimp only [proj]
        rw [ite_eq_left haB]
        omega
    · have haC : a ∈ C := by
        have := hw a ha
        rw [← hBC, Finset.mem_union] at this
        tauto
      have hapos : 0 < a := h0 a (hBC ▸ Finset.mem_union_right B haC)
      have hpos : ∀ z, deg A z = deg A u → z a ≠ 0 → proj B C b0 z b0 ≠ 0 := by
        intro z hz hza
        have hle : a ≤ deg C z := le_deg haC hza
        have hcpos : 0 < deg C z := lt_of_lt_of_le hapos hle
        have hq : 0 < deg C z / b0 :=
          Nat.div_pos_iff.2 ⟨hb0pos, Nat.le_of_dvd hcpos (hdiv z hz)⟩
        dsimp only [proj]
        rw [ite_eq_left hb0, ite_eq_left (rfl : b0 = b0)]
        omega
      exact ⟨b0, hpos w hdw ha, hpos w' hdw' ha'⟩
  have h := rtg_map (proj B C b0) hedge hpath
  rw [hπ u hu, hπ v hv, hAu] at h
  exact h

/-- A primitive binomial whose `C`-degrees differ is the binomial of two factorizations of
`lcm A`, one on `C` and one on `B`; those are never joined in the fibre graph. -/
theorem cross_case {A B C : Finset ℕ} (h0 : ∀ a ∈ A, 0 < a) (hdisj : Disjoint B C)
    (hBC : B ∪ C = A) (hlcm : Nat.lcm (B.gcd id) (C.gcd id) = A.lcm id) (hB : UF B) (hC : UF C)
    {u v : ℕ → ℕ} (hg : Graver A u v) (hlt : deg C v < deg C u)
    (hpath : Relation.ReflTransGen (FibreAdj A (deg A u)) u v) : False := by
  obtain ⟨hu, hv, hne, hdeg, hprim⟩ := hg
  have hBA : B ⊆ A := hBC ▸ Finset.subset_union_left
  have hCA : C ⊆ A := hBC ▸ Finset.subset_union_right
  have hsum : ∀ w, deg A w = deg B w + deg C w := deg_union' hBC hdisj
  have hLpos : 0 < A.lcm id := lcm_pos h0
  have gB : ∀ w, B.gcd id ∣ deg B w := fun w =>
    dvd_deg (fun a ha => Finset.gcd_dvd (f := id) ha) w
  have gC : ∀ w, C.gcd id ∣ deg C w := fun w =>
    dvd_deg (fun a ha => Finset.gcd_dvd (f := id) ha) w
  have hBL : B.gcd id ∣ A.lcm id := hlcm ▸ Nat.dvd_lcm_left _ _
  have hX1 : C.gcd id ∣ deg C u - deg C v := Nat.dvd_sub (gC u) (gC v)
  have hX2 : B.gcd id ∣ deg C u - deg C v := by
    have e : deg C u - deg C v = deg B v - deg B u := by
      have := hsum u
      have := hsum v
      omega
    rw [e]
    exact Nat.dvd_sub (gB v) (gB u)
  obtain ⟨s, hs⟩ : A.lcm id ∣ deg C u - deg C v := hlcm ▸ Nat.lcm_dvd hX2 hX1
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · rw [h, Nat.mul_zero] at hs
      omega
    · exact h
  have h0B : ∀ a ∈ B, 0 < a := fun a ha => h0 a (hBA ha)
  have h0C : ∀ a ∈ C, 0 < a := fun a ha => h0 a (hCA ha)
  have hNB : ∀ p ∈ B, p ∣ A.lcm id := fun p hp => Finset.dvd_lcm (f := id) (hBA hp)
  have hNC : ∀ p ∈ C, p ∣ A.lcm id := fun p hp => Finset.dvd_lcm (f := id) (hCA hp)
  obtain ⟨w, hwu, hwS, hwd⟩ :=
    claimY C.card C rfl h0C hC (A.lcm id) hNC u v s hs1 (by omega)
  obtain ⟨w', hwv, hw'S, hw'd⟩ := claimY B.card B rfl h0B hB (A.lcm id) hNB v u s hs1
    (by
      have := hsum u
      have := hsum v
      omega)
  have hAw : deg A w = A.lcm id := by
    rw [hsum, deg_eq_zero_of_supp hdisj.symm hwS, hwd, Nat.zero_add]
  have hAw' : deg A w' = A.lcm id := by
    rw [hsum, deg_eq_zero_of_supp hdisj hw'S, hw'd, Nat.add_zero]
  have hww' : w ≠ w' := by
    intro h
    have : deg C w' = 0 := deg_eq_zero_of_supp hdisj hw'S
    rw [← h, hwd] at this
    omega
  obtain ⟨e1, e2⟩ := hprim w w' hwu hwv hww' (by rw [hAw, hAw'])
  rw [← e1, ← e2] at hpath
  have key : ∀ z z', FibreAdj A (deg A w) z z' → (∃ c ∈ C, z c ≠ 0) → (∃ c ∈ C, z' c ≠ 0) := by
    rintro z z' ⟨hz, hz', hdz, hdz', a, ha, ha'⟩ ⟨c, hc, hzc⟩
    by_cases haC : a ∈ C
    · exact ⟨a, haC, ha'⟩
    · exfalso
      have haB : a ∈ B := by
        have := hz a ha
        rw [← hBC, Finset.mem_union] at this
        tauto
      have h1 : a ≤ deg B z := le_deg haB ha
      have h2 : c ≤ deg C z := le_deg hc hzc
      have hapos := h0 a (hBA haB)
      have hcpos := h0 c (hCA hc)
      have hsz := hsum z
      rw [hdz, hAw] at hsz
      have hdC : A.lcm id ∣ deg C z := by
        have e1 : B.gcd id ∣ deg C z := by
          have e : deg C z = A.lcm id - deg B z := by omega
          rw [e]
          exact Nat.dvd_sub hBL (gB z)
        exact hlcm ▸ Nat.lcm_dvd e1 (gC z)
      have := Nat.le_of_dvd (by omega) hdC
      omega
  have hstart : ∃ c ∈ C, w c ≠ 0 := by
    by_contra hcon
    have : deg C w = 0 := by
      unfold deg
      exact Finset.sum_eq_zero fun c hc => by
        have : w c = 0 := by
          by_contra h
          exact hcon ⟨c, hc, h⟩
        simp [this]
    omega
  obtain ⟨c, hc, hvc⟩ := rtg_invariant key hpath hstart
  exact hvc (supp_zero hw'S (Finset.disjoint_right.1 hdisj hc))

theorem graver_markov_aux : ∀ n : ℕ, ∀ A : Finset ℕ, A.card = n → (∀ a ∈ A, 0 < a) → UF A →
    ∀ u v : ℕ → ℕ, Graver A u v → ¬ Relation.ReflTransGen (FibreAdj A (deg A u)) u v := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih A hcard h0 hA u v hg hpath
  by_cases h2 : 2 ≤ A.card
  · obtain ⟨B, C, hBne, hCne, hdisj, hBC, hlcm, hB, hC⟩ := glue_of_uf h0 h2 hA
    have hBA : B ⊆ A := hBC ▸ Finset.subset_union_left
    have hCA : C ⊆ A := hBC ▸ Finset.subset_union_right
    have hCB : C ∪ B = A := (Finset.union_comm C B).trans hBC
    have hlcm' : Nat.lcm (C.gcd id) (B.gcd id) = A.lcm id := (Nat.lcm_comm _ _).trans hlcm
    have hsum : ∀ w, deg A w = deg B w + deg C w := deg_union' hBC hdisj
    rcases lt_trichotomy (deg C v) (deg C u) with hlt | heq | hgt
    · exact cross_case h0 hdisj hBC hlcm hB hC hg hlt hpath
    · obtain ⟨hu, hv, hne, hdeg, hprim⟩ := hg
      by_cases hr : restr B u = restr B v
      · have hrC : restr C u ≠ restr C v := by
          intro hrC
          apply hne
          funext k
          by_cases hkB : k ∈ B
          · have := congrFun hr k
            simp only [restr, ite_eq_left hkB] at this
            exact this
          · by_cases hkC : k ∈ C
            · have := congrFun hrC k
              simp only [restr, ite_eq_left hkC] at this
              exact this
            · have hkA : k ∉ A := by
                rw [← hBC, Finset.mem_union]
                tauto
              rw [supp_zero hu hkA, supp_zero hv hkA]
        obtain ⟨e1, e2⟩ := hprim _ _ (restr_le C u) (restr_le C v) hrC
          (by rw [deg_restr hCB hdisj.symm, deg_restr hCB hdisj.symm]; exact heq.symm)
        have huC : Supp C u := e1 ▸ supp_restr C u
        have hvC : Supp C v := e2 ▸ supp_restr C v
        exact ih C.card (by rw [← hcard]; exact card_lt_left hCB hdisj.symm hBne) C rfl
          (fun a ha => h0 a (hCA ha)) hC u v
          (graver_sub hCB hdisj.symm huC hvC ⟨hu, hv, hne, hdeg, hprim⟩)
          (inside h0 hdisj.symm hCB hlcm' hCne huC hvC hpath)
      · obtain ⟨e1, e2⟩ := hprim _ _ (restr_le B u) (restr_le B v) hr
          (by
            rw [deg_restr hBC hdisj, deg_restr hBC hdisj]
            have := hsum u
            have := hsum v
            omega)
        have huB : Supp B u := e1 ▸ supp_restr B u
        have hvB : Supp B v := e2 ▸ supp_restr B v
        exact ih B.card (by rw [← hcard]; exact card_lt_left hBC hdisj hCne) B rfl
          (fun a ha => h0 a (hBA ha)) hB u v
          (graver_sub hBC hdisj huB hvB ⟨hu, hv, hne, hdeg, hprim⟩)
          (inside h0 hdisj hBC hlcm hBne huB hvB hpath)
    · have hpath' := rtg_symm hpath
      rw [hg.2.2.2.1] at hpath'
      exact cross_case h0 hdisj hBC hlcm hB hC (graver_symm hg) hgt hpath'
  · obtain ⟨hu, hv, hne, hdeg, -⟩ := hg
    apply hne
    funext k
    by_cases hk : k ∈ A
    · have hc : A.card = 1 := by
        have := Finset.card_pos.2 ⟨k, hk⟩
        omega
      obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 hc
      have hkp : k = p := Finset.mem_singleton.1 hk
      rw [hkp]
      simp only [deg, Finset.sum_singleton] at hdeg
      exact Nat.eq_of_mul_eq_mul_right (h0 p (Finset.mem_singleton_self p)) hdeg
    · rw [supp_zero hu hk, supp_zero hv hk]

/-- Every element of the universal Markov basis is primitive (`M_A ⊆ Gr_A`), for any finite set
of positive integers. -/
theorem markov_graver {A : Finset ℕ} (h0 : ∀ a ∈ A, 0 < a) {u v : ℕ → ℕ} (hm : Markov A u v) :
    Graver A u v := by
  obtain ⟨hu, hv, hne, hdeg, hnp⟩ := hm
  refine ⟨hu, hv, hne, hdeg, fun u' v' hu' hv' hne' hd' => ?_⟩
  by_contra hcon
  apply hnp
  have hsplitu : u = u' + (u - u') := by
    funext k
    simp only [Pi.add_apply, Pi.sub_apply]
    have h' : u' k ≤ u k := hu' k
    omega
  have hsplitv : v = v' + (v - v') := by
    funext k
    simp only [Pi.add_apply, Pi.sub_apply]
    have h' : v' k ≤ v k := hv' k
    omega
  have h1 := deg_add A u' (u - u')
  have h2 := deg_add A v' (v - v')
  rw [← hsplitu] at h1
  rw [← hsplitv] at h2
  have zero_of_deg : ∀ z, Supp A z → deg A z = 0 → ∀ k, z k = 0 := by
    intro z hz hdz k
    by_contra hk
    have := le_deg (hz k hk) hk
    have := h0 k (hz k hk)
    omega
  have hsuppr : Supp A (u - u') := supp_le hu (fun k => by simp only [Pi.sub_apply]; omega)
  have hsupps : Supp A (v - v') := supp_le hv (fun k => by simp only [Pi.sub_apply]; omega)
  have hsuppv' : Supp A v' := supp_le hv hv'
  have hsuppu' : Supp A u' := supp_le hu hu'
  -- the part `r = u - u'` is nonzero
  obtain ⟨k, hk⟩ : ∃ k, (u - u') k ≠ 0 := by
    by_contra hcon'
    have hr0 : ∀ k, (u - u') k = 0 := fun k => by
      by_contra h
      exact hcon' ⟨k, h⟩
    have hdr : deg A (u - u') = 0 := by
      unfold deg
      exact Finset.sum_eq_zero fun a _ => by simp only [hr0 a, Nat.zero_mul]
    have hs0 := zero_of_deg _ hsupps (by omega)
    apply hcon
    constructor
    · funext j
      have := hr0 j
      have := hu' j
      simp only [Pi.sub_apply] at *
      omega
    · funext j
      have := hs0 j
      have := hv' j
      simp only [Pi.sub_apply] at *
      omega
  -- the part `v'` is nonzero
  obtain ⟨k', hk'⟩ : ∃ k, v' k ≠ 0 := by
    by_contra hcon'
    have hv0 : ∀ k, v' k = 0 := fun k => by
      by_contra h
      exact hcon' ⟨k, h⟩
    have hdv : deg A v' = 0 := by
      unfold deg
      exact Finset.sum_eq_zero fun a _ => by simp only [hv0 a, Nat.zero_mul]
    have hu0 := zero_of_deg u' hsuppu' (by omega)
    exact hne' (funext fun j => by rw [hu0 j, hv0 j])
  have hmid : Supp A (v' + (u - u')) := fun j hj => by
    simp only [Pi.add_apply] at hj
    by_cases h : v' j = 0
    · exact hsuppr j (by omega)
    · exact hsuppv' j h
  have hdmid : deg A (v' + (u - u')) = deg A u := by
    rw [deg_add]
    omega
  refine Relation.ReflTransGen.tail (b := v' + (u - u')) (Relation.ReflTransGen.single ?_) ?_
  · refine ⟨hu, hmid, rfl, hdmid, k, ?_, ?_⟩
    · simp only [Pi.sub_apply] at hk
      omega
    · simp only [Pi.add_apply]
      omega
  · refine ⟨hmid, hv, hdmid, hdeg.symm, k', ?_, ?_⟩
    · simp only [Pi.add_apply]
      omega
    · have h' : v' k' ≤ v k' := hv' k'
      omega

/-- **Main theorem (Gr_A = M_A).** For a universally free set `A` of positive integers, a binomial
of `I_A` is primitive (lies in the Graver basis) if and only if it lies in the universal Markov
basis. The direction `Gr_A ⊆ M_A` is the new one. -/
theorem graver_iff_markov (A : Finset ℕ) (h0 : ∀ a ∈ A, 0 < a) (hA : UniversallyFree A)
    (u v : ℕ → ℕ) : Graver A u v ↔ Markov A u v :=
  ⟨fun hg => ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1,
      graver_markov_aux A.card A rfl h0 ((universallyFree_iff A).1 hA) u v hg⟩,
    markov_graver h0⟩

/-- Sanity check of the definitions: `x_2^3 - x_3^2` is in the Graver basis of `{2, 3}`. -/
theorem graver_two_three :
    Graver {2, 3} (fun k => if k = 2 then 3 else 0) (fun k => if k = 3 then 2 else 0) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun h => ?_, by simp [deg], fun u' v' hu' hv' hne hd => ?_⟩
  · by_cases h : k = 2
    · simp [h]
    · simp [h] at hk
  · by_cases h : k = 3
    · simp [h]
    · simp [h] at hk
  · have := congrFun h 2
    simp at this
  · have hu0 : ∀ k, k ≠ 2 → u' k = 0 := fun k hk => by
      have := hu' k
      simp only [ite_eq_right hk] at this
      omega
    have hv0 : ∀ k, k ≠ 3 → v' k = 0 := fun k hk => by
      have := hv' k
      simp only [ite_eq_right hk] at this
      omega
    have h2 : u' 2 ≤ 3 := by simpa using hu' 2
    have h3 : v' 3 ≤ 2 := by simpa using hv' 3
    have hd' : u' 2 * 2 + u' 3 * 3 = v' 2 * 2 + v' 3 * 3 := by
      simpa [deg] using hd
    rw [hu0 3 (by decide), hv0 2 (by decide)] at hd'
    have hcase : (u' 2 = 3 ∧ v' 3 = 2) ∨ (u' 2 = 0 ∧ v' 3 = 0) := by omega
    rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · constructor
      · funext k
        by_cases hk : k = 2
        · subst hk; simp [ha]
        · simp [hk, hu0 k hk]
      · funext k
        by_cases hk : k = 3
        · subst hk; simp [hb]
        · simp [hk, hv0 k hk]
    · exfalso
      apply hne
      funext k
      by_cases hk2 : k = 2
      · subst hk2; rw [ha, hv0 2 (by decide)]
      · by_cases hk3 : k = 3
        · subst hk3; rw [hb, hu0 3 (by decide)]
        · rw [hu0 k hk2, hv0 k hk3]

/-- Sanity check: sets with at most two elements are universally free. -/
theorem universallyFree_of_card_le_two (A : Finset ℕ) (h0 : ∀ a ∈ A, 0 < a) (h : A.card ≤ 2) :
    UniversallyFree A := by
  rw [universallyFree_iff_triples A h0]
  intro x hx y hy z hz hxy hxz hyz
  exfalso
  have hsub : ({x, y, z} : Finset ℕ) ⊆ A := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  have h3 : ({x, y, z} : Finset ℕ).card = 3 := Finset.card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have := Finset.card_le_card hsub
  omega

end UnivFree
