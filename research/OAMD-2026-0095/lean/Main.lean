import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
Hypergraphs with edges of size at most `r` and an Ore-type condition on shadow degrees
(Question 30 of Li, Lu and Luo, arXiv:2505.12035v1): two different non-adjacent vertices have degree
sum at least `n + d`. For `d ≤ 2r - 3` and `n > (r-1)(2r-1) - d` the condition forces at least `n`
edges. If `r - 3` is the number of elements of a finite field and `d ≤ 2r - 7`, it does not for
`n = 2(r-2)^2 - d`. If `r - 2` is the number of elements of a finite field, there is a hypergraph on
`r^2 - 3r + 4` vertices with fewer edges than vertices in which all pairs are adjacent.
-/

namespace OAMD.BergeCount
open Finset

variable {n : ℕ}

/-- `u` and `v` are different and lie in a common edge of `H`. -/
def Adj (H : Finset (Finset (Fin n))) (u v : Fin n) : Prop := u ≠ v ∧ ∃ e ∈ H, u ∈ e ∧ v ∈ e

instance (H : Finset (Finset (Fin n))) (u v : Fin n) : Decidable (Adj H u v) := by
  unfold Adj; infer_instance

/-- Shadow degree: the number of vertices adjacent to `u`. -/
def deg (H : Finset (Finset (Fin n))) (u : Fin n) : ℕ := (univ.filter fun v => Adj H u v).card

/-- Every two different non-adjacent vertices have shadow degree sum at least `m`. -/
def Ore (H : Finset (Finset (Fin n))) (m : ℕ) : Prop :=
  ∀ u v : Fin n, u ≠ v → ¬ Adj H u v → m ≤ deg H u + deg H v

instance (H : Finset (Finset (Fin n))) (m : ℕ) : Decidable (Ore H m) := by
  unfold Ore; infer_instance

/-- A Hamiltonian Berge cycle: an ordering of the `n` vertices and `n` different edges, cyclically
incident. -/
def HamBerge (H : Finset (Finset (Fin n))) : Prop :=
  ∃ (v : Fin n → Fin n) (e : Fin n → Finset (Fin n)), Function.Injective v ∧
    Function.Injective e ∧ ∀ i j : Fin n, (j : ℕ) = (i + 1) % n → e i ∈ H ∧ v i ∈ e i ∧ v j ∈ e i

/-- A Hamiltonian Berge cycle needs `n` edges. -/
lemma HamBerge.card_le {H : Finset (Finset (Fin n))} (h : HamBerge H) : n ≤ H.card := by
  obtain ⟨v, e, -, he, h⟩ := h
  have hm : ∀ i : Fin n, e i ∈ H := fun i =>
    (h i ⟨(i + 1) % n, Nat.mod_lt _ (by have := i.2; omega)⟩ rfl).1
  have := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin n))) (t := H) e
    (fun i _ => hm i) (fun a _ b _ hab => he hab)
  simpa using this

/-! ### The count -/

/-- The number of edges that contain `v`. -/
def num (H : Finset (Finset (Fin n))) (v : Fin n) : ℕ := (H.filter fun e => v ∈ e).card

/-- Each edge at `v` gives `v` at most `r - 1` neighbours. -/
lemma deg_le (r : ℕ) (H : Finset (Finset (Fin n))) (h3 : ∀ e ∈ H, e.card ≤ r) (v : Fin n) :
    deg H v ≤ (r - 1) * num H v := by
  have h : (univ.filter fun w => Adj H v w) ⊆ (H.filter fun e => v ∈ e).biUnion fun e => e.erase v := by
    intro w hw
    obtain ⟨hvw, e, he, hv, hw⟩ := (Finset.mem_filter.1 hw).2
    exact Finset.mem_biUnion.2 ⟨e, Finset.mem_filter.2 ⟨he, hv⟩, Finset.mem_erase.2 ⟨hvw.symm, hw⟩⟩
  rw [mul_comm]
  refine (Finset.card_le_card h).trans (Finset.card_biUnion_le_card_mul _ _ _ fun e he => ?_)
  obtain ⟨he, hv⟩ := Finset.mem_filter.1 he
  rw [Finset.card_erase_of_mem hv]
  exact Nat.sub_le_sub_right (h3 e he) 1

/-- Counting pairs (vertex, edge that contains it). -/
lemma sum_num_le (r : ℕ) (H : Finset (Finset (Fin n))) (h3 : ∀ e ∈ H, e.card ≤ r) :
    ∑ v, num H v ≤ r * H.card := by
  have h : ∑ v, num H v = ∑ e ∈ H, e.card := by
    simp only [num, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.card_filter]; simp
  rw [h, mul_comm]
  simpa using Finset.sum_le_card_nsmul H (fun e => e.card) r h3

/-- The integer inequality behind Theorem 1, with `s = r - 1`. -/
lemma arith (s d x y a b : ℤ) (hs : 1 ≤ s) (hy : 0 ≤ y) (hd : d ≤ 2 * s - 1) (ha : x ≤ s * a)
    (hb : x + y + 1 + d - x ≤ s * b) (hn : s * (2 * s + 1) + 1 ≤ x + y + 1 + d) (har : a ≤ s) :
    (s + 1) * (x + y) < (x + 1) * a + y * b := by
  have h1 : 2 * s + 2 ≤ a + b := by
    by_contra h
    have : s * (a + b) ≤ s * (2 * s + 1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    nlinarith
  have h2 : y * (2 * s + 2 - a) ≤ y * b := mul_le_mul_of_nonneg_left (by omega) hy
  obtain ⟨t, rfl⟩ : ∃ t, a = s + 1 - t := ⟨s + 1 - a, by ring⟩
  have h3 : x + 1 - y ≤ s * (3 - 2 * t) := by nlinarith
  have h4 : t * (x + 1 - y) < s + 1 := by
    rcases (show t = 1 ∨ 2 ≤ t by omega) with rfl | ht
    · linarith
    · have : x + 1 - y ≤ 0 := h3.trans (mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega))
      have := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℤ) ≤ t by omega) this
      omega
  nlinarith

/-- **Theorem 1.** Edges of size at most `r` and the condition with `n + d`, where `d ≤ 2r - 3`: for
`n > (r-1)(2r-1) - d` there are at least `n` edges. -/
theorem card_ge (r d n : ℕ) (hr : 2 ≤ r) (hd : d + 3 ≤ 2 * r) (hn : (r - 1) * (2 * r - 1) < n + d)
    (H : Finset (Finset (Fin n))) (h3 : ∀ e ∈ H, e.card ≤ r) (ho : Ore H (n + d)) :
    n ≤ H.card := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hn' : s * (2 * s + 1) < n + d := by
    rwa [show s + 1 - 1 = s from rfl, show 2 * (s + 1) - 1 = 2 * s + 1 by omega] at hn
  have hdeg := deg_le _ H h3
  have hsum := sum_num_le _ H h3
  rw [show s + 1 - 1 = s from rfl] at hdeg
  have hn0 : 0 < n := by nlinarith
  obtain ⟨x, -, hx⟩ := Finset.exists_min_image univ (deg H) ⟨⟨0, hn0⟩, Finset.mem_univ _⟩
  -- `a` and `b` are the least numbers of edges that `deg H x` and `n + d - deg H x` neighbours need
  have hex : ∀ m : ℕ, ∃ a, m ≤ s * a ∧ ∀ k, m ≤ s * k → a ≤ k := fun m =>
    have h : ∃ a, m ≤ s * a := ⟨m, Nat.le_mul_of_pos_left m (by omega)⟩
    ⟨Nat.find h, Nat.find_spec h, fun _ hk => Nat.find_min' h hk⟩
  obtain ⟨a, ha, ha'⟩ := hex (deg H x)
  obtain ⟨b, hb, hb'⟩ := hex (n + d - deg H x)
  have hna : ∀ v, a ≤ num H v := fun v => ha' _ ((hx v (Finset.mem_univ v)).trans (hdeg v))
  rcases Nat.lt_or_ge s a with has | has
  · have h1 : n * a ≤ ∑ v, num H v := by
      simpa using Finset.card_nsmul_le_sum univ (num H) a fun v _ => hna v
    have h2 : (s + 1) * n ≤ (s + 1) * H.card := by
      calc (s + 1) * n ≤ a * n := Nat.mul_le_mul_right n has
        _ = n * a := mul_comm _ _
        _ ≤ _ := h1.trans hsum
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  · set N := univ.filter fun v => v = x ∨ Adj H x v with hN
    set R := univ.filter fun v => ¬ (v = x ∨ Adj H x v) with hR
    have hNc : N.card = deg H x + 1 := by
      have : N = insert x (univ.filter fun v => Adj H x v) := by
        ext v; simp [hN]
      rw [this, Finset.card_insert_of_notMem fun h => (Finset.mem_filter.1 h).2.1 rfl]
      rfl
    have hc : N.card + R.card = n := by
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
        (fun v => v = x ∨ Adj H x v)
      rwa [Finset.card_univ, Fintype.card_fin] at this
    have hRn : ∀ v ∈ R, b ≤ num H v := by
      intro v hv
      have hv := (Finset.mem_filter.1 hv).2
      push Not at hv
      have := ho x v hv.1.symm hv.2
      exact hb' _ (le_trans (by omega) (hdeg v))
    have h1 : N.card * a ≤ ∑ v ∈ N, num H v := by
      simpa using Finset.card_nsmul_le_sum N (num H) a fun v _ => hna v
    have h2 : R.card * b ≤ ∑ v ∈ R, num H v := by
      simpa using Finset.card_nsmul_le_sum R (num H) b hRn
    have h4 : ∑ v, num H v = ∑ v ∈ N, num H v + ∑ v ∈ R, num H v :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hNc] at h1 hc
    have h5 := arith s d (deg H x) R.card a b (by omega) (by omega) (by omega) (by exact_mod_cast ha)
      (by push_cast [← hc] at hb ⊢; zify at hb ⊢; omega) (by zify at hn' hc; linarith) (by exact_mod_cast has)
    have h6 : (s + 1) * (deg H x + R.card) < (s + 1) * H.card := by
      have h7 : (deg H x + 1) * a + R.card * b ≤ (s + 1) * H.card :=
        (Nat.add_le_add h1 h2).trans (h4 ▸ hsum)
      zify at h7 ⊢
      linarith
    have := Nat.lt_of_mul_lt_mul_left h6
    omega

lemma Ore.mono {H : Finset (Finset (Fin n))} {a b : ℕ} (h : Ore H b) (hab : a ≤ b) : Ore H a :=
  fun u v huv hn => hab.trans (h u v huv hn)

/-- **Theorem 1, second part.** For `n ≥ 2r(r-1)` this holds for every `d`. -/
theorem card_ge_all (r d n : ℕ) (hr : 2 ≤ r) (hn : 2 * r * (r - 1) ≤ n) (H : Finset (Finset (Fin n)))
    (h3 : ∀ e ∈ H, e.card ≤ r) (ho : Ore H (n + d)) : n ≤ H.card := by
  refine card_ge r 0 n hr (by omega) ?_ H h3 (ho.mono (by omega))
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [show s + 1 - 1 = s from rfl] at hn ⊢
  rw [show 2 * (s + 1) - 1 = 2 * s + 1 by omega]
  nlinarith

/-- Some hypergraph on `n` vertices with edges of size at most `r` satisfies the condition with `n + d`
and has fewer than `n` edges. -/
def Few (r d n : ℕ) : Prop :=
  ∃ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card ≤ r) ∧ Ore H (n + d) ∧ H.card < n

/-- The upper bound for `N_d(r)`, the largest `n` with `Few r d n`. -/
theorem Few.le {r d n : ℕ} (hr : 2 ≤ r) (hd : d + 3 ≤ 2 * r) (h : Few r d n) :
    n + d ≤ (r - 1) * (2 * r - 1) := by
  obtain ⟨H, h1, h2, h3⟩ := h
  by_contra hn
  exact absurd (card_ge r d n hr hd (by omega) H h1 h2) (by omega)

/-- Nine triples on ten vertices. -/
def H10 : Finset (Finset (Fin 10)) :=
  {{0,2,4},{0,1,9},{0,3,5},{1,3,6},{1,5,7},{2,3,7},{2,5,6},{4,8,9},{6,7,8}}

/-- Eight triples on nine vertices, from study OAMD-2026-0035. -/
def H9 : Finset (Finset (Fin 9)) :=
  {{0,1,2},{0,3,4},{1,5,6},{2,7,8},{3,5,7},{3,6,8},{4,5,8},{4,6,7}}

/-- For `r = 3` the upper bound is exact: `N_0(3) = 10` and `N_1(3) = 9`. -/
theorem exact_three : IsGreatest {n | Few 3 0 n} 10 ∧ IsGreatest {n | Few 3 1 n} 9 := by
  refine ⟨⟨⟨H10, ?_⟩, fun n h => ?_⟩, ⟨⟨H9, ?_⟩, fun n h => ?_⟩⟩
  · decide +kernel
  · have := Few.le (by norm_num) (by norm_num) h; omega
  · decide +kernel
  · have := Few.le (by norm_num) (by norm_num) h; omega

/-! ### Two copies of a covered set, glued along `C` -/

section glue
variable {A ι : Type} [Fintype A] [Fintype ι]

/-- If every two elements of `A` lie in a common set `L i` of size at most `r`, then `Fin n` with
`n = 2|A| - |C|` carries a hypergraph with at most `2|ι|` edges of size at most `r` in which every
shadow degree is at least `|A| - 1`. -/
lemma glue (L : ι → A → Prop) (r : ℕ)
    (hr : ∀ i, Nat.card {x // L i x} ≤ r) (hcov : ∀ x y, x ≠ y → ∃ i, L i x ∧ L i y)
    (C : Finset A) (n : ℕ) (hn : n + C.card = 2 * Fintype.card A) :
    ∃ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card ≤ r) ∧ H.card ≤ 2 * Fintype.card ι ∧
      ∀ v, Fintype.card A ≤ deg H v + 1 := by
  classical
  let V := A ⊕ {x // x ∉ C}
  have hV : Fintype.card V = n := by
    have h1 : Fintype.card {x // x ∉ C} = Fintype.card A - C.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have h2 := Finset.card_le_univ C
    rw [Fintype.card_sum, h1]; omega
  let φ : Fin n ≃ V := (Fintype.equivFinOfCardEq hV).symm
  let π : V → A := Sum.elim id Subtype.val
  let S : Bool → V → Prop := fun b v => Sum.elim (fun x => b = false ∨ x ∈ C) (fun _ => b = true) v
  have hinj : ∀ b v w, S b v → S b w → π v = π w → v = w := by
    rintro b (x | ⟨x, hx⟩) (y | ⟨y, hy⟩) h1 h2 h
    · exact congrArg _ h
    · simp only [S, Sum.elim_inl, Sum.elim_inr] at h1 h2
      simp only [π, Sum.elim_inl, Sum.elim_inr, id] at h
      subst h; simp_all
    · simp only [S, Sum.elim_inl, Sum.elim_inr] at h1 h2
      simp only [π, Sum.elim_inl, Sum.elim_inr, id] at h
      subst h; simp_all
    · simp only [π, Sum.elim_inr] at h
      subst h; rfl
  have hsec : ∀ b x, ∃ v, S b v ∧ π v = x := by
    intro b x
    by_cases h : b = false ∨ x ∈ C
    · exact ⟨Sum.inl x, h, rfl⟩
    · push Not at h
      exact ⟨Sum.inr ⟨x, h.2⟩, by simpa [S] using h.1, rfl⟩
  have hside : ∀ v, ∃ b, S b v := by
    rintro (x | x)
    · exact ⟨false, Or.inl rfl⟩
    · exact ⟨true, rfl⟩
  let E : ι × Bool → Finset (Fin n) := fun p => univ.filter fun k => S p.2 (φ k) ∧ L p.1 (π (φ k))
  refine ⟨univ.image E, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨⟨i, b⟩, -, rfl⟩ := Finset.mem_image.1 he
    refine le_trans ?_ (hr i)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_le_card_of_injOn (fun k => π (φ k)) ?_ ?_
    · intro k hk
      have := (Finset.mem_filter.1 hk).2
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, this.2⟩)
    · intro k hk l hl h
      exact φ.injective (hinj b _ _ (Finset.mem_filter.1 hk).2.1 (Finset.mem_filter.1 hl).2.1 h)
  · refine Finset.card_image_le.trans ?_
    simp [Finset.card_univ, Fintype.card_prod, mul_comm]
  · intro u
    obtain ⟨b, hb⟩ := hside (φ u)
    choose σ hσ1 hσ2 using hsec b
    have h1 : ((univ.erase (π (φ u))).image fun x => φ.symm (σ x)).card = Fintype.card A - 1 := by
      rw [Finset.card_image_of_injective, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ]
      intro x y h
      have := φ.symm.injective h
      rw [← hσ2 x, ← hσ2 y, this]
    have h2 : ((univ.erase (π (φ u))).image fun x => φ.symm (σ x)) ⊆
        univ.filter fun v => Adj (univ.image E) u v := by
      intro v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
      have hx := Finset.ne_of_mem_erase hx
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
      · rintro h
        apply hx
        rw [h, Equiv.apply_symm_apply, hσ2]
      · obtain ⟨i, hi1, hi2⟩ := hcov _ _ hx
        refine ⟨E (i, b), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_, ?_⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hb, hi2⟩
        · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          simp only [Equiv.apply_symm_apply, hσ2]
          exact ⟨hσ1 x, hi1⟩
    have h3 := Finset.card_le_card h2
    rw [h1] at h3
    change _ ≤ deg _ u at h3
    omega

/-- One copy only: all pairs of `Fin |A|` are adjacent and there are at most `|ι|` edges. -/
lemma single (L : ι → A → Prop) (r : ℕ)
    (hr : ∀ i, Nat.card {x // L i x} ≤ r) (hcov : ∀ x y, x ≠ y → ∃ i, L i x ∧ L i y)
    (n : ℕ) (hn : Fintype.card A = n) :
    ∃ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card ≤ r) ∧ H.card ≤ Fintype.card ι ∧
      ∀ u v, u ≠ v → Adj H u v := by
  classical
  let φ : Fin n ≃ A := (Fintype.equivFinOfCardEq hn).symm
  let E : ι → Finset (Fin n) := fun i => univ.filter fun k => L i (φ k)
  refine ⟨univ.image E, ?_, Finset.card_image_le, ?_⟩
  · intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
    refine le_trans ?_ (hr i)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_le_card_of_injOn φ ?_ φ.injective.injOn
    intro k hk
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hk).2⟩)
  · intro u v huv
    obtain ⟨i, h1, h2⟩ := hcov _ _ (φ.injective.ne huv)
    exact ⟨huv, E i, Finset.mem_image_of_mem _ (Finset.mem_univ _),
      Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩⟩

end glue

/-! ### The projective plane over `F` with the points of a parabola doubled -/

section plane
variable (F : Type) [Field F]

/-- Affine points `(x, y)`, slopes, second copies of the points `(s, s²)`, and two copies of the
vertical direction. -/
abbrev Pt := (F × F) ⊕ (F ⊕ (F ⊕ Bool))

/-- Lines `y = m x + b`, vertical lines `x = c`, and the line at infinity. -/
abbrev Ln := (F × F) ⊕ (F ⊕ Unit)

variable {F}

/-- Incidence. -/
def On : Ln F → Pt F → Prop
  | .inl (m, b), .inl (x, y) => y = m * x + b
  | .inl (m, _), .inr (.inl k) => k = m
  | .inl (m, b), .inr (.inr (.inl s)) => s * s = m * s + b
  | .inl _, .inr (.inr (.inr _)) => False
  | .inr (.inl c), .inl (x, _) => x = c
  | .inr (.inl _), .inr (.inl _) => False
  | .inr (.inl c), .inr (.inr (.inl s)) => s = c
  | .inr (.inl _), .inr (.inr (.inr _)) => True
  | .inr (.inr _), .inl _ => False
  | .inr (.inr _), .inr (.inl _) => True
  | .inr (.inr _), .inr (.inr (.inl _)) => False
  | .inr (.inr _), .inr (.inr (.inr _)) => True

/-- Two affine points lie on a common line; `(x, y) = (x', y')` is allowed. -/
lemma aff (x y x' y' : F) : (∃ m b, y = m * x + b ∧ y' = m * x' + b) ∨ x = x' := by
  by_cases h : x = x'
  · exact Or.inr h
  · have h' : x - x' ≠ 0 := sub_ne_zero.2 h
    refine Or.inl ⟨(y - y') / (x - x'), y - (y - y') / (x - x') * x, by ring, ?_⟩
    field_simp
    ring

lemma cover (P Q : Pt F) (hPQ : P ≠ Q) : ∃ l : Ln F, On l P ∧ On l Q := by
  rcases P with ⟨x, y⟩ | k | s | i <;> rcases Q with ⟨x', y'⟩ | k' | s' | i'
  · rcases aff x y x' y' with ⟨m, b, h1, h2⟩ | h
    · exact ⟨.inl (m, b), h1, h2⟩
    · exact ⟨.inr (.inl x), rfl, h.symm⟩
  · exact ⟨.inl (k', y - k' * x), by simp [On], rfl⟩
  · rcases aff x y s' (s' * s') with ⟨m, b, h1, h2⟩ | h
    · exact ⟨.inl (m, b), h1, h2⟩
    · exact ⟨.inr (.inl x), rfl, h.symm⟩
  · exact ⟨.inr (.inl x), rfl, trivial⟩
  · exact ⟨.inl (k, y' - k * x'), rfl, by simp [On]⟩
  · exact ⟨.inr (.inr ()), trivial, trivial⟩
  · exact ⟨.inl (k, s' * s' - k * s'), rfl, by simp [On]⟩
  · exact ⟨.inr (.inr ()), trivial, trivial⟩
  · rcases aff s (s * s) x' y' with ⟨m, b, h1, h2⟩ | h
    · exact ⟨.inl (m, b), h1, h2⟩
    · exact ⟨.inr (.inl s), rfl, h.symm⟩
  · exact ⟨.inl (k', s * s - k' * s), by simp [On], rfl⟩
  · rcases aff s (s * s) s' (s' * s') with ⟨m, b, h1, h2⟩ | h
    · exact ⟨.inl (m, b), h1, h2⟩
    · exact ⟨.inr (.inl s), rfl, h.symm⟩
  · exact ⟨.inr (.inl s), rfl, trivial⟩
  · exact ⟨.inr (.inl x'), trivial, rfl⟩
  · exact ⟨.inr (.inr ()), trivial, trivial⟩
  · exact ⟨.inr (.inl s'), trivial, rfl⟩
  · exact ⟨.inr (.inr ()), trivial, trivial⟩

variable [Fintype F]

/-- A line `y = m x + b` meets the parabola in at most two points. -/
lemma parabola [DecidableEq F] (m b : F) : (univ.filter fun s : F => s * s = m * s + b).card ≤ 2 := by
  by_cases h : ∃ s0 : F, s0 * s0 = m * s0 + b
  · obtain ⟨s0, h0⟩ := h
    refine (Finset.card_le_card (t := {s0, m - s0}) ?_).trans Finset.card_le_two
    intro s hs
    have hs := (Finset.mem_filter.1 hs).2
    have : (s - s0) * (s - (m - s0)) = 0 := by linear_combination hs - h0
    rcases mul_eq_zero.1 this with h | h
    · simp [sub_eq_zero.1 h]
    · simp [sub_eq_zero.1 h]
  · rw [Finset.filter_eq_empty_iff.2 fun s _ hs => h ⟨s, hs⟩]; simp

/-- Every line has at most `q + 3` points. -/
lemma size (l : Ln F) : Nat.card {P : Pt F // On l P} ≤ Fintype.card F + 3 := by
  classical
  have key : ∀ (p : F × F → Prop) (a b : F → Prop) (c : Bool → Prop),
      (∀ P : Pt F, On l P ↔ Sum.elim p (Sum.elim a (Sum.elim b c)) P) →
      Nat.card {P : Pt F // On l P} = (univ.filter p).card + ((univ.filter a).card +
        ((univ.filter b).card + (univ.filter c).card)) := by
    intro p a b c h
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_congr fun P _ => h P]
    simp only [Finset.card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    congr!
  rcases l with ⟨m, b⟩ | c | u
  · rw [key (fun P => P.2 = m * P.1 + b) (fun k => k = m) (fun s => s * s = m * s + b)
      (fun _ => False) (by rintro (P | P | P | P) <;> rfl)]
    have h1 : (univ.filter fun P : F × F => P.2 = m * P.1 + b).card = Fintype.card F := by
      rw [← Finset.card_univ, ← Finset.card_image_of_injective univ
        (f := fun x : F => (x, m * x + b)) fun x y h => congrArg Prod.fst h]
      congr 1; ext ⟨x, y⟩; simp [eq_comm]
    have h2 := parabola m b
    have h3 : (univ.filter fun k : F => k = m).card = 1 :=
      Finset.card_eq_one.2 ⟨m, by ext; simp⟩
    rw [h1, h3]; simp only [Finset.filter_false, Finset.card_empty]; omega
  · rw [key (fun P => P.1 = c) (fun _ => False) (fun s => s = c)
      (fun _ => True) (by rintro (P | P | P | P) <;> rfl)]
    have h1 : (univ.filter fun P : F × F => P.1 = c).card = Fintype.card F := by
      rw [← Finset.card_univ, ← Finset.card_image_of_injective univ
        (f := fun y : F => (c, y)) fun x y h => congrArg Prod.snd h]
      congr 1; ext ⟨x, y⟩; simp [eq_comm]
    have h3 : (univ.filter fun k : F => k = c).card = 1 :=
      Finset.card_eq_one.2 ⟨c, by ext; simp⟩
    rw [h1, h3]; simp
  · rw [key (fun _ => False) (fun _ => True) (fun _ => False)
      (fun _ => True) (by rintro (P | P | P | P) <;> rfl)]
    simp

/-- **Theorem 2.** Let `r = q + 3` where `q` is the number of elements of a finite field, let
`d ≤ 2r - 7` and `n = 2(r-2)² - d`. There is a hypergraph on `n` vertices with edges of size at most
`r` and fewer than `n` edges, in which every shadow degree is at least `(r-2)² = (n+d)/2`. So the
condition with `n + d` holds, and there is no Hamiltonian Berge cycle. -/
theorem few_edges (r d n : ℕ) (hr : r = Fintype.card F + 3) (hd : d + 7 ≤ 2 * r)
    (hn : n + d = 2 * (r - 2) ^ 2) :
    ∃ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card ≤ r) ∧ H.card < n ∧
      (∀ v, (r - 2) ^ 2 ≤ deg H v) ∧ Ore H (n + d) ∧ ¬ HamBerge H := by
  classical
  set q := Fintype.card F with hq
  have hA : Fintype.card (Pt F) = q * q + (q + (q + 2)) := by simp [Fintype.card_sum, hq]
  have hι : Fintype.card (Ln F) = q * q + (q + 1) := by simp [Fintype.card_sum, hq]
  have h2 : (r - 2) ^ 2 = q * q + 2 * q + 1 := by
    rw [hr, show q + 3 - 2 = q + 1 from rfl]; ring
  rw [h2] at hn ⊢
  obtain ⟨C, -, hC⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Pt F))) (n := d + 2)
    (by rw [Finset.card_univ, hA]; omega)
  obtain ⟨H, h3, hc, hdeg⟩ := glue (On (F := F)) r (fun l => hr ▸ size l) cover C n
    (by rw [hC, hA]; omega)
  rw [hι] at hc
  rw [hA] at hdeg
  have hlt : H.card < n := by omega
  have hdeg' : ∀ v, q * q + 2 * q + 1 ≤ deg H v := fun v => by have := hdeg v; omega
  exact ⟨H, h3, hlt, hdeg', fun u v _ _ => by have := hdeg' u; have := hdeg' v; omega,
    fun hb => absurd hb.card_le (by omega)⟩

/-- **Theorem 3(b).** With `r = q + 3` as before there is a hypergraph on `(r-2)² + 1` vertices with
edges of size at most `r` and fewer edges than vertices, in which every two vertices are adjacent. -/
theorem complete_shadow_b (r n : ℕ) (hr : r = Fintype.card F + 3) (hn : n = (r - 2) ^ 2 + 1) :
    ∃ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card ≤ r) ∧ H.card < n ∧
      (∀ u v, u ≠ v → Adj H u v) ∧ (∀ m, Ore H m) ∧ ¬ HamBerge H := by
  classical
  set q := Fintype.card F with hq
  have hq0 : 0 < q := Fintype.card_pos
  have hA : Fintype.card (Pt F) = q * q + (q + (q + 2)) := by simp [Fintype.card_sum, hq]
  have hι : Fintype.card (Ln F) = q * q + (q + 1) := by simp [Fintype.card_sum, hq]
  have h2 : (r - 2) ^ 2 = q * q + 2 * q + 1 := by
    rw [hr, show q + 3 - 2 = q + 1 from rfl]; ring
  obtain ⟨H, h3, hc, hadj⟩ := single (On (F := F)) r (fun l => hr ▸ size l) cover n
    (by rw [hA]; omega)
  rw [hι] at hc
  exact ⟨H, h3, by omega, hadj, fun m u v huv h => absurd (hadj u v huv) h,
    fun hb => absurd hb.card_le (by omega)⟩

/-- The plane with only the vertical direction doubled, as a part of `Pt F`. -/
def small : (F × F) ⊕ (F ⊕ Bool) → Pt F := Sum.map id (Sum.map id Sum.inr)

omit [Field F] [Fintype F] in
lemma small_injective : Function.Injective (small (F := F)) :=
  Function.injective_id.sumMap (Function.injective_id.sumMap Sum.inr_injective)

/-- Without the twins of the parabola every line has at most `q + 2` points. -/
lemma small_size (l : Ln F) : Nat.card {P // On l (small P)} ≤ Fintype.card F + 2 := by
  classical
  have key : ∀ (p : F × F → Prop) (a : F → Prop) (c : Bool → Prop),
      (∀ P, On l (small P) ↔ Sum.elim p (Sum.elim a c) P) →
      Nat.card {P // On l (small P)} = (univ.filter p).card + ((univ.filter a).card +
        (univ.filter c).card) := by
    intro p a c h
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_congr fun P _ => h P]
    simp only [Finset.card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    congr!
  rcases l with ⟨m, b⟩ | c | u
  · rw [key (fun P => P.2 = m * P.1 + b) (fun k => k = m)
      (fun _ => False) (by rintro (P | P | P) <;> rfl)]
    have h1 : (univ.filter fun P : F × F => P.2 = m * P.1 + b).card = Fintype.card F := by
      rw [← Finset.card_univ, ← Finset.card_image_of_injective univ
        (f := fun x : F => (x, m * x + b)) fun x y h => congrArg Prod.fst h]
      congr 1; ext ⟨x, y⟩; simp [eq_comm]
    have h3 : (univ.filter fun k : F => k = m).card = 1 :=
      Finset.card_eq_one.2 ⟨m, by ext; simp⟩
    rw [h1, h3]; simp only [Finset.filter_false, Finset.card_empty]; omega
  · rw [key (fun P => P.1 = c) (fun _ => False)
      (fun _ => True) (by rintro (P | P | P) <;> rfl)]
    have h1 : (univ.filter fun P : F × F => P.1 = c).card = Fintype.card F := by
      rw [← Finset.card_univ, ← Finset.card_image_of_injective univ
        (f := fun y : F => (c, y)) fun x y h => congrArg Prod.snd h]
      congr 1; ext ⟨x, y⟩; simp [eq_comm]
    rw [h1]; simp
  · rw [key (fun _ => False) (fun _ => True)
      (fun _ => True) (by rintro (P | P | P) <;> rfl)]
    simp

/-- **Theorem 3(a).** Let `r = q + 2` where `q` is the number of elements of a finite field. There is a
hypergraph on `n = q² + q + 2 = r² - 3r + 4` vertices with edges of size at most `r` and fewer edges
than vertices, in which every two vertices are adjacent. -/
theorem complete_shadow_a (r n : ℕ) (hr : r = Fintype.card F + 2) (hn : n + 3 * r = r ^ 2 + 4) :
    ∃ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card ≤ r) ∧ H.card < n ∧
      (∀ u v, u ≠ v → Adj H u v) ∧ (∀ m, Ore H m) ∧ ¬ HamBerge H := by
  classical
  set q := Fintype.card F with hq
  have hA : Fintype.card ((F × F) ⊕ (F ⊕ Bool)) = q * q + (q + 2) := by simp [Fintype.card_sum, hq]
  have hι : Fintype.card (Ln F) = q * q + (q + 1) := by simp [Fintype.card_sum, hq]
  have h2 : n = q * q + (q + 2) := by rw [hr] at hn; nlinarith
  obtain ⟨H, h3, hc, hadj⟩ := single (fun l P => On (F := F) l (small P)) r
    (fun l => hr ▸ small_size l) (fun P Q h => cover _ _ (small_injective.ne h)) n (by rw [hA, h2])
  rw [hι] at hc
  exact ⟨H, h3, by omega, hadj, fun m u v huv h => absurd (hadj u v huv) h,
    fun hb => absurd hb.card_le (by omega)⟩

/-- What Theorems 2 and 3 say about Question 30: if the statement asked for there holds for `r = q + 3`
with constants `d0` and `n0`, then `n0 > (r-2)² + 1`, and `n0 > 2(r-2)² - d0` when `d0 ≤ 2r - 7`. -/
theorem question30_b (r d0 n0 : ℕ) (hr : r = Fintype.card F + 3)
    (h : ∀ n, n0 ≤ n → ∀ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card ≤ r) → Ore H (n + d0) →
      HamBerge H) :
    (r - 2) ^ 2 + 1 < n0 ∧ (d0 + 7 ≤ 2 * r → 2 * (r - 2) ^ 2 < n0 + d0) := by
  constructor
  · by_contra hn
    obtain ⟨H, h1, -, -, h2, h3⟩ := complete_shadow_b (F := F) r _ hr rfl
    exact h3 (h _ (by omega) H h1 (h2 _))
  · intro hd
    by_contra hn
    have hle : d0 ≤ 2 * (r - 2) ^ 2 := by
      have : r - 2 ≤ (r - 2) ^ 2 := Nat.le_self_pow (by norm_num) _
      omega
    obtain ⟨H, h1, -, -, h2, h3⟩ := few_edges (F := F) r d0 (2 * (r - 2) ^ 2 - d0) hr hd (by omega)
    exact h3 (h _ (by omega) H h1 h2)

/-- The same for `r = q + 2`: then `n0 > r² - 3r + 4`, for every `d0`. -/
theorem question30_a (r d0 n0 : ℕ) (hr : r = Fintype.card F + 2)
    (h : ∀ n, n0 ≤ n → ∀ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card ≤ r) → Ore H (n + d0) →
      HamBerge H) : r ^ 2 + 4 < n0 + 3 * r := by
  by_contra hn
  have hle : 3 * r ≤ r ^ 2 + 4 := by rw [hr]; nlinarith
  obtain ⟨H, h1, -, -, h2, h3⟩ := complete_shadow_a (F := F) r (r ^ 2 + 4 - 3 * r) hr (by omega)
  exact h3 (h _ (by omega) H h1 (h2 _))

end plane

/-- **Corollary 4(a)** for a prime number `p` and `r = p + 3`. -/
theorem prime_range (p r d : ℕ) (hp : p.Prime) (hr : r = p + 3) (hd : d + 7 ≤ 2 * r) :
    Few r d (2 * (r - 2) ^ 2 - d) ∧ ∀ n, Few r d n → n + d ≤ (r - 1) * (2 * r - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, fun n h => h.le (by omega) (by omega)⟩
  have hle : d ≤ 2 * (r - 2) ^ 2 := by
    have : r - 2 ≤ (r - 2) ^ 2 := Nat.le_self_pow (by norm_num) _
    omega
  obtain ⟨H, h1, h2, -, h3, -⟩ := few_edges (F := ZMod p) r d (2 * (r - 2) ^ 2 - d)
    (by rw [ZMod.card, hr]) hd (by omega)
  exact ⟨H, h1, h3, h2⟩

/-- All triples on six vertices. -/
def T6 : Finset (Finset (Fin 6)) := univ.powersetCard 3

/-- Check of the definitions: the hypergraph of all triples on six vertices satisfies the condition
and does have a Hamiltonian Berge cycle, namely 0, 1, ..., 5 with edges {i, i+1, i+2}. -/
theorem sane : (∀ e ∈ T6, e.card = 3) ∧ Ore T6 (6 + 1) ∧ HamBerge T6 := by
  refine ⟨by decide +kernel, by decide +kernel, id, fun i => {i, i + 1, i + 2}, ?_, ?_, ?_⟩
  · exact Function.injective_id
  · decide +kernel
  · decide +kernel

end OAMD.BergeCount
