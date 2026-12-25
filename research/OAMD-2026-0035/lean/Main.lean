import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
Conjecture 7 of Li, Lu and Luo (arXiv:2505.12035v1) fails for n = 6, 7, 8, 9, because its
hypothesis allows fewer than n hyperedges there. For n ≥ 10 the hypothesis forces at least n
hyperedges, so this reason disappears. Whether the conjecture holds for n ≥ 10 is not settled here.
-/

namespace OAMD.OreBerge
open Finset

variable {n : ℕ}

/-- `u` and `v` are adjacent in the 2-shadow of `H`. -/
def Adj (H : Finset (Finset (Fin n))) (u v : Fin n) : Prop := u ≠ v ∧ ∃ e ∈ H, u ∈ e ∧ v ∈ e

instance (H : Finset (Finset (Fin n))) (u v : Fin n) : Decidable (Adj H u v) := by
  unfold Adj; infer_instance

/-- Degree in the 2-shadow. -/
def deg (H : Finset (Finset (Fin n))) (u : Fin n) : ℕ := (univ.filter fun v => Adj H u v).card

/-- Every two distinct non-adjacent vertices have shadow degree sum at least `m`. -/
def Ore (H : Finset (Finset (Fin n))) (m : ℕ) : Prop :=
  ∀ u v : Fin n, u ≠ v → ¬ Adj H u v → m ≤ deg H u + deg H v

instance (H : Finset (Finset (Fin n))) (m : ℕ) : Decidable (Ore H m) := by
  unfold Ore; infer_instance

/-- A Hamiltonian Berge cycle: `n` distinct vertices and `n` distinct hyperedges, cyclically
incident. -/
def HamBerge (H : Finset (Finset (Fin n))) : Prop :=
  ∃ (v : Fin n → Fin n) (e : Fin n → Finset (Fin n)), Function.Injective v ∧
    Function.Injective e ∧ ∀ i j : Fin n, (j : ℕ) = (i + 1) % n → e i ∈ H ∧ v i ∈ e i ∧ v j ∈ e i

/-- The statement "additive constant `d` suffices for all `n ≥ 6`". `Claim 1` is Conjecture 7. -/
def Claim (d : ℕ) : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card ≤ 3) → Ore H (n + d) → HamBerge H

lemma HamBerge.card_le {H : Finset (Finset (Fin n))} (h : HamBerge H) : n ≤ H.card := by
  obtain ⟨v, e, -, he, h⟩ := h
  have hm : ∀ i : Fin n, e i ∈ H := fun i =>
    (h i ⟨(i + 1) % n, Nat.mod_lt _ (by have := i.2; omega)⟩ rfl).1
  have := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin n))) (t := H) e
    (fun i _ => hm i) (fun a _ b _ hab => he hab)
  simpa using this

def H6 : Finset (Finset (Fin 6)) := {{0,1,2},{0,4,5},{1,3,5},{2,3,4}}
def H7 : Finset (Finset (Fin 7)) := {{0,3,4},{0,5,6},{1,3,5},{1,4,6},{2,3,6},{2,4,5}}
def H8 : Finset (Finset (Fin 8)) := {{0,1,2},{0,3,4},{1,3,5},{2,6,7},{3,6,7},{4,5,6},{4,5,7}}
def H9 : Finset (Finset (Fin 9)) :=
  {{0,1,2},{0,3,4},{1,5,6},{2,7,8},{3,5,7},{3,6,8},{4,5,8},{4,6,7}}

lemma h6 : (∀ e ∈ H6, e.card = 3) ∧ H6.card = 4 ∧ Ore H6 (6 + 2) := by decide +kernel
lemma h7 : (∀ e ∈ H7, e.card = 3) ∧ H7.card = 6 ∧ Ore H7 (7 + 1) := by decide +kernel
lemma h8 : (∀ e ∈ H8, e.card = 3) ∧ H8.card = 7 ∧ Ore H8 (8 + 1) := by decide +kernel
lemma h9 : (∀ e ∈ H9, e.card = 3) ∧ H9.card = 8 ∧ Ore H9 (9 + 1) := by decide +kernel

lemma Ore.mono {H : Finset (Finset (Fin n))} {a b : ℕ} (h : Ore H b) (hab : a ≤ b) : Ore H a :=
  fun u v huv hn => hab.trans (h u v huv hn)

/-- Counterexamples to Conjecture 7 on 6, 7, 8 and 9 vertices, all 3-uniform. -/
theorem counterexamples (n : ℕ) (h1 : 6 ≤ n) (h2 : n ≤ 9) :
    ∃ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = 3) ∧ Ore H (n + 1) ∧ H.card < n ∧
      ¬ HamBerge H := by
  have key : ∀ (m : ℕ) (H : Finset (Finset (Fin m))), H.card < m → ¬ HamBerge H :=
    fun m H hc hb => absurd hb.card_le (by omega)
  interval_cases n
  · exact ⟨H6, h6.1, h6.2.2.mono (by omega), by rw [h6.2.1]; omega, key _ _ (by rw [h6.2.1]; omega)⟩
  · exact ⟨H7, h7.1, h7.2.2, by rw [h7.2.1]; omega, key _ _ (by rw [h7.2.1]; omega)⟩
  · exact ⟨H8, h8.1, h8.2.2, by rw [h8.2.1]; omega, key _ _ (by rw [h8.2.1]; omega)⟩
  · exact ⟨H9, h9.1, h9.2.2, by rw [h9.2.1]; omega, key _ _ (by rw [h9.2.1]; omega)⟩

/-- No additive constant `d ≤ 2` works for all `n ≥ 6`; `d = 1` is Conjecture 7. -/
theorem claim_false (d : ℕ) (hd : d ≤ 2) : ¬ Claim d := fun h => by
  have := (h 6 le_rfl H6 (fun e he => (h6.1 e he).le) (h6.2.2.mono (by omega))).card_le
  rw [h6.2.1] at this; omega

/-- The six-vertex example has four edges of size three, every non-adjacent pair has degree sum
exactly `8 = n + 2`, and it has no Hamiltonian Berge cycle. -/
theorem six_vertices : (∀ e ∈ H6, e.card = 3) ∧ H6.card = 4 ∧
    (∀ u v : Fin 6, u ≠ v → ¬ Adj H6 u v → deg H6 u + deg H6 v = 6 + 2) ∧ ¬ HamBerge H6 := by
  refine ⟨h6.1, h6.2.1, by decide +kernel, fun h => ?_⟩
  have := h.card_le
  rw [h6.2.1] at this; omega

lemma Adj.symm {H : Finset (Finset (Fin n))} {u v : Fin n} (h : Adj H u v) : Adj H v u :=
  ⟨h.1.symm, let ⟨e, he, a, b⟩ := h.2; ⟨e, he, b, a⟩⟩

/-- Double counting: the shadow degrees sum to at most six times the number of hyperedges. -/
lemma sum_deg_le (H : Finset (Finset (Fin n))) (h3 : ∀ e ∈ H, e.card ≤ 3) :
    ∑ u, deg H u ≤ 6 * H.card := by
  have h1 : ∑ u, deg H u = (univ.filter fun p : Fin n × Fin n => Adj H p.1 p.2).card := by
    simp only [deg, Finset.card_filter]
    rw [← Finset.univ_product_univ, Finset.sum_product]
  have h2 : (univ.filter fun p : Fin n × Fin n => Adj H p.1 p.2) ⊆ H.biUnion offDiag := by
    rintro ⟨u, v⟩ hp
    obtain ⟨huv, e, he, hu, hv⟩ := (Finset.mem_filter.1 hp).2
    exact Finset.mem_biUnion.2 ⟨e, he, Finset.mem_offDiag.2 ⟨hu, hv, huv⟩⟩
  have h4 : ∀ e ∈ H, e.offDiag.card ≤ 6 := by
    intro e he
    have := h3 e he
    rw [Finset.offDiag_card]
    interval_cases e.card <;> omega
  calc _ = _ := h1
    _ ≤ (H.biUnion offDiag).card := Finset.card_le_card h2
    _ ≤ ∑ e ∈ H, e.offDiag.card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ H, 6 := Finset.sum_le_sum h4
    _ = 6 * H.card := by simp [mul_comm]

lemma arith (d r : ℕ) (h9 : 9 ≤ d + r) (h : d * d + d + (r * r + 2 * r) ≤ 6 * (d + r)) :
    d = 5 ∧ r = 4 := by
  have hr : r ≤ 6 := by nlinarith [sq_nonneg ((d : ℤ) * 2 - 5), sq_nonneg ((r : ℤ) - 2)]
  have hd : d ≤ 6 := by nlinarith [sq_nonneg ((d : ℤ) * 2 - 5), sq_nonneg ((r : ℤ) - 2)]
  interval_cases r <;> interval_cases d <;> omega

/-- For `n ≥ 10` the hypothesis of Conjecture 7 forces at least `n` hyperedges. -/
theorem card_ge (n : ℕ) (hn : 10 ≤ n) (H : Finset (Finset (Fin n)))
    (h3 : ∀ e ∈ H, e.card ≤ 3) (ho : Ore H (n + 1)) : n ≤ H.card := by
  by_contra hlt
  have hS := sum_deg_le H h3
  obtain ⟨x, -, hx⟩ := Finset.exists_min_image univ (deg H) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set N := univ.filter fun v => Adj H x v with hN
  set R := (univ.erase x).filter fun v => ¬ Adj H x v with hR
  have hNe : N = (univ.erase x).filter fun v => Adj H x v := by
    ext v; simp only [hN, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact ⟨fun h => ⟨h.1.symm, h⟩, fun h => h.2⟩
  have hdN : N.card = deg H x := rfl
  have hc : deg H x + R.card + 1 = n := by
    have := Finset.card_filter_add_card_filter_not (s := univ.erase x) (fun v => Adj H x v)
    rw [← hNe, ← hR, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin] at this
    omega
  have hsum : ∑ u, deg H u = deg H x + (∑ u ∈ N, deg H u + ∑ u ∈ R, deg H u) := by
    rw [hNe, hR, Finset.sum_filter_add_sum_filter_not, Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  have hRd : ∀ v ∈ R, R.card + 2 ≤ deg H v := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := Finset.mem_filter.1 hv
    have := ho x v (Finset.ne_of_mem_erase hv1).symm hv2
    omega
  have hsN : N.card * deg H x ≤ ∑ u ∈ N, deg H u := by
    simpa using Finset.card_nsmul_le_sum N (deg H) (deg H x) fun v _ => hx v (Finset.mem_univ v)
  have hsR : R.card * (R.card + 2) ≤ ∑ u ∈ R, deg H u := by
    simpa using Finset.card_nsmul_le_sum R (deg H) (R.card + 2) hRd
  rw [hdN] at hsN
  obtain ⟨hd5, hr4⟩ := arith (deg H x) R.card (by omega) (by nlinarith)
  -- the extremal case n = 10
  have hn10 : n = 10 := by omega
  rw [hd5] at hsN hsum
  rw [hr4] at hsR hRd
  have hNs : ∑ u ∈ N, deg H u = 25 := by omega
  have hN5 : ∀ v ∈ N, deg H v = 5 := by
    have h1 : ∑ u ∈ N, 5 = ∑ u ∈ N, deg H u := by rw [hNs]; simp [hdN, hd5]
    intro v hv
    exact ((Finset.sum_eq_sum_iff_of_le fun u _ => hd5 ▸ hx u (Finset.mem_univ u)).1 h1 v hv).symm
  obtain ⟨w, hw⟩ : R.Nonempty := Finset.card_pos.1 (by omega)
  have hw6 := hRd w hw
  obtain ⟨u, hu, huw⟩ : ∃ u ∈ N, Adj H w u := by
    by_contra hno
    push Not at hno
    have hsub : (univ.filter fun v => Adj H w v) ⊆ R.erase w := by
      intro v hv
      have hv := (Finset.mem_filter.1 hv).2
      have hvx : v ≠ x := by
        rintro rfl; exact (Finset.mem_filter.1 hw).2 hv.symm
      refine Finset.mem_erase.2 ⟨hv.1.symm, Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hvx, Finset.mem_univ _⟩, ?_⟩⟩
      intro hxv
      exact hno v (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxv⟩) hv
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hw] at this
    change deg H w ≤ _ at this
    omega
  -- u is adjacent to w, to x and to the four other members of N
  have hsub : insert w (insert x (N.erase u)) ⊆ univ.filter fun v => Adj H u v := by
    intro v hv
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact huw.symm
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact (Finset.mem_filter.1 hu).2.symm
    · obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hv
      by_contra hna
      have := ho u v h1.symm hna
      rw [hN5 u hu, hN5 v h2] at this
      omega
  have hwN : w ∉ insert x (N.erase u) := by
    intro h
    rcases Finset.mem_insert.1 h with rfl | h
    · exact absurd (Finset.mem_filter.1 hw).1 (Finset.notMem_erase _ _)
    · exact (Finset.mem_filter.1 hw).2 (Finset.mem_filter.1 (Finset.mem_of_mem_erase h)).2
  have hxN : x ∉ N.erase u := fun h => (Finset.mem_filter.1 (Finset.mem_of_mem_erase h)).2.1 rfl
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hwN, Finset.card_insert_of_notMem hxN,
    Finset.card_erase_of_mem hu, hdN, hd5] at this
  change _ ≤ deg H u at this
  rw [hN5 u hu] at this
  omega

/-- Among `n ≥ 6`, the hypothesis of Conjecture 7 is compatible with fewer than `n` hyperedges
exactly when `n ≤ 9`. -/
theorem few_edges_iff (n : ℕ) (hn : 6 ≤ n) :
    (∃ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card ≤ 3) ∧ Ore H (n + 1) ∧ H.card < n) ↔ n ≤ 9 := by
  constructor
  · rintro ⟨H, h3, ho, hc⟩
    by_contra h
    have := card_ge n (by omega) H h3 ho
    omega
  · intro h
    obtain ⟨H, h3, ho, hc, -⟩ := counterexamples n hn h
    exact ⟨H, fun e he => (h3 e he).le, ho, hc⟩

/-- All triples on six vertices. -/
def T6 : Finset (Finset (Fin 6)) := univ.powersetCard 3

/-- Check of the definitions: the hypergraph of all triples on six vertices satisfies the
hypothesis and does have a Hamiltonian Berge cycle, namely 0, 1, ..., 5 with edges {i, i+1, i+2}. -/
theorem sane : (∀ e ∈ T6, e.card = 3) ∧ Ore T6 (6 + 1) ∧ HamBerge T6 := by
  refine ⟨by decide +kernel, by decide +kernel, id, fun i => {i, i + 1, i + 2}, ?_, ?_, ?_⟩
  · exact Function.injective_id
  · decide +kernel
  · decide +kernel

end OAMD.OreBerge
