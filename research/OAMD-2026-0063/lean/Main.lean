import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Triangles in graphs with small cliques and no induced four-cycle

If a finite graph has no induced four-cycle, `n` vertices, `E` edges, `T` triangles and clique
number `ω`, then `T ≤ 9 ω^(3/4) n^(1/4) E`. The comments on the lemmas and theorems below are about such graphs.
-/

namespace OAMD.CliqueTriangles

open Finset

set_option linter.unusedSectionVars false

variable {V : Type*}

/-- every four-cycle on four different vertices has a diagonal -/
def NoInducedC4 (G : SimpleGraph V) : Prop :=
  ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d →
    G.Adj a c ∨ G.Adj b d

/-- the definition says that the four-cycle does not occur as an induced subgraph -/
theorem noInducedC4_iff (G : SimpleGraph V) :
    NoInducedC4 G ↔ IsEmpty (SimpleGraph.cycleGraph 4 ↪g G) := by
  constructor
  · intro h
    refine ⟨fun f => ?_⟩
    have e : ∀ i j : Fin 4, G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph 4).Adj i j :=
      fun i j => f.map_rel_iff
    have n : ∀ i j : Fin 4, i ≠ j → f i ≠ f j := fun i j h h' => h (f.injective h')
    have := h _ _ _ _ ((e 0 1).2 (by decide)) ((e 1 2).2 (by decide)) ((e 2 3).2 (by decide))
      ((e 3 0).2 (by decide)) (n 0 2 (by decide)) (n 1 3 (by decide))
    rw [e, e] at this
    revert this
    decide
  · intro h4 a b c d e1 e2 e3 e4 hac hbd
    by_contra hn
    obtain ⟨n1, n2⟩ := not_or.mp hn
    have hab := e1.ne
    have hbc := e2.ne
    have hcd := e3.ne
    have had := e4.ne.symm
    refine h4.false ⟨⟨![a, b, c, d], ?_⟩, ?_⟩
    · intro i j h
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact absurd h hab
        | exact absurd h hac
        | exact absurd h had
        | exact absurd h hbc
        | exact absurd h hbd
        | exact absurd h hcd
        | exact absurd h.symm hab
        | exact absurd h.symm hac
        | exact absurd h.symm had
        | exact absurd h.symm hbc
        | exact absurd h.symm hbd
        | exact absurd h.symm hcd
    · intro i j
      fin_cases i <;> fin_cases j <;> first
        | exact iff_of_true e1 (by decide)
        | exact iff_of_true e2 (by decide)
        | exact iff_of_true e3 (by decide)
        | exact iff_of_true e4 (by decide)
        | exact iff_of_true e1.symm (by decide)
        | exact iff_of_true e2.symm (by decide)
        | exact iff_of_true e3.symm (by decide)
        | exact iff_of_true e4.symm (by decide)
        | exact iff_of_false n1 (by decide)
        | exact iff_of_false n2 (by decide)
        | exact iff_of_false (fun h => n1 h.symm) (by decide)
        | exact iff_of_false (fun h => n2 h.symm) (by decide)
        | exact iff_of_false (G.irrefl) (by decide)

section

variable [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- the neighbours of `x` in `S` -/
def nb (S : Finset V) (x : V) : Finset V := S.filter (G.Adj x)

/-- `1` if `x` and `y` are adjacent, otherwise `0` -/
def i (x y : V) : ℕ := if G.Adj x y then 1 else 0

/-- the sum of the degrees inside `S`, which is twice the number of edges inside `S` -/
def D (S : Finset V) : ℕ := ∑ x ∈ S, (nb G S x).card

/-- the number of ordered triangles inside `S`, which is six times the number of triangles -/
def Tr (S : Finset V) : ℕ := ∑ x ∈ S, D G (nb G S x)

lemma i_symm (x y : V) : i G x y = i G y x := by simp [i, G.adj_comm]

lemma sum_nb (S : Finset V) (x : V) (f : V → ℕ) :
    ∑ y ∈ nb G S x, f y = ∑ y ∈ S, i G x y * f y := by
  simp [nb, i, sum_filter, ite_mul]

lemma card_nb (S : Finset V) (x : V) : (nb G S x).card = ∑ y ∈ S, i G x y := by
  rw [card_eq_sum_ones, sum_nb]; simp

lemma card_nb_nb (S : Finset V) (x y : V) :
    (nb G (nb G S x) y).card = ∑ v ∈ S, i G x v * i G y v := by
  rw [card_nb, sum_nb]

lemma Tr_eq (S : Finset V) :
    Tr G S = ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, i G x y * i G x z * i G y z := by
  unfold Tr D
  refine sum_congr rfl fun x _ => ?_
  rw [sum_nb]
  refine sum_congr rfl fun y _ => ?_
  rw [card_nb_nb, mul_sum]
  exact sum_congr rfl fun z _ => by ring

variable {G}

/-- Fact (F): common neighbours of two different non-adjacent vertices form a clique -/
lemma codeg (h4 : NoInducedC4 G) {w : ℕ}
    (hw : ∀ K : Finset V, G.IsClique (K : Set V) → K.card ≤ w) (S : Finset V) {x y : V}
    (hxy : x ≠ y) (hn : ¬ G.Adj x y) : (nb G (nb G S x) y).card ≤ w := by
  apply hw
  intro p hp q hq hpq
  simp only [nb, coe_filter, mem_filter, Set.mem_ofPred_eq] at hp hq
  rcases h4 x p y q hp.1.2 hp.2.symm hq.2 hq.1.2.symm hxy hpq with h | h
  · exact absurd h hn
  · exact h

/-- a set of `m` vertices contains an independent set of size `a` with `m ≤ a² ω` -/
lemma exists_indep (h4 : NoInducedC4 G) {w : ℕ}
    (hw : ∀ K : Finset V, G.IsClique (K : Set V) → K.card ≤ w) (S : Finset V) :
    ∃ I ⊆ S, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧ S.card ≤ I.card * I.card * w := by
  classical
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image
    (S.powerset.filter (fun I => ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)) Finset.card ⟨∅, by simp⟩
  simp only [mem_filter, mem_powerset] at hI hmax
  refine ⟨I, hI.1, hI.2, ?_⟩
  let K : V × V → Finset V := fun p =>
    if p.1 = p.2 then
      S.filter (fun v => v = p.1 ∨ (G.Adj p.1 v ∧ ∀ y ∈ I, G.Adj y v → y = p.1))
    else nb G (nb G S p.1) p.2
  have cov : S ⊆ (I ×ˢ I).biUnion K := by
    intro v hv
    by_cases hvI : v ∈ I
    · exact mem_biUnion.2 ⟨(v, v), by simp [hvI], by simp [K, hv]⟩
    · have hex : ∃ x ∈ I, G.Adj x v := by
        by_contra hcon
        push Not at hcon
        have hins : ∀ x ∈ insert v I, ∀ y ∈ insert v I, ¬ G.Adj x y := by
          intro x hx y hy
          rcases mem_insert.1 hx with hx | hx <;> rcases mem_insert.1 hy with hy | hy
          · rw [hx, hy]; exact G.irrefl
          · rw [hx]; exact fun h => hcon y hy h.symm
          · rw [hy]; exact hcon x hx
          · exact hI.2 x hx y hy
        have := hmax (insert v I) ⟨insert_subset hv hI.1, hins⟩
        rw [card_insert_of_notMem hvI] at this
        omega
      obtain ⟨x, hx, hxv⟩ := hex
      by_cases hu : ∀ y ∈ I, G.Adj y v → y = x
      · refine mem_biUnion.2 ⟨(x, x), by simp [hx], ?_⟩
        simp only [K, ite_true, mem_filter]
        exact ⟨hv, Or.inr ⟨hxv, hu⟩⟩
      · push Not at hu
        obtain ⟨y, hy, hyv, hyx⟩ := hu
        refine mem_biUnion.2 ⟨(x, y), by simp [hx, hy], ?_⟩
        simp only [K, Ne.symm hyx, ite_false, nb, mem_filter]
        exact ⟨⟨hv, hxv⟩, hyv⟩
  have small : ∀ p ∈ I ×ˢ I, (K p).card ≤ w := by
    rintro ⟨x, y⟩ hp
    have hx : x ∈ I := (mem_product.1 hp).1
    by_cases hxy : x = y
    · subst hxy
      simp only [K, ite_true]
      apply hw
      intro a ha b hb hab
      simp only [coe_filter, Set.mem_ofPred_eq] at ha hb
      obtain ⟨haS, ha⟩ := ha
      obtain ⟨hbS, hb⟩ := hb
      rcases ha with ha | ⟨ha1, ha2⟩ <;> rcases hb with hb | ⟨hb1, hb2⟩
      · exact absurd (ha.trans hb.symm) hab
      · rw [ha]; exact hb1
      · rw [hb]; exact ha1.symm
      · by_contra hnab
        have haI : a ∉ I := fun h => hI.2 x hx a h ha1
        have hbI : b ∉ I := fun h => hI.2 x hx b h hb1
        have na : ∀ z ∈ I.erase x, ¬ G.Adj z a := fun z hz h =>
          (mem_erase.1 hz).1 (ha2 z (mem_erase.1 hz).2 h)
        have nb' : ∀ z ∈ I.erase x, ¬ G.Adj z b := fun z hz h =>
          (mem_erase.1 hz).1 (hb2 z (mem_erase.1 hz).2 h)
        have hins : ∀ p ∈ insert a (insert b (I.erase x)),
            ∀ q ∈ insert a (insert b (I.erase x)), ¬ G.Adj p q := by
          intro p hp q hq
          simp only [mem_insert] at hp hq
          rcases hp with hp | hp | hp <;> rcases hq with hq | hq | hq
          · rw [hp, hq]; exact G.irrefl
          · rw [hp, hq]; exact hnab
          · rw [hp]; exact fun h => na q hq h.symm
          · rw [hp, hq]; exact fun h => hnab h.symm
          · rw [hp, hq]; exact G.irrefl
          · rw [hp]; exact fun h => nb' q hq h.symm
          · rw [hq]; exact na p hp
          · rw [hq]; exact nb' p hp
          · exact hI.2 p (mem_erase.1 hp).2 q (mem_erase.1 hq).2
        have hsub : insert a (insert b (I.erase x)) ⊆ S :=
          insert_subset haS (insert_subset hbS ((erase_subset _ _).trans hI.1))
        have := hmax _ ⟨hsub, hins⟩
        rw [card_insert_of_notMem, card_insert_of_notMem, card_erase_of_mem hx] at this
        · have := card_pos.2 ⟨x, hx⟩
          omega
        · exact fun h => hbI (mem_erase.1 h).2
        · intro h
          rcases mem_insert.1 h with h | h
          · exact hab h
          · exact haI (mem_erase.1 h).2
    · simp only [K, hxy, ite_false]
      exact codeg h4 hw S hxy (hI.2 x hx y (mem_product.1 hp).2)
  calc S.card ≤ ((I ×ˢ I).biUnion K).card := card_le_card cov
    _ ≤ ∑ p ∈ I ×ˢ I, (K p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ I ×ˢ I, w := sum_le_sum small
    _ = I.card * I.card * w := by simp [card_product]

/-- the degrees of an independent set `J` add up to little -/
lemma sum_bound (h4 : NoInducedC4 G) {w : ℕ}
    (hw : ∀ K : Finset V, G.IsClique (K : Set V) → K.card ≤ w) (S J : Finset V)
    (hJ : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) :
    2 * ∑ x ∈ J, (nb G S x).card + J.card * w ≤ 2 * S.card + J.card * J.card * w := by
  have h1 : ∑ x ∈ J, (nb G S x).card = ∑ v ∈ S, ∑ x ∈ J, i G x v := by
    simp only [card_nb]; exact sum_comm
  have h2 : ∑ v ∈ S, (∑ x ∈ J, i G x v) * (∑ y ∈ J, i G y v)
      = ∑ x ∈ J, ∑ y ∈ J, (nb G (nb G S x) y).card := by
    simp only [card_nb_nb, sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_comm
  have h3 : ∑ x ∈ J, ∑ y ∈ J, (nb G (nb G S x) y).card + J.card * w
      ≤ ∑ x ∈ J, (nb G S x).card + J.card * J.card * w := by
    have : ∀ x ∈ J, ∑ y ∈ J, (nb G (nb G S x) y).card + w ≤ (nb G S x).card + J.card * w := by
      intro x hx
      calc ∑ y ∈ J, (nb G (nb G S x) y).card + w
          = ∑ y ∈ J, ((nb G (nb G S x) y).card + if x = y then w else 0) := by
            rw [sum_add_distrib, sum_ite_eq, ite_eq_left hx]
        _ ≤ ∑ y ∈ J, ((if x = y then (nb G S x).card else 0) + w) := by
            refine sum_le_sum fun y hy => ?_
            by_cases hxy : x = y
            · subst hxy
              simp only [ite_true]
              have : (nb G (nb G S x) x).card ≤ (nb G S x).card := card_le_card (filter_subset _ _)
              omega
            · simp only [hxy, ite_false]
              have := codeg h4 hw S hxy (hJ x hx y hy)
              omega
        _ = (nb G S x).card + J.card * w := by
            rw [sum_add_distrib, sum_ite_eq, ite_eq_left hx]; simp
    have := sum_le_sum this
    simpa [sum_add_distrib, mul_assoc] using this
  have h4' : ∑ v ∈ S, 3 * (∑ x ∈ J, i G x v)
      ≤ ∑ v ∈ S, (2 + (∑ x ∈ J, i G x v) * (∑ y ∈ J, i G y v)) := by
    refine sum_le_sum fun v _ => ?_
    generalize (∑ x ∈ J, i G x v) = r
    rcases r with _ | _ | r
    · simp
    · simp
    · nlinarith
  rw [← mul_sum, sum_add_distrib, h2, ← h1] at h4'
  simp only [sum_const, smul_eq_mul] at h4'
  omega

lemma D_eq (S : Finset V) : D G S = ∑ x ∈ S, ∑ y ∈ S, i G x y := by simp only [D, card_nb]

lemma D_erase {S : Finset V} {v : V} (hv : v ∈ S) :
    D G S = D G (S.erase v) + 2 * (nb G S v).card := by
  have hvv : i G v v = 0 := by simp [i]
  have e : ∀ f : V → ℕ, ∑ x ∈ S, f x = f v + ∑ x ∈ S.erase v, f x := fun f =>
    (add_sum_erase S f hv).symm
  have a1 : ∑ x ∈ S, ∑ y ∈ S, i G x y
      = ∑ y ∈ S, i G v y + ∑ x ∈ S.erase v, ∑ y ∈ S, i G x y := e _
  have a2 : ∑ x ∈ S.erase v, ∑ y ∈ S, i G x y
      = ∑ x ∈ S.erase v, i G x v + ∑ x ∈ S.erase v, ∑ y ∈ S.erase v, i G x y := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => e _
  have a3 : ∑ y ∈ S, i G v y = 0 + ∑ y ∈ S.erase v, i G v y := by rw [e, hvv]
  have a4 : ∑ x ∈ S.erase v, i G x v = ∑ x ∈ S.erase v, i G v x :=
    sum_congr rfl fun x _ => i_symm G x v
  rw [D_eq, D_eq, card_nb]
  omega

/-- Lemma 1: a set of `m` vertices spans at most `(3/2) √ω m^(3/2)` edges -/
lemma edges_le (h4 : NoInducedC4 G) {w : ℕ}
    (hw : ∀ K : Finset V, G.IsClique (K : Set V) → K.card ≤ w) (S : Finset V) :
    (D G S : ℝ) ≤ 3 * √(w : ℝ) * (S.card * √(S.card : ℝ)) := by
  induction S using Finset.strongInduction with
  | H S ih =>
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [D]
  have hw1 : 1 ≤ w := by
    obtain ⟨v, _⟩ := hne
    simpa using hw {v} (by simp)
  obtain ⟨p, hp⟩ : ∃ p, p = √(S.card : ℝ) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = √(w : ℝ) := ⟨_, rfl⟩
  rw [← hp, ← hq]
  have hpp : p * p = S.card := by rw [hp]; exact Real.mul_self_sqrt (by positivity)
  have hqq : q * q = w := by rw [hq]; exact Real.mul_self_sqrt (by positivity)
  have hq1 : 1 ≤ q := by rw [hq]; exact Real.one_le_sqrt.2 (by exact_mod_cast hw1)
  have hp0 : 0 ≤ p := by rw [hp]; exact Real.sqrt_nonneg _
  have hqpos : 0 < q := by linarith
  by_cases hA : ∃ v ∈ S, ((nb G S v).card : ℝ) ≤ 3 / 2 * q * p
  · obtain ⟨v, hv, hvd⟩ := hA
    have h1 := ih (S.erase v) (erase_ssubset hv)
    rw [← hq] at h1
    have h2 : ((S.erase v).card : ℝ) = S.card - 1 := by
      rw [card_erase_of_mem hv, Nat.cast_sub (card_pos.2 hne)]; simp
    have h3 : √((S.erase v).card : ℝ) ≤ p := by
      rw [hp]; exact Real.sqrt_le_sqrt (by rw [h2]; linarith)
    have h5 : (D G S : ℝ) = D G (S.erase v) + 2 * (nb G S v).card := by exact_mod_cast D_erase hv
    have h6 : ((S.erase v).card : ℝ) * √((S.erase v).card : ℝ) ≤ (S.card - 1) * p := by
      rw [← h2]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have h7 : 3 * q * (((S.erase v).card : ℝ) * √((S.erase v).card : ℝ))
        ≤ 3 * q * ((S.card - 1) * p) := mul_le_mul_of_nonneg_left h6 (by positivity)
    calc (D G S : ℝ) ≤ 3 * q * ((S.card - 1) * p) + 2 * (3 / 2 * q * p) := by linarith
      _ = 3 * q * (S.card * p) := by ring
  · exfalso
    push Not at hA
    obtain ⟨v, hv⟩ := hne
    have hlt : 3 / 2 * q < p := by
      have h1 := hA v hv
      have h2 : ((nb G S v).card : ℝ) ≤ S.card := by
        exact_mod_cast card_le_card (filter_subset _ _)
      rw [← hpp] at h2
      exact lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2) hp0
    obtain ⟨I, hIS, hI, hIc⟩ := exists_indep h4 hw S
    obtain ⟨s, hsd⟩ : ∃ s, s = p / q := ⟨_, rfl⟩
    have hs : p = s * q := by rw [hsd]; field_simp
    have hs1 : 3 / 2 < s := by rw [hsd, lt_div_iff₀ hqpos]; exact hlt
    have haI : s ≤ I.card := by
      have h1 : (S.card : ℝ) ≤ I.card * I.card * w := by exact_mod_cast hIc
      rw [← hpp, ← hqq] at h1
      rw [hsd, div_le_iff₀ hqpos]
      exact abs_le_of_sq_le_sq' (by nlinarith) (by positivity) |>.2
    obtain ⟨J, hJI, hJc⟩ := exists_subset_card_eq (Nat.ceil_le.2 haI)
    have hk1 : s ≤ ⌈s⌉₊ := Nat.le_ceil s
    have hk2 : (⌈s⌉₊ : ℝ) < s + 1 := Nat.ceil_lt_add_one (by linarith)
    have hb := sum_bound h4 hw S J (fun x hx y hy => hI x (hJI hx) y (hJI hy))
    have hb' : 2 * ∑ x ∈ J, ((nb G S x).card : ℝ) + J.card * w
        ≤ 2 * S.card + J.card * J.card * w := by exact_mod_cast hb
    have hl : (J.card : ℝ) * (3 / 2 * q * p) ≤ ∑ x ∈ J, ((nb G S x).card : ℝ) := by
      rw [← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun x hx => (hA x (hIS (hJI hx))).le
    rw [hJc, ← hpp, ← hqq] at hb'
    rw [hJc] at hl
    generalize (⌈s⌉₊ : ℝ) = k at *
    rw [hs] at hb' hl
    have h8 : (3 * k * s + k) * (q * q) ≤ (2 * s * s + k * k) * (q * q) := by linarith
    have h9 := le_of_mul_le_mul_right h8 (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.2 hk1) (by linarith : (0 : ℝ) ≤ 2 * s - k)]

/-- Lemma 2: counting pairs of neighbours -/
lemma sum_sq_le (h4 : NoInducedC4 G) {w : ℕ}
    (hw : ∀ K : Finset V, G.IsClique (K : Set V) → K.card ≤ w) (S : Finset V) :
    ∑ x ∈ S, (nb G S x).card * (nb G S x).card ≤ D G S + Tr G S + w * (S.card * S.card) := by
  have h1 : ∑ x ∈ S, (nb G S x).card * (nb G S x).card
      = ∑ y ∈ S, ∑ z ∈ S, (nb G (nb G S y) z).card := by
    simp only [card_nb_nb]
    simp only [card_nb, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => by rw [i_symm G x y, i_symm G x z]
  have h2 : ∀ y ∈ S, ∀ z ∈ S, (nb G (nb G S y) z).card
      ≤ (if y = z then (nb G S y).card else 0) + i G y z * (nb G (nb G S y) z).card + w := by
    intro y _ z _
    by_cases hyz : y = z
    · subst hyz
      have : (nb G (nb G S y) y).card ≤ (nb G S y).card := card_le_card (filter_subset _ _)
      simp only [ite_true]; omega
    · by_cases ha : G.Adj y z
      · simp only [i, ha, ite_true, one_mul]; omega
      · have := codeg h4 hw S hyz ha
        omega
  have h3 : Tr G S = ∑ y ∈ S, ∑ z ∈ S, i G y z * (nb G (nb G S y) z).card := by
    simp only [Tr, D, sum_nb]
  rw [h1, h3]
  refine (sum_le_sum fun y hy => sum_le_sum fun z hz => h2 y hy z hz).trans (le_of_eq ?_)
  simp only [sum_add_distrib, sum_ite_eq, sum_const, smul_eq_mul]
  rw [sum_congr rfl fun y hy => ite_eq_left hy, D]
  ring

lemma D_le (S : Finset V) : D G S ≤ S.card * S.card := by
  unfold D
  rw [← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun x _ => card_le_card (filter_subset _ _)

lemma Tr_le (S : Finset V) : Tr G S ≤ S.card * (S.card * S.card) := by
  unfold Tr
  rw [← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun x _ => (D_le _).trans ?_
  have : (nb G S x).card ≤ S.card := card_le_card (filter_subset _ _)
  exact Nat.mul_le_mul this this

/-- Lemma 3: a set of `m` vertices spans at most `6 ω^(5/4) m^(7/4)` triangles.
Here `u = ω^(1/4)` and `c = m^(1/4)`. -/
lemma tri_le (h4 : NoInducedC4 G) {w : ℕ}
    (hw : ∀ K : Finset V, G.IsClique (K : Set V) → K.card ≤ w) (S : Finset V) {u c : ℝ}
    (hu : 1 ≤ u) (hc : 0 ≤ c) (huw : u ^ 4 = w) (hcm : c ^ 4 = S.card) :
    (Tr G S : ℝ) ≤ 36 * (u ^ 5 * c ^ 7) := by
  have hu0 : 0 ≤ u := by linarith
  rcases le_total c u with hcu | hcu
  · have h1 : (Tr G S : ℝ) ≤ S.card * (S.card * S.card) := by exact_mod_cast Tr_le S
    have h2 : c ^ 5 ≤ u ^ 5 := pow_le_pow_left₀ hc hcu 5
    have h3 : c ^ 5 * c ^ 7 ≤ u ^ 5 * c ^ 7 := mul_le_mul_of_nonneg_right h2 (by positivity)
    have h4 : 0 ≤ u ^ 5 * c ^ 7 := by positivity
    rw [← hcm] at h1
    calc (Tr G S : ℝ) ≤ c ^ 4 * (c ^ 4 * c ^ 4) := h1
      _ = c ^ 5 * c ^ 7 := by ring
      _ ≤ _ := by linarith
  have hsw : √(w : ℝ) = u ^ 2 := by
    rw [← huw, show u ^ 4 = (u ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hsm : √(S.card : ℝ) = c ^ 2 := by
    rw [← hcm, show c ^ 4 = (c ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ x ∈ S, √((nb G S x).card : ℝ) * ((nb G S x).card : ℝ) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have a1 : (Tr G S : ℝ) ≤ 3 * u ^ 2 * X := by
    rw [hX, mul_sum, Tr, Nat.cast_sum]
    refine sum_le_sum fun x _ => ?_
    have := edges_le h4 hw (nb G S x)
    rw [hsw] at this
    linarith
  have a2 : X ^ 2 ≤ D G S * (D G S + Tr G S + u ^ 4 * (c ^ 4 * c ^ 4)) := by
    have h1 := sum_mul_sq_le_sq_mul_sq S (fun x => √((nb G S x).card : ℝ))
      (fun x => ((nb G S x).card : ℝ))
    rw [← hX] at h1
    have h2 : ∑ x ∈ S, √((nb G S x).card : ℝ) ^ 2 = D G S := by
      rw [D, Nat.cast_sum]
      exact sum_congr rfl fun x _ => Real.sq_sqrt (by positivity)
    have h3 : ∑ x ∈ S, ((nb G S x).card : ℝ) ^ 2 ≤ D G S + Tr G S + u ^ 4 * (c ^ 4 * c ^ 4) := by
      rw [huw, hcm]
      have := sum_sq_le h4 hw S
      simp only [← pow_two] at this
      rw [← pow_two]
      exact_mod_cast this
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have a3 : (D G S : ℝ) ≤ 3 * u ^ 2 * c ^ 6 := by
    have := edges_le h4 hw S
    rw [hsw, hsm, ← hcm] at this
    linarith [this]
  have hT0 : (0 : ℝ) ≤ Tr G S := by positivity
  have hD0 : (0 : ℝ) ≤ D G S := by positivity
  generalize (Tr G S : ℝ) = T at *
  generalize (D G S : ℝ) = d at *
  have hc1 : 1 ≤ c := hu.trans hcu
  have b1 : T ^ 2 ≤ 9 * u ^ 4 * (d * (d + T + u ^ 4 * (c ^ 4 * c ^ 4))) := by
    calc T ^ 2 ≤ (3 * u ^ 2 * X) ^ 2 := pow_le_pow_left₀ hT0 a1 2
      _ = 9 * u ^ 4 * X ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left a2 (by positivity)
  have b2 : d * (d + T + u ^ 4 * (c ^ 4 * c ^ 4))
      ≤ (3 * u ^ 2 * c ^ 6) * (3 * u ^ 2 * c ^ 6 + T + u ^ 4 * (c ^ 4 * c ^ 4)) :=
    mul_le_mul a3 (by linarith) (by positivity) (by positivity)
  obtain ⟨M, hM⟩ : ∃ M, M = u ^ 5 * c ^ 7 := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  have e1 : u ^ 8 * c ^ 12 ≤ M ^ 2 := by
    have : 1 ≤ u ^ 2 * c ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu) (one_le_pow₀ hc1)
    calc u ^ 8 * c ^ 12 = u ^ 8 * c ^ 12 * 1 := by ring
      _ ≤ u ^ 8 * c ^ 12 * (u ^ 2 * c ^ 2) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = M ^ 2 := by rw [hM]; ring
  have e2 : u ^ 6 * c ^ 6 ≤ M := by
    calc u ^ 6 * c ^ 6 = u ^ 5 * c ^ 6 * u := by ring
      _ ≤ u ^ 5 * c ^ 6 * c := mul_le_mul_of_nonneg_left hcu (by positivity)
      _ = M := by rw [hM]; ring
  have e3 : u ^ 6 * c ^ 6 * T ≤ M * T := mul_le_mul_of_nonneg_right e2 hT0
  have b3 : T ^ 2 ≤ 108 * M ^ 2 + 27 * M * T := by
    calc T ^ 2 ≤ 9 * u ^ 4 *
          ((3 * u ^ 2 * c ^ 6) * (3 * u ^ 2 * c ^ 6 + T + u ^ 4 * (c ^ 4 * c ^ 4))) :=
          b1.trans (mul_le_mul_of_nonneg_left b2 (by positivity))
      _ = 81 * (u ^ 8 * c ^ 12) + 27 * (u ^ 6 * c ^ 6 * T) + 27 * (u ^ 5 * c ^ 7) ^ 2 := by ring
      _ ≤ _ := by rw [← hM]; linarith
  rw [← hM]
  by_contra hcon
  push Not at hcon
  nlinarith [mul_pos hM0 hM0, mul_lt_mul_of_pos_left hcon hM0,
    mul_lt_mul_of_pos_right hcon (lt_trans (by positivity : 0 < 36 * M) hcon)]

/-! ### Step 4 and the final statements -/

section
variable [Fintype V]

lemma split (H : Finset V) :
    Tr G univ ≤ 3 * ∑ x ∈ Hᶜ, D G (nb G univ x) + Tr G H := by
  obtain ⟨f, hf⟩ : ∃ f : V → V → V → ℕ, f = fun x y z => i G x y * i G x z * i G y z := ⟨_, rfl⟩
  have s1 : ∀ x y z, f x y z = f y x z := fun x y z => by
    rw [hf]; simp only; rw [i_symm G x y]; ring
  have s2 : ∀ x y z, f x y z = f z x y := fun x y z => by
    rw [hf]; simp only; rw [i_symm G z x, i_symm G z y]; ring
  have hB : ∑ x ∈ Hᶜ, D G (nb G univ x) = ∑ x ∈ Hᶜ, ∑ y, ∑ z, f x y z := by
    refine sum_congr rfl fun x _ => ?_
    rw [D, sum_nb]
    refine sum_congr rfl fun y _ => ?_
    rw [card_nb_nb, mul_sum, hf]
    exact sum_congr rfl fun z _ => by ring
  have hT : Tr G univ = ∑ x, ∑ y, ∑ z, f x y z := by rw [Tr_eq, hf]
  have hH : Tr G H = ∑ x ∈ H, ∑ y ∈ H, ∑ z ∈ H, f x y z := by rw [Tr_eq, hf]
  rw [hB, hT, hH, ← sum_add_sum_compl H]
  have c1 : ∑ x ∈ H, ∑ y, ∑ z, f x y z
      = ∑ x ∈ H, ∑ y ∈ H, ∑ z, f x y z + ∑ x ∈ H, ∑ y ∈ Hᶜ, ∑ z, f x y z := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => (sum_add_sum_compl H _).symm
  have c2 : ∑ x ∈ H, ∑ y ∈ H, ∑ z, f x y z
      = ∑ x ∈ H, ∑ y ∈ H, ∑ z ∈ H, f x y z + ∑ x ∈ H, ∑ y ∈ H, ∑ z ∈ Hᶜ, f x y z := by
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => (sum_add_sum_compl H _).symm
  have c3 : ∑ x ∈ H, ∑ y ∈ Hᶜ, ∑ z, f x y z ≤ ∑ x ∈ Hᶜ, ∑ y, ∑ z, f x y z := by
    rw [sum_comm]
    refine sum_le_sum fun y _ => ?_
    simp only [s1 _ y]
    exact sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have c4 : ∑ x ∈ H, ∑ y ∈ H, ∑ z ∈ Hᶜ, f x y z ≤ ∑ x ∈ Hᶜ, ∑ y, ∑ z, f x y z := by
    calc ∑ x ∈ H, ∑ y ∈ H, ∑ z ∈ Hᶜ, f x y z
        ≤ ∑ x, ∑ y, ∑ z ∈ Hᶜ, f x y z :=
          (sum_le_sum fun x _ => sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans
            (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
      _ = ∑ x, ∑ z ∈ Hᶜ, ∑ y, f x y z := sum_congr rfl fun x _ => sum_comm
      _ = ∑ z ∈ Hᶜ, ∑ x, ∑ y, f x y z := sum_comm
      _ = ∑ z ∈ Hᶜ, ∑ x, ∑ y, f z x y :=
          sum_congr rfl fun z _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => s2 x y z
  omega

/-- Theorem 1 in terms of `Tr` and `D`; here `u = ω^(1/4)` and `b = n^(1/4)` -/
lemma main_aux (h4 : NoInducedC4 G) {w : ℕ}
    (hw : ∀ K : Finset V, G.IsClique (K : Set V) → K.card ≤ w) {u b : ℝ}
    (hu : 1 ≤ u) (hb : 0 < b) (huw : u ^ 4 = w) (hbn : b ^ 4 = Fintype.card V) :
    (Tr G univ : ℝ) ≤ 27 * (u ^ 3 * b) * D G univ := by
  classical
  have hu0 : 0 < u := by linarith
  have hsw : √(w : ℝ) = u ^ 2 := by
    rw [← huw, show u ^ 4 = (u ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  obtain ⟨d, hd⟩ : ∃ d : V → ℝ, d = fun x => ((nb G univ x).card : ℝ) := ⟨_, rfl⟩
  have hd0 : ∀ x, 0 ≤ d x := fun x => by rw [hd]; positivity
  have hDd : (D G univ : ℝ) = ∑ x, d x := by rw [D, Nat.cast_sum, hd]
  obtain ⟨H, hH⟩ : ∃ H : Finset V, H = univ.filter (fun x => 4 * (u ^ 2 * b ^ 2) < d x) := ⟨_, rfl⟩
  have low : (∑ x ∈ Hᶜ, D G (nb G univ x) : ℝ) ≤ 6 * (u ^ 3 * b) * D G univ := by
    rw [hDd, mul_sum]
    refine (sum_le_sum fun x hx => ?_).trans
      (sum_le_univ_sum_of_nonneg fun x => mul_nonneg (by positivity) (hd0 x))
    have hx' : d x ≤ 4 * (u ^ 2 * b ^ 2) := by
      by_contra hcon
      exact (mem_compl.1 hx) (by rw [hH]; simp only [mem_filter, mem_univ, true_and]; linarith)
    have h1 := edges_le h4 hw (nb G univ x)
    have h2 : √(d x) ≤ 2 * (u * b) := by
      rw [Real.sqrt_le_left (by positivity)]
      linarith [show (2 * (u * b)) ^ 2 = 4 * (u ^ 2 * b ^ 2) by ring]
    have h3 : ((nb G univ x).card : ℝ) = d x := by rw [hd]
    rw [hsw, h3] at h1
    calc (D G (nb G univ x) : ℝ) ≤ 3 * u ^ 2 * (d x * √(d x)) := h1
      _ ≤ 3 * u ^ 2 * (d x * (2 * (u * b))) := by
          have := mul_le_mul_of_nonneg_left h2 (hd0 x)
          exact mul_le_mul_of_nonneg_left this (by positivity)
      _ = 6 * (u ^ 3 * b) * d x := by ring
  obtain ⟨c, hc0, hcm⟩ : ∃ c : ℝ, 0 ≤ c ∧ c ^ 4 = H.card := by
    refine ⟨√√(H.card : ℝ), Real.sqrt_nonneg _, ?_⟩
    rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
  have hcb : c ≤ b := by
    have h1 : c ^ 4 ≤ b ^ 4 := by rw [hcm, hbn]; exact_mod_cast card_le_univ H
    exact le_of_pow_le_pow_left₀ (by norm_num) hb.le h1
  have hHD : 4 * (u ^ 2 * b ^ 2) * c ^ 4 ≤ D G univ := by
    rw [hDd, hcm]
    calc 4 * (u ^ 2 * b ^ 2) * (H.card : ℝ) = ∑ _x ∈ H, 4 * (u ^ 2 * b ^ 2) := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ x ∈ H, d x := sum_le_sum fun x hx => by
          rw [hH] at hx; exact (mem_filter.1 hx).2.le
      _ ≤ ∑ x, d x := sum_le_univ_sum_of_nonneg hd0
  have high : (Tr G H : ℝ) ≤ 9 * (u ^ 3 * b) * D G univ := by
    have h1 := tri_le h4 hw H hu hc0 huw hcm
    have h2 : c ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ hc0 hcb 3
    calc (Tr G H : ℝ) ≤ 36 * (u ^ 5 * c ^ 7) := h1
      _ = 36 * (u ^ 5 * c ^ 4) * c ^ 3 := by ring
      _ ≤ 36 * (u ^ 5 * c ^ 4) * b ^ 3 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 9 * (u ^ 3 * b) * (4 * (u ^ 2 * b ^ 2) * c ^ 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hHD (by positivity)
  have hs : (Tr G univ : ℝ) ≤ 3 * ∑ x ∈ Hᶜ, (D G (nb G univ x) : ℝ) + Tr G H := by
    exact_mod_cast split (G := G) H
  linarith

/-- `D` is twice the number of edges -/
lemma D_univ : D G univ = 2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges, D]
  refine sum_congr rfl fun x _ => ?_
  rw [← G.card_neighborFinset_eq_degree]
  congr 1
  ext y; simp [nb]

/-- every triangle is counted at least six times in `Tr` -/
lemma six_le_Tr : 6 * (G.cliqueFinset 3).card ≤ Tr G univ := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : Finset (V × V × V),
      P = univ.filter (fun t => G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2) := ⟨_, rfl⟩
  have hTP : Tr G univ = P.card := by
    rw [Tr_eq, hP, card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    by_cases h1 : G.Adj x y <;> by_cases h2 : G.Adj x z <;> by_cases h3 : G.Adj y z <;>
      simp [i, h1, h2, h3]
  rw [hTP]
  have hmap : ∀ t ∈ P, ({t.1, t.2.1, t.2.2} : Finset V) ∈ G.cliqueFinset 3 := by
    intro t ht
    rw [hP, mem_filter] at ht
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff]
    exact ⟨_, _, _, ht.2.1, ht.2.2.1, ht.2.2.2, rfl⟩
  rw [card_eq_sum_card_fiberwise hmap, mul_comm, ← smul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun s hs => ?_
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hs
  have n1 := hab.ne
  have n2 := hac.ne
  have n3 := hbc.ne
  have hsix : ({(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)} :
      Finset (V × V × V)).card = 6 := by
    simp [card_insert_of_notMem, n1, n2, n3, n1.symm, n2.symm, n3.symm]
  rw [← hsix]
  refine card_le_card fun t ht => ?_
  simp only [mem_insert, mem_singleton] at ht
  rw [mem_filter, hP, mem_filter]
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨mem_univ _, hab, hac, hbc⟩, rfl⟩
  · exact ⟨⟨mem_univ _, hac, hab, hbc.symm⟩, by ext; simp; tauto⟩
  · exact ⟨⟨mem_univ _, hab.symm, hbc, hac⟩, by ext; simp; tauto⟩
  · exact ⟨⟨mem_univ _, hbc, hab.symm, hac.symm⟩, by ext; simp; tauto⟩
  · exact ⟨⟨mem_univ _, hac.symm, hbc.symm, hab⟩, by ext; simp; tauto⟩
  · exact ⟨⟨mem_univ _, hbc.symm, hac.symm, hab.symm⟩, by ext; simp; tauto⟩

end

end

/-! ### The statements of the paper -/

/-- **Theorem 1.** A graph without induced four-cycles has at most `9 ω^(3/4) n^(1/4) E` triangles. -/
theorem triangles_le [Fintype V] (G : SimpleGraph V) (h4 : NoInducedC4 G) :
    ((G.cliqueSet 3).ncard : ℝ)
      ≤ 9 * (G.cliqueNum : ℝ) ^ (3 / 4 : ℝ) * (Fintype.card V : ℝ) ^ (1 / 4 : ℝ)
        * (G.edgeSet.ncard : ℝ) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · have h0 : G.cliqueSet 3 = ∅ := by
      ext s
      refine ⟨fun h => ?_, fun h => h.elim⟩
      have h1 := h.card_eq
      rw [Finset.eq_empty_of_isEmpty s] at h1
      simp at h1
    rw [h0, Set.ncard_empty, Nat.cast_zero]
    positivity
  have hE : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hT : (G.cliqueSet 3).ncard = (G.cliqueFinset 3).card := by
    rw [← SimpleGraph.coe_cliqueFinset, Set.ncard_coe_finset]
  rw [hE, hT]
  have hw : ∀ K : Finset V, G.IsClique (K : Set V) → K.card ≤ G.cliqueNum := fun K hK =>
    hK.card_le_cliqueNum
  have hw1 : 1 ≤ G.cliqueNum := Nat.one_le_iff_ne_zero.2 G.cliqueNum_ne_zero_of_finite
  have hn1 : 0 < Fintype.card V := Fintype.card_pos
  have hw0 : (0 : ℝ) ≤ G.cliqueNum := by positivity
  have hn0 : (0 : ℝ) ≤ Fintype.card V := by positivity
  have key := main_aux h4 hw (u := (G.cliqueNum : ℝ) ^ (1 / 4 : ℝ))
    (b := (Fintype.card V : ℝ) ^ (1 / 4 : ℝ))
    (Real.one_le_rpow (by exact_mod_cast hw1) (by norm_num))
    (Real.rpow_pos_of_pos (by exact_mod_cast hn1) _)
    (by rw [← Real.rpow_natCast, ← Real.rpow_mul hw0]; norm_num)
    (by rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num)
  have e1 : ((G.cliqueNum : ℝ) ^ (1 / 4 : ℝ)) ^ 3 = (G.cliqueNum : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hw0]; norm_num
  rw [e1] at key
  have h6 : (6 : ℝ) * (G.cliqueFinset 3).card ≤ Tr G univ := by exact_mod_cast six_le_Tr (G := G)
  have h2 : (D G univ : ℝ) = 2 * G.edgeFinset.card := by exact_mod_cast D_univ (G := G)
  rw [h2] at key
  linarith

/-- Theorem 1 without roots, in whole numbers: `T⁴ ≤ 6561 ω³ n E⁴`. -/
theorem triangles_pow_le [Fintype V] (G : SimpleGraph V) (h4 : NoInducedC4 G) :
    (G.cliqueSet 3).ncard ^ 4
      ≤ 6561 * G.cliqueNum ^ 3 * Fintype.card V * G.edgeSet.ncard ^ 4 := by
  have h := pow_le_pow_left₀ (by positivity) (triangles_le G h4) 4
  have hw0 : (0 : ℝ) ≤ G.cliqueNum := by positivity
  have hn0 : (0 : ℝ) ≤ Fintype.card V := by positivity
  have e1 : ((G.cliqueNum : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (G.cliqueNum : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hw0, ← Real.rpow_natCast]; norm_num
  have e2 : ((Fintype.card V : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = Fintype.card V := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
  rw [mul_pow, mul_pow, mul_pow, e1, e2] at h
  norm_num at h
  exact_mod_cast h

/-- edge density -/
noncomputable def eps [Fintype V] (G : SimpleGraph V) : ℝ :=
  (G.edgeSet.ncard : ℝ) / ((Fintype.card V).choose 2 : ℝ)

/-- triangle density -/
noncomputable def tau [Fintype V] (G : SimpleGraph V) : ℝ :=
  ((G.cliqueSet 3).ncard : ℝ) / ((Fintype.card V).choose 3 : ℝ)

/-- clique-number density -/
noncomputable def kap [Fintype V] (G : SimpleGraph V) : ℝ :=
  (G.cliqueNum : ℝ) / (Fintype.card V : ℝ)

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

/-- **Theorem 1 for densities.** Here `n ≥ 3`. -/
theorem density_le [Fintype V] (G : SimpleGraph V) (h4 : NoInducedC4 G)
    (hn : 3 ≤ Fintype.card V) :
    tau G ≤ 27 * kap G ^ (3 / 4 : ℝ) * eps G
      * ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 2)) := by
  have h := triangles_le G h4
  have hn3 : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  rw [tau, eps, kap, choose_three _ hn, Nat.cast_choose_two,
    Real.div_rpow (by positivity) (by positivity)]
  generalize (G.cliqueNum : ℝ) ^ (3 / 4 : ℝ) = W at *
  have e : (Fintype.card V : ℝ) ^ (3 / 4 : ℝ) * (Fintype.card V : ℝ) ^ (1 / 4 : ℝ)
      = Fintype.card V := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have p1 : 0 < (Fintype.card V : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  generalize (Fintype.card V : ℝ) ^ (3 / 4 : ℝ) = P at *
  generalize (Fintype.card V : ℝ) ^ (1 / 4 : ℝ) = Q at *
  generalize (Fintype.card V : ℝ) = n at *
  have q1 : 0 < n - 1 := by linarith
  have q2 : 0 < n - 2 := by linarith
  have q0 : 0 < n := by linarith
  rw [div_le_iff₀ (by positivity)]
  refine h.trans (le_of_eq ?_)
  have hQ : Q = n / P := by field_simp; linarith
  rw [hQ]
  field_simp
  ring

/-- For `n ≥ 3`, the exponent `3/4` is admissible: `τ ≤ 81 κ^(3/4) ε` -/
theorem admissible [Fintype V] (G : SimpleGraph V) (h4 : NoInducedC4 G)
    (hn : 3 ≤ Fintype.card V) : tau G ≤ 81 * kap G ^ (3 / 4 : ℝ) * eps G := by
  refine (density_le G h4 hn).trans ?_
  have hn3 : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have h1 : (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 2) ≤ 3 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have h2 : 0 ≤ 27 * kap G ^ (3 / 4 : ℝ) * eps G := by unfold kap eps; positivity
  linarith [mul_le_mul_of_nonneg_left h1 h2]

/-- **Corollary 3.** If a graph has no induced four-cycle and its `E ≥ 1` edges lie in `t = 3T/E`
triangles on average, it has a clique with at least `t^(4/3) / (81 n^(1/3))` vertices. -/
theorem clique_ge [Fintype V] (G : SimpleGraph V) (h4 : NoInducedC4 G)
    (hE : 0 < G.edgeSet.ncard) :
    (3 * ((G.cliqueSet 3).ncard : ℝ) / (G.edgeSet.ncard : ℝ)) ^ (4 / 3 : ℝ)
      / (81 * (Fintype.card V : ℝ) ^ (1 / 3 : ℝ)) ≤ G.cliqueNum := by
  have h := triangles_le G h4
  have hE' : (0 : ℝ) < G.edgeSet.ncard := by exact_mod_cast hE
  have hw0 : (0 : ℝ) ≤ G.cliqueNum := by positivity
  have hn0 : (0 : ℝ) ≤ Fintype.card V := by positivity
  have h1 : 3 * ((G.cliqueSet 3).ncard : ℝ) / (G.edgeSet.ncard : ℝ)
      ≤ 27 * (G.cliqueNum : ℝ) ^ (3 / 4 : ℝ) * (Fintype.card V : ℝ) ^ (1 / 4 : ℝ) := by
    rw [div_le_iff₀ hE']; linarith
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 4 / 3)
  have e27 : (27 : ℝ) ^ (4 / 3 : ℝ) = 81 := by
    rw [show (27 : ℝ) = 3 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hw0, ← Real.rpow_mul hn0, e27] at h2
  norm_num at h2
  refine div_le_of_le_mul₀ (by positivity) hw0 (h2.trans (le_of_eq ?_))
  norm_num
  ring

end OAMD.CliqueTriangles
