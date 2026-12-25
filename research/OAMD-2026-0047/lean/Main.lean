import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace OAMD.ResolvingTime

open Finset Filter Topology

/-- partial variance -/
theorem partial_ge (S : ℕ → ℝ) (h0 : ∀ t, 0 ≤ S t) (h1 : ∀ t, S t ≤ 1) (L : ℕ) :
    2 * ∑ t ∈ range L, S t * ∑ s ∈ range t, (1 - S s) ≤
      ∑ t ∈ range L, (2 * (t : ℝ) + 1) * S t - (∑ t ∈ range L, S t) ^ 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ]
    have e : ∑ s ∈ range L, (1 - S s) = L - ∑ s ∈ range L, S s := by
      rw [sum_sub_distrib]; simp
    rw [e]
    nlinarith [mul_nonneg (h0 L) (sub_nonneg.2 (h1 L))]

theorem partial_mono (S : ℕ → ℝ) (h0 : ∀ t, 0 ≤ S t) (h1 : ∀ t, S t ≤ 1) :
    Monotone fun L : ℕ => ∑ t ∈ range L, (2 * (t : ℝ) + 1) * S t - (∑ t ∈ range L, S t) ^ 2 := by
  refine monotone_nat_of_le_succ fun L => ?_
  simp only [sum_range_succ]
  have e : ∑ s ∈ range L, S s ≤ L := by
    calc ∑ s ∈ range L, S s ≤ ∑ s ∈ range L, (1 : ℝ) := sum_le_sum fun s _ => h1 s
      _ = L := by simp
  nlinarith [mul_nonneg (h0 L) (sub_nonneg.2 (h1 L)), mul_nonneg (h0 L) (sub_nonneg.2 e)]

theorem var_ge (S : ℕ → ℝ) (h0 : ∀ t, 0 ≤ S t) (h1 : ∀ t, S t ≤ 1) (hS : Summable S)
    (hT : Summable fun t : ℕ => (2 * (t : ℝ) + 1) * S t) (L : ℕ) :
    2 * ∑ t ∈ range L, S t * ∑ s ∈ range t, (1 - S s) ≤
      ∑' t : ℕ, (2 * (t : ℝ) + 1) * S t - (∑' t, S t) ^ 2 :=
  (partial_ge S h0 h1 L).trans <| (partial_mono S h0 h1).ge_of_tendsto
    (hT.hasSum.tendsto_sum_nat.sub (hS.hasSum.tendsto_sum_nat.pow 2)) L

/-- geometric domination gives summability -/
theorem summable_of_geom (S : ℕ → ℝ) (C q : ℝ) (hq0 : 0 ≤ q) (hq : q < 1) (h0 : ∀ t, 0 ≤ S t)
    (h : ∀ t, S t ≤ C * q ^ t) :
    Summable S ∧ Summable fun t : ℕ => (2 * (t : ℝ) + 1) * S t := by
  have g : Summable fun t : ℕ => q ^ t := summable_geometric_of_lt_one hq0 hq
  have g1 : Summable fun t : ℕ => (t : ℝ) * q ^ t := by
    have := summable_pow_mul_geometric_of_norm_lt_one 1 (r := q) (by rwa [Real.norm_of_nonneg hq0])
    simpa using this
  refine ⟨Summable.of_nonneg_of_le h0 h (g.mul_left C), ?_⟩
  refine Summable.of_nonneg_of_le (fun t => mul_nonneg (by positivity) (h0 t)) (fun t => ?_)
    (((g1.mul_left 2).add g).mul_left C)
  calc (2 * (t : ℝ) + 1) * S t ≤ (2 * (t : ℝ) + 1) * (C * q ^ t) :=
        mul_le_mul_of_nonneg_left (h t) (by positivity)
    _ = _ := by ring

/-- `S` resolves `G`. -/
def Resolves {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ x y : V, x ≠ y → ∃ s ∈ S, G.dist s x ≠ G.dist s y

/-! ### counting sequences -/

section counting
variable {V : Type*} [Fintype V]

open Classical in
/-- `P(M > t)`: the proportion of sequences of `t` vertices whose set of entries does not resolve `G` -/
noncomputable def surv (G : SimpleGraph V) (t : ℕ) : ℝ :=
  ((univ.filter fun f : Fin t → V => ¬ Resolves G (Set.range f)).card : ℝ) /
    (Fintype.card V : ℝ) ^ t

theorem surv_nonneg (G : SimpleGraph V) (t : ℕ) : 0 ≤ surv G t := by unfold surv; positivity

theorem surv_le_one [Nonempty V] (G : SimpleGraph V) (t : ℕ) : surv G t ≤ 1 := by
  classical
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  unfold surv
  rw [div_le_one (by positivity)]
  have h : (univ.filter fun f : Fin t → V => ¬ Resolves G (Set.range f)).card ≤
      Fintype.card V ^ t := by
    refine (Finset.card_le_univ _).trans ?_
    simp
  exact_mod_cast h

theorem avoid_card (T : Finset V) (t : ℕ) [DecidablePred fun f : Fin t → V => ∀ a, f a ∉ T] :
    (univ.filter fun f : Fin t → V => ∀ a, f a ∉ T).card = (Fintype.card V - T.card) ^ t := by
  classical
  have : (univ.filter fun f : Fin t → V => ∀ a, f a ∉ T) = Fintype.piFinset fun _ => Tᶜ := by
    ext f; simp
  rw [this, Fintype.card_piFinset]
  simp [Finset.card_compl]

end counting

/-! ### the variance -/

/-- `E[M] = ∑ P(M > t)` -/
noncomputable def mean {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ := ∑' t : ℕ, surv G t

/-- `Var(M) = E[M^2] - E[M]^2`, with `E[M^2] = ∑ (2t+1) P(M > t)` -/
noncomputable def variance {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  ∑' t : ℕ, (2 * (t : ℝ) + 1) * surv G t - mean G ^ 2

/-- Both series defining `mean` and `variance` converge, for every connected graph. -/
theorem summable_surv {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected) :
    Summable (fun t : ℕ => surv G t) ∧ Summable (fun t : ℕ => (2 * (t : ℝ) + 1) * surv G t) := by
  classical
  have := hG.nonempty
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have hnR : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn1
  have q0 : 0 ≤ 1 - 1 / (Fintype.card V : ℝ) := by
    rw [sub_nonneg, div_le_one hnR]; exact_mod_cast hn1
  have q1 : 1 - 1 / (Fintype.card V : ℝ) < 1 := by
    have : 0 < 1 / (Fintype.card V : ℝ) := by positivity
    linarith
  refine summable_of_geom _ (Fintype.card V) _ q0 q1 (surv_nonneg G) fun t => ?_
  have sub : (univ.filter fun f : Fin t → V => ¬ Resolves G (Set.range f)) ⊆
      univ.biUnion fun x : V => univ.filter fun f : Fin t → V => ∀ a, f a ∉ ({x} : Finset V) := by
    intro f hf
    simp only [mem_filter, mem_univ, true_and, Resolves, not_forall] at hf
    obtain ⟨x, y, hxy, hs⟩ := hf
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_singleton]
    refine ⟨x, fun a ha => hs ⟨x, ⟨a, ha⟩, ?_⟩⟩
    rw [SimpleGraph.dist_self]
    exact fun e => hxy (hG.dist_eq_zero_iff.1 e.symm)
  have hcard : ((univ.filter fun f : Fin t → V => ¬ Resolves G (Set.range f)).card : ℝ) ≤
      Fintype.card V * ((Fintype.card V : ℝ) - 1) ^ t := by
    have h : (univ.filter fun f : Fin t → V => ¬ Resolves G (Set.range f)).card ≤
        Fintype.card V * (Fintype.card V - 1) ^ t := by
      refine (card_le_card sub).trans (card_biUnion_le.trans (le_of_eq ?_))
      simp only [avoid_card, card_singleton, sum_const, card_univ, smul_eq_mul]
    calc _ ≤ ((Fintype.card V * (Fintype.card V - 1) ^ t : ℕ) : ℝ) := by exact_mod_cast h
      _ = _ := by push_cast [hn1]; ring
  unfold surv
  rw [div_le_iff₀ (by positivity), mul_assoc, ← mul_pow]
  refine hcard.trans (le_of_eq ?_)
  congr 2; field_simp


/-! ## The minimum -/

/-! ### removing the first waiting time -/

theorem var_split (S B : ℕ → ℝ) (q : ℝ) (hq : q < 1) (S0 : S 0 = 1) (B0 : B 0 = 1)
    (hr : ∀ t, S (t + 1) = q * S t + (1 - q) * B (t + 1))
    (s1 : Summable S) (s2 : Summable fun t : ℕ => (2 * (t : ℝ) + 1) * S t) :
    Summable B ∧ (Summable fun t : ℕ => (2 * (t : ℝ) + 1) * B t) ∧
    ∑' t : ℕ, (2 * (t : ℝ) + 1) * S t - (∑' t, S t) ^ 2 =
      (∑' t : ℕ, (2 * (t : ℝ) + 1) * B t - (∑' t, B t) ^ 2) + q / (1 - q) ^ 2 ∧
    ∑' t, S t = ∑' t, B t + q / (1 - q) := by
  have p : 0 < 1 - q := by linarith
  have hb : ∀ t, B (t + 1) = (1 / (1 - q)) * (S (t + 1) - q * S t) := fun t => by
    rw [hr]; field_simp; ring
  have r1' : Summable fun t => B (t + 1) := by
    simp only [hb]
    exact (((summable_nat_add_iff 1).2 s1).sub (s1.mul_left q)).mul_left _
  have r1 : Summable B := (summable_nat_add_iff 1).1 r1'
  have s2' : Summable fun t : ℕ => (2 * ((t + 1 : ℕ) : ℝ) + 1) * S (t + 1) :=
    (summable_nat_add_iff (f := fun t : ℕ => (2 * (t : ℝ) + 1) * S t) 1).2 s2
  have hc : ∀ t : ℕ, (2 * ((t + 1 : ℕ) : ℝ) + 1) * B (t + 1) = (1 / (1 - q)) *
      ((2 * ((t + 1 : ℕ) : ℝ) + 1) * S (t + 1) - q * ((2 * (t : ℝ) + 1) * S t + 2 * S t)) :=
    fun t => by rw [hb]; push_cast; ring
  have r2' : Summable fun t : ℕ => (2 * ((t + 1 : ℕ) : ℝ) + 1) * B (t + 1) := by
    simp only [hc]
    exact (s2'.sub ((s2.add (s1.mul_left 2)).mul_left q)).mul_left _
  have r2 : Summable fun t : ℕ => (2 * (t : ℝ) + 1) * B t :=
    (summable_nat_add_iff (f := fun t : ℕ => (2 * (t : ℝ) + 1) * B t) 1).1 r2'
  refine ⟨r1, r2, ?_⟩
  have eA : ∑' t, S t = 1 + ∑' t, S (t + 1) := by rw [s1.tsum_eq_zero_add, S0]
  have eB : ∑' t, B t = 1 + ∑' t, B (t + 1) := by rw [r1.tsum_eq_zero_add, B0]
  have eW : ∑' t : ℕ, (2 * (t : ℝ) + 1) * S t =
      1 + ∑' t : ℕ, (2 * ((t + 1 : ℕ) : ℝ) + 1) * S (t + 1) := by
    rw [s2.tsum_eq_zero_add, S0]; congr 1; norm_num
  have eV : ∑' t : ℕ, (2 * (t : ℝ) + 1) * B t =
      1 + ∑' t : ℕ, (2 * ((t + 1 : ℕ) : ℝ) + 1) * B (t + 1) := by
    rw [r2.tsum_eq_zero_add, B0]; congr 1; norm_num
  have h1 : ∑' t, S (t + 1) = q * ∑' t, S t + (1 - q) * ∑' t, B (t + 1) := by
    simp only [hr]
    rw [(s1.mul_left _).tsum_add (r1'.mul_left _), tsum_mul_left, tsum_mul_left]
  have h2 : ∑' t : ℕ, (2 * ((t + 1 : ℕ) : ℝ) + 1) * S (t + 1) =
      q * (∑' t : ℕ, (2 * (t : ℝ) + 1) * S t + 2 * ∑' t, S t) +
        (1 - q) * ∑' t : ℕ, (2 * ((t + 1 : ℕ) : ℝ) + 1) * B (t + 1) := by
    have : ∀ t : ℕ, (2 * ((t + 1 : ℕ) : ℝ) + 1) * S (t + 1) =
        q * ((2 * (t : ℝ) + 1) * S t + 2 * S t) +
          (1 - q) * ((2 * ((t + 1 : ℕ) : ℝ) + 1) * B (t + 1)) := fun t => by
      rw [hr]; push_cast; ring
    simp only [this]
    rw [((s2.add (s1.mul_left 2)).mul_left _).tsum_add (r2'.mul_left _), tsum_mul_left,
      tsum_mul_left, s2.tsum_add (s1.mul_left 2), tsum_mul_left]
  generalize (∑' t, S (t + 1)) = A1 at *
  generalize (∑' t, B (t + 1)) = b1 at *
  generalize (∑' t : ℕ, (2 * ((t + 1 : ℕ) : ℝ) + 1) * S (t + 1)) = W1 at *
  generalize (∑' t : ℕ, (2 * ((t + 1 : ℕ) : ℝ) + 1) * B (t + 1)) = w1 at *
  generalize (∑' t, S t) = A at *
  generalize (∑' t, B t) = b at *
  generalize (∑' t : ℕ, (2 * (t : ℝ) + 1) * S t) = W at *
  generalize (∑' t : ℕ, (2 * (t : ℝ) + 1) * B t) = w at *
  have a1 : A - b = q / (1 - q) := by
    rw [eq_div_iff p.ne']; linear_combination eA + h1 - (1 - q) * eB
  have a2 : W - w = q * (1 + 2 * A) / (1 - q) := by
    rw [eq_div_iff p.ne']; linear_combination eW + h2 - (1 - q) * eV
  have a1' : A = b + q / (1 - q) := by linarith
  have a2' : W = w + q * (1 + 2 * A) / (1 - q) := by linarith
  refine ⟨?_, a1'⟩
  rw [a2', a1']; field_simp; ring

/-! ### counting sequences by their set of entries -/

section
variable {V : Type*} [Fintype V]

theorem resolves_mono {G : SimpleGraph V} {A B : Set V} (h : A ⊆ B) (hA : Resolves G A) :
    Resolves G B := fun x y hxy => let ⟨s, hs, hd⟩ := hA x y hxy; ⟨s, h hs, hd⟩

open Classical in
/-- number of sequences of length `t` whose set of entries satisfies `P` -/
noncomputable def cnt (P : Set V → Prop) (t : ℕ) : ℕ :=
  (univ.filter fun f : Fin t → V => P (Set.range f)).card

theorem surv_eq (G : SimpleGraph V) (t : ℕ) :
    surv G t = (cnt (fun A => ¬ Resolves G A) t : ℝ) / (Fintype.card V : ℝ) ^ t := by
  unfold surv cnt; congr!

theorem cnt_add (P : Set V → Prop) (t : ℕ) :
    cnt P t + cnt (fun A => ¬ P A) t = Fintype.card V ^ t := by
  classical
  unfold cnt
  rw [card_filter, card_filter, ← sum_add_distrib]
  calc _ = ∑ _f : Fin t → V, 1 := sum_congr rfl fun f _ => by
        by_cases h : P (Set.range f) <;> simp [h]
    _ = _ := by simp

omit [Fintype V] in
theorem rep_range {t : ℕ} (f : Fin (t + 1) → V) :
    Set.range (Fin.cons (f 0) f : Fin (t + 1 + 1) → V) = Set.range f := by
  rw [Fin.range_cons]; exact Set.insert_eq_of_mem ⟨0, rfl⟩

omit [Fintype V] in
theorem rep_inj (t : ℕ) :
    Function.Injective fun f : Fin (t + 1) → V => (Fin.cons (f 0) f : Fin (t + 1 + 1) → V) := by
  intro f g h
  funext i
  have := congrFun h i.succ
  simpa only [Fin.cons_succ] using this

theorem cnt_mono (P : Set V → Prop) (t : ℕ) : cnt P (t + 1) ≤ cnt P (t + 1 + 1) := by
  classical
  unfold cnt
  rw [← card_image_of_injective _ (rep_inj (V := V) t)]
  refine card_le_card fun g hg => ?_
  obtain ⟨f, hf, rfl⟩ := mem_image.1 hg
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  rw [rep_range]; exact (mem_filter.1 hf).2

theorem cnt_strict (P : Set V → Prop) (t : ℕ) {u v : V} (huv : u ≠ v) (h : P {u, v}) :
    cnt P (t + 1) < cnt P (t + 1 + 1) := by
  classical
  unfold cnt
  rw [← card_image_of_injective _ (rep_inj (V := V) t)]
  refine card_lt_card ((ssubset_iff_of_subset fun g hg => ?_).2
    ⟨(Fin.cons u fun _ => v : Fin (t + 1 + 1) → V), ?_, ?_⟩)
  · obtain ⟨f, hf, rfl⟩ := mem_image.1 hg
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [rep_range]; exact (mem_filter.1 hf).2
  · refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [Fin.range_cons, Set.range_const]; exact h
  · intro hg
    obtain ⟨f, _, hf⟩ := mem_image.1 hg
    have h0 := congrFun hf 0
    have h1 := congrFun hf (Fin.succ 0)
    simp only [Fin.cons_zero, Fin.cons_succ] at h0 h1
    exact huv (h0.symm.trans h1)

theorem surv_eq_one [Nonempty V] (G : SimpleGraph V) (t : ℕ)
    (h : ∀ f : Fin t → V, ¬ Resolves G (Set.range f)) : surv G t = 1 := by
  classical
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  unfold surv
  rw [filter_true_of_mem fun f _ => h f, card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact div_self (by positivity)

theorem not_resolves_empty (hn : 2 ≤ Fintype.card V) (G : SimpleGraph V) : ¬ Resolves G ∅ := by
  obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (α := V) (by omega)
  exact fun h => let ⟨_, hs, _⟩ := h x y hxy; hs

theorem surv_zero (hn : 2 ≤ Fintype.card V) (G : SimpleGraph V) : surv G 0 = 1 := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  refine surv_eq_one G 0 fun f => ?_
  rw [Set.range_eq_empty]; exact not_resolves_empty hn G

/-- If no vertex resolves `G` and some pair does not, the variance exceeds `n/(n-1)^2`. -/
theorem var_gt (G : SimpleGraph V) (hG : G.Connected) (hn : 2 ≤ Fintype.card V)
    (h1 : ∀ v, ¬ Resolves G {v}) {u v : V} (huv : u ≠ v) (h2 : ¬ Resolves G {u, v}) :
    (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) ^ 2 < variance G := by
  classical
  have : Nonempty V := hG.nonempty
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  have hn2 : (2 : ℝ) ≤ n := by rw [hndef]; exact_mod_cast hn
  have hn0 : 0 < n := by linarith
  set q : ℝ := 1 / n with hqdef
  have q0 : 0 < q := by positivity
  have q1 : q < 1 := by rw [hqdef, div_lt_one hn0]; linarith
  obtain ⟨s1, s2⟩ := summable_surv G hG
  have S0 := surv_zero hn G
  have S1 : surv G 1 = 1 := surv_eq_one G 1 fun f h => h1 (f 0) (resolves_mono (by
    rintro _ ⟨i, rfl⟩; rw [Subsingleton.elim i 0]; exact Set.mem_singleton _) h)
  obtain ⟨B, B0, hB⟩ : ∃ B : ℕ → ℝ, B 0 = 1 ∧
      ∀ t, B (t + 1) = (surv G (t + 1) - q * surv G t) / (1 - q) :=
    ⟨fun t => match t with
      | 0 => 1
      | t + 1 => (surv G (t + 1) - q * surv G t) / (1 - q), rfl, fun _ => rfl⟩
  have p : 0 < 1 - q := by linarith
  obtain ⟨r1, r2, hvar, _⟩ := var_split (surv G) B q q1 S0 B0
    (fun t => by rw [hB]; field_simp; ring) s1 s2
  have key : ∀ t, 0 < B t ∧ B t ≤ 1 := by
    intro t
    rcases t with _ | _ | t
    · rw [B0]; norm_num
    · rw [hB, S0, S1, mul_one, div_self p.ne']; norm_num
    · rw [hB]
      set b1 := cnt (fun A => ¬ Resolves G A) (t + 1) with hb1
      set b2 := cnt (fun A => ¬ Resolves G A) (t + 1 + 1) with hb2
      have e : surv G (t + 1 + 1) - q * surv G (t + 1) = ((b2 : ℝ) - b1) / n ^ (t + 1 + 1) := by
        rw [surv_eq, surv_eq, ← hb1, ← hb2, ← hndef, hqdef, pow_succ n (t + 1)]
        generalize hP : n ^ (t + 1) = P
        have : 0 < P := by rw [← hP]; positivity
        field_simp
      have lt : (b1 : ℝ) < b2 := by exact_mod_cast cnt_strict _ t huv h2
      have g := cnt_mono (fun A => Resolves G A) t
      have a1 := cnt_add (fun A => Resolves G A) (t + 1)
      have a2 := cnt_add (fun A => Resolves G A) (t + 1 + 1)
      have le : (b2 : ℝ) - b1 ≤ n ^ (t + 1 + 1) - n ^ (t + 1) := by
        have : b2 + Fintype.card V ^ (t + 1) ≤ Fintype.card V ^ (t + 1 + 1) + b1 := by omega
        have : (b2 : ℝ) + n ^ (t + 1) ≤ n ^ (t + 1 + 1) + b1 := by rw [hndef]; exact_mod_cast this
        linarith
      rw [e]
      refine ⟨div_pos (div_pos (by linarith) (by positivity)) p, ?_⟩
      rw [div_le_one p, div_le_iff₀ (by positivity)]
      refine le.trans (le_of_eq ?_)
      rw [pow_succ n (t + 1), hqdef]; field_simp
  obtain ⟨s, hs⟩ := (r1.tendsto_atTop_zero.eventually_lt_const one_pos).exists
  have vb := var_ge B (fun t => (key t).1.le) (fun t => (key t).2) r1 r2 (s + 2)
  have pos : 0 < ∑ t ∈ range (s + 2), B t * ∑ s ∈ range t, (1 - B s) := by
    have nn : ∀ t, 0 ≤ ∑ s ∈ range t, (1 - B s) := fun t =>
      sum_nonneg fun s _ => sub_nonneg.2 (key s).2
    refine sum_pos' (fun t _ => mul_nonneg (key t).1.le (nn t)) ⟨s + 1, by simp, ?_⟩
    refine mul_pos (key _).1 (sum_pos' (fun s _ => sub_nonneg.2 (key s).2) ⟨s, by simp, ?_⟩)
    linarith
  have e : q / (1 - q) ^ 2 = n / (n - 1) ^ 2 := by
    have : n - 1 ≠ 0 := by linarith
    rw [hqdef]; field_simp
  unfold variance mean
  rw [hvar, e]; linarith

/-- If every two distinct vertices resolve `G`, the variance depends only on the number of
vertices that do not resolve `G` alone. -/
theorem var_exact (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V)
    (h2 : ∀ u v, u ≠ v → Resolves G {u, v}) (w : ℕ) (hw : w = Nat.card {v // ¬ Resolves G {v}}) :
    variance G = (w : ℝ) * (Fintype.card V + 1 - w) / ((Fintype.card V : ℝ) - 1) ^ 2 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have bad : ∀ t, cnt (fun A => ¬ Resolves G A) (t + 1) = w := by
    intro t
    rw [hw, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have inj : Function.Injective fun (v : V) (_ : Fin (t + 1)) => v := fun a b h => congrFun h 0
    rw [← card_image_of_injective _ inj]
    unfold cnt
    congr 1
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hf
      have c : ∀ i, f i = f 0 := fun i => by
        by_contra hne
        exact hf (resolves_mono (by rintro _ (rfl | rfl) <;> exact ⟨_, rfl⟩) (h2 _ _ hne))
      refine ⟨f 0, fun h => hf (resolves_mono (by rintro _ rfl; exact ⟨0, rfl⟩) h), ?_⟩
      funext i; exact (c i).symm
    · rintro ⟨v, hv, rfl⟩
      rw [Set.range_const]; exact hv
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  have hn2 : (2 : ℝ) ≤ n := by rw [hndef]; exact_mod_cast hn
  have hn0 : 0 < n := by linarith
  set q : ℝ := 1 / n with hqdef
  have q0 : 0 < q := by positivity
  have q1 : q < 1 := by rw [hqdef, div_lt_one hn0]; linarith
  have S0 := surv_zero hn G
  have hS : ∀ t, surv G (t + 1) = (w * q) * q ^ t := fun t => by
    rw [surv_eq, bad, ← hndef, hqdef, pow_succ, one_div, inv_pow]; field_simp
  have g : Summable fun t : ℕ => q ^ t := summable_geometric_of_lt_one q0.le q1
  have g1 : Summable fun t : ℕ => (t : ℝ) * q ^ t := by
    have := summable_pow_mul_geometric_of_norm_lt_one 1 (r := q) (by rwa [Real.norm_of_nonneg q0.le])
    simpa using this
  have t1 : ∑' t : ℕ, q ^ t = (1 - q)⁻¹ := tsum_geometric_of_lt_one q0.le q1
  have t2 : ∑' t : ℕ, (t : ℝ) * q ^ t = q / (1 - q) ^ 2 :=
    tsum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg q0.le])
  have s1' : Summable fun t => surv G (t + 1) := by simp only [hS]; exact g.mul_left _
  have s1 : Summable (surv G) := (summable_nat_add_iff 1).1 s1'
  have hT : ∀ t : ℕ, (2 * ((t + 1 : ℕ) : ℝ) + 1) * surv G (t + 1) =
      (w * q) * (2 * ((t : ℝ) * q ^ t) + 3 * q ^ t) := fun t => by rw [hS]; push_cast; ring
  have s2' : Summable fun t : ℕ => (2 * ((t + 1 : ℕ) : ℝ) + 1) * surv G (t + 1) := by
    simp only [hT]; exact ((g1.mul_left 2).add (g.mul_left 3)).mul_left _
  have s2 : Summable fun t : ℕ => (2 * (t : ℝ) + 1) * surv G t :=
    (summable_nat_add_iff (f := fun t : ℕ => (2 * (t : ℝ) + 1) * surv G t) 1).1 s2'
  have eA : ∑' t, surv G t = 1 + (w * q) * (1 - q)⁻¹ := by
    rw [s1.tsum_eq_zero_add, S0]
    simp only [hS]
    rw [tsum_mul_left, t1]
  have eW : ∑' t : ℕ, (2 * (t : ℝ) + 1) * surv G t =
      1 + (w * q) * (2 * (q / (1 - q) ^ 2) + 3 * (1 - q)⁻¹) := by
    rw [s2.tsum_eq_zero_add, S0]
    simp only [hT]
    rw [tsum_mul_left, (g1.mul_left 2).tsum_add (g.mul_left 3), tsum_mul_left, tsum_mul_left, t1, t2]
    norm_num
  unfold variance mean
  rw [eA, eW]
  have e : 1 - q = (n - 1) / n := by rw [hqdef]; field_simp
  have hn1 : n - 1 ≠ 0 := by linarith
  rw [e, hqdef]; field_simp; ring

end

/-! ### distances -/

section
variable {V : Type*} {G : SimpleGraph V}

/-- every vertex has at most two neighbours -/
def Deg2 (G : SimpleGraph V) : Prop :=
  ∀ a b c d, G.Adj a b → G.Adj a c → G.Adj a d → b = c ∨ c = d ∨ b = d

theorem exists_pred (hG : G.Connected) {s x : V} {k : ℕ} (h : G.dist s x = k + 1) :
    ∃ y, G.Adj y x ∧ G.dist s y = k := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x s
  rw [SimpleGraph.dist_comm, h] at hp
  cases p with
  | nil => simp at hp
  | @cons _ y _ hadj p' =>
    rw [SimpleGraph.Walk.length_cons] at hp
    have h1 := SimpleGraph.dist_le p'
    rw [SimpleGraph.dist_comm] at h1
    have h2 : G.dist s x ≤ G.dist s y + G.dist y x := hG.dist_triangle
    have h3 : G.dist y x = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hadj.symm
    exact ⟨y, hadj.symm, by omega⟩

theorem same_pred (hG : G.Connected) (hd : Deg2 G) {s a b a' : V} {j : ℕ} (h1 : G.Adj a' a)
    (h2 : G.Adj a' b) (h3 : G.dist s a' = j + 1) (h4 : G.dist s a = j + 2)
    (h5 : G.dist s b = j + 2) : a = b := by
  obtain ⟨c, hc, dc⟩ := exists_pred hG h3
  rcases hd a' c a b hc.symm h1 h2 with h | h | h
  · rw [h] at dc; omega
  · exact h
  · rw [h] at dc; omega

/-- With all degrees at most two, at most two vertices lie at a given distance from `s`. -/
theorem level2 (hG : G.Connected) (hd : Deg2 G) (s : V) : ∀ k x y z, G.dist s x = k →
    G.dist s y = k → G.dist s z = k → x = y ∨ y = z ∨ x = z := by
  intro k
  induction k with
  | zero =>
    intro x y z hx hy _
    exact Or.inl ((hG.dist_eq_zero_iff.1 hx).symm.trans (hG.dist_eq_zero_iff.1 hy))
  | succ k ih =>
    intro x y z hx hy hz
    obtain ⟨x', ax, dx⟩ := exists_pred hG hx
    obtain ⟨y', ay, dy⟩ := exists_pred hG hy
    obtain ⟨z', az, dz⟩ := exists_pred hG hz
    rcases k with _ | j
    · have ex := hG.dist_eq_zero_iff.1 dx
      have ey := hG.dist_eq_zero_iff.1 dy
      have ez := hG.dist_eq_zero_iff.1 dz
      rw [← ex] at ax; rw [← ey] at ay; rw [← ez] at az
      exact hd _ _ _ _ ax ay az
    · rcases ih x' y' z' dx dy dz with h | h | h
      · rw [← h] at ay; exact Or.inl (same_pred hG hd ax ay dx hx hy)
      · rw [← h] at az; exact Or.inr (Or.inl (same_pred hG hd ay az dy hy hz))
      · rw [← h] at az; exact Or.inr (Or.inr (same_pred hG hd ax az dx hx hz))

/-- From an end vertex all distances are different. -/
theorem level1 (hG : G.Connected) (hd : Deg2 G) (s : V)
    (h1 : ∀ a b, G.Adj s a → G.Adj s b → a = b) : ∀ k x y, G.dist s x = k →
    G.dist s y = k → x = y := by
  intro k
  induction k with
  | zero =>
    intro x y hx hy
    exact (hG.dist_eq_zero_iff.1 hx).symm.trans (hG.dist_eq_zero_iff.1 hy)
  | succ k ih =>
    intro x y hx hy
    obtain ⟨x', ax, dx⟩ := exists_pred hG hx
    obtain ⟨y', ay, dy⟩ := exists_pred hG hy
    have h := ih x' y' dx dy
    rw [← h] at ay
    rcases k with _ | j
    · have ex := hG.dist_eq_zero_iff.1 dx
      rw [← ex] at ax ay; exact h1 _ _ ax ay
    · exact same_pred hG hd ax ay dx hx hy

theorem dist_one {x y : V} (h : G.Adj x y) : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.2 h

/-- If all pairs resolve, no vertex has three neighbours. -/
theorem deg2_of_pairs (hG : G.Connected) (h2 : ∀ u v, u ≠ v → Resolves G {u, v}) : Deg2 G := by
  intro a b c d hb hc hd
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨n1, n2, n3⟩ := hne
  have t : ∀ x y, G.Adj a x → G.Adj a y → x ≠ y → 1 ≤ G.dist x y ∧ G.dist x y ≤ 2 := by
    intro x y hx hy hxy
    have := hG.pos_dist_of_ne hxy
    have tr : G.dist x y ≤ G.dist x a + G.dist a y := hG.dist_triangle
    rw [dist_one hx.symm, dist_one hy] at tr
    omega
  have k : ∀ x y z, G.Adj a x → G.Adj a y → G.Adj a z → y ≠ z → G.dist x y ≠ G.dist x z := by
    intro x y z hx hy hz hyz
    obtain ⟨s, hs, hne⟩ := h2 a x hx.ne y z hyz
    rcases hs with rfl | rfl
    · rw [dist_one hy, dist_one hz] at hne; exact absurd rfl hne
    · exact hne
  have e1 := k b c d hb hc hd n2
  have e2 := k c b d hc hb hd n3
  have e3 := k d b c hd hb hc n1
  rw [SimpleGraph.dist_comm (u := c) (v := b)] at e2
  rw [SimpleGraph.dist_comm (u := d) (v := b), SimpleGraph.dist_comm (u := d) (v := c)] at e3
  have := t b c hb hc n1
  have := t c d hc hd n2
  have := t b d hb hd n3
  omega

/-! ### paths: some vertex resolves alone -/

section path
variable {v : V}

theorem single_inj (hv : Resolves G {v}) {x y : V} (h : G.dist v x = G.dist v y) : x = y := by
  by_contra hne
  obtain ⟨s, hs, hd⟩ := hv x y hne
  rw [Set.mem_singleton_iff.1 hs] at hd
  exact hd h

theorem down (hG : G.Connected) (v y : V) : ∀ k, k ≤ G.dist v y →
    ∃ z, G.dist v z = G.dist v y - k ∧ G.dist z y ≤ k := by
  intro k
  induction k with
  | zero => intro _; exact ⟨y, by simp, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨z, h1, h2⟩ := ih (by omega)
    obtain ⟨z', h3, h4⟩ := exists_pred hG (show G.dist v z = (G.dist v y - (k + 1)) + 1 by omega)
    have tr : G.dist z' y ≤ G.dist z' z + G.dist z y := hG.dist_triangle
    rw [dist_one h3] at tr
    exact ⟨z', h4, by omega⟩

theorem path_dist (hG : G.Connected) (hv : Resolves G {v}) (x y : V) :
    (G.dist v x ≤ G.dist v y ∧ G.dist x y = G.dist v y - G.dist v x) ∨
    (G.dist v y ≤ G.dist v x ∧ G.dist x y = G.dist v x - G.dist v y) := by
  have main : ∀ x y, G.dist v x ≤ G.dist v y → G.dist x y = G.dist v y - G.dist v x := by
    intro x y h
    obtain ⟨z, h1, h2⟩ := down hG v y (G.dist v y - G.dist v x) (by omega)
    have e : z = x := single_inj hv (by omega)
    rw [e] at h2
    have tr : G.dist v y ≤ G.dist v x + G.dist x y := hG.dist_triangle
    omega
  rcases le_total (G.dist v x) (G.dist v y) with h | h
  · exact Or.inl ⟨h, main x y h⟩
  · exact Or.inr ⟨h, by rw [SimpleGraph.dist_comm]; exact main y x h⟩

theorem path_pairs (hG : G.Connected) (hv : Resolves G {v}) (a b : V) (hab : a ≠ b) :
    Resolves G {a, b} := by
  intro x y hxy
  by_contra hne
  push Not at hne
  have ha := hne a (Or.inl rfl)
  have hb := hne b (Or.inr rfl)
  have n1 : G.dist v a ≠ G.dist v b := fun h => hab (single_inj hv h)
  have n2 : G.dist v x ≠ G.dist v y := fun h => hxy (single_inj hv h)
  rcases path_dist hG hv a x with h1 | h1 <;> rcases path_dist hG hv a y with h2 | h2 <;>
    rcases path_dist hG hv b x with h3 | h3 <;> rcases path_dist hG hv b y with h4 | h4 <;> omega

theorem path_two [Fintype V] (hG : G.Connected) (hv : Resolves G {v}) (hn : 4 ≤ Fintype.card V) :
    ∃ a b, a ≠ b ∧ ¬ Resolves G {a} ∧ ¬ Resolves G {b} := by
  obtain ⟨y, hy⟩ : ∃ y, 3 ≤ G.dist v y := by
    by_contra h
    push Not at h
    have := Fintype.card_le_of_injective (fun x => (⟨G.dist v x, h x⟩ : Fin 3))
      fun a b hab => single_inj hv (Fin.mk.inj_iff.1 hab)
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨z3, h3, _⟩ := down hG v y (G.dist v y - 3) (by omega)
  obtain ⟨z2, h2, _⟩ := down hG v y (G.dist v y - 2) (by omega)
  obtain ⟨z1, h1, _⟩ := down hG v y (G.dist v y - 1) (by omega)
  have h3 : G.dist v z3 = 3 := by omega
  have h2 : G.dist v z2 = 2 := by omega
  have h1 : G.dist v z1 = 1 := by omega
  refine ⟨z1, z2, fun e => ?_, fun h => ?_, fun h => ?_⟩
  · rw [e] at h1; omega
  · have e : v = z2 := by
      apply single_inj h
      rw [SimpleGraph.dist_comm, h1]
      rcases path_dist hG hv z1 z2 with h | h <;> omega
    rw [← e, SimpleGraph.dist_self] at h2; omega
  · have e : z1 = z3 := by
      apply single_inj h
      rcases path_dist hG hv z2 z1 with h | h <;> rcases path_dist hG hv z2 z3 with h' | h' <;> omega
    rw [e] at h1; omega

end path

/-! ### cycles -/

theorem nb {m : ℕ} {a b : Fin (m + 3)} (h : (SimpleGraph.cycleGraph (m + 3)).Adj a b) :
    b = a - 1 ∨ b = a + 1 := by
  rcases (SimpleGraph.cycleGraph_adj (n := m + 1)).1 h with h | h
  · left; rw [← h, sub_sub_cancel]
  · right; rw [← h, add_sub_cancel]

theorem adj_succ {m : ℕ} (a : Fin (m + 3)) : (SimpleGraph.cycleGraph (m + 3)).Adj a (a + 1) :=
  (SimpleGraph.cycleGraph_adj (n := m + 1)).2 (Or.inr (add_sub_cancel_left a 1))

theorem adj_pred {m : ℕ} (a : Fin (m + 3)) : (SimpleGraph.cycleGraph (m + 3)).Adj a (a - 1) :=
  (SimpleGraph.cycleGraph_adj (n := m + 1)).2 (Or.inl (sub_sub_cancel a 1))

theorem cyc_deg2 (m : ℕ) : Deg2 (SimpleGraph.cycleGraph (m + 3)) := by
  intro a b c d hb hc hd
  rcases nb hb with hb | hb <;> rcases nb hc with hc | hc <;> rcases nb hd with hd | hd <;>
    simp [hb, hc, hd]

theorem one_add_one_ne (m : ℕ) : (1 : Fin (m + 3)) + 1 ≠ 0 := by
  intro h
  have h := congrArg Fin.val h
  rw [Fin.val_add, Fin.val_one, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem succ_ne_pred {m : ℕ} (a : Fin (m + 3)) : a + 1 ≠ a - 1 := by
  intro h
  refine one_add_one_ne m ?_
  have : a + 1 + 1 = a := by rw [h, sub_add_cancel]
  rw [add_assoc] at this
  exact left_eq_add.1 this.symm

theorem cyc_conn (m : ℕ) : (SimpleGraph.cycleGraph (m + 3)).Connected :=
  SimpleGraph.connected_cycleGraph_add_one

/-- reflection about `s` -/
def reflect {m : ℕ} (s : Fin (m + 3)) :
    SimpleGraph.cycleGraph (m + 3) ≃g SimpleGraph.cycleGraph (m + 3) where
  toEquiv := Equiv.subLeft (s + s)
  map_rel_iff' := by
    intro a b
    rw [SimpleGraph.cycleGraph_adj (n := m + 1), SimpleGraph.cycleGraph_adj (n := m + 1)]
    simp only [Equiv.subLeft_apply, sub_sub_sub_cancel_left]
    exact or_comm

theorem reflect_dist {m : ℕ} (s x : Fin (m + 3)) :
    (SimpleGraph.cycleGraph (m + 3)).dist s (s + s - x) = (SimpleGraph.cycleGraph (m + 3)).dist s x := by
  have h := SimpleGraph.Iso.dist_eq (reflect s) s x
  have e1 : reflect s s = s := by change s + s - s = s; rw [add_sub_cancel_right]
  have e2 : reflect s x = s + s - x := rfl
  rwa [e1, e2] at h

theorem double_inj {m : ℕ} (ho : Odd (m + 3)) {a b : Fin (m + 3)} (h : a + a = b + b) : a = b := by
  have h := congrArg Fin.val h
  rw [Fin.val_add, Fin.val_add, ← two_mul, ← two_mul] at h
  apply Fin.ext
  exact Nat.ModEq.eq_of_lt_of_lt
    (Nat.ModEq.cancel_left_of_coprime (Nat.coprime_two_right.2 ho) h) a.2 b.2

theorem cyc_eq {m : ℕ} (ho : Odd (m + 3)) {s x y : Fin (m + 3)} (hxy : x ≠ y)
    (h : (SimpleGraph.cycleGraph (m + 3)).dist s x = (SimpleGraph.cycleGraph (m + 3)).dist s y) :
    x + y = s + s := by
  rcases level2 (cyc_conn m) (cyc_deg2 m) s _ x y (s + s - x) rfl h.symm (reflect_dist s x)
    with e | e | e
  · exact absurd e hxy
  · rw [e, add_sub_cancel]
  · have : x = s := double_inj ho (eq_sub_iff_add_eq.1 e)
    subst this
    rw [SimpleGraph.dist_self] at h
    exact absurd ((cyc_conn m).dist_eq_zero_iff.1 h.symm) hxy

theorem cyc_pairs {m : ℕ} (ho : Odd (m + 3)) (a b : Fin (m + 3)) (hab : a ≠ b) :
    Resolves (SimpleGraph.cycleGraph (m + 3)) {a, b} := by
  intro x y hxy
  by_contra hne
  push Not at hne
  have ha := cyc_eq ho hxy (hne a (Or.inl rfl))
  have hb := cyc_eq ho hxy (hne b (Or.inr rfl))
  exact hab (double_inj ho (ha.symm.trans hb))

theorem cyc_even {m : ℕ} (he : ¬ Odd (m + 3)) :
    ∃ a b : Fin (m + 3), a ≠ b ∧ ¬ Resolves (SimpleGraph.cycleGraph (m + 3)) {a, b} := by
  have he := Nat.not_odd_iff_even.1 he
  obtain ⟨k, hk⟩ := he
  let h : Fin (m + 3) := ⟨k, by omega⟩
  have hh : h + h = 0 := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_zero]
    change (k + k) % (m + 3) = 0
    rw [← hk, Nat.mod_self]
  refine ⟨0, h, fun e => ?_, fun hR => ?_⟩
  · have := congrArg Fin.val e
    rw [Fin.val_zero] at this
    change 0 = k at this
    omega
  · have hne : (1 : Fin (m + 3)) ≠ 0 - 1 := by
      have := succ_ne_pred (0 : Fin (m + 3)); rwa [zero_add] at this
    obtain ⟨s, hs, hd⟩ := hR 1 (0 - 1) hne
    have z : s + s = 0 := by
      rcases hs with rfl | rfl
      · rw [add_zero]
      · exact hh
    have := reflect_dist s 1
    rw [z] at this
    exact hd this.symm

theorem cyc_single {m : ℕ} (s : Fin (m + 3)) : ¬ Resolves (SimpleGraph.cycleGraph (m + 3)) {s} := by
  intro h
  exact succ_ne_pred s (single_inj h ((dist_one (adj_succ s)).trans (dist_one (adj_pred s)).symm))

theorem res_iso {W : Type*} {H : SimpleGraph W} (e : H ≃g G) {A : Set W} (h : Resolves H A) :
    Resolves G (e '' A) := by
  intro x y hxy
  obtain ⟨s, hs, hd⟩ := h (e.symm x) (e.symm y) fun h => hxy (e.symm.injective h)
  refine ⟨e s, ⟨s, hs, rfl⟩, ?_⟩
  have k : ∀ z, G.dist (e s) z = H.dist s (e.symm z) := fun z => by
    have := SimpleGraph.Iso.dist_eq e s (e.symm z)
    rwa [e.apply_symm_apply] at this
  rw [k, k]; exact hd

theorem exists_cycle_iso [Fintype V] (hG : G.Connected) (hd : Deg2 G)
    (h2 : ∀ v, ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) :
    ∃ m, Fintype.card V = m + 3 ∧ Nonempty (SimpleGraph.cycleGraph (m + 3) ≃g G) := by
  classical
  have := hG.nonempty
  have hdeg : ∀ v, 2 ≤ G.degree v := by
    intro v
    obtain ⟨a, b, hab, ha, hb⟩ := h2 v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← card_pair hab]
    refine card_le_card fun x hx => ?_
    rw [SimpleGraph.mem_neighborFinset]
    rcases mem_insert.1 hx with rfl | hx
    · exact ha
    · rw [mem_singleton.1 hx]; exact hb
  have hcyc : ∃ (v : V) (c : G.Walk v v), c.IsCycle := by
    by_contra hno
    push Not at hno
    have hT : G.IsTree := { hG with isAcyclic := fun v c => hno v c }
    have h1 := hT.card_edgeFinset
    have h2 := G.sum_degrees_eq_twice_card_edges
    have h3 : ∑ _v : V, 2 ≤ ∑ v, G.degree v := sum_le_sum fun v _ => hdeg v
    rw [sum_const, card_univ, smul_eq_mul] at h3
    omega
  obtain ⟨v, c, hc⟩ := hcyc
  have h3 := hc.three_le_length
  obtain ⟨f⟩ := (SimpleGraph.cycleGraph_isContained_iff (G := G) (n := c.length) (by omega)).2
    ⟨v, c, hc, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, c.length = m + 3 := ⟨c.length - 3, by omega⟩
  rw [hm] at f
  have fadj : ∀ {i j}, (SimpleGraph.cycleGraph (m + 3)).Adj i j → G.Adj (f.toHom i) (f.toHom j) :=
    fun h => f.toHom.map_adj h
  have finj : Function.Injective f.toHom := f.injective'
  have closed : ∀ i y, G.Adj (f.toHom i) y →
      ∃ j, (SimpleGraph.cycleGraph (m + 3)).Adj i j ∧ f.toHom j = y := by
    intro i y hy
    rcases hd _ _ _ _ (fadj (adj_succ i)) (fadj (adj_pred i)) hy with h | h | h
    · exact absurd (finj h) (succ_ne_pred i)
    · exact ⟨_, adj_pred i, h⟩
    · exact ⟨_, adj_succ i, h⟩
  have walk : ∀ {x y : V} (_ : G.Walk x y), (∃ i, f.toHom i = x) → ∃ j, f.toHom j = y := by
    intro x y p
    induction p with
    | nil => exact id
    | cons h _ ih =>
      rintro ⟨i, rfl⟩
      obtain ⟨j, _, hj⟩ := closed i _ h
      exact ih ⟨j, hj⟩
  have surj : Function.Surjective f.toHom := fun y =>
    let ⟨p⟩ := hG.preconnected (f.toHom 0) y
    walk p ⟨0, rfl⟩
  refine ⟨m, ?_, ⟨⟨Equiv.ofBijective f.toHom ⟨finj, surj⟩, ?_⟩⟩⟩
  · rw [← Fintype.card_of_bijective ⟨finj, surj⟩, Fintype.card_fin]
  · intro i j
    refine ⟨fun h => ?_, fun h => fadj h⟩
    obtain ⟨j', h1, h2⟩ := closed i _ h
    rwa [← finj h2]

end

/-- **The minimum.** Every connected graph on `n ≥ 4` vertices has `Var(M) ≥ n/(n-1)^2`, with
equality exactly for the odd cycle. -/
theorem min_variance {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (hn : 4 ≤ Fintype.card V) :
    (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) ^ 2 ≤ variance G ∧
    (variance G = (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) ^ 2 ↔
      Odd (Fintype.card V) ∧ Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V))) := by
  classical
  have := hG.nonempty
  -- properties of an odd cycle, transported to `G`
  have back : Odd (Fintype.card V) ∧ Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V)) →
      (∀ u v, u ≠ v → Resolves G {u, v}) ∧ ∀ v, ¬ Resolves G {v} := by
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 3 := ⟨Fintype.card V - 3, by omega⟩
    rw [hm]
    rintro ⟨ho, ⟨e⟩⟩
    refine ⟨fun u v huv => ?_, fun v hv => ?_⟩
    · have := res_iso e.symm (cyc_pairs ho (e u) (e v) fun h => huv (e.injective h))
      rwa [Set.image_pair, e.symm_apply_apply, e.symm_apply_apply] at this
    · have := res_iso e hv
      rw [Set.image_singleton] at this
      exact cyc_single _ this
  have hn4 : (4 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have strict : (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) ^ 2 < variance G →
      ¬ (Odd (Fintype.card V) ∧ Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V))) →
      (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) ^ 2 ≤ variance G ∧
      (variance G = (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) ^ 2 ↔
        Odd (Fintype.card V) ∧ Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V))) :=
    fun h h' => ⟨h.le, fun e => absurd e h.ne', fun e => absurd e h'⟩
  by_cases h2 : ∀ u v, u ≠ v → Resolves G {u, v}
  · by_cases h1 : ∃ v, Resolves G {v}
    · obtain ⟨v, hv⟩ := h1
      refine strict ?_ fun h => (back h).2 v hv
      rw [var_exact G (by omega) h2 _ rfl]
      obtain ⟨a, b, hab, ha, hb⟩ := path_two hG hv hn
      set w := Nat.card {v // ¬ Resolves G {v}} with hw
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hw
      have w2 : 2 ≤ w := by
        rw [hw, ← card_pair hab]
        refine card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, ?_⟩
        rcases mem_insert.1 hx with rfl | hx
        · exact ha
        · rw [mem_singleton.1 hx]; exact hb
      have wn : w < Fintype.card V := by
        rw [hw]
        exact card_lt_univ_of_notMem (x := v) fun h => (mem_filter.1 h).2 hv
      have w2' : (2 : ℝ) ≤ w := by exact_mod_cast w2
      have wn' : (w : ℝ) < Fintype.card V := by exact_mod_cast wn
      have hp : 0 < (Fintype.card V : ℝ) - 1 := by linarith
      apply div_lt_div_of_pos_right _ (by positivity)
      nlinarith [mul_pos (show (0 : ℝ) < w - 1 by linarith) (sub_pos.2 wn')]
    · push Not at h1
      have hw : Fintype.card V = Nat.card {v // ¬ Resolves G {v}} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype, filter_true_of_mem fun v _ => h1 v,
          card_univ]
      have e := var_exact G (by omega) h2 _ hw
      rw [add_sub_cancel_left, mul_one] at e
      refine ⟨e.ge, fun _ => ?_, fun _ => e⟩
      have hd := deg2_of_pairs hG h2
      obtain ⟨m, hm, ⟨f⟩⟩ := exists_cycle_iso hG hd fun v => by
        by_contra hno
        push Not at hno
        refine h1 v fun x y hxy => ⟨v, rfl, fun h => hxy ?_⟩
        exact level1 hG hd v (fun a b ha hb => by
          by_contra hab; exact hno a b hab ha hb) _ x y rfl h.symm
      rw [hm]
      refine ⟨?_, ⟨f.symm⟩⟩
      by_contra ho
      obtain ⟨a, b, hab, hr⟩ := cyc_even ho
      refine hr ?_
      have := res_iso f.symm (h2 (f a) (f b) fun h => hab (f.injective h))
      rwa [Set.image_pair, f.symm_apply_apply, f.symm_apply_apply] at this
  · have h1 : ∀ v, ¬ Resolves G {v} := fun v hv => h2 fun a b hab => path_pairs hG hv a b hab
    refine strict ?_ fun h => h2 (back h).1
    push Not at h2
    obtain ⟨u, v, huv, hr⟩ := h2
    exact var_gt G hG (by omega) h1 huv hr

/-! ## Graphs with a vertex of degree at least three: many pairs fail to resolve -/

section pairs
variable {V : Type*} {G : SimpleGraph V}

/-- `v` is exceptional for `a`: every vertex `c` closer to `a` than `v` (including `a`) resolves `G`
together with `v`. -/
def Exc (G : SimpleGraph V) (a v : V) : Prop :=
  v ≠ a ∧ ∀ c, G.dist a c < G.dist a v → Resolves G {c, v}

variable {a v t : V}

theorem Exc.pos (hG : G.Connected) (hv : Exc G a v) : 0 < G.dist a v := hG.pos_dist_of_ne hv.1.symm

theorem Exc.good (hv : Exc G a v) {c p q : V} (hc : G.dist a c < G.dist a v)
    (h1 : G.dist c p = G.dist c q) (h2 : G.dist v p = G.dist v q) : p = q := by
  by_contra h
  obtain ⟨s, hs, hd⟩ := hv.2 c hc p q h
  rcases hs with rfl | hs
  · exact hd h1
  · rw [Set.mem_singleton_iff.1 hs] at hd; exact hd h2

theorem Exc.coord (hG : G.Connected) (hv : Exc G a v) {p q : V}
    (h1 : G.dist a p = G.dist a q) (h2 : G.dist v p = G.dist v q) : p = q :=
  hv.good (c := a) (by rw [SimpleGraph.dist_self]; exact hv.pos hG) h1 h2

theorem Exc.nbr (hv : Exc G a v) {c p q : V} (hc : G.dist a c < G.dist a v)
    (h1 : G.Adj c p) (h2 : G.Adj c q) (h : G.dist v p = G.dist v q) : p = q :=
  hv.good hc ((dist_one h1).trans (dist_one h2).symm) h

theorem adj_le (hG : G.Connected) (s : V) {p q : V} (h : G.Adj p q) :
    G.dist s p ≤ G.dist s q + 1 ∧ G.dist s q ≤ G.dist s p + 1 := by
  have t1 : G.dist s p ≤ G.dist s q + G.dist q p := hG.dist_triangle
  have t2 : G.dist s q ≤ G.dist s p + G.dist p q := hG.dist_triangle
  rw [dist_one h.symm] at t1
  rw [dist_one h] at t2
  exact ⟨t1, t2⟩

theorem tri (hG : G.Connected) (a v p : V) : G.dist a v ≤ G.dist a p + G.dist v p := by
  have h : G.dist a v ≤ G.dist a p + G.dist p v := hG.dist_triangle
  rwa [SimpleGraph.dist_comm (u := p) (v := v)] at h

theorem tri' (hG : G.Connected) (s p q : V) : G.dist s p ≤ G.dist p q + G.dist s q := by
  have h : G.dist s p ≤ G.dist s q + G.dist q p := hG.dist_triangle
  rw [SimpleGraph.dist_comm (u := q) (v := p)] at h
  omega

/-- the vertices with `g + f = D` -/
def OnV (G : SimpleGraph V) (a v p : V) : Prop := G.dist a p + G.dist v p = G.dist a v
/-- the vertices with `g + f = D + 1` -/
def OnW (G : SimpleGraph V) (a v p : V) : Prop := G.dist a p + G.dist v p = G.dist a v + 1

theorem exV (hG : G.Connected) (a v : V) (i : ℕ) (hi : i ≤ G.dist a v) :
    ∃ p, G.dist a p = i ∧ OnV G a v p := by
  obtain ⟨z, h1, h2⟩ := down hG a v (G.dist a v - i) (by omega)
  have := tri hG a v z
  rw [SimpleGraph.dist_comm] at h2
  exact ⟨z, by omega, by unfold OnV; omega⟩

theorem Exc.adjV (hG : G.Connected) (hv : Exc G a v) {p q : V} (h1 : OnV G a v p)
    (h2 : OnV G a v q) (h3 : G.dist a q = G.dist a p + 1) : G.Adj p q := by
  unfold OnV at h1 h2
  obtain ⟨y, hy, dy⟩ := exists_pred hG (show G.dist v p = G.dist v q + 1 by omega)
  have := tri hG a v y
  have := adj_le hG a hy
  have e : y = q := hv.coord hG (by omega) dy
  rw [e] at hy; exact hy.symm

theorem Exc.nbrV (hG : G.Connected) (hv : Exc G a v) {c h : V} (h1 : OnV G a v c)
    (h2 : G.dist a c < G.dist a v) (hadj : G.Adj c h) : G.dist a h ≠ G.dist a c := by
  intro e
  unfold OnV at h1
  have := tri hG a v h
  have := adj_le hG v hadj
  have n1 : G.dist v h ≠ G.dist v c := fun e' => hadj.ne (hv.coord hG e.symm e'.symm)
  rcases Nat.eq_zero_or_pos (G.dist a c) with z | z
  · have z1 := hG.dist_eq_zero_iff.1 z
    have z2 := hG.dist_eq_zero_iff.1 (e.trans z)
    exact hadj.ne (z1.symm.trans z2)
  · obtain ⟨y, hy, dy⟩ := exists_pred hG (show G.dist a c = (G.dist a c - 1) + 1 by omega)
    have := adj_le hG v hy
    have := tri hG a v y
    have : y = h := hv.nbr h2 hy.symm hadj (by omega)
    rw [this] at dy; omega

theorem Exc.nbrV' (hG : G.Connected) (hv : Exc G a v) {c h : V} (h1 : OnV G a v c)
    (h2 : G.dist a c < G.dist a v) (h0 : 1 ≤ G.dist a c) (hadj : G.Adj c h)
    (hg : G.dist a h = G.dist a c + 1) : OnV G a v h ∨ OnW G a v h := by
  unfold OnV OnW at *
  have := tri hG a v h
  have := adj_le hG v hadj
  obtain ⟨y, hy, dy⟩ := exists_pred hG (show G.dist a c = (G.dist a c - 1) + 1 by omega)
  have := adj_le hG v hy
  have := tri hG a v y
  by_cases e : G.dist v h = G.dist v c + 1
  · have : y = h := hv.nbr h2 hy.symm hadj (by omega)
    rw [this] at dy; omega
  · omega

theorem Exc.nxtW (hG : G.Connected) (hv : Exc G a v) {p : V} (h1 : OnW G a v p)
    (h0 : 1 ≤ G.dist a p) (h2 : G.dist a p < G.dist a v) :
    ∃ q, G.Adj p q ∧ G.dist a q = G.dist a p + 1 ∧ OnW G a v q ∧ G.dist v q + 1 = G.dist v p := by
  unfold OnW at *
  obtain ⟨y, hy, dy⟩ := exists_pred hG (show G.dist v p = (G.dist v p - 1) + 1 by omega)
  have := tri hG a v y
  have := adj_le hG a hy
  have n : G.dist a y ≠ G.dist a p := fun e =>
    hv.nbrV hG (c := y) (h := p) (by unfold OnV; omega) (by omega) hy e.symm
  exact ⟨y, hy.symm, by omega, by omega, by omega⟩

theorem Exc.adjW (hG : G.Connected) (hv : Exc G a v) {p q : V} (h1 : OnW G a v p)
    (h0 : 1 ≤ G.dist a p) (h2 : G.dist a p < G.dist a v) (h3 : OnW G a v q)
    (h4 : G.dist a q = G.dist a p + 1) : G.Adj p q := by
  obtain ⟨y, hy, e1, e2, _⟩ := hv.nxtW hG h1 h0 h2
  unfold OnW at *
  have : y = q := hv.coord hG (by omega) (by omega)
  rwa [this] at hy

theorem Exc.distW (hG : G.Connected) (hv : Exc G a v) : ∀ k, ∀ p q, OnW G a v p → OnW G a v q →
    1 ≤ G.dist a p → G.dist a q ≤ G.dist a v → G.dist a q = G.dist a p + k → G.dist p q ≤ k := by
  intro k
  induction k with
  | zero =>
    intro p q hp hq _ _ h
    unfold OnW at hp hq
    have : p = q := hv.coord hG (by omega) (by omega)
    rw [this, SimpleGraph.dist_self]
  | succ k ih =>
    intro p q hp hq h1 h2 h
    obtain ⟨y, hy, e1, e2, _⟩ := hv.nxtW hG hp h1 (by omega)
    have := ih y q e2 hq (by omega) h2 (by omega)
    have t : G.dist p q ≤ G.dist p y + G.dist y q := hG.dist_triangle
    rw [dist_one hy] at t; omega

theorem distV (hG : G.Connected) (hv : Exc G a v) : ∀ k, ∀ p q, OnV G a v p → OnV G a v q →
    G.dist a q = G.dist a p + k → G.dist p q ≤ k := by
  intro k
  induction k with
  | zero =>
    intro p q hp hq h
    unfold OnV at hp hq
    have : p = q := hv.coord hG (by omega) (by omega)
    rw [this, SimpleGraph.dist_self]
  | succ k ih =>
    intro p q hp hq h
    obtain ⟨y, hy, dy⟩ := exV hG a v (G.dist a p + 1) (by unfold OnV at hq; omega)
    have hadj := hv.adjV hG hp dy hy
    have := ih y q dy hq (by omega)
    have t : G.dist p q ≤ G.dist p y + G.dist y q := hG.dist_triangle
    rw [dist_one hadj] at t; omega

theorem Exc.exW (hG : G.Connected) (hv : Exc G a v) {w : V} (h1 : G.dist a w = 1)
    (hw : OnW G a v w) : ∀ j, j < G.dist a v → ∃ p, G.dist a p = j + 1 ∧ OnW G a v p := by
  intro j
  induction j with
  | zero => intro _; exact ⟨w, h1, hw⟩
  | succ j ih =>
    intro hj
    obtain ⟨p, e1, e2⟩ := ih (by omega)
    obtain ⟨q, _, h1, h2, _⟩ := hv.nxtW hG e2 (by omega) (by omega)
    exact ⟨q, by omega, h2⟩

/-- Two exceptional vertices are never entered through the same neighbour of `a`. -/
theorem near_ne (hG : G.Connected) (hv : Exc G a v) (ht : Exc G a t) (hvt : v ≠ t)
    (hDT : G.dist a v ≤ G.dist a t) {x w : V} (hx : G.Adj a x) (h1 : OnV G a v x)
    (h2 : OnV G a t x) (hw : G.Adj a w) (hw1 : OnW G a v w) : False := by
  have gx := dist_one hx
  have gw := dist_one hw
  have Dp := hv.pos hG
  have key : ∀ i, i < G.dist a v → ∀ p, G.dist a p = i + 1 → OnV G a v p → OnV G a t p := by
    intro i
    induction i with
    | zero =>
      intro _ p hp hV
      have : p = x := hv.coord hG (by omega) (by unfold OnV at *; omega)
      rw [this]; exact h2
    | succ i ih =>
      intro hi p hp hV
      obtain ⟨c, hc, cV⟩ := exV hG a v (i + 1) (by omega)
      have cT := ih (by omega) c hc cV
      obtain ⟨p', hp', pT⟩ := exV hG a t (i + 1 + 1) (by omega)
      have adj := ht.adjV hG cT pT (by omega)
      rcases hv.nbrV' hG cV (by omega) (by omega) adj (by omega) with h | h
      · have : p = p' := hv.coord hG (by omega) (by unfold OnV at *; omega)
        rw [this]; exact pT
      · exfalso
        have d := hv.distW hG (i + 1) w p' hw1 h (by omega) (by omega) (by omega)
        have e := tri' hG t w p'
        have := tri hG a t w
        have : w = x := ht.nbr (c := a) (by rw [SimpleGraph.dist_self]; omega) hw hx
          (by unfold OnV at *; omega)
        rw [this] at hw1
        unfold OnV OnW at *; omega
  have vV : OnV G a v v := by unfold OnV; rw [SimpleGraph.dist_self]; omega
  have vT := key (G.dist a v - 1) (by omega) v (by omega) vV
  obtain ⟨q, hq, qW⟩ := hv.exW hG gw hw1 (G.dist a v - 1) (by omega)
  have aq : G.Adj v q := SimpleGraph.dist_eq_one_iff_adj.1 (by unfold OnW at qW; omega)
  have : G.dist t v ≠ 0 := fun h => hvt (hG.dist_eq_zero_iff.1 h).symm
  exact ht.nbrV hG vT (by unfold OnV at vT; omega) aq (by omega)

/-- no vertex has four neighbours -/
def Deg3 (G : SimpleGraph V) : Prop := ∀ c p q r s, G.Adj c p → G.Adj c q → G.Adj c r → G.Adj c s →
  p = q ∨ p = r ∨ p = s ∨ q = r ∨ q = s ∨ r = s

/-- vertices on the geodesics from the second vertex of the `W`-path -/
theorem uniqS (hG : G.Connected) (ht : Exc G a t) {s : V} (hs : OnW G a t s)
    (gs : 1 ≤ G.dist a s) : ∀ k, ∀ o, G.dist s o = k → G.dist t o + k = G.dist t s →
    G.dist a s + k ≤ G.dist a t → G.dist a o = G.dist a s + k := by
  intro k
  induction k with
  | zero => intro o h _ _; rw [hG.dist_eq_zero_iff.1 h]; omega
  | succ k ih =>
    intro o h1 h2 h3
    obtain ⟨o', ho, do'⟩ := exists_pred hG h1
    have := adj_le hG t ho
    have := tri' hG t s o'
    have e := ih o' do' (by omega) (by omega)
    obtain ⟨s', a1, a2, a3, a4⟩ := ht.nxtW hG (p := o') (by unfold OnW at *; omega) (by omega) (by omega)
    have : s' = o := ht.nbr (c := o') (by omega) a1 ho (by omega)
    rw [← this]; omega

/-- If the `W`-path of `v` and that of `t` meet at distance two from `a`, they stay together. -/
theorem claimS (hG : G.Connected) (hv : Exc G a v) (ht : Exc G a t)
    (hDT : G.dist a v ≤ G.dist a t) {w s p z : V} (gw : G.dist a w = 1) (wv : OnW G a v w)
    (gs : G.dist a s = 2) (sW : OnW G a v s) (sS : OnW G a t s)
    (gp : G.dist a p = 1) (hp : G.Adj s p) (Fp : G.dist t s + 1 = G.dist t p)
    (gz : G.dist a z = 1) (hz : G.Adj s z) (zt : OnV G a t z) :
    ∀ j, ∀ i, i ≤ j → i + 2 ≤ G.dist a v → ∀ m, G.dist a m = i + 2 →
      OnW G a v m → OnW G a t m := by
  intro j
  induction j with
  | zero =>
    intro i hi _ m gm mW
    have : m = s := hv.coord hG (by omega) (by unfold OnW at *; omega)
    rw [this]; exact sS
  | succ j ih =>
    intro i hi hiD m gm mW
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · exact ih i (by omega) hiD m gm mW
    obtain rfl : i = j + 1 := by omega
    obtain ⟨m0, gm0, m0W⟩ := hv.exW hG gw wv (j + 1) (by omega)
    have m0S := ih j le_rfl (by omega) m0 gm0 m0W
    have adj := hv.adjW hG m0W (by omega) (by omega) mW (by omega)
    have mF := adj_le hG t adj
    have n1 : G.dist t m ≠ G.dist t m0 + 1 := by
      intro e1
      rcases j with _ | j
      · have e : m0 = s := hv.coord hG (by omega) (by unfold OnW at *; omega)
        rw [e] at adj e1
        have : p = m := ht.nbr (c := s) (by omega) hp adj (by omega)
        rw [this] at gp; omega
      · obtain ⟨m1, gm1, m1W⟩ := hv.exW hG gw wv (j + 1) (by omega)
        have m1S := ih j (by omega) (by omega) m1 gm1 m1W
        have adj1 := hv.adjW hG m1W (by omega) (by omega) m0W (by omega)
        have : m1 = m := ht.nbr (c := m0) (by omega) adj1.symm adj (by unfold OnW at *; omega)
        rw [this] at gm1; omega
    have n2 : G.dist t m ≠ G.dist t m0 := by
      intro e2
      obtain ⟨o, go, oV⟩ := exV hG a t (j + 1) (by omega)
      have d1 := hv.distW hG (j + 1) s m sW mW (by omega) (by omega) (by omega)
      have d1' : G.dist a m ≤ G.dist a s + G.dist s m := hG.dist_triangle
      have d2 := distV hG ht j z o zt oV (by omega)
      have d2' : G.dist s o ≤ G.dist s z + G.dist z o := hG.dist_triangle
      rw [dist_one hz] at d2'
      have d3 := tri' hG t s o
      have d4 : G.dist s o = j + 1 := by
        by_contra hne
        have := uniqS hG ht sS (by omega) (G.dist s o) o rfl
          (by unfold OnV OnW at *; omega) (by unfold OnV OnW at *; omega)
        unfold OnV OnW at *; omega
      have : m = o := ht.good (c := s) (by omega) (by omega) (by unfold OnV OnW at *; omega)
      rw [this] at gm; omega
    unfold OnW at *; omega

theorem ar1 {D T Fq Fv Fm gm d : ℕ} (h1 : gm + Fm = T + 1) (h2 : gm = D - 1 + 1) (h3 : Fv ≤ Fm + 1)
    (h4 : d ≤ D - 2) (h5 : Fq ≤ d + Fv) (h6 : Fq = T + 1) (h7 : 2 ≤ D) : False := by omega

theorem ar2 {T Fx Fy Fp gx gp d j : ℕ} (h1 : Fy ≤ Fp + 1) (h2 : d ≤ j) (h3 : Fx ≤ d + Fy)
    (h4 : gx + Fx = T + 1) (h5 : gx = 1) (h6 : gp + Fp = T + 1) (h7 : gp = j + 1 + 1) :
    Fy = Fp + 1 := by omega

theorem ar3 {T Fk Fq Fp Fr gp gr : ℕ} (h1 : Fk = Fq - 1) (h2 : Fq = Fp) (h3 : gp + Fp = T + 1)
    (h4 : gr + Fr = T) (h5 : gr = gp) : Fk = Fr := by omega

theorem ar4 {D T Fq Fv Fc gc : ℕ} (h1 : ¬ Fq + 1 = Fv) (h2 : ¬ Fq = Fv) (h3 : Fv ≤ Fq + 1)
    (h4 : Fq ≤ Fv + 1) (h5 : D + Fv = T + 1) (h6 : gc + Fc = T + 1) (h7 : gc = D - 1) (h8 : 1 < D) :
    Fq = Fc := by omega

set_option maxHeartbeats 800000 in
/-- The main case analysis: `t` is a farthest exceptional vertex, `x` leads to `v` and is level with
respect to `t`. Then `v` and `t` are adjacent and equally far from `a`. -/
theorem caseA (hG : G.Connected) (h4 : Deg3 G) (hv : Exc G a v) (ht : Exc G a t) (hvt : v ≠ t)
    (hDT : G.dist a v ≤ G.dist a t) {x y z w : V} (hx : G.Adj a x) (hy : G.Adj a y)
    (hz : G.Adj a z) (zt : OnV G a t z) (xt : OnW G a t x) (yt : G.dist t y = G.dist a t + 1)
    (xv : OnV G a v x) (hw : G.Adj a w) (wv : OnW G a v w) (cov : w = y ∨ w = z) :
    G.dist a v = G.dist a t ∧ G.Adj v t ∧ w = z := by
  have gx := dist_one hx
  have gy := dist_one hy
  have gz := dist_one hz
  have gw := dist_one hw
  have Dp := hv.pos hG
  have Ft : G.dist t a = G.dist a t := SimpleGraph.dist_comm
  have tsym : G.dist t t = 0 := SimpleGraph.dist_self
  by_cases hex : ∃ p q, 1 ≤ G.dist a p ∧ G.dist a q = G.dist a p + 1 ∧ OnV G a v p ∧ OnW G a t p ∧
      OnV G a v q ∧ ¬ OnW G a t q
  · exfalso
    obtain ⟨p, q, gp, gq, pV, pS, qV, qS⟩ := hex
    have iD : G.dist a p < G.dist a v := by unfold OnV at qV; omega
    have adjpq := hv.adjV hG pV qV gq
    obtain ⟨s, aps, gs, sS, Fs⟩ := ht.nxtW hG pS gp (by omega)
    have sW : OnW G a v s := by
      rcases hv.nbrV' hG pV iD gp aps gs with h | h
      · exfalso; apply qS
        have : s = q := hv.coord hG (by omega) (by unfold OnV at *; omega)
        rwa [this] at sS
      · exact h
    obtain ⟨j, hj⟩ : ∃ j, G.dist a p = j + 1 := ⟨G.dist a p - 1, by omega⟩
    have ws := hv.distW hG (j + 1) w s wv sW (by omega) (by omega) (by omega)
    have Fw := tri' hG t w s
    have wz : w = z := by
      rcases cov with h | h
      · exfalso; rw [h] at Fw ws; unfold OnW at *; omega
      · exact h
    obtain ⟨r, gr, rW⟩ := hv.exW hG gw wv j (by omega)
    have ars := hv.adjW hG rW (by omega) (by omega) sW (by omega)
    have rT : OnV G a t r := by
      have h1 := tri hG a t r
      have h2 := adj_le hG t ars
      by_contra hne
      have : r = p := ht.coord hG (by omega) (by unfold OnV OnW at *; omega)
      rw [this] at rW; unfold OnV OnW at *; omega
    have rp : r ≠ p := fun e => by rw [e] at rW; unfold OnV OnW at *; omega
    by_cases hD : G.dist a v = G.dist a p + 1
    · -- `q = v`
      have asv : G.Adj s v := (SimpleGraph.dist_eq_one_iff_adj.1 (by unfold OnW at sW; omega)).symm
      by_cases hT : G.dist a v = G.dist a t
      · have ast : G.Adj s t := (SimpleGraph.dist_eq_one_iff_adj.1 (by unfold OnW at sS; omega)).symm
        rcases h4 s p r v t aps.symm ars.symm asv ast with h | h | h | h | h | h
        · exact rp h.symm
        · rw [h] at iD; omega
        · rw [h] at hD; omega
        · rw [h] at gr; omega
        · rw [h] at gr; omega
        · exact hvt h
      · obtain ⟨s2, b1, b2, b3, b4⟩ := ht.nxtW hG sS (by omega) (by omega)
        have := adj_le hG t asv
        by_cases e1 : G.dist t v + 1 = G.dist t s
        · have : s2 = v := ht.nbr (c := s) (by omega) b1 asv (by omega)
          rw [this] at b2; omega
        by_cases e2 : G.dist t v = G.dist t s
        · exact asv.ne (ht.coord hG (by omega) e2.symm)
        · have : p = v := ht.nbr (c := s) (by omega) aps.symm asv (by omega)
          rw [this] at iD; omega
    · obtain ⟨w2, c1, c2, c3, c4⟩ := hv.nxtW hG sW (by omega) (by omega)
      have w2F : G.dist t w2 + 1 = G.dist t s := by
        have := adj_le hG t c1
        by_cases e1 : G.dist t w2 = G.dist t s
        · have : r = w2 := ht.nbr (c := s) (by omega) ars.symm c1 (by unfold OnV OnW at *; omega)
          rw [this] at gr; omega
        by_cases e2 : G.dist t w2 = G.dist t s + 1
        · have : p = w2 := ht.nbr (c := s) (by omega) aps.symm c1 (by omega)
          rw [this] at gs; omega
        omega
      have qF := adj_le hG t adjpq
      have qs : q ≠ s := fun e => by rw [e] at qV; unfold OnV OnW at *; omega
      have q1 : G.dist t q ≠ G.dist t s := fun e =>
        qs (ht.nbr (c := p) (by omega) adjpq aps e)
      rcases j with _ | j
      · -- `p = x`
        have q2 : G.dist t q ≠ G.dist t p := fun e => by
          have pa : G.Adj p a := (SimpleGraph.dist_eq_one_iff_adj.1 (by omega)).symm
          have : q = a := ht.nbr (c := p) (by omega) adjpq pa (by unfold OnW at *; omega)
          rw [this, SimpleGraph.dist_self] at gq; omega
        have q3 : G.dist t q = G.dist a t + 1 := by unfold OnW at *; omega
        have zs : G.Adj s z := by
          have : r = z := ht.coord hG (by omega) (by unfold OnV at *; omega)
          rw [this] at ars; exact ars.symm
        have claim := claimS hG hv ht hDT gw wv (by omega) sW sS (by omega) aps.symm (by omega) gz zs zt
        obtain ⟨m, gm, mW⟩ := hv.exW hG gw wv (G.dist a v - 1) (by omega)
        have mS := claim (G.dist a v - 2) (G.dist a v - 2) le_rfl (by omega) m (by omega) mW
        have avm : G.Adj v m := SimpleGraph.dist_eq_one_iff_adj.1 (by unfold OnW at mW; omega)
        have f1 := adj_le hG t avm
        have vV : OnV G a v v := by unfold OnV; rw [SimpleGraph.dist_self]; omega
        have f2 := distV hG hv (G.dist a v - 2) q v qV vV (by omega)
        have f3 := tri' hG t q v
        exact ar1 mS gm f1.1 f2 f3 q3 (by omega)
      · -- the general case
        obtain ⟨y0, hy0, gy0⟩ := exists_pred hG (show G.dist a p = (j + 1) + 1 by omega)
        have y0V : OnV G a v y0 := by
          have h1 := adj_le hG v hy0
          have h2 := tri hG a v y0
          unfold OnV at *; omega
        have y0F : G.dist t y0 = G.dist t p + 1 :=
          ar2 (adj_le hG t hy0).1 (distV hG hv j x y0 xv y0V (by omega)) (tri' hG t x y0) xt gx pS
            (by omega)
        have q2 : G.dist t q ≠ G.dist t p + 1 := fun e => by
          have : q = y0 := ht.nbr (c := p) (by omega) adjpq hy0.symm (by omega)
          rw [this] at gq; omega
        have q3 : G.dist t q = G.dist t p := by omega
        obtain ⟨k, hk, Fk⟩ := exists_pred hG (show G.dist t q = (G.dist t q - 1) + 1 by
          unfold OnW at *; omega)
        have gk := adj_le hG a hk
        have k1 := hv.nbrV hG qV (by omega) hk.symm
        have apr : ¬ G.Adj p r := fun h => hv.nbrV hG pV iD h (by omega)
        by_cases gk1 : G.dist a k = G.dist a p
        · have : k = r := ht.coord hG (by omega) (ar3 Fk q3 pS rT (by omega))
          rw [this] at hk
          have := adj_le hG v hk
          unfold OnV OnW at *; omega
        · have gk2 : G.dist a k = G.dist a q + 1 := by omega
          rcases hv.nbrV' hG qV (by omega) (by omega) hk.symm gk2 with h | h
          · have d1 : G.dist p k ≤ G.dist p q + G.dist q k := hG.dist_triangle
            rw [dist_one adjpq, dist_one hk.symm] at d1
            have d2 : G.dist a k ≤ G.dist a p + G.dist p k := hG.dist_triangle
            have d3 : G.dist p r ≤ G.dist p s + G.dist s r := hG.dist_triangle
            rw [dist_one aps, dist_one ars.symm] at d3
            have d4 : G.dist p r ≠ 0 := fun h => rp (hG.dist_eq_zero_iff.1 h).symm
            have d5 : G.dist p r ≠ 1 := fun h => apr (SimpleGraph.dist_eq_one_iff_adj.1 h)
            have : k = r := ht.good (c := p) (by omega) (by omega) (ar3 Fk q3 pS rT (by omega))
            rw [this] at gk2; omega
          · have : k = w2 := hv.coord hG (by omega) (by unfold OnV OnW at *; omega)
            rw [this] at Fk; omega
  · have all : ∀ i, i < G.dist a v → ∀ p, G.dist a p = i + 1 → OnV G a v p → OnW G a t p := by
      intro i
      induction i with
      | zero =>
        intro _ p hp hV
        have : p = x := hv.coord hG (by omega) (by unfold OnV at *; omega)
        rw [this]; exact xt
      | succ i ih =>
        intro hi p hp hV
        by_contra hne
        obtain ⟨c, hc, cV⟩ := exV hG a v (i + 1) (by omega)
        exact hex ⟨c, p, by omega, by omega, cV, ih (by omega) c hc cV, hV, hne⟩
    have fv : G.dist v v = 0 := SimpleGraph.dist_self
    have vV : OnV G a v v := by unfold OnV; omega
    have vS := all (G.dist a v - 1) (by omega) v (by omega) vV
    obtain ⟨q, gq, qW⟩ := hv.exW hG gw wv (G.dist a v - 1) (by omega)
    have avq : G.Adj v q := SimpleGraph.dist_eq_one_iff_adj.1 (by unfold OnW at qW; omega)
    by_cases hD : G.dist a v = G.dist a t
    · have avt : G.Adj v t := (SimpleGraph.dist_eq_one_iff_adj.1 (by unfold OnW at vS; omega)).symm
      have fvt := dist_one avt
      have tq : t = q := hv.coord hG (by omega) (by unfold OnW at qW; omega)
      refine ⟨hD, avt, ?_⟩
      rcases cov with h | h
      · exfalso
        have d := hv.distW hG (G.dist a v - 1) w q wv qW (by omega) (by omega) (by omega)
        have e := tri' hG t w q
        rw [← tq] at e d; rw [h] at e d; omega
      · exact h
    · exfalso
      obtain ⟨s', b1, b2, b3, b4⟩ := ht.nxtW hG vS (by omega) (by omega)
      have qF := adj_le hG t avq
      by_cases e1 : G.dist t q + 1 = G.dist t v
      · have : q = s' := ht.nbr (c := v) (by omega) avq b1 (by omega)
        rw [← this] at b2; omega
      by_cases e2 : G.dist t q = G.dist t v
      · exact avq.ne (ht.coord hG (by omega) e2.symm)
      rcases Nat.lt_or_ge 1 (G.dist a v) with h | h
      · obtain ⟨c, gc, cV⟩ := exV hG a v (G.dist a v - 1) (by omega)
        have cS := all (G.dist a v - 2) (by omega) c (by omega) cV
        have acv := hv.adjV hG cV vV (by omega)
        have : q = c := ht.nbr (c := v) (by omega) avq acv.symm (ar4 e1 e2 qF.1 qF.2 vS cS gc h)
        rw [this] at gq; omega
      · have qa : G.Adj q a := (SimpleGraph.dist_eq_one_iff_adj.1 (by omega)).symm
        have : a = v := ht.nbr (c := q) (by omega) qa avq.symm (by unfold OnW at *; omega)
        exact hv.1 this.symm

/-- A third exceptional vertex cannot exist when two of them are adjacent partners. -/
theorem caseB (hG : G.Connected) (hv : Exc G a v) (ht : Exc G a t) {u : V} (hu : Exc G a u)
    (hD : G.dist a v = G.dist a t) (hvt : G.Adj v t) (hut : u ≠ t)
    (hE : G.dist a u ≤ G.dist a v) {x z : V} (hx : G.Adj a x) (hz : G.Adj a z)
    (xv : OnV G a v x) (zv : OnW G a v z) (xu : OnW G a u x) (zu : G.dist u z = G.dist a u + 1) :
    False := by
  have gx := dist_one hx
  have gz := dist_one hz
  have Ep := hu.pos hG
  have key : ∀ j, j < G.dist a u → ∀ m, G.dist a m = j + 1 → OnW G a u m → OnV G a v m := by
    intro j
    induction j with
    | zero =>
      intro _ m gm mW
      have : m = x := hu.coord hG (by omega) (by unfold OnW at *; omega)
      rw [this]; exact xv
    | succ j ih =>
      intro hj m gm mW
      obtain ⟨m0, g0, W0⟩ := hu.exW hG gx xu j (by omega)
      have V0 := ih (by omega) m0 g0 W0
      have adj := hu.adjW hG W0 (by omega) (by omega) mW (by omega)
      rcases hv.nbrV' hG V0 (by omega) (by omega) adj (by omega) with h | h
      · exact h
      · exfalso
        have d := hv.distW hG (j + 1) z m zv h (by omega) (by omega) (by omega)
        have e := tri' hG u z m
        unfold OnW at mW; omega
  obtain ⟨m, gm, mW⟩ := hu.exW hG gx xu (G.dist a u - 1) (by omega)
  have mV := key (G.dist a u - 1) (by omega) m gm mW
  have aum : G.Adj u m := SimpleGraph.dist_eq_one_iff_adj.1 (by unfold OnW at mW; omega)
  rcases Nat.lt_or_ge (G.dist a u) (G.dist a v) with h | h
  · exact hv.nbrV hG mV (by omega) aum.symm (by omega)
  · have : v = m := hG.dist_eq_zero_iff.1 (by unfold OnV at mV; omega)
    rw [← this] at aum
    exact hut (hv.coord hG (by omega) ((dist_one aum.symm).trans (dist_one hvt).symm))

/-- the three neighbours of `a`, seen from an exceptional vertex -/
theorem types (hG : G.Connected) (hv : Exc G a v) {p q r : V} (hp : G.Adj a p) (hq : G.Adj a q)
    (hr : G.Adj a r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (cov : ∀ w, G.Adj a w → w = p ∨ w = q ∨ w = r) :
    ∃ x y z, G.Adj a x ∧ G.Adj a y ∧ G.Adj a z ∧ OnV G a v x ∧ OnW G a v y ∧
      G.dist v z = G.dist a v + 1 ∧ ∀ w, G.Adj a w → w = x ∨ w = y ∨ w = z := by
  have pos : G.dist a a < G.dist a v := by rw [SimpleGraph.dist_self]; exact hv.pos hG
  have n1 : G.dist v p ≠ G.dist v q := fun e => hpq (hv.nbr pos hp hq e)
  have n2 : G.dist v p ≠ G.dist v r := fun e => hpr (hv.nbr pos hp hr e)
  have n3 : G.dist v q ≠ G.dist v r := fun e => hqr (hv.nbr pos hq hr e)
  have a1 := adj_le hG v hp
  have a2 := adj_le hG v hq
  have a3 := adj_le hG v hr
  have g1 := dist_one hp
  have g2 := dist_one hq
  have g3 := dist_one hr
  rw [SimpleGraph.dist_comm (u := v) (v := a)] at a1 a2 a3
  unfold OnV OnW
  have c1 : ∀ w, G.Adj a w → w = p ∨ w = r ∨ w = q := fun w h => by
    rcases cov w h with h | h | h <;> simp [h]
  have c2 : ∀ w, G.Adj a w → w = q ∨ w = p ∨ w = r := fun w h => by
    rcases cov w h with h | h | h <;> simp [h]
  have c3 : ∀ w, G.Adj a w → w = q ∨ w = r ∨ w = p := fun w h => by
    rcases cov w h with h | h | h <;> simp [h]
  have c4 : ∀ w, G.Adj a w → w = r ∨ w = p ∨ w = q := fun w h => by
    rcases cov w h with h | h | h <;> simp [h]
  have c5 : ∀ w, G.Adj a w → w = r ∨ w = q ∨ w = p := fun w h => by
    rcases cov w h with h | h | h <;> simp [h]
  by_cases e1 : G.dist v p + 1 = G.dist a v
  · by_cases e2 : G.dist v q = G.dist a v
    · exact ⟨p, q, r, hp, hq, hr, by omega, by omega, by omega, cov⟩
    · exact ⟨p, r, q, hp, hr, hq, by omega, by omega, by omega, c1⟩
  by_cases e2 : G.dist v q + 1 = G.dist a v
  · by_cases e3 : G.dist v p = G.dist a v
    · exact ⟨q, p, r, hq, hp, hr, by omega, by omega, by omega, c2⟩
    · exact ⟨q, r, p, hq, hr, hp, by omega, by omega, by omega, c3⟩
  · by_cases e3 : G.dist v p = G.dist a v
    · exact ⟨r, p, q, hr, hp, hq, by omega, by omega, by omega, c4⟩
    · exact ⟨r, q, p, hr, hq, hp, by omega, by omega, by omega, c5⟩

theorem no_three' (hG : G.Connected) (h4 : Deg3 G) {u : V} (hv : Exc G a v) (hu : Exc G a u)
    (ht : Exc G a t) (hvt : v ≠ t) (hut : u ≠ t) (huv : u ≠ v) (hDT : G.dist a v ≤ G.dist a t)
    (hET : G.dist a u ≤ G.dist a t) {x y z : V} (hx : G.Adj a x) (hy : G.Adj a y)
    (hz : G.Adj a z) (zt : OnV G a t z) (xt : OnW G a t x) (yt : G.dist t y = G.dist a t + 1)
    (xv : OnV G a v x) (yu : OnV G a u y)
    (Tv : ∃ w, G.Adj a w ∧ OnW G a v w ∧ (w = y ∨ w = z))
    (Tu : (OnW G a u x ∧ G.dist u z = G.dist a u + 1) ∨ (OnW G a u z ∧ G.dist u x = G.dist a u + 1)) :
    False := by
  obtain ⟨w, hw, wv, cov⟩ := Tv
  obtain ⟨hD, avt, wz⟩ := caseA hG h4 hv ht hvt hDT hx hy hz zt xt yt xv hw wv cov
  rw [wz] at wv
  rcases Tu with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact caseB hG hv ht hu hD avt hut (by omega) hx hz xv wv h1 h2
  · exact caseB hG ht hv hu hD.symm avt.symm huv (by omega) hz hx zt xt h1 h2

theorem no_three_max (hG : G.Connected) (h4 : Deg3 G) {u : V} (hv : Exc G a v) (hu : Exc G a u)
    (ht : Exc G a t) (hvt : v ≠ t) (hut : u ≠ t) (huv : u ≠ v) (hDT : G.dist a v ≤ G.dist a t)
    (hET : G.dist a u ≤ G.dist a t) {p q r : V} (hp : G.Adj a p) (hq : G.Adj a q)
    (hr : G.Adj a r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (cov : ∀ w, G.Adj a w → w = p ∨ w = q ∨ w = r) : False := by
  obtain ⟨z, x, y, hz, hx, hy, zt, xt, yt, ct⟩ := types hG ht hp hq hr hpq hpr hqr cov
  obtain ⟨x1, y1, z1, hx1, hy1, hz1, xv, yv, zv, _⟩ := types hG hv hp hq hr hpq hpr hqr cov
  obtain ⟨x2, y2, z2, hx2, hy2, hz2, xu, yu, zu, _⟩ := types hG hu hp hq hr hpq hpr hqr cov
  have near1 : x1 ≠ z := fun e => near_ne hG hv ht hvt hDT hx1 xv (by rw [e]; exact zt) hy1 yv
  have near2 : x2 ≠ z := fun e => near_ne hG hu ht hut hET hx2 xu (by rw [e]; exact zt) hy2 yu
  have near3 : x1 ≠ x2 := fun e => by
    rcases le_total (G.dist a v) (G.dist a u) with h | h
    · exact near_ne hG hv hu huv.symm h hx1 xv (by rw [e]; exact xu) hy1 yv
    · exact near_ne hG hu hv huv h hx2 xu (by rw [← e]; exact xv) hy2 yu
  -- helper: levels are different
  have lv : ∀ {s : V} {i j k : V}, G.Adj a i → G.Adj a j → OnV G a s i → OnW G a s j → i ≠ j := by
    intro s i j k _ _ h1 h2 e
    rw [e] at h1; unfold OnV OnW at *; omega
  have lz : ∀ {s i j : V}, G.Adj a i → (OnV G a s i ∨ OnW G a s i) → G.dist s j = G.dist a s + 1 →
      i ≠ j := by
    intro s i j hi h1 h2 e
    have := dist_one hi
    rw [e] at h1 this; unfold OnV OnW at *; omega
  have a1 := lv (k := a) hx1 hy1 xv yv
  have a2 := lz hx1 (Or.inl xv) zv
  have a3 := lz hy1 (Or.inr yv) zv
  have b1 := lv (k := a) hx2 hy2 xu yu
  have b2 := lz hx2 (Or.inl xu) zu
  have b3 := lz hy2 (Or.inr yu) zu
  rcases ct x1 hx1 with h | h | h
  · exact near1 h
  · -- `x1 = x`, hence `x2 = y`
    rcases ct x2 hx2 with h' | h' | h'
    · exact near2 h'
    · exact near3 (h.trans h'.symm)
    · refine no_three' hG h4 hv hu ht hvt hut huv hDT hET hx hy hz zt xt yt (h ▸ xv) (h' ▸ xu)
        ⟨y1, hy1, yv, ?_⟩ ?_
      · rcases ct y1 hy1 with e | e | e
        · exact Or.inr e
        · exact absurd (h.trans e.symm) a1
        · exact Or.inl e
      · rcases ct y2 hy2 with e | e | e
        · right
          refine ⟨e ▸ yu, ?_⟩
          rcases ct z2 hz2 with e' | e' | e'
          · exact absurd (e.trans e'.symm) b3
          · exact e' ▸ zu
          · exact absurd (h'.trans e'.symm) b2
        · left
          refine ⟨e ▸ yu, ?_⟩
          rcases ct z2 hz2 with e' | e' | e'
          · exact e' ▸ zu
          · exact absurd (e.trans e'.symm) b3
          · exact absurd (h'.trans e'.symm) b2
        · exact absurd (h'.trans e.symm) b1
  · -- `x1 = y`, hence `x2 = x`
    rcases ct x2 hx2 with h' | h' | h'
    · exact near2 h'
    · refine no_three' hG h4 hu hv ht hut hvt huv.symm hET hDT hx hy hz zt xt yt (h' ▸ xu) (h ▸ xv)
        ⟨y2, hy2, yu, ?_⟩ ?_
      · rcases ct y2 hy2 with e | e | e
        · exact Or.inr e
        · exact absurd (h'.trans e.symm) b1
        · exact Or.inl e
      · rcases ct y1 hy1 with e | e | e
        · right
          refine ⟨e ▸ yv, ?_⟩
          rcases ct z1 hz1 with e' | e' | e'
          · exact absurd (e.trans e'.symm) a3
          · exact e' ▸ zv
          · exact absurd (h.trans e'.symm) a2
        · left
          refine ⟨e ▸ yv, ?_⟩
          rcases ct z1 hz1 with e' | e' | e'
          · exact e' ▸ zv
          · exact absurd (e.trans e'.symm) a3
          · exact absurd (h.trans e'.symm) a2
        · exact absurd (h.trans e.symm) a1
    · exact near3 (h.trans h'.symm)

/-- There are at most two exceptional vertices. -/
theorem no_three (hG : G.Connected) (h4 : Deg3 G) {v1 v2 v3 : V} (h1 : Exc G a v1)
    (h2 : Exc G a v2) (h3 : Exc G a v3) (n12 : v1 ≠ v2) (n13 : v1 ≠ v3) (n23 : v2 ≠ v3)
    {p q r : V} (hp : G.Adj a p) (hq : G.Adj a q)
    (hr : G.Adj a r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : False := by
  have cov : ∀ w, G.Adj a w → w = p ∨ w = q ∨ w = r := by
    intro w hw
    rcases h4 a w p q r hw hp hq hr with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd h hpq
    · exact absurd h hpr
    · exact absurd h hqr
  rcases le_total (G.dist a v1) (G.dist a v2) with h | h
  · rcases le_total (G.dist a v2) (G.dist a v3) with h' | h'
    · exact no_three_max hG h4 h1 h2 h3 n13 n23 n12.symm (by omega) h' hp hq hr hpq hpr hqr cov
    · exact no_three_max hG h4 h1 h3 h2 n12 n23.symm n13.symm h h' hp hq hr hpq hpr hqr cov
  · rcases le_total (G.dist a v1) (G.dist a v3) with h' | h'
    · exact no_three_max hG h4 h1 h2 h3 n13 n23 n12.symm h' (by omega) hp hq hr hpq hpr hqr cov
    · exact no_three_max hG h4 h2 h3 h1 n12.symm n13.symm n23.symm h h' hp hq hr hpq hpr hqr cov

/-- A vertex with four neighbours has no exceptional vertex at all. -/
theorem no_exc_of_four (hG : G.Connected) {p q r s : V} (hp : G.Adj a p) (hq : G.Adj a q)
    (hr : G.Adj a r) (hs : G.Adj a s) (h1 : p ≠ q) (h2 : p ≠ r) (h3 : p ≠ s) (h4 : q ≠ r)
    (h5 : q ≠ s) (h6 : r ≠ s) (hv : Exc G a v) : False := by
  have pos : G.dist a a < G.dist a v := by rw [SimpleGraph.dist_self]; exact hv.pos hG
  have e1 : G.dist v p ≠ G.dist v q := fun e => h1 (hv.nbr pos hp hq e)
  have e2 : G.dist v p ≠ G.dist v r := fun e => h2 (hv.nbr pos hp hr e)
  have e3 : G.dist v p ≠ G.dist v s := fun e => h3 (hv.nbr pos hp hs e)
  have e4 : G.dist v q ≠ G.dist v r := fun e => h4 (hv.nbr pos hq hr e)
  have e5 : G.dist v q ≠ G.dist v s := fun e => h5 (hv.nbr pos hq hs e)
  have e6 : G.dist v r ≠ G.dist v s := fun e => h6 (hv.nbr pos hr hs e)
  have a1 := adj_le hG v hp
  have a2 := adj_le hG v hq
  have a3 := adj_le hG v hr
  have a4 := adj_le hG v hs
  omega

/-- number of ordered pairs of distinct vertices that do not resolve `G` -/
noncomputable def badPairs (G : SimpleGraph V) : ℕ :=
  Nat.card {p : V × V // p.1 ≠ p.2 ∧ ¬ Resolves G {p.1, p.2}}

/-- **Many bad pairs.** A connected graph with a vertex of degree at least three has at least
`n - 3` unordered pairs of vertices that do not resolve it. -/
theorem badPairs_ge [Fintype V] (hG : G.Connected) (hd : ¬ Deg2 G) :
    2 * Fintype.card V ≤ badPairs G + 6 := by
  classical
  -- choose the centre
  obtain ⟨a, h2⟩ : ∃ a, ((univ : Finset V).filter fun v => Exc G a v).card ≤ 2 := by
    by_cases h4 : Deg3 G
    · unfold Deg2 at hd
      push Not at hd
      obtain ⟨a, p, q, r, hp, hq, hr, n1, n2, n3⟩ := hd
      refine ⟨a, ?_⟩
      by_contra hc
      obtain ⟨v1, m1, v2, m2, v3, m3, n12, n13, n23⟩ := two_lt_card.1 (not_le.1 hc)
      exact no_three hG h4 (mem_filter.1 m1).2 (mem_filter.1 m2).2 (mem_filter.1 m3).2 n12 n13 n23
        hp hq hr n1 n3 n2
    · unfold Deg3 at h4
      push Not at h4
      obtain ⟨a, p, q, r, s, hp, hq, hr, hs, n1, n2, n3, n4, n5, n6⟩ := h4
      refine ⟨a, ?_⟩
      rw [filter_eq_empty_iff.2 fun v _ h => no_exc_of_four hG hp hq hr hs n1 n2 n3 n4 n5 n6 h]
      simp
  set X := (univ : Finset V).filter fun v => Exc G a v with hX
  set Y := (univ : Finset V).filter fun v => v ≠ a ∧ ¬ Exc G a v with hY
  have hcard : Fintype.card V ≤ Y.card + 3 := by
    have : (univ : Finset V) ⊆ insert a (X ∪ Y) := by
      intro v _
      by_cases h : v = a
      · rw [h]; exact mem_insert_self _ _
      · refine mem_insert_of_mem (mem_union.2 ?_)
        by_cases h' : Exc G a v
        · exact Or.inl (mem_filter.2 ⟨mem_univ _, h'⟩)
        · exact Or.inr (mem_filter.2 ⟨mem_univ _, h, h'⟩)
    have := card_le_card this
    rw [card_univ] at this
    have h1 := card_insert_le a (X ∪ Y)
    have h3 := card_union_le X Y
    omega
  have hc : ∀ v, ∃ c, v ∈ Y → G.dist a c < G.dist a v ∧ ¬ Resolves G {c, v} := by
    intro v
    by_cases h : v ∈ Y
    · obtain ⟨h1, h3⟩ := (mem_filter.1 h).2
      unfold Exc at h3
      push Not at h3
      obtain ⟨c, h5, h6⟩ := h3 h1
      exact ⟨c, fun _ => ⟨h5, h6⟩⟩
    · exact ⟨v, fun h' => absurd h' h⟩
  choose c hc using hc
  have hb : badPairs G = ((univ : Finset (V × V)).filter fun p : V × V =>
      p.1 ≠ p.2 ∧ ¬ Resolves G {p.1, p.2}).card := by
    unfold badPairs; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have sub : Y.image (fun v => (c v, v)) ∪ Y.image (fun v => (v, c v)) ⊆
      (univ : Finset (V × V)).filter fun p : V × V => p.1 ≠ p.2 ∧ ¬ Resolves G {p.1, p.2} := by
    intro p hp
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases mem_union.1 hp with h | h
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 h
      refine ⟨fun e => ?_, (hc v hv).2⟩
      have := (hc v hv).1
      simp only at e
      rw [e] at this; omega
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 h
      refine ⟨fun e => ?_, ?_⟩
      · have := (hc v hv).1
        simp only at e
        rw [← e] at this; omega
      · simp only; rw [Set.pair_comm]; exact (hc v hv).2
  have disj : Disjoint (Y.image fun v => (c v, v)) (Y.image fun v => (v, c v)) := by
    rw [disjoint_left]
    intro p h1 h3
    obtain ⟨v, hv, rfl⟩ := mem_image.1 h1
    obtain ⟨w, hw, e⟩ := mem_image.1 h3
    have e1 : w = c v := congrArg Prod.fst e
    have e2 : c w = v := congrArg Prod.snd e
    have k1 := (hc v hv).1
    have k2 := (hc w hw).1
    rw [e2, e1] at k2; omega
  have := card_le_card sub
  rw [card_union_of_disjoint disj, card_image_of_injective _ fun v w h => congrArg Prod.snd h,
    card_image_of_injective _ fun v w h => congrArg Prod.fst h, ← hb] at this
  omega

end pairs

/-! ## Even orders -/

section even
variable {V : Type*} [Fintype V]

/-- `P(M > t)` for the first time `M` at which the set of drawn vertices has property `P` -/
noncomputable def survP (P : Set V → Prop) (t : ℕ) : ℝ :=
  (cnt (fun A => ¬ P A) t : ℝ) / (Fintype.card V : ℝ) ^ t

/-- the variance of this time -/
noncomputable def varP (P : Set V → Prop) : ℝ :=
  ∑' t : ℕ, (2 * (t : ℝ) + 1) * survP P t - (∑' t : ℕ, survP P t) ^ 2

theorem variance_eq (G : SimpleGraph V) : variance G = varP (Resolves G) := by
  have h : surv G = survP (Resolves G) := funext (surv_eq G)
  unfold variance mean varP
  rw [h]

/-- number of ordered pairs of distinct vertices without property `P` -/
noncomputable def badP (P : Set V → Prop) : ℕ :=
  Nat.card {p : V × V // p.1 ≠ p.2 ∧ ¬ P {p.1, p.2}}

theorem survP_nonneg (P : Set V → Prop) (t : ℕ) : 0 ≤ survP P t := by unfold survP; positivity

theorem survP_le_one [Nonempty V] (P : Set V → Prop) (t : ℕ) : survP P t ≤ 1 := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  unfold survP
  rw [div_le_one (by positivity)]
  have := cnt_add P t
  have h : cnt (fun A => ¬ P A) t ≤ Fintype.card V ^ t := by omega
  exact_mod_cast h

theorem survP_eq_one [Nonempty V] (P : Set V → Prop) (t : ℕ)
    (h : ∀ f : Fin t → V, ¬ P (Set.range f)) : survP P t = 1 := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have z : cnt P t = 0 := by
    classical
    unfold cnt
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun f _ => h f
  have e : cnt (fun A => ¬ P A) t = Fintype.card V ^ t := by
    have := cnt_add P t
    omega
  unfold survP
  rw [e, Nat.cast_pow]
  exact div_self (by positivity)

theorem summable_survP [Nonempty V] (P : Set V → Prop) (mono : ∀ A B, A ⊆ B → P A → P B)
    (full : P Set.univ) :
    Summable (fun t : ℕ => survP P t) ∧ Summable (fun t : ℕ => (2 * (t : ℝ) + 1) * survP P t) := by
  classical
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have hnR : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn1
  have q0 : 0 ≤ 1 - 1 / (Fintype.card V : ℝ) := by
    rw [sub_nonneg, div_le_one hnR]; exact_mod_cast hn1
  have q1 : 1 - 1 / (Fintype.card V : ℝ) < 1 := by
    have : 0 < 1 / (Fintype.card V : ℝ) := by positivity
    linarith
  refine summable_of_geom _ (Fintype.card V) _ q0 q1 (survP_nonneg P) fun t => ?_
  have sub : (univ.filter fun f : Fin t → V => ¬ P (Set.range f)) ⊆
      univ.biUnion fun x : V => univ.filter fun f : Fin t → V => ∀ a, f a ∉ ({x} : Finset V) := by
    intro f hf
    have hf := (mem_filter.1 hf).2
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_singleton]
    by_contra hno
    push Not at hno
    exact hf (mono _ _ (fun x _ => hno x) full)
  have hcard : (cnt (fun A => ¬ P A) t : ℝ) ≤
      Fintype.card V * ((Fintype.card V : ℝ) - 1) ^ t := by
    have h : cnt (fun A => ¬ P A) t ≤ Fintype.card V * (Fintype.card V - 1) ^ t := by
      unfold cnt
      refine le_trans (le_of_eq (by congr!)) ((card_le_card sub).trans
        (card_biUnion_le.trans (le_of_eq ?_)))
      simp only [avoid_card, card_singleton, sum_const, card_univ, smul_eq_mul]
    calc _ ≤ ((Fintype.card V * (Fintype.card V - 1) ^ t : ℕ) : ℝ) := by exact_mod_cast h
      _ = _ := by push_cast [hn1]; ring
  unfold survP
  rw [div_le_iff₀ (by positivity), mul_assoc, ← mul_pow]
  refine hcard.trans (le_of_eq ?_)
  congr 2; field_simp

open Classical in
/-- number of sequences of length `t` that together with `S` do not have property `P` -/
noncomputable def hh (P : Set V → Prop) (S : Set V) (t : ℕ) : ℝ :=
  ∑ f : Fin t → V, if ¬ P (S ∪ Set.range f) then (1 : ℝ) else 0

theorem hh_nonneg (P : Set V → Prop) (S : Set V) (t : ℕ) : 0 ≤ hh P S t :=
  sum_nonneg fun f _ => by split_ifs <;> norm_num

theorem hh_succ (P : Set V → Prop) (S : Set V) (t : ℕ) :
    hh P S (t + 1) = ∑ v, hh P (insert v S) t := by
  classical
  unfold hh
  rw [← (Fin.consEquiv fun _ : Fin (t + 1) => V).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => sum_congr rfl fun g _ => ?_
  have e : S ∪ Set.range ((Fin.consEquiv fun _ : Fin (t + 1) => V) (v, g)) =
      insert v S ∪ Set.range g := by
    have : Set.range ((Fin.consEquiv fun _ : Fin (t + 1) => V) (v, g)) = insert v (Set.range g) :=
      Fin.range_cons v g
    rw [this, Set.union_insert, Set.insert_union]
  rw [e]

theorem hh_good (P : Set V → Prop) (mono : ∀ A B, A ⊆ B → P A → P B) {S : Set V} (h : P S) (t : ℕ) :
    hh P S t = 0 := by
  unfold hh
  refine sum_eq_zero fun f _ => ?_
  rw [ite_eq_right]
  exact not_not.2 (mono _ _ Set.subset_union_left h)

theorem hh_le (P : Set V → Prop) (S : Set V) (t : ℕ) : hh P S t ≤ (Fintype.card V : ℝ) ^ t := by
  classical
  unfold hh
  calc _ ≤ ∑ _f : Fin t → V, (1 : ℝ) := sum_le_sum fun f _ => by split_ifs <;> norm_num
    _ = _ := by simp

theorem hh_zero (P : Set V → Prop) {S : Set V} (h : ¬ P S) : hh P S 0 = 1 := by
  unfold hh
  rw [Fintype.sum_unique, Set.range_eq_empty, Set.union_empty, ite_eq_left h]

theorem survP_hh [Nonempty V] (P : Set V → Prop) (t : ℕ) :
    survP P t = hh P ∅ t / (Fintype.card V : ℝ) ^ t := by
  classical
  unfold survP
  congr 1
  unfold hh cnt
  rw [← sum_boole]
  refine sum_congr rfl fun f _ => ?_
  rw [Set.empty_union]
  congr

open Classical in
/-- number of sequences of length `t + 2` that do not resolve and start with two distinct vertices -/
noncomputable def uu (P : Set V → Prop) (t : ℕ) : ℝ :=
  ∑ a, ∑ b ∈ univ.erase a, hh P {b, a} t

theorem uu_step (P : Set V → Prop) (t : ℕ) :
    hh P ∅ (t + 1 + 1) = hh P ∅ (t + 1) + uu P t := by
  classical
  rw [hh_succ, hh_succ P ∅ t]
  unfold uu
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [hh_succ, ← add_sum_erase univ _ (mem_univ a)]
  congr 1
  · rw [Set.insert_eq_of_mem (Set.mem_insert a ∅)]
  · refine sum_congr rfl fun b _ => ?_
    rw [insert_empty_eq]

theorem hh_pair (P : Set V → Prop) (mono : ∀ A B, A ⊆ B → P A → P B) {a b : V} (hab : b ≠ a) (t : ℕ) :
    2 * hh P {b, a} t ≤ hh P {b, a} (t + 1) ∧
    hh P {b, a} (t + 1) ≤ 2 * hh P {b, a} t +
      ((Fintype.card V : ℝ) - 2) * (Fintype.card V : ℝ) ^ t * hh P {b, a} 0 ∧
    ((∀ c, c ≠ a → c ≠ b → P {c, b, a}) → hh P {b, a} (t + 1) = 2 * hh P {b, a} t) := by
  classical
  have ha : a ∈ (univ : Finset V).erase b := mem_erase.2 ⟨hab.symm, mem_univ _⟩
  have e : hh P {b, a} (t + 1) = 2 * hh P {b, a} t +
      ∑ c ∈ (univ.erase b).erase a, hh P (insert c {b, a}) t := by
    rw [hh_succ, ← add_sum_erase univ _ (mem_univ b), ← add_sum_erase _ _ ha,
      Set.insert_eq_of_mem (Set.mem_insert b {a}),
      Set.insert_eq_of_mem (show a ∈ ({b, a} : Set V) from Or.inr rfl)]
    ring
  have c2 : (((univ.erase b).erase a).card : ℝ) = (Fintype.card V : ℝ) - 2 := by
    have h1 := card_erase_of_mem ha
    have h2 := card_erase_of_mem (mem_univ b)
    have h3 := card_pos.2 ⟨a, ha⟩
    rw [card_univ] at h2
    have : ((univ.erase b).erase a).card + 2 = Fintype.card V := by omega
    rw [eq_sub_iff_add_eq]; exact_mod_cast this
  have nn : 0 ≤ ∑ c ∈ (univ.erase b).erase a, hh P (insert c {b, a}) t :=
    sum_nonneg fun c _ => hh_nonneg _ _ _
  refine ⟨by rw [e]; linarith, ?_, fun h => ?_⟩
  · by_cases h : P {b, a}
    · rw [hh_good P mono h, hh_good P mono h, hh_good P mono h]; simp
    · rw [e, hh_zero P h, mul_one]
      have : ∑ c ∈ (univ.erase b).erase a, hh P (insert c {b, a}) t ≤
          ((Fintype.card V : ℝ) - 2) * (Fintype.card V : ℝ) ^ t := by
        rw [← c2, ← nsmul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun c _ => hh_le _ _ _
      linarith
  · rw [e, sum_eq_zero, add_zero]
    intro c hc
    obtain ⟨h1, h2⟩ := mem_erase.1 hc
    exact hh_good P mono (h c h1 (mem_erase.1 h2).1) t

theorem uu_bounds (P : Set V → Prop) (mono : ∀ A B, A ⊆ B → P A → P B) (t : ℕ) :
    2 * uu P t ≤ uu P (t + 1) ∧
    uu P (t + 1) ≤ 2 * uu P t +
      ((Fintype.card V : ℝ) - 2) * (Fintype.card V : ℝ) ^ t * uu P 0 ∧
    ((∀ a b c, a ≠ b → c ≠ a → c ≠ b → P {c, b, a}) → uu P (t + 1) = 2 * uu P t) := by
  classical
  unfold uu
  simp only [mul_sum, ← sum_add_distrib]
  refine ⟨sum_le_sum fun a _ => sum_le_sum fun b hb => (hh_pair P mono (mem_erase.1 hb).1 t).1,
    sum_le_sum fun a _ => sum_le_sum fun b hb => (hh_pair P mono (mem_erase.1 hb).1 t).2.1,
    fun h => sum_congr rfl fun a _ => sum_congr rfl fun b hb =>
      (hh_pair P mono (mem_erase.1 hb).1 t).2.2 fun c h1 h2 => h a b c (mem_erase.1 hb).1.symm h1 h2⟩

theorem uu_zero (P : Set V → Prop) (mono : ∀ A B, A ⊆ B → P A → P B) : uu P 0 = badP P := by
  classical
  unfold uu badP
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_boole, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun a _ => ?_
  rw [← add_sum_erase univ _ (mem_univ a), ite_eq_right (by simp), zero_add]
  refine sum_congr rfl fun b hb => ?_
  have hb := (mem_erase.1 hb).1
  by_cases h : P {b, a}
  · rw [hh_good P mono h, ite_eq_right (by simp [h])]
  · rw [hh_zero P h, ite_eq_left ⟨hb, h⟩]

/-- The variance is controlled by the number `m` of ordered pairs that do not resolve. -/
theorem varP_pairs (P : Set V → Prop) (mono : ∀ A B, A ⊆ B → P A → P B) (full : P Set.univ)
    (hn : 3 ≤ Fintype.card V)
    (h1 : ∀ v, ¬ P {v}) (hm : 0 < badP P) :
    (badP P : ℝ) ≤ Fintype.card V * ((Fintype.card V : ℝ) - 1) ∧
    (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) ^ 2 +
      (badP P : ℝ) / ((Fintype.card V : ℝ) - 1) *
        ((Fintype.card V : ℝ) + 2 - (badP P : ℝ) / ((Fintype.card V : ℝ) - 1)) /
          ((Fintype.card V : ℝ) - 2) ^ 2 ≤ varP P ∧
    ((∀ a b c, a ≠ b → c ≠ a → c ≠ b → P {c, b, a}) → varP P =
      (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) ^ 2 +
      (badP P : ℝ) / ((Fintype.card V : ℝ) - 1) *
        ((Fintype.card V : ℝ) + 2 - (badP P : ℝ) / ((Fintype.card V : ℝ) - 1)) /
          ((Fintype.card V : ℝ) - 2) ^ 2) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have u0 := uu_zero P mono
  have ub := uu_bounds P mono
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  set m : ℝ := (badP P : ℝ) with hmdef
  have hm0 : 0 < m := by rw [hmdef]; exact_mod_cast hm
  have hn3 : (3 : ℝ) ≤ n := by rw [hndef]; exact_mod_cast hn
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hn2 : 0 < n - 2 := by linarith
  set q : ℝ := 1 / n with hqdef
  have q1 : q < 1 := by rw [hqdef, div_lt_one hn0]; linarith
  have hq1 : 1 - q = (n - 1) / n := by rw [hqdef]; field_simp
  have p1 : 0 < 1 - q := by linarith
  set ρ : ℝ := 2 / n with hρdef
  have ρ1 : ρ < 1 := by rw [hρdef, div_lt_one hn0]; linarith
  have hρ1 : 1 - ρ = (n - 2) / n := by rw [hρdef]; field_simp
  have pρ : 0 < 1 - ρ := by linarith
  obtain ⟨s1, s2⟩ := summable_survP P mono full
  have S0 : survP P 0 = 1 := survP_eq_one P 0 fun f h =>
    h1 (Classical.arbitrary V) (mono _ _ (by rw [Set.range_eq_empty]; exact Set.empty_subset _) h)
  have S1 : survP P 1 = 1 := survP_eq_one P 1 fun f h => h1 (f 0) (mono _ _ (by
    rintro _ ⟨i, rfl⟩; rw [Subsingleton.elim i 0]; exact Set.mem_singleton _) h)
  -- `B`: first waiting time removed
  obtain ⟨B, B0, hB⟩ : ∃ B : ℕ → ℝ, B 0 = 1 ∧
      ∀ t, B (t + 1) = (survP P (t + 1) - q * survP P t) / (1 - q) :=
    ⟨fun t => match t with
      | 0 => 1
      | t + 1 => (survP P (t + 1) - q * survP P t) / (1 - q), rfl, fun _ => rfl⟩
  obtain ⟨r1, r2, hvar, _⟩ := var_split (survP P) B q q1 S0 B0
    (fun t => by rw [hB]; field_simp; ring) s1 s2
  have B1 : B 1 = 1 := by rw [hB, S0, S1, mul_one, div_self p1.ne']
  have B2 : ∀ t, B (t + 1 + 1) = uu P t / (n ^ (t + 1) * (n - 1)) := fun t => by
    rw [hB, survP_hh, survP_hh, uu_step, ← hndef, hq1, hqdef, pow_succ n (t + 1)]
    have : 0 < n ^ (t + 1) := by positivity
    generalize n ^ (t + 1) = P at *
    field_simp; ring
  -- `X`: law of the rest given that it is not zero
  set p : ℝ := m / (n * (n - 1)) with hpdef
  have p0 : 0 < p := by positivity
  obtain ⟨X, hX⟩ : ∃ X : ℕ → ℝ, ∀ t, X t = uu P t / (n ^ t * m) := ⟨_, fun _ => rfl⟩
  have X0 : X 0 = 1 := by rw [hX, u0, pow_zero, one_mul, div_self hm0.ne']
  have BX : ∀ t, B (t + 1 + 1) = p * X t := fun t => by
    rw [B2, hX, hpdef, pow_succ]
    have : 0 < n ^ t := by positivity
    generalize n ^ t = P at *
    field_simp
  have pm : m ≤ n * (n - 1) := by
    have h2 : B (0 + 1 + 1) ≤ 1 := by
      rw [hB, div_le_one p1, show survP P (0 + 1) = 1 from S1, mul_one]
      have := survP_le_one P (0 + 1 + 1); linarith
    rw [BX, X0, mul_one, hpdef, div_le_one (by positivity)] at h2
    exact h2
  have ple : p ≤ 1 := by rw [hpdef, div_le_one (by positivity)]; exact pm
  have rx' : Summable fun t => B (t + 1 + 1) :=
    (summable_nat_add_iff (f := fun t => B (t + 1)) 1).2 ((summable_nat_add_iff 1).2 r1)
  have x1 : Summable X := by
    have := rx'.mul_left (1 / p)
    refine this.congr fun t => ?_
    rw [BX]; field_simp
  have rw' : Summable fun t : ℕ => (2 * ((t + 1 + 1 : ℕ) : ℝ) + 1) * B (t + 1 + 1) :=
    (summable_nat_add_iff (f := fun t : ℕ => (2 * ((t + 1 : ℕ) : ℝ) + 1) * B (t + 1)) 1).2
      ((summable_nat_add_iff (f := fun t : ℕ => (2 * (t : ℝ) + 1) * B t) 1).2 r2)
  have x2 : Summable fun t : ℕ => (2 * (t : ℝ) + 1) * X t := by
    have := (rw'.mul_left (1 / p)).sub (x1.mul_left 4)
    refine this.congr fun t => ?_
    rw [BX]; push_cast; field_simp; ring
  have eB : ∑' t, B t = 2 + p * ∑' t, X t := by
    rw [r1.tsum_eq_zero_add, ((summable_nat_add_iff 1).2 r1).tsum_eq_zero_add, B0]
    simp only [BX]
    rw [tsum_mul_left, zero_add, B1]; ring
  have eW : ∑' t : ℕ, (2 * (t : ℝ) + 1) * B t =
      4 + p * (∑' t : ℕ, (2 * (t : ℝ) + 1) * X t + 4 * ∑' t, X t) := by
    rw [r2.tsum_eq_zero_add,
      ((summable_nat_add_iff (f := fun t : ℕ => (2 * (t : ℝ) + 1) * B t) 1).2 r2).tsum_eq_zero_add]
    have : ∀ t : ℕ, (2 * ((t + 1 + 1 : ℕ) : ℝ) + 1) * B (t + 1 + 1) =
        p * ((2 * (t : ℝ) + 1) * X t + 4 * X t) := fun t => by rw [BX]; push_cast; ring
    simp only [this]
    rw [tsum_mul_left, x2.tsum_add (x1.mul_left 4), tsum_mul_left, zero_add, B1, B0]
    push_cast; ring
  -- `Y`: second waiting time removed
  obtain ⟨Y, Y0, hY⟩ : ∃ Y : ℕ → ℝ, Y 0 = 1 ∧
      ∀ t, Y (t + 1) = (X (t + 1) - ρ * X t) / (1 - ρ) :=
    ⟨fun t => match t with
      | 0 => 1
      | t + 1 => (X (t + 1) - ρ * X t) / (1 - ρ), rfl, fun _ => rfl⟩
  obtain ⟨y1, y2, yvar, ymean⟩ := var_split X Y ρ ρ1 X0 Y0
    (fun t => by rw [hY]; field_simp; ring) x1 x2
  have hY' : ∀ t, Y (t + 1) = (uu P (t + 1) - 2 * uu P t) / ((n - 2) * n ^ t * m) := fun t => by
    rw [hY, hX, hX, hρ1, hρdef, pow_succ]
    have : 0 < n ^ t := by positivity
    generalize n ^ t = P at *
    field_simp
  have key : ∀ t, 0 ≤ Y t ∧ Y t ≤ 1 := by
    intro t
    rcases t with _ | t
    · rw [Y0]; norm_num
    · obtain ⟨b1, b2, _⟩ := ub t
      have hP : 0 < (n - 2) * n ^ t * m := by positivity
      rw [hY']
      refine ⟨div_nonneg (by linarith) hP.le, ?_⟩
      rw [div_le_one hP]
      rw [u0] at b2; linarith
  have vy := var_ge Y (fun t => (key t).1) (fun t => (key t).2) y1 y2 0
  rw [range_zero, sum_empty, mul_zero] at vy
  have my : 1 ≤ ∑' t, Y t := by
    rw [← Y0]; exact y1.le_tsum 0 fun t _ => (key t).1
  have eq1 : q / (1 - q) ^ 2 = n / (n - 1) ^ 2 := by rw [hq1, hqdef]; field_simp
  have eρ1 : ρ / (1 - ρ) ^ 2 = 2 * n / (n - 2) ^ 2 := by rw [hρ1, hρdef]; field_simp
  have eρ2 : ρ / (1 - ρ) = 2 / (n - 2) := by rw [hρ1, hρdef]; field_simp
  rw [eρ1] at yvar
  rw [eρ2] at ymean
  have target : p * (2 * n / (n - 2) ^ 2) + p * (1 - p) * (1 + 2 / (n - 2)) ^ 2 =
      m / (n - 1) * (n + 2 - m / (n - 1)) / (n - 2) ^ 2 := by
    rw [hpdef]; field_simp; ring
  have full : varP P = n / (n - 1) ^ 2 + (p * ((∑' t : ℕ, (2 * (t : ℝ) + 1) * Y t -
      (∑' t, Y t) ^ 2) + 2 * n / (n - 2) ^ 2) + p * (1 - p) * (∑' t, Y t + 2 / (n - 2)) ^ 2) := by
    unfold varP
    rw [hvar, eq1, eB, eW, ← yvar, ← ymean]; ring
  refine ⟨pm, ?_, fun h => ?_⟩
  · rw [full, ← target]
    have h2 : 0 < 2 / (n - 2) := by positivity
    have a1 : (1 + 2 / (n - 2)) ^ 2 ≤ (∑' t, Y t + 2 / (n - 2)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have a2 := mul_le_mul_of_nonneg_left a1 (mul_nonneg p0.le (sub_nonneg.2 ple))
    have a3 := mul_nonneg p0.le vy
    linarith
  · have Yz : ∀ t, Y (t + 1) = 0 := fun t => by
      rw [hY', (ub t).2.2 h, sub_self, zero_div]
    have t1 : ∑' t, Y t = 1 := by
      rw [y1.tsum_eq_zero_add, Y0]; simp only [Yz, tsum_zero, add_zero]
    have t2 : ∑' t : ℕ, (2 * (t : ℝ) + 1) * Y t = 1 := by
      rw [y2.tsum_eq_zero_add, Y0]; simp only [Yz, mul_zero, tsum_zero, add_zero]; norm_num
    rw [full, ← target, t1, t2]; ring

/-- The same for the resolving sets of a connected graph. -/
theorem var_pairs (G : SimpleGraph V) (hG : G.Connected) (hn : 3 ≤ Fintype.card V)
    (h1 : ∀ v, ¬ Resolves G {v}) (hm : 0 < badPairs G) :
    (badPairs G : ℝ) ≤ Fintype.card V * ((Fintype.card V : ℝ) - 1) ∧
    (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) ^ 2 +
      (badPairs G : ℝ) / ((Fintype.card V : ℝ) - 1) *
        ((Fintype.card V : ℝ) + 2 - (badPairs G : ℝ) / ((Fintype.card V : ℝ) - 1)) /
          ((Fintype.card V : ℝ) - 2) ^ 2 ≤ variance G ∧
    ((∀ a b c, a ≠ b → c ≠ a → c ≠ b → Resolves G {c, b, a}) → variance G =
      (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) ^ 2 +
      (badPairs G : ℝ) / ((Fintype.card V : ℝ) - 1) *
        ((Fintype.card V : ℝ) + 2 - (badPairs G : ℝ) / ((Fintype.card V : ℝ) - 1)) /
          ((Fintype.card V : ℝ) - 2) ^ 2) := by
  rw [variance_eq]
  exact varP_pairs (Resolves G) (fun _ _ h => resolves_mono h)
    (fun x y hxy => ⟨x, trivial, by
      rw [SimpleGraph.dist_self]; exact fun e => hxy (hG.dist_eq_zero_iff.1 e.symm)⟩) hn h1 hm

/-- Enough bad pairs: the variance is at least that of the even cycle. -/
theorem varP_ge_even (P : Set V → Prop) (mono : ∀ A B, A ⊆ B → P A → P B) (full : P Set.univ)
    (hn : 4 ≤ Fintype.card V) (h1 : ∀ v, ¬ P {v}) (hm : Fintype.card V < badP P) :
    2 * (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 2) ^ 2 < varP P := by
  obtain ⟨a1, a2, _⟩ := varP_pairs P mono full (by omega) h1 (by omega)
  refine lt_of_lt_of_le ?_ a2
  have hn4 : (4 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hm' : (Fintype.card V : ℝ) < badP P := by exact_mod_cast hm
  generalize (Fintype.card V : ℝ) = n at *
  generalize (badP P : ℝ) = m at *
  have hn1 : 0 < n - 1 := by linarith
  have hn2 : 0 < n - 2 := by linarith
  have e : 2 * n / (n - 2) ^ 2 =
      n / (n - 1) ^ 2 + n / (n - 1) * (n + 2 - n / (n - 1)) / (n - 2) ^ 2 := by
    field_simp; ring
  rw [e]
  have b1 : n / (n - 1) < m / (n - 1) := div_lt_div_of_pos_right hm' hn1
  have b2 : m / (n - 1) ≤ n := by rw [div_le_iff₀ hn1]; exact a1
  have b3 : n / (n - 1) < 2 := by rw [div_lt_iff₀ hn1]; linarith
  have b4 : n / (n - 1) * (n + 2 - n / (n - 1)) < m / (n - 1) * (n + 2 - m / (n - 1)) := by
    nlinarith [mul_pos (sub_pos.2 b1) (show 0 < n + 2 - m / (n - 1) - n / (n - 1) by linarith)]
  have := div_lt_div_of_pos_right b4 (show 0 < (n - 2) ^ 2 by positivity)
  linarith

theorem var_ge_even (G : SimpleGraph V) (hG : G.Connected) (hn : 4 ≤ Fintype.card V)
    (h1 : ∀ v, ¬ Resolves G {v}) (hm : Fintype.card V < badPairs G) :
    2 * (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 2) ^ 2 < variance G := by
  rw [variance_eq]
  exact varP_ge_even (Resolves G) (fun _ _ h => resolves_mono h)
    (fun x y hxy => ⟨x, trivial, by
      rw [SimpleGraph.dist_self]; exact fun e => hxy (hG.dist_eq_zero_iff.1 e.symm)⟩) hn h1 hm

end even

/-! ### the path and the cycle of even order -/

section small
variable {V : Type*} {G : SimpleGraph V}

theorem double3 {m : ℕ} {a b c : Fin (m + 3)} (h1 : a + a = b + b) (h2 : b + b = c + c) :
    a = b ∨ b = c ∨ a = c := by
  have h1 := congrArg Fin.val h1
  have h2 := congrArg Fin.val h2
  rw [Fin.val_add, Fin.val_add] at h1 h2
  have la := a.2
  have lb := b.2
  have lc := c.2
  have da := Nat.div_add_mod (a.val + a.val) (m + 3)
  have db := Nat.div_add_mod (b.val + b.val) (m + 3)
  have dc := Nat.div_add_mod (c.val + c.val) (m + 3)
  have qa : (a.val + a.val) / (m + 3) < 2 := Nat.div_lt_of_lt_mul (by omega)
  have qb : (b.val + b.val) / (m + 3) < 2 := Nat.div_lt_of_lt_mul (by omega)
  have qc : (c.val + c.val) / (m + 3) < 2 := Nat.div_lt_of_lt_mul (by omega)
  simp only [Fin.ext_iff]
  generalize (a.val + a.val) / (m + 3) = x at *
  generalize (b.val + b.val) / (m + 3) = y at *
  generalize (c.val + c.val) / (m + 3) = z at *
  obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
  all_goals obtain rfl | rfl : y = 0 ∨ y = 1 := by omega
  all_goals obtain rfl | rfl : z = 0 ∨ z = 1 := by omega
  all_goals omega

theorem cyc_eq_gen {m : ℕ} {s x y : Fin (m + 3)} (hxy : x ≠ y)
    (h : (SimpleGraph.cycleGraph (m + 3)).dist s x = (SimpleGraph.cycleGraph (m + 3)).dist s y) :
    x + y = s + s := by
  have L := level2 (cyc_conn m) (cyc_deg2 m) s
  rcases L _ x y (s + s - x) rfl h.symm (reflect_dist s x) with e | e | e
  · exact absurd e hxy
  · rw [e, add_sub_cancel]
  · have ex : x + x = s + s := eq_sub_iff_add_eq.1 e
    rcases L _ x y (s + s - y) rfl h.symm ((reflect_dist s y).trans h.symm) with f | f | f
    · exact absurd f hxy
    · have ey : y + y = s + s := eq_sub_iff_add_eq.1 f
      rcases double3 (ex.trans ey.symm) ey with g | g | g
      · exact absurd g hxy
      · rw [g, SimpleGraph.dist_self] at h
        exact absurd (((cyc_conn m).dist_eq_zero_iff.1 h).symm.trans g.symm) hxy
      · rw [g, SimpleGraph.dist_self] at h
        exact absurd (g.trans ((cyc_conn m).dist_eq_zero_iff.1 h.symm)) hxy
    · rw [f, sub_add_cancel]

theorem cyc_triples {m : ℕ} (a b c : Fin (m + 3)) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    Resolves (SimpleGraph.cycleGraph (m + 3)) {c, b, a} := by
  intro x y hxy
  by_contra hne
  push Not at hne
  have h1 := cyc_eq_gen hxy (hne c (Or.inl rfl))
  have h2 := cyc_eq_gen hxy (hne b (Or.inr (Or.inl rfl)))
  have h3 := cyc_eq_gen hxy (hne a (Or.inr (Or.inr rfl)))
  rcases double3 (h1.symm.trans h2) (h2.symm.trans h3) with h | h | h
  · exact hcb h
  · exact hab h.symm
  · exact hca h

theorem cyc_bad {m : ℕ} (a b : Fin (m + 3)) :
    ¬ Resolves (SimpleGraph.cycleGraph (m + 3)) {a, b} ↔ a + a = b + b := by
  constructor
  · intro h
    unfold Resolves at h
    push Not at h
    obtain ⟨x, y, hxy, h⟩ := h
    exact (cyc_eq_gen hxy (h a (Or.inl rfl))).symm.trans (cyc_eq_gen hxy (h b (Or.inr rfl)))
  · intro h hR
    obtain ⟨s, hs, hd⟩ := hR (a + 1) (a - 1) (succ_ne_pred a)
    have z : s + s = a + a := by
      rcases hs with rfl | rfl
      · rfl
      · exact h.symm
    have := reflect_dist s (a + 1)
    rw [z, add_sub_add_left_eq_sub] at this
    exact hd this.symm

theorem cyc_badPairs {m : ℕ} (he : Even (m + 3)) :
    badPairs (SimpleGraph.cycleGraph (m + 3)) = m + 3 := by
  obtain ⟨k, hk⟩ := he
  obtain ⟨h, hh, h0⟩ : ∃ h : Fin (m + 3), h + h = 0 ∧ h ≠ 0 := by
    refine ⟨⟨k, by omega⟩, ?_, fun e => ?_⟩
    · apply Fin.ext
      rw [Fin.val_add, Fin.val_zero]
      change (k + k) % (m + 3) = 0
      rw [← hk, Nat.mod_self]
    · have := congrArg Fin.val e
      rw [Fin.val_zero] at this
      change k = 0 at this
      omega
  have dbl : ∀ a : Fin (m + 3), a + a = (a + h) + (a + h) := fun a => by
    rw [add_add_add_comm, hh, add_zero]
  have ne : ∀ a : Fin (m + 3), a ≠ a + h := fun a e => h0 (left_eq_add.1 e)
  unfold badPairs
  rw [Nat.card_congr (β := Fin (m + 3))
    { toFun := fun p => p.1.1
      invFun := fun a => ⟨(a, a + h), ne a, (cyc_bad _ _).2 (dbl a)⟩
      left_inv := by
        rintro ⟨⟨a, b⟩, hab, hr⟩
        have e := (cyc_bad a b).1 hr
        have : b = a + h := by
          rcases double3 e (e.symm.trans (dbl a)) with g | g | g
          · exact absurd g hab
          · exact g
          · exact absurd g (ne a)
        simp only [this]
      right_inv := fun _ => rfl }, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem res_pair_iff {W : Type*} {H : SimpleGraph W} (e : H ≃g G) (a b : W) :
    Resolves H {a, b} ↔ Resolves G {e a, e b} := by
  constructor
  · intro h
    have := res_iso e h
    rwa [Set.image_pair] at this
  · intro h
    have := res_iso e.symm h
    rwa [Set.image_pair, e.symm_apply_apply, e.symm_apply_apply] at this

theorem badPairs_iso {W : Type*} {H : SimpleGraph W} (e : H ≃g G) : badPairs H = badPairs G := by
  unfold badPairs
  refine Nat.card_congr (Equiv.subtypeEquiv (e.toEquiv.prodCongr e.toEquiv) fun p => ?_)
  refine and_congr ?_ (not_congr (res_pair_iff e p.1 p.2))
  exact (e.injective.ne_iff (x := p.1) (y := p.2)).symm

/-- the variance of the even cycle -/
theorem var_even_cycle [Fintype V] (hG : G.Connected) {m : ℕ} (hm : Fintype.card V = m + 3)
    (he : Even (m + 3)) (e : SimpleGraph.cycleGraph (m + 3) ≃g G) :
    (∀ v, ¬ Resolves G {v}) ∧
    variance G = 2 * (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 2) ^ 2 := by
  have h1 : ∀ v, ¬ Resolves G {v} := fun v hv => by
    have := res_iso e.symm hv
    rw [Set.image_singleton] at this
    exact cyc_single _ this
  have hb : badPairs G = Fintype.card V := by rw [← badPairs_iso e, cyc_badPairs he, hm]
  have h3 : ∀ a b c : V, a ≠ b → c ≠ a → c ≠ b → Resolves G {c, b, a} := by
    intro a b c hab hca hcb
    have := res_iso e (cyc_triples (e.symm a) (e.symm b) (e.symm c)
      (fun h => hab (e.symm.injective h)) (fun h => hca (e.symm.injective h))
      fun h => hcb (e.symm.injective h))
    rwa [Set.image_insert_eq, Set.image_pair, e.apply_symm_apply, e.apply_symm_apply,
      e.apply_symm_apply] at this
  refine ⟨h1, ?_⟩
  obtain ⟨k, hk⟩ := he
  rw [(var_pairs G hG (by omega) h1 (by omega)).2.2 h3, hb]
  have hn4 : (4 : ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega : 4 ≤ Fintype.card V)
  generalize (Fintype.card V : ℝ) = n at *
  have hn1 : 0 < n - 1 := by linarith
  have hn2 : 0 < n - 2 := by linarith
  field_simp; ring

/-- the variance of the path -/
theorem var_path [Fintype V] (hG : G.Connected) (hn : 3 ≤ Fintype.card V) {v : V}
    (hv : Resolves G {v}) :
    Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V)) ∧
    variance G = 3 * ((Fintype.card V : ℝ) - 2) / ((Fintype.card V : ℝ) - 1) ^ 2 := by
  classical
  have lt : ∀ x, G.dist v x < Fintype.card V := by
    intro x
    have h : ∀ i : Fin (G.dist v x + 1), ∃ p, G.dist v p = i.val := fun i =>
      let ⟨p, h, _⟩ := exV hG v x i.val (by have := i.2; omega); ⟨p, h⟩
    choose f hf using h
    have := Fintype.card_le_of_injective f fun i j h => by
      apply Fin.ext; rw [← hf, ← hf, h]
    rw [Fintype.card_fin] at this; omega
  have inj : Function.Injective fun x => (⟨G.dist v x, lt x⟩ : Fin (Fintype.card V)) :=
    fun x y h => single_inj hv (Fin.mk.inj_iff.1 h)
  have bij := (Fintype.bijective_iff_injective_and_card _).2 ⟨inj, (Fintype.card_fin _).symm⟩
  have sur : ∀ i, i < Fintype.card V → ∃ x, G.dist v x = i := fun i hi =>
    let ⟨x, hx⟩ := bij.2 ⟨i, hi⟩; ⟨x, Fin.mk.inj_iff.1 hx⟩
  refine ⟨⟨⟨Equiv.ofBijective _ bij, ?_⟩⟩, ?_⟩
  · intro a b
    rw [SimpleGraph.pathGraph_adj]
    change G.dist v a + 1 = G.dist v b ∨ G.dist v b + 1 = G.dist v a ↔ _
    constructor
    · intro h
      apply SimpleGraph.dist_eq_one_iff_adj.1
      rcases path_dist hG hv a b with h' | h' <;> omega
    · intro h
      have := dist_one h
      rcases path_dist hG hv a b with h' | h' <;> omega
  · obtain ⟨e, he⟩ := sur (Fintype.card V - 1) (by omega)
    have hve : v ≠ e := fun h => by rw [← h, SimpleGraph.dist_self] at he; omega
    have hw : Fintype.card V - 2 = Nat.card {x // ¬ Resolves G {x}} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← card_pair hve, ← card_compl]
      congr 1
      ext x
      simp only [mem_compl, mem_insert, mem_singleton, mem_filter, mem_univ, true_and, not_or]
      constructor
      · rintro ⟨h1, h2⟩ hx
        have p0 : 0 < G.dist v x := hG.pos_dist_of_ne (Ne.symm h1)
        have p1 : G.dist v x ≠ Fintype.card V - 1 := fun h => h2 (single_inj hv (h.trans he.symm))
        have := lt x
        obtain ⟨p, hp⟩ := sur (G.dist v x - 1) (by omega)
        obtain ⟨q, hq⟩ := sur (G.dist v x + 1) (by omega)
        have : p = q := by
          apply single_inj hx
          rcases path_dist hG hv x p with h | h <;> rcases path_dist hG hv x q with h' | h' <;> omega
        rw [this] at hp; omega
      · intro hx
        refine ⟨fun h => hx (h ▸ hv), fun h => hx ?_⟩
        rw [h]
        intro p q hpq
        refine ⟨e, rfl, fun h => hpq (single_inj hv ?_)⟩
        have := lt p
        have := lt q
        rcases path_dist hG hv e p with h1 | h1 <;> rcases path_dist hG hv e q with h2 | h2 <;> omega
    rw [var_exact G (by omega) (fun a b => path_pairs hG hv a b) _ hw, Nat.cast_sub (by omega)]
    congr 1
    push_cast; ring

theorem path_single {n : ℕ} (hn : 1 ≤ n) : ∃ v, Resolves (SimpleGraph.pathGraph n) {v} := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hc := SimpleGraph.connected_pathGraph_add_one k
  have hd : Deg2 (SimpleGraph.pathGraph (k + 1)) := by
    intro a b c d hb hc hd
    rw [SimpleGraph.pathGraph_adj] at hb hc hd
    simp only [Fin.ext_iff]; omega
  refine ⟨0, fun x y hxy => ⟨0, rfl, fun h => hxy ?_⟩⟩
  refine level1 hc hd 0 (fun a b ha hb => ?_) _ x y rfl h.symm
  rw [SimpleGraph.pathGraph_adj, Fin.val_zero] at ha hb
  apply Fin.ext; omega

end small

/-- **The minimum for even order.** Among connected graphs of even order `n` the path is the unique
minimiser of the variance for `4 ≤ n ≤ 10`, and the cycle is the unique minimiser for `n ≥ 12`. -/
theorem min_variance_even {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (hn : 4 ≤ Fintype.card V) (he : Even (Fintype.card V)) :
    (Fintype.card V ≤ 10 →
      3 * ((Fintype.card V : ℝ) - 2) / ((Fintype.card V : ℝ) - 1) ^ 2 ≤ variance G ∧
      (variance G = 3 * ((Fintype.card V : ℝ) - 2) / ((Fintype.card V : ℝ) - 1) ^ 2 ↔
        Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V)))) ∧
    (12 ≤ Fintype.card V →
      2 * (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 2) ^ 2 ≤ variance G ∧
      (variance G = 2 * (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 2) ^ 2 ↔
        Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V)))) := by
  classical
  have := hG.nonempty
  have hn4 : (4 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 3 := ⟨Fintype.card V - 3, by omega⟩
  -- the two values
  have cmp1 : Fintype.card V ≤ 10 → 3 * ((Fintype.card V : ℝ) - 2) / ((Fintype.card V : ℝ) - 1) ^ 2
      < 2 * (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 2) ^ 2 := by
    intro h
    obtain ⟨k, hk⟩ := he
    have : Fintype.card V = 4 ∨ Fintype.card V = 6 ∨ Fintype.card V = 8 ∨ Fintype.card V = 10 := by
      omega
    rcases this with h | h | h | h <;> rw [h] <;> norm_num
  have cmp2 : 12 ≤ Fintype.card V → 2 * (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 2) ^ 2 <
      3 * ((Fintype.card V : ℝ) - 2) / ((Fintype.card V : ℝ) - 1) ^ 2 := by
    intro h
    have h12 : (12 : ℝ) ≤ Fintype.card V := by exact_mod_cast h
    generalize (Fintype.card V : ℝ) = n at *
    have hn1 : 0 < n - 1 := by linarith
    have hn2 : 0 < n - 2 := by linarith
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 h12) (show 0 ≤ n ^ 2 - 2 * n + 10 by nlinarith)]
  have notC : (∃ v, Resolves G {v}) → ¬ Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V)) := by
    rintro ⟨v, hv⟩ ⟨e⟩
    rw [hm] at e
    have := res_iso e hv
    rw [Set.image_singleton] at this
    exact cyc_single _ this
  have notP : (∀ v, ¬ Resolves G {v}) → ¬ Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V)) := by
    rintro h ⟨e⟩
    obtain ⟨v, hv⟩ := path_single (n := Fintype.card V) (by omega)
    have := res_iso e.symm hv
    rw [Set.image_singleton] at this
    exact h _ this
  by_cases h1 : ∃ v, Resolves G {v}
  · obtain ⟨v, hv⟩ := h1
    obtain ⟨iso, val⟩ := var_path hG (by omega) hv
    refine ⟨fun _ => ⟨val.ge, fun _ => iso, fun _ => val⟩, fun h => ⟨?_, fun e => ?_, fun e => ?_⟩⟩
    · rw [val]; exact (cmp2 h).le
    · rw [val] at e; exact absurd e (cmp2 h).ne'
    · exact absurd e (notC ⟨v, hv⟩)
  push Not at h1
  by_cases hd : Deg2 G
  · obtain ⟨m', hm', ⟨f⟩⟩ := exists_cycle_iso hG hd fun v => by
      by_contra hno
      push Not at hno
      refine h1 v fun x y hxy => ⟨v, rfl, fun h => hxy ?_⟩
      exact level1 hG hd v (fun a b ha hb => by
        by_contra hab; exact hno a b hab ha hb) _ x y rfl h.symm
    have val := (var_even_cycle hG hm' (hm' ▸ he) f).2
    refine ⟨fun h => ⟨?_, fun e => ?_, fun e => absurd e (notP h1)⟩, fun _ => ⟨val.ge, fun _ => ?_,
      fun _ => val⟩⟩
    · rw [val]; exact (cmp1 h).le
    · rw [val] at e; exact absurd e (cmp1 h).ne'
    · rw [hm']; exact ⟨f.symm⟩
  · have hb := badPairs_ge hG hd
    have big : 8 ≤ Fintype.card V →
        2 * (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 2) ^ 2 < variance G := fun h =>
      var_ge_even G hG hn h1 (by omega)
    refine ⟨fun h => ?_, fun h => ⟨(big (by omega)).le, fun e => absurd e (big (by omega)).ne',
      fun ⟨e⟩ => ?_⟩⟩
    · have lt : 3 * ((Fintype.card V : ℝ) - 2) / ((Fintype.card V : ℝ) - 1) ^ 2 < variance G := by
        rcases Nat.lt_or_ge (Fintype.card V) 8 with h8 | h8
        · obtain ⟨a1, a2, _⟩ := var_pairs G hG (by omega) h1 (by omega)
          refine lt_of_lt_of_le ?_ a2
          obtain ⟨k, hk⟩ := he
          have hb' : 2 * (Fintype.card V : ℝ) ≤ badPairs G + 6 := by exact_mod_cast hb
          have : Fintype.card V = 4 ∨ Fintype.card V = 6 := by omega
          rcases this with h | h
          · rw [h] at a1 hb' ⊢
            generalize (badPairs G : ℝ) = b at *
            norm_num at a1 hb' ⊢
            nlinarith [mul_nonneg (show 0 ≤ b - 2 by linarith) (show 0 ≤ 12 - b by linarith)]
          · rw [h] at a1 hb' ⊢
            generalize (badPairs G : ℝ) = b at *
            norm_num at a1 hb' ⊢
            nlinarith [mul_nonneg (show 0 ≤ b - 6 by linarith) (show 0 ≤ 30 - b by linarith)]
        · exact (cmp1 h).trans (big h8)
      exact ⟨lt.le, fun e => absurd e lt.ne', fun e => absurd e (notP h1)⟩
    · exfalso
      rw [hm] at e
      apply hd
      have c := cyc_deg2 m
      intro a b c' d hb hc hd
      rcases c (e a) (e b) (e c') (e d) (e.map_rel_iff.2 hb) (e.map_rel_iff.2 hc)
        (e.map_rel_iff.2 hd) with h | h | h
      · exact Or.inl (e.injective h)
      · exact Or.inr (Or.inl (e.injective h))
      · exact Or.inr (Or.inr (e.injective h))

/-- **The minimum in the vertex version**, for every order `n ≥ 4`. -/
theorem min_variance_vertices {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (hn : 4 ≤ Fintype.card V) :
    (Odd (Fintype.card V) →
      (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) ^ 2 ≤ variance G ∧
      (variance G = (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) ^ 2 ↔
        Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V)))) ∧
    (Even (Fintype.card V) → Fintype.card V ≤ 10 →
      3 * ((Fintype.card V : ℝ) - 2) / ((Fintype.card V : ℝ) - 1) ^ 2 ≤ variance G ∧
      (variance G = 3 * ((Fintype.card V : ℝ) - 2) / ((Fintype.card V : ℝ) - 1) ^ 2 ↔
        Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V)))) ∧
    (Even (Fintype.card V) → 12 ≤ Fintype.card V →
      2 * (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 2) ^ 2 ≤ variance G ∧
      (variance G = 2 * (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 2) ^ 2 ↔
        Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V)))) :=
  ⟨fun ho => let ⟨a, b⟩ := min_variance G hG hn; ⟨a, b.trans (and_iff_right ho)⟩,
    fun he => (min_variance_even G hG hn he).1, fun he => (min_variance_even G hG hn he).2⟩

/-! ## The edge version -/

section edges
variable {V : Type*} {G : SimpleGraph V}

/-- `S` tells any two different edges apart, where the distance from `s` to the edge `xy` is the
smaller of `d(s,x)` and `d(s,y)`. -/
def EResolves (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ x y x' y', G.Adj x y → G.Adj x' y' → s(x, y) ≠ s(x', y') →
    ∃ s ∈ S, min (G.dist s x) (G.dist s y) ≠ min (G.dist s x') (G.dist s y')

theorem eresolves_mono (A B : Set V) (h : A ⊆ B) (hA : EResolves G A) : EResolves G B :=
  fun x y x' y' h1 h2 h3 => let ⟨s, hs, hd⟩ := hA x y x' y' h1 h2 h3; ⟨s, h hs, hd⟩

theorem eresolves_univ (hG : G.Connected) : EResolves G Set.univ := by
  intro x y x' y' h1 h2 h3
  by_contra hne
  push Not at hne
  have hx := hne x trivial
  have hy := hne y trivial
  rw [SimpleGraph.dist_self, Nat.zero_min] at hx
  rw [SimpleGraph.dist_self, Nat.min_zero] at hy
  have z : ∀ p q r, 0 = min (G.dist p q) (G.dist p r) → p = q ∨ p = r := by
    intro p q r h
    rcases Nat.eq_zero_or_pos (G.dist p q) with h' | h'
    · exact Or.inl (hG.dist_eq_zero_iff.1 h')
    · exact Or.inr (hG.dist_eq_zero_iff.1 (by omega))
  apply h3
  rcases z _ _ _ hx with a | a <;> rcases z _ _ _ hy with b | b
  · exact absurd (a.trans b.symm) h1.ne
  · rw [a, b]
  · rw [a, b]; exact Sym2.eq_swap
  · exact absurd (a.trans b.symm) h1.ne

/-- Two of three edges at `a` have the same distance from any vertex `v`. -/
theorem star_edges (hG : G.Connected) {a b c d : V} (hb : G.Adj a b) (hc : G.Adj a c)
    (hd : G.Adj a d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (v : V) : ¬ EResolves G {a, v} := by
  intro h
  have key : ∀ p q, G.Adj a p → G.Adj a q → p ≠ q →
      min (G.dist v a) (G.dist v p) ≠ min (G.dist v a) (G.dist v q) := by
    intro p q hp hq hpq
    obtain ⟨s, hs, hne⟩ := h a p a q hp hq fun e => by
      rcases Sym2.eq_iff.1 e with ⟨_, e⟩ | ⟨e, _⟩
      · exact hpq e
      · exact hq.ne e
    rcases hs with rfl | hs
    · rw [SimpleGraph.dist_self, Nat.zero_min, Nat.zero_min] at hne; exact absurd rfl hne
    · rwa [Set.mem_singleton_iff.1 hs] at hne
  have k1 := key b c hb hc hbc
  have k2 := key b d hb hd hbd
  have k3 := key c d hc hd hcd
  have a1 := adj_le hG v hb
  have a2 := adj_le hG v hc
  have a3 := adj_le hG v hd
  omega

/-- A vertex of degree at least three spoils at least `n - 1` pairs. -/
theorem badE_ge [Fintype V] (hG : G.Connected) (hd : ¬ Deg2 G) :
    (∀ v, ¬ EResolves G {v}) ∧ 2 * Fintype.card V ≤ badP (EResolves G) + 2 := by
  classical
  unfold Deg2 at hd
  push Not at hd
  obtain ⟨a, b, c, d, hb, hc, hd, n1, n2, n3⟩ := hd
  have bad : ∀ v, ¬ EResolves G {a, v} := star_edges hG hb hc hd n1 n3 n2
  refine ⟨fun v h => bad v (eresolves_mono _ _ (fun x hx => Or.inr hx) h), ?_⟩
  have hc : ((univ : Finset V).erase a).card + 1 = Fintype.card V := by
    rw [card_erase_of_mem (mem_univ a), card_univ]
    have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨a⟩
    omega
  have hb : badP (EResolves G) = ((univ : Finset (V × V)).filter fun p : V × V =>
      p.1 ≠ p.2 ∧ ¬ EResolves G {p.1, p.2}).card := by
    unfold badP; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have sub : (univ.erase a).image (fun v => (a, v)) ∪ (univ.erase a).image (fun v => (v, a)) ⊆
      (univ : Finset (V × V)).filter fun p : V × V => p.1 ≠ p.2 ∧ ¬ EResolves G {p.1, p.2} := by
    intro p hp
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases mem_union.1 hp with h | h
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 h
      exact ⟨(mem_erase.1 hv).1.symm, bad v⟩
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 h
      refine ⟨(mem_erase.1 hv).1, ?_⟩
      simp only; rw [Set.pair_comm]; exact bad v
  have disj : Disjoint ((univ.erase a).image fun v => (a, v))
      ((univ.erase a).image fun v => (v, a)) := by
    rw [disjoint_left]
    intro p h1 h2
    obtain ⟨v, hv, rfl⟩ := mem_image.1 h1
    obtain ⟨w, hw, e⟩ := mem_image.1 h2
    exact (mem_erase.1 hw).1 (congrArg Prod.fst e)
  have := card_le_card sub
  rw [card_union_of_disjoint disj, card_image_of_injective _ fun v w h => congrArg Prod.snd h,
    card_image_of_injective _ fun v w h => congrArg Prod.fst h, ← hb] at this
  omega

/-- On a path the same sets resolve vertices and edges. -/
theorem path_edges [Fintype V] (hG : G.Connected) {v : V} (hv : Resolves G {v})
    (hn : 4 ≤ Fintype.card V) (S : Set V) : EResolves G S ↔ Resolves G S := by
  -- a vertex that resolves alone also tells the edges apart, and so does any pair
  have E : ∀ x y x' y', G.Adj x y → G.Adj x' y' → s(x, y) ≠ s(x', y') →
      G.dist v x + G.dist v y ≠ G.dist v x' + G.dist v y' := by
    intro x y x' y' h1 h2 h3 e
    have d1 := dist_one h1
    have d2 := dist_one h2
    apply h3
    have : (G.dist v x = G.dist v x' ∧ G.dist v y = G.dist v y') ∨
        (G.dist v x = G.dist v y' ∧ G.dist v y = G.dist v x') := by
      rcases path_dist hG hv x y with h | h <;> rcases path_dist hG hv x' y' with h' | h' <;> omega
    rcases this with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [single_inj hv h, single_inj hv h']
    · rw [single_inj hv h, single_inj hv h']; exact Sym2.eq_swap
  have mid : ∀ s x y x' y', G.Adj x y → G.Adj x' y' → s(x, y) ≠ s(x', y') →
      min (G.dist s x) (G.dist s y) = min (G.dist s x') (G.dist s y') →
      G.dist v x + G.dist v y + (G.dist v x' + G.dist v y') = 4 * G.dist v s := by
    intro s x y x' y' h1 h2 h3 h
    have d1 := dist_one h1
    have d2 := dist_one h2
    have ne := E x y x' y' h1 h2 h3
    rcases path_dist hG hv x y with a1 | a1 <;> rcases path_dist hG hv x' y' with a2 | a2 <;>
      rcases path_dist hG hv s x with a3 | a3 <;> rcases path_dist hG hv s y with a4 | a4 <;>
      rcases path_dist hG hv s x' with a5 | a5 <;> rcases path_dist hG hv s y' with a6 | a6 <;> omega
  have one : ∀ s, EResolves G {s} → Resolves G {s} := by
    intro s h x y hxy
    refine ⟨s, rfl, fun e => ?_⟩
    have n1 : G.dist v x ≠ G.dist v y := fun e => hxy (single_inj hv e)
    obtain ⟨p, q, hp, hq⟩ : ∃ p q, G.dist v p + 1 = G.dist v s ∧ G.dist v q = G.dist v s + 1 := by
      have big : G.dist v s + 1 ≤ G.dist v x ∨ G.dist v s + 1 ≤ G.dist v y := by
        rcases path_dist hG hv s x with a3 | a3 <;> rcases path_dist hG hv s y with a4 | a4 <;> omega
      have pos : 1 ≤ G.dist v s := by
        rcases path_dist hG hv s x with a3 | a3 <;> rcases path_dist hG hv s y with a4 | a4 <;> omega
      obtain ⟨p, hp, _⟩ := exV hG v s (G.dist v s - 1) (by omega)
      rcases big with b | b
      · obtain ⟨q, hq, _⟩ := exV hG v x _ b; exact ⟨p, q, by omega, hq⟩
      · obtain ⟨q, hq, _⟩ := exV hG v y _ b; exact ⟨p, q, by omega, hq⟩
    have ap : G.Adj s p := SimpleGraph.dist_eq_one_iff_adj.1 (by
      rcases path_dist hG hv s p with a | a <;> omega)
    have aq : G.Adj s q := SimpleGraph.dist_eq_one_iff_adj.1 (by
      rcases path_dist hG hv s q with a | a <;> omega)
    obtain ⟨r, hr, hne⟩ := h s p s q ap aq fun e => by
      rcases Sym2.eq_iff.1 e with ⟨_, e⟩ | ⟨e, _⟩
      · rw [e] at hp; omega
      · exact aq.ne e
    rw [Set.mem_singleton_iff.1 hr, SimpleGraph.dist_self, Nat.zero_min, Nat.zero_min] at hne
    exact hne rfl
  have two : ∀ a b, a ≠ b → EResolves G {a, b} := by
    intro a b hab x y x' y' h1 h2 h3
    by_contra hne
    push Not at hne
    have m1 := mid a x y x' y' h1 h2 h3 (hne a (Or.inl rfl))
    have m2 := mid b x y x' y' h1 h2 h3 (hne b (Or.inr rfl))
    exact hab (single_inj hv (by omega))
  have sv : EResolves G {v} := by
    intro x y x' y' h1 h2 h3
    refine ⟨v, rfl, fun h => ?_⟩
    have m1 := mid v x y x' y' h1 h2 h3 h
    have ne := E x y x' y' h1 h2 h3
    rw [SimpleGraph.dist_self] at m1; omega
  by_cases h2 : ∃ a ∈ S, ∃ b ∈ S, a ≠ b
  · obtain ⟨a, ha, b, hb, hab⟩ := h2
    have sub : ({a, b} : Set V) ⊆ S := by rintro _ (rfl | rfl) <;> assumption
    exact ⟨fun _ => resolves_mono sub (path_pairs hG hv a b hab),
      fun _ => eresolves_mono _ _ sub (two a b hab)⟩
  push Not at h2
  rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · obtain ⟨a, _, _, ha, _⟩ := path_two hG hv hn
    exact ⟨fun h => absurd (one a (eresolves_mono _ _ (Set.empty_subset _) h)) ha,
      fun h => absurd (resolves_mono (Set.empty_subset _) h) ha⟩
  · have e : S = {s} := Set.eq_singleton_iff_unique_mem.2 ⟨hs, fun x hx => h2 x hx s hs⟩
    rw [e]
    refine ⟨one s, fun h => ?_⟩
    -- `s` is itself an end
    intro x y x' y' h1 h2 h3
    refine ⟨s, rfl, fun hd => ?_⟩
    have m1 := mid s x y x' y' h1 h2 h3 hd
    have ne := E x y x' y' h1 h2 h3
    have d1 := dist_one h1
    have d2 := dist_one h2
    obtain ⟨p, q, hpq, hp, hq⟩ : ∃ p q, p ≠ q ∧ G.dist v p + G.dist v q = 2 * G.dist v s ∧
        G.dist v p < G.dist v q := by
      have big : G.dist v s + 1 ≤ max (G.dist v x) (G.dist v y) ∨
          G.dist v s + 1 ≤ max (G.dist v x') (G.dist v y') := by omega
      have pos : 1 ≤ G.dist v s := by omega
      obtain ⟨p, hp, _⟩ := exV hG v s (G.dist v s - 1) (by omega)
      have : ∃ q, G.dist v q = G.dist v s + 1 := by
        rcases big with b | b <;> rcases le_max_iff.1 b with b | b
        all_goals exact let ⟨q, hq, _⟩ := exV hG v _ _ b; ⟨q, hq⟩
      obtain ⟨q, hq⟩ := this
      exact ⟨p, q, fun e => by rw [e] at hp; omega, by omega, by omega⟩
    obtain ⟨r, hr, hne⟩ := h p q hpq
    rw [Set.mem_singleton_iff.1 hr] at hne
    apply hne
    rcases path_dist hG hv s p with a | a <;> rcases path_dist hG hv s q with b | b <;> omega

/-- a vertex both of whose neighbours are at least as far from `s` is `s` -/
theorem cyc_local {m : ℕ} {s x : Fin (m + 3)}
    (h1 : (SimpleGraph.cycleGraph (m + 3)).dist s x ≤ (SimpleGraph.cycleGraph (m + 3)).dist s (x - 1))
    (h2 : (SimpleGraph.cycleGraph (m + 3)).dist s x ≤ (SimpleGraph.cycleGraph (m + 3)).dist s (x + 1)) :
    x = s := by
  rcases Nat.eq_zero_or_pos ((SimpleGraph.cycleGraph (m + 3)).dist s x) with h | h
  · exact ((cyc_conn m).dist_eq_zero_iff.1 h).symm
  · obtain ⟨y, hy, dy⟩ := exists_pred (cyc_conn m)
      (show (SimpleGraph.cycleGraph (m + 3)).dist s x =
        ((SimpleGraph.cycleGraph (m + 3)).dist s x - 1) + 1 by omega)
    rcases nb hy.symm with e | e <;> rw [e] at dy <;> omega

theorem cyc_edge {m : ℕ} {s x y : Fin (m + 3)} (hxy : x ≠ y)
    (h : min ((SimpleGraph.cycleGraph (m + 3)).dist s x) ((SimpleGraph.cycleGraph (m + 3)).dist s (x + 1)) =
      min ((SimpleGraph.cycleGraph (m + 3)).dist s y) ((SimpleGraph.cycleGraph (m + 3)).dist s (y + 1))) :
    x + y + 1 = s + s := by
  have R := fun z => reflect_dist s z
  rcases le_total ((SimpleGraph.cycleGraph (m + 3)).dist s x)
      ((SimpleGraph.cycleGraph (m + 3)).dist s (x + 1)) with a | a <;>
    rcases le_total ((SimpleGraph.cycleGraph (m + 3)).dist s y)
      ((SimpleGraph.cycleGraph (m + 3)).dist s (y + 1)) with b | b
  · rw [min_eq_left a, min_eq_left b] at h
    exfalso
    have e := cyc_eq_gen hxy h
    have r := R (y + 1)
    have : s + s - (y + 1) = x - 1 := by rw [← e]; abel
    rw [this] at r
    have xs := cyc_local (s := s) (x := x) (by omega) a
    rw [xs, SimpleGraph.dist_self] at h
    exact hxy (xs.trans ((cyc_conn m).dist_eq_zero_iff.1 h.symm))
  · rw [min_eq_left a, min_eq_right b] at h
    by_cases c : x = y + 1
    · have xs := cyc_local (s := s) (x := x) (by rw [c, add_sub_cancel_right, ← c]; omega) a
      rw [add_assoc, ← c, xs]
    · rw [add_assoc]; exact cyc_eq_gen c h
  · rw [min_eq_right a, min_eq_left b] at h
    by_cases c : x + 1 = y
    · have ys := cyc_local (s := s) (x := y) (by rw [← c, add_sub_cancel_right, c]; omega) b
      rw [add_right_comm, c, ys]
    · rw [add_right_comm]; exact cyc_eq_gen c h
  · rw [min_eq_right a, min_eq_right b] at h
    exfalso
    have e := cyc_eq_gen (fun c => hxy (add_right_cancel c)) h
    have r := R y
    have : s + s - y = x + 1 + 1 := by rw [← e]; abel
    rw [this] at r
    have xs := cyc_local (s := s) (x := x + 1) (by rw [add_sub_cancel_right]; exact a) (by omega)
    rw [xs, SimpleGraph.dist_self] at h
    exact hxy (add_right_cancel (xs.trans ((cyc_conn m).dist_eq_zero_iff.1 h.symm)))

/-- On a cycle the same sets resolve vertices and edges. -/
theorem cyc_edges {m : ℕ} (S : Set (Fin (m + 3))) :
    EResolves (SimpleGraph.cycleGraph (m + 3)) S ↔ Resolves (SimpleGraph.cycleGraph (m + 3)) S := by
  by_cases h : ∃ a ∈ S, ∃ b ∈ S, a + a ≠ b + b
  · obtain ⟨a, ha, b, hb, hab⟩ := h
    have sub : ({a, b} : Set (Fin (m + 3))) ⊆ S := by rintro _ (rfl | rfl) <;> assumption
    refine ⟨fun _ => resolves_mono sub ?_, fun _ => eresolves_mono _ _ sub ?_⟩
    · by_contra hr; exact hab ((cyc_bad a b).1 hr)
    · intro x y x' y' h1 h2 h3
      -- write the edges as `{p, p+1}` and `{q, q+1}`
      have norm : ∀ x y : Fin (m + 3), (SimpleGraph.cycleGraph (m + 3)).Adj x y →
          ∃ p, s(x, y) = s(p, p + 1) ∧ ∀ s, min ((SimpleGraph.cycleGraph (m + 3)).dist s x)
            ((SimpleGraph.cycleGraph (m + 3)).dist s y) =
            min ((SimpleGraph.cycleGraph (m + 3)).dist s p)
              ((SimpleGraph.cycleGraph (m + 3)).dist s (p + 1)) := by
        intro x y hxy
        rcases nb hxy with e | e
        · refine ⟨y, ?_, fun s => ?_⟩
          · rw [e, sub_add_cancel]; exact Sym2.eq_swap
          · rw [e, sub_add_cancel]; exact min_comm _ _
        · exact ⟨x, by rw [e], fun s => by rw [e]⟩
      obtain ⟨p, hp, dp⟩ := norm x y h1
      obtain ⟨q, hq, dq⟩ := norm x' y' h2
      have hpq : p ≠ q := fun e => h3 (by rw [hp, hq, e])
      by_contra hne
      push Not at hne
      have ka := hne a (Or.inl rfl)
      have kb := hne b (Or.inr rfl)
      rw [dp, dq] at ka kb
      exact hab ((cyc_edge hpq ka).symm.trans (cyc_edge hpq kb))
  · push Not at h
    have key : ¬ EResolves (SimpleGraph.cycleGraph (m + 3)) S ∧
        ¬ Resolves (SimpleGraph.cycleGraph (m + 3)) S := by
      obtain ⟨c, hc⟩ : ∃ c : Fin (m + 3), ∀ s ∈ S, s + s = c + c := by
        rcases S.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
        · exact ⟨0, fun s hs => absurd hs (Set.notMem_empty s)⟩
        · exact ⟨c, fun s hs => h s hs c hc⟩
      have eq : ∀ s ∈ S, (SimpleGraph.cycleGraph (m + 3)).dist s (c - 1) =
          (SimpleGraph.cycleGraph (m + 3)).dist s (c + 1) := by
        intro s hs
        have := reflect_dist s (c + 1)
        rwa [hc s hs, add_sub_add_left_eq_sub] at this
      constructor
      · intro hE
        obtain ⟨s, hs, hd⟩ := hE c (c - 1) c (c + 1) (adj_pred c) (adj_succ c) fun e => by
          rcases Sym2.eq_iff.1 e with ⟨_, e⟩ | ⟨e, _⟩
          · exact succ_ne_pred c e.symm
          · exact (adj_succ c).ne e
        rw [eq s hs] at hd; exact hd rfl
      · intro hR
        obtain ⟨s, hs, hd⟩ := hR (c - 1) (c + 1) (succ_ne_pred c).symm
        exact hd (eq s hs)
    exact ⟨fun h => absurd h key.1, fun h => absurd h key.2⟩

theorem eres_iso {W : Type*} {H : SimpleGraph W} (e : H ≃g G) {A : Set W} (h : EResolves H A) :
    EResolves G (e '' A) := by
  intro x y x' y' h1 h2 h3
  obtain ⟨s, hs, hd⟩ := h (e.symm x) (e.symm y) (e.symm x') (e.symm y')
    (e.symm.map_rel_iff.2 h1) (e.symm.map_rel_iff.2 h2) fun h => h3 (by
      rcases Sym2.eq_iff.1 h with ⟨a, b⟩ | ⟨a, b⟩
      · rw [e.symm.injective a, e.symm.injective b]
      · rw [e.symm.injective a, e.symm.injective b]; exact Sym2.eq_swap)
  refine ⟨e s, ⟨s, hs, rfl⟩, ?_⟩
  have k : ∀ z, G.dist (e s) z = H.dist s (e.symm z) := fun z => by
    have := SimpleGraph.Iso.dist_eq e s (e.symm z)
    rwa [e.apply_symm_apply] at this
  rw [k, k, k, k]; exact hd

/-- the variance of the first time at which the drawn vertices tell all edges apart -/
noncomputable def varianceE [Fintype V] (G : SimpleGraph V) : ℝ := varP (EResolves G)

/-- Paths and cycles have the same variance in both versions; every other connected graph has a
larger variance than the even-cycle value. -/
theorem edge_cases [Fintype V] (hG : G.Connected) (hn : 4 ≤ Fintype.card V) :
    (Deg2 G → varianceE G = variance G) ∧
    (¬ Deg2 G → 2 * (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 2) ^ 2 < varianceE G) := by
  constructor
  · intro hd
    rw [variance_eq]
    unfold varianceE
    congr 1
    funext S
    apply propext
    by_cases h1 : ∃ v, Resolves G {v}
    · obtain ⟨v, hv⟩ := h1
      exact path_edges hG hv hn S
    · push Not at h1
      obtain ⟨m, hm, ⟨f⟩⟩ := exists_cycle_iso hG hd fun v => by
        by_contra hno
        push Not at hno
        refine h1 v fun x y hxy => ⟨v, rfl, fun h => hxy ?_⟩
        exact level1 hG hd v (fun a b ha hb => by
          by_contra hab; exact hno a b hab ha hb) _ x y rfl h.symm
      have back : f '' (f.symm '' S) = S := by
        rw [Set.image_image]; simp only [f.apply_symm_apply, Set.image_id']
      constructor
      · intro h
        have := res_iso f ((cyc_edges _).1 (eres_iso f.symm h))
        rwa [back] at this
      · intro h
        have := eres_iso f ((cyc_edges _).2 (res_iso f.symm h))
        rwa [back] at this
  · intro hd
    obtain ⟨h1, h2⟩ := badE_ge hG hd
    exact varP_ge_even _ eresolves_mono (eresolves_univ hG) hn h1 (by omega)

theorem deg2_iso {W : Type*} {H : SimpleGraph W} (e : G ≃g H) (h : Deg2 H) : Deg2 G := by
  intro a b c d hb hc hd
  rcases h (e a) (e b) (e c) (e d) (e.map_rel_iff.2 hb) (e.map_rel_iff.2 hc)
    (e.map_rel_iff.2 hd) with h | h | h
  · exact Or.inl (e.injective h)
  · exact Or.inr (Or.inl (e.injective h))
  · exact Or.inr (Or.inr (e.injective h))

theorem path_deg2 (n : ℕ) : Deg2 (SimpleGraph.pathGraph n) := by
  intro a b c d hb hc hd
  rw [SimpleGraph.pathGraph_adj] at hb hc hd
  simp only [Fin.ext_iff]; omega

end edges

/-- **The minimum in the edge version**, for every order `n ≥ 4`. -/
theorem min_variance_edges {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (hn : 4 ≤ Fintype.card V) :
    (Odd (Fintype.card V) →
      (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) ^ 2 ≤ varianceE G ∧
      (varianceE G = (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) ^ 2 ↔
        Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V)))) ∧
    (Even (Fintype.card V) → Fintype.card V ≤ 10 →
      3 * ((Fintype.card V : ℝ) - 2) / ((Fintype.card V : ℝ) - 1) ^ 2 ≤ varianceE G ∧
      (varianceE G = 3 * ((Fintype.card V : ℝ) - 2) / ((Fintype.card V : ℝ) - 1) ^ 2 ↔
        Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V)))) ∧
    (Even (Fintype.card V) → 12 ≤ Fintype.card V →
      2 * (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 2) ^ 2 ≤ varianceE G ∧
      (varianceE G = 2 * (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 2) ^ 2 ↔
        Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V)))) := by
  classical
  have hn4 : (4 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  obtain ⟨c1, c2⟩ := edge_cases hG hn
  by_cases hd : Deg2 G
  · rw [c1 hd]
    refine ⟨fun ho => ?_, fun he => (min_variance_even G hG hn he).1,
      fun he => (min_variance_even G hG hn he).2⟩
    obtain ⟨a, b⟩ := min_variance G hG hn
    exact ⟨a, b.trans (and_iff_right ho)⟩
  · have big := c2 hd
    have nc : ¬ Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V)) := by
      rintro ⟨e⟩
      obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 3 := ⟨Fintype.card V - 3, by omega⟩
      rw [hm] at e
      exact hd (deg2_iso e (cyc_deg2 m))
    have np : ¬ Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V)) :=
      fun ⟨e⟩ => hd (deg2_iso e (path_deg2 _))
    have wrap : ∀ {x : ℝ} {Q : Prop}, x < varianceE G → ¬ Q → x ≤ varianceE G ∧ (varianceE G = x ↔ Q) :=
      fun h h' => ⟨h.le, fun e => absurd e h.ne', fun e => absurd e h'⟩
    refine ⟨fun _ => wrap (lt_trans ?_ big) nc, fun he h => wrap (lt_trans ?_ big) np,
      fun _ _ => wrap big nc⟩
    · generalize (Fintype.card V : ℝ) = n at *
      have p1 : 0 < n - 1 := by linarith
      have p2 : 0 < n - 2 := by linarith
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos p1 p2]
    · obtain ⟨k, hk⟩ := he
      have : Fintype.card V = 4 ∨ Fintype.card V = 6 ∨ Fintype.card V = 8 ∨ Fintype.card V = 10 := by
        omega
      rcases this with h | h | h | h <;> rw [h] <;> norm_num

/-! ## The maximum: explicit graphs with a larger variance than the complete graph -/

section maximum

/-! coupon collector with one coupon left over -/

/-- `cc n j t`: probability that, `j` coupons being unseen, at least two are unseen after `t` draws -/
noncomputable def cc (n : ℝ) : ℕ → ℕ → ℝ
  | j, 0 => if 2 ≤ j then 1 else 0
  | j, t + 1 => (1 - j / n) * cc n j t + j / n * cc n (j - 1) t

theorem cc_small (n : ℝ) (t : ℕ) : cc n 0 t = 0 ∧ cc n 1 t = 0 := by
  induction t with
  | zero => simp [cc]
  | succ t ih => simp [cc, ih.1, ih.2]

theorem cc_bounds (n : ℝ) (hn : 1 ≤ n) (t : ℕ) : ∀ j : ℕ, (j : ℝ) ≤ n →
    0 ≤ cc n j t ∧ cc n j t ≤ j * (1 - 1 / n) ^ t := by
  have hn0 : 0 < n := by linarith
  have h1n : 0 ≤ 1 - 1 / n := by rw [sub_nonneg, div_le_one hn0]; exact hn
  induction t with
  | zero =>
    intro j _
    simp only [cc, pow_zero, mul_one]
    split_ifs with h
    · exact ⟨zero_le_one, by exact_mod_cast (by omega : 1 ≤ j)⟩
    · exact ⟨le_rfl, by positivity⟩
  | succ t ih =>
    intro j hj
    rcases Nat.lt_or_ge j 2 with h | h
    · have : cc n j (t + 1) = 0 := by
        obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
        · exact (cc_small n _).1
        · exact (cc_small n _).2
      rw [this]; exact ⟨le_rfl, by positivity⟩
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hi : (i : ℝ) ≤ n := by push_cast at hj; linarith
      obtain ⟨a1, a2⟩ := ih (i + 1) hj
      obtain ⟨b1, b2⟩ := ih i hi
      have c1 : 0 ≤ 1 - ((i + 1 : ℕ) : ℝ) / n := by rw [sub_nonneg, div_le_one hn0]; exact hj
      have c2 : 0 ≤ ((i + 1 : ℕ) : ℝ) / n := by positivity
      simp only [cc, Nat.add_sub_cancel]
      refine ⟨by positivity, ?_⟩
      calc _ ≤ (1 - ((i + 1 : ℕ) : ℝ) / n) * (((i + 1 : ℕ) : ℝ) * (1 - 1 / n) ^ t)
            + ((i + 1 : ℕ) : ℝ) / n * (i * (1 - 1 / n) ^ t) := by gcongr
        _ = _ := by
          rw [pow_succ]
          generalize (1 - 1 / n) ^ t = w
          push_cast; field_simp; ring

theorem cc_moments (n : ℝ) (hn : 1 ≤ n) : ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ n →
    ∑' t : ℕ, (2 * (t : ℝ) + 1) * cc n j t - (∑' t, cc n j t) ^ 2 =
      ∑ i ∈ Icc 2 j, (n ^ 2 / (i : ℝ) ^ 2 - n / i) := by
  have hn0 : 0 < n := by linarith
  have hq0 : 0 ≤ 1 - 1 / n := by rw [sub_nonneg, div_le_one hn0]; exact hn
  have hq1 : 1 - 1 / n < 1 := by have : 0 < 1 / n := by positivity
                                 linarith
  have hsum : ∀ j : ℕ, (j : ℝ) ≤ n →
      Summable (cc n j) ∧ Summable fun t : ℕ => (2 * (t : ℝ) + 1) * cc n j t := fun j hj =>
    summable_of_geom _ j _ hq0 hq1 (fun t => (cc_bounds n hn t j hj).1)
      fun t => (cc_bounds n hn t j hj).2
  intro j hj1
  induction j, hj1 using Nat.le_induction with
  | base => intro _; simp [(cc_small n _).2]
  | succ j hj1 ih =>
    intro hj
    have hj' : (j : ℝ) ≤ n := by push_cast at hj; linarith
    have ih := ih hj'
    obtain ⟨s1, s2⟩ := hsum _ hj
    obtain ⟨r1, r2⟩ := hsum _ hj'
    set A := ∑' t, cc n (j + 1) t with hA
    set W := ∑' t : ℕ, (2 * (t : ℝ) + 1) * cc n (j + 1) t with hW
    set A' := ∑' t, cc n j t with hA'
    set W' := ∑' t : ℕ, (2 * (t : ℝ) + 1) * cc n j t with hW'
    set p : ℝ := ((j + 1 : ℕ) : ℝ) / n with hp
    have hp0 : 0 < p := by positivity
    have z : cc n (j + 1) 0 = 1 := by simp only [cc]; rw [ite_eq_left (by omega)]
    have hrec : ∀ t, cc n (j + 1) (t + 1) = (1 - p) * cc n (j + 1) t + p * cc n j t := fun t => by
      simp only [cc, Nat.add_sub_cancel, hp]
    have eA : A = 1 + ((1 - p) * A + p * A') := by
      have h1 : A = cc n (j + 1) 0 + ∑' t, cc n (j + 1) (t + 1) := s1.tsum_eq_zero_add
      have h2 : ∑' t, cc n (j + 1) (t + 1) = (1 - p) * A + p * A' := by
        simp only [hrec]
        rw [(s1.mul_left _).tsum_add (r1.mul_left _), tsum_mul_left, tsum_mul_left]
      rw [z, h2] at h1; exact h1
    have eW : W = 1 + ((1 - p) * (W + 2 * A) + p * (W' + 2 * A')) := by
      have h1 : W = (2 * ((0 : ℕ) : ℝ) + 1) * cc n (j + 1) 0 +
          ∑' t : ℕ, (2 * ((t + 1 : ℕ) : ℝ) + 1) * cc n (j + 1) (t + 1) := s2.tsum_eq_zero_add
      have h2 : ∑' t : ℕ, (2 * ((t + 1 : ℕ) : ℝ) + 1) * cc n (j + 1) (t + 1) =
          (1 - p) * (W + 2 * A) + p * (W' + 2 * A') := by
        have : ∀ t : ℕ, (2 * ((t + 1 : ℕ) : ℝ) + 1) * cc n (j + 1) (t + 1) =
            (1 - p) * ((2 * (t : ℝ) + 1) * cc n (j + 1) t + 2 * cc n (j + 1) t)
            + p * ((2 * (t : ℝ) + 1) * cc n j t + 2 * cc n j t) := fun t => by
          rw [hrec]; push_cast; ring
        simp only [this]
        rw [((s2.add (s1.mul_left 2)).mul_left _).tsum_add ((r2.add (r1.mul_left 2)).mul_left _),
          tsum_mul_left, tsum_mul_left, s2.tsum_add (s1.mul_left 2), r2.tsum_add (r1.mul_left 2),
          tsum_mul_left, tsum_mul_left]
      rw [z, h2] at h1; simpa using h1
    rw [Finset.sum_Icc_succ_top (by omega), ← ih]
    have eA2 : A = 1 / p + A' := by field_simp; linarith
    have eW2 : W = 1 / p + 2 * (1 / p - 1) * A + W' + 2 * A' := by field_simp; linarith
    have hpp : n / ((j + 1 : ℕ) : ℝ) = 1 / p := by rw [hp]; field_simp
    have hpp2 : n ^ 2 / ((j + 1 : ℕ) : ℝ) ^ 2 = (1 / p) ^ 2 := by rw [← div_pow, hpp]
    rw [hpp, hpp2, eW2, eA2]; ring

theorem sum_inv_sq_le (m : ℕ) : ∑ i ∈ Icc 2 (m + 2), 1 / (i : ℝ) ^ 2 ≤ 3 / 4 - 1 / ((m : ℝ) + 2) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by ring, Finset.sum_Icc_succ_top (by omega)]
    have h : 1 / (((m + 2 + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 / ((m : ℝ) + 2) - 1 / ((m : ℝ) + 3) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have e : ((m + 1 : ℕ) : ℝ) + 2 = m + 3 := by push_cast; ring
    rw [e]; linarith

theorem cc_var_le (n : ℕ) (hn : 2 ≤ n) :
    ∑' t : ℕ, (2 * (t : ℝ) + 1) * cc n n t - (∑' t, cc (n : ℝ) n t) ^ 2 ≤ 3 / 4 * (n : ℝ) ^ 2 := by
  rw [cc_moments n (by exact_mod_cast (by omega : 1 ≤ n)) n (by omega) le_rfl]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  calc ∑ i ∈ Icc 2 (m + 2), (((m + 2 : ℕ) : ℝ) ^ 2 / (i : ℝ) ^ 2 - ((m + 2 : ℕ) : ℝ) / i)
      ≤ ∑ i ∈ Icc 2 (m + 2), ((m + 2 : ℕ) : ℝ) ^ 2 * (1 / (i : ℝ) ^ 2) := by
        refine sum_le_sum fun i _ => ?_
        have : 0 ≤ ((m + 2 : ℕ) : ℝ) / i := by positivity
        rw [mul_one_div]; linarith
    _ = ((m + 2 : ℕ) : ℝ) ^ 2 * ∑ i ∈ Icc 2 (m + 2), 1 / (i : ℝ) ^ 2 := by rw [mul_sum]
    _ ≤ ((m + 2 : ℕ) : ℝ) ^ 2 * (3 / 4) := by
        have := sum_inv_sq_le m
        have h0 : (0 : ℝ) ≤ 1 / ((m : ℝ) + 2) := by positivity
        gcongr; linarith
    _ = _ := by ring

/-- The graph `G_r`. -/
def Gr (r : ℕ) : SimpleGraph (Option ((Fin r → ZMod 2) × Bool)) where
  Adj x y := match x, y with
    | none, none => False
    | none, some q => q.2 = false
    | some p, none => p.2 = false
    | some p, some q => p ≠ q ∧ p.1 ⬝ᵥ q.1 = 0
  symm := ⟨by
    rintro (_ | p) (_ | q) h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, by rw [dotProduct_comm]; exact h.2⟩⟩
  loopless := ⟨by
    rintro (_ | p) h
    · exact h
    · exact h.1 rfl⟩

variable {r : ℕ}

theorem adj_ns (i : Fin r → ZMod 2) (b : Bool) : (Gr r).Adj none (some (i, b)) ↔ b = false := Iff.rfl
theorem adj_ss (i j : Fin r → ZMod 2) (b b' : Bool) :
    (Gr r).Adj (some (i, b)) (some (j, b')) ↔ (i, b) ≠ (j, b') ∧ i ⬝ᵥ j = 0 := Iff.rfl

theorem reach_hub (x) : (Gr r).Reachable (some (0, false)) x := by
  rcases x with _ | ⟨i, b⟩
  · exact ((adj_ns 0 false).2 rfl).symm.reachable
  · by_cases h : ((0 : Fin r → ZMod 2), false) = (i, b)
    · rw [h]
    · exact ((adj_ss _ _ _ _).2 ⟨h, zero_dotProduct _⟩).reachable

theorem Gr_connected (r : ℕ) : (Gr r).Connected :=
  { preconnected := fun x y => (reach_hub x).symm.trans (reach_hub y)
    nonempty := ⟨none⟩ }

theorem dist_ne_of_adj {s x y : Option ((Fin r → ZMod 2) × Bool)} (h : (Gr r).Adj s x)
    (h' : ¬ (Gr r).Adj s y) : (Gr r).dist s x ≠ (Gr r).dist s y := by
  rw [SimpleGraph.dist_eq_one_iff_adj.2 h]
  exact fun e => h' (SimpleGraph.dist_eq_one_iff_adj.1 e.symm)

theorem dist_self_ne {x y : Option ((Fin r → ZMod 2) × Bool)} (h : x ≠ y) :
    (Gr r).dist x x ≠ (Gr r).dist x y := by
  rw [SimpleGraph.dist_self]
  exact fun e => h (((Gr_connected r).dist_eq_zero_iff).1 e.symm)

/-- the pair `(i,false),(i,true)` is only resolved by itself and by `none` -/
theorem twin {i : Fin r → ZMod 2} {s : Option ((Fin r → ZMod 2) × Bool)} (h0 : s ≠ none)
    (h1 : s ≠ some (i, false)) (h2 : s ≠ some (i, true)) :
    (Gr r).dist s (some (i, false)) = (Gr r).dist s (some (i, true)) := by
  obtain ⟨l, b, rfl⟩ : ∃ l b, s = some (l, b) := by
    rcases s with _ | ⟨l, b⟩
    · exact absurd rfl h0
    · exact ⟨l, b, rfl⟩
  have n1 : (l, b) ≠ (i, false) := fun e => h1 (by rw [e])
  have n2 : (l, b) ≠ (i, true) := fun e => h2 (by rw [e])
  by_cases hli : l ⬝ᵥ i = 0
  · rw [SimpleGraph.dist_eq_one_iff_adj.2 ((adj_ss _ _ _ _).2 ⟨n1, hli⟩),
      SimpleGraph.dist_eq_one_iff_adj.2 ((adj_ss _ _ _ _).2 ⟨n2, hli⟩)]
  · have key : ∀ c, (l, b) ≠ (i, c) → (Gr r).dist (some (l, b)) (some (i, c)) = 2 := by
      intro c hc
      have hl : l ≠ 0 := fun e => hli (by rw [e, zero_dotProduct])
      have hi : i ≠ 0 := fun e => hli (by rw [e, dotProduct_zero])
      have a1 : (Gr r).Adj (some (l, b)) (some (0, false)) :=
        (adj_ss _ _ _ _).2 ⟨fun e => hl (congrArg Prod.fst e), dotProduct_zero _⟩
      have a2 : (Gr r).Adj (some (0, false)) (some (i, c)) :=
        (adj_ss _ _ _ _).2 ⟨fun e => hi (congrArg Prod.fst e).symm, zero_dotProduct _⟩
      have le : (Gr r).dist (some (l, b)) (some (i, c)) ≤ 2 :=
        SimpleGraph.dist_le (.cons a1 (.cons a2 .nil))
      have ne0 : (Gr r).dist (some (l, b)) (some (i, c)) ≠ 0 := fun e =>
        hc (Option.some.inj (((Gr_connected r).dist_eq_zero_iff).1 e))
      have ne1 : (Gr r).dist (some (l, b)) (some (i, c)) ≠ 1 := fun e =>
        hli ((adj_ss _ _ _ _).1 (SimpleGraph.dist_eq_one_iff_adj.1 e)).2
      omega
    rw [key _ n1, key _ n2]

theorem zmod2 (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

open Classical in
/-- vertices that resolve `x,y` -/
noncomputable def D (x y : Option ((Fin r → ZMod 2) × Bool)) :
    Finset (Option ((Fin r → ZMod 2) × Bool)) :=
  univ.filter fun s => (Gr r).dist s x ≠ (Gr r).dist s y

theorem D_comm (x y : Option ((Fin r → ZMod 2) × Bool)) : D x y = D y x := by
  unfold D; congr 1; ext s; exact ne_comm

theorem D_none (i : Fin r → ZMod 2) (b : Bool) : 2 ^ r ≤ (D none (some (i, b))).card := by
  have hc : Fintype.card (Fin r → ZMod 2) = 2 ^ r := by simp [ZMod.card]
  rw [← hc, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun l => some (l, decide (l ⬝ᵥ i = 0))) (fun l _ => ?_)
    (fun l _ l' _ h => congrArg Prod.fst (Option.some.inj h))
  simp only [D, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
  by_cases e : (some (l, decide (l ⬝ᵥ i = 0)) : Option ((Fin r → ZMod 2) × Bool)) = some (i, b)
  · rw [e]; exact (dist_self_ne (by simp)).symm
  · have e' : (l, decide (l ⬝ᵥ i = 0)) ≠ (i, b) := fun h => e (by rw [h])
    by_cases h : l ⬝ᵥ i = 0
    · refine (dist_ne_of_adj ((adj_ss _ _ _ _).2 ⟨e', h⟩) fun h' => ?_).symm
      have := (adj_ns _ _).1 h'.symm
      simp [h] at this
    · refine dist_ne_of_adj ((adj_ns _ _).2 (by simp [h])).symm fun h' => h ((adj_ss _ _ _ _).1 h').2

theorem D_some {i j : Fin r → ZMod 2} (hij : i ≠ j) (b b' : Bool) :
    2 ^ r ≤ (D (some (i, b)) (some (j, b'))).card := by
  have hc : Fintype.card (Fin r → ZMod 2) = 2 ^ r := by simp [ZMod.card]
  rw [← hc, ← Finset.card_univ]
  obtain ⟨e, he⟩ : ∃ e, i e ≠ j e := by by_contra h; push Not at h; exact hij (funext h)
  have hE : ∀ l : Fin r → ZMod 2, l ⬝ᵥ i = l ⬝ᵥ j →
      (l + Pi.single e 1) ⬝ᵥ i ≠ (l + Pi.single e 1) ⬝ᵥ j := by
    intro l hl h
    rw [add_dotProduct, add_dotProduct, hl, single_one_dotProduct, single_one_dotProduct] at h
    exact he (add_left_cancel h)
  refine Finset.card_le_card_of_injOn
    (fun l => if l ⬝ᵥ i = l ⬝ᵥ j then some (l + Pi.single e 1, false) else some (l, true))
    (fun l _ => ?_) (fun l _ l' _ h => ?_)
  · have main : ∀ (m : Fin r → ZMod 2) (c : Bool), m ⬝ᵥ i ≠ m ⬝ᵥ j →
        some (m, c) ∈ D (some (i, b)) (some (j, b')) := by
      intro m c hm
      simp only [D, mem_filter, mem_univ, true_and]
      have hne : (some (i, b) : Option ((Fin r → ZMod 2) × Bool)) ≠ some (j, b') := fun h =>
        hij (congrArg Prod.fst (Option.some.inj h))
      by_cases h1 : (m, c) = (i, b)
      · rw [h1]; exact dist_self_ne hne
      by_cases h2 : (m, c) = (j, b')
      · rw [h2]; exact (dist_self_ne hne.symm).symm
      rcases zmod2 (m ⬝ᵥ i) with h | h
      · exact dist_ne_of_adj ((adj_ss _ _ _ _).2 ⟨h1, h⟩) fun h' =>
          hm (h.trans ((adj_ss _ _ _ _).1 h').2.symm)
      · have h3 : m ⬝ᵥ j = 0 := (zmod2 _).resolve_right fun h' => hm (h.trans h'.symm)
        exact (dist_ne_of_adj ((adj_ss _ _ _ _).2 ⟨h2, h3⟩) fun h' =>
          hm (((adj_ss _ _ _ _).1 h').2.trans h3.symm)).symm
    by_cases hl : l ⬝ᵥ i = l ⬝ᵥ j
    · simp only [hl, ite_true]; exact main _ _ (hE l hl)
    · simp only [hl, ite_false]; exact main _ _ hl
  · by_cases hl : l ⬝ᵥ i = l ⬝ᵥ j <;> by_cases hl' : l' ⬝ᵥ i = l' ⬝ᵥ j <;>
      simp only [hl, hl', ite_true, ite_false, Option.some.injEq, Prod.mk.injEq, and_true,
        add_left_inj, reduceCtorEq, and_false] at h
    · exact h
    · exact h

/-- every pair is resolved by `none` or by at least `2^r` vertices -/
theorem key {x y : Option ((Fin r → ZMod 2) × Bool)} (h : x ≠ y) :
    (Gr r).dist none x ≠ (Gr r).dist none y ∨ 2 ^ r ≤ (D x y).card := by
  rcases x with _ | ⟨i, b⟩ <;> rcases y with _ | ⟨j, b'⟩
  · exact absurd rfl h
  · exact Or.inr (D_none _ _)
  · rw [D_comm]; exact Or.inr (D_none _ _)
  · by_cases hij : i = j
    · subst hij
      left
      have hb : b ≠ b' := fun e => h (by rw [e])
      cases b <;> cases b'
      · exact absurd rfl hb
      · exact dist_ne_of_adj ((adj_ns _ _).2 rfl) fun h' => by simpa using (adj_ns _ _).1 h'
      · exact (dist_ne_of_adj ((adj_ns _ _).2 rfl) fun h' => by simpa using (adj_ns _ _).1 h').symm
      · exact absurd rfl hb
    · exact Or.inr (D_some hij _ _)
theorem card_V (r : ℕ) : Fintype.card (Option ((Fin r → ZMod 2) × Bool)) = 2 * 2 ^ r + 1 := by
  simp [ZMod.card, mul_comm]

theorem upper_nat (r t : ℕ) : by classical exact
    (univ.filter fun f : Fin t → Option ((Fin r → ZMod 2) × Bool) =>
      ¬ Resolves (Gr r) (Set.range f)).card ≤
      (2 * 2 ^ r) ^ t + (2 * 2 ^ r + 1) ^ 2 * (2 ^ r + 1) ^ t := by
  classical
  set P : Finset (Option ((Fin r → ZMod 2) × Bool) × Option ((Fin r → ZMod 2) × Bool)) :=
    univ.filter fun p => 2 ^ r ≤ (D p.1 p.2).card with hP
  have sub : (univ.filter fun f : Fin t → Option ((Fin r → ZMod 2) × Bool) =>
      ¬ Resolves (Gr r) (Set.range f)) ⊆
      (univ.filter fun f : Fin t → Option ((Fin r → ZMod 2) × Bool) => ∀ a, f a ∉ ({none} : Finset _)) ∪
      P.biUnion fun p => univ.filter fun f : Fin t → Option ((Fin r → ZMod 2) × Bool) =>
        ∀ a, f a ∉ D p.1 p.2 := by
    intro f hf
    simp only [mem_filter, mem_univ, true_and, Resolves, not_forall] at hf
    obtain ⟨x, y, hxy, hs⟩ := hf
    have hs' : ∀ a, (Gr r).dist (f a) x = (Gr r).dist (f a) y := fun a => by
      by_contra h; exact hs ⟨f a, ⟨a, rfl⟩, h⟩
    rw [mem_union]
    rcases key hxy with h | h
    · left
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact fun a ha => h (by rw [← ha]; exact hs' a)
    · right
      rw [mem_biUnion]
      refine ⟨(x, y), by simp only [hP, mem_filter, mem_univ, true_and]; exact h, ?_⟩
      simp only [D, mem_filter, mem_univ, true_and, not_not]
      exact hs'
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · rw [avoid_card, card_V, card_singleton]; simp
  · calc _ ≤ ∑ p ∈ P, (univ.filter fun f : Fin t → Option ((Fin r → ZMod 2) × Bool) =>
        ∀ a, f a ∉ D p.1 p.2).card := card_biUnion_le
      _ ≤ ∑ p ∈ P, (2 ^ r + 1) ^ t := by
        refine sum_le_sum fun p hp => ?_
        rw [avoid_card, card_V]
        refine Nat.pow_le_pow_left ?_ t
        have := (mem_filter.1 hp).2
        omega
      _ = P.card * (2 ^ r + 1) ^ t := by rw [sum_const, smul_eq_mul]
      _ ≤ (2 * 2 ^ r + 1) ^ 2 * (2 ^ r + 1) ^ t := by
        refine Nat.mul_le_mul_right _ ((card_le_univ P).trans ?_)
        rw [Fintype.card_prod, card_V, sq]

/-- the three vertices that resolve the pair of index `i` -/
def T (i : Fin r → ZMod 2) : Finset (Option ((Fin r → ZMod 2) × Bool)) :=
  {none, some (i, false), some (i, true)}

theorem T_card (i : Fin r → ZMod 2) : (T i).card = 3 := by
  unfold T; rw [card_insert_of_notMem (by simp), card_pair (by simp)]

theorem T_union {i j : Fin r → ZMod 2} (h : i ≠ j) : (T i ∪ T j).card = 5 := by
  have : T i ∪ T j = {none, some (i, false), some (i, true), some (j, false), some (j, true)} := by
    unfold T; ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto
  rw [this, card_insert_of_notMem (by simp), card_insert_of_notMem (by simp [h]),
    card_insert_of_notMem (by simp [h]), card_pair (by simp)]

theorem lower_nat (r t : ℕ) (hr : 1 ≤ r) : by classical exact
    (2 : ℝ) ^ r * (2 * 2 ^ r - 2) ^ t * (2 * 2 ^ r) ^ t ≤
      ((univ.filter fun f : Fin t → Option ((Fin r → ZMod 2) × Bool) =>
        ¬ Resolves (Gr r) (Set.range f)).card : ℝ) *
        ((2 * 2 ^ r) ^ t + 2 ^ r * (2 * 2 ^ r - 2) ^ t) := by
  classical
  have hk : 2 ≤ 2 ^ r := by calc 2 = 2 ^ 1 := rfl
                              _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have hkR : (2 : ℝ) ≤ 2 ^ r := by exact_mod_cast hk
  have hcF : (Fintype.card (Fin r → ZMod 2) : ℝ) = 2 ^ r := by simp [ZMod.card]
  set ind : (Fin r → ZMod 2) → (Fin t → Option ((Fin r → ZMod 2) × Bool)) → ℝ :=
    fun i f => if ∀ a, f a ∉ T i then 1 else 0 with hind
  set N := univ.filter fun f : Fin t → Option ((Fin r → ZMod 2) × Bool) => ∃ i, ∀ a, f a ∉ T i with hN
  have hNsub : N ⊆ univ.filter fun f : Fin t → Option ((Fin r → ZMod 2) × Bool) =>
      ¬ Resolves (Gr r) (Set.range f) := by
    intro f hf
    obtain ⟨i, hi⟩ := (mem_filter.1 hf).2
    refine mem_filter.2 ⟨mem_univ _, fun hR => ?_⟩
    obtain ⟨s, ⟨a, rfl⟩, hs⟩ := hR (some (i, false)) (some (i, true)) (by simp)
    have := hi a
    simp only [T, mem_insert, mem_singleton, not_or] at this
    exact hs (twin this.1 this.2.1 this.2.2)
  have c1 : ∀ i, ∑ f, ind i f = (2 * 2 ^ r - 2 : ℝ) ^ t := by
    intro i
    simp only [hind, sum_boole]
    rw [avoid_card, card_V, T_card]
    have h3 : ((2 * 2 ^ r + 1 - 3 : ℕ) : ℝ) = 2 * 2 ^ r - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [Nat.cast_pow, h3]
  have c2 : ∀ i j, ∑ f, ind i f * ind j f ≤
      (if i = j then (2 * 2 ^ r - 2 : ℝ) ^ t else 0) + (2 * 2 ^ r - 4 : ℝ) ^ t := by
    intro i j
    have e : ∀ f, ind i f * ind j f = if ∀ a, f a ∉ T i ∪ T j then (1 : ℝ) else 0 := by
      intro f
      simp only [hind, mem_union, not_or, forall_and]
      split_ifs <;> simp_all
    by_cases h : i = j
    · subst h
      have : ∀ f, ind i f * ind i f = ind i f := by intro f; simp only [hind]; split_ifs <;> simp
      simp only [this, c1, ite_true]
      have : (0 : ℝ) ≤ (2 * 2 ^ r - 4) ^ t := pow_nonneg (by linarith) t
      linarith
    · simp only [e, sum_boole, h, ite_false, zero_add]
      rw [avoid_card, card_V, T_union h]
      rcases Nat.lt_or_ge (2 * 2 ^ r + 1) 5 with h' | h'
      · omega
      · have h5 : ((2 * 2 ^ r + 1 - 5 : ℕ) : ℝ) = 2 * 2 ^ r - 4 := by
          rw [Nat.cast_sub h']; push_cast; ring
        rw [Nat.cast_pow, h5]
  have s1 : ∑ f ∈ N, ∑ i, ind i f = 2 ^ r * (2 * 2 ^ r - 2 : ℝ) ^ t := by
    have : ∑ f ∈ N, ∑ i, ind i f = ∑ f, ∑ i, ind i f := by
      refine sum_subset (subset_univ _) fun f _ hf => sum_eq_zero fun i _ => ?_
      simp only [hN, mem_filter, mem_univ, true_and, not_exists] at hf
      simp only [hind]; exact ite_eq_right (hf i)
    rw [this, sum_comm]
    simp only [c1, sum_const, card_univ, nsmul_eq_mul, hcF]
  have s2 : ∑ f ∈ N, (∑ i, ind i f) ^ 2 ≤
      2 ^ r * (2 * 2 ^ r - 2 : ℝ) ^ t + (2 ^ r) ^ 2 * (2 * 2 ^ r - 4 : ℝ) ^ t := by
    calc ∑ f ∈ N, (∑ i, ind i f) ^ 2 ≤ ∑ f, (∑ i, ind i f) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      _ = ∑ i, ∑ j, ∑ f, ind i f * ind j f := by
          simp only [sq, sum_mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun i _ => sum_comm
      _ ≤ ∑ i : Fin r → ZMod 2, ∑ j, ((if i = j then (2 * 2 ^ r - 2 : ℝ) ^ t else 0)
            + (2 * 2 ^ r - 4 : ℝ) ^ t) := sum_le_sum fun i _ => sum_le_sum fun j _ => c2 i j
      _ = _ := by
          simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
            nsmul_eq_mul, hcF]
          ring
  have cs : (∑ f ∈ N, ∑ i, ind i f) ^ 2 ≤ N.card * ∑ f ∈ N, (∑ i, ind i f) ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq N (fun _ => (1 : ℝ)) (fun f => ∑ i, ind i f)
    simpa using this
  rw [s1] at cs
  have hNN : (N.card : ℝ) ≤ ((univ.filter fun f : Fin t → Option ((Fin r → ZMod 2) × Bool) =>
        ¬ Resolves (Gr r) (Set.range f)).card : ℝ) := by exact_mod_cast card_le_card hNsub
  set k : ℝ := 2 ^ r
  set a : ℝ := (2 * k - 2) ^ t with ha
  set b : ℝ := (2 * k - 4) ^ t with hb
  set p : ℝ := (2 * k) ^ t with hp
  have a0 : 0 < a := pow_pos (by linarith) t
  have b0 : 0 ≤ b := pow_nonneg (by linarith) t
  have p0 : 0 < p := pow_pos (by linarith) t
  have k0 : 0 < k := by linarith
  have hbp : b * p ≤ a ^ 2 := by
    rw [ha, hb, hp, ← mul_pow, ← pow_mul, mul_comm t 2, pow_mul]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith) t
  have N0 : (0 : ℝ) ≤ N.card := by positivity
  have h1 : (k * a) ^ 2 ≤ N.card * (k * a + k ^ 2 * b) := cs.trans (mul_le_mul_of_nonneg_left s2 N0)
  have h2 : (k * a) * (k * a * p) ≤ (k * a) * (N.card * (p + k * a)) := by
    calc (k * a) * (k * a * p) = (k * a) ^ 2 * p := by ring
      _ ≤ N.card * (k * a + k ^ 2 * b) * p := mul_le_mul_of_nonneg_right h1 p0.le
      _ = N.card * (k * a * p + k ^ 2 * (b * p)) := by ring
      _ ≤ N.card * (k * a * p + k ^ 2 * a ^ 2) := by gcongr
      _ = _ := by ring
  have h3 := le_of_mul_le_mul_left h2 (by positivity)
  exact h3.trans (mul_le_mul_of_nonneg_right hNN (by positivity))

/-! ### the complete graph -/

section complete
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem dist_top (s x : V) : (⊤ : SimpleGraph V).dist s x = if s = x then 0 else 1 := by
  split_ifs with h
  · rw [h, SimpleGraph.dist_self]
  · exact SimpleGraph.dist_eq_one_iff_adj.2 ((SimpleGraph.top_adj _ _).2 h)

theorem not_resolves_top (S : Set V) :
    ¬ Resolves (⊤ : SimpleGraph V) S ↔ ∃ x y : V, x ≠ y ∧ x ∉ S ∧ y ∉ S := by
  unfold Resolves
  push Not
  constructor
  · rintro ⟨x, y, hxy, h⟩
    refine ⟨x, y, hxy, fun hx => ?_, fun hy => ?_⟩
    · have := h x hx; rw [dist_top, dist_top] at this; simp [hxy] at this
    · have := h y hy; rw [dist_top, dist_top] at this; simp [hxy.symm] at this
  · rintro ⟨x, y, hxy, hx, hy⟩
    refine ⟨x, y, hxy, fun s hs => ?_⟩
    have h1 : s ≠ x := fun e => hx (e ▸ hs)
    have h2 : s ≠ y := fun e => hy (e ▸ hs)
    rw [dist_top, dist_top]; simp [h1, h2]

open Classical in
/-- sequences after which, together with `S`, two vertices are still unseen -/
noncomputable def uns (S : Finset V) (t : ℕ) : ℝ :=
  ∑ f : Fin t → V, if ∃ x y : V, x ≠ y ∧ (x ∉ S ∧ ∀ a, f a ≠ x) ∧ (y ∉ S ∧ ∀ a, f a ≠ y)
    then (1 : ℝ) else 0

theorem uns_succ (S : Finset V) (t : ℕ) : uns S (t + 1) = ∑ v, uns (insert v S) t := by
  classical
  unfold uns
  rw [← (Fin.consEquiv fun _ : Fin (t + 1) => V).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => sum_congr rfl fun g _ => ?_
  refine if_congr ?_ rfl rfl
  refine exists_congr fun x => exists_congr fun y => and_congr_right fun _ => ?_
  have key : ∀ z : V, (z ∉ S ∧ ∀ a, (Fin.consEquiv fun _ : Fin (t + 1) => V) (v, g) a ≠ z) ↔
      (z ∉ insert v S ∧ ∀ a, g a ≠ z) := by
    intro z
    rw [Fin.forall_fin_succ, mem_insert, not_or]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨⟨fun e => b e.symm, a⟩, c⟩
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨b, fun e => a e.symm, c⟩
  rw [key, key]

theorem uns_eq [Nonempty V] (t : ℕ) : ∀ S : Finset V,
    uns S t = (Fintype.card V : ℝ) ^ t * cc (Fintype.card V) (Sᶜ.card) t := by
  classical
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  induction t with
  | zero =>
    intro S
    unfold uns
    rw [Fintype.sum_unique]
    simp only [cc, pow_zero, one_mul]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨x, y, h, hx, hy⟩
      exact one_lt_card.2 ⟨x, mem_compl.2 hx.1, y, mem_compl.2 hy.1, h⟩
    · intro h
      obtain ⟨x, hx, y, hy, h⟩ := one_lt_card.1 h
      exact ⟨x, y, h, ⟨mem_compl.1 hx, fun a => a.elim0⟩, ⟨mem_compl.1 hy, fun a => a.elim0⟩⟩
  | succ t ih =>
    intro S
    rw [uns_succ]
    simp only [ih]
    rw [← mul_sum, ← sum_add_sum_compl S]
    have e1 : ∑ v ∈ S, cc (Fintype.card V) ((insert v S)ᶜ.card) t =
        S.card * cc (Fintype.card V) (Sᶜ.card) t := by
      rw [sum_congr rfl fun v hv => by rw [insert_eq_of_mem hv], sum_const, nsmul_eq_mul]
    have e2 : ∑ v ∈ Sᶜ, cc (Fintype.card V) ((insert v S)ᶜ.card) t =
        Sᶜ.card * cc (Fintype.card V) (Sᶜ.card - 1) t := by
      rw [sum_congr rfl fun v hv => by rw [compl_insert, card_erase_of_mem hv], sum_const,
        nsmul_eq_mul]
    have e3 : (S.card : ℝ) = Fintype.card V - Sᶜ.card := by
      have := card_add_card_compl S
      rw [eq_sub_iff_add_eq]; exact_mod_cast this
    rw [e1, e2, e3]
    simp only [cc]
    rw [pow_succ]
    generalize (Fintype.card V : ℝ) ^ t = P
    field_simp

theorem surv_top [Nonempty V] (t : ℕ) :
    surv (⊤ : SimpleGraph V) t = cc (Fintype.card V) (Fintype.card V) t := by
  classical
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h : ((univ.filter fun f : Fin t → V => ¬ Resolves (⊤ : SimpleGraph V) (Set.range f)).card : ℝ)
      = uns (∅ : Finset V) t := by
    unfold uns
    rw [sum_boole]
    congr 2
    refine filter_congr fun f _ => ?_
    rw [not_resolves_top]
    simp only [Set.mem_range, not_exists, notMem_empty, not_false_iff, true_and]
  unfold surv
  rw [h, uns_eq, compl_empty, card_univ, mul_div_cancel_left₀ _ (by positivity)]

end complete

/-! ### numerics -/

theorem sum_lower (n D : ℝ) (hn : 0 < n) (L : ℕ) :
    n ^ 2 / 2 - n ^ 2 * ((1 - 1 / n) ^ L) ^ 2 / 2 - n * L * (1 - 1 / n) ^ L
      - (D + 1) * n * (1 - (1 - 1 / n) ^ L) ≤
    ∑ t ∈ range L, (1 - 1 / n) ^ t * (t - n * (1 - (1 - 1 / n) ^ t) - D) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ]
    have e : (n ^ 2 / 2 - n ^ 2 * ((1 - 1 / n) ^ L) ^ 2 / 2 - n * L * (1 - 1 / n) ^ L
      - (D + 1) * n * (1 - (1 - 1 / n) ^ L)) + (1 - 1 / n) ^ L * (L - n * (1 - (1 - 1 / n) ^ L) - D)
      - (n ^ 2 / 2 - n ^ 2 * ((1 - 1 / n) ^ (L + 1)) ^ 2 / 2 - n * ((L + 1 : ℕ) : ℝ) * (1 - 1 / n) ^ (L + 1)
      - (D + 1) * n * (1 - (1 - 1 / n) ^ (L + 1))) = ((1 - 1 / n) ^ L) ^ 2 / 2 := by
      rw [pow_succ (1 - 1 / n) L]
      generalize (1 - 1 / n) ^ L = Q
      push_cast
      field_simp
      ring
    have : 0 ≤ ((1 - 1 / n) ^ L) ^ 2 / 2 := by positivity
    linarith

theorem Q_le (n : ℕ) (hn : 1 ≤ n) : (1 - 1 / (n : ℝ)) ^ (4 * n) ≤ 1 / 54 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : 0 ≤ 1 - 1 / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hn0]; exact_mod_cast hn
  have h1 : 1 - 1 / (n : ℝ) ≤ Real.exp (-(1 / n)) := by
    have := Real.add_one_le_exp (-(1 / (n : ℝ))); linarith
  calc (1 - 1 / (n : ℝ)) ^ (4 * n) ≤ Real.exp (-(1 / n)) ^ (4 * n) := pow_le_pow_left₀ h0 h1 _
    _ = Real.exp (-4) := by
        rw [← Real.exp_natCast_mul]; congr 1; push_cast; field_simp
    _ ≤ 1 / 54 := by
        rw [Real.exp_neg, ← one_div]
        apply one_div_le_one_div_of_le (by norm_num)
        have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [this]
        have h := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 8
        have h' : (2.718 : ℝ) ≤ Real.exp 1 := by
          refine le_trans ?_ h
          simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial]
          norm_num
        calc (54 : ℝ) ≤ 2.718 ^ 4 := by norm_num
          _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) h' 4

theorem numeric (S : ℕ → ℝ) (n : ℕ) (D : ℝ) (hn : 1 ≤ n) (h1 : ∀ t, S t ≤ 1)
    (hI : ∀ t, ∑ s ∈ range t, S s ≤ n * (1 - (1 - 1 / (n : ℝ)) ^ t) + D)
    (hS : ∀ t < 4 * n, 32 / 33 * (1 - 1 / (n : ℝ)) ^ t ≤ S t) (hD0 : 0 ≤ D)
    (hD : 100 * (D + 1) ≤ n) :
    4 / 5 * (n : ℝ) ^ 2 ≤ 2 * ∑ t ∈ range (4 * n), S t * ∑ s ∈ range t, (1 - S s) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have q0 : 0 ≤ 1 - 1 / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hn0]; exact_mod_cast hn
  have step : ∑ t ∈ range (4 * n), 32 / 33 *
      ((1 - 1 / (n : ℝ)) ^ t * (t - n * (1 - (1 - 1 / (n : ℝ)) ^ t) - D)) ≤
      ∑ t ∈ range (4 * n), S t * ∑ s ∈ range t, (1 - S s) := by
    refine sum_le_sum fun t ht => ?_
    have e : ∑ s ∈ range t, (1 - S s) = t - ∑ s ∈ range t, S s := by
      rw [sum_sub_distrib]; simp
    have i0 : 0 ≤ ∑ s ∈ range t, (1 - S s) := sum_nonneg fun s _ => sub_nonneg.2 (h1 s)
    have i1 : t - n * (1 - (1 - 1 / (n : ℝ)) ^ t) - D ≤ ∑ s ∈ range t, (1 - S s) := by
      rw [e]; have := hI t; linarith
    calc 32 / 33 * ((1 - 1 / (n : ℝ)) ^ t * (t - n * (1 - (1 - 1 / (n : ℝ)) ^ t) - D))
        = 32 / 33 * (1 - 1 / (n : ℝ)) ^ t * (t - n * (1 - (1 - 1 / (n : ℝ)) ^ t) - D) := by ring
      _ ≤ 32 / 33 * (1 - 1 / (n : ℝ)) ^ t * ∑ s ∈ range t, (1 - S s) :=
          mul_le_mul_of_nonneg_left i1 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hS t (mem_range.1 ht)) i0
  rw [← mul_sum] at step
  have low := sum_lower (n : ℝ) D hn0 (4 * n)
  have hQ := Q_le n hn
  have hQ0 : 0 ≤ (1 - 1 / (n : ℝ)) ^ (4 * n) := by positivity
  set Q := (1 - 1 / (n : ℝ)) ^ (4 * n)
  push_cast at low
  have n2 : 0 < (n : ℝ) ^ 2 := by positivity
  have t1 : (n : ℝ) ^ 2 * Q ≤ (n : ℝ) ^ 2 * (1 / 54) := mul_le_mul_of_nonneg_left hQ n2.le
  have t2 : (n : ℝ) ^ 2 * Q ^ 2 ≤ (n : ℝ) ^ 2 * (1 / 54) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQ0 hQ 2) n2.le
  have t3 : (D + 1) * n * (1 - Q) ≤ (n : ℝ) ^ 2 / 100 := by
    calc (D + 1) * n * (1 - Q) ≤ (D + 1) * n * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (n / 100) * n * 1 := by gcongr; linarith
      _ = _ := by ring
  nlinarith [step, low, t1, t2, t3]

/-- tail of the bad events -/
theorem tail_sum (e : ℕ → ℝ) (s₀ : ℕ) (h0 : ∀ s, 0 ≤ e s) (h1 : ∀ s, e s ≤ 1)
    (h2 : ∀ j, e (s₀ + j) ≤ (3 / 5) ^ j) (t : ℕ) : ∑ s ∈ range t, e s ≤ s₀ + 5 / 2 := by
  have a : ∀ m, ∑ s ∈ range (s₀ + m), e s ≤ s₀ + 5 / 2 * (1 - (3 / 5) ^ m) := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.add_zero, pow_zero, sub_self, mul_zero, add_zero]
      calc ∑ s ∈ range s₀, e s ≤ ∑ s ∈ range s₀, (1 : ℝ) := sum_le_sum fun s _ => h1 s
        _ = s₀ := by simp
    | succ m ih =>
      rw [← Nat.add_assoc, sum_range_succ, pow_succ]
      have := h2 m
      linarith
  calc ∑ s ∈ range t, e s ≤ ∑ s ∈ range (s₀ + t), e s :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun s _ _ => h0 s
    _ ≤ _ := a t
    _ ≤ _ := by have : (0 : ℝ) ≤ (3 / 5) ^ t := by positivity
                linarith

theorem variance_top_le {V : Type*} [Fintype V] (hV : 2 ≤ Fintype.card V) :
    variance (⊤ : SimpleGraph V) ≤ 3 / 4 * (Fintype.card V : ℝ) ^ 2 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  unfold variance mean
  simp only [surv_top]
  exact cc_var_le _ hV

theorem surv_Gr_le (r t : ℕ) (hr : 1 ≤ r) :
    surv (Gr r) t ≤ (1 - 1 / ((2 * 2 ^ r + 1 : ℕ) : ℝ)) ^ t +
      (2 * 2 ^ r + 1) ^ 2 * (3 / 5) ^ t := by
  classical
  have hk : (2 : ℝ) ≤ 2 ^ r := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hr
  have h : ((univ.filter fun f : Fin t → Option ((Fin r → ZMod 2) × Bool) =>
      ¬ Resolves (Gr r) (Set.range f)).card : ℝ) ≤
      (2 * 2 ^ r) ^ t + (2 * 2 ^ r + 1) ^ 2 * (2 ^ r + 1) ^ t := by exact_mod_cast upper_nat r t
  unfold surv
  rw [card_V, div_le_iff₀ (by positivity)]
  push_cast
  set k : ℝ := 2 ^ r
  have e : (1 - 1 / (2 * k + 1)) ^ t * (2 * k + 1) ^ t = (2 * k) ^ t := by
    rw [← mul_pow]; congr 1; field_simp; ring
  have e2 : (k + 1) ^ t ≤ (3 / 5) ^ t * (2 * k + 1) ^ t := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) t
  calc _ ≤ _ := h
    _ ≤ (2 * k) ^ t + (2 * k + 1) ^ 2 * ((3 / 5) ^ t * (2 * k + 1) ^ t) := by gcongr
    _ = _ := by rw [← e]; ring

theorem lower_cond (r t : ℕ) (hr : 22 ≤ r) (ht : t < 4 * (2 * 2 ^ r + 1)) :
    32 * (2 * 2 ^ r : ℝ) ^ t ≤ 2 ^ r * (2 * 2 ^ r - 2) ^ t := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hm4 : 4 ≤ 2 ^ s := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
  have ht' : t ≤ 2 ^ s * 17 := by rw [pow_succ] at ht; omega
  have hm : (4 : ℝ) ≤ 2 ^ s := by exact_mod_cast hm4
  have hk : (32 : ℝ) * 2 ^ 17 ≤ 2 ^ (s + 1) := by
    calc (32 : ℝ) * 2 ^ 17 = 2 ^ 22 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hr
  have hx0 : (0 : ℝ) ≤ 1 + -(1 / 2 ^ (s + 1)) := by
    have : (1 : ℝ) / 2 ^ (s + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    linarith
  have hx1 : 1 + -(1 / (2 : ℝ) ^ (s + 1)) ≤ 1 := by
    have : (0 : ℝ) ≤ 1 / 2 ^ (s + 1) := by positivity
    linarith
  have b : (1 / 2 : ℝ) ≤ (1 + -(1 / 2 ^ (s + 1))) ^ (2 ^ s) := by
    have := one_add_mul_le_pow (a := -(1 / (2 : ℝ) ^ (s + 1))) (by linarith) (2 ^ s)
    refine le_trans (le_of_eq ?_) this
    push_cast; rw [pow_succ]; field_simp; norm_num
  have c : (1 / 2 : ℝ) ^ 17 ≤ (1 + -(1 / 2 ^ (s + 1))) ^ t := by
    calc (1 / 2 : ℝ) ^ 17 ≤ ((1 + -(1 / 2 ^ (s + 1))) ^ (2 ^ s)) ^ 17 :=
          pow_le_pow_left₀ (by norm_num) b 17
      _ = (1 + -(1 / 2 ^ (s + 1))) ^ (2 ^ s * 17) := by rw [pow_mul]
      _ ≤ _ := pow_le_pow_of_le_one hx0 hx1 ht'
  have e : (2 * 2 ^ (s + 1) - 2 : ℝ) ^ t =
      (2 * 2 ^ (s + 1)) ^ t * (1 + -(1 / 2 ^ (s + 1))) ^ t := by
    rw [← mul_pow]; congr 1; field_simp; ring
  rw [e]
  have p0 : (0 : ℝ) < (2 * 2 ^ (s + 1)) ^ t := by positivity
  have h32 : (32 : ℝ) ≤ 2 ^ (s + 1) * (1 + -(1 / 2 ^ (s + 1))) ^ t := by
    calc (32 : ℝ) = (32 * 2 ^ 17) * (1 / 2) ^ 17 := by norm_num
      _ ≤ _ := mul_le_mul hk c (by norm_num) (by positivity)
  calc 32 * (2 * 2 ^ (s + 1) : ℝ) ^ t ≤
      (2 ^ (s + 1) * (1 + -(1 / 2 ^ (s + 1))) ^ t) * (2 * 2 ^ (s + 1) : ℝ) ^ t :=
        mul_le_mul_of_nonneg_right h32 p0.le
    _ = _ := by ring

theorem le_surv_Gr (r t : ℕ) (hr : 22 ≤ r) (ht : t < 4 * (2 * 2 ^ r + 1)) :
    32 / 33 * (1 - 1 / ((2 * 2 ^ r + 1 : ℕ) : ℝ)) ^ t ≤ surv (Gr r) t := by
  classical
  have h := lower_nat r t (by omega)
  have hc := lower_cond r t hr ht
  unfold surv
  rw [card_V, le_div_iff₀ (by positivity)]
  set N : ℝ := ((univ.filter fun f : Fin t → Option ((Fin r → ZMod 2) × Bool) =>
      ¬ Resolves (Gr r) (Set.range f)).card : ℝ)
  push_cast
  set k : ℝ := 2 ^ r
  have k0 : 0 < k := by positivity
  have e : (1 - 1 / (2 * k + 1)) ^ t * (2 * k + 1) ^ t = (2 * k) ^ t := by
    rw [← mul_pow]; congr 1; field_simp; ring
  rw [mul_assoc, e]
  set P := (2 * k) ^ t
  have P0 : 0 < P := by positivity
  set z := k * (2 * k - 2) ^ t
  have hz : 0 < P + z := by linarith
  by_contra hlt
  push Not at hlt
  have h1 : N * (P + z) < 32 / 33 * P * (P + z) := mul_lt_mul_of_pos_right hlt hz
  nlinarith [mul_nonneg P0.le (sub_nonneg.2 hc)]

theorem big (r : ℕ) (hr : 22 ≤ r) : 100 * (3 * (r + 2) + 4) ≤ 2 * 2 ^ r + 1 := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih => rw [pow_succ]; omega

theorem variance_Gr_ge (r : ℕ) (hr : 22 ≤ r) :
    4 / 5 * ((2 * 2 ^ r + 1 : ℕ) : ℝ) ^ 2 ≤ variance (Gr r) ∧
      Summable (fun t : ℕ => surv (Gr r) t) ∧
      Summable (fun t : ℕ => (2 * (t : ℝ) + 1) * surv (Gr r) t) := by
  set n : ℕ := 2 * 2 ^ r + 1 with hn
  have hn1 : 1 ≤ n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  have h1 : ∀ t, surv (Gr r) t ≤ 1 := surv_le_one _
  have h0 : ∀ t, 0 ≤ surv (Gr r) t := surv_nonneg _
  have hle := fun t => surv_Gr_le r t (by omega : 1 ≤ r)
  have hnc : ((2 * 2 ^ r + 1 : ℕ) : ℝ) = 2 * 2 ^ r + 1 := by push_cast; ring
  have q0 : 0 ≤ 1 - 1 / (n : ℝ) := by rw [sub_nonneg, div_le_one hnR]; exact_mod_cast hn1
  have q1 : 1 - 1 / (n : ℝ) < 1 := by
    have : 0 < 1 / (n : ℝ) := by positivity
    linarith
  have h35 : (3 / 5 : ℝ) ≤ 1 - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) ≤ 1 / 5 := by
      apply one_div_le_one_div_of_le (by norm_num)
      have := big r hr
      exact_mod_cast (by omega : 5 ≤ n)
    linarith
  obtain ⟨s1, s2⟩ := summable_of_geom (surv (Gr r)) (1 + (n : ℝ) ^ 2) (1 - 1 / (n : ℝ)) q0 q1 h0
    fun t => by
      calc surv (Gr r) t ≤ _ := hle t
        _ ≤ (1 - 1 / (n : ℝ)) ^ t + (n : ℝ) ^ 2 * (1 - 1 / (n : ℝ)) ^ t := by
            rw [← hnc, ← hn]; gcongr
        _ = _ := by ring
  refine ⟨?_, s1, s2⟩
  refine le_trans ?_ (var_ge (surv (Gr r)) h0 h1 s1 s2 (4 * n))
  refine numeric (surv (Gr r)) n (3 * (r + 2) + 5 / 2) hn1 h1 (fun t => ?_)
    (fun t ht => le_surv_Gr r t hr ht) (by positivity) ?_
  · -- upper bound on partial sums
    have geo : ∀ t : ℕ, ∑ s ∈ range t, (1 - 1 / (n : ℝ)) ^ s = n * (1 - (1 - 1 / (n : ℝ)) ^ t) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih => rw [sum_range_succ, ih, pow_succ]; field_simp; ring
    have hC : (n : ℝ) ^ 2 * (3 / 5) ^ (3 * (r + 2)) ≤ 1 := by
      have a : (n : ℝ) ≤ 2 ^ (r + 2) := by
        have : n ≤ 2 ^ (r + 2) := by
          have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
          rw [pow_add]; omega
        exact_mod_cast this
      calc (n : ℝ) ^ 2 * (3 / 5) ^ (3 * (r + 2)) ≤ (2 ^ (r + 2)) ^ 2 * (3 / 5) ^ (3 * (r + 2)) := by
            gcongr
        _ = (2 ^ 2 * (3 / 5) ^ 3) ^ (r + 2) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (r + 2) 2]
        _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have tl := tail_sum (fun s => min 1 ((n : ℝ) ^ 2 * (3 / 5) ^ s)) (3 * (r + 2))
      (fun s => le_min zero_le_one (by positivity)) (fun s => min_le_left _ _)
      (fun j => (min_le_right _ _).trans (by
        rw [pow_add, ← mul_assoc]
        exact mul_le_of_le_one_left (by positivity) hC)) t
    have pt : ∀ s, surv (Gr r) s ≤ (1 - 1 / (n : ℝ)) ^ s + min 1 ((n : ℝ) ^ 2 * (3 / 5) ^ s) := by
      intro s
      have hq : 0 ≤ (1 - 1 / (n : ℝ)) ^ s := by positivity
      rcases le_total 1 ((n : ℝ) ^ 2 * (3 / 5) ^ s) with h | h
      · rw [min_eq_left h]; linarith [h1 s]
      · rw [min_eq_right h]
        have := hle s
        rwa [← hnc, ← hn] at this
    calc ∑ s ∈ range t, surv (Gr r) s ≤ _ := sum_le_sum fun s _ => pt s
      _ = _ := sum_add_distrib
      _ ≤ _ := by rw [geo]; push_cast at tl ⊢; linarith
  · have := big r hr
    have h : (100 * (3 * ((r : ℝ) + 2) + 4)) ≤ n := by exact_mod_cast this
    linarith

/-- **Main theorem.** For every `r ≥ 22` the connected graph `G_r` on `n = 2^(r+1)+1` vertices has
`Var(M(G_r)) ≥ (4/5) n^2`, while `Var(M(K_n)) ≤ (3/4) n^2`. -/
theorem complete_graph_not_maximal (r : ℕ) (hr : 22 ≤ r) :
    (Gr r).Connected ∧
    Fintype.card (Option ((Fin r → ZMod 2) × Bool)) = 2 * 2 ^ r + 1 ∧
    variance (⊤ : SimpleGraph (Option ((Fin r → ZMod 2) × Bool))) ≤
      3 / 4 * ((2 * 2 ^ r + 1 : ℕ) : ℝ) ^ 2 ∧
    4 / 5 * ((2 * 2 ^ r + 1 : ℕ) : ℝ) ^ 2 ≤ variance (Gr r) := by
  refine ⟨Gr_connected r, card_V r, ?_, (variance_Gr_ge r hr).1⟩
  have := variance_top_le (V := Option ((Fin r → ZMod 2) × Bool)) (by
    rw [card_V]; have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    omega)
  rwa [card_V] at this

/-- Exact variance of `M` for the complete graph (Corollary 3.6 of the paper). -/
theorem variance_top_eq {V : Type*} [Fintype V] (hV : 1 ≤ Fintype.card V) :
    variance (⊤ : SimpleGraph V) =
      ∑ i ∈ Icc 2 (Fintype.card V), ((Fintype.card V : ℝ) ^ 2 / (i : ℝ) ^ 2 - Fintype.card V / i) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  unfold variance mean
  simp only [surv_top]
  exact cc_moments _ (by exact_mod_cast hV) _ hV le_rfl

/-- For arbitrarily large `n` some connected graph on `n` vertices beats the complete graph. -/
theorem exists_beating (N : ℕ) : ∃ n ≥ N, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    Fintype.card V = n ∧ G.Connected ∧ variance (⊤ : SimpleGraph V) < variance G := by
  obtain ⟨h1, h2, h3, h4⟩ := complete_graph_not_maximal (N + 22) (by omega)
  refine ⟨2 * 2 ^ (N + 22) + 1, ?_, _, inferInstance, Gr (N + 22), h2, h1, ?_⟩
  · have : N + 22 < 2 ^ (N + 22) := Nat.lt_two_pow_self
    omega
  · have : (0 : ℝ) < ((2 * 2 ^ (N + 22) + 1 : ℕ) : ℝ) ^ 2 := by positivity
    linarith

end maximum

end OAMD.ResolvingTime
