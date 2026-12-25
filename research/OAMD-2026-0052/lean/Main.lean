import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic

/-! # The zero forcing number of every power of a cylinder

The sections up to "The product" (zero forcing, moment functionals, good sequences, the coefficients of the product) are taken from
the Lean file of the earlier study OAMD-2026-0024 on grids. Everything from "Rank of polynomials in a shift and an operator" on is new. -/

open Polynomial Finset

namespace OAMD.CylinderPowers

/-! ### Zero forcing -/

/-- Vertices that become black when `B` is the initial black set. -/
inductive Black {V : Type*} (G : SimpleGraph V) (B : Set V) : V → Prop
  | init {v : V} : v ∈ B → Black G B v
  | force {u w : V} : Black G B u → G.Adj u w →
      (∀ x, G.Adj u x → x ≠ w → Black G B x) → Black G B w

def IsZF {V : Type*} (G : SimpleGraph V) (B : Set V) : Prop := ∀ v, Black G B v

noncomputable def zeroForcingNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {n | ∃ B : Finset V, IsZF G (B : Set V) ∧ B.card = n}

/-- The `k`-th power: distinct vertices joined by a walk of length at most `k`. -/
def power {V : Type*} (G : SimpleGraph V) (k : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ p : G.Walk u v, p.length ≤ k
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.choose.reverse, by
    simpa using h.2.choose_spec⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem rank_bound {V I : Type*} [Fintype V] [Fintype I] (G : SimpleGraph V)
    (U : V → I → ℂ) (W : I → V → ℂ)
    (hadj : ∀ u w, G.Adj u w → ∑ a, U u a * W a w ≠ 0)
    (hnon : ∀ u w, u ≠ w → ¬ G.Adj u w → ∑ a, U u a * W a w = 0)
    (B : Finset V) (hB : IsZF G (B : Set V)) :
    Fintype.card V ≤ B.card + Fintype.card I := by
  classical
  by_contra hlt
  push Not at hlt
  let φ : (V → ℂ) →ₗ[ℂ] (B → ℂ) × (I → ℂ) :=
    LinearMap.prod (LinearMap.pi fun b => LinearMap.proj b.1)
      (LinearMap.pi fun a => ∑ w, W a w • LinearMap.proj w)
  have hk : LinearMap.ker φ ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa using hlt
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  rw [LinearMap.mem_ker] at hf
  have h1 : ∀ v ∈ B, f v = 0 := fun v hv => by
    have := congrFun (congrArg Prod.fst hf) ⟨v, hv⟩
    simpa [φ] using this
  have h2 : ∀ a, ∑ w, W a w * f w = 0 := fun a => by
    have := congrFun (congrArg Prod.snd hf) a
    simpa [φ] using this
  have h3 : ∀ u, ∑ w, (∑ a, U u a * W a w) * f w = 0 := fun u => by
    calc ∑ w, (∑ a, U u a * W a w) * f w = ∑ a, U u a * ∑ w, W a w * f w := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          simp_rw [mul_assoc]
      _ = 0 := by simp [h2]
  have h4 : ∀ v, Black G (B : Set V) v → f v = 0 := by
    intro v hv
    induction hv with
    | init h => exact h1 _ (by simpa using h)
    | @force u w hu huw _ ihu ih =>
      have := h3 u
      rw [Finset.sum_eq_single w] at this
      · exact (mul_eq_zero.1 this).resolve_left (hadj u w huw)
      · intro x _ hxw
        by_cases hux : u = x
        · subst hux; rw [ihu, mul_zero]
        · by_cases hadjx : G.Adj u x
          · rw [ih x hadjx hxw, mul_zero]
          · rw [hnon u x hux hadjx, zero_mul]
      · simp
  exact hf0 (funext fun v => h4 v (hB v))

/-! ### Truncated moment functionals and their orthogonal polynomials -/

noncomputable def Lin (μ : ℕ → ℂ) (n : ℕ) : ℂ[X] →ₗ[ℂ] ℂ :=
  ∑ i ∈ range n, μ i • lcoeff ℂ i

theorem Lin_apply (μ : ℕ → ℂ) (n : ℕ) (f : ℂ[X]) :
    Lin μ n f = ∑ i ∈ range n, μ i * f.coeff i := by
  simp [Lin, LinearMap.sum_apply]

theorem Lin_X_pow_mul (μ : ℕ → ℂ) {n m : ℕ} (h : n ≤ m) (f : ℂ[X]) :
    Lin μ n (X ^ m * f) = 0 := by
  rw [Lin_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [coeff_X_pow_mul', ite_eq_right (by have := Finset.mem_range.1 hi; omega), mul_zero]

noncomputable def gs (L : ℂ[X] →ₗ[ℂ] ℂ) (t : ℕ) : ℂ[X] :=
  X ^ t - ∑ s : Fin t, C (L (X ^ t * gs L s) / L (gs L s * gs L s)) * gs L s
termination_by t
decreasing_by exact s.2

theorem gs_eq (L : ℂ[X] →ₗ[ℂ] ℂ) (t : ℕ) :
    gs L t = X ^ t - ∑ s ∈ range t, C (L (X ^ t * gs L s) / L (gs L s * gs L s)) * gs L s := by
  rw [gs, Finset.sum_range]

theorem gs_lower (L : ℂ[X] →ₗ[ℂ] ℂ) (t : ℕ) : (gs L t - X ^ t).degree < (t : WithBot ℕ) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rw [gs_eq, sub_sub_cancel_left, degree_neg]
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe t)).2 ?_)
    intro s hs
    have hs' := Finset.mem_range.1 hs
    have h1 : (gs L s).degree ≤ (s : WithBot ℕ) := by
      have : gs L s = (gs L s - X ^ s) + X ^ s := by ring
      rw [this]
      exact (degree_add_le _ _).trans (max_le (ih s hs').le (degree_X_pow_le s))
    calc _ ≤ (C _ : ℂ[X]).degree + (gs L s).degree := degree_mul_le _ _
      _ ≤ 0 + (s : WithBot ℕ) := add_le_add degree_C_le h1
      _ < t := by simpa using hs'

theorem gs_monic (L : ℂ[X] →ₗ[ℂ] ℂ) (t : ℕ) : (gs L t).Monic := by
  have : gs L t = X ^ t + (gs L t - X ^ t) := by ring
  rw [this]; exact monic_X_pow_add (gs_lower L t)

theorem gs_natDegree (L : ℂ[X] →ₗ[ℂ] ℂ) (t : ℕ) : (gs L t).natDegree = t := by
  have h : gs L t = X ^ t + (gs L t - X ^ t) := by ring
  rw [h, natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact gs_lower L t), natDegree_X_pow]

theorem C_mul_eq (L : ℂ[X] →ₗ[ℂ] ℂ) (c : ℂ) (f : ℂ[X]) : L (C c * f) = c * L f := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

theorem gs_orth (L : ℂ[X] →ₗ[ℂ] ℂ) (n : ℕ) (h : ∀ s < n, L (gs L s * gs L s) ≠ 0) :
    ∀ t ≤ n, ∀ s < t, L (gs L t * gs L s) = 0 := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht s hs
    conv_lhs => rw [gs_eq L t]
    rw [sub_mul, Finset.sum_mul, map_sub, map_sum, Finset.sum_eq_single s]
    · rw [mul_assoc, C_mul_eq, div_mul_cancel₀ _ (h s (by omega)), sub_self]
    · intro s' hs' hne
      have hs'' := Finset.mem_range.1 hs'
      rw [mul_assoc, C_mul_eq]
      rcases lt_or_gt_of_ne hne with h1 | h1
      · rw [mul_comm (gs L s') (gs L s), ih s hs (by omega) s' h1, mul_zero]
      · rw [ih s' hs'' (by omega) s h1, mul_zero]
    · intro hh; exact absurd (Finset.mem_range.2 hs) hh

theorem gs_orth_low (L : ℂ[X] →ₗ[ℂ] ℂ) (n : ℕ) (h : ∀ s < n, L (gs L s * gs L s) ≠ 0)
    {t : ℕ} (ht : t ≤ n) : ∀ d ≤ t, ∀ f : ℂ[X], f.degree < (d : WithBot ℕ) → L (f * gs L t) = 0 := by
  intro d
  induction d with
  | zero =>
    intro _ f hf
    have : f = 0 := by simpa using hf
    simp [this]
  | succ d ih =>
    intro hd f hf
    have hg : (f - C (f.coeff d) * gs L d).degree < (d : WithBot ℕ) := by
      rw [degree_lt_iff_coeff_zero]
      intro m hm
      rcases Nat.lt_or_ge d m with h1 | h1
      · have e1 : f.coeff m = 0 := coeff_eq_zero_of_degree_lt (hf.trans_le (by exact_mod_cast h1))
        have e2 : (gs L d).coeff m = 0 :=
          coeff_eq_zero_of_natDegree_lt (by rw [gs_natDegree]; exact h1)
        simp [e1, e2]
      · have : m = d := le_antisymm h1 hm
        subst this
        have e2 : (gs L m).coeff m = 1 := by
          have := (gs_monic L m).coeff_natDegree
          rwa [gs_natDegree] at this
        simp [e2]
    have h1 := ih (by omega) _ hg
    have h2 := gs_orth L n h t ht d (by omega)
    have : f * gs L t = (f - C (f.coeff d) * gs L d) * gs L t
        + C (f.coeff d) * (gs L t * gs L d) := by ring
    rw [this, map_add, h1, C_mul_eq, h2, mul_zero, add_zero]

/-! ### Good moment sequences -/

def Good (μ : ℕ → ℂ) (n : ℕ) : Prop :=
  (∀ t < n, ∀ i ≤ t, (gs (Lin μ n) t).coeff i ≠ 0) ∧
  ∀ t < n, ∀ s < n, ∀ j < n, t ≤ s + j → s ≤ t + j →
    Lin μ n (X ^ j * (gs (Lin μ n) t * gs (Lin μ n) s)) ≠ 0

theorem Lin_congr {μ μ' : ℕ → ℂ} {n : ℕ} (h : ∀ i < n, μ i = μ' i) : Lin μ n = Lin μ' n := by
  unfold Lin
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]

theorem Good.norm {μ : ℕ → ℂ} {n : ℕ} (h : Good μ n) :
    ∀ s < n, Lin μ n (gs (Lin μ n) s * gs (Lin μ n) s) ≠ 0 := fun s hs => by
  simpa using h.2 s hs s hs 0 (by omega) (by omega) (by omega)

theorem gs_zero (L : ℂ[X] →ₗ[ℂ] ℂ) : gs L 0 = 1 := by rw [gs_eq]; simp

theorem Lin_succ (μ : ℕ → ℂ) (n : ℕ) (ε : ℂ) (f : ℂ[X]) :
    Lin (Function.update μ n ε) (n + 1) f = Lin μ n f + ε * f.coeff n := by
  rw [Lin_apply, Lin_apply, Finset.sum_range_succ, Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.mem_range.1 hi).ne]

/-- coefficientwise continuity at `0` -/
def CC (f : ℂ → ℂ[X]) : Prop := ∀ i, ContinuousAt (fun ε => (f ε).coeff i) 0

theorem CC.mul {f g : ℂ → ℂ[X]} (hf : CC f) (hg : CC g) : CC fun ε => f ε * g ε := by
  intro i
  simp only [coeff_mul]
  exact tendsto_finsetSum _ fun p _ => (hf p.1).mul (hg p.2)

theorem CC.const (f : ℂ[X]) : CC fun _ => f := fun _ => continuousAt_const

theorem CC.lin (μ : ℕ → ℂ) (n : ℕ) {f : ℂ → ℂ[X]} (hf : CC f) :
    ContinuousAt (fun ε => Lin (Function.update μ n ε) (n + 1) (f ε)) 0 := by
  have e : (fun ε => Lin (Function.update μ n ε) (n + 1) (f ε)) =
      fun ε => ∑ i ∈ range n, μ i * (f ε).coeff i + ε * (f ε).coeff n :=
    funext fun ε => by rw [Lin_succ, Lin_apply]
  rw [e]
  exact (tendsto_finsetSum _ fun i _ => continuousAt_const.mul (hf i)).add
    (continuousAt_id.mul (hf n))

theorem Lin_zero_eq (μ : ℕ → ℂ) (n : ℕ) : Lin (Function.update μ n 0) (n + 1) = Lin μ n := by
  refine LinearMap.ext fun f => ?_
  rw [Lin_succ, zero_mul, add_zero]

theorem gs_cont {μ : ℕ → ℂ} {n : ℕ} (h : Good μ n) :
    ∀ t ≤ n, CC fun ε => gs (Lin (Function.update μ n ε) (n + 1)) t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht i
    have : (fun ε => (gs (Lin (Function.update μ n ε) (n + 1)) t).coeff i) = fun ε =>
        (X ^ t : ℂ[X]).coeff i - ∑ s ∈ range t,
          Lin (Function.update μ n ε) (n + 1) (X ^ t * gs (Lin (Function.update μ n ε) (n + 1)) s) /
          Lin (Function.update μ n ε) (n + 1) (gs (Lin (Function.update μ n ε) (n + 1)) s *
            gs (Lin (Function.update μ n ε) (n + 1)) s) *
          (gs (Lin (Function.update μ n ε) (n + 1)) s).coeff i := by
      funext ε
      conv_lhs => rw [gs_eq]
      simp only [coeff_sub, finsetSum_coeff, coeff_C_mul]
    rw [this]
    refine continuousAt_const.sub (tendsto_finsetSum _ fun s hs => ?_)
    have hs' := Finset.mem_range.1 hs
    have hc := ih s hs' (by omega)
    refine ContinuousAt.mul (ContinuousAt.div ?_ ?_ ?_) (hc i)
    · exact CC.lin μ n ((CC.const _).mul hc)
    · exact CC.lin μ n (hc.mul hc)
    · simp only [Lin_zero_eq]
      exact h.norm s (by omega)

theorem top_rel (μ : ℕ → ℂ) (n : ℕ) (ε : ℂ)
    (hN : ∀ s < n, Lin (Function.update μ n ε) (n + 1)
      (gs (Lin (Function.update μ n ε) (n + 1)) s * gs (Lin (Function.update μ n ε) (n + 1)) s) ≠ 0)
    (i : ℕ) (hi : i < n) :
    ε * (gs (Lin (Function.update μ n ε) (n + 1)) n).coeff (i + 1) =
      -∑ x ∈ range (i + 1), μ (n - 1 - i + x) *
        (gs (Lin (Function.update μ n ε) (n + 1)) n).coeff x := by
  set L := Lin (Function.update μ n ε) (n + 1) with hL
  have h0 : L (X ^ (n - 1 - i) * gs L n) = 0 := by
    refine gs_orth_low L n hN le_rfl n le_rfl _ ?_
    rw [degree_X_pow]
    exact_mod_cast (by omega : n - 1 - i < n)
  have h1 : L (X ^ (n - 1 - i) * gs L n) =
      ∑ x ∈ range (n - 1 - i + (i + 2)), Function.update μ n ε x *
        (X ^ (n - 1 - i) * gs L n).coeff x := by
    rw [show n - 1 - i + (i + 2) = n + 1 by omega]
    conv_lhs => rw [hL, Lin_apply]
  rw [h1, Finset.sum_range_add, Finset.sum_eq_zero, zero_add, Finset.sum_range_succ] at h0
  · have h2 : ∀ x, (X ^ (n - 1 - i) * gs L n).coeff (n - 1 - i + x) = (gs L n).coeff x := by
      intro x; rw [add_comm, coeff_X_pow_mul]
    simp only [h2] at h0
    rw [show n - 1 - i + (i + 1) = n by omega, Function.update_self] at h0
    have h3 : ∑ x ∈ range (i + 1), Function.update μ n ε (n - 1 - i + x) * (gs L n).coeff x =
        ∑ x ∈ range (i + 1), μ (n - 1 - i + x) * (gs L n).coeff x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have := Finset.mem_range.1 hx
      rw [Function.update_of_ne (by omega)]
    rw [h3] at h0
    linear_combination h0
  · intro x hx
    have := Finset.mem_range.1 hx
    rw [coeff_X_pow_mul', ite_eq_right (by omega), mul_zero]

theorem top_coeff {μ : ℕ → ℂ} {n : ℕ} (h : Good μ n) : ∀ i ≤ n, ∃ E : ℂ → ℂ,
    ContinuousAt E 0 ∧ E 0 ≠ 0 ∧ ∀ ε, (∀ s < n, Lin (Function.update μ n ε) (n + 1)
      (gs (Lin (Function.update μ n ε) (n + 1)) s *
        gs (Lin (Function.update μ n ε) (n + 1)) s) ≠ 0) →
      (gs (Lin (Function.update μ n ε) (n + 1)) n).coeff i * ε ^ i =
        (gs (Lin (Function.update μ n ε) (n + 1)) n).coeff 0 * E ε := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases i with _ | i
    · exact ⟨fun _ => 1, continuousAt_const, one_ne_zero, fun ε _ => by simp⟩
    · have : ∀ m, ∃ E : ℂ → ℂ, m < i + 1 → (ContinuousAt E 0 ∧ E 0 ≠ 0 ∧
          ∀ ε, (∀ s < n, Lin (Function.update μ n ε) (n + 1)
          (gs (Lin (Function.update μ n ε) (n + 1)) s *
            gs (Lin (Function.update μ n ε) (n + 1)) s) ≠ 0) →
          (gs (Lin (Function.update μ n ε) (n + 1)) n).coeff m * ε ^ m =
            (gs (Lin (Function.update μ n ε) (n + 1)) n).coeff 0 * E ε) := by
        intro m
        by_cases hm : m < i + 1
        · obtain ⟨E, hE⟩ := ih m hm (by omega)
          exact ⟨E, fun _ => hE⟩
        · exact ⟨0, fun h => absurd h hm⟩
      choose F hF using this
      refine ⟨fun ε => -∑ x ∈ range (i + 1), μ (n - 1 - i + x) * ε ^ (i - x) * F x ε,
        ?_, ?_, ?_⟩
      · refine (tendsto_finsetSum _ fun x hx => ?_).neg
        exact (continuousAt_const.mul (continuousAt_id.pow _)).mul
          (hF x (Finset.mem_range.1 hx)).1
      · have hμ : μ (n - 1) ≠ 0 := by
          have := h.2 0 (by omega) 0 (by omega) (n - 1) (by omega) (by omega) (by omega)
          rw [gs_zero, mul_one, mul_one, Lin_apply, Finset.sum_eq_single (n - 1)] at this
          · simpa using this
          · intro b _ hb; rw [coeff_X_pow, ite_eq_right hb, mul_zero]
          · intro hh; exact absurd (Finset.mem_range.2 (by omega)) hh
        dsimp only
        rw [Finset.sum_eq_single i, neg_ne_zero, Nat.sub_self, pow_zero, mul_one,
          show n - 1 - i + i = n - 1 by omega]
        · exact mul_ne_zero hμ (hF i (by omega)).2.1
        · intro x hx hne
          have := Finset.mem_range.1 hx
          rw [zero_pow (by omega), mul_zero, zero_mul]
        · intro hh; exact absurd (Finset.mem_range.2 (by omega)) hh
      · intro ε hε
        have h1 := top_rel μ n ε hε i (by omega)
        rw [pow_succ', ← mul_assoc, mul_comm _ ε, h1, neg_mul, mul_neg, Finset.sum_mul,
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx' := Finset.mem_range.1 hx
        have h2 := (hF x hx').2.2 ε hε
        rw [show ε ^ i = ε ^ x * ε ^ (i - x) by rw [← pow_add]; congr 1; omega]
        linear_combination (μ (n - 1 - i + x) * ε ^ (i - x)) * h2

theorem good_step {μ : ℕ → ℂ} {n : ℕ} (h : Good μ n) :
    ∃ ε, Good (Function.update μ n ε) (n + 1) := by
  have e1 : ∀ᶠ ε in nhds (0 : ℂ), ∀ t ∈ range n, ∀ i ∈ range (t + 1),
      (gs (Lin (Function.update μ n ε) (n + 1)) t).coeff i ≠ 0 := by
    rw [Filter.eventually_all_finset]
    intro t ht
    rw [Filter.eventually_all_finset]
    intro i hi
    have h1 := Finset.mem_range.1 ht
    have h2 := Finset.mem_range.1 hi
    refine (gs_cont h t (by omega) i).eventually_ne ?_
    simp only [Lin_zero_eq]
    exact h.1 t h1 i (by omega)
  have e2 : ∀ᶠ ε in nhds (0 : ℂ), ∀ t ∈ range n, ∀ s ∈ range n, ∀ j ∈ range n,
      t ≤ s + j → s ≤ t + j → Lin (Function.update μ n ε) (n + 1)
        (X ^ j * (gs (Lin (Function.update μ n ε) (n + 1)) t *
          gs (Lin (Function.update μ n ε) (n + 1)) s)) ≠ 0 := by
    rw [Filter.eventually_all_finset]
    intro t ht
    rw [Filter.eventually_all_finset]
    intro s hs
    rw [Filter.eventually_all_finset]
    intro j hj
    have h1 := Finset.mem_range.1 ht
    have h2 := Finset.mem_range.1 hs
    have h3 := Finset.mem_range.1 hj
    by_cases hc : t ≤ s + j ∧ s ≤ t + j
    · have := (CC.lin μ n ((CC.const (X ^ j)).mul
        ((gs_cont h t (by omega)).mul (gs_cont h s (by omega))))).eventually_ne (y := 0) (by
          simp only [Lin_zero_eq]
          exact h.2 t h1 s h2 j h3 hc.1 hc.2)
      exact this.mono fun ε hε _ _ => hε
    · exact Filter.Eventually.of_forall fun ε a b => absurd ⟨a, b⟩ hc
  obtain ⟨E, hE1, hE2, hE3⟩ : ∃ E : ℕ → ℂ → ℂ, (∀ i ≤ n, ContinuousAt (E i) 0) ∧
      (∀ i ≤ n, E i 0 ≠ 0) ∧ ∀ i ≤ n, ∀ ε, (∀ s < n, Lin (Function.update μ n ε) (n + 1)
      (gs (Lin (Function.update μ n ε) (n + 1)) s *
        gs (Lin (Function.update μ n ε) (n + 1)) s) ≠ 0) →
      (gs (Lin (Function.update μ n ε) (n + 1)) n).coeff i * ε ^ i =
        (gs (Lin (Function.update μ n ε) (n + 1)) n).coeff 0 * E i ε := by
    have : ∀ i, ∃ E : ℂ → ℂ, i ≤ n → (ContinuousAt E 0 ∧ E 0 ≠ 0 ∧
        ∀ ε, (∀ s < n, Lin (Function.update μ n ε) (n + 1)
        (gs (Lin (Function.update μ n ε) (n + 1)) s *
          gs (Lin (Function.update μ n ε) (n + 1)) s) ≠ 0) →
        (gs (Lin (Function.update μ n ε) (n + 1)) n).coeff i * ε ^ i =
          (gs (Lin (Function.update μ n ε) (n + 1)) n).coeff 0 * E ε) := by
      intro i
      by_cases hi : i ≤ n
      · obtain ⟨E, hE⟩ := top_coeff h i hi
        exact ⟨E, fun _ => hE⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose E hE using this
    exact ⟨E, fun i hi => (hE i hi).1, fun i hi => (hE i hi).2.1, fun i hi => (hE i hi).2.2⟩
  have e3 : ∀ᶠ ε in nhds (0 : ℂ), ∀ i ∈ range (n + 1), E i ε ≠ 0 := by
    rw [Filter.eventually_all_finset]
    intro i hi
    have := Finset.mem_range.1 hi
    exact (hE1 i (by omega)).eventually_ne (hE2 i (by omega))
  obtain ⟨ε, ⟨h1, h2, h3⟩, h4⟩ := (((e1.and (e2.and e3)).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := {(0 : ℂ)}ᶜ))).exists
  have hε : ε ≠ 0 := h4
  refine ⟨ε, ?_⟩
  set L := Lin (Function.update μ n ε) (n + 1) with hL
  have hN : ∀ s < n, L (gs L s * gs L s) ≠ 0 := fun s hs => by
    simpa using h2 s (by simpa) s (by simpa) 0 (by simp; omega) (by omega) (by omega)
  have htop : (gs L n).coeff n = 1 := by
    have := (gs_monic L n).coeff_natDegree
    rwa [gs_natDegree] at this
  have ha0 : (gs L n).coeff 0 ≠ 0 := by
    intro h0
    have := hE3 n le_rfl ε hN
    rw [← hL, htop, h0, zero_mul, one_mul] at this
    exact pow_ne_zero n hε this
  have ha : ∀ i ≤ n, (gs L n).coeff i ≠ 0 := by
    intro i hi h0
    have := hE3 i hi ε hN
    rw [← hL, h0, zero_mul] at this
    exact mul_ne_zero ha0 (h3 i (by simp; omega)) this.symm
  have hco : ∀ t < n + 1, ∀ i ≤ t, (gs L t).coeff i ≠ 0 := by
    intro t ht i hi
    rcases Nat.lt_or_ge t n with h | h
    · exact h1 t (by simpa) i (by simp; omega)
    · obtain rfl : t = n := by omega
      exact ha i hi
  have hXn : ∀ f : ℂ[X], L (X ^ n * f) = ε * f.coeff 0 := by
    intro f
    rw [hL, Lin_succ, Lin_X_pow_mul μ le_rfl, zero_add]
    congr 1
    simpa using coeff_X_pow_mul f n 0
  have hqn : ∀ f : ℂ[X], L (f * gs L n) = f.coeff n * (ε * (gs L n).coeff 0) := by
    intro f
    have hm : (X ^ (n + 1) : ℂ[X]).Monic := monic_X_pow _
    have hd : f %ₘ X ^ (n + 1) + X ^ (n + 1) * (f /ₘ X ^ (n + 1)) = f := modByMonic_add_div f _
    set g := f %ₘ X ^ (n + 1) with hg
    have hc : f.coeff n = g.coeff n := by
      conv_lhs => rw [← hd]
      rw [coeff_add, coeff_X_pow_mul', ite_eq_right (by omega), add_zero]
    have hdeg : (g - C (g.coeff n) * X ^ n).degree < (n : WithBot ℕ) := by
      rw [degree_lt_iff_coeff_zero]
      intro m hm'
      rcases Nat.lt_or_ge n m with h | h
      · have : g.coeff m = 0 := by
          apply coeff_eq_zero_of_degree_lt
          refine (degree_modByMonic_lt f hm).trans_le ?_
          rw [degree_X_pow]; exact_mod_cast h
        rw [coeff_sub, this, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega)]; simp
      · obtain rfl : m = n := by omega
        simp
    have h5 := gs_orth_low L n hN le_rfl n le_rfl _ hdeg
    have h6 : f * gs L n = (g - C (g.coeff n) * X ^ n) * gs L n +
        C (g.coeff n) * (X ^ n * gs L n) + X ^ (n + 1) * (f /ₘ X ^ (n + 1) * gs L n) := by
      conv_lhs => rw [← hd]
      ring
    rw [h6, map_add, map_add, h5, C_mul_eq, hXn, hc]
    have : L (X ^ (n + 1) * (f /ₘ X ^ (n + 1) * gs L n)) = 0 := Lin_X_pow_mul _ le_rfl _
    rw [this]; ring
  have hqn' : ∀ t < n + 1, ∀ j < n, n ≤ t + j → L (X ^ j * (gs L t * gs L n)) ≠ 0 := by
    intro t ht j hj hle
    rw [← mul_assoc, hqn, coeff_X_pow_mul', ite_eq_left (by omega)]
    exact mul_ne_zero (hco t ht _ (by omega)) (mul_ne_zero hε ha0)
  refine ⟨hco, ?_⟩
  intro t ht s hs j hj hts hst
  rcases Nat.lt_or_ge j n with hjn | hjn
  · rcases Nat.lt_or_ge s n with hsn | hsn
    · rcases Nat.lt_or_ge t n with htn | htn
      · exact h2 t (by simpa) s (by simpa) j (by simpa) hts hst
      · obtain rfl : t = n := by omega
        rw [mul_comm (gs L t)]
        exact hqn' s hs j hjn hts
    · obtain rfl : s = n := by omega
      exact hqn' t ht j hjn hst
  · obtain rfl : j = n := by omega
    rw [hXn, mul_coeff_zero]
    exact mul_ne_zero hε (mul_ne_zero (hco t ht 0 (by omega)) (hco s hs 0 (by omega)))

theorem exists_good (N : ℕ) : ∃ μ : ℕ → ℂ, ∀ n ≤ N, Good μ n := by
  induction N with
  | zero =>
    refine ⟨0, fun n hn => ?_⟩
    obtain rfl : n = 0 := by omega
    exact ⟨fun t ht => absurd ht (by omega), fun t ht => absurd ht (by omega)⟩
  | succ N ih =>
    obtain ⟨μ, hμ⟩ := ih
    obtain ⟨ε, hε⟩ := good_step (hμ N le_rfl)
    refine ⟨Function.update μ N ε, fun n hn => ?_⟩
    rcases Nat.lt_or_ge n (N + 1) with h | h
    · have := hμ n (by omega)
      have e : Lin (Function.update μ N ε) n = Lin μ n :=
        Lin_congr fun i hi => Function.update_of_ne (by omega) _ _
      unfold Good at this ⊢
      rwa [e]
    · obtain rfl : n = N + 1 := by omega
      exact hε

/-! ### The product `∏ (y - ω^s λ x)` -/

noncomputable def Phi (ω lam : ℂ) (k : ℕ) : ℂ[X][X] :=
  ∏ s ∈ range k, (X - C (C (ω ^ s * lam) * X))

noncomputable def qb (ω : ℂ) : ℕ → ℕ → ℂ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, i + 1 => qb ω k (i + 1) - ω ^ k * qb ω k i

theorem qb_zero_right (ω : ℂ) (k : ℕ) : qb ω k 0 = 1 := by cases k <;> rfl

theorem qb_succ (ω : ℂ) (k i : ℕ) :
    qb ω (k + 1) (i + 1) = qb ω k (i + 1) - ω ^ k * qb ω k i := rfl

theorem qb_big (ω : ℂ) : ∀ k i, k < i → qb ω k i = 0 := by
  intro k
  induction k with
  | zero => intro i hi; obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩; rfl
  | succ k ih =>
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [qb_succ, ih _ (by omega), ih _ (by omega)]; simp

theorem qb_closed (ω : ℂ) (k : ℕ) : ∀ i,
    qb ω k i * ∏ a ∈ range i, (1 - ω ^ (a + 1)) = ∏ a ∈ range i, (ω ^ k - ω ^ a) := by
  induction k with
  | zero =>
    intro i
    rcases i with _ | i
    · simp [qb_zero_right]
    · rw [qb_big ω 0 (i + 1) (by omega), zero_mul, Finset.prod_range_succ']; simp
  | succ k ih =>
    intro i
    rcases i with _ | i
    · simp [qb_zero_right]
    · have h1 := ih (i + 1)
      have h2 := ih i
      rw [Finset.prod_range_succ, Finset.prod_range_succ] at h1
      have h3 : ∏ a ∈ range (i + 1), (ω ^ (k + 1) - ω ^ a) =
          (ω ^ i * ∏ a ∈ range i, (ω ^ k - ω ^ a)) * (ω ^ (k + 1) - 1) := by
        rw [Finset.prod_range_succ']
        congr 1
        · rw [show ω ^ i = ∏ a ∈ range i, ω by simp, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun a _ => by ring
      rw [h3, qb_succ, Finset.prod_range_succ]
      linear_combination h1 - ω ^ k * (1 - ω ^ (i + 1)) * h2

theorem Phi_eq (ω lam : ℂ) (k : ℕ) : Phi ω lam k =
    ∑ p ∈ antidiagonal k, C (C (qb ω k p.1 * lam ^ p.1) * X ^ p.1) * X ^ p.2 := by
  induction k with
  | zero => simp [Phi, qb_zero_right]
  | succ k ih =>
    have h1 : Phi ω lam (k + 1) = Phi ω lam k * (X - C (C (ω ^ k * lam) * X)) := by
      rw [Phi, Finset.prod_range_succ]; rfl
    have h2 : Phi ω lam k * X = X ^ (k + 1) + ∑ p ∈ antidiagonal k,
        C (C (qb ω k (p.1 + 1) * lam ^ (p.1 + 1)) * X ^ (p.1 + 1)) * X ^ p.2 := by
      have e1 := Finset.Nat.sum_antidiagonal_succ (n := k)
        (f := fun p => (C (C (qb ω k p.1 * lam ^ p.1) * X ^ p.1) * X ^ p.2 : ℂ[X][X]))
      have e2 := Finset.Nat.sum_antidiagonal_succ' (n := k)
        (f := fun p => (C (C (qb ω k p.1 * lam ^ p.1) * X ^ p.1) * X ^ p.2 : ℂ[X][X]))
      rw [e2] at e1
      simp only [qb_big ω k (k + 1) (by omega), qb_zero_right] at e1
      rw [ih, Finset.sum_mul]
      simp only [zero_mul, map_zero, zero_add, pow_zero, mul_one, map_one, one_mul] at e1
      rw [← e1]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [h1, mul_sub, h2, Finset.Nat.sum_antidiagonal_succ, ih, Finset.sum_mul]
    simp only [qb_zero_right, pow_zero, mul_one, map_one, one_mul]
    rw [add_sub_assoc, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [qb_succ]
    simp only [map_sub, map_mul, map_pow]
    ring

theorem qb_ne_zero {ω : ℂ} {l : ℕ} (hω : IsPrimitiveRoot ω l) {k i : ℕ} (hk : k < l)
    (hi : i ≤ k) : qb ω k i ≠ 0 := by
  intro h
  have := qb_closed ω k i
  rw [h, zero_mul] at this
  obtain ⟨a, ha, h0⟩ := Finset.prod_eq_zero_iff.1 this.symm
  have ha' := Finset.mem_range.1 ha
  have := hω.pow_inj hk (by omega) (sub_eq_zero.1 h0)
  omega

theorem qb_mid {ω : ℂ} {l : ℕ} (hω : IsPrimitiveRoot ω l) {i : ℕ} (h0 : 0 < i) (hi : i < l) :
    qb ω l i = 0 := by
  have h1 := qb_closed ω l i
  have h2 : ∏ a ∈ range i, (ω ^ l - ω ^ a) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.2 h0) (by simp [hω.pow_eq_one])
  rw [h2] at h1
  refine (mul_eq_zero.1 h1).resolve_right (Finset.prod_ne_zero_iff.2 fun a ha => ?_)
  have ha' := Finset.mem_range.1 ha
  exact sub_ne_zero.2 (hω.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm

theorem Good.zero {μ : ℕ → ℂ} {n : ℕ} (h : Good μ n) {t s j : ℕ} (hs : s < n)
    (hj : j + t < s) : Lin μ n (X ^ j * (gs (Lin μ n) t * gs (Lin μ n) s)) = 0 := by
  rw [← mul_assoc]
  refine gs_orth_low _ n h.norm hs.le s le_rfl _ ?_
  rw [degree_mul, degree_X_pow, degree_eq_natDegree (gs_monic _ t).ne_zero, gs_natDegree]
  exact_mod_cast hj

theorem Good.zero' {μ : ℕ → ℂ} {n : ℕ} (h : Good μ n) {t s j : ℕ} (ht : t < n) (hs : s < n)
    (hj : j < (t - s) + (s - t)) :
    Lin μ n (X ^ j * (gs (Lin μ n) t * gs (Lin μ n) s)) = 0 := by
  rcases Nat.lt_or_ge t s with h1 | h1
  · exact h.zero hs (by omega)
  · rw [mul_comm (gs _ t)]
    exact h.zero ht (by omega)

/-! ### Rank of polynomials in a shift and an operator -/

theorem rank_bound' {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (M : (V → ℂ) →ₗ[ℂ] (V → ℂ))
    (hadj : ∀ u w, G.Adj u w → M (Pi.single w 1) u ≠ 0)
    (hnon : ∀ u w, u ≠ w → ¬ G.Adj u w → M (Pi.single w 1) u = 0)
    (B : Finset V) (hB : IsZF G (B : Set V)) :
    Fintype.card V ≤ B.card + Module.finrank ℂ (LinearMap.range M) := by
  let bs := Module.finBasis ℂ (LinearMap.range M)
  have key : ∀ u w, ∑ a, (bs a : V → ℂ) u * bs.repr ⟨M (Pi.single w 1), LinearMap.mem_range_self _ _⟩ a
      = M (Pi.single w 1) u := by
    intro u w
    have h := bs.sum_repr ⟨M (Pi.single w 1), LinearMap.mem_range_self _ _⟩
    have h2 := congrArg (fun z : LinearMap.range M => (z : V → ℂ) u) h
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have := rank_bound G (fun u a => (bs a : V → ℂ) u)
    (fun a w => bs.repr ⟨M (Pi.single w 1), LinearMap.mem_range_self _ _⟩ a)
    (fun u w h => by rw [key]; exact hadj u w h) (fun u w h h' => by rw [key]; exact hnon u w h h') B hB
  simpa using this

section Rank
variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- multiplication by `x` on `W[x]/(x^b)`, written on coefficient vectors -/
def shX (W : Type*) [AddCommGroup W] [Module ℂ W] (b : ℕ) : Module.End ℂ (Fin b → W) where
  toFun v a := if h : 1 ≤ (a : ℕ) then v ⟨a - 1, by omega⟩ else 0
  map_add' v w := by funext a; by_cases h : 1 ≤ (a : ℕ) <;> simp [h]
  map_smul' c v := by funext a; by_cases h : 1 ≤ (a : ℕ) <;> simp [h]

theorem shX_apply (b : ℕ) (v : Fin b → W) (a : Fin b) :
    shX W b v a = if h : 1 ≤ (a : ℕ) then v ⟨a - 1, by omega⟩ else 0 := rfl

theorem shX_pow (b i : ℕ) (v : Fin b → W) (a : Fin b) :
    (shX W b ^ i) v a = if h : i ≤ (a : ℕ) then v ⟨a - i, by omega⟩ else 0 := by
  induction i generalizing a with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, shX_apply]
    by_cases h : 1 ≤ (a : ℕ)
    · rw [dite_eq_left h, ih]
      by_cases h2 : i + 1 ≤ (a : ℕ)
      · rw [dite_eq_left h2, dite_eq_left (by dsimp only; omega)]
        congr 1; exact Fin.ext (by dsimp only; omega)
      · rw [dite_eq_right h2, dite_eq_right (by dsimp only; omega)]
    · rw [dite_eq_right h, dite_eq_right (by omega)]

theorem shX_pow_self (b : ℕ) : shX W b ^ b = 0 := by
  refine LinearMap.ext fun v => funext fun a => ?_
  rw [shX_pow, dite_eq_right (by have := a.2; omega)]; rfl

/-- `J` acting on every coefficient -/
abbrev up (b : ℕ) (J : Module.End ℂ W) : Module.End ℂ (Fin b → W) := J.compLeft (Fin b)

theorem up_apply (b : ℕ) (J : Module.End ℂ W) (v : Fin b → W) (a : Fin b) : up b J v a = J (v a) := rfl

theorem up_pow (b : ℕ) (J : Module.End ℂ W) (n : ℕ) : up b J ^ n = up b (J ^ n) := by
  induction n with
  | zero => refine LinearMap.ext fun v => funext fun a => ?_; simp
  | succ n ih => refine LinearMap.ext fun v => funext fun a => ?_; rw [pow_succ', ih, pow_succ']; rfl

theorem comm_up (b : ℕ) (J : Module.End ℂ W) : Commute (shX W b) (up b J) := by
  refine LinearMap.ext fun v => funext fun a => ?_
  simp only [mul_apply_eq_comp, shX_apply, up_apply]
  by_cases h : 1 ≤ (a : ℕ) <;> simp [h]

/-- evaluate a polynomial in `x` (inner variable) and `y` (outer variable) at the two operators -/
noncomputable def Th (b : ℕ) (J : Module.End ℂ W) : ℂ[X][X] →+* Module.End ℂ (Fin b → W) :=
  eval₂RingHom' ((aeval (shX W b)).toRingHom : ℂ[X] →+* Module.End ℂ (Fin b → W)) (up b J) (by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact hp.add_left hq
    | monomial n a =>
      change Commute (aeval (shX W b) (monomial n a)) _
      rw [aeval_monomial]
      exact (show Commute _ _ from Algebra.commutes a (up b J)).mul_left ((comm_up b J).pow_left n))

theorem Th_X (b : ℕ) (J : Module.End ℂ W) : Th b J X = up b J := by
  simp [Th, eval₂RingHom']

theorem Th_C (b : ℕ) (J : Module.End ℂ W) (p : ℂ[X]) : Th b J (C p) = aeval (shX W b) p := by
  simp [Th, eval₂RingHom']

/-- the operator `J - c x` -/
theorem Th_fac (b : ℕ) (J : Module.End ℂ W) (c : ℂ) :
    Th b J (X - C (C c * X)) = up b J - c • shX W b := by
  rw [map_sub, Th_X, Th_C, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

theorem Th_Phi (b : ℕ) (J : Module.End ℂ W) (ζ lam : ℂ) (k : ℕ) (v : Fin b → W) (a : Fin b) :
    Th b J (Phi ζ lam k) v a = ∑ p ∈ antidiagonal k, (qb ζ k p.1 * lam ^ p.1) •
      (if h : p.1 ≤ (a : ℕ) then (J ^ p.2) (v ⟨a - p.1, by omega⟩) else 0) := by
  rw [Phi_eq, map_sum, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_mul, map_pow, Th_X, Th_C, map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, up_pow, smul_mul_assoc, LinearMap.smul_apply, Pi.smul_apply, mul_apply_eq_comp, shX_pow]
  rfl

theorem Th_full (b : ℕ) (hb : 1 ≤ b) (J : Module.End ℂ W) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ b) (lam : ℂ) :
    Th b J (Phi ζ lam b) = up b (J ^ b) := by
  refine LinearMap.ext fun v => funext fun a => ?_
  rw [Th_Phi, Finset.sum_eq_single (0, b)]
  · simp [qb_zero_right]
  · intro p hp hne
    have hs := Finset.mem_antidiagonal.1 hp
    have ha := a.2
    rcases Nat.eq_zero_or_pos p.1 with h0 | h0
    · exact absurd (Prod.ext h0 (by dsimp only; omega)) hne
    · rcases Nat.lt_or_ge p.1 b with h1 | h1
      · rw [qb_mid hζ h0 h1, zero_mul, zero_smul]
      · rw [dite_eq_right (by omega), smul_zero]
  · intro h; exact absurd (Finset.mem_antidiagonal.2 (by simp)) h

theorem ker_fac_pow {b : ℕ} (J : Module.End ℂ W) {c : ℂ} (v : Fin b → W)
    (hv : (up b J - c • shX W b) v = 0) : ∀ (n : ℕ) (a a' : Fin b), (a : ℕ) + n = a' → (J ^ n) (v a') = c ^ n • v a := by
  intro n
  induction n with
  | zero => intro a a' h; obtain rfl : a = a' := Fin.ext (by simpa using h); simp
  | succ n ih =>
    intro a a' h
    have h1 := congrFun hv a'
    rw [LinearMap.sub_apply, Pi.sub_apply, up_apply, LinearMap.smul_apply, Pi.smul_apply, shX_apply,
      dite_eq_left (by omega), Pi.zero_apply, sub_eq_zero] at h1
    rw [pow_succ, mul_apply_eq_comp, h1, map_smul, ih a ⟨a' - 1, by omega⟩ (by dsimp only; omega), smul_smul,
      pow_succ']

theorem ker_fac_top {b : ℕ} (hb : 1 ≤ b) (J : Module.End ℂ W) {c : ℂ} (v : Fin b → W)
    (hv : (up b J - c • shX W b) v = 0) : (J ^ b) (v ⟨b - 1, by omega⟩) = 0 := by
  have h1 := ker_fac_pow J v hv (b - 1) ⟨0, by omega⟩ ⟨b - 1, by omega⟩ (by simp)
  have h0 := congrFun hv ⟨0, by omega⟩
  rw [LinearMap.sub_apply, Pi.sub_apply, up_apply, LinearMap.smul_apply, Pi.smul_apply, shX_apply,
    dite_eq_right (by simp), smul_zero, sub_zero, Pi.zero_apply] at h0
  have e : ∀ w, (J ^ b) w = J ((J ^ (b - 1)) w) := by
    obtain ⟨n, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
    intro w; rw [pow_succ']; rfl
  rw [e, h1, map_smul, h0, smul_zero]

variable [FiniteDimensional ℂ W]

theorem ker_fac_le {b : ℕ} (hb : 1 ≤ b) (J : Module.End ℂ W) {c : ℂ} (hc : c ≠ 0) :
    Module.finrank ℂ (LinearMap.ker (up b J - c • shX W b)) ≤ Module.finrank ℂ (LinearMap.ker (J ^ b)) := by
  let f : LinearMap.ker (up b J - c • shX W b) →ₗ[ℂ] LinearMap.ker (J ^ b) :=
    LinearMap.codRestrict _ ((LinearMap.proj (⟨b - 1, by omega⟩ : Fin b)).comp (Submodule.subtype _))
      (fun v => ker_fac_top hb J v.1 v.2)
  refine LinearMap.finrank_le_finrank_of_injective (f := f) ?_
  rw [injective_iff_map_eq_zero]
  rintro ⟨v, hv⟩ h
  have h1 : v ⟨b - 1, by omega⟩ = 0 := congrArg Subtype.val h
  refine Subtype.ext (funext fun a => ?_)
  have h2 := ker_fac_pow J v hv (b - 1 - a) a ⟨b - 1, by omega⟩ (by have := a.2; dsimp only; omega)
  rw [h1, map_zero] at h2
  exact (smul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ hc)

theorem finrank_map_add {V V' : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V'] [Module ℂ V']
    (N : V →ₗ[ℂ] V') (U : Submodule ℂ V) :
    Module.finrank ℂ U ≤ Module.finrank ℂ (U.map N) + Module.finrank ℂ (LinearMap.ker N) := by
  have h := LinearMap.finrank_range_add_finrank_ker (N.domRestrict U)
  have h1 : LinearMap.range (N.domRestrict U) = U.map N := LinearMap.range_domRestrict U N
  have h2 : Module.finrank ℂ (LinearMap.ker (N.domRestrict U)) ≤ Module.finrank ℂ (LinearMap.ker N) := by
    let f : LinearMap.ker (N.domRestrict U) →ₗ[ℂ] LinearMap.ker N :=
      LinearMap.codRestrict _ ((Submodule.subtype U).comp (Submodule.subtype _)) (fun v => v.2)
    refine LinearMap.finrank_le_finrank_of_injective (f := f) fun v w h => ?_
    exact Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker N => (z : V)) h))
  rw [h1] at h
  omega

theorem rank_prod {b : ℕ} (hb : 1 ≤ b) (J : Module.End ℂ W) {ζ lam : ℂ} (hζ : ζ ≠ 0) (hlam : lam ≠ 0) (n : ℕ) :
    ∀ (m : ℕ) (U : Submodule ℂ (Fin b → W)), Module.finrank ℂ U ≤
      Module.finrank ℂ (U.map (Th b J (∏ s ∈ Finset.Ico n (n + m), (X - C (C (ζ ^ s * lam) * X))))) +
        m * Module.finrank ℂ (LinearMap.ker (J ^ b)) := by
  intro m
  induction m with
  | zero =>
    intro U
    rw [Nat.add_zero, Finset.Ico_self, Finset.prod_empty, map_one, Nat.zero_mul, Nat.add_zero]
    change _ ≤ Module.finrank ℂ (U.map LinearMap.id)
    rw [Submodule.map_id]
  | succ m ih =>
    intro U
    have h1 := ih U
    rw [← Nat.add_assoc, Finset.prod_Ico_succ_top (by omega), mul_comm, map_mul, Module.End.mul_eq_comp, Submodule.map_comp]
    set U' := U.map (Th b J (∏ s ∈ Finset.Ico n (n + m), (X - C (C (ζ ^ s * lam) * X))))
    have h2 := finrank_map_add (Th b J (X - C (C (ζ ^ (n + m) * lam) * X))) U'
    have h3 := ker_fac_le hb J (c := ζ ^ (n + m) * lam) (mul_ne_zero (pow_ne_zero _ hζ) hlam)
    rw [← Th_fac] at h3
    rw [Nat.succ_mul]
    omega

theorem rank_up (b : ℕ) (f : Module.End ℂ W) :
    Module.finrank ℂ (LinearMap.range (up b f)) ≤ b * Module.finrank ℂ (LinearMap.range f) := by
  have e : up b f = ((LinearMap.range f).subtype.compLeft (Fin b)).comp (f.rangeRestrict.compLeft (Fin b)) := rfl
  rw [e]
  refine (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans ?_
  refine (LinearMap.finrank_range_le _).trans ?_
  rw [Module.finrank_pi_fintype]
  simp

/-- rank of `Φ(x, J)` -/
theorem rank_main {b k : ℕ} (hb : 1 ≤ b) (hk : k ≤ b) (J : Module.End ℂ W) {ζ lam : ℂ} (hζ : IsPrimitiveRoot ζ b)
    (hlam : lam ≠ 0) :
    Module.finrank ℂ (LinearMap.range (Th b J (Phi ζ lam k))) + k * Module.finrank ℂ (LinearMap.ker (J ^ b)) ≤
      b * Module.finrank ℂ W := by
  have h1 := rank_prod hb J (hζ.ne_zero (by omega)) hlam k (b - k) (LinearMap.range (Th b J (Phi ζ lam k)))
  rw [show k + (b - k) = b by omega, ← LinearMap.range_comp, ← Module.End.mul_eq_comp, ← map_mul, mul_comm (Finset.prod _ _)] at h1
  have e : Phi ζ lam k * ∏ s ∈ Finset.Ico k b, (X - C (C (ζ ^ s * lam) * X)) = Phi ζ lam b :=
    Finset.prod_range_mul_prod_Ico _ hk
  rw [e, Th_full b hb J hζ] at h1
  have h2 := rank_up b (J ^ b)
  have h3 := LinearMap.finrank_range_add_finrank_ker (J ^ b)
  rw [← h3, Nat.mul_add]
  have h4 : b * Module.finrank ℂ (LinearMap.ker (J ^ b)) = (b - k) * Module.finrank ℂ (LinearMap.ker (J ^ b)) +
      k * Module.finrank ℂ (LinearMap.ker (J ^ b)) := by rw [← Nat.add_mul]; congr 1; omega
  omega

end Rank
/-! ### Operators on functions on the cycle -/

section Cycle
variable {l : ℕ} [NeZero l]

/-- the character `t ↦ ω^t` of `ℤ/l` -/
noncomputable def chi (ω : ℂ) (j : ZMod l) : ℂ := ω ^ j.val

section chi
variable {ω : ℂ} (hω : IsPrimitiveRoot ω l)
include hω

theorem chi_natCast (n : ℕ) : chi ω (n : ZMod l) = ω ^ n := by
  rw [chi, ZMod.val_natCast, hω.eq_orderOf, pow_mod_orderOf]

theorem chi_add (i j : ZMod l) : chi ω (i + j) = chi ω i * chi ω j := by
  conv_lhs => rw [← ZMod.natCast_zmod_val i, ← ZMod.natCast_zmod_val j, ← Nat.cast_add, chi_natCast hω, pow_add]
  rfl

theorem chi_zero : chi ω (0 : ZMod l) = 1 := by simpa using chi_natCast hω 0

theorem chi_ne_zero (j : ZMod l) : chi ω j ≠ 0 := pow_ne_zero _ (hω.ne_zero (NeZero.ne l))

theorem chi_inj {i j : ZMod l} (h : chi ω i = chi ω j) : i = j :=
  ZMod.val_injective l (hω.pow_inj (ZMod.val_lt i) (ZMod.val_lt j) h)

theorem chi_mul_nat (j : ZMod l) (h : ℕ) : chi ω (j * (h : ZMod l)) = chi ω j ^ h := by
  induction h with
  | zero => simp [chi_zero hω]
  | succ h ih => rw [Nat.cast_succ, mul_add, mul_one, chi_add hω, ih, pow_succ]
end chi

/-- `∑ F h * (coefficient h of P)` -/
noncomputable def LF (F : ℕ → ℂ) (P : ℂ[X]) : ℂ := ∑ h ∈ range (P.natDegree + 1), F h * P.coeff h

theorem LF_eq (F : ℕ → ℂ) (P : ℂ[X]) {n : ℕ} (h : P.natDegree < n) : LF F P = ∑ i ∈ range n, F i * P.coeff i := by
  refine Finset.sum_subset (Finset.range_mono h) fun i _ hi => ?_
  rw [coeff_eq_zero_of_natDegree_lt (by simpa using hi), mul_zero]

theorem LF_add (F G : ℕ → ℂ) (P : ℂ[X]) : LF (fun h => F h + G h) P = LF F P + LF G P := by
  simp only [LF, add_mul, Finset.sum_add_distrib]

theorem LF_smul (c : ℂ) (F : ℕ → ℂ) (P : ℂ[X]) : LF (fun h => c * F h) P = c * LF F P := by
  simp only [LF, Finset.mul_sum, mul_assoc]

theorem LF_add_right (F : ℕ → ℂ) (P Q : ℂ[X]) : LF F (P + Q) = LF F P + LF F Q := by
  have h1 : P.natDegree < max P.natDegree Q.natDegree + 1 := by omega
  have h2 : Q.natDegree < max P.natDegree Q.natDegree + 1 := by omega
  rw [LF_eq F P h1, LF_eq F Q h2, LF_eq F (P + Q) (Nat.lt_succ_of_le (natDegree_add_le P Q)), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [coeff_add, mul_add]

theorem LF_C_mul (F : ℕ → ℂ) (c : ℂ) (P : ℂ[X]) : LF F (C c * P) = c * LF F P := by
  rw [LF_eq F (C c * P) (Nat.lt_succ_of_le (natDegree_C_mul_le c P)), LF, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [coeff_C_mul]; ring

theorem LF_X_mul (F : ℕ → ℂ) (P : ℂ[X]) : LF F (X * P) = LF (fun h => F (h + 1)) P := by
  have h : (X * P).natDegree < P.natDegree + 1 + 1 := by
    have := natDegree_mul_le (p := X) (q := P)
    have h2 := natDegree_X_le (R := ℂ)
    omega
  rw [LF_eq F _ h, Finset.sum_range_succ', LF]
  simp [coeff_X_mul]

theorem LF_pow (c x : ℂ) (P : ℂ[X]) : LF (fun h => c * x ^ h) P = c * P.eval x := by
  rw [LF_smul, LF, eval_eq_sum_range]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- the operator `V S⁻¹ (S - ω^x)(S - ω^y)` -/
noncomputable def opJ (ω : ℂ) (x y : ZMod l) : Module.End ℂ (ZMod l → ℂ) where
  toFun f t := chi ω t * (f (t + 1) - (chi ω x + chi ω y) * f t + chi ω x * chi ω y * f (t - 1))
  map_add' f g := by funext t; simp only [Pi.add_apply]; ring
  map_smul' c f := by funext t; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- the operator `V^s S^(-s) P(S)` -/
noncomputable def opP (ω : ℂ) (s : ℕ) (P : ℂ[X]) : Module.End ℂ (ZMod l → ℂ) where
  toFun f t := chi ω t ^ s * LF (fun h => f (t + h - s)) P
  map_add' f g := by funext t; simp only [Pi.add_apply, LF_add]; ring
  map_smul' c f := by funext t; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, LF_smul]; ring

/-- `z_j(t) = ω^(j t)` -/
noncomputable def zz (ω : ℂ) (j : ZMod l) : ZMod l → ℂ := fun t => chi ω (j * t)

section ops
variable {ω : ℂ} (hω : IsPrimitiveRoot ω l)
include hω

theorem opJ_zz (x y j : ZMod l) : opJ ω x y (zz ω j) =
    (chi ω (-j) * ((chi ω j - chi ω x) * (chi ω j - chi ω y))) • zz ω (j + 1) := by
  funext t
  have h1 : chi ω (-j) * chi ω j = 1 := by rw [← chi_add hω, neg_add_cancel, chi_zero hω]
  simp only [opJ, zz, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
  have e1 : chi ω (j * (t + 1)) = chi ω (j * t) * chi ω j := by rw [← chi_add hω]; congr 1; ring
  have e2 : chi ω (j * (t - 1)) = chi ω (j * t) * chi ω (-j) := by rw [← chi_add hω]; congr 1; ring
  have e3 : chi ω ((j + 1) * t) = chi ω (j * t) * chi ω t := by rw [← chi_add hω]; congr 1; ring
  rw [e1, e2, e3]
  linear_combination (chi ω t * chi ω (j * t)) * (chi ω x + chi ω y - chi ω j) * h1

theorem opP_zz (s : ℕ) (P : ℂ[X]) (j : ZMod l) : opP ω s P (zz ω j) =
    (chi ω (-(j * (s : ZMod l))) * P.eval (chi ω j)) • zz ω (j + (s : ZMod l)) := by
  funext t
  simp only [opP, zz, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
  have e : (fun h : ℕ => chi ω (j * (t + (h : ZMod l) - (s : ZMod l)))) = fun h : ℕ => chi ω (j * t + -(j * (s : ZMod l))) * chi ω j ^ h := by
    funext h
    rw [← chi_mul_nat hω, ← chi_add hω]; congr 1; ring
  rw [e, LF_pow, add_mul, mul_comm (s : ZMod l) t, chi_add hω, chi_add hω, chi_mul_nat hω]
  ring

theorem opJ_opP (x y : ZMod l) (s : ℕ) (P : ℂ[X]) (f : ZMod l → ℂ) : opJ ω x y (opP ω s P f) =
    chi ω (s : ZMod l) • opP ω (s + 1) ((X - C (chi ω (x - (s : ZMod l)))) * ((X - C (chi ω (y - (s : ZMod l)))) * P)) f := by
  funext t
  have e : (X - C (chi ω (x - (s : ZMod l)))) * ((X - C (chi ω (y - (s : ZMod l)))) * P) =
      X * (X * P) + (C (-(chi ω (x - (s : ZMod l)) + chi ω (y - (s : ZMod l)))) * (X * P) + C (chi ω (x - (s : ZMod l)) * chi ω (y - (s : ZMod l))) * P) := by
    simp only [C_neg, C_add, C_mul]; ring
  have hx : chi ω x = chi ω (s : ZMod l) * chi ω (x - (s : ZMod l)) := by rw [← chi_add hω]; congr 1; ring
  have hy : chi ω y = chi ω (s : ZMod l) * chi ω (y - (s : ZMod l)) := by rw [← chi_add hω]; congr 1; ring
  have h1 : chi ω (1 : ZMod l) ^ s = chi ω (s : ZMod l) := by rw [← chi_mul_nat hω, one_mul]
  have h2 : chi ω (-1 : ZMod l) ^ s * chi ω (s : ZMod l) = 1 := by
    rw [← chi_mul_nat hω, ← chi_add hω, ← chi_zero hω]; congr 1; ring
  rw [e]
  simp only [opP, opJ, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, LF_add_right, LF_C_mul, LF_X_mul]
  have f1 : (fun h : ℕ => f (t + 1 + h - s)) = fun h : ℕ => f (t + ((h + 1 + 1 : ℕ) : ZMod l) - ((s + 1 : ℕ) : ZMod l)) := by
    funext h; congr 1; push_cast; ring
  have f2 : (fun h : ℕ => f (t + h - s)) = fun h : ℕ => f (t + ((h + 1 : ℕ) : ZMod l) - ((s + 1 : ℕ) : ZMod l)) := by
    funext h; congr 1; push_cast; ring
  have f3 : (fun h : ℕ => f (t - 1 + h - s)) = fun h : ℕ => f (t + (h : ZMod l) - ((s + 1 : ℕ) : ZMod l)) := by
    funext h; congr 1; push_cast; ring
  rw [f1, f2, f3, chi_add hω, sub_eq_add_neg t 1, chi_add hω, mul_pow, mul_pow, h1, hx, hy, pow_succ]
  linear_combination (chi ω t * chi ω t ^ s * chi ω (s : ZMod l) * chi ω (x - (s : ZMod l)) * chi ω (y - (s : ZMod l)) *
    LF (fun h : ℕ => f (t + (h : ZMod l) - ((s + 1 : ℕ) : ZMod l))) P) * h2

theorem zz_li : LinearIndependent ℂ (fun j : ZMod l => zz ω j) := by
  let m : ZMod l → (Multiplicative (ZMod l) →* ℂ) := fun j =>
    { toFun := fun t => chi ω (j * t.toAdd)
      map_one' := by simp [chi_zero hω]
      map_mul' := fun a b => by rw [toAdd_mul, mul_add, chi_add hω] }
  have hm : Function.Injective m := by
    intro i j h
    have := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
    simp only [m, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, mul_one] at this
    exact chi_inj hω this
  exact (linearIndependent_monoidHom (Multiplicative (ZMod l)) ℂ).comp m hm

theorem zz_span : Submodule.span ℂ (Set.range fun j : ZMod l => zz ω j) = ⊤ :=
  (zz_li hω).span_eq_top_of_card_eq_finrank' (by simp)

end ops
end Cycle
/-! ### Entries of the operators on the cycle -/

section Entries

/-- `∏_{r<n} (S - ω^r)` -/
noncomputable def Q0 (ω : ℂ) (n : ℕ) : ℂ[X] := ∏ r ∈ range n, (X - C (ω ^ r))

theorem Q0_monic (ω : ℂ) (n : ℕ) : (Q0 ω n).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem Q0_natDegree (ω : ℂ) (n : ℕ) : (Q0 ω n).natDegree = n := by
  rw [Q0, natDegree_prod_of_monic _ _ fun s _ => monic_X_sub_C _, Finset.sum_congr rfl fun s _ => natDegree_X_sub_C _]
  simp

theorem Q0_coeff {ω : ℂ} {l : ℕ} (hω : IsPrimitiveRoot ω l) {n h : ℕ} (hn : n < l) (hh : h ≤ n) :
    (Q0 ω n).coeff h ≠ 0 := by
  have e : Q0 ω n = (Phi ω 1 n).map (evalRingHom 1) := by
    rw [Phi, Q0, Polynomial.map_prod]
    exact Finset.prod_congr rfl fun s _ => by simp
  rw [e, Phi_eq, Polynomial.map_sum, finsetSum_coeff, Finset.sum_eq_single (n - h, h)]
  · simpa using qb_ne_zero hω hn (Nat.sub_le n h)
  · intro p hp hne
    have hs := Finset.mem_antidiagonal.1 hp
    have : h ≠ p.2 := fun h1 => hne (Prod.ext (by dsimp only; omega) h1.symm)
    simp [coeff_X_pow, this]
  · intro h1; exact absurd (Finset.mem_antidiagonal.2 (by dsimp only; omega)) h1

theorem Q0_zero (ω : ℂ) (e : ℕ) : (Q0 ω (2 * e)).coeff 0 = ω ^ (e * (2 * e - 1)) := by
  induction e with
  | zero => simp [Q0]
  | succ e ih =>
    have h1 : Q0 ω (2 * (e + 1)) = Q0 ω (2 * e) * (X - C (ω ^ (2 * e))) * (X - C (ω ^ (2 * e + 1))) := by
      rw [Q0, show 2 * (e + 1) = 2 * e + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ]; rfl
    rw [h1, mul_coeff_zero, mul_coeff_zero, ih]
    simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub]
    have h2 : (e + 1) * (2 * (e + 1) - 1) = e * (2 * e - 1) + 2 * e + (2 * e + 1) := by
      rcases e with _ | e
      · simp
      · rw [show 2 * (e + 1 + 1) - 1 = 2 * e + 3 by omega, show 2 * (e + 1) - 1 = 2 * e + 1 by omega]; ring
    rw [h2, pow_add, pow_add]; ring

variable {l : ℕ} [NeZero l]

noncomputable def Pol (ω : ℂ) (x y : ZMod l) (e : ℕ) : ℕ → ℂ[X]
  | 0 => Q0 ω (2 * e)
  | j + 1 => (X - C (chi ω (x - ((e + j : ℕ) : ZMod l)))) * ((X - C (chi ω (y - ((e + j : ℕ) : ZMod l)))) * Pol ω x y e j)

theorem Pol_monic (ω : ℂ) (x y : ZMod l) (e j : ℕ) : (Pol ω x y e j).Monic := by
  induction j with
  | zero => exact Q0_monic _ _
  | succ j ih => exact (monic_X_sub_C _).mul ((monic_X_sub_C _).mul ih)

theorem Pol_natDegree (ω : ℂ) (x y : ZMod l) (e j : ℕ) : (Pol ω x y e j).natDegree = 2 * (e + j) := by
  induction j with
  | zero => exact Q0_natDegree _ _
  | succ j ih =>
    rw [Pol, (monic_X_sub_C _).natDegree_mul ((monic_X_sub_C _).mul (Pol_monic ω x y e j)),
      (monic_X_sub_C _).natDegree_mul (Pol_monic ω x y e j), ih, natDegree_X_sub_C, natDegree_X_sub_C]
    ring

variable {ω : ℂ} (hω : IsPrimitiveRoot ω l)
include hω

theorem Pol_zero (x y : ZMod l) (e j : ℕ) : (Pol ω x y e j).coeff 0 =
    chi ω (((e * (2 * e - 1) : ℕ) : ZMod l) + (j : ZMod l) * (x + y) - 2 * (e : ZMod l) * (j : ZMod l) -
      (j : ZMod l) * ((j : ZMod l) - 1)) := by
  induction j with
  | zero => rw [Pol, Q0_zero, ← chi_natCast hω]; congr 1; push_cast; ring
  | succ j ih =>
    rw [Pol, mul_coeff_zero, mul_coeff_zero, ih]
    simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub]
    rw [neg_mul_comm, neg_mul, neg_neg, ← mul_assoc, ← chi_add hω, ← chi_add hω]
    congr 1; push_cast; ring

theorem Pol_zero_ne (x y : ZMod l) (e j : ℕ) : (Pol ω x y e j).coeff 0 ≠ 0 := by
  rw [Pol_zero hω]; exact chi_ne_zero hω _

theorem opJ_pow (x y : ZMod l) (e j : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ ∀ f : ZMod l → ℂ,
    (opJ ω x y ^ j) (opP ω e (Q0 ω (2 * e)) f) = c • opP ω (e + j) (Pol ω x y e j) f := by
  induction j with
  | zero => exact ⟨1, one_ne_zero, fun f => by simp [Pol]⟩
  | succ j ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨c * chi ω ((e + j : ℕ) : ZMod l), mul_ne_zero hc (chi_ne_zero hω _), fun f => ?_⟩
    rw [pow_succ', mul_apply_eq_comp, h, map_smul, opJ_opP hω, smul_smul]
    rfl

omit hω in
/-- distance on the cycle -/
def cd (t t' : ZMod l) : ℕ := min (t' - t).val (l - (t' - t).val)

omit hω in
theorem cast_cond (t t' : ZMod l) (h s : ℕ) :
    t + (h : ZMod l) - (s : ZMod l) = t' ↔ h % l = ((t' - t).val + s) % l := by
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_add, ZMod.natCast_zmod_val]
  constructor
  · intro h; rw [← h]; ring
  · intro h; rw [h]; ring

omit hω in
theorem ent_zero {t t' : ZMod l} {s : ℕ} {P : ℂ[X]} (hs : s < cd t t') (hP : P.natDegree ≤ 2 * s) :
    opP ω s P (Pi.single t' 1) t = 0 := by
  have : LF (fun h : ℕ => (Pi.single t' 1 : ZMod l → ℂ) (t + h - s)) P = 0 := by
    refine Finset.sum_eq_zero fun h hh => ?_
    have hh' := Finset.mem_range.1 hh
    have hd := ZMod.val_lt (t' - t)
    dsimp only
    rw [Pi.single_apply, ite_eq_right, zero_mul]
    rw [cast_cond]
    intro h1
    simp only [cd] at hs
    rw [Nat.mod_eq_of_lt (a := (t' - t).val + s) (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    omega
  simp only [opP, LinearMap.coe_mk, AddHom.coe_mk]
  rw [this, mul_zero]

omit hω in
theorem ent_one {t t' : ZMod l} {s h0 : ℕ} {P : ℂ[X]} (h2 : 2 * s < l) (hP : P.natDegree ≤ 2 * s)
    (h0s : h0 ≤ 2 * s) (hh : h0 % l = ((t' - t).val + s) % l) :
    opP ω s P (Pi.single t' 1) t = chi ω t ^ s * P.coeff h0 := by
  have : LF (fun h : ℕ => (Pi.single t' 1 : ZMod l → ℂ) (t + h - s)) P = P.coeff h0 := by
    rw [LF_eq _ P (Nat.lt_succ_of_le hP), Finset.sum_eq_single h0]
    · rw [Pi.single_apply, ite_eq_left ((cast_cond t t' h0 s).2 hh), one_mul]
    · intro h hr hne
      have hr' := Finset.mem_range.1 hr
      rw [Pi.single_apply, ite_eq_right, zero_mul]
      rw [cast_cond, ← hh, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact hne
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  simp only [opP, LinearMap.coe_mk, AddHom.coe_mk]
  rw [this]

omit hω in
theorem ent_two {t t' : ZMod l} {s : ℕ} {P : ℂ[X]} (h2 : 2 * s = l) (hP : P.natDegree ≤ 2 * s)
    (hd : (t' - t).val = s) :
    opP ω s P (Pi.single t' 1) t = chi ω t ^ s * (P.coeff 0 + P.coeff (2 * s)) := by
  have hl : 0 < l := Nat.pos_of_ne_zero (NeZero.ne l)
  have : LF (fun h : ℕ => (Pi.single t' 1 : ZMod l → ℂ) (t + h - s)) P = P.coeff 0 + P.coeff (2 * s) := by
    rw [LF_eq _ P (Nat.lt_succ_of_le hP), Finset.sum_range_succ, Finset.sum_eq_single 0]
    · rw [Pi.single_apply, Pi.single_apply, ite_eq_left, ite_eq_left, one_mul, one_mul]
      · rw [cast_cond, hd]; congr 1; omega
      · rw [cast_cond, hd, show s + s = l by omega]; simp
    · intro h hr hne
      have hr' := Finset.mem_range.1 hr
      rw [Pi.single_apply, ite_eq_right, zero_mul]
      rw [cast_cond, hd, show s + s = l by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]
      exact hne
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  simp only [opP, LinearMap.coe_mk, AddHom.coe_mk]
  rw [this]

theorem chi_eq_neg_one {n : ZMod l} (h : chi ω n = -1) (h2 : n + n = 0 → n = 0) : False := by
  have h1 : chi ω (n + n) = chi ω (0 : ZMod l) := by rw [chi_add hω, h, chi_zero hω]; norm_num
  rw [h2 (chi_inj hω h1), chi_zero hω] at h
  norm_num at h

/-- the entry at distance exactly `e + j` -/
theorem ent_edge (e j B : ℕ) {t t' : ZMod l} (hd : cd t t' = e + j)
    (hB : 2 * (e + j) = l → B + 1 = j ∧ 2 * e < l) :
    (opJ ω ((e : ZMod l) - 1) ((e : ZMod l) - 1 - (B : ZMod l)) ^ j) (opP ω e (Q0 ω (2 * e)) (Pi.single t' 1)) t ≠ 0 := by
  obtain ⟨c, hc, h⟩ := opJ_pow hω ((e : ZMod l) - 1) ((e : ZMod l) - 1 - (B : ZMod l)) e j
  rw [h, Pi.smul_apply, smul_eq_mul]
  refine mul_ne_zero hc ?_
  set P := Pol ω ((e : ZMod l) - 1) ((e : ZMod l) - 1 - (B : ZMod l)) e j with hPdef
  have hP : P.natDegree = 2 * (e + j) := Pol_natDegree _ _ _ _ _
  have htop : P.coeff (2 * (e + j)) = 1 := by
    have := (Pol_monic ω ((e : ZMod l) - 1) ((e : ZMod l) - 1 - (B : ZMod l)) e j).coeff_natDegree
    rwa [← hPdef, hP] at this
  have hv := ZMod.val_lt (t' - t)
  have hpow : chi ω t ^ (e + j) ≠ 0 := pow_ne_zero _ (chi_ne_zero hω t)
  simp only [cd] at hd
  rcases Nat.lt_or_ge (2 * (e + j)) l with h2 | h2
  · rcases Nat.lt_or_ge (t' - t).val (l - (t' - t).val) with h3 | h3
    · rw [ent_one h2 hP.le le_rfl (by congr 1; omega), htop, mul_one]
      exact hpow
    · rw [ent_one h2 hP.le (Nat.zero_le _) (by rw [show (t' - t).val + (e + j) = l by omega]; simp)]
      exact mul_ne_zero hpow (Pol_zero_ne hω _ _ _ _)
  · have h2' : 2 * (e + j) = l := by omega
    obtain ⟨hB1, he⟩ := hB h2'
    rw [ent_two h2' hP.le (by omega), htop]
    refine mul_ne_zero hpow fun h0 => ?_
    rw [hPdef, Pol_zero hω] at h0
    have h4 : chi ω (-(e : ZMod l)) = -1 := by
      rw [← eq_neg_of_add_eq_zero_left h0]
      congr 1
      have hl : (2 : ZMod l) * ((e : ZMod l) + (j : ZMod l)) = 0 := by
        have := (ZMod.natCast_eq_zero_iff (2 * (e + j)) l).2 (by rw [h2'])
        rw [← this]; push_cast; ring
      have hj : (j : ZMod l) = (B : ZMod l) + 1 := by rw [← hB1]; push_cast; ring
      have hq : ((e * (2 * e - 1) : ℕ) : ZMod l) + (e : ZMod l) = 2 * (e : ZMod l) * (e : ZMod l) := by
        have : e * (2 * e - 1) + e = 2 * e * e := by
          rcases e with _ | e
          · simp
          · rw [show 2 * (e + 1) - 1 = 2 * e + 1 by omega]; ring
        rw [← Nat.cast_add, this]; push_cast; ring
      linear_combination -hq - ((e : ZMod l) - (j : ZMod l)) * hl - (j : ZMod l) * hj
    refine chi_eq_neg_one hω h4 fun h5 => ?_
    have h6 : ((2 * e : ℕ) : ZMod l) = 0 := by push_cast; linear_combination -h5
    rw [ZMod.natCast_eq_zero_iff] at h6
    have := Nat.eq_zero_of_dvd_of_lt h6 he
    obtain rfl : e = 0 := by omega
    simp

/-- the entries of the band operator itself -/
theorem ent_band (e : ℕ) {t t' : ZMod l} (hd : cd t t' ≤ e) (h2 : 2 * e < l) :
    opP ω e (Q0 ω (2 * e)) (Pi.single t' 1) t ≠ 0 := by
  have hv := ZMod.val_lt (t' - t)
  have hpow : chi ω t ^ e ≠ 0 := pow_ne_zero _ (chi_ne_zero hω t)
  simp only [cd] at hd
  obtain ⟨h0, h1, h3⟩ : ∃ h0, h0 ≤ 2 * e ∧ h0 % l = ((t' - t).val + e) % l := by
    rcases Nat.lt_or_ge ((t' - t).val + e) l with h | h
    · rcases Nat.lt_or_ge (2 * e) ((t' - t).val + e) with h3 | h3
      · omega
      · exact ⟨_, h3, rfl⟩
    · exact ⟨(t' - t).val + e - l, by omega, (Nat.mod_eq_sub_mod h).symm⟩
  rw [ent_one h2 (Q0_natDegree _ _).le h1 h3]
  exact mul_ne_zero hpow (Q0_coeff hω h2 h1)

theorem ent_far (x y : ZMod l) (e j : ℕ) {t t' : ZMod l} (hd : e + j < cd t t') :
    (opJ ω x y ^ j) (opP ω e (Q0 ω (2 * e)) (Pi.single t' 1)) t = 0 := by
  obtain ⟨c, hc, h⟩ := opJ_pow hω x y e j
  rw [h, Pi.smul_apply, ent_zero hd (Pol_natDegree _ _ _ _ _).le, smul_zero]

end Entries
/-! ### The invariant subspace -/

section Sub
variable {l : ℕ} [NeZero l] {ω : ℂ} (hω : IsPrimitiveRoot ω l)
include hω

theorem opJ_pow_zz (x y j : ZMod l) (n : ℕ) : ∃ c : ℂ, (opJ ω x y ^ n) (zz ω j) = c • zz ω (j + (n : ZMod l)) := by
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c * (chi ω (-(j + (n : ZMod l))) * ((chi ω (j + (n : ZMod l)) - chi ω x) * (chi ω (j + (n : ZMod l)) - chi ω y))), ?_⟩
    rw [pow_succ', mul_apply_eq_comp, hc, map_smul, opJ_zz hω, smul_smul, Nat.cast_succ, add_assoc]

theorem opJ_kill (x y j : ZMod l) {n b : ℕ} (hn : n < b) (h : j + (n : ZMod l) = x ∨ j + (n : ZMod l) = y) :
    (opJ ω x y ^ b) (zz ω j) = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, b = d + (n + 1) := ⟨b - (n + 1), by omega⟩
  obtain ⟨c, hc⟩ := opJ_pow_zz hω x y j n
  rw [pow_add, mul_apply_eq_comp, pow_succ' _ n, mul_apply_eq_comp, hc, map_smul, opJ_zz hω]
  rcases h with h | h <;> rw [h] <;> simp

/-- the invariant subspace, spanned by `D` consecutive characters -/
noncomputable def Wsp (l : ℕ) [NeZero l] (ω : ℂ) (e D : ℕ) : Submodule ℂ (ZMod l → ℂ) :=
  Submodule.span ℂ (Set.range fun i : Fin D => zz ω ((3 * e + i : ℕ) : ZMod l))

theorem Wsp_mem {e D i : ℕ} (hi : i < D) : zz ω ((3 * e + i : ℕ) : ZMod l) ∈ Wsp l ω e D :=
  Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

theorem Wsp_E {e D : ℕ} (hD : D + 2 * e = l) (f : ZMod l → ℂ) : opP ω e (Q0 ω (2 * e)) f ∈ Wsp l ω e D := by
  have hf : f ∈ Submodule.span ℂ (Set.range fun j : ZMod l => zz ω j) := by rw [zz_span hω]; trivial
  induction hf using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add f g _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul c f _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
  | mem f h =>
    obtain ⟨j, rfl⟩ := h
    dsimp only
    rw [opP_zz hω]
    have hj := ZMod.val_lt j
    rcases Nat.lt_or_ge j.val (2 * e) with h1 | h1
    · have : (Q0 ω (2 * e)).eval (chi ω j) = 0 := by
        rw [Q0, eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_range.2 h1) (by simp [chi])
      rw [this, mul_zero, zero_smul]; exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ ?_
      have : j + (e : ZMod l) = ((3 * e + (j.val - 2 * e) : ℕ) : ZMod l) := by
        rw [show 3 * e + (j.val - 2 * e) = j.val + e by omega, Nat.cast_add, ZMod.natCast_zmod_val]
      rw [this]
      exact Wsp_mem hω (by omega)

theorem Wsp_J {e D : ℕ} (hD : D + 2 * e = l) (y : ZMod l) :
    ∀ w ∈ Wsp l ω e D, opJ ω ((e : ZMod l) - 1) y w ∈ Wsp l ω e D := by
  intro w hw
  induction hw using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add f g _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul c f _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
  | mem f h =>
    obtain ⟨i, rfl⟩ := h
    dsimp only
    rw [opJ_zz hω]
    have hi := i.2
    rcases Nat.lt_or_ge ((i : ℕ) + 1) D with h1 | h1
    · refine Submodule.smul_mem _ _ ?_
      rw [← Nat.cast_succ]
      exact Wsp_mem hω h1
    · have : ((3 * e + i : ℕ) : ZMod l) = (e : ZMod l) - 1 := by
        rw [eq_sub_iff_add_eq, ← Nat.cast_succ, show (3 * e + (i : ℕ)).succ = e + l by omega, Nat.cast_add,
          ZMod.natCast_self, add_zero]
      rw [this, sub_self, zero_mul, mul_zero, zero_smul]; exact Submodule.zero_mem _

omit hω in
theorem Wsp_finrank (e D : ℕ) : Module.finrank ℂ (Wsp l ω e D) ≤ D := by
  exact (finrank_range_le_card (R := ℂ) (fun i : Fin D => zz ω ((3 * e + i : ℕ) : ZMod l))).trans_eq (Fintype.card_fin D)

omit hω in
theorem restrict_pow {V : Type*} [AddCommGroup V] [Module ℂ V] (J : Module.End ℂ V) (W : Submodule ℂ V)
    (h : ∀ w ∈ W, J w ∈ W) (n : ℕ) (w : W) : (((J.restrict h) ^ n) w : V) = (J ^ n) (w : V) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih]; rfl

theorem ker_ge {b e D B : ℕ} (hD : D + 2 * e = l)
    (hB1 : 2 * b ≤ D → B = b) (hB2 : D < 2 * b → B = (D - 1) / 2) :
    min (2 * b) D ≤ Module.finrank ℂ (LinearMap.ker
      ((opJ ω ((e : ZMod l) - 1) ((e : ZMod l) - 1 - (B : ZMod l))).restrict
        (Wsp_J hω hD ((e : ZMod l) - 1 - (B : ZMod l))) ^ b)) := by
  set y := (e : ZMod l) - 1 - (B : ZMod l) with hy
  set JW := (opJ ω ((e : ZMod l) - 1) y).restrict (Wsp_J hω hD y) with hJW
  let ix : Fin (min (2 * b) D) → ℕ := fun a => D - min (2 * b) D + a
  have hix : ∀ a, ix a < D := fun a => by have := a.2; simp only [ix]; omega
  have hk : ∀ a, (⟨zz ω ((3 * e + ix a : ℕ) : ZMod l), Wsp_mem hω (hix a)⟩ : Wsp l ω e D) ∈ LinearMap.ker (JW ^ b) := by
    intro a
    rw [LinearMap.mem_ker]
    refine Subtype.ext ?_
    rw [hJW, restrict_pow]
    have ha := a.2
    obtain ⟨n, hn, h⟩ : ∃ n < b, ix a + n + 1 = D ∨ ix a + n + 1 + B = D := by
      simp only [ix]
      by_cases h1 : 2 * b ≤ D
      · have := hB1 h1
        rcases Nat.lt_or_ge (a : ℕ) b with h2 | h2
        · exact ⟨b - 1 - a, by omega, Or.inr (by omega)⟩
        · exact ⟨2 * b - 1 - a, by omega, Or.inl (by omega)⟩
      · have := hB2 (by omega)
        rcases Nat.lt_or_ge (a : ℕ) (D - B) with h2 | h2
        · exact ⟨D - 1 - B - a, by omega, Or.inr (by omega)⟩
        · exact ⟨D - 1 - a, by omega, Or.inl (by omega)⟩
    refine opJ_kill hω _ _ _ hn ?_
    rcases h with h | h
    · left
      rw [eq_sub_iff_add_eq, ← Nat.cast_add, ← Nat.cast_succ, show (3 * e + ix a + n).succ = e + l by omega,
        Nat.cast_add, ZMod.natCast_self, add_zero]
    · right
      rw [hy, eq_sub_iff_add_eq, eq_sub_iff_add_eq, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_succ,
        show (3 * e + ix a + n + B).succ = e + l by omega, Nat.cast_add, ZMod.natCast_self, add_zero]
  let fam : Fin (min (2 * b) D) → LinearMap.ker (JW ^ b) := fun a => ⟨_, hk a⟩
  have hinj : Function.Injective fun a : Fin (min (2 * b) D) => ((3 * e + ix a : ℕ) : ZMod l) := by
    intro a a' h
    change ((3 * e + ix a : ℕ) : ZMod l) = ((3 * e + ix a' : ℕ) : ZMod l) at h
    rw [Nat.cast_add (3 * e) (ix a), Nat.cast_add (3 * e) (ix a'), add_right_inj, ZMod.natCast_eq_natCast_iff'] at h
    have h1 := hix a
    have h2 := hix a'
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    simp only [ix] at h
    exact Fin.ext (by omega)
  have hli : LinearIndependent ℂ fam := by
    refine LinearIndependent.of_comp ((Wsp l ω e D).subtype.comp (LinearMap.ker (JW ^ b)).subtype) ?_
    exact (zz_li hω).comp _ hinj
  simpa using hli.fintype_card_le_finrank

end Sub

/-! ### The matrix and the lower bound -/

theorem Lin_mul_expand (μ : ℕ → ℂ) (b : ℕ) (G p : ℂ[X]) :
    Lin μ b (G * p) = ∑ a : Fin b, G.coeff a * Lin μ b (X ^ (a : ℕ) * p) := by
  rw [← Finset.sum_range (fun a => G.coeff a * Lin μ b (X ^ a * p))]
  induction G using Polynomial.induction_on' with
  | add P Q hp hq =>
    rw [add_mul, map_add, hp, hq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [coeff_add]; ring
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_assoc, C_mul_eq]
    rcases Nat.lt_or_ge n b with h | h
    · rw [Finset.sum_eq_single n]
      · simp
      · intro i _ hi; rw [coeff_C_mul_X_pow, ite_eq_right hi, zero_mul]
      · intro hh; exact absurd (Finset.mem_range.2 h) hh
    · rw [Lin_X_pow_mul μ h, mul_zero, Finset.sum_eq_zero]
      intro i hi
      have := Finset.mem_range.1 hi
      rw [coeff_C_mul_X_pow, ite_eq_right (by omega), zero_mul]

theorem Lin_expand (μ : ℕ → ℂ) (b i : ℕ) (p q : ℂ[X]) : Lin μ b (X ^ i * (p * q)) =
    ∑ a : Fin b, Lin μ b (X ^ (a : ℕ) * p) * (if i ≤ (a : ℕ) then q.coeff (a - i) else 0) := by
  rw [show X ^ i * (p * q) = (X ^ i * q) * p by ring, Lin_mul_expand]
  exact Finset.sum_congr rfl fun a _ => by rw [coeff_X_pow_mul', mul_comm]

/-- finitely many nonzero polynomials have a common nonzero non-root -/
theorem exists_scale {Ω : Type*} [Fintype Ω] (E : Ω → ℂ[X]) (p : Ω → Prop) (h : ∀ x, p x → E x ≠ 0) :
    ∃ lam : ℂ, lam ≠ 0 ∧ ∀ x, p x → (E x).eval lam ≠ 0 := by
  classical
  have hP : X * (∏ x ∈ univ.filter p, E x) ≠ 0 :=
    mul_ne_zero X_ne_zero (Finset.prod_ne_zero_iff.2 fun x hx => h x (Finset.mem_filter.1 hx).2)
  by_contra hcon
  push Not at hcon
  apply hP
  refine Polynomial.funext fun c => ?_
  rw [eval_mul, eval_X, eval_zero]
  by_cases hc : c = 0
  · rw [hc, zero_mul]
  · obtain ⟨x, hx, h0⟩ := hcon c hc
    rw [eval_prod, Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩) h0, mul_zero]

/-- distance on the path -/
def rd {b : ℕ} (r r' : Fin b) : ℕ := ((r : ℕ) - r') + (r' - r)

section Lower
variable {l : ℕ} [NeZero l]

/-- the entries on the cycle -/
noncomputable def ent (ω : ℂ) (e B j : ℕ) (t t' : ZMod l) : ℂ :=
  (opJ ω ((e : ZMod l) - 1) ((e : ZMod l) - 1 - (B : ZMod l)) ^ j) (opP ω e (Q0 ω (2 * e)) (Pi.single t' 1)) t

theorem cyl_pattern {ω : ℂ} (hω : IsPrimitiveRoot ω l) {μ : ℕ → ℂ} {b k k' e B : ℕ} (hμ : Good μ b)
    (hk : k' + e = k) (hkb : k' + 1 ≤ b) (he : 0 < e → k' + 1 = b) (hl : 2 * e < l)
    (hB2 : l - 2 * e < 2 * b → B = (l - 2 * e - 1) / 2) (a : ℕ → ℂ) (ha : ∀ i ≤ k', a i ≠ 0) :
    ∃ lam : ℂ, lam ≠ 0 ∧ ∀ u w : Fin b × ZMod l,
      ∑ i ∈ antidiagonal k', a i.1 * lam ^ i.1 *
        (Lin μ b (X ^ i.1 * (gs (Lin μ b) u.1 * gs (Lin μ b) w.1)) * ent ω e B i.2 u.2 w.2) ≠ 0 ↔
        rd u.1 w.1 + cd u.2 w.2 ≤ k := by
  classical
  set p := gs (Lin μ b) with hp
  let E : (Fin b × ZMod l) × (Fin b × ZMod l) → ℂ[X] := fun x =>
    ∑ i ∈ antidiagonal k', C (a i.1 * (Lin μ b (X ^ i.1 * (p x.1.1 * p x.2.1)) * ent ω e B i.2 x.1.2 x.2.2)) * X ^ i.1
  have hent : ∀ u w lam, (E (u, w)).eval lam = ∑ i ∈ antidiagonal k', a i.1 * lam ^ i.1 *
        (Lin μ b (X ^ i.1 * (p u.1 * p w.1)) * ent ω e B i.2 u.2 w.2) := by
    intro u w lam
    simp only [E, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hE0 : ∀ x, ¬ rd x.1.1 x.2.1 + cd x.1.2 x.2.2 ≤ k → E x = 0 := by
    intro x hx
    refine Finset.sum_eq_zero fun i hi => ?_
    have hs := Finset.mem_antidiagonal.1 hi
    simp only [rd] at hx
    rcases Nat.lt_or_ge i.1 (((x.1.1 : ℕ) - x.2.1) + (x.2.1 - x.1.1)) with h | h
    · rw [hμ.zero' x.1.1.2 x.2.1.2 h]; simp
    · rw [ent, ent_far hω _ _ e i.2 (by omega)]; simp
  have hE1 : ∀ x, rd x.1.1 x.2.1 + cd x.1.2 x.2.2 ≤ k → E x ≠ 0 := by
    intro x hx h0
    simp only [rd] at hx
    have r1 := x.1.1.2
    have r2 := x.2.1.2
    have hcd : 2 * cd x.1.2 x.2.2 ≤ l := by simp only [cd]; omega
    obtain ⟨i0, h01, h02, h03⟩ : ∃ i0, ((x.1.1 : ℕ) - x.2.1) + (x.2.1 - x.1.1) ≤ i0 ∧ i0 ≤ k' ∧
        ent ω e B (k' - i0) x.1.2 x.2.2 ≠ 0 := by
      rcases Nat.lt_or_ge (cd x.1.2 x.2.2) e with h | h
      · refine ⟨k', by omega, le_rfl, ?_⟩
        rw [Nat.sub_self, ent, pow_zero]
        exact ent_band hω e h.le hl
      · refine ⟨k' - (cd x.1.2 x.2.2 - e), by omega, by omega, ?_⟩
        rw [show k' - (k' - (cd x.1.2 x.2.2 - e)) = cd x.1.2 x.2.2 - e by omega]
        refine ent_edge hω e _ B (by omega) fun h2 => ⟨?_, hl⟩
        have := hB2 (by omega)
        omega
    have h1 : (E x).coeff i0 = 0 := by rw [h0, coeff_zero]
    simp only [E, finsetSum_coeff, coeff_C_mul_X_pow] at h1
    rw [Finset.sum_eq_single (i0, k' - i0)] at h1
    · rw [ite_eq_left rfl] at h1
      refine mul_ne_zero (ha _ h02) (mul_ne_zero ?_ h03) h1
      exact hμ.2 _ r1 _ r2 _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    · intro i hi hne
      have hs := Finset.mem_antidiagonal.1 hi
      rw [ite_eq_right]
      intro h
      exact hne (Prod.ext h.symm (by dsimp only; omega))
    · intro hh
      exact absurd (Finset.mem_antidiagonal.2 (by dsimp only; omega)) hh
  obtain ⟨lam, hl0, hlam⟩ := exists_scale E (fun x => rd x.1.1 x.2.1 + cd x.1.2 x.2.2 ≤ k) hE1
  refine ⟨lam, hl0, fun u w => ?_⟩
  rw [← hent]
  constructor
  · intro h
    by_contra hc
    exact h (by rw [hE0 (u, w) hc, eval_zero])
  · exact hlam (u, w)

theorem cyl_lower {b k k' e : ℕ} (hk : k' + e = k) (hkb : k' + 1 ≤ b) (he : 0 < e → k' + 1 = b) (hl : 2 * e < l)
    (G : SimpleGraph (Fin b × ZMod l)) (hG : ∀ u w, G.Adj u w ↔ u ≠ w ∧ rd u.1 w.1 + cd u.2 w.2 ≤ k)
    (S : Finset (Fin b × ZMod l)) (hS : IsZF G (S : Set (Fin b × ZMod l))) :
    b * l + k' * min (2 * b) (l - 2 * e) ≤ S.card + b * (l - 2 * e) := by
  classical
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω l := ⟨_, Complex.isPrimitiveRoot_exp l (NeZero.ne l)⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ b := ⟨_, Complex.isPrimitiveRoot_exp b (by omega)⟩
  obtain ⟨μ, hμ⟩ := exists_good b
  replace hμ := hμ b le_rfl
  obtain ⟨B, hB1, hB2⟩ : ∃ B, (2 * b ≤ l - 2 * e → B = b) ∧ (l - 2 * e < 2 * b → B = (l - 2 * e - 1) / 2) := by
    by_cases h : 2 * b ≤ l - 2 * e
    · exact ⟨b, fun _ => rfl, fun h' => absurd h (by omega)⟩
    · exact ⟨_, fun h' => absurd h' h, fun _ => rfl⟩
  obtain ⟨lam, hlam0, hlam⟩ := cyl_pattern hω hμ hk hkb he hl hB2 (qb ζ k') (fun i hi => qb_ne_zero hζ (by omega) hi)
  have hD : l - 2 * e + 2 * e = l := by omega
  set D := l - 2 * e with hDdef
  set x := (e : ZMod l) - 1 with hx
  set y := x - (B : ZMod l) with hy
  set JW := (opJ ω x y).restrict (Wsp_J hω hD y) with hJW
  let EW : (ZMod l → ℂ) →ₗ[ℂ] Wsp l ω e D := (opP ω e (Q0 ω (2 * e))).codRestrict _ (Wsp_E hω hD)
  let p := gs (Lin μ b)
  let Q : (Fin b × ZMod l → ℂ) →ₗ[ℂ] (Fin b → ZMod l → ℂ) :=
    { toFun := fun f a t => ∑ r : Fin b, (p r).coeff a * f (r, t)
      map_add' := fun f g => by funext a t; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f => by funext a t; simp [Finset.mul_sum, mul_left_comm] }
  let Λ : (Fin b → Wsp l ω e D) →ₗ[ℂ] (Fin b × ZMod l → ℂ) :=
    { toFun := fun v u => ∑ a : Fin b, Lin μ b (X ^ (a : ℕ) * p u.1) * (v a : ZMod l → ℂ) u.2
      map_add' := fun f g => by funext u; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f => by funext u; simp [Finset.mul_sum, mul_left_comm] }
  let M := Λ ∘ₗ (Th b JW (Phi ζ lam k')) ∘ₗ (EW.compLeft (Fin b)) ∘ₗ Q
  have hentry : ∀ u w, M (Pi.single w 1) u = ∑ i ∈ antidiagonal k', qb ζ k' i.1 * lam ^ i.1 *
        (Lin μ b (X ^ i.1 * (p u.1 * p w.1)) * ent ω e B i.2 u.2 w.2) := by
    rintro ⟨r, t⟩ ⟨r', t'⟩
    have hQ : ∀ a, Q (Pi.single (r', t') 1) a = (p r').coeff a • (Pi.single t' 1 : ZMod l → ℂ) := by
      intro a; funext t1
      change ∑ r1 : Fin b, (p r1).coeff a * (Pi.single (r', t') 1 : Fin b × ZMod l → ℂ) (r1, t1) = _
      rw [Finset.sum_eq_single r']
      · simp [Pi.single_apply]
      · intro r1 _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    change ∑ a : Fin b, Lin μ b (X ^ (a : ℕ) * p r) *
      ((Th b JW (Phi ζ lam k') (fun a => EW (Q (Pi.single (r', t') 1) a)) a : Wsp l ω e D) : ZMod l → ℂ) t = _
    simp only [Th_Phi, hQ, map_smul]
    have h1 : ∀ (a : Fin b) (i : ℕ × ℕ), (((if h : i.1 ≤ (a : ℕ) then (p r').coeff (a - i.1) • (JW ^ i.2) (EW (Pi.single t' 1)) else 0 :
        Wsp l ω e D) : ZMod l → ℂ) t) = (if i.1 ≤ (a : ℕ) then (p r').coeff (a - i.1) else 0) * ent ω e B i.2 t t' := by
      intro a i
      by_cases h : i.1 ≤ (a : ℕ)
      · rw [dite_eq_left h, ite_eq_left h, Submodule.coe_smul, hJW, restrict_pow]; rfl
      · rw [dite_eq_right h, ite_eq_right h, zero_mul]; rfl
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Lin_expand, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hrank := rank_bound' G M (fun u w h => by rw [hentry]; exact (hlam u w).2 ((hG u w).1 h).2)
    (fun u w hne h => by
      rw [hentry]; by_contra hc
      exact h ((hG u w).2 ⟨hne, (hlam u w).1 hc⟩)) S hS
  have h1 : Module.finrank ℂ (LinearMap.range M) ≤ Module.finrank ℂ (LinearMap.range (Th b JW (Phi ζ lam k'))) := by
    have e1 : M = Λ ∘ₗ ((Th b JW (Phi ζ lam k')) ∘ₗ ((EW.compLeft (Fin b)) ∘ₗ Q)) := rfl
    rw [e1, LinearMap.range_comp]
    exact (Submodule.finrank_map_le _ _).trans (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _))
  have h2 := rank_main (k := k') (by omega : 1 ≤ b) (by omega) JW hζ hlam0
  have h3 := ker_ge hω (b := b) hD hB1 hB2
  have h4 := Wsp_finrank (l := l) (ω := ω) e D
  have h5 := Nat.mul_le_mul_left k' h3
  have h6 := Nat.mul_le_mul_left b h4
  simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card] at hrank
  rw [← hJW] at h5
  omega

end Lower
/-! ### The cylinder and its distance -/

section Cylinder
variable {l : ℕ} [NeZero l]

/-- the cycle on `ℤ/l` (for `l ≥ 3`): neighbours differ by `1` -/
def cyc (l : ℕ) : SimpleGraph (ZMod l) := SimpleGraph.fromRel fun s t => t = s + 1

theorem cyc_adj {s t : ZMod l} : (cyc l).Adj s t ↔ s ≠ t ∧ (t = s + 1 ∨ s = t + 1) := SimpleGraph.fromRel_adj _ _ _

/-- the `k`-th power of the cylinder `P_b □ C_l` -/
abbrev cylPower (b l k : ℕ) : SimpleGraph (Fin b × ZMod l) := power (SimpleGraph.pathGraph b □ cyc l) k

theorem val_add_one' (x : ZMod l) : (x + 1).val = if x.val + 1 = l then 0 else x.val + 1 := by
  have hx := ZMod.val_lt x
  have h : x + 1 = ((x.val + 1 : ℕ) : ZMod l) := by rw [Nat.cast_succ, ZMod.natCast_zmod_val]
  rw [h]
  split_ifs with h1
  · rw [h1, ZMod.natCast_self, ZMod.val_zero]
  · exact ZMod.val_natCast_of_lt (by omega)

theorem val_sub_one' (x : ZMod l) : (x - 1).val = if x.val = 0 then l - 1 else x.val - 1 := by
  have h := val_add_one' (x - 1)
  rw [sub_add_cancel] at h
  have h2 := ZMod.val_lt (x - 1)
  split_ifs at h ⊢ <;> omega

theorem cd_step (s t : ZMod l) : cd s t ≤ cd (s + 1) t + 1 ∧ cd (s + 1) t ≤ cd s t + 1 := by
  have h := val_sub_one' (t - s)
  have h2 := ZMod.val_lt (t - s)
  rw [show t - s - 1 = t - (s + 1) by ring] at h
  simp only [cd]
  split_ifs at h <;> omega

theorem cd_self (t : ZMod l) : cd t t = 0 := by simp [cd]

theorem cd_eq_zero {s t : ZMod l} (h : cd s t = 0) : s = t := by
  have h2 := ZMod.val_lt (t - s)
  simp only [cd] at h
  have : (t - s).val = 0 := by omega
  rw [ZMod.val_eq_zero, sub_eq_zero] at this
  exact this.symm

theorem cd_val (s t : ZMod l) : cd s t = min (s.val - t.val + (t.val - s.val)) (l - (s.val - t.val + (t.val - s.val))) := by
  have hs := ZMod.val_lt s
  have ht := ZMod.val_lt t
  rcases le_total s.val t.val with h | h
  · rw [cd, ZMod.val_sub h]; omega
  · have h1 := ZMod.val_sub h
    have h2 : t - s = -(s - t) := by ring
    rw [cd, h2, ZMod.neg_val]
    split_ifs with h3
    · rw [h3, ZMod.val_zero] at h1; omega
    · rw [h1]
      have : s.val ≠ t.val := fun h4 => h3 (by rw [ZMod.val_injective l h4, sub_self])
      omega

theorem cyl_le_length {b : ℕ} {u w : Fin b × ZMod l}
    (p : (SimpleGraph.pathGraph b □ cyc l).Walk u w) : rd u.1 w.1 + cd u.2 w.2 ≤ p.length := by
  induction p with
  | nil => simp [rd, cd_self]
  | @cons u v w h p ih =>
    rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, cyc_adj] at h
    rw [SimpleGraph.Walk.length_cons]
    simp only [rd] at ih ⊢
    rcases h with ⟨h1, h2⟩ | ⟨⟨_, h1⟩, h2⟩
    · rw [h2]; omega
    · rw [h2]
      rcases h1 with h1 | h1
      · have := cd_step u.2 w.2
        rw [← h1] at this
        omega
      · have := cd_step v.2 w.2
        rw [← h1] at this
        omega

theorem exists_cyl_walk {b : ℕ} (hl : 2 ≤ l) : ∀ (n : ℕ) (u w : Fin b × ZMod l), rd u.1 w.1 + cd u.2 w.2 = n →
    ∃ p : (SimpleGraph.pathGraph b □ cyc l).Walk u w, p.length = n := by
  have h01 : (1 : ZMod l) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 1 l).1 (by simpa using h)
    have := Nat.le_of_dvd one_pos this
    omega
  intro n
  induction n with
  | zero =>
    intro u w h
    simp only [rd] at h
    obtain rfl : u = w := Prod.ext (Fin.ext (by omega)) (cd_eq_zero (by omega))
    exact ⟨.nil, rfl⟩
  | succ n ih =>
    rintro ⟨r, t⟩ ⟨r', t'⟩ h
    simp only [rd] at h
    have hr := r.2
    have hr' := r'.2
    have key : ∃ v : Fin b × ZMod l,
        (SimpleGraph.pathGraph b □ cyc l).Adj (r, t) v ∧ rd v.1 r' + cd v.2 t' = n := by
      simp only [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, cyc_adj, rd]
      rcases Nat.lt_trichotomy (r : ℕ) r' with h1 | h1 | h1
      · exact ⟨(⟨r + 1, by omega⟩, t), Or.inl ⟨Or.inl rfl, rfl⟩, by dsimp only; omega⟩
      · have hv := ZMod.val_lt (t' - t)
        rcases Nat.lt_or_ge (l - (t' - t).val) (t' - t).val with h2 | h2
        · refine ⟨(r, t - 1), Or.inr ⟨⟨fun h3 => h01 ?_, Or.inr (by ring)⟩, rfl⟩, ?_⟩
          · dsimp only at h3; linear_combination h3
          · have h4 := val_add_one' (t' - t)
            rw [show t' - t + 1 = t' - (t - 1) by ring] at h4
            simp only [cd] at h ⊢
            split_ifs at h4 <;> omega
        · refine ⟨(r, t + 1), Or.inr ⟨⟨fun h3 => h01 ?_, Or.inl rfl⟩, rfl⟩, ?_⟩
          · dsimp only at h3; linear_combination -h3
          · have h4 := val_sub_one' (t' - t)
            rw [show t' - t - 1 = t' - (t + 1) by ring] at h4
            simp only [cd] at h ⊢
            split_ifs at h4 <;> omega
      · exact ⟨(⟨r - 1, by omega⟩, t), Or.inl ⟨Or.inr (by dsimp only; omega), rfl⟩,
          by dsimp only; omega⟩
    obtain ⟨v, hv, hd⟩ := key
    obtain ⟨p, hp⟩ := ih v (r', t') hd
    exact ⟨.cons hv p, by rw [SimpleGraph.Walk.length_cons, hp]⟩

theorem cylPower_adj {b k : ℕ} (hl : 2 ≤ l) (u w : Fin b × ZMod l) :
    (cylPower b l k).Adj u w ↔ u ≠ w ∧ rd u.1 w.1 + cd u.2 w.2 ≤ k := by
  constructor
  · rintro ⟨h, p, hp⟩
    exact ⟨h, (cyl_le_length p).trans hp⟩
  · rintro ⟨h, hd⟩
    obtain ⟨p, hp⟩ := exists_cyl_walk hl _ u w rfl
    exact ⟨h, p, by omega⟩

/-! ### Upper bounds -/

variable {b k : ℕ} {G : SimpleGraph (Fin b × ZMod l)}
  (hG : ∀ u w, G.Adj u w ↔ u ≠ w ∧ rd u.1 w.1 + cd u.2 w.2 ≤ k)
include hG

/-- the first `k` circles -/
theorem upper_rows (hk0 : 1 ≤ k) (hk : k < b) :
    ∃ S : Finset (Fin b × ZMod l), IsZF G (S : Set (Fin b × ZMod l)) ∧ S.card = k * l := by
  classical
  refine ⟨(univ.image (Fin.castLE hk.le : Fin k → Fin b)) ×ˢ univ, ?_, ?_⟩
  · have key : ∀ (n : ℕ) (r : Fin b) (t : ZMod l), (r : ℕ) = n →
        Black G (↑((univ.image (Fin.castLE hk.le : Fin k → Fin b)) ×ˢ (univ : Finset (ZMod l))) : Set _) (r, t) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro r t hrn
        have hr := r.2
        rcases Nat.lt_or_ge n k with h | h
        · refine Black.init ?_
          rw [Finset.mem_coe, Finset.mem_product]
          exact ⟨Finset.mem_image.2 ⟨⟨r, by omega⟩, Finset.mem_univ _, rfl⟩, Finset.mem_univ _⟩
        · refine Black.force (u := (⟨r - k, by omega⟩, t)) (ih (r - k) (by omega) _ _ rfl) ?_ ?_
          · rw [hG]
            refine ⟨fun h => ?_, ?_⟩
            · have := congrArg (fun z : Fin b × ZMod l => (z.1 : ℕ)) h
              dsimp only at this
              omega
            · simp only [rd, cd_self]; omega
          · rintro ⟨r', t'⟩ hadj hne
            rw [hG] at hadj
            have h2 := hadj.2
            simp only [rd] at h2
            refine ih r' ?_ r' t' rfl
            by_contra hc
            apply hne
            exact Prod.ext (Fin.ext (by dsimp only; omega)) (cd_eq_zero (by dsimp only; omega)).symm
    exact fun v => key _ v.1 v.2 rfl
  · rw [Finset.card_product, Finset.card_image_of_injective _ (Fin.castLE_injective _)]
    simp [ZMod.card]

/-- `2k` consecutive columns -/
theorem upper_cols (hk0 : 1 ≤ k) (hk : 2 * k < l) :
    ∃ S : Finset (Fin b × ZMod l), IsZF G (S : Set (Fin b × ZMod l)) ∧ S.card = b * (2 * k) := by
  classical
  let f : Fin (2 * k) → ZMod l := fun i => ((i : ℕ) : ZMod l)
  have hfv : ∀ i, (f i).val = i := fun i => ZMod.val_natCast_of_lt (by have := i.2; omega)
  refine ⟨univ ×ˢ univ.image f, ?_, ?_⟩
  · have key : ∀ (n : ℕ) (r : Fin b) (t : ZMod l), t.val = n →
        Black G (↑((univ : Finset (Fin b)) ×ˢ univ.image f) : Set _) (r, t) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro r t htn
        have ht := ZMod.val_lt t
        rcases Nat.lt_or_ge n (2 * k) with h | h
        · refine Black.init ?_
          rw [Finset.mem_coe, Finset.mem_product]
          refine ⟨Finset.mem_univ _, Finset.mem_image.2 ⟨⟨t.val, by omega⟩, Finset.mem_univ _, ?_⟩⟩
          exact ZMod.natCast_zmod_val t
        · have hv : (((n - k : ℕ) : ZMod l)).val = n - k := ZMod.val_natCast_of_lt (by omega)
          refine Black.force (u := (r, ((n - k : ℕ) : ZMod l))) (ih (n - k) (by omega) _ _ hv) ?_ ?_
          · rw [hG]
            refine ⟨fun h => ?_, ?_⟩
            · have := congrArg (fun z : Fin b × ZMod l => z.2.val) h
              dsimp only at this
              omega
            · simp only [rd, cd_val, hv]; omega
          · rintro ⟨r', t'⟩ hadj hne
            rw [hG] at hadj
            have h2 := hadj.2
            have ht' := ZMod.val_lt t'
            simp only [rd, cd_val, hv] at h2
            refine ih t'.val ?_ r' t' rfl
            by_contra hc
            apply hne
            exact Prod.ext (Fin.ext (by dsimp only; omega)) (ZMod.val_injective l (by dsimp only; omega))
    exact fun v => key _ v.1 v.2 rfl
  · have hf : Function.Injective f := fun i j h => Fin.ext (by rw [← hfv i, ← hfv j, h])
    rw [Finset.card_product, Finset.card_image_of_injective _ hf]
    simp

/-- all vertices except an arc of `l - 2e` vertices in the last row -/
theorem upper_arc {e : ℕ} (hb : 1 ≤ b) (hk0 : 1 ≤ k) (he : e + b = k + 1) (hl : 2 * e < l) :
    ∃ S : Finset (Fin b × ZMod l), IsZF G (S : Set (Fin b × ZMod l)) ∧ S.card = b * l - (l - 2 * e) := by
  classical
  let f : Fin (l - 2 * e) → Fin b × ZMod l := fun i => (⟨b - 1, by omega⟩, ((i : ℕ) : ZMod l))
  have hfv : ∀ i, (f i).2.val = i := fun i => ZMod.val_natCast_of_lt (by have := i.2; omega)
  have hf : Function.Injective f := fun i j h => Fin.ext (by rw [← hfv i, ← hfv j, h])
  refine ⟨(univ.image f)ᶜ, ?_, ?_⟩
  · have hinit : ∀ v : Fin b × ZMod l, (v.1 : ℕ) ≠ b - 1 ∨ l - 2 * e ≤ v.2.val →
        Black G (↑((univ.image f)ᶜ) : Set (Fin b × ZMod l)) v := by
      intro v hv
      refine Black.init ?_
      rw [Finset.mem_coe, Finset.mem_compl, Finset.mem_image]
      rintro ⟨i, -, rfl⟩
      have h1 := hfv i
      have h2 := i.2
      have h3 : ((f i).1 : ℕ) = b - 1 := rfl
      omega
    have key : ∀ (n : ℕ) (r : Fin b) (t : ZMod l), t.val = n →
        Black G (↑((univ.image f)ᶜ) : Set (Fin b × ZMod l)) (r, t) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro r t htn
        have ht := ZMod.val_lt t
        by_cases hw : (r : ℕ) ≠ b - 1 ∨ l - 2 * e ≤ n
        · exact hinit _ (by dsimp only; omega)
        · obtain ⟨a, ha, haa⟩ : ∃ a < l, (e ≤ n → a = n - e) ∧ (n < e → a = l + n - e) := by
            rcases Nat.lt_or_ge n e with h | h
            · exact ⟨l + n - e, by omega, by omega, by omega⟩
            · exact ⟨n - e, by omega, by omega, by omega⟩
          have hv : ((a : ZMod l)).val = a := ZMod.val_natCast_of_lt ha
          refine Black.force (u := (⟨0, by omega⟩, (a : ZMod l))) ?_ ?_ ?_
          · by_cases h1 : b = 1
            · rcases Nat.lt_or_ge n e with h | h
              · exact hinit _ (Or.inr (by dsimp only; omega))
              · exact ih a (by omega) _ _ hv
            · exact hinit _ (Or.inl (by dsimp only; omega))
          · rw [hG]
            refine ⟨fun h => ?_, ?_⟩
            · have h1 := congrArg (fun z : Fin b × ZMod l => (z.1 : ℕ)) h
              have h2 := congrArg (fun z : Fin b × ZMod l => z.2.val) h
              dsimp only at h1 h2
              omega
            · simp only [rd, cd_val, hv]; omega
          · rintro ⟨r', t'⟩ hadj hne
            rw [hG] at hadj
            have h2 := hadj.2
            have ht' := ZMod.val_lt t'
            have hr' := r'.2
            simp only [rd, cd_val, hv] at h2
            by_cases h3 : (r' : ℕ) ≠ b - 1 ∨ l - 2 * e ≤ t'.val
            · exact hinit _ h3
            · refine ih t'.val ?_ r' t' rfl
              by_contra hc
              apply hne
              exact Prod.ext (Fin.ext (by dsimp only; omega)) (ZMod.val_injective l (by dsimp only; omega))
    exact fun v => key _ v.1 v.2 rfl
  · rw [Finset.card_compl, Finset.card_image_of_injective _ hf, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card]

end Cylinder

/-! ### The theorems -/

theorem zf_eq_of {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (h1 : ∃ S : Finset V, IsZF G (S : Set V) ∧ S.card = n)
    (h2 : ∀ S : Finset V, IsZF G (S : Set V) → n ≤ S.card) : zeroForcingNumber G = n := by
  refine le_antisymm (Nat.sInf_le h1) (le_csInf ⟨_, h1⟩ ?_)
  rintro m ⟨S, hS, rfl⟩
  exact h2 S hS

/-- **Theorem (a).** If `k ≤ b - 1` or `l ≥ 2k + 2`, the zero forcing number is `k * min (2b) l`. -/
theorem zeroForcingNumber_cylPower (b l k : ℕ) (hb : 1 ≤ b) (hl : 3 ≤ l) (hk : 1 ≤ k)
    (h : k + 1 ≤ b ∨ 2 * k + 2 ≤ l) : zeroForcingNumber (cylPower b l k) = k * min (2 * b) l := by
  have : NeZero l := ⟨by omega⟩
  have hG := cylPower_adj (b := b) (k := k) (l := l) (by omega)
  refine zf_eq_of ?_ fun S hS => ?_
  · rcases Nat.lt_or_ge l (2 * b) with h1 | h1
    · rw [min_eq_right h1.le]
      exact upper_rows hG hk (by omega)
    · rw [min_eq_left h1, show k * (2 * b) = b * (2 * k) by ring]
      exact upper_cols hG hk (by omega)
  · rcases Nat.lt_or_ge k b with h1 | h1
    · have := cyl_lower (e := 0) (k' := k) (by omega) h1 (by omega) (by omega) _ hG S hS
      simp only [Nat.mul_zero, Nat.sub_zero] at this
      omega
    · obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
      obtain ⟨e, rfl⟩ : ∃ e, k = c + e := ⟨k - c, by omega⟩
      obtain ⟨D, rfl⟩ : ∃ D, l = 2 * e + D := ⟨l - 2 * e, by omega⟩
      have := cyl_lower (e := e) (k' := c) rfl le_rfl (fun _ => rfl) (by omega) _ hG S hS
      rw [Nat.add_sub_cancel_left, min_eq_left (by omega)] at this
      rw [min_eq_left (by omega)]
      nlinarith

/-- **Theorem (b).** If `b ≤ k`, `l ≤ 2k + 1` and `k` is smaller than the diameter `b - 1 + ⌊l/2⌋`, the zero forcing number
is `b l - (l + 2b - 2 - 2k)`. -/
theorem zeroForcingNumber_cylPower_large (b l k : ℕ) (hb : 1 ≤ b) (hl : 3 ≤ l) (hbk : b ≤ k) (hlk : l ≤ 2 * k + 1)
    (hk : k + 2 ≤ b + l / 2) : zeroForcingNumber (cylPower b l k) = b * l - (l + 2 * b - 2 - 2 * k) := by
  have : NeZero l := ⟨by omega⟩
  have hG := cylPower_adj (b := b) (k := k) (l := l) (by omega)
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, k = c + e := ⟨k - c, by omega⟩
  have hD : l + 2 * (c + 1) - 2 - 2 * (c + e) = l - 2 * e := by omega
  rw [hD]
  refine zf_eq_of (upper_arc hG hb (by omega) (by omega) (by omega)) fun S hS => ?_
  have := cyl_lower (e := e) (k' := c) rfl le_rfl (fun _ => rfl) (by omega) _ hG S hS
  rw [min_eq_right (by omega), Nat.succ_mul c (l - 2 * e)] at this
  omega

/-- **Theorem (c).** From the diameter on, the power is complete. -/
theorem zeroForcingNumber_cylPower_complete (b l k : ℕ) (hb : 1 ≤ b) (hl : 3 ≤ l)
    (hk : b + l / 2 ≤ k + 1) : zeroForcingNumber (cylPower b l k) = b * l - 1 := by
  classical
  have : NeZero l := ⟨by omega⟩
  have hG := cylPower_adj (b := b) (k := k) (l := l) (by omega)
  have hc : ∀ u w, u ≠ w → (cylPower b l k).Adj u w := by
    intro u w h
    rw [hG]
    have h1 := u.1.2
    have h2 := w.1.2
    have h3 := ZMod.val_lt (w.2 - u.2)
    refine ⟨h, ?_⟩
    simp only [rd, cd]; omega
  have hcard : Fintype.card (Fin b × ZMod l) = b * l := by rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  have h1 : 1 * 3 ≤ b * l := Nat.mul_le_mul hb hl
  have : Nontrivial (Fin b × ZMod l) := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  refine zf_eq_of ?_ fun S hS => ?_
  · obtain ⟨v, w, hvw⟩ := exists_pair_ne (Fin b × ZMod l)
    refine ⟨{v}ᶜ, fun x => ?_, by rw [Finset.card_compl, hcard, Finset.card_singleton]⟩
    have hin : ∀ y, y ≠ v → Black (cylPower b l k) (↑({v}ᶜ : Finset (Fin b × ZMod l)) : Set _) y :=
      fun y hy => .init (by simpa using hy)
    by_cases hx : x = v
    · subst hx
      exact .force (hin w hvw.symm) (hc _ _ hvw.symm) fun y _ hy => hin y hy
    · exact hin x hx
  · have := rank_bound (I := Fin 1) (cylPower b l k) (fun _ _ => 1) (fun _ _ => 1) (fun u w _ => by simp)
      (fun u w h h' => absurd (hc u w h) h') S hS
    rw [hcard, Fintype.card_fin] at this
    omega

end OAMD.CylinderPowers
