import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic

open Polynomial Finset

namespace OAMD.GridPowers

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

/-! ### The two-variable functional -/

noncomputable def T (ν μ : ℕ → ℂ) (b l : ℕ) (G : ℂ[X][X]) : ℂ :=
  ∑ j ∈ range l, μ j * Lin ν b (G.coeff j)

section T
variable (ν μ : ℕ → ℂ) (b l : ℕ)

theorem T_add (G H : ℂ[X][X]) : T ν μ b l (G + H) = T ν μ b l G + T ν μ b l H := by
  simp only [T, coeff_add, map_add, mul_add, Finset.sum_add_distrib]

theorem T_sum {ι : Type*} (s : Finset ι) (G : ι → ℂ[X][X]) :
    T ν μ b l (∑ i ∈ s, G i) = ∑ i ∈ s, T ν μ b l (G i) :=
  map_sum (AddMonoidHom.mk' (T ν μ b l) (T_add ν μ b l)) G s

theorem T_C_C (c : ℂ) (G : ℂ[X][X]) : T ν μ b l (C (C c) * G) = c * T ν μ b l G := by
  simp only [T, coeff_C_mul, C_mul_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem T_prod (p q : ℂ[X]) :
    T ν μ b l (C p * q.map C) = Lin ν b p * Lin μ l q := by
  rw [Lin_apply μ l q, Finset.mul_sum, T]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_C_mul, coeff_map, mul_comm p, C_mul_eq]
  ring

theorem T_Y (G : ℂ[X][X]) : T ν μ b l (X ^ l * G) = 0 := by
  refine Finset.sum_eq_zero fun i hi => ?_
  have := Finset.mem_range.1 hi
  rw [coeff_X_pow_mul', ite_eq_right (by omega), map_zero, mul_zero]

theorem T_X {m : ℕ} (h : b ≤ m) (G : ℂ[X][X]) : T ν μ b l (C (X ^ m) * G) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [coeff_C_mul, Lin_X_pow_mul ν h, mul_zero]

theorem T_C (c : ℂ[X]) (G : ℂ[X][X]) :
    T ν μ b l (C c * G) = ∑ i ∈ range b, c.coeff i * T ν μ b l (C (X ^ i) * G) := by
  induction c using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [C_add, add_mul, T_add, hp, hq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [coeff_add]; ring
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, C_mul, mul_assoc, T_C_C]
    rcases Nat.lt_or_ge n b with h | h
    · rw [Finset.sum_eq_single n]
      · simp
      · intro i _ hi; rw [coeff_C_mul_X_pow, ite_eq_right hi, zero_mul]
      · intro hh; exact absurd (Finset.mem_range.2 h) hh
    · rw [T_X ν μ b l h, mul_zero, Finset.sum_eq_zero]
      intro i hi
      have := Finset.mem_range.1 hi
      rw [coeff_C_mul_X_pow, ite_eq_right (by omega), zero_mul]

theorem T_term (H : ℂ[X][X]) (c : ℂ[X]) (j : ℕ) :
    T ν μ b l (H * (C c * X ^ j)) =
      ∑ i : Fin b, T ν μ b l (H * (C (X ^ (i : ℕ)) * X ^ j)) * c.coeff i := by
  have e : H * (C c * X ^ j) = C c * (H * X ^ j) := by ring
  rw [e, T_C, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e' : (C (X ^ (i : ℕ)) * (H * X ^ j) : ℂ[X][X]) = H * (C (X ^ (i : ℕ)) * X ^ j) := by ring
  rw [e']
  exact mul_comm _ _

theorem eq_sum_of_degree_lt (R : ℂ[X][X]) (d : ℕ) (hR : R.degree < (d : WithBot ℕ)) :
    R = ∑ j : Fin d, C (R.coeff j) * X ^ (j : ℕ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : R = 0 := by simpa using hR
    subst this; simp
  · have hd' : R.natDegree < d := by
      by_cases h0 : R = 0
      · subst h0; simpa using hd
      · exact (natDegree_lt_iff_degree_lt h0).2 hR
    have h := R.as_sum_range' d hd'
    conv_lhs => rw [h]
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun j _ => (C_mul_X_pow_eq_monomial).symm

theorem T_expand (H R : ℂ[X][X]) (d : ℕ) (hR : R.degree < (d : WithBot ℕ)) :
    T ν μ b l (H * R) = ∑ a : Fin b × Fin d,
      T ν μ b l (H * (C (X ^ (a.1 : ℕ)) * X ^ (a.2 : ℕ))) * (R.coeff a.2).coeff a.1 := by
  have h1 : T ν μ b l (H * R) = ∑ j : Fin d, T ν μ b l (H * (C (R.coeff j) * X ^ (j : ℕ))) := by
    rw [← T_sum, ← Finset.mul_sum, ← eq_sum_of_degree_lt R d hR]
  rw [h1, Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun j _ => T_term ν μ b l H (R.coeff j) j

/-- The form `∑ a_i x^i y^(k-i)`. -/
noncomputable def Form (a : ℕ → ℂ) (k : ℕ) : ℂ[X][X] :=
  ∑ p ∈ antidiagonal k, C (C (a p.1) * X ^ p.1) * X ^ p.2

theorem T_entry (a : ℕ → ℂ) (k : ℕ) (p q : ℂ[X]) :
    T ν μ b l (C p * q.map C * Form a k) = ∑ i ∈ antidiagonal k,
      a i.1 * (Lin ν b (X ^ i.1 * p) * Lin μ l (X ^ i.2 * q)) := by
  rw [Form, Finset.mul_sum, T_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : C p * q.map C * (C (C (a i.1) * X ^ i.1) * X ^ i.2) =
      C (C (a i.1)) * (C (X ^ i.1 * p) * (X ^ i.2 * q).map C) := by
    rw [Polynomial.map_mul, Polynomial.map_pow, map_X, C_mul (a := X ^ i.1),
      C_mul (a := C (a i.1))]
    ring
  rw [e, T_C_C, T_prod]

theorem T_Phi_full {ω : ℂ} (hω : IsPrimitiveRoot ω l) (lam : ℂ) (hb : b ≤ l) (G : ℂ[X][X]) :
    T ν μ b l (Phi ω lam l * G) = 0 := by
  rw [Phi_eq, Finset.sum_mul, T_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hs := Finset.mem_antidiagonal.1 hi
  rcases Nat.eq_zero_or_pos i.1 with h0 | h0
  · rw [show i.2 = l by omega, mul_right_comm, mul_comm, T_Y]
  · rcases Nat.lt_or_ge i.1 l with h1 | h1
    · rw [qb_mid hω h0 h1]
      simp [T]
    · rw [C_mul, mul_assoc, mul_assoc, T_C_C, T_X ν μ b l (by omega), mul_zero]

end T

/-! ### The matrix -/

/-- grid distance -/
def gd {b l : ℕ} (u w : Fin b × Fin l) : ℕ :=
  ((u.1 : ℕ) - w.1 + (w.1 - u.1)) + ((u.2 : ℕ) - w.2 + (w.2 - u.2))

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

/-- The entries of the matrix: for a suitable scale `lam` they are nonzero exactly at distance `≤ k`. -/
theorem pattern {μ : ℕ → ℂ} {b l k : ℕ} (hgb : Good μ b) (hgl : Good μ l) (hk : k + 2 ≤ b + l)
    (a : ℕ → ℂ) (ha : ∀ i ≤ k, a i ≠ 0) : ∃ lam : ℂ, ∀ u w : Fin b × Fin l,
      ∑ i ∈ antidiagonal k, a i.1 * lam ^ i.1 *
        (Lin μ b (X ^ i.1 * (gs (Lin μ b) u.1 * gs (Lin μ b) w.1)) *
          Lin μ l (X ^ i.2 * (gs (Lin μ l) u.2 * gs (Lin μ l) w.2))) ≠ 0 ↔ gd u w ≤ k := by
  classical
  set p := gs (Lin μ b) with hp
  set q := gs (Lin μ l) with hq
  let E : (Fin b × Fin l) × (Fin b × Fin l) → ℂ[X] := fun x =>
    ∑ i ∈ antidiagonal k, C (a i.1 * (Lin μ b (X ^ i.1 * (p x.1.1 * p x.2.1)) *
      Lin μ l (X ^ i.2 * (q x.1.2 * q x.2.2)))) * X ^ i.1
  have hent : ∀ u w lam, (E (u, w)).eval lam = ∑ i ∈ antidiagonal k, a i.1 * lam ^ i.1 *
        (Lin μ b (X ^ i.1 * (p u.1 * p w.1)) * Lin μ l (X ^ i.2 * (q u.2 * q w.2))) := by
    intro u w lam
    simp only [E, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hE0 : ∀ x, ¬ gd x.1 x.2 ≤ k → E x = 0 := by
    intro x hx
    refine Finset.sum_eq_zero fun i hi => ?_
    have hs := Finset.mem_antidiagonal.1 hi
    simp only [gd] at hx
    rcases Nat.lt_or_ge i.1 (((x.1.1 : ℕ) - x.2.1) + (x.2.1 - x.1.1)) with h | h
    · rw [hgb.zero' x.1.1.2 x.2.1.2 h]; simp
    · rw [hgl.zero' x.1.2.2 x.2.2.2 (j := i.2) (by omega)]; simp
  have hE1 : ∀ x, gd x.1 x.2 ≤ k → E x ≠ 0 := by
    intro x hx h0
    simp only [gd] at hx
    have r1 := x.1.1.2
    have r2 := x.2.1.2
    have r3 := x.1.2.2
    have r4 := x.2.2.2
    obtain ⟨i0, h01, h02, h03, h04⟩ : ∃ i0, ((x.1.1 : ℕ) - x.2.1) + (x.2.1 - x.1.1) ≤ i0 ∧
        i0 < b ∧ k < l + i0 ∧ i0 + (((x.1.2 : ℕ) - x.2.2) + (x.2.2 - x.1.2)) ≤ k :=
      ⟨max (((x.1.1 : ℕ) - x.2.1) + (x.2.1 - x.1.1)) (k + 1 - l), by omega, by omega, by omega,
        by omega⟩
    have h1 : (E x).coeff i0 = 0 := by rw [h0, coeff_zero]
    simp only [E, finsetSum_coeff, coeff_C_mul_X_pow] at h1
    rw [Finset.sum_eq_single (i0, k - i0)] at h1
    · rw [ite_eq_left rfl] at h1
      refine mul_ne_zero (ha _ (by dsimp only; omega)) (mul_ne_zero ?_ ?_) h1
      · exact hgb.2 _ r1 _ r2 _ h02 (by dsimp only; omega) (by dsimp only; omega)
      · exact hgl.2 _ r3 _ r4 _ (by dsimp only; omega) (by dsimp only; omega)
          (by dsimp only; omega)
    · intro i hi hne
      have hs := Finset.mem_antidiagonal.1 hi
      rw [ite_eq_right]
      intro h
      exact hne (Prod.ext h.symm (by dsimp only; omega))
    · intro hh
      exact absurd (Finset.mem_antidiagonal.2 (by dsimp only; omega)) hh
  obtain ⟨lam, hlam⟩ : ∃ lam : ℂ, ∀ x, gd x.1 x.2 ≤ k → (E x).eval lam ≠ 0 := by
    have hP : (∏ x ∈ univ.filter (fun x : (Fin b × Fin l) × (Fin b × Fin l) =>
        gd x.1 x.2 ≤ k), E x) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun x hx => hE1 x (Finset.mem_filter.1 hx).2
    by_contra hcon
    push Not at hcon
    apply hP
    refine Polynomial.funext fun c => ?_
    obtain ⟨x, hx, h0⟩ := hcon c
    rw [eval_prod, eval_zero]
    exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩) h0
  refine ⟨lam, fun u w => ?_⟩
  rw [← hent]
  constructor
  · intro h
    by_contra hc
    exact h (by rw [hE0 (u, w) hc, eval_zero])
  · exact hlam (u, w)

/-- the polynomial `p_r(x) q_t(y)` attached to the vertex `(r, t)` -/
noncomputable def vtx (μ : ℕ → ℂ) (b l : ℕ) (u : Fin b × Fin l) : ℂ[X][X] :=
  C (gs (Lin μ b) u.1) * (gs (Lin μ l) u.2).map C

theorem T_vtx (μ : ℕ → ℂ) (b l k : ℕ) (a : ℕ → ℂ) (u w : Fin b × Fin l) :
    T μ μ b l (vtx μ b l u * Form a k * vtx μ b l w) = ∑ i ∈ antidiagonal k, a i.1 *
      (Lin μ b (X ^ i.1 * (gs (Lin μ b) u.1 * gs (Lin μ b) w.1)) *
        Lin μ l (X ^ i.2 * (gs (Lin μ l) u.2 * gs (Lin μ l) w.2))) := by
  have e : vtx μ b l u * Form a k * vtx μ b l w =
      C (gs (Lin μ b) u.1 * gs (Lin μ b) w.1) *
        (gs (Lin μ l) u.2 * gs (Lin μ l) w.2).map C * Form a k := by
    rw [vtx, vtx, C_mul, Polynomial.map_mul]
    ring
  rw [e, T_entry]

/-- First range `k < l`: a matrix of rank at most `b (l - k)`. -/
theorem core (b l k : ℕ) (hb0 : 1 ≤ b) (hb : b ≤ l) (hk : k < l) :
    ∃ (U : Fin b × Fin l → Fin b × Fin (l - k) → ℂ) (W : Fin b × Fin (l - k) → Fin b × Fin l → ℂ),
      ∀ u w, ∑ a, U u a * W a w ≠ 0 ↔ gd u w ≤ k := by
  obtain ⟨μ, hμ⟩ := exists_good l
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω l :=
    ⟨_, Complex.isPrimitiveRoot_exp l (by omega)⟩
  obtain ⟨lam, hlam⟩ := pattern (hμ b hb) (hμ l le_rfl) (by omega : k + 2 ≤ b + l) (qb ω k)
    (fun i hi => qb_ne_zero hω hk hi)
  have hPhi : Phi ω lam k = Form (fun i => qb ω k i * lam ^ i) k := Phi_eq ω lam k
  let Φ' : ℂ[X][X] := ∏ s ∈ Finset.Ico k l, (X - C (C (ω ^ s * lam) * X))
  have hm : Φ'.Monic := monic_prod_of_monic _ _ fun s _ => monic_X_sub_C _
  have hfull : Phi ω lam k * Φ' = Phi ω lam l :=
    Finset.prod_range_mul_prod_Ico _ hk.le
  have hdeg : Φ'.degree = ((l - k : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hm.ne_zero, natDegree_prod_of_monic _ _ fun s _ => monic_X_sub_C _,
      Finset.sum_congr rfl fun s _ => natDegree_X_sub_C _]
    simp
  refine ⟨fun u a => T μ μ b l (vtx μ b l u * Phi ω lam k *
      (C (X ^ (a.1 : ℕ)) * X ^ (a.2 : ℕ))),
    fun a w => ((vtx μ b l w %ₘ Φ').coeff a.2).coeff a.1, fun u w => ?_⟩
  have h1 := T_expand μ μ b l (vtx μ b l u * Phi ω lam k) (vtx μ b l w %ₘ Φ') (l - k)
    (by rw [← hdeg]; exact degree_modByMonic_lt _ hm)
  have h2 : T μ μ b l (vtx μ b l u * Phi ω lam k * vtx μ b l w) =
      T μ μ b l (vtx μ b l u * Phi ω lam k * (vtx μ b l w %ₘ Φ')) := by
    conv_lhs => rw [← modByMonic_add_div (vtx μ b l w) Φ']
    rw [mul_add, T_add, show vtx μ b l u * Phi ω lam k * (Φ' * (vtx μ b l w /ₘ Φ')) =
      (Phi ω lam k * Φ') * (vtx μ b l u * (vtx μ b l w /ₘ Φ')) by ring, hfull,
      T_Phi_full μ μ b l hω lam hb, add_zero]
  rw [← h1, ← h2, hPhi, T_vtx]
  exact hlam u w

/-- Second range `l ≤ k + 1`: a matrix of rank at most `b + l - 1 - k`. -/
theorem core2 (b l k : ℕ) (hb : b ≤ l) (hk : l ≤ k + 1) (hk2 : k + 2 ≤ b + l) :
    ∃ (U : Fin b × Fin l → Fin (b + l - 1 - k) → ℂ) (W : Fin (b + l - 1 - k) → Fin b × Fin l → ℂ),
      ∀ u w, ∑ a, U u a * W a w ≠ 0 ↔ gd u w ≤ k := by
  obtain ⟨μ, hμ⟩ := exists_good l
  obtain ⟨lam, hlam⟩ := pattern (hμ b hb) (hμ l le_rfl) hk2 (fun _ => 1) (fun _ _ => one_ne_zero)
  set Ψ : ℂ[X][X] := Form (fun i => 1 * lam ^ i) k with hΨ
  have hgeom : Ψ = ∑ i ∈ range (k + 1), (C (C lam * X)) ^ i * X ^ (k + 1 - 1 - i) := by
    rw [hΨ, Form, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [one_mul, C_mul, C_pow, mul_pow, Nat.add_sub_cancel]
  have hkill : ∀ G : ℂ[X][X], T μ μ b l ((X - C (C lam * X)) * Ψ * G) = 0 := by
    intro G
    have e : (X - C (C lam * X)) * Ψ = X ^ (k + 1) - C (C (lam ^ (k + 1))) * C (X ^ (k + 1)) := by
      have := geom_sum₂_mul (C (C lam * X) : ℂ[X][X]) X (k + 1)
      rw [← hgeom] at this
      have h2 : (C (C lam * X) : ℂ[X][X]) ^ (k + 1) = C (C (lam ^ (k + 1))) * C (X ^ (k + 1)) := by
        rw [← C_mul, ← C_pow, mul_pow, C_pow]
      rw [← h2]
      linear_combination -this
    obtain ⟨d, hd⟩ : ∃ d, k + 1 = l + d := ⟨k + 1 - l, by omega⟩
    have e2 : ((X : ℂ[X][X]) ^ (k + 1) - C (C (lam ^ (k + 1))) * C (X ^ (k + 1))) * G =
        X ^ l * (X ^ d * G) + C (C (-lam ^ (k + 1))) * (C (X ^ (k + 1)) * G) := by
      rw [show (X : ℂ[X][X]) ^ (k + 1) = X ^ l * X ^ d by rw [hd, pow_add], C_neg, C_neg]
      ring
    rw [e, e2, T_add, T_Y, T_C_C, T_X μ μ b l (by omega), mul_zero, add_zero]
  have hhigh : ∀ (j : ℕ) (G : ℂ[X][X]), b + l - 1 - k ≤ j →
      T μ μ b l (C (X ^ j) * (G * Ψ)) = 0 := by
    intro j G hj
    rw [hΨ, Form, Finset.mul_sum, Finset.mul_sum, T_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hs := Finset.mem_antidiagonal.1 hi
    rcases Nat.lt_or_ge i.2 l with h | h
    · have e : (C (X ^ j) * (G * (C (C (1 * lam ^ i.1) * X ^ i.1) * X ^ i.2)) : ℂ[X][X]) =
          C (X ^ (j + i.1)) * (C (C (1 * lam ^ i.1)) * G * X ^ i.2) := by
        rw [pow_add, C_mul (a := X ^ j), C_mul (a := C (1 * lam ^ i.1))]; ring
      rw [e, T_X μ μ b l (by omega)]
    · obtain ⟨d, hd⟩ : ∃ d, i.2 = l + d := ⟨i.2 - l, by omega⟩
      have e : (C (X ^ j) * (G * (C (C (1 * lam ^ i.1) * X ^ i.1) * X ^ i.2)) : ℂ[X][X]) =
          X ^ l * (C (X ^ j) * (G * (C (C (1 * lam ^ i.1) * X ^ i.1) * X ^ d))) := by
        rw [hd, pow_add]; ring
      rw [e, T_Y]
  refine ⟨fun u a => T μ μ b l (C (X ^ (a : ℕ)) * (vtx μ b l u * Ψ)),
    fun a w => ((vtx μ b l w).eval (C lam * X)).coeff a, fun u w => ?_⟩
  obtain ⟨Q, hQ⟩ := X_sub_C_dvd_sub_C_eval (a := C lam * X) (p := vtx μ b l w)
  have hQ' : vtx μ b l w = C ((vtx μ b l w).eval (C lam * X)) + (X - C (C lam * X)) * Q := by
    rw [← hQ]; ring
  set c := (vtx μ b l w).eval (C lam * X) with hc
  have h1 : T μ μ b l (vtx μ b l u * Ψ * vtx μ b l w) =
      ∑ i ∈ range b, c.coeff i * T μ μ b l (C (X ^ i) * (vtx μ b l u * Ψ)) := by
    conv_lhs => rw [hQ']
    rw [show vtx μ b l u * Ψ * (C c + (X - C (C lam * X)) * Q) =
      C c * (vtx μ b l u * Ψ) + (X - C (C lam * X)) * Ψ * (vtx μ b l u * Q) by ring, T_add,
      hkill, add_zero, T_C]
  have h2 : ∑ i ∈ range b, c.coeff i * T μ μ b l (C (X ^ i) * (vtx μ b l u * Ψ)) =
      ∑ i ∈ range (b + l - 1 - k), c.coeff i * T μ μ b l (C (X ^ i) * (vtx μ b l u * Ψ)) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
    rw [hhigh i _ (by simpa using hi), mul_zero]
  have h3 : ∑ a : Fin (b + l - 1 - k), T μ μ b l (C (X ^ (a : ℕ)) * (vtx μ b l u * Ψ)) *
      c.coeff a = T μ μ b l (vtx μ b l u * Ψ * vtx μ b l w) := by
    rw [h1, h2, Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h3, hΨ, T_vtx]
  exact hlam u w

/-! ### The grid -/

theorem gd_le_length {b l : ℕ} {u w : Fin b × Fin l}
    (p : (SimpleGraph.pathGraph b □ SimpleGraph.pathGraph l).Walk u w) : gd u w ≤ p.length := by
  induction p with
  | nil => simp [gd]
  | cons h p ih =>
    rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj] at h
    rw [SimpleGraph.Walk.length_cons]
    simp only [gd] at ih ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] at * <;> omega

theorem exists_walk {b l : ℕ} : ∀ (n : ℕ) (u w : Fin b × Fin l), gd u w = n →
    ∃ p : (SimpleGraph.pathGraph b □ SimpleGraph.pathGraph l).Walk u w, p.length = n := by
  intro n
  induction n with
  | zero =>
    intro u w h
    simp only [gd] at h
    obtain rfl : u = w := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    exact ⟨.nil, rfl⟩
  | succ n ih =>
    rintro ⟨r, t⟩ ⟨r', t'⟩ h
    simp only [gd] at h
    have hr := r.2
    have hr' := r'.2
    have ht := t.2
    have ht' := t'.2
    have key : ∃ v : Fin b × Fin l,
        (SimpleGraph.pathGraph b □ SimpleGraph.pathGraph l).Adj (r, t) v ∧ gd v (r', t') = n := by
      simp only [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, gd]
      rcases Nat.lt_trichotomy (r : ℕ) r' with h1 | h1 | h1
      · exact ⟨(⟨r + 1, by omega⟩, t), Or.inl ⟨Or.inl rfl, rfl⟩, by dsimp only; omega⟩
      · rcases Nat.lt_or_ge (t : ℕ) t' with h2 | h2
        · exact ⟨(r, ⟨t + 1, by omega⟩), Or.inr ⟨Or.inl rfl, rfl⟩, by dsimp only; omega⟩
        · exact ⟨(r, ⟨t - 1, by omega⟩), Or.inr ⟨Or.inr (by dsimp only; omega), rfl⟩,
            by dsimp only; omega⟩
      · exact ⟨(⟨r - 1, by omega⟩, t), Or.inl ⟨Or.inr (by dsimp only; omega), rfl⟩,
          by dsimp only; omega⟩
    obtain ⟨v, hv, hd⟩ := key
    obtain ⟨p, hp⟩ := ih v _ hd
    exact ⟨.cons hv p, by rw [SimpleGraph.Walk.length_cons, hp]⟩

abbrev gridPower (b l k : ℕ) : SimpleGraph (Fin b × Fin l) :=
  power (SimpleGraph.pathGraph b □ SimpleGraph.pathGraph l) k

theorem gridPower_adj {b l k : ℕ} {u w : Fin b × Fin l} :
    (gridPower b l k).Adj u w ↔ u ≠ w ∧ gd u w ≤ k := by
  constructor
  · rintro ⟨h, p, hp⟩
    exact ⟨h, (gd_le_length p).trans hp⟩
  · rintro ⟨h, hd⟩
    obtain ⟨p, hp⟩ := exists_walk _ u w rfl
    exact ⟨h, p, by omega⟩

theorem lower {b l k : ℕ} {I : Type*} [Fintype I] (U : Fin b × Fin l → I → ℂ)
    (W : I → Fin b × Fin l → ℂ) (h : ∀ u w, ∑ a, U u a * W a w ≠ 0 ↔ gd u w ≤ k)
    (B : Finset (Fin b × Fin l)) (hB : IsZF (gridPower b l k) (B : Set (Fin b × Fin l))) :
    b * l ≤ B.card + Fintype.card I := by
  have := rank_bound (gridPower b l k) U W
    (fun u w huw => (h u w).2 (gridPower_adj.1 huw).2)
    (fun u w hne hn => by
      by_contra hc
      exact hn (gridPower_adj.2 ⟨hne, (h u w).1 hc⟩)) B hB
  simpa only [Fintype.card_prod, Fintype.card_fin] using this

theorem upper (b l k : ℕ) (hk0 : 1 ≤ k) (hk : k < l) :
    ∃ B : Finset (Fin b × Fin l), IsZF (gridPower b l k) (B : Set (Fin b × Fin l)) ∧
      B.card = b * k := by
  classical
  refine ⟨univ.image fun x : Fin b × Fin k => (x.1, Fin.castLE hk.le x.2), ?_, ?_⟩
  · have key : ∀ (n : ℕ) (r : Fin b) (t : Fin l), (t : ℕ) = n →
        Black (gridPower b l k) (↑(univ.image fun x : Fin b × Fin k =>
          (x.1, Fin.castLE hk.le x.2)) : Set (Fin b × Fin l)) (r, t) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro r t htn
        have ht := t.2
        rcases Nat.lt_or_ge n k with h | h
        · refine Black.init ?_
          simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range]
          exact ⟨(r, ⟨t, by omega⟩), rfl⟩
        · refine Black.force (u := (r, ⟨t - k, by omega⟩)) (ih (t - k) (by omega) r _ rfl) ?_ ?_
          · rw [gridPower_adj]
            refine ⟨fun h => ?_, ?_⟩
            · have := congrArg (fun z : Fin b × Fin l => (z.2 : ℕ)) h
              dsimp only at this
              omega
            · simp only [gd]; omega
          · rintro ⟨r', t'⟩ hadj hne
            rw [gridPower_adj] at hadj
            have h2 := hadj.2
            simp only [gd] at h2
            refine ih t' ?_ r' t' rfl
            by_contra hc
            apply hne
            exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
    exact fun v => key _ v.1 v.2 rfl
  · rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    rintro ⟨a, c⟩ ⟨a', c'⟩ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun z : Fin b × Fin l => (z.2 : ℕ)) h
    exact Prod.ext h1 (Fin.ext (by simpa using h2))

theorem zf_grid (b l k : ℕ) (hb0 : 1 ≤ b) (hb : b ≤ l) (hk0 : 1 ≤ k) (hk : k < l) :
    zeroForcingNumber (gridPower b l k) = b * k := by
  refine le_antisymm (Nat.sInf_le (upper b l k hk0 hk)) ?_
  refine le_csInf ⟨_, upper b l k hk0 hk⟩ ?_
  rintro n ⟨B, hB, rfl⟩
  obtain ⟨U, W, h⟩ := core b l k hb0 hb hk
  have := lower U W h B hB
  simp only [Fintype.card_prod, Fintype.card_fin] at this
  obtain ⟨d, rfl⟩ : ∃ d, l = k + d := ⟨l - k, by omega⟩
  rw [Nat.add_sub_cancel_left, Nat.mul_add] at this
  omega

/-- For `l ≤ k + 1` all vertices except the last `b + l - 1 - k` of the last column force the rest. -/
theorem upper2 (b l k : ℕ) (hb : b ≤ l) (hk0 : 1 ≤ k) (hk : l ≤ k + 1) (hk2 : k + 2 ≤ b + l) :
    ∃ B : Finset (Fin b × Fin l), IsZF (gridPower b l k) (B : Set (Fin b × Fin l)) ∧
      B.card = b * l - (b + l - 1 - k) := by
  classical
  let f : Fin (b + l - 1 - k) → Fin b × Fin l := fun i =>
    (⟨k + 1 - l + i, by have := i.2; omega⟩, ⟨l - 1, by omega⟩)
  have hf : Function.Injective f := by
    intro i j h
    have := congrArg (fun z : Fin b × Fin l => (z.1 : ℕ)) h
    simp only [f] at this
    exact Fin.ext (by omega)
  refine ⟨(univ.image f)ᶜ, ?_, ?_⟩
  · have hinit : ∀ v : Fin b × Fin l, (v.2 : ℕ) ≠ l - 1 ∨ (v.1 : ℕ) < k + 1 - l →
        Black (gridPower b l k) (↑((univ.image f)ᶜ) : Set (Fin b × Fin l)) v := by
      intro v hv
      refine Black.init ?_
      rw [Finset.mem_coe, Finset.mem_compl, Finset.mem_image]
      rintro ⟨i, -, rfl⟩
      simp only [f] at hv
      omega
    have key : ∀ (n : ℕ) (r : Fin b) (t : Fin l), (r : ℕ) = n → (t : ℕ) = l - 1 →
        Black (gridPower b l k) (↑((univ.image f)ᶜ) : Set (Fin b × Fin l)) (r, t) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro r t hr ht
        have hrb := r.2
        rcases Nat.lt_or_ge n (k + 1 - l) with h | h
        · exact hinit _ (Or.inr (by dsimp only; omega))
        · refine Black.force (u := (⟨0, by omega⟩, ⟨n + l - 1 - k, by omega⟩)) ?_ ?_ ?_
          · rcases Nat.lt_or_ge n k with h1 | h1
            · exact hinit _ (Or.inl (by dsimp only; omega))
            · exact ih 0 (by omega) _ _ rfl (by dsimp only; omega)
          · rw [gridPower_adj]
            refine ⟨fun h' => ?_, ?_⟩
            · have h1 := congrArg (fun z : Fin b × Fin l => (z.1 : ℕ)) h'
              have h2 := congrArg (fun z : Fin b × Fin l => (z.2 : ℕ)) h'
              dsimp only at h1 h2
              omega
            · simp only [gd]; omega
          · rintro ⟨r', t'⟩ hadj hne
            rw [gridPower_adj] at hadj
            have h2 := hadj.2
            simp only [gd] at h2
            by_cases ht' : (t' : ℕ) = l - 1
            · refine ih r' ?_ r' t' rfl ht'
              by_contra hc
              apply hne
              exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
            · exact hinit _ (Or.inl ht')
    intro v
    by_cases hv : (v.2 : ℕ) = l - 1
    · exact key _ v.1 v.2 rfl hv
    · exact hinit v (Or.inl hv)
  · rw [Finset.card_compl, Finset.card_image_of_injective _ hf, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]

theorem zf_grid2 (b l k : ℕ) (hb : b ≤ l) (hk0 : 1 ≤ k) (hk : l ≤ k + 1) (hk2 : k + 2 ≤ b + l) :
    zeroForcingNumber (gridPower b l k) = b * l - (b + l - 1 - k) := by
  refine le_antisymm (Nat.sInf_le (upper2 b l k hb hk0 hk hk2)) ?_
  refine le_csInf ⟨_, upper2 b l k hb hk0 hk hk2⟩ ?_
  rintro n ⟨B, hB, rfl⟩
  obtain ⟨U, W, h⟩ := core2 b l k hb hk hk2
  have := lower U W h B hB
  rw [Fintype.card_fin] at this
  omega

/-! ### Swapping the two sides -/

theorem Black.map {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G')
    {B : Set V} {v : V} (h : Black G B v) : Black G' (e '' B) (e v) := by
  induction h with
  | init h => exact Black.init ⟨_, h, rfl⟩
  | force _ huw _ ihu ih =>
    refine Black.force ihu (e.map_adj_iff.2 huw) fun x hx hne => ?_
    have := ih (e.symm x) (by rw [← e.map_adj_iff]; simpa using hx)
      (fun h => hne (by rw [← h]; simp))
    simpa using this

theorem zf_iso_le {V V' : Type*} [Finite V'] {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') : zeroForcingNumber G ≤ zeroForcingNumber G' := by
  classical
  have := Fintype.ofFinite V'
  have hne : {n | ∃ B : Finset V', IsZF G' (B : Set V') ∧ B.card = n}.Nonempty :=
    ⟨_, univ, fun v => Black.init (by simp), rfl⟩
  obtain ⟨B, hB, hc⟩ := Nat.sInf_mem hne
  refine Nat.sInf_le ⟨B.map e.symm.toEquiv.toEmbedding, fun v => ?_, ?_⟩
  · have := (hB (e v)).map e.symm
    simpa using this
  · rw [Finset.card_map, hc]; rfl

def powerIso {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') (k : ℕ) :
    power G k ≃g power G' k where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    constructor
    · rintro ⟨h, p, hp⟩
      refine ⟨fun h' => h (by rw [h']), ?_⟩
      refine ⟨(p.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v), ?_⟩
      simpa using hp
    · rintro ⟨h, p, hp⟩
      exact ⟨fun h' => h (e.injective h'), p.map e.toHom, by simpa using hp⟩

theorem zf_swap (b l k : ℕ) :
    zeroForcingNumber (gridPower b l k) = zeroForcingNumber (gridPower l b k) := by
  have e := powerIso (SimpleGraph.boxProdComm (SimpleGraph.pathGraph b)
    (SimpleGraph.pathGraph l)) k
  exact le_antisymm (zf_iso_le e) (zf_iso_le e.symm)

/-- **Theorem 1.** The corrected form of the grid conjecture. -/
theorem zeroForcingNumber_gridPower (b l k : ℕ) (hb : 1 ≤ b) (hl : 1 ≤ l) (hk0 : 1 ≤ k)
    (hk : k < max b l) : zeroForcingNumber (gridPower b l k) = k * min b l := by
  rcases le_total b l with h | h
  · rw [zf_grid b l k hb h hk0 (by omega), min_eq_left h, mul_comm]
  · rw [zf_swap, zf_grid l b k hl h hk0 (by omega), min_eq_right h, mul_comm]

/-- **Theorem 2.** The remaining powers up to the diameter `b + l - 2`. -/
theorem zeroForcingNumber_gridPower_large (b l k : ℕ) (hk0 : 1 ≤ k) (hk : max b l ≤ k + 1)
    (hk2 : k + 2 ≤ b + l) : zeroForcingNumber (gridPower b l k) = b * l - (b + l - 1 - k) := by
  rcases le_total b l with h | h
  · exact zf_grid2 b l k h hk0 (by omega) hk2
  · rw [zf_swap, zf_grid2 l b k h hk0 (by omega) (by omega), mul_comm b l, Nat.add_comm b l]

/-- Conjecture 12 as printed (`Z = b k` for `b ≥ 1`, `k ≥ 1`, `l ≥ k + 1`) holds exactly
when `b ≤ l`. -/
theorem printed_iff (b l k : ℕ) (hb : 1 ≤ b) (hk0 : 1 ≤ k) (hk : k + 1 ≤ l) :
    zeroForcingNumber (gridPower b l k) = b * k ↔ b ≤ l := by
  rw [zeroForcingNumber_gridPower b l k hb (by omega) hk0 (by omega), mul_comm b k]
  constructor
  · intro h
    have := Nat.eq_of_mul_eq_mul_left (by omega) h
    omega
  · intro h; rw [min_eq_left h]

/-- The smallest failure of the printed formula, recorded by others in October 2026. -/
theorem printed_example : zeroForcingNumber (gridPower 3 2 1) = 2 :=
  zeroForcingNumber_gridPower 3 2 1 (by omega) (by omega) (by omega) (by omega)

end OAMD.GridPowers
