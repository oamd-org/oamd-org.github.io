import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Combinatorics.SimpleGraph.Metric

set_option linter.unusedSectionVars false

/-!
# The zero forcing number of powers of a graph times a long path

For every finite simple graph `H`, connected or not, every `l ≥ |V(H)|` and `1 ≤ k < l`, the zero forcing number of the `k`-th power
of `H □ P_l` is `k |V(H)|` (`zeroForcingNumber_graphPathPower`). The same number is the largest kernel dimension of a complex
symmetric matrix with the zero pattern of this graph (`maxNullity_graphPathPower`).

The part up to the product `Phi` is taken from the study OAMD-2026-0024 on rectangular grids.
-/

open Polynomial Finset

namespace OAMD.GraphPathPowers

/-! ### Zero forcing -/

/-- Vertices that become black when `B` is the initial black set. -/
inductive Black {V : Type*} (G : SimpleGraph V) (B : Set V) : V → Prop
  | init {v : V} : v ∈ B → Black G B v
  | force {u w : V} : Black G B u → G.Adj u w →
      (∀ x, G.Adj u x → x ≠ w → Black G B x) → Black G B w

/-- `B` is a zero forcing set. -/
def IsZF {V : Type*} (G : SimpleGraph V) (B : Set V) : Prop := ∀ v, Black G B v

/-- The smallest size of a finite zero forcing set. -/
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

/-! ### Functionals given by a sequence -/

/-- The functional with `y ^ i ↦ ν i`. -/
noncomputable def Fs {R : Type*} [CommRing R] (ν : ℕ → R) : R[X] →ₗ[R] R :=
  Polynomial.lsum fun i => ν i • LinearMap.id

theorem Fs_monomial {R : Type*} [CommRing R] (ν : ℕ → R) (i : ℕ) (a : R) :
    Fs ν (monomial i a) = ν i * a := by
  simp [Fs, Polynomial.lsum, Polynomial.sum_monomial_index]

theorem Fs_eq {R : Type*} [CommRing R] (ν : ℕ → R) (f : R[X]) {N : ℕ} (h : f.natDegree < N) :
    Fs ν f = ∑ i ∈ range N, ν i * f.coeff i := by
  conv_lhs => rw [f.as_sum_range' N h]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => Fs_monomial ν i _

theorem Fs_shift {R : Type*} [CommRing R] (ν : ℕ → R) (l : ℕ) (z : R) (h : ∀ i, ν (l + i) = z * ν i)
    (f : R[X]) : Fs ν (X ^ l * f) = z * Fs ν f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq, mul_add]
  | monomial i a =>
    rw [X_pow_mul_monomial, Fs_monomial, Fs_monomial, add_comm i l, h, mul_assoc]

theorem Fs_C_mul {R : Type*} [CommRing R] (ν : ℕ → R) (c : R) (f : R[X]) : Fs ν (C c * f) = c * Fs ν f := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

theorem Fs_map (ν : ℕ → ℂ) (f : ℂ[X]) :
    Fs (fun i => (C (ν i) : ℂ[X])) (f.map C) = C (Fs ν f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, map_add, map_add, hp, hq, C_add]
  | monomial i a => rw [Polynomial.map_monomial, Fs_monomial, Fs_monomial, C_mul]

/-- The sequence with `y ^ (l a + r) ↦ z ^ a * μ r` for `r < l`. -/
noncomputable def per (μ : ℕ → ℂ) (l : ℕ) (z : ℂ) (i : ℕ) : ℂ := z ^ (i / l) * μ (i % l)

theorem per_shift (μ : ℕ → ℂ) {l : ℕ} (hl : 0 < l) (z : ℂ) (i : ℕ) :
    per μ l z (l + i) = z * per μ l z i := by
  unfold per
  rw [Nat.add_div_left _ hl, Nat.add_mod_left, pow_succ']
  ring

theorem per_zero (μ : ℕ → ℂ) {l : ℕ} (hl : 0 < l) : Fs (per μ l 0) = Lin μ l := by
  refine LinearMap.ext fun f => ?_
  rw [Fs_eq _ f (N := l + (f.natDegree + 1)) (by omega), Lin_apply, Finset.sum_range_add,
    Finset.sum_eq_zero (s := range (f.natDegree + 1)), add_zero]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [per, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this, pow_zero, one_mul]
  · intro i _
    rw [per_shift μ hl, zero_mul, zero_mul]

theorem CC.fs (μ : ℕ → ℂ) (l N : ℕ) {f : ℂ → ℂ[X]} (hf : CC f) (hN : ∀ z, (f z).natDegree < N) :
    ContinuousAt (fun z => Fs (per μ l z) (f z)) 0 := by
  have e : (fun z => Fs (per μ l z) (f z)) = fun z => ∑ i ∈ range N, per μ l z i * (f z).coeff i :=
    funext fun z => Fs_eq _ _ (hN z)
  rw [e]
  refine tendsto_finsetSum _ fun i _ => ?_
  refine ContinuousAt.mul ?_ (hf i)
  exact (continuousAt_id.pow _).mul continuousAt_const

theorem gs_deg_mul (L L' : ℂ[X] →ₗ[ℂ] ℂ) (j s t : ℕ) :
    (X ^ j * (gs L s * gs L' t)).natDegree < j + s + t + 1 := by
  refine Nat.lt_succ_of_le ((natDegree_mul_le).trans ?_)
  have h1 : (gs L s * gs L' t).natDegree ≤ s + t := by
    refine natDegree_mul_le.trans ?_
    rw [gs_natDegree, gs_natDegree]
  have h2 : (X ^ j : ℂ[X]).natDegree ≤ j := natDegree_X_pow_le j
  omega

theorem gs_cont' {μ : ℕ → ℂ} {l : ℕ} (hl : 0 < l) (h : Good μ l) :
    ∀ t ≤ l, CC fun z => gs (Fs (per μ l z)) t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht i
    have : (fun z => (gs (Fs (per μ l z)) t).coeff i) = fun z =>
        (X ^ t : ℂ[X]).coeff i - ∑ s ∈ range t,
          Fs (per μ l z) (X ^ t * gs (Fs (per μ l z)) s) /
          Fs (per μ l z) (gs (Fs (per μ l z)) s * gs (Fs (per μ l z)) s) *
          (gs (Fs (per μ l z)) s).coeff i := by
      funext z
      conv_lhs => rw [gs_eq]
      simp only [coeff_sub, finsetSum_coeff, coeff_C_mul]
    rw [this]
    refine continuousAt_const.sub (tendsto_finsetSum _ fun s hs => ?_)
    have hs' := Finset.mem_range.1 hs
    have hc := ih s hs' (by omega)
    refine ContinuousAt.mul (ContinuousAt.div ?_ ?_ ?_) (hc i)
    · refine CC.fs μ l (t + s + 1) ((CC.const _).mul hc) fun z => ?_
      refine Nat.lt_succ_of_le (natDegree_mul_le.trans ?_)
      rw [gs_natDegree]
      exact Nat.add_le_add_right (natDegree_X_pow_le t) _
    · refine CC.fs μ l (s + s + 1) (hc.mul hc) fun z => ?_
      refine Nat.lt_succ_of_le (natDegree_mul_le.trans ?_)
      rw [gs_natDegree]
    · simp only [per_zero μ hl]
      exact h.norm s (by omega)

/-- For all small `z` the functional still has the nonzero values that it has for `z = 0`. -/
theorem good_near {μ : ℕ → ℂ} {l : ℕ} (hl : 0 < l) (h : Good μ l) : ∀ᶠ z in nhds (0 : ℂ),
    ∀ t ∈ range l, ∀ s ∈ range l, ∀ j ∈ range l, t ≤ s + j → s ≤ t + j →
      Fs (per μ l z) (X ^ j * (gs (Fs (per μ l z)) t * gs (Fs (per μ l z)) s)) ≠ 0 := by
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
  · have := (CC.fs μ l (j + t + s + 1) ((CC.const (X ^ j)).mul
      ((gs_cont' hl h t (by omega)).mul (gs_cont' hl h s (by omega))))
      fun z => gs_deg_mul _ _ j t s).eventually_ne (y := 0) (by
        simp only [per_zero μ hl]
        exact h.2 t h1 s h2 j h3 hc.1 hc.2)
    exact this.mono fun z hz _ _ => hz
  · exact Filter.Eventually.of_forall fun z a b => absurd ⟨a, b⟩ hc

/-! ### A matrix with a given zero pattern whose `l`-th power is the identity -/

section root
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The map to which the inverse function theorem is applied. -/
noncomputable def Fmap (A : Matrix V V ℂ) (θ : V → ℂ) (p : (V → ℂ) × ℂ) : (V → ℂ) × ℂ :=
  (fun i => (Matrix.scalar V (θ i) - (Matrix.diagonal p.1 + p.2 • A)).det, p.2)

theorem Fmap_contDiff (A : Matrix V V ℂ) (θ : V → ℂ) : ContDiff ℂ 1 (Fmap A θ) := by
  unfold Fmap
  refine ContDiff.prodMk (contDiff_pi.2 fun i => ?_) contDiff_snd
  simp only [Matrix.det_apply]
  refine ContDiff.sum fun σ _ => ContDiff.const_smul _ (contDiff_prod fun j _ => ?_)
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine contDiff_const.sub (ContDiff.add ?_ (contDiff_snd.mul contDiff_const))
  by_cases hj : σ j = j
  · simp only [hj, Matrix.diagonal_apply_eq]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : V => ℂ) j).contDiff.comp contDiff_fst
  · simp only [Matrix.diagonal_apply_ne _ hj]
    exact contDiff_const

theorem Fmap_diag (A : Matrix V V ℂ) (θ p : V → ℂ) (i : V) :
    (Fmap A θ (p, 0)).1 i = ∏ m, (θ i - p m) := by
  simp only [Fmap, zero_smul, add_zero]
  rw [Matrix.scalar_apply, Matrix.diagonal_sub, Matrix.det_diagonal]

theorem Fmap_injective (A : Matrix V V ℂ) {θ : V → ℂ} (hθ : Function.Injective θ) :
    Function.Injective (fderiv ℂ (Fmap A θ) (θ, 0)) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨d, e⟩ h
  have hF : HasFDerivAt (Fmap A θ) (fderiv ℂ (Fmap A θ) (θ, 0)) ((θ, 0) + (0 : ℂ) • (d, e)) := by
    rw [zero_smul, add_zero]
    exact ((Fmap_contDiff A θ).differentiable one_ne_zero _).hasFDerivAt
  have hγ : HasDerivAt (fun s : ℂ => ((θ, 0) + s • (d, e) : (V → ℂ) × ℂ)) (d, e) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const ((d, e) : (V → ℂ) × ℂ)).const_add (θ, 0)
  have hG := hF.comp_hasDerivAt (0 : ℂ) hγ
  rw [h] at hG
  have he : e = 0 := by
    have h1 := (ContinuousLinearMap.snd ℂ (V → ℂ) ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℂ) hG
    rw [map_zero] at h1
    have h2 : HasDerivAt (fun s : ℂ => s * e) e 0 := by simpa using (hasDerivAt_id (0 : ℂ)).mul_const e
    refine h2.unique (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_))
    simp [Fmap]
  subst he
  congr 1
  funext i
  have h1 := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : V => ℂ) i).comp
    (ContinuousLinearMap.fst ℂ (V → ℂ) ℂ)).hasFDerivAt.comp_hasDerivAt (0 : ℂ) hG
  rw [map_zero] at h1
  have h2 : HasDerivAt (fun s : ℂ => s * (-d i * ∏ m ∈ univ.erase i, (θ i - θ m - s * d m)))
      (-d i * ∏ m ∈ univ.erase i, (θ i - θ m)) 0 := by
    have hd : DifferentiableAt ℂ (fun s : ℂ => -d i * ∏ m ∈ univ.erase i, (θ i - θ m - s * d m)) 0 := by
      fun_prop
    have h : HasDerivAt (fun s : ℂ => s * (-d i * ∏ m ∈ univ.erase i, (θ i - θ m - s * d m))) _ 0 :=
      (hasDerivAt_id (0 : ℂ)).mul hd.hasDerivAt
    refine h.congr_deriv ?_
    simp
  have h3 : (-d i * ∏ m ∈ univ.erase i, (θ i - θ m)) = 0 := by
    refine h2.unique (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_))
    have : ((θ, 0) + s • (d, 0) : (V → ℂ) × ℂ) = (θ + s • d, 0) := by simp
    show _ = (Fmap A θ ((θ, 0) + s • (d, 0))).1 i
    rw [this, Fmap_diag, ← Finset.mul_prod_erase univ _ (Finset.mem_univ i)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_add_eq_sub_sub, sub_self, zero_sub]
    ring
  refine neg_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right ?_)
  refine Finset.prod_ne_zero_iff.2 fun m hm => sub_ne_zero.2 fun hh => ?_
  exact (Finset.ne_of_mem_erase hm) (hθ hh).symm

/-- For `l ≥ |V|` a small multiple of any matrix can be completed on the diagonal to an `l`-th root of the identity. -/
theorem exists_root (A : Matrix V V ℂ) {l : ℕ} (hl : 0 < l) (hV : Fintype.card V ≤ l) :
    ∃ ε : ℂ, ε ≠ 0 ∧ ∃ D : V → ℂ, (Matrix.diagonal D + ε • A) ^ l = 1 := by
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω l := ⟨_, Complex.isPrimitiveRoot_exp l (by omega)⟩
  let θ : V → ℂ := fun v => ω ^ (Fintype.equivFin V v : ℕ)
  have hθ : Function.Injective θ := by
    intro v w h
    have := hω.pow_inj (lt_of_lt_of_le (Fintype.equivFin V v).2 hV)
      (lt_of_lt_of_le (Fintype.equivFin V w).2 hV) h
    exact (Fintype.equivFin V).injective (Fin.ext this)
  have hθl : ∀ v, θ v ^ l = 1 := fun v => by
    show (ω ^ _) ^ l = 1
    rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  have hs : HasStrictFDerivAt (Fmap A θ) (fderiv ℂ (Fmap A θ) (θ, 0)) (θ, 0) :=
    (Fmap_contDiff A θ).contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero
  have hsurj : Function.Surjective (fderiv ℂ (Fmap A θ) (θ, 0)) :=
    (LinearMap.injective_iff_surjective (f := (fderiv ℂ (Fmap A θ) (θ, 0)).toLinearMap)).1
      (Fmap_injective A hθ)
  have hmap := hs.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 hsurj)
  have h0 : Fmap A θ (θ, 0) = (0, 0) := by
    refine Prod.ext (funext fun i => ?_) rfl
    rw [Fmap_diag]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  rw [h0] at hmap
  have hr : Set.range (Fmap A θ) ∈ nhds ((0, 0) : (V → ℂ) × ℂ) := by
    rw [← hmap]; exact Filter.range_mem_map
  have ht : Filter.Tendsto (fun ε : ℂ => ((0, ε) : (V → ℂ) × ℂ)) (nhds 0) (nhds (0, 0)) :=
    (Continuous.prodMk_right (0 : V → ℂ)).tendsto 0
  obtain ⟨ε, hε, hne⟩ := (((ht.eventually hr).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := {(0 : ℂ)}ᶜ))).exists
  obtain ⟨⟨D, e⟩, hD⟩ := hε
  have h1 : e = ε := congrArg Prod.snd hD
  subst h1
  refine ⟨e, hne, D, ?_⟩
  set B := Matrix.diagonal D + e • A with hB
  have hev : ∀ v, B.charpoly.eval (θ v) = 0 := fun v => by
    rw [Matrix.eval_charpoly]
    exact congrFun (congrArg Prod.fst hD) v
  have hm := B.charpoly_monic
  have hz : (X ^ l - 1 : ℂ[X]) %ₘ B.charpoly = 0 := by
    rcases isEmpty_or_nonempty V with hE | hE
    · have h1 : B.charpoly = 1 := by
        rw [← hm.natDegree_eq_zero, B.charpoly_natDegree_eq_dim, Fintype.card_eq_zero]
      rw [h1, modByMonic_one]
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hθ (fun v => ?_) ?_
    · have := congrArg (eval (θ v)) (modByMonic_add_div (X ^ l - 1 : ℂ[X]) B.charpoly)
      rw [eval_add, eval_mul, hev, zero_mul, add_zero] at this
      rw [this]; simp [hθl]
    · rw [← B.charpoly_natDegree_eq_dim]
      refine natDegree_modByMonic_lt _ hm fun h1 => ?_
      have := congrArg natDegree h1
      rw [B.charpoly_natDegree_eq_dim, natDegree_one] at this
      exact Fintype.card_ne_zero this
  have := aeval_modByMonic_eq_self_of_root (p := (X ^ l - 1 : ℂ[X])) B.aeval_self_charpoly
  rw [hz, map_zero] at this
  have h2 : B ^ l - 1 = 0 := by simpa using this.symm
  exact sub_eq_zero.1 h2

/-! ### Powers of this matrix and walks -/

variable (H : SimpleGraph V)

/-- The adjacency matrix. -/
noncomputable def adj (R : Type*) [Zero R] [One R] : Matrix V V R := by
  classical exact fun u w => if H.Adj u w then 1 else 0

theorem adj_one {R : Type*} [Zero R] [One R] {u w : V} (h : H.Adj u w) : adj H R u w = 1 := by
  simp [adj, h]

theorem adj_none {R : Type*} [Zero R] [One R] {u w : V} (h : ¬ H.Adj u w) : adj H R u w = 0 := by
  simp [adj, h]

theorem adj_cast (i : ℕ) (u w : V) : (adj H ℂ ^ i) u w = (((adj H ℕ ^ i) u w : ℕ) : ℂ) := by
  have h : adj H ℂ = (Nat.castRingHom ℂ).mapMatrix (adj H ℕ) := by
    ext a b
    by_cases hab : H.Adj a b
    · simp [adj_one H hab]
    · simp [adj_none H hab]
  rw [h, ← map_pow]
  simp

theorem adj_pos {u w : V} (p : H.Walk u w) : 0 < (adj H ℕ ^ p.length) u w := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    rw [SimpleGraph.Walk.length_cons, pow_succ', Matrix.mul_apply]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun j => adj H ℕ u j * (adj H ℕ ^ p.length) j w)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    simpa [adj_one H h] using ih

theorem pow_zero_of (D : V → ℂ) (ε : ℂ) : ∀ (i : ℕ) (u w : V), (∀ p : H.Walk u w, i < p.length) →
    ((Matrix.diagonal D + ε • adj H ℂ) ^ i) u w = 0 := by
  intro i
  induction i with
  | zero =>
    intro u w h
    have : u ≠ w := by rintro rfl; exact absurd (h .nil) (by simp)
    simp [this]
  | succ i ih =>
    intro u w h
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hv : u = v
    · subst hv
      rw [ih u w fun p => (Nat.lt_succ_self i).trans (h p), mul_zero]
    · by_cases ha : H.Adj u v
      · rw [ih v w fun p => by simpa using h (.cons ha p), mul_zero]
      · simp [Matrix.diagonal_apply_ne _ hv, adj_none H ha]

theorem pow_eq_of (D : V → ℂ) (ε : ℂ) : ∀ (i : ℕ) (u w : V), (∀ p : H.Walk u w, i ≤ p.length) →
    ((Matrix.diagonal D + ε • adj H ℂ) ^ i) u w = ε ^ i * (adj H ℂ ^ i) u w := by
  intro i
  induction i with
  | zero => intro u w _; simp
  | succ i ih =>
    intro u w h
    rw [pow_succ', pow_succ' (adj H ℂ), Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : u = v
    · subst hv
      rw [pow_zero_of H D ε i u w fun p => h p, adj_none H (H.irrefl)]
      ring
    · by_cases ha : H.Adj u v
      · rw [ih v w fun p => by simpa using h (.cons ha p), Matrix.add_apply, Matrix.smul_apply,
          Matrix.diagonal_apply_ne _ hv, adj_one H ha, smul_eq_mul]
        ring
      · rw [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hv, adj_none H ha]
        simp

theorem pow_ne_zero_of (D : V → ℂ) {ε : ℂ} (hε : ε ≠ 0) {u w : V} (p : H.Walk u w)
    (h : ∀ q : H.Walk u w, p.length ≤ q.length) :
    ((Matrix.diagonal D + ε • adj H ℂ) ^ p.length) u w ≠ 0 := by
  rw [pow_eq_of H D ε p.length u w h, adj_cast]
  exact mul_ne_zero (pow_ne_zero _ hε) (Nat.cast_ne_zero.2 (adj_pos H p).ne')


/-! ### Walks in `H □ P_l` -/

/-- distance in the path -/
def td {l : ℕ} (t t' : Fin l) : ℕ := ((t : ℕ) - t') + ((t' : ℕ) - t)

theorem path_len {l : ℕ} {t t' : Fin l} (r : (SimpleGraph.pathGraph l).Walk t t') : td t t' ≤ r.length := by
  induction r with
  | nil => simp [td]
  | cons h p ih =>
    rw [SimpleGraph.pathGraph_adj] at h
    rw [SimpleGraph.Walk.length_cons]
    unfold td at *
    omega

theorem path_walk {l : ℕ} : ∀ (n : ℕ) (t t' : Fin l), td t t' = n →
    ∃ r : (SimpleGraph.pathGraph l).Walk t t', r.length = n := by
  intro n
  induction n with
  | zero =>
    intro t t' h
    obtain rfl : t = t' := Fin.ext (by unfold td at h; omega)
    exact ⟨.nil, rfl⟩
  | succ n ih =>
    intro t t' h
    have h1 := t.2
    have h2 := t'.2
    unfold td at h
    rcases Nat.lt_or_ge (t : ℕ) t' with h3 | h3
    · obtain ⟨r, hr⟩ := ih ⟨t + 1, by omega⟩ t' (by unfold td; dsimp only; omega)
      exact ⟨.cons (SimpleGraph.pathGraph_adj.2 (Or.inl rfl)) r, by rw [SimpleGraph.Walk.length_cons, hr]⟩
    · obtain ⟨r, hr⟩ := ih ⟨t - 1, by omega⟩ t' (by unfold td; dsimp only; omega)
      exact ⟨.cons (SimpleGraph.pathGraph_adj.2 (Or.inr (by dsimp only; omega))) r,
        by rw [SimpleGraph.Walk.length_cons, hr]⟩

theorem walk_box {V : Type*} (H : SimpleGraph V) {l k : ℕ} (x y : V × Fin l) :
    (∃ p : (H □ SimpleGraph.pathGraph l).Walk x y, p.length ≤ k) ↔
      ∃ q : H.Walk x.1 y.1, q.length + td x.2 y.2 ≤ k := by
  classical
  obtain ⟨u, t⟩ := x
  obtain ⟨w, t'⟩ := y
  constructor
  · rintro ⟨p, hp⟩
    rw [SimpleGraph.Walk.length_boxProd] at hp
    exact ⟨p.ofBoxProdLeft, (Nat.add_le_add_left (path_len _) _).trans hp⟩
  · rintro ⟨q, hq⟩
    obtain ⟨r, hr⟩ := path_walk _ t t' rfl
    refine ⟨(q.boxProdLeft (SimpleGraph.pathGraph l) t).append (r.boxProdRight H w), ?_⟩
    rw [SimpleGraph.Walk.length_append,
      show (q.boxProdLeft (SimpleGraph.pathGraph l) t).length = q.length from SimpleGraph.Walk.length_map _ _,
      show (r.boxProdRight H w).length = r.length from SimpleGraph.Walk.length_map _ _, hr]
    exact hq

/-! ### The matrix -/

theorem orth_zero (L : ℂ[X] →ₗ[ℂ] ℂ) {n : ℕ} (h : ∀ s < n, L (gs L s * gs L s) ≠ 0) {t s j : ℕ}
    (ht : t < n) (hs : s < n) (hj : j < (t - s) + (s - t)) : L (X ^ j * (gs L t * gs L s)) = 0 := by
  have key : ∀ a b, b < n → j + a < b → L (X ^ j * (gs L a * gs L b)) = 0 := by
    intro a b hb hab
    rw [← mul_assoc]
    refine gs_orth_low _ n h hb.le b le_rfl _ ?_
    rw [degree_mul, degree_X_pow, degree_eq_natDegree (gs_monic _ a).ne_zero, gs_natDegree]
    exact_mod_cast hab
  rcases Nat.lt_or_ge t s with h1 | h1
  · exact key t s hs (by omega)
  · rw [mul_comm (gs L t)]
    exact key s t ht (by omega)

/-- the functional used for the parameter `c` -/
noncomputable def Lc (μ : ℕ → ℂ) (l : ℕ) (c : ℂ) : ℂ[X] →ₗ[ℂ] ℂ := Fs (per μ l (c ^ l))

/-- the entry of the matrix at `(u, t), (w, t')` -/
noncomputable def ent (μ : ℕ → ℂ) (l k : ℕ) (ω : ℂ) (B : Matrix V V ℂ) (c : ℂ) (u w : V) (t t' : ℕ) : ℂ :=
  ∑ i ∈ antidiagonal k, qb ω k i.1 * c ^ i.1 * ((B ^ i.1) u w *
    Lc μ l c (X ^ i.2 * (gs (Lc μ l c) t * gs (Lc μ l c) t')))

theorem Lc_tendsto {l : ℕ} (hl : 0 < l) : Filter.Tendsto (fun c : ℂ => c ^ l) (nhds 0) (nhds 0) := by
  have : ContinuousAt (fun c : ℂ => c ^ l) 0 := (continuous_pow l).continuousAt
  simpa [ContinuousAt, hl.ne'] using this

theorem Lc_good {μ : ℕ → ℂ} {l : ℕ} (hl : 0 < l) (h : Good μ l) : ∀ᶠ c in nhds (0 : ℂ),
    ∀ t ∈ range l, ∀ s ∈ range l, ∀ j ∈ range l, t ≤ s + j → s ≤ t + j →
      Lc μ l c (X ^ j * (gs (Lc μ l c) t * gs (Lc μ l c) s)) ≠ 0 :=
  (Lc_tendsto hl).eventually (good_near hl h)

theorem Lc_cont {μ : ℕ → ℂ} {l : ℕ} (hl : 0 < l) (h : Good μ l) {t s : ℕ} (ht : t < l) (hs : s < l) (j : ℕ) :
    ContinuousAt (fun c => Lc μ l c (X ^ j * (gs (Lc μ l c) t * gs (Lc μ l c) s))) 0 := by
  have h1 := CC.fs μ l (j + t + s + 1) ((CC.const (X ^ j)).mul
      ((gs_cont' hl h t ht.le).mul (gs_cont' hl h s hs.le))) fun z => gs_deg_mul _ _ j t s
  have h2 : ContinuousAt (fun c : ℂ => c ^ l) 0 := (continuous_pow l).continuousAt
  have e : (0 : ℂ) ^ l = 0 := zero_pow hl.ne'
  rw [← e] at h1
  show ContinuousAt ((fun z => Fs (per μ l z) (X ^ j * (gs (Fs (per μ l z)) t * gs (Fs (per μ l z)) s))) ∘
    fun c : ℂ => c ^ l) 0
  exact ContinuousAt.comp h1 h2

theorem ent_far {μ : ℕ → ℂ} {l k : ℕ} {ω c ε : ℂ} (D : V → ℂ) {u w : V} {t t' : Fin l}
    (hn : ∀ s < l, Lc μ l c (gs (Lc μ l c) s * gs (Lc μ l c) s) ≠ 0)
    (h : ∀ q : H.Walk u w, k < q.length + td t t') :
    ent μ l k ω (Matrix.diagonal D + ε • adj H ℂ) c u w t t' = 0 := by
  refine Finset.sum_eq_zero fun i hi => ?_
  have hs := Finset.mem_antidiagonal.1 hi
  by_cases hq : ∀ q : H.Walk u w, i.1 < q.length
  · rw [pow_zero_of H D ε i.1 u w hq, zero_mul, mul_zero]
  · push Not at hq
    obtain ⟨q, hq⟩ := hq
    have := h q
    rw [orth_zero (Lc μ l c) hn t.2 t'.2 (by unfold td at this; omega), mul_zero, mul_zero]

theorem ent_near {μ : ℕ → ℂ} {l k : ℕ} (hl : 0 < l) (hg : Good μ l) (hk : k < l) {ω ε : ℂ}
    (hω : IsPrimitiveRoot ω l) (hε : ε ≠ 0) (D : V → ℂ) {u w : V} {t t' : Fin l}
    (h : ∃ q : H.Walk u w, q.length + td t t' ≤ k) :
    ∀ᶠ c in nhds (0 : ℂ), c ≠ 0 → ent μ l k ω (Matrix.diagonal D + ε • adj H ℂ) c u w t t' ≠ 0 := by
  classical
  set B := Matrix.diagonal D + ε • adj H ℂ with hB
  obtain ⟨p, hp⟩ : ∃ p : H.Walk u w, ∀ q : H.Walk u w, p.length ≤ q.length := by
    have hex : ∃ n, ∃ q : H.Walk u w, q.length = n := ⟨_, h.choose, rfl⟩
    obtain ⟨p, hp⟩ := Nat.find_spec hex
    exact ⟨p, fun q => hp.trans_le (Nat.find_min' hex ⟨q, rfl⟩)⟩
  have hpk : p.length + td t t' ≤ k := by
    obtain ⟨q, hq⟩ := h
    have := hp q
    omega
  let g : ℂ → ℂ := fun c => ∑ i ∈ antidiagonal k, if p.length ≤ i.1 then
    qb ω k i.1 * c ^ (i.1 - p.length) * ((B ^ i.1) u w *
      Lc μ l c (X ^ i.2 * (gs (Lc μ l c) t * gs (Lc μ l c) t'))) else 0
  have hge : ∀ c, ent μ l k ω B c u w t t' = c ^ p.length * g c := by
    intro c
    rw [ent, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rw [show c ^ i.1 = c ^ p.length * c ^ (i.1 - p.length) by rw [← pow_add]; congr 1; omega]
      ring
    · rw [hB, pow_zero_of H D ε i.1 u w fun q => lt_of_lt_of_le (not_le.1 hi) (hp q)]
      ring
  have hgc : ContinuousAt g 0 := by
    refine tendsto_finsetSum _ fun i _ => ?_
    split_ifs with hi
    · exact (continuousAt_const.mul (continuousAt_id.pow _)).mul
        (continuousAt_const.mul (Lc_cont hl hg t.2 t'.2 i.2))
    · exact tendsto_const_nhds
  have hg0 : g 0 ≠ 0 := by
    show ∑ i ∈ antidiagonal k, _ ≠ (0 : ℂ)
    rw [Finset.sum_eq_single (p.length, k - p.length)]
    · dsimp only
      rw [ite_eq_left le_rfl, Nat.sub_self, pow_zero, mul_one]
      refine mul_ne_zero (qb_ne_zero hω hk (by omega)) (mul_ne_zero (pow_ne_zero_of H D hε p hp) ?_)
      have h0 := (Lc_good hl hg).self_of_nhds t (by simp) t' (by simp) (k - p.length) (by simp; omega)
      exact h0 (by unfold td at hpk; omega) (by unfold td at hpk; omega)
    · intro i hi hne
      have hs := Finset.mem_antidiagonal.1 hi
      by_cases h1 : p.length ≤ i.1
      · have : i.1 - p.length ≠ 0 := fun h2 => hne (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
        rw [ite_eq_left h1, zero_pow this]; ring
      · rw [ite_eq_right h1]
    · intro hh
      exact absurd (Finset.mem_antidiagonal.2 (by dsimp only; omega)) hh
  refine (hgc.eventually_ne hg0).mono fun c hc hc0 => ?_
  rw [hge]
  exact mul_ne_zero (pow_ne_zero _ hc0) hc

end root

/-! ### The factorisation -/

section fac
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `y ^ i ↦ ν i`, extended to polynomials in `y` whose coefficients are polynomials in `x` -/
noncomputable def Ly (ν : ℕ → ℂ) : ℂ[X][X] →ₗ[ℂ[X]] ℂ[X] := Fs fun i => C (ν i)

/-- apply the functional in `y`, then put the matrix `B` for `x` -/
noncomputable def Ev (ν : ℕ → ℂ) (B : Matrix V V ℂ) (G : ℂ[X][X]) : Matrix V V ℂ := aeval B (Ly ν G)

theorem Ev_add (ν : ℕ → ℂ) (B : Matrix V V ℂ) (G G' : ℂ[X][X]) : Ev ν B (G + G') = Ev ν B G + Ev ν B G' := by
  simp only [Ev, map_add]

theorem Ev_sum (ν : ℕ → ℂ) (B : Matrix V V ℂ) {ι : Type*} (s : Finset ι) (G : ι → ℂ[X][X]) :
    Ev ν B (∑ i ∈ s, G i) = ∑ i ∈ s, Ev ν B (G i) := by
  simp only [Ev, map_sum]

theorem Ev_C_mul (ν : ℕ → ℂ) (B : Matrix V V ℂ) (p : ℂ[X]) (G : ℂ[X][X]) :
    Ev ν B (C p * G) = Ev ν B G * aeval B p := by
  rw [Ev, Ly, Fs_C_mul, mul_comm, map_mul]; rfl

theorem Ev_map (ν : ℕ → ℂ) (B : Matrix V V ℂ) (f : ℂ[X]) : Ev ν B (f.map C) = Fs ν f • (1 : Matrix V V ℂ) := by
  rw [Ev, Ly, Fs_map, aeval_C, Algebra.algebraMap_eq_smul_one]

theorem Ev_kill {ν : ℕ → ℂ} {l : ℕ} {z : ℂ} (hν : ∀ i, ν (l + i) = z * ν i) {B : Matrix V V ℂ} (hB : B ^ l = 1)
    (G : ℂ[X][X]) : Ev ν B ((X ^ l - C (C z * X ^ l)) * G) = 0 := by
  have h1 : Ly ν (X ^ l * G) = C z * Ly ν G :=
    Fs_shift _ l (C z) (fun i => by rw [hν, C_mul]) G
  have h2 : Ly ν (C (C z * X ^ l) * G) = C z * X ^ l * Ly ν G := Fs_C_mul _ _ _
  rw [Ev, sub_mul, map_sub, h1, h2, ← sub_mul, map_mul, map_sub, map_mul, map_pow, aeval_X, hB, mul_one,
    sub_self, zero_mul]

theorem Phi_full {ω : ℂ} {l : ℕ} (hl : 0 < l) (hω : IsPrimitiveRoot ω l) (c : ℂ) :
    Phi ω c l = X ^ l - C (C (c ^ l) * X ^ l) := by
  have h : ∀ c : ℂ, Phi ω c l = X ^ l + C (C (qb ω l l * c ^ l) * X ^ l) := by
    intro c
    have hne : ((0, l) : ℕ × ℕ) ≠ (l, 0) := fun h => by
      have := congrArg Prod.snd h; dsimp only at this; omega
    rw [Phi_eq, ← Finset.sum_subset (s₁ := {(0, l), (l, 0)}), Finset.sum_pair hne]
    · simp [qb_zero_right]
    · intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · simp
      · rw [Finset.mem_singleton.1 hp]; simp
    · intro p hp hn
      have hs := Finset.mem_antidiagonal.1 hp
      have h0 : 0 < p.1 := Nat.pos_of_ne_zero fun h0 => hn (by
        have : p = (0, l) := Prod.ext h0 (by dsimp only; omega)
        simp [this])
      have h1 : p.1 < l := lt_of_le_of_ne (by omega) fun h1 => hn (by
        have : p = (l, 0) := Prod.ext h1 (by dsimp only; omega)
        simp [this])
      rw [qb_mid hω h0 h1]; simp
  have hq : qb ω l l = -1 := by
    have h1 := congrArg (eval (X : ℂ[X])) (h 1)
    have h2 : eval (X : ℂ[X]) (Phi ω 1 l) = 0 := by
      rw [Phi, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_range.2 hl) (by simp)
    rw [h2] at h1
    have h3 := congrArg (fun f : ℂ[X] => f.coeff l) h1
    simp at h3
    linear_combination -h3
  rw [h c, hq]
  simp [sub_eq_add_neg]

theorem Ev_entry (μ : ℕ → ℂ) (l k : ℕ) (ω c : ℂ) (B : Matrix V V ℂ) (u w : V) (t t' : ℕ) :
    Ev (per μ l (c ^ l)) B ((gs (Lc μ l c) t).map C * Phi ω c k * (gs (Lc μ l c) t').map C) u w =
      ent μ l k ω B c u w t t' := by
  have e : (gs (Lc μ l c) t).map C * Phi ω c k * (gs (Lc μ l c) t').map C =
      ∑ i ∈ antidiagonal k, C (C (qb ω k i.1 * c ^ i.1) * X ^ i.1) *
        (X ^ i.2 * (gs (Lc μ l c) t * gs (Lc μ l c) t')).map C := by
    rw [Phi_eq, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, map_X]
    ring
  rw [e, Ev_sum, Matrix.sum_apply, ent]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (aeval B (C (qb ω k i.1 * c ^ i.1) * X ^ i.1) : Matrix V V ℂ) = (qb ω k i.1 * c ^ i.1) • B ^ i.1 := by
    rw [← smul_eq_C_mul, map_smul, map_pow, aeval_X]
  rw [Ev_C_mul, Ev_map, h1, smul_mul_assoc, one_mul, smul_smul, Matrix.smul_apply, smul_eq_mul]
  show Lc μ l c _ * _ * _ = _
  ring

theorem Ev_expand (ν : ℕ → ℂ) (B : Matrix V V ℂ) (G ρ : ℂ[X][X]) {m : ℕ} (h : ρ.natDegree < m) :
    Ev ν B (G * ρ) = ∑ j ∈ range m, Ev ν B (G * X ^ j) * aeval B (ρ.coeff j) := by
  conv_lhs => rw [ρ.as_sum_range' m h]
  rw [Finset.mul_sum, Ev_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Ev_C_mul, ← C_mul_X_pow_eq_monomial, mul_left_comm]

theorem Ev_mod {ν : ℕ → ℂ} {l : ℕ} {z : ℂ} (hν : ∀ i, ν (l + i) = z * ν i) {B : Matrix V V ℂ} (hB : B ^ l = 1)
    {F F' : ℂ[X][X]} (hF : F * F' = X ^ l - C (C z * X ^ l)) (G p : ℂ[X][X]) :
    Ev ν B (G * F * p) = Ev ν B (G * F * (p %ₘ F')) := by
  have h := modByMonic_add_div p F'
  generalize p %ₘ F' = r at *
  generalize p /ₘ F' = d at *
  have e : G * F * p = G * F * r + (F * F') * (G * d) := by rw [← h]; ring
  rw [e, Ev_add, hF, Ev_kill hν hB, add_zero]

theorem sum_mul_mat {m : ℕ} (P Q : ℕ → Matrix V V ℂ) (u w : V) :
    ∑ a : V × Fin m, P a.2 u a.1 * Q a.2 a.1 w = (∑ j ∈ range m, P j * Q j) u w := by
  rw [Matrix.sum_apply, Finset.sum_range, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply]

theorem fac_aux {ν : ℕ → ℂ} {l m : ℕ} {z : ℂ} (hν : ∀ i, ν (l + i) = z * ν i) {B : Matrix V V ℂ} (hB : B ^ l = 1)
    {F F' : ℂ[X][X]} (hF : F * F' = X ^ l - C (C z * X ^ l)) (hm : F'.Monic) (hd : F'.natDegree = m) (h0 : 0 < m)
    (G p : ℂ[X][X]) (u w : V) :
    ∑ a : V × Fin m, (fun j : ℕ => Ev ν B (G * F * X ^ j)) a.2 u a.1 *
      (fun j : ℕ => (aeval B ((p %ₘ F').coeff j) : Matrix V V ℂ)) a.2 a.1 w = Ev ν B (G * F * p) u w := by
  have hr : (p %ₘ F').natDegree < m := by
    rw [← hd]
    refine natDegree_modByMonic_lt _ hm fun h1 => ?_
    rw [h1, natDegree_one] at hd
    omega
  refine (sum_mul_mat (fun j => Ev ν B (G * F * X ^ j)) (fun j => aeval B ((p %ₘ F').coeff j)) u w).trans ?_
  rw [Ev_mod hν hB hF, Ev_expand ν B _ _ hr]

theorem fac {μ : ℕ → ℂ} {l k : ℕ} (hl : 0 < l) (hk : k < l) {ω : ℂ} (hω : IsPrimitiveRoot ω l) (c : ℂ)
    {B : Matrix V V ℂ} (hB : B ^ l = 1) :
    ∃ (U : V × Fin l → V × Fin (l - k) → ℂ) (W : V × Fin (l - k) → V × Fin l → ℂ),
      ∀ x y, ∑ a, U x a * W a y = ent μ l k ω B c x.1 y.1 x.2 y.2 := by
  obtain ⟨F', hm, hd, hF⟩ : ∃ F' : ℂ[X][X], F'.Monic ∧ F'.natDegree = l - k ∧
      Phi ω c k * F' = X ^ l - C (C (c ^ l) * X ^ l) := by
    refine ⟨∏ s ∈ Finset.Ico k l, (X - C (C (ω ^ s * c) * X)),
      monic_prod_of_monic _ _ fun s _ => monic_X_sub_C _, ?_, ?_⟩
    · rw [natDegree_prod_of_monic _ _ fun s _ => monic_X_sub_C _,
        Finset.sum_congr rfl fun s _ => natDegree_X_sub_C _]
      simp
    · rw [← Phi_full hl hω]
      exact Finset.prod_range_mul_prod_Ico _ hk.le
  refine ⟨fun x a => Ev (per μ l (c ^ l)) B ((gs (Lc μ l c) x.2).map C * Phi ω c k * X ^ (a.2 : ℕ)) x.1 a.1,
    fun a y => aeval B (((gs (Lc μ l c) y.2).map C %ₘ F').coeff a.2) a.1 y.1, fun x y => ?_⟩
  rw [← Ev_entry]
  exact fac_aux (per_shift μ hl (c ^ l)) hB hF hm hd (by omega) _ _ x.1 y.1

theorem ent_symm (H : SimpleGraph V) (μ : ℕ → ℂ) (l k : ℕ) (ω c ε : ℂ) (D : V → ℂ) (u w : V) (t t' : ℕ) :
    ent μ l k ω (Matrix.diagonal D + ε • adj H ℂ) c u w t t' =
      ent μ l k ω (Matrix.diagonal D + ε • adj H ℂ) c w u t' t := by
  have h : (Matrix.diagonal D + ε • adj H ℂ).transpose = Matrix.diagonal D + ε • adj H ℂ := by
    ext a b
    rw [Matrix.transpose_apply, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply]
    congr 1
    · by_cases hab : a = b
      · rw [hab]
      · rw [Matrix.diagonal_apply_ne _ hab, Matrix.diagonal_apply_ne _ (Ne.symm hab)]
    · by_cases hab : H.Adj a b
      · rw [adj_one H hab, adj_one H hab.symm]
      · rw [adj_none H hab, adj_none H fun h => hab h.symm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 := congrFun (congrFun (Matrix.transpose_pow (Matrix.diagonal D + ε • adj H ℂ) i.1) w) u
  rw [h, Matrix.transpose_apply] at h2
  rw [h2, mul_comm (gs (Lc μ l c) t)]

/-- A symmetric matrix with the zero pattern of the `k`-th power that factors through dimension `|V| (l - k)`. -/
theorem core (H : SimpleGraph V) {l k : ℕ} (hV : Fintype.card V ≤ l) (hk : k < l) :
    ∃ (U : V × Fin l → V × Fin (l - k) → ℂ) (W : V × Fin (l - k) → V × Fin l → ℂ),
      (∀ x y, ∑ a, U x a * W a y ≠ 0 ↔ ∃ q : H.Walk x.1 y.1, q.length + td x.2 y.2 ≤ k) ∧
      ∀ x y, ∑ a, U x a * W a y = ∑ a, U y a * W a x := by
  have hl : 0 < l := by omega
  obtain ⟨μ, hμ⟩ := exists_good l
  have hg := hμ l le_rfl
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω l := ⟨_, Complex.isPrimitiveRoot_exp l (by omega)⟩
  obtain ⟨ε, hε, D, hB⟩ := exists_root (adj H ℂ) hl hV
  have h1 : ∀ᶠ c in nhds (0 : ℂ), ∀ x y : V × Fin l, (∃ q : H.Walk x.1 y.1, q.length + td x.2 y.2 ≤ k) →
      c ≠ 0 → ent μ l k ω (Matrix.diagonal D + ε • adj H ℂ) c x.1 y.1 x.2 y.2 ≠ 0 := by
    rw [Filter.eventually_all]
    intro x
    rw [Filter.eventually_all]
    intro y
    by_cases h : ∃ q : H.Walk x.1 y.1, q.length + td x.2 y.2 ≤ k
    · exact (ent_near H hl hg hk hω hε D h).mono fun c hc _ => hc
    · exact Filter.Eventually.of_forall fun c h' => absurd h' h
  obtain ⟨c, ⟨h2, h3⟩, h4⟩ := (((h1.and (Lc_good hl hg)).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := {(0 : ℂ)}ᶜ))).exists
  have hn : ∀ s < l, Lc μ l c (gs (Lc μ l c) s * gs (Lc μ l c) s) ≠ 0 := fun s hs => by
    simpa using h3 s (by simpa) s (by simpa) 0 (by simpa) (by omega) (by omega)
  obtain ⟨U, W, hUW⟩ := fac (μ := μ) hl hk hω c hB
  refine ⟨U, W, fun x y => ?_, fun x y => by rw [hUW, hUW]; exact ent_symm H μ l k ω c ε D _ _ _ _⟩
  rw [hUW]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    exact h (ent_far H D hn hc)
  · exact fun h => h2 x y h h4

end fac

/-! ### The theorem -/

section main
variable {V : Type*} [Fintype V] (H : SimpleGraph V)

/-- the `k`-th power of `H □ P_l` -/
abbrev graphPathPower (H : SimpleGraph V) (l k : ℕ) : SimpleGraph (V × Fin l) :=
  power (H □ SimpleGraph.pathGraph l) k

theorem graphPathPower_adj {l k : ℕ} {x y : V × Fin l} : (graphPathPower H l k).Adj x y ↔
    x ≠ y ∧ ∃ q : H.Walk x.1 y.1, q.length + td x.2 y.2 ≤ k :=
  and_congr_right fun _ => walk_box H x y

theorem lower {l k : ℕ} (hV : Fintype.card V ≤ l) (hk : k < l) (B : Finset (V × Fin l))
    (hB : IsZF (graphPathPower H l k) (B : Set (V × Fin l))) : k * Fintype.card V ≤ B.card := by
  classical
  obtain ⟨U, W, h, -⟩ := core H hV hk
  have := rank_bound (graphPathPower H l k) U W
    (fun x y hxy => (h x y).2 ((graphPathPower_adj H).1 hxy).2)
    (fun x y hne hn => by
      by_contra hc
      exact hn ((graphPathPower_adj H).2 ⟨hne, (h x y).1 hc⟩)) B hB
  simp only [Fintype.card_prod, Fintype.card_fin] at this
  obtain ⟨d, rfl⟩ : ∃ d, l = k + d := ⟨l - k, by omega⟩
  rw [Nat.add_sub_cancel_left, Nat.mul_add, mul_comm (Fintype.card V) k] at this
  omega

/-- The first `k` layers force everything. No relation between `l` and the size of `H` is needed. -/
theorem upper {l k : ℕ} (hk0 : 1 ≤ k) (hk : k < l) :
    ∃ B : Finset (V × Fin l), IsZF (graphPathPower H l k) (B : Set (V × Fin l)) ∧
      B.card = k * Fintype.card V := by
  classical
  refine ⟨univ.image fun x : V × Fin k => (x.1, Fin.castLE hk.le x.2), ?_, ?_⟩
  · have key : ∀ (n : ℕ) (r : V) (t : Fin l), (t : ℕ) = n →
        Black (graphPathPower H l k) (↑(univ.image fun x : V × Fin k =>
          (x.1, Fin.castLE hk.le x.2)) : Set (V × Fin l)) (r, t) := by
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
          · rw [graphPathPower_adj]
            refine ⟨fun h => ?_, .nil, ?_⟩
            · have := congrArg (fun z : V × Fin l => (z.2 : ℕ)) h
              dsimp only at this
              omega
            · simp only [td, SimpleGraph.Walk.length_nil]; omega
          · rintro ⟨r', t'⟩ hadj hne
            rw [graphPathPower_adj] at hadj
            obtain ⟨-, q, h2⟩ := hadj
            simp only [td] at h2
            refine ih t' ?_ r' t' rfl
            by_contra hc
            apply hne
            have h3 : q.length = 0 := by omega
            exact Prod.ext (SimpleGraph.Walk.eq_of_length_eq_zero h3).symm (Fin.ext (by dsimp only; omega))
    exact fun v => key _ v.1 v.2 rfl
  · rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, mul_comm]
    rintro ⟨a, c⟩ ⟨a', c'⟩ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun z : V × Fin l => (z.2 : ℕ)) h
    exact Prod.ext h1 (Fin.ext (by simpa using h2))

/-- **Theorem 1.** For every finite graph `H` on `n` vertices, every `l ≥ n` and `1 ≤ k < l`, the zero forcing
number of the `k`-th power of `H □ P_l` is `k n`. -/
theorem zeroForcingNumber_graphPathPower {l k : ℕ} (hV : Fintype.card V ≤ l) (hk0 : 1 ≤ k) (hk : k < l) :
    zeroForcingNumber (graphPathPower H l k) = k * Fintype.card V := by
  refine le_antisymm (Nat.sInf_le (upper H hk0 hk)) ?_
  refine le_csInf ⟨_, upper H hk0 hk⟩ ?_
  rintro n ⟨B, hB, rfl⟩
  exact lower H hV hk B hB

/-! ### The largest kernel of a matrix with this zero pattern -/

/-- `M` has the zero pattern of `G` outside the diagonal. -/
def HasPattern {X : Type*} (G : SimpleGraph X) (M : Matrix X X ℂ) : Prop :=
  ∀ x y, x ≠ y → (M x y ≠ 0 ↔ G.Adj x y)

theorem ker_le {X : Type*} [Fintype X] (G : SimpleGraph X) {M : Matrix X X ℂ} (hM : HasPattern G M)
    (B : Finset X) (hB : IsZF G (B : Set X)) : Module.finrank ℂ (LinearMap.ker M.mulVecLin) ≤ B.card := by
  classical
  let φ : LinearMap.ker M.mulVecLin →ₗ[ℂ] (B → ℂ) :=
    (LinearMap.pi fun b : B => LinearMap.proj b.1) ∘ₗ (LinearMap.ker M.mulVecLin).subtype
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨f, hf⟩ h
    have h1 : ∀ v ∈ B, f v = 0 := fun v hv => congrFun h ⟨v, hv⟩
    have h3 : ∀ u, ∑ w, M u w * f w = 0 := fun u => congrFun (LinearMap.mem_ker.1 hf) u
    have h4 : ∀ v, Black G (B : Set X) v → f v = 0 := by
      intro v hv
      induction hv with
      | init h => exact h1 _ (by simpa using h)
      | @force u w hu huw _ ihu ih =>
        have := h3 u
        rw [Finset.sum_eq_single w] at this
        · exact (mul_eq_zero.1 this).resolve_left ((hM u w huw.ne).2 huw)
        · intro x _ hxw
          by_cases hux : u = x
          · subst hux; rw [ihu, mul_zero]
          · by_cases hadjx : G.Adj u x
            · rw [ih x hadjx hxw, mul_zero]
            · rw [not_not.1 (mt (hM u x hux).1 hadjx), zero_mul]
        · simp
    exact Subtype.ext (funext fun v => h4 v (hB v))
  simpa using LinearMap.finrank_le_finrank_of_injective hφ

/-- **Addition to Theorem 1.** `k n` is the largest kernel dimension of a complex symmetric matrix with the zero
pattern of the `k`-th power of `H □ P_l`. -/
theorem maxNullity_graphPathPower {l k : ℕ} (hV : Fintype.card V ≤ l) (hk0 : 1 ≤ k) (hk : k < l) :
    IsGreatest {d | ∃ M : Matrix (V × Fin l) (V × Fin l) ℂ, M.IsSymm ∧ HasPattern (graphPathPower H l k) M ∧
      Module.finrank ℂ (LinearMap.ker M.mulVecLin) = d} (k * Fintype.card V) := by
  classical
  obtain ⟨B, hB, hBc⟩ := upper H hk0 hk
  refine ⟨?_, ?_⟩
  · obtain ⟨U, W, h, hs⟩ := core H hV hk
    let M : Matrix (V × Fin l) (V × Fin l) ℂ := fun x y => ∑ a, U x a * W a y
    have hM : HasPattern (graphPathPower H l k) M := fun x y hxy => by
      rw [graphPathPower_adj]
      exact (h x y).trans ⟨fun hh => ⟨hxy, hh⟩, fun hh => hh.2⟩
    refine ⟨M, ?_, hM, le_antisymm (hBc ▸ ker_le _ hM B hB) ?_⟩
    · ext x y; exact hs y x
    · let w : (V × Fin l → ℂ) →ₗ[ℂ] (V × Fin (l - k) → ℂ) := (Matrix.of W).mulVecLin
      have hsub : LinearMap.ker w ≤ LinearMap.ker M.mulVecLin := by
        intro f hf
        rw [LinearMap.mem_ker] at hf ⊢
        have h2 : ∀ a, ∑ y, W a y * f y = 0 := fun a => congrFun hf a
        funext x
        show ∑ y, (∑ a, U x a * W a y) * f y = 0
        calc ∑ y, (∑ a, U x a * W a y) * f y = ∑ a, U x a * ∑ y, W a y * f y := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              simp_rw [mul_assoc]
          _ = 0 := by simp [h2]
      have h5 := w.finrank_range_add_finrank_ker
      have h6 := Submodule.finrank_le (LinearMap.range w)
      have h7 := Submodule.finrank_mono hsub
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at h5 h6
      have e : Fintype.card V * l = k * Fintype.card V + Fintype.card V * (l - k) := by
        rw [mul_comm k, ← Nat.mul_add]; congr 1; omega
      omega
  · rintro d ⟨M, -, hM, rfl⟩
    exact hBc ▸ ker_le _ hM B hB

end main

end OAMD.GraphPathPowers
