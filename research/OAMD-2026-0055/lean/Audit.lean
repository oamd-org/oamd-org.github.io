import Main

/-! Independent restatement of the results. The two facilities are the Booleans `true` and `false`.
The statements of `conjecture_7_3`, `no_better_ties`, `ratio_p_RD`, `best_p` and `truthful` use only the definitions in this
file. The helper lemmas `welfare_eq`, `rd_eq`, `mk` and `valid` connect them with `Main.lean` and occur in proofs only. -/

open Finset

namespace Audit

/-- An instance: finitely many agents, positions `x i` in `[0,1]`, approvals `t i j`, at least one per agent. -/
structure Inst where
  Agent : Type
  fin : Fintype Agent
  x : Agent → ℝ
  t : Agent → Bool → Bool
  pos : ∀ i, 0 ≤ x i ∧ x i ≤ 1
  app : ∀ i, t i true = true ∨ t i false = true

attribute [instance] Inst.fin

/-- Welfare when facility `j` is built at `y`: an agent who approves `j` gets `1 - |x i - y|`, the others get 0. -/
noncomputable def SW (I : Inst) (j : Bool) (y : ℝ) : ℝ := ∑ i, if I.t i j = true then 1 - |I.x i - y| else 0

/-- Expected welfare of random dictatorship when a dictator who approves both gets `true` with probability `p`. -/
noncomputable def RD (I : Inst) (p : ℝ) : ℝ :=
  (∑ m, if I.t m true = true then
      (if I.t m false = true then p * SW I true (I.x m) + (1 - p) * SW I false (I.x m) else SW I true (I.x m))
    else SW I false (I.x m)) / Fintype.card I.Agent

/-- number of agents approving `j` -/
noncomputable def cnt (I : Inst) (j : Bool) : ℝ := (univ.filter fun i => I.t i j = true).card

/-- `P I` is the probability used on ties at the instance `I`; `ρ` bounds optimum / expected welfare. -/
def Approx (P : Inst → ℝ) (ρ : ℝ) : Prop :=
  ∀ (I : Inst) (j : Bool) (y : ℝ), 0 ≤ y → y ≤ 1 → SW I j y ≤ ρ * RD I (P I)

theorem welfare_eq (I : Inst) (j : Bool) (y : ℝ) : OAMD.RandomDictator.welfare I.x I.t j y = SW I j y := rfl

theorem rd_eq (I : Inst) (w : Bool → ℝ) (hw : w false = 1 - w true) :
    OAMD.RandomDictator.rdWelfare w I.x I.t = RD I (w true) := by
  unfold OAMD.RandomDictator.rdWelfare RD
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Fintype.sum_bool, welfare_eq, OAMD.RandomDictator.choice, Bool.not_true, Bool.not_false]
  have h := I.app m
  cases h1 : I.t m true <;> cases h2 : I.t m false <;> simp_all

/-- Used in proofs only: packages the arguments of the theorems in `Main.lean`. -/
def mk (ι : Type) [h : Fintype ι] (x : ι → ℝ) (t : ι → Bool → Bool) (hv : OAMD.RandomDictator.Valid x t) : Inst :=
  ⟨ι, h, x, t, fun i => hv.1 i, fun i => by obtain ⟨j, hj⟩ := hv.2 i; cases j <;> simp [hj]⟩

theorem valid (I : Inst) : OAMD.RandomDictator.Valid I.x I.t :=
  ⟨fun i => I.pos i, fun i => (I.app i).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩⟩

/-- Conjecture 7.3: the ratio of proportional tie-breaking is exactly 3/2. -/
theorem conjecture_7_3 :
    IsLeast {ρ : ℝ | Approx (fun I => cnt I true / (cnt I true + cnt I false)) ρ} (3 / 2) := by
  have key : ∀ (I : Inst), OAMD.RandomDictator.rdWelfare (OAMD.RandomDictator.propTie I.t) I.x I.t =
      RD I (cnt I true / (cnt I true + cnt I false)) := by
    intro I
    rcases isEmpty_or_nonempty I.Agent with h | h
    · simp [OAMD.RandomDictator.rdWelfare, RD]
    · exact rd_eq I _ (OAMD.RandomDictator.propTie_not I.t (valid I).2 true)
  constructor
  · intro I j y h0 h1
    have := OAMD.RandomDictator.proportional_upper I.Agent I.x I.t (valid I) j y ⟨h0, h1⟩
    rwa [key] at this
  · intro ρ hρ
    refine OAMD.RandomDictator.proportional_ratio.2 ?_
    intro ι _ x t hv j y hy
    have := hρ (mk ι x t hv) j y hy.1 hy.2
    rwa [← key] at this

/-- No tie-breaking probability that is the same for every dictator, even one that depends on the whole instance, brings the ratio below 3/2. -/
theorem no_better_ties (P : Inst → ℝ) (ρ : ℝ) (h : Approx P ρ) : 3 / 2 ≤ ρ := by
  obtain ⟨x, t, hv, h1, h2⟩ := OAMD.RandomDictator.lower_instance
  have h3 := h (mk (Fin 6) x t hv) true 0 le_rfl zero_le_one
  have h4 := rd_eq (mk (Fin 6) x t hv) (fun j => if j = true then P (mk (Fin 6) x t hv) else 1 - P (mk (Fin 6) x t hv))
    (by simp)
  have h5 : RD (mk (Fin 6) x t hv) (P (mk (Fin 6) x t hv)) = 2 := by
    have e := h2 (fun j => if j = true then P (mk (Fin 6) x t hv) else 1 - P (mk (Fin 6) x t hv))
    simp only [ite_true] at h4
    exact h4.symm.trans e
  have h6 : SW (mk (Fin 6) x t hv) true 0 = 3 := h1
  rw [h5, h6] at h3
  linarith

/-- The exact ratio of random dictatorship with a fixed tie probability `p`. -/
theorem ratio_p_RD (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsLeast {ρ : ℝ | Approx (fun _ => p) ρ} (1 / (√((5 + min p (1 - p)) / 2) - 1)) := by
  have key : ∀ (I : Inst), OAMD.RandomDictator.rdWelfare (OAMD.RandomDictator.fixedTie p) I.x I.t = RD I p := by
    intro I
    rw [rd_eq I _ (OAMD.RandomDictator.fixedTie_not p true)]
    simp [OAMD.RandomDictator.fixedTie]
  constructor
  · intro I j y hy0 hy1
    have := (OAMD.RandomDictator.fixed_ratio ⟨h0, h1⟩).1 I.Agent I.x I.t (valid I) j y ⟨hy0, hy1⟩
    rwa [key] at this
  · intro ρ hρ
    refine (OAMD.RandomDictator.fixed_ratio ⟨h0, h1⟩).2 ?_
    intro ι _ x t hv j y hy
    have := hρ (mk ι x t hv) j y hy.1 hy.2
    rwa [← key] at this

/-- The value at `p = 1/2` is `2 (2 + √11) / 7`, and no `p` gives less. -/
theorem best_p : (∀ p : ℝ, 0 ≤ p → p ≤ 1 → 2 * (2 + √11) / 7 ≤ 1 / (√((5 + min p (1 - p)) / 2) - 1)) ∧
    1 / (√((5 + min (1 / 2 : ℝ) (1 - 1 / 2)) / 2) - 1) = 2 * (2 + √11) / 7 :=
  ⟨fun _ h0 h1 => OAMD.RandomDictator.fixed_best ⟨h0, h1⟩, OAMD.RandomDictator.fixed_half⟩

/-- Strategyproofness: `U x t` is the expected utility of agent `i`, with true data `x i, t i`, at the reports
`(x', t')`; no misreport of the position and the approvals helps. -/
theorem truthful {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (t : ι → Bool → Bool)
    (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1) (ht : ∀ k, ∃ j, t k j = true) (i : ι)
    (z : ℝ) (hz : 0 ≤ z ∧ z ≤ 1) (a : Bool → Bool) (ha : ∃ j, a j = true) :
    let n : (ι → Bool → Bool) → Bool → ℝ := fun t' j => ((univ.filter fun k => t' k j = true).card : ℝ)
    let prob : (ι → Bool → Bool) → ι → Bool → ℝ := fun t' m j =>
      if t' m j = true then (if t' m (!j) = true then n t' j / (n t' true + n t' false) else 1) else 0
    let U : (ι → ℝ) → (ι → Bool → Bool) → ℝ := fun x' t' =>
      (∑ m, ∑ j, prob t' m j * (if t i j = true then 1 - |x i - x' m| else 0)) / (Fintype.card ι : ℝ)
    U (Function.update x i z) (Function.update t i a) ≤ U x t :=
  OAMD.RandomDictator.proportional_strategyproof x t ⟨hx, ht⟩ i z hz a ha

end Audit

#print axioms Audit.conjecture_7_3
#print axioms Audit.no_better_ties
#print axioms Audit.ratio_p_RD
#print axioms Audit.best_p
#print axioms Audit.truthful
