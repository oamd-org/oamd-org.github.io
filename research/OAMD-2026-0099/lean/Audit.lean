import Main

/-! Independent restatement for the two published models. The interval `[0,1]` is `unitInterval`, the facilities are the Booleans, an
outcome `(j, y)` builds facility `j` at `y`. The statements use only the definitions in this file and Mathlib. -/

open MeasureTheory

namespace Audit

/-- What an agent reports in the approval model: a position in `[0,1]` and, for each facility, whether it is approved. -/
abbrev Report := unitInterval × (Bool → Bool)

/-- Utility of an agent with true data `r` at the outcome `o`. -/
noncomputable def U (r : Report) (o : Bool × unitInterval) : ℝ :=
  if r.2 o.1 = true then 1 - |(r.1 : ℝ) - (o.2 : ℝ)| else 0

/-- Welfare. -/
noncomputable def W {n : ℕ} (p : Fin n → Report) (o : Bool × unitInterval) : ℝ := ∑ i, U (p i) o

/-- Every agent approves at least one facility. -/
def Valid {n : ℕ} (p : Fin n → Report) : Prop := ∀ i, ∃ j, (p i).2 j = true

/-- A randomized rule: for every number of agents and every profile a distribution on the outcomes. -/
abbrev Rule := ∀ n : ℕ, (Fin n → Report) → Measure (Bool × unitInterval)

/-- Known preferences: no agent gains in expectation by a false position. -/
def TruthfulPositions (F : Rule) : Prop := ∀ (n : ℕ) (p : Fin n → Report), Valid p → ∀ (i : Fin n) (z : unitInterval),
  ∫ o, U (p i) o ∂(F n (Function.update p i (z, (p i).2))) ≤ ∫ o, U (p i) o ∂(F n p)

/-- General setting: no agent gains in expectation by a false position together with false approvals (at least one). -/
def TruthfulGeneral (F : Rule) : Prop := ∀ (n : ℕ) (p : Fin n → Report), Valid p → ∀ (i : Fin n) (q : Report),
  (∃ j, q.2 j = true) → ∫ o, U (p i) o ∂(F n (Function.update p i q)) ≤ ∫ o, U (p i) o ∂(F n p)

/-- The rule has approximation ratio at most `ρ`. -/
def Approx (F : Rule) (ρ : ℝ) : Prop := ∀ (n : ℕ) (p : Fin n → Report), Valid p → ∀ o, W p o ≤ ρ * ∫ o', W p o' ∂(F n p)

noncomputable def pt (r : ℝ) (h : 0 ≤ r ∧ r ≤ 1) : unitInterval := ⟨r, h⟩

theorem interval_dist (x y : unitInterval) : dist x y ≤ 1 := by
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2]

/-- Used in proofs: agents 0, 1, 2 approve only `true`, agents 3, 4, 5 only `false`. -/
def prof (x : Fin 6 → unitInterval) : Fin 6 → Report := fun i => (x i, fun j => decide (j = OAMD.OneOfTwo.wish i))

theorem prof_valid (x : Fin 6 → unitInterval) : Valid (prof x) := fun i => ⟨OAMD.OneOfTwo.wish i, by simp [prof]⟩

theorem prof_U (x : Fin 6 → unitInterval) (i : Fin 6) :
    U (prof x i) = OAMD.OneOfTwo.util (OAMD.OneOfTwo.wish i) (x i) := by
  funext o; simp [U, prof, OAMD.OneOfTwo.util, Subtype.dist_eq, Real.dist_eq]

theorem prof_W (x : Fin 6 → unitInterval) : W (prof x) = OAMD.OneOfTwo.welfare OAMD.OneOfTwo.wish x := by
  funext o; simp [W, OAMD.OneOfTwo.welfare, prof_U]

theorem prof_truthful (F : Rule) (hT : TruthfulPositions F) :
    OAMD.OneOfTwo.PositionProof OAMD.OneOfTwo.wish (fun x => F 6 (prof x)) := by
  intro x i z
  have h1 := hT 6 (prof x) (prof_valid x) i z
  have h2 : Function.update (prof x) i (z, (prof x i).2) = prof (Function.update x i z) := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [prof]
    · simp [prof, Function.update_of_ne hk]
  rw [h2, prof_U] at h1
  exact h1

/-- Approval model, public preferences: no ratio below `10/9`. -/
theorem known_preferences (F : Rule) (hF : ∀ n p, IsProbabilityMeasure (F n p)) (hT : TruthfulPositions F)
    (ρ : ℝ) (h : Approx F ρ) : 10 / 9 ≤ ρ := by
  refine OAMD.OneOfTwo.ratio_lower (a := pt 0 (by norm_num)) (m := pt (1 / 2) (by norm_num)) (b := pt 1 (by norm_num))
    ?_ ?_ ?_ interval_dist (fun x => F 6 (prof x)) (hf := fun x => hF 6 _) (prof_truthful F hT) ρ fun x o => ?_
  · simp [pt, Subtype.dist_eq, Real.dist_eq]
  · simp [pt, Subtype.dist_eq, Real.dist_eq]
  · rw [Subtype.dist_eq, Real.dist_eq]; norm_num [pt, abs_of_neg]
  · have h1 := h 6 (prof x) (prof_valid x) o
    rwa [prof_W] at h1

/-- Approval model, general setting (position and approvals private): no ratio below `10/9`. -/
theorem general_setting (F : Rule) (hF : ∀ n p, IsProbabilityMeasure (F n p)) (hT : TruthfulGeneral F)
    (ρ : ℝ) (h : Approx F ρ) : 10 / 9 ≤ ρ :=
  known_preferences F hF (fun n p hp i z => hT n p hp i (z, (p i).2) (hp i)) ρ h

/-- The hypotheses can be met: building either facility with probability 1/2 at the point 1/2, whatever is reported, is
strategyproof and has ratio at most 4. -/
theorem hypotheses_satisfiable : ∃ F : Rule, (∀ n p, IsProbabilityMeasure (F n p)) ∧ TruthfulGeneral F ∧ Approx F 4 := by
  let c : unitInterval := pt (1 / 2) (by norm_num)
  let μ : Measure (Bool × unitInterval) :=
    (2⁻¹ : ENNReal) • Measure.dirac (true, c) + (2⁻¹ : ENNReal) • Measure.dirac (false, c)
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have hI : ∀ {n : ℕ} (p : Fin n → Report), ∫ o, W p o ∂μ = 1 / 2 * W p (true, c) + 1 / 2 * W p (false, c) := by
    intro n p
    have hi : ∀ (a : Bool × unitInterval), Integrable (W p) ((2⁻¹ : ENNReal) • Measure.dirac a) := fun a =>
      (integrable_dirac (by simp)).smul_measure (by simp)
    rw [integral_add_measure (hi _) (hi _), integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp
  refine ⟨fun _ _ => μ, fun _ _ => hμ, fun _ _ _ _ _ _ => le_rfl, fun n p hp o => ?_⟩
  rw [hI]
  unfold W
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hx := (p i).1.2
  have hc : |((p i).1 : ℝ) - (c : ℝ)| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> simp only [c, pt] <;> linarith [hx.1, hx.2]
  have h1 : U (p i) o ≤ 1 := by
    unfold U; split_ifs
    · linarith [abs_nonneg (((p i).1 : ℝ) - (o.2 : ℝ))]
    · norm_num
  obtain ⟨j, hj⟩ := hp i
  have h0 : ∀ k, 0 ≤ U (p i) (k, c) := fun k => by
    unfold U; split_ifs
    · show 0 ≤ 1 - |((p i).1 : ℝ) - (c : ℝ)|; linarith
    · exact le_rfl
  have hj' : 1 / 2 ≤ U (p i) (j, c) := by
    unfold U; rw [ite_eq_left hj]; show 1 / 2 ≤ 1 - |((p i).1 : ℝ) - (c : ℝ)|; linarith
  cases j <;> linarith [h0 true, h0 false]

/-- The instance itself, on the interval: for every such rule there are six agents who approve one facility each, three for each
facility, all at `0`, `1/2` or `1`, whose largest welfare is exactly `5/2` while the rule reaches at most `9/4` on average. -/
theorem instance_on_interval (F : Rule) (hF : ∀ n p, IsProbabilityMeasure (F n p)) (hT : TruthfulPositions F) :
    ∃ p : Fin 6 → Report, (∀ i, ((p i).1 : ℝ) = 0 ∨ ((p i).1 : ℝ) = 1 / 2 ∨ ((p i).1 : ℝ) = 1) ∧
      (∀ i j, (p i).2 j = true ↔ (j = true ↔ i.val < 3)) ∧
      IsGreatest (Set.range (W p)) (5 / 2) ∧ ∫ o, W p o ∂(F 6 p) ≤ 9 / 4 := by
  have hw : ∀ (i : Fin 6) (j : Bool), decide (j = OAMD.OneOfTwo.wish i) = true ↔ (j = true ↔ i.val < 3) := by decide
  have hW : ∀ x, W (prof x) = OAMD.OneOfTwo.welfare OAMD.OneOfTwo.wish x := prof_W
  obtain ⟨x, h1, ⟨j, h2⟩, h3, h4⟩ := OAMD.OneOfTwo.six_agents (a := pt 0 (by norm_num)) (m := pt (1 / 2) (by norm_num))
    (b := pt 1 (by norm_num)) (by simp [pt, Subtype.dist_eq, Real.dist_eq]) (by simp [pt, Subtype.dist_eq, Real.dist_eq])
    (by rw [Subtype.dist_eq, Real.dist_eq]; norm_num [pt, abs_of_neg]) interval_dist (fun x => F 6 (prof x))
    (hf := fun x => hF 6 _) (prof_truthful F hT)
  refine ⟨prof x, fun i => ?_, fun i j => hw i j, ⟨⟨_, by rw [hW]; exact h2⟩, ?_⟩, by rw [hW]; exact h4⟩
  · rcases h1 i with h | h | h <;> simp [prof, h, pt]
  · rintro _ ⟨o, rfl⟩
    rw [hW]; exact h3 o

/-! The model with divided approval: agent `i` splits one unit of approval, `s j ≥ 0` with `s true + s false = 1`. -/

abbrev Report' := unitInterval × (Bool → ℝ)
noncomputable def U' (r : Report') (o : Bool × unitInterval) : ℝ := r.2 o.1 * (1 - |(r.1 : ℝ) - (o.2 : ℝ)|)
noncomputable def W' {n : ℕ} (p : Fin n → Report') (o : Bool × unitInterval) : ℝ := ∑ i, U' (p i) o
def Valid' {n : ℕ} (p : Fin n → Report') : Prop := ∀ i, (∀ j, 0 ≤ (p i).2 j) ∧ (p i).2 true + (p i).2 false = 1
abbrev Rule' := ∀ n : ℕ, (Fin n → Report') → Measure (Bool × unitInterval)
def TruthfulPositions' (F : Rule') : Prop := ∀ (n : ℕ) (p : Fin n → Report'), Valid' p → ∀ (i : Fin n) (z : unitInterval),
  ∫ o, U' (p i) o ∂(F n (Function.update p i (z, (p i).2))) ≤ ∫ o, U' (p i) o ∂(F n p)
def Approx' (F : Rule') (ρ : ℝ) : Prop := ∀ (n : ℕ) (p : Fin n → Report'), Valid' p → ∀ o, W' p o ≤ ρ * ∫ o', W' p o' ∂(F n p)

/-- Divided approval, public preferences: no ratio below `10/9`. -/
theorem divided_known_preferences (F : Rule') (hF : ∀ n p, IsProbabilityMeasure (F n p)) (hT : TruthfulPositions' F)
    (ρ : ℝ) (h : Approx' F ρ) : 10 / 9 ≤ ρ := by
  let e : (Fin 6 → unitInterval) → Fin 6 → Report' := fun x i => (x i, fun j => if j = OAMD.OneOfTwo.wish i then 1 else 0)
  have hv : ∀ x, Valid' (e x) := fun x i => ⟨fun j => by simp only [e]; split_ifs <;> norm_num, by
    cases hw : OAMD.OneOfTwo.wish i <;> simp [e, hw]⟩
  have hU : ∀ x i, U' (e x i) = OAMD.OneOfTwo.util (OAMD.OneOfTwo.wish i) (x i) := by
    intro x i; funext o
    simp [U', e, OAMD.OneOfTwo.util, Subtype.dist_eq, Real.dist_eq]
  have hW : ∀ x, W' (e x) = OAMD.OneOfTwo.welfare OAMD.OneOfTwo.wish x := by
    intro x; funext o
    simp [W', OAMD.OneOfTwo.welfare, hU]
  refine OAMD.OneOfTwo.ratio_lower (a := pt 0 (by norm_num)) (m := pt (1 / 2) (by norm_num)) (b := pt 1 (by norm_num))
    ?_ ?_ ?_ interval_dist (fun x => F 6 (e x)) (hf := fun x => hF 6 _) ?_ ρ ?_
  · simp [pt, Subtype.dist_eq, Real.dist_eq]
  · simp [pt, Subtype.dist_eq, Real.dist_eq]
  · rw [Subtype.dist_eq, Real.dist_eq]; norm_num [pt, abs_of_neg]
  · intro x i z
    have h1 := hT 6 (e x) (hv x) i z
    have h2 : Function.update (e x) i (z, (e x i).2) = e (Function.update x i z) := by
      funext k
      by_cases hk : k = i
      · subst hk; simp [e]
      · simp [e, Function.update_of_ne hk]
    rw [h2, hU] at h1
    exact h1
  · intro x o
    have h1 := h 6 (e x) (hv x) o
    rwa [hW] at h1

end Audit

#print axioms OAMD.OneOfTwo.six_agents
#print axioms OAMD.OneOfTwo.ratio_lower
#print axioms Audit.known_preferences
#print axioms Audit.instance_on_interval
#print axioms Audit.general_setting
#print axioms Audit.hypotheses_satisfiable
#print axioms Audit.divided_known_preferences
