import Main

/-! Independent restatement: only Mathlib notions occur in the statements below. -/

open Finset MeasureTheory
open scoped ENNReal

/-- Fair family `E` of `l`-subsets of `{0,…,n-1}`, `2 ≤ n - l`; i.i.d. uniform draws `D 0, D 1, …` from `E`;
`T` = first time all points are covered.  Then `E[T] ≤ 1 + n(n-l)/l - (n-l-1)/(1 - (n-l)(n-l-1)/(n(n-1)))`,
with equality iff any two distinct points are missed together by exactly one block of `E`. -/
theorem audit_expectation (n l : ℕ) (hl : 1 ≤ l) (hn : l + 2 ≤ n)
    (E : Finset (Finset (Fin n))) (hne : E.Nonempty) (hcard : ∀ e ∈ E, e.card = l)
    (hreg : ∀ u v : Fin n, (E.filter fun e => u ∈ e).card = (E.filter fun e => v ∈ e).card)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : ℕ → Ω → Finset (Fin n)) (hm : ∀ i S, MeasurableSet {ω | D i ω = S})
    (hlaw : ∀ (t : ℕ) (f : Fin t → Finset (Fin n)), (∀ i, f i ∈ E) →
      μ {ω | ∀ i : Fin t, D i ω = f i} = ((E.card : ℝ≥0∞) ^ t)⁻¹) :
    let T : Ω → ℝ≥0∞ := fun ω => ⨅ (t : ℕ) (_ : ∀ v, ∃ i, i < t ∧ v ∈ D i ω), (t : ℝ≥0∞)
    let B : ℝ := 1 + (n : ℝ) * (n - l) / l
      - ((n : ℝ) - l - 1) / (1 - ((n : ℝ) - l) * (n - l - 1) / (n * (n - 1)))
    (∫⁻ ω, T ω ∂μ ≤ ENNReal.ofReal B) ∧
    (∫⁻ ω, T ω ∂μ = ENNReal.ofReal B ↔
      ∀ u v : Fin n, u ≠ v → ∃! e, e ∈ E ∧ u ∉ e ∧ v ∉ e) := by
  intro T B
  obtain ⟨k, rfl⟩ : ∃ k, n = l + k := ⟨n - l, by omega⟩
  have hk : 2 ≤ k := by omega
  have hF : OAMD.SlowFair.IsFair E l := ⟨hne, hcard, _, fun v => hreg v ⟨0, by omega⟩⟩
  have hV : Fintype.card (Fin (l + k)) = l + k := by simp
  have hT : T = OAMD.SlowFair.coverTime D := by
    funext ω
    refine iInf_congr fun t => iInf_congr_Prop ?_ fun _ => rfl
    rw [eq_univ_iff_forall]
    refine forall_congr' fun v => ?_
    simp only [mem_biUnion, mem_univ, true_and]
    exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩, fun ⟨i, h⟩ => ⟨i, i.2, h⟩⟩
  have hB : B = OAMD.SlowFair.maxTime l k := by
    simp only [B, OAMD.SlowFair.maxTime, OAMD.SlowFair.theta]; push_cast; ring_nf
  have e := OAMD.SlowFair.lintegral_coverTime μ hF hV hl (by omega) D hm hlaw
  have le := OAMD.SlowFair.expTime_le hF hV hl (by omega)
  have nn : 0 ≤ OAMD.SlowFair.expTime E := tsum_nonneg OAMD.SlowFair.tail_nonneg
  rw [hT, e, hB]
  refine ⟨ENNReal.ofReal_le_ofReal le, ?_⟩
  rw [ENNReal.ofReal_eq_ofReal_iff nn (nn.trans le)]
  exact OAMD.SlowFair.expTime_eq_iff hF hV hl hk

/-- Counting form for every `t ≥ 1`: the proportion of `t`-tuples of blocks that fail to cover. -/
theorem audit_tail (n l : ℕ) (hl : 1 ≤ l) (hn : l + 1 ≤ n)
    (E : Finset (Finset (Fin n))) (hne : E.Nonempty) (hcard : ∀ e ∈ E, e.card = l)
    (hreg : ∀ u v : Fin n, (E.filter fun e => u ∈ e).card = (E.filter fun e => v ∈ e).card)
    (t : ℕ) (ht : 1 ≤ t) :
    (((Fintype.piFinset fun _ : Fin t => E).filter
        fun f => ¬ ∀ v, ∃ i, v ∈ f i).card : ℝ) / (E.card : ℝ) ^ t
      ≤ n * (((n : ℝ) - l) / n) ^ t
        - ((n : ℝ) - l - 1) * (((n : ℝ) - l) * (n - l - 1) / (n * (n - 1))) ^ (t - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = l + k := ⟨n - l, by omega⟩
  have hF : OAMD.SlowFair.IsFair E l := ⟨hne, hcard, _, fun v => hreg v ⟨0, by omega⟩⟩
  have := OAMD.SlowFair.tail_le hF (by simp) hl (k := k) (by omega) ht
  have e : (Fintype.piFinset fun _ : Fin t => E).filter (fun f => ¬ ∀ v, ∃ i, v ∈ f i)
      = (Fintype.piFinset fun _ : Fin t => E).filter
        fun f => (univ.biUnion f : Finset (Fin (l + k))) ≠ univ := by
    refine filter_congr fun f _ => not_congr ?_
    rw [eq_univ_iff_forall]; simp
  rw [e]
  have c : (((l + k : ℕ) : ℝ) - l) = k := by push_cast; ring
  rw [c]; push_cast
  simpa [OAMD.SlowFair.tail, OAMD.SlowFair.bnd] using this

/-- If `n - l ≥ 3` and the complements of the blocks of a fair `E₀` form a Steiner system, then `E₀` is
strictly slower in expectation than the model of all `l`-subsets, although it is a subfamily of it. -/
theorem audit_full (n l : ℕ) (hl : 1 ≤ l) (hn : l + 3 ≤ n)
    (E₀ : Finset (Finset (Fin n))) (hne : E₀.Nonempty) (hcard : ∀ e ∈ E₀, e.card = l)
    (hreg : ∀ u v : Fin n, (E₀.filter fun e => u ∈ e).card = (E₀.filter fun e => v ∈ e).card)
    (hS : ∀ u v : Fin n, u ≠ v → ∃! e, e ∈ E₀ ∧ u ∉ e ∧ v ∉ e) :
    E₀ ⊆ powersetCard l univ ∧
    (∑' t : ℕ, (((Fintype.piFinset fun _ : Fin t => powersetCard l (univ : Finset (Fin n))).filter
        fun f => (univ.biUnion f : Finset (Fin n)) ≠ univ).card : ℝ)
          / ((powersetCard l (univ : Finset (Fin n))).card : ℝ) ^ t)
      < ∑' t : ℕ, (((Fintype.piFinset fun _ : Fin t => E₀).filter
        fun f => (univ.biUnion f : Finset (Fin n)) ≠ univ).card : ℝ) / (E₀.card : ℝ) ^ t := by
  obtain ⟨k, rfl⟩ : ∃ k, n = l + k := ⟨n - l, by omega⟩
  have hF : OAMD.SlowFair.IsFair E₀ l := ⟨hne, hcard, _, fun v => hreg v ⟨0, by omega⟩⟩
  exact ⟨fun e he => mem_powersetCard.2 ⟨subset_univ _, hcard e he⟩,
    OAMD.SlowFair.full_lt_steiner (k := k) hF (by simp) hl (by omega) hS⟩

/-- For `l = n - 2` no fair family is slower than the family of all `l`-subsets. -/
theorem audit_two (n l : ℕ) (hl : 1 ≤ l) (hn : n = l + 2)
    (E : Finset (Finset (Fin n))) (hne : E.Nonempty) (hcard : ∀ e ∈ E, e.card = l)
    (hreg : ∀ u v : Fin n, (E.filter fun e => u ∈ e).card = (E.filter fun e => v ∈ e).card) :
    (∑' t : ℕ, (((Fintype.piFinset fun _ : Fin t => E).filter
        fun f => (univ.biUnion f : Finset (Fin n)) ≠ univ).card : ℝ) / (E.card : ℝ) ^ t)
      ≤ ∑' t : ℕ, (((Fintype.piFinset fun _ : Fin t => powersetCard l (univ : Finset (Fin n))).filter
        fun f => (univ.biUnion f : Finset (Fin n)) ≠ univ).card : ℝ)
          / ((powersetCard l (univ : Finset (Fin n))).card : ℝ) ^ t := by
  subst hn
  have hF : OAMD.SlowFair.IsFair E l := ⟨hne, hcard, _, fun v => hreg v ⟨0, by omega⟩⟩
  exact OAMD.SlowFair.full_slowest_two hF (by simp) hl

/-- The seven complements of the lines `{i, i+1, i+3}` of the Fano plane, written out. -/
theorem audit_fano :
    let F : Finset (Finset (Fin 7)) := {{2, 4, 5, 6}, {0, 3, 5, 6}, {0, 1, 4, 6}, {0, 1, 2, 5},
      {1, 2, 3, 6}, {0, 2, 3, 4}, {1, 3, 4, 5}}
    ∑' t : ℕ, (((Fintype.piFinset fun _ : Fin t => F).filter
        fun f => (univ.biUnion f : Finset (Fin 7)) ≠ univ).card : ℝ) / (F.card : ℝ) ^ t
      = 47 / 12 := by
  intro F
  have h : F = OAMD.SlowFair.fanoCompl := by
    set_option maxRecDepth 20000 in decide
  rw [h]; exact OAMD.SlowFair.fano_value

#print axioms audit_expectation
#print axioms audit_tail
#print axioms audit_full
#print axioms audit_two
#print axioms audit_fano
#print axioms OAMD.SlowFair.slowest
#print axioms OAMD.SlowFair.maxTime_projective
