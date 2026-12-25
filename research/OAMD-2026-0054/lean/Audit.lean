import Main

/-! Independent restatement of the headline. Nothing below uses a definition from `Main.lean` in a statement. -/

open Set

/-- `S₀`: `τ : [0,∞) → ℝ` with `τ(0) = 0`, nondecreasing, convex, differentiable, with concave derivative. -/
def AuditS0 (τ : ℝ → ℝ) : Prop :=
  τ 0 = 0 ∧ (∀ s t, 0 ≤ s → s ≤ t → τ s ≤ τ t) ∧ ConvexOn ℝ {t | 0 ≤ t} τ ∧
    ∃ τ' : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivWithinAt τ (τ' t) {t | 0 ≤ t} t) ∧ ConcaveOn ℝ {t | 0 ≤ t} τ'

/-- The set over which the four suprema run: the six distances of four distinct points of a metric space that satisfy (Q).
Order: `d(y,q), d(y,p), d(z,q), d(z,p), d(q,p), d(y,z)`. -/
def AuditA : Set (Fin 6 → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ ∃ (Q : Type) (_ : MetricSpace Q) (y z q p : Q),
    x 0 = dist y q ∧ x 1 = dist y p ∧ x 2 = dist z q ∧ x 3 = dist z p ∧ x 4 = dist q p ∧ x 5 = dist y z ∧
    dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤ 2 * dist q p * dist y z}

lemma audit_s0 {τ : ℝ → ℝ} : AuditS0 τ ↔ OAMD.Quadruple.InS0 τ := by
  have hS : {t : ℝ | 0 ≤ t} = Ici 0 := rfl
  constructor
  · rintro ⟨h0, hm, hc, τ', hd, hc'⟩
    rw [hS] at hc hc'
    refine ⟨h0, fun s hs t _ hst => hm s t hs hst, hc, fun t ht => (hd t ht).differentiableWithinAt, ?_⟩
    refine hc'.congr fun t ht => ?_
    exact ((hd t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)).symm
  · rintro ⟨h0, hm, hc, hd, hc'⟩
    exact ⟨h0, fun s t hs hst => hm hs (hs.trans hst) hst, hc, derivWithin τ (Ici 0),
      fun t ht => (hd t ht).hasDerivWithinAt, hc'⟩

lemma audit_distinct {Q : Type} [MetricSpace Q] {y z q p : Q} :
    (y ≠ z ∧ y ≠ q ∧ y ≠ p ∧ z ≠ q ∧ z ≠ p ∧ q ≠ p) ↔
      (0 < dist y q ∧ 0 < dist y p ∧ 0 < dist z q ∧ 0 < dist z p ∧ 0 < dist q p ∧ 0 < dist y z) := by
  simp only [dist_pos]; tauto

lemma audit_set (f : (Fin 6 → ℝ) → ℝ) : {r | ∃ x ∈ AuditA, r = f x} =
    {r | ∃ (Q : Type) (_ : MetricSpace Q) (y z q p : Q),
      (y ≠ z ∧ y ≠ q ∧ y ≠ p ∧ z ≠ q ∧ z ≠ p ∧ q ≠ p) ∧
      dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤ 2 * dist q p * dist y z ∧
      r = f ![dist y q, dist y p, dist z q, dist z p, dist q p, dist y z]} := by
  ext r
  constructor
  · rintro ⟨x, ⟨hx, Q, _, y, z, q, p, h0, h1, h2, h3, h4, h5, h⟩, rfl⟩
    refine ⟨Q, _, y, z, q, p, audit_distinct.mpr ?_, h, ?_⟩
    · rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5]
      exact ⟨hx 0, hx 1, hx 2, hx 3, hx 4, hx 5⟩
    · congr 1; funext i; fin_cases i <;> simp [h0, h1, h2, h3, h4, h5]
  · rintro ⟨Q, _, y, z, q, p, hne, h, rfl⟩
    refine ⟨_, ⟨?_, Q, _, y, z, q, p, rfl, rfl, rfl, rfl, rfl, rfl, h⟩, rfl⟩
    obtain ⟨g0, g1, g2, g3, g4, g5⟩ := audit_distinct.mp hne
    intro i; fin_cases i <;> assumption

/-- `K_a = 2` and `J_a = 1` for `1 ≤ a ≤ 2`; `K_{S₀} = 4` and `J_{S₀} = 2`. -/
theorem audit_quadruple_constants :
    (∀ a : ℝ, 1 ≤ a → a ≤ 2 →
      IsLUB {r | ∃ x ∈ AuditA, r = (x 0 ^ a - x 1 ^ a - x 2 ^ a + x 3 ^ a) / (x 4 ^ (a / 2) * x 5 ^ (a / 2))} 2 ∧
      IsLUB {r | ∃ x ∈ AuditA, r = (x 0 ^ a - x 1 ^ a - x 2 ^ a + x 3 ^ a) / (x 4 ^ a + x 5 ^ a)} 1) ∧
    IsLUB {r | ∃ τ, AuditS0 τ ∧ (∃ t, 0 ≤ t ∧ τ t ≠ 0) ∧
      ∃ x ∈ AuditA, r = (τ (x 0) - τ (x 1) - τ (x 2) + τ (x 3)) / τ √(x 4 * x 5)} 4 ∧
    IsLUB {r | ∃ τ, AuditS0 τ ∧ (∃ t, 0 ≤ t ∧ τ t ≠ 0) ∧
      ∃ x ∈ AuditA, r = (τ (x 0) - τ (x 1) - τ (x 2) + τ (x 3)) / (τ (x 4) + τ (x 5))} 2 := by
  obtain ⟨hP, hK, hJ⟩ := OAMD.Quadruple.quadruple_constants
  refine ⟨fun a h1 h2 => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [audit_set fun x => (x 0 ^ a - x 1 ^ a - x 2 ^ a + x 3 ^ a) / (x 4 ^ (a / 2) * x 5 ^ (a / 2))]
    exact (hP a h1 h2).1
  · rw [audit_set fun x => (x 0 ^ a - x 1 ^ a - x 2 ^ a + x 3 ^ a) / (x 4 ^ a + x 5 ^ a)]
    exact (hP a h1 h2).2
  · convert hK using 1
    ext r
    refine exists_congr fun τ => and_congr audit_s0 (and_congr Iff.rfl ?_)
    exact Set.ext_iff.mp (audit_set fun x => (τ (x 0) - τ (x 1) - τ (x 2) + τ (x 3)) / τ √(x 4 * x 5)) r
  · convert hJ using 1
    ext r
    refine exists_congr fun τ => and_congr audit_s0 (and_congr Iff.rfl ?_)
    exact Set.ext_iff.mp (audit_set fun x => (τ (x 0) - τ (x 1) - τ (x 2) + τ (x 3)) / (τ (x 4) + τ (x 5))) r

/-- The quadruple inequality (Q) passes from `d` to `d^a` for `0 < a ≤ 1`, for each labelled quadruple. -/
theorem audit_power_metric {Q : Type*} [MetricSpace Q] (y z q p : Q)
    (h : dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤ 2 * dist q p * dist y z) (a : ℝ) (h0 : 0 < a)
    (h1 : a ≤ 1) :
    (dist y q ^ a) ^ 2 - (dist y p ^ a) ^ 2 - (dist z q ^ a) ^ 2 + (dist z p ^ a) ^ 2 ≤ 2 * dist q p ^ a * dist y z ^ a :=
  OAMD.Quadruple.snowflake h0 h1 y z q p h

#print axioms audit_quadruple_constants
#print axioms audit_power_metric
