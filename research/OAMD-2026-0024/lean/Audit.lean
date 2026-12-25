import Main
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Independent restatement. The statements use only Mathlib notions: `SimpleGraph.pathGraph`, the Cartesian product `□`, the
graph distance `SimpleGraph.dist`, finite sets and `IsLeast`. A finite set `B` counts as zero forcing if every set of
vertices that contains `B` and is closed under the colour-change rule is the set of all vertices. -/

open SimpleGraph

theorem audit_aux (b l k : ℕ) :
    let adj : Fin b × Fin l → Fin b × Fin l → Prop :=
      fun u w => u ≠ w ∧ (pathGraph b □ pathGraph l).dist u w ≤ k
    let forces : Finset (Fin b × Fin l) → Prop := fun B =>
      ∀ S : Set (Fin b × Fin l), (∀ v ∈ B, v ∈ S) →
        (∀ u ∈ S, ∀ w, adj u w → (∀ x, adj u x → x ≠ w → x ∈ S) → w ∈ S) → ∀ v, v ∈ S
    IsLeast {n | ∃ B : Finset (Fin b × Fin l), forces B ∧ B.card = n}
      (OAMD.GridPowers.zeroForcingNumber (OAMD.GridPowers.gridPower b l k)) := by
  intro adj forces
  have hadj : ∀ u w, adj u w ↔ (OAMD.GridPowers.gridPower b l k).Adj u w := by
    intro u w
    refine and_congr_right fun _ => ⟨fun h => ?_, fun ⟨p, hp⟩ => (dist_le p).trans hp⟩
    obtain ⟨p, -⟩ := OAMD.GridPowers.exists_walk _ u w rfl
    obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
    exact ⟨q, hq.le.trans h⟩
  have hf : ∀ B : Finset (Fin b × Fin l), forces B ↔
      OAMD.GridPowers.IsZF (OAMD.GridPowers.gridPower b l k) (B : Set (Fin b × Fin l)) := by
    intro B
    constructor
    · intro h
      refine h {v | OAMD.GridPowers.Black (OAMD.GridPowers.gridPower b l k) (B : Set _) v}
        (fun v hv => .init (by simpa using hv)) fun u hu w huw hx => ?_
      exact .force hu ((hadj u w).1 huw) fun x h1 h2 => hx x ((hadj u x).2 h1) h2
    · intro h S hBS hS v
      induction h v with
      | init hv => exact hBS _ (by simpa using hv)
      | @force u w _ huw _ ihu ih =>
        exact hS u ihu w ((hadj u w).2 huw) fun x h1 h2 => ih x ((hadj u x).1 h1) h2
  have hset : {n | ∃ B : Finset (Fin b × Fin l), forces B ∧ B.card = n} =
      {n | ∃ B : Finset (Fin b × Fin l), OAMD.GridPowers.IsZF (OAMD.GridPowers.gridPower b l k)
        (B : Set (Fin b × Fin l)) ∧ B.card = n} := by
    ext n; simp only [Set.mem_setOf_eq, hf]
  rw [hset]
  exact ⟨Nat.sInf_mem ⟨_, Finset.univ, fun v => .init (by simp), rfl⟩, fun n hn => Nat.sInf_le hn⟩

/-- Theorem 1: for `1 ≤ k < max b l` the zero forcing number of the `k`-th power of the `b × l` grid is `k * min b l`. -/
theorem audit_theorem1 (b l k : ℕ) (hb : 1 ≤ b) (hl : 1 ≤ l) (hk : 1 ≤ k) (hkl : k < max b l) :
    let adj : Fin b × Fin l → Fin b × Fin l → Prop :=
      fun u w => u ≠ w ∧ (pathGraph b □ pathGraph l).dist u w ≤ k
    let forces : Finset (Fin b × Fin l) → Prop := fun B =>
      ∀ S : Set (Fin b × Fin l), (∀ v ∈ B, v ∈ S) →
        (∀ u ∈ S, ∀ w, adj u w → (∀ x, adj u x → x ≠ w → x ∈ S) → w ∈ S) → ∀ v, v ∈ S
    IsLeast {n | ∃ B : Finset (Fin b × Fin l), forces B ∧ B.card = n} (k * min b l) := by
  have h := audit_aux b l k
  rwa [OAMD.GridPowers.zeroForcingNumber_gridPower b l k hb hl hk hkl] at h

/-- Theorem 2: for `max b l - 1 ≤ k ≤ b + l - 2`, `1 ≤ k`, it is `b * l - (b + l - 1 - k)`. -/
theorem audit_theorem2 (b l k : ℕ) (hk : 1 ≤ k) (hk1 : max b l ≤ k + 1) (hk2 : k + 2 ≤ b + l) :
    let adj : Fin b × Fin l → Fin b × Fin l → Prop :=
      fun u w => u ≠ w ∧ (pathGraph b □ pathGraph l).dist u w ≤ k
    let forces : Finset (Fin b × Fin l) → Prop := fun B =>
      ∀ S : Set (Fin b × Fin l), (∀ v ∈ B, v ∈ S) →
        (∀ u ∈ S, ∀ w, adj u w → (∀ x, adj u x → x ≠ w → x ∈ S) → w ∈ S) → ∀ v, v ∈ S
    IsLeast {n | ∃ B : Finset (Fin b × Fin l), forces B ∧ B.card = n} (b * l - (b + l - 1 - k)) := by
  have h := audit_aux b l k
  rwa [OAMD.GridPowers.zeroForcingNumber_gridPower_large b l k hk hk1 hk2] at h

/-- Conjecture 12 of arXiv:2610.03892v1 asserts the value `b * k` for all `b ≥ 1`, `k ≥ 1`, `l ≥ k + 1`.
It is correct exactly when `b ≤ l`. -/
theorem audit_conjecture12 (b l k : ℕ) (hb : 1 ≤ b) (hk : 1 ≤ k) (hl : k + 1 ≤ l) :
    let adj : Fin b × Fin l → Fin b × Fin l → Prop :=
      fun u w => u ≠ w ∧ (pathGraph b □ pathGraph l).dist u w ≤ k
    let forces : Finset (Fin b × Fin l) → Prop := fun B =>
      ∀ S : Set (Fin b × Fin l), (∀ v ∈ B, v ∈ S) →
        (∀ u ∈ S, ∀ w, adj u w → (∀ x, adj u x → x ≠ w → x ∈ S) → w ∈ S) → ∀ v, v ∈ S
    IsLeast {n | ∃ B : Finset (Fin b × Fin l), forces B ∧ B.card = n} (b * k) ↔ b ≤ l := by
  intro adj forces
  have h := audit_theorem1 b l k hb (by omega) hk (by omega)
  constructor
  · intro h'
    have h1 : k * min b l = k * b := (h.unique h').trans (mul_comm b k)
    have := Nat.eq_of_mul_eq_mul_left (by omega) h1
    omega
  · intro hbl
    have h1 : b * k = k * min b l := by rw [min_eq_left hbl, mul_comm]
    rw [h1]; exact h

/-- The smallest failure of the printed formula: two vertices, not three, for `b = 3`, `l = 2`, `k = 1`. -/
example : OAMD.GridPowers.zeroForcingNumber (OAMD.GridPowers.gridPower 3 2 1) = 2 :=
  OAMD.GridPowers.printed_example

#print axioms audit_theorem1
#print axioms audit_theorem2
#print axioms audit_conjecture12
