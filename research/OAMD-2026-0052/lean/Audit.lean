import Main
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Independent restatement. The statements use only Mathlib notions: `SimpleGraph.pathGraph`, `SimpleGraph.fromRel` on `ZMod l`
(for `l ≥ 3` this is the cycle: `s` and `t` are neighbours when they differ by `1`), the Cartesian product `□`, the graph
distance `SimpleGraph.dist`, finite sets and `IsLeast`. A finite set `S` counts as zero forcing if every set of vertices that
contains `S` and is closed under the colour-change rule is the set of all vertices. -/

open SimpleGraph

theorem audit_aux (b l k : ℕ) [NeZero l] (hl : 2 ≤ l) :
    let cyl : SimpleGraph (Fin b × ZMod l) := pathGraph b □ fromRel fun s t : ZMod l => t = s + 1
    let adj : Fin b × ZMod l → Fin b × ZMod l → Prop := fun u w => u ≠ w ∧ cyl.dist u w ≤ k
    let forces : Finset (Fin b × ZMod l) → Prop := fun S =>
      ∀ T : Set (Fin b × ZMod l), (∀ v ∈ S, v ∈ T) →
        (∀ u ∈ T, ∀ w, adj u w → (∀ x, adj u x → x ≠ w → x ∈ T) → w ∈ T) → ∀ v, v ∈ T
    IsLeast {n | ∃ S : Finset (Fin b × ZMod l), forces S ∧ S.card = n}
      (OAMD.CylinderPowers.zeroForcingNumber (OAMD.CylinderPowers.cylPower b l k)) := by
  intro cyl adj forces
  have hadj : ∀ u w, adj u w ↔ (OAMD.CylinderPowers.cylPower b l k).Adj u w := by
    intro u w
    refine and_congr_right fun _ => ⟨fun h => ?_, fun ⟨p, hp⟩ => (dist_le p).trans hp⟩
    obtain ⟨p, -⟩ := OAMD.CylinderPowers.exists_cyl_walk hl _ u w rfl
    obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
    exact ⟨q, hq.le.trans h⟩
  have hf : ∀ S : Finset (Fin b × ZMod l), forces S ↔
      OAMD.CylinderPowers.IsZF (OAMD.CylinderPowers.cylPower b l k) (S : Set (Fin b × ZMod l)) := by
    intro S
    constructor
    · intro h
      refine h {v | OAMD.CylinderPowers.Black (OAMD.CylinderPowers.cylPower b l k) (S : Set _) v}
        (fun v hv => .init (by simpa using hv)) fun u hu w huw hx => ?_
      exact .force hu ((hadj u w).1 huw) fun x h1 h2 => hx x ((hadj u x).2 h1) h2
    · intro h T hST hT v
      induction h v with
      | init hv => exact hST _ (by simpa using hv)
      | @force u w _ huw _ ihu ih =>
        exact hT u ihu w ((hadj u w).2 huw) fun x h1 h2 => ih x ((hadj u x).1 h1) h2
  have hset : {n | ∃ S : Finset (Fin b × ZMod l), forces S ∧ S.card = n} =
      {n | ∃ S : Finset (Fin b × ZMod l), OAMD.CylinderPowers.IsZF (OAMD.CylinderPowers.cylPower b l k)
        (S : Set (Fin b × ZMod l)) ∧ S.card = n} := by
    ext n; simp only [Set.mem_ofPred_eq, hf]
  rw [hset]
  exact ⟨Nat.sInf_mem ⟨_, Finset.univ, fun v => .init (by simp), rfl⟩, fun n hn => Nat.sInf_le hn⟩

/-- The value claimed for the `k`-th power of the cylinder with `b` circles of length `l`. -/
def value (b l k : ℕ) : ℕ :=
  if k ≤ b - 1 ∨ 2 * k + 2 ≤ l then k * min (2 * b) l
  else if k < b - 1 + l / 2 then b * l - (l + 2 * b - 2 - 2 * k)
  else b * l - 1

/-- The whole theorem: for all `b ≥ 1`, `l ≥ 3`, `k ≥ 1` the smallest size of a zero forcing set of the `k`-th power of the
cylinder `P_b □ C_l` is `value b l k`. -/
theorem audit_cylinder (b l k : ℕ) (hb : 1 ≤ b) (hl : 3 ≤ l) (hk : 1 ≤ k) :
    let cyl : SimpleGraph (Fin b × ZMod l) := pathGraph b □ fromRel fun s t : ZMod l => t = s + 1
    let adj : Fin b × ZMod l → Fin b × ZMod l → Prop := fun u w => u ≠ w ∧ cyl.dist u w ≤ k
    let forces : Finset (Fin b × ZMod l) → Prop := fun S =>
      ∀ T : Set (Fin b × ZMod l), (∀ v ∈ S, v ∈ T) →
        (∀ u ∈ T, ∀ w, adj u w → (∀ x, adj u x → x ≠ w → x ∈ T) → w ∈ T) → ∀ v, v ∈ T
    IsLeast {n | ∃ S : Finset (Fin b × ZMod l), forces S ∧ S.card = n} (value b l k) := by
  have : NeZero l := ⟨by omega⟩
  have h := audit_aux b l k (by omega)
  have hv : OAMD.CylinderPowers.zeroForcingNumber (OAMD.CylinderPowers.cylPower b l k) = value b l k := by
    unfold value
    split_ifs with h1 h2
    · exact OAMD.CylinderPowers.zeroForcingNumber_cylPower b l k hb hl hk (by omega)
    · exact OAMD.CylinderPowers.zeroForcingNumber_cylPower_large b l k hb hl (by omega) (by omega) (by omega)
    · exact OAMD.CylinderPowers.zeroForcingNumber_cylPower_complete b l k hb hl (by omega)
  rwa [hv] at h

/-- For `l ≥ 3` every vertex of the graph used for the cycle has exactly the two neighbours `t + 1` and `t - 1`, which differ. -/
example (l : ℕ) (hl : 3 ≤ l) (t : ZMod l) :
    (∀ s, (fromRel fun s t : ZMod l => t = s + 1).Adj t s ↔ s = t + 1 ∨ s = t - 1) ∧ t + 1 ≠ t - 1 := by
  have h1 : ((1 : ℕ) : ZMod l) ≠ 0 := fun h => by
    have := Nat.le_of_dvd one_pos ((ZMod.natCast_eq_zero_iff 1 l).1 h); omega
  have h2 : ((2 : ℕ) : ZMod l) ≠ 0 := fun h => by
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 l).1 h); omega
  push_cast at h1 h2
  refine ⟨fun s => ?_, fun h => h2 (by linear_combination h)⟩
  rw [fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact Or.inl h
    · exact Or.inr (by rw [h]; ring)
  · rintro (h | h)
    · exact ⟨fun h' => h1 (by rw [← h'] at h; linear_combination -h), Or.inl h⟩
    · exact ⟨fun h' => h1 (by rw [← h'] at h; linear_combination h), Or.inr (by rw [h]; ring)⟩

/-- The values for `k = 1` are the known ones, and `b = 1` gives the known values `2k` for powers of cycles. -/
example (b l : ℕ) (hb : 2 ≤ b) : value b l 1 = min (2 * b) l := by
  unfold value; rw [ite_eq_left (Or.inl (by omega)), one_mul]
example (l k : ℕ) (hl : 2 * k + 1 ≤ l) (hk : 1 ≤ k) : value 1 l k = 2 * k := by
  unfold value
  split_ifs with h1 h2
  · rw [min_eq_left (by omega)]; omega
  · omega
  · omega

#print axioms audit_cylinder
