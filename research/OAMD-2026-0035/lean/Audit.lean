import Main
open Finset

/-! Statements re-stated without any definition from `Main`. Shadow degrees are written out as
the number of `w ≠ u` sharing a hyperedge with `u`; `[3]`-graphs have edges of size at most 3. -/

/-- Conjecture 7 of arXiv:2505.12035v1, written out in full, is false. -/
example : ¬ ∀ n : ℕ, 6 ≤ n → ∀ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card ≤ 3) →
    (∀ u v : Fin n, u ≠ v → (¬ ∃ e ∈ H, u ∈ e ∧ v ∈ e) →
      n + 1 ≤ (univ.filter fun w => u ≠ w ∧ ∃ e ∈ H, u ∈ e ∧ w ∈ e).card
            + (univ.filter fun w => v ≠ w ∧ ∃ e ∈ H, v ∈ e ∧ w ∈ e).card) →
    ∃ (v : Fin n → Fin n) (e : Fin n → Finset (Fin n)),
      Function.Injective v ∧ Function.Injective e ∧
      ∀ i j : Fin n, (j : ℕ) = (i + 1) % n → e i ∈ H ∧ v i ∈ e i ∧ v j ∈ e i := by
  intro h
  refine OAMD.OreBerge.claim_false 1 (by norm_num) fun n hn H h3 ho => h n hn H h3 fun u v huv hna => ?_
  have := ho u v huv fun ha => hna ha.2
  simpa only [OAMD.OreBerge.deg, OAMD.OreBerge.Adj] using this

/-- The same with the additive constant 2 in place of 1. -/
example : ¬ ∀ n : ℕ, 6 ≤ n → ∀ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card ≤ 3) →
    (∀ u v : Fin n, u ≠ v → (¬ ∃ e ∈ H, u ∈ e ∧ v ∈ e) →
      n + 2 ≤ (univ.filter fun w => u ≠ w ∧ ∃ e ∈ H, u ∈ e ∧ w ∈ e).card
            + (univ.filter fun w => v ≠ w ∧ ∃ e ∈ H, v ∈ e ∧ w ∈ e).card) →
    ∃ (v : Fin n → Fin n) (e : Fin n → Finset (Fin n)),
      Function.Injective v ∧ Function.Injective e ∧
      ∀ i j : Fin n, (j : ℕ) = (i + 1) % n → e i ∈ H ∧ v i ∈ e i ∧ v j ∈ e i := by
  intro h
  refine OAMD.OreBerge.claim_false 2 (by norm_num) fun n hn H h3 ho => h n hn H h3 fun u v huv hna => ?_
  have := ho u v huv fun ha => hna ha.2
  simpa only [OAMD.OreBerge.deg, OAMD.OreBerge.Adj] using this

/-- 3-uniform counterexamples on each of 6, 7, 8, 9 vertices, with fewer than `n` hyperedges. -/
example (n : ℕ) (h1 : 6 ≤ n) (h2 : n ≤ 9) :
    ∃ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = 3) ∧ H.card < n ∧
    (∀ u v : Fin n, u ≠ v → (¬ ∃ e ∈ H, u ∈ e ∧ v ∈ e) →
      n + 1 ≤ (univ.filter fun w => u ≠ w ∧ ∃ e ∈ H, u ∈ e ∧ w ∈ e).card
            + (univ.filter fun w => v ≠ w ∧ ∃ e ∈ H, v ∈ e ∧ w ∈ e).card) ∧
    ¬ ∃ (v : Fin n → Fin n) (e : Fin n → Finset (Fin n)),
      Function.Injective v ∧ Function.Injective e ∧
      ∀ i j : Fin n, (j : ℕ) = (i + 1) % n → e i ∈ H ∧ v i ∈ e i ∧ v j ∈ e i := by
  obtain ⟨H, h3, ho, hc, hb⟩ := OAMD.OreBerge.counterexamples n h1 h2
  refine ⟨H, h3, hc, fun u v huv hna => ?_, hb⟩
  have := ho u v huv fun ha => hna ha.2
  simpa only [OAMD.OreBerge.deg, OAMD.OreBerge.Adj] using this

/-- From `n = 10` on, the hypothesis of Conjecture 7 forces at least `n` hyperedges. -/
example (n : ℕ) (hn : 10 ≤ n) (H : Finset (Finset (Fin n))) (h3 : ∀ e ∈ H, e.card ≤ 3)
    (ho : ∀ u v : Fin n, u ≠ v → (¬ ∃ e ∈ H, u ∈ e ∧ v ∈ e) →
      n + 1 ≤ (univ.filter fun w => u ≠ w ∧ ∃ e ∈ H, u ∈ e ∧ w ∈ e).card
            + (univ.filter fun w => v ≠ w ∧ ∃ e ∈ H, v ∈ e ∧ w ∈ e).card) : n ≤ H.card := by
  refine OAMD.OreBerge.card_ge n hn H h3 fun u v huv hna => ?_
  have := ho u v huv fun ha => hna ⟨huv, ha⟩
  simpa only [OAMD.OreBerge.deg, OAMD.OreBerge.Adj] using this

/-- For `n ≥ 6`, fewer than `n` hyperedges are possible exactly when `n ≤ 9`. -/
example (n : ℕ) (hn : 6 ≤ n) :
    (∃ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card ≤ 3) ∧
      (∀ u v : Fin n, u ≠ v → (¬ ∃ e ∈ H, u ∈ e ∧ v ∈ e) →
        n + 1 ≤ (univ.filter fun w => u ≠ w ∧ ∃ e ∈ H, u ∈ e ∧ w ∈ e).card
              + (univ.filter fun w => v ≠ w ∧ ∃ e ∈ H, v ∈ e ∧ w ∈ e).card) ∧ H.card < n)
      ↔ n ≤ 9 := by
  rw [← OAMD.OreBerge.few_edges_iff n hn]
  refine exists_congr fun H => and_congr_right fun _ => and_congr_left fun _ => ?_
  refine forall_congr' fun u => forall_congr' fun v => forall_congr' fun huv => ?_
  have : (¬ OAMD.OreBerge.Adj H u v) ↔ ¬ ∃ e ∈ H, u ∈ e ∧ v ∈ e :=
    not_congr ⟨fun h => h.2, fun h => ⟨huv, h⟩⟩
  rw [this]
  simp only [OAMD.OreBerge.deg, OAMD.OreBerge.Adj]

#print axioms OAMD.OreBerge.claim_false
#print axioms OAMD.OreBerge.counterexamples
#print axioms OAMD.OreBerge.six_vertices
#print axioms OAMD.OreBerge.card_ge
#print axioms OAMD.OreBerge.few_edges_iff
#print axioms OAMD.OreBerge.sane
