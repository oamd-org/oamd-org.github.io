import Main
open Finset

/-! Statements re-stated without any definition from `Main`. The shadow degree of `u` is written out as
the number of `w ≠ u` that share an edge with `u`. Edges have at most `r` vertices. -/

/-- Theorem 1: for `d ≤ 2r - 3` and `n > (r-1)(2r-1) - d` the condition with `n + d` forces at least `n`
edges. -/
example (r d n : ℕ) (hr : 2 ≤ r) (hd : (d : ℤ) ≤ 2 * r - 3)
    (hn : ((r : ℤ) - 1) * (2 * r - 1) - d < n) (H : Finset (Finset (Fin n)))
    (h3 : ∀ e ∈ H, e.card ≤ r)
    (ho : ∀ u v : Fin n, u ≠ v → (¬ ∃ e ∈ H, u ∈ e ∧ v ∈ e) →
      n + d ≤ (univ.filter fun w => u ≠ w ∧ ∃ e ∈ H, u ∈ e ∧ w ∈ e).card
            + (univ.filter fun w => v ≠ w ∧ ∃ e ∈ H, v ∈ e ∧ w ∈ e).card) : n ≤ H.card := by
  refine OAMD.BergeCount.card_ge r d n hr (by omega) ?_ H h3 fun u v huv hna => ?_
  · zify [show 1 ≤ r by omega, show 1 ≤ 2 * r by omega]; linarith
  · have := ho u v huv fun ha => hna ⟨huv, ha⟩
    simpa only [OAMD.BergeCount.deg, OAMD.BergeCount.Adj] using this

/-- Theorem 1, second part: `n ≥ 2r(r-1)` is enough for every `d`. -/
example (r d n : ℕ) (hr : 2 ≤ r) (hn : 2 * r * (r - 1) ≤ n) (H : Finset (Finset (Fin n)))
    (h3 : ∀ e ∈ H, e.card ≤ r)
    (ho : ∀ u v : Fin n, u ≠ v → (¬ ∃ e ∈ H, u ∈ e ∧ v ∈ e) →
      n + d ≤ (univ.filter fun w => u ≠ w ∧ ∃ e ∈ H, u ∈ e ∧ w ∈ e).card
            + (univ.filter fun w => v ≠ w ∧ ∃ e ∈ H, v ∈ e ∧ w ∈ e).card) : n ≤ H.card := by
  refine OAMD.BergeCount.card_ge_all r d n hr hn H h3 fun u v huv hna => ?_
  have := ho u v huv fun ha => hna ⟨huv, ha⟩
  simpa only [OAMD.BergeCount.deg, OAMD.BergeCount.Adj] using this

/-- For `r = 3` the bound is exact: the largest `n` for which the condition with `n + d` allows fewer than
`n` edges is `10` for `d = 0` and `9` for `d = 1`. -/
example (d : ℕ) (hd : d ≤ 1) :
    IsGreatest {n : ℕ | ∃ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card ≤ 3) ∧
      (∀ u v : Fin n, u ≠ v → (¬ ∃ e ∈ H, u ∈ e ∧ v ∈ e) →
        n + d ≤ (univ.filter fun w => u ≠ w ∧ ∃ e ∈ H, u ∈ e ∧ w ∈ e).card
              + (univ.filter fun w => v ≠ w ∧ ∃ e ∈ H, v ∈ e ∧ w ∈ e).card) ∧ H.card < n}
      (10 - d) := by
  have key : ∀ n, (∃ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card ≤ 3) ∧
      (∀ u v : Fin n, u ≠ v → (¬ ∃ e ∈ H, u ∈ e ∧ v ∈ e) →
        n + d ≤ (univ.filter fun w => u ≠ w ∧ ∃ e ∈ H, u ∈ e ∧ w ∈ e).card
              + (univ.filter fun w => v ≠ w ∧ ∃ e ∈ H, v ∈ e ∧ w ∈ e).card) ∧ H.card < n) ↔
      OAMD.BergeCount.Few 3 d n := by
    intro n
    refine exists_congr fun H => and_congr_right fun _ => and_congr_left fun _ => ?_
    refine forall_congr' fun u => forall_congr' fun v => forall_congr' fun huv => ?_
    have : (¬ OAMD.BergeCount.Adj H u v) ↔ ¬ ∃ e ∈ H, u ∈ e ∧ v ∈ e :=
      not_congr ⟨fun h => h.2, fun h => ⟨huv, h⟩⟩
    rw [this]
    simp only [OAMD.BergeCount.deg, OAMD.BergeCount.Adj]
  simp only [key]
  obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
  · exact OAMD.BergeCount.exact_three.1
  · exact OAMD.BergeCount.exact_three.2

/-- Theorem 2: `q` is the number of elements of a finite field, `r = q + 3`, `d ≤ 2r - 7`,
`n = 2(r-2)² - d`. Fewer than `n` edges, all shadow degrees at least `(r-2)²`, no Hamiltonian Berge
cycle. -/
example (F : Type) [Field F] [Fintype F] (q r d n : ℕ) (hq : Fintype.card F = q) (hr : r = q + 3)
    (hd : d + 7 ≤ 2 * r) (hn : n + d = 2 * (r - 2) ^ 2) :
    ∃ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card ≤ r) ∧ H.card < n ∧
    (∀ v : Fin n, (r - 2) ^ 2 ≤ (univ.filter fun w => v ≠ w ∧ ∃ e ∈ H, v ∈ e ∧ w ∈ e).card) ∧
    (∀ u v : Fin n, u ≠ v → (¬ ∃ e ∈ H, u ∈ e ∧ v ∈ e) →
      n + d ≤ (univ.filter fun w => u ≠ w ∧ ∃ e ∈ H, u ∈ e ∧ w ∈ e).card
            + (univ.filter fun w => v ≠ w ∧ ∃ e ∈ H, v ∈ e ∧ w ∈ e).card) ∧
    ¬ ∃ (v : Fin n → Fin n) (e : Fin n → Finset (Fin n)),
      Function.Injective v ∧ Function.Injective e ∧
      ∀ i j : Fin n, (j : ℕ) = (i + 1) % n → e i ∈ H ∧ v i ∈ e i ∧ v j ∈ e i := by
  subst hq
  obtain ⟨H, h1, h2, h3, h4, h5⟩ := OAMD.BergeCount.few_edges (F := F) r d n hr hd hn
  refine ⟨H, h1, h2, fun v => ?_, fun u v huv hna => ?_, h5⟩
  · simpa only [OAMD.BergeCount.deg, OAMD.BergeCount.Adj] using h3 v
  · have := h4 u v huv fun ha => hna ha.2
    simpa only [OAMD.BergeCount.deg, OAMD.BergeCount.Adj] using this

/-- Theorem 3(b): with the same `r`, fewer edges than vertices and all pairs adjacent on `(r-2)² + 1`
vertices. -/
example (F : Type) [Field F] [Fintype F] (q r n : ℕ) (hq : Fintype.card F = q) (hr : r = q + 3)
    (hn : n = (r - 2) ^ 2 + 1) :
    ∃ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card ≤ r) ∧ H.card < n ∧
    (∀ u v : Fin n, u ≠ v → ∃ e ∈ H, u ∈ e ∧ v ∈ e) ∧
    ¬ ∃ (v : Fin n → Fin n) (e : Fin n → Finset (Fin n)),
      Function.Injective v ∧ Function.Injective e ∧
      ∀ i j : Fin n, (j : ℕ) = (i + 1) % n → e i ∈ H ∧ v i ∈ e i ∧ v j ∈ e i := by
  subst hq
  obtain ⟨H, h1, h2, h3, -, h5⟩ := OAMD.BergeCount.complete_shadow_b (F := F) r n hr hn
  exact ⟨H, h1, h2, fun u v huv => (h3 u v huv).2, h5⟩

/-- Theorem 3(a): `r = q + 2` and `n = r² - 3r + 4`. Fewer edges than vertices and all pairs adjacent. -/
example (F : Type) [Field F] [Fintype F] (q r n : ℕ) (hq : Fintype.card F = q) (hr : r = q + 2)
    (hn : (n : ℤ) = r ^ 2 - 3 * r + 4) :
    ∃ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card ≤ r) ∧ H.card < n ∧
    (∀ u v : Fin n, u ≠ v → ∃ e ∈ H, u ∈ e ∧ v ∈ e) ∧
    ¬ ∃ (v : Fin n → Fin n) (e : Fin n → Finset (Fin n)),
      Function.Injective v ∧ Function.Injective e ∧
      ∀ i j : Fin n, (j : ℕ) = (i + 1) % n → e i ∈ H ∧ v i ∈ e i ∧ v j ∈ e i := by
  subst hq
  obtain ⟨H, h1, h2, h3, -, h5⟩ := OAMD.BergeCount.complete_shadow_a (F := F) r n hr
    (by zify; linarith)
  exact ⟨H, h1, h2, fun u v huv => (h3 u v huv).2, h5⟩

/-- Question 30 of arXiv:2505.12035v1: if its statement holds for `r = q + 3` with the constants `d0`
and `n0`, then `n0 > (r-2)² + 1`, and `n0 > 2(r-2)² - d0` when `d0 ≤ 2r - 7`. -/
example (F : Type) [Field F] [Fintype F] (q r d0 n0 : ℕ) (hq : Fintype.card F = q) (hr : r = q + 3)
    (h : ∀ n : ℕ, n0 ≤ n → ∀ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card ≤ r) →
      (∀ u v : Fin n, u ≠ v → (¬ ∃ e ∈ H, u ∈ e ∧ v ∈ e) →
        n + d0 ≤ (univ.filter fun w => u ≠ w ∧ ∃ e ∈ H, u ∈ e ∧ w ∈ e).card
               + (univ.filter fun w => v ≠ w ∧ ∃ e ∈ H, v ∈ e ∧ w ∈ e).card) →
      ∃ (v : Fin n → Fin n) (e : Fin n → Finset (Fin n)),
        Function.Injective v ∧ Function.Injective e ∧
        ∀ i j : Fin n, (j : ℕ) = (i + 1) % n → e i ∈ H ∧ v i ∈ e i ∧ v j ∈ e i) :
    (r - 2) ^ 2 + 1 < n0 ∧ (d0 + 7 ≤ 2 * r → 2 * (r - 2) ^ 2 - d0 < n0) := by
  subst hq
  have key := OAMD.BergeCount.question30_b (F := F) r d0 n0 hr fun n hn H h1 h2 =>
    h n hn H h1 fun u v huv hna => by
      have := h2 u v huv fun ha => hna ha.2
      simpa only [OAMD.BergeCount.deg, OAMD.BergeCount.Adj] using this
  exact ⟨key.1, fun hd => by have := key.2 hd; have := key.1; omega⟩

/-- Question 30 for `r = q + 2`: `n0 > r² - 3r + 4`, for every `d0`. -/
example (F : Type) [Field F] [Fintype F] (q r d0 n0 : ℕ) (hq : Fintype.card F = q) (hr : r = q + 2)
    (h : ∀ n : ℕ, n0 ≤ n → ∀ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card ≤ r) →
      (∀ u v : Fin n, u ≠ v → (¬ ∃ e ∈ H, u ∈ e ∧ v ∈ e) →
        n + d0 ≤ (univ.filter fun w => u ≠ w ∧ ∃ e ∈ H, u ∈ e ∧ w ∈ e).card
               + (univ.filter fun w => v ≠ w ∧ ∃ e ∈ H, v ∈ e ∧ w ∈ e).card) →
      ∃ (v : Fin n → Fin n) (e : Fin n → Finset (Fin n)),
        Function.Injective v ∧ Function.Injective e ∧
        ∀ i j : Fin n, (j : ℕ) = (i + 1) % n → e i ∈ H ∧ v i ∈ e i ∧ v j ∈ e i) :
    (r : ℤ) ^ 2 - 3 * r + 4 < n0 := by
  subst hq
  have key := OAMD.BergeCount.question30_a (F := F) r d0 n0 hr fun n hn H h1 h2 =>
    h n hn H h1 fun u v huv hna => by
      have := h2 u v huv fun ha => hna ha.2
      simpa only [OAMD.BergeCount.deg, OAMD.BergeCount.Adj] using this
  zify at key
  linarith

#print axioms OAMD.BergeCount.card_ge
#print axioms OAMD.BergeCount.card_ge_all
#print axioms OAMD.BergeCount.exact_three
#print axioms OAMD.BergeCount.few_edges
#print axioms OAMD.BergeCount.complete_shadow_b
#print axioms OAMD.BergeCount.complete_shadow_a
#print axioms OAMD.BergeCount.question30_b
#print axioms OAMD.BergeCount.question30_a
#print axioms OAMD.BergeCount.prime_range
#print axioms OAMD.BergeCount.sane
