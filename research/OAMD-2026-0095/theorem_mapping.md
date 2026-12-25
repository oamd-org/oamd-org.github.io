# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| Adjacent vertices, shadow degree, the degree condition with a general bound, Hamiltonian Berge cycle (Section 1) | [OAMD.BergeCount.Adj](lean/Main.lean#L28) (line 28), [OAMD.BergeCount.deg](lean/Main.lean#L34) (line 34), [OAMD.BergeCount.Ore](lean/Main.lean#L37) (line 37), [OAMD.BergeCount.HamBerge](lean/Main.lean#L45) (line 45) |
| A Hamiltonian Berge cycle needs at least n edges | [OAMD.BergeCount.HamBerge.card_le](lean/Main.lean#L50) (line 50) |
| Some [r]-graph on n vertices has the condition with n + d and fewer than n edges. N_d(r) is the largest such n | [OAMD.BergeCount.Few](lean/Main.lean#L182) (line 182) |
| Theorem 1, Step 1: the number k(v), d(v) ≤ (r−1)k(v), the sum of the k(v) is at most r times the number of edges | [OAMD.BergeCount.num](lean/Main.lean#L61) (line 61), [OAMD.BergeCount.deg_le](lean/Main.lean#L64) (line 64), [OAMD.BergeCount.sum_num_le](lean/Main.lean#L77) (line 77) |
| Theorem 1, the inequality of Steps 2 and 4 | [OAMD.BergeCount.arith](lean/Main.lean#L88) (line 88) |
| **Theorem 1, first sentence** | [OAMD.BergeCount.card_ge](lean/Main.lean#L108) (line 108) |
| **Theorem 1, second sentence** (n ≥ 2r(r−1), every d) | [OAMD.BergeCount.card_ge_all](lean/Main.lean#L172) (line 172) |
| Points and twins, lines, incidence, any two points lie on a common line (Section 5, Steps 1 to 3) | [OAMD.BergeCount.Pt](lean/Main.lean#L326) (line 326), [OAMD.BergeCount.Ln](lean/Main.lean#L329) (line 329), [OAMD.BergeCount.On](lean/Main.lean#L334) (line 334), [OAMD.BergeCount.aff](lean/Main.lean#L349) (line 349), [OAMD.BergeCount.cover](lean/Main.lean#L357) (line 357) |
| At most two points of S on a line, and at most q + 3 points in a block | [OAMD.BergeCount.parabola](lean/Main.lean#L387) (line 387), [OAMD.BergeCount.size](lean/Main.lean#L400) (line 400) |
| The version with one twin only, and at most q + 2 points in a block | [OAMD.BergeCount.small](lean/Main.lean#L479) (line 479), [OAMD.BergeCount.small_size](lean/Main.lean#L486) (line 486) |
| Two copies that share points: number of vertices, edges and least degree (Section 5, Steps 4 and 5) | [OAMD.BergeCount.glue](lean/Main.lean#L216) (line 216) |
| One copy: all pairs adjacent | [OAMD.BergeCount.single](lean/Main.lean#L296) (line 296) |
| **Theorem 2** for a finite field with q elements, with the number of edges < n | [OAMD.BergeCount.few_edges](lean/Main.lean#L438) (line 438) |
| **Theorem 3 (a)** for a finite field with q elements, with the number of edges < n | [OAMD.BergeCount.complete_shadow_a](lean/Main.lean#L520) (line 520) |
| **Theorem 3 (b)** for a finite field with q elements, with the number of edges < n | [OAMD.BergeCount.complete_shadow_b](lean/Main.lean#L462) (line 462) |
| Corollary 4 (a), upper bound | [OAMD.BergeCount.Few.le](lean/Main.lean#L186) (line 186) |
| Corollary 4 (a), both bounds for prime r − 3 | [OAMD.BergeCount.prime_range](lean/Main.lean#L564) (line 564) |
| Corollary 4 (d) and its two examples | [OAMD.BergeCount.exact_three](lean/Main.lean#L201) (line 201), [OAMD.BergeCount.H10](lean/Main.lean#L193) (line 193), [OAMD.BergeCount.H9](lean/Main.lean#L197) (line 197) |
| What the examples say about n₀(r) in Question 30, for r = q + 3 and for r = q + 2 | [OAMD.BergeCount.question30_b](lean/Main.lean#L536) (line 536), [OAMD.BergeCount.question30_a](lean/Main.lean#L553) (line 553) |
| Check of the definitions: all triples on six vertices satisfy the condition with n + 1 and have a Hamiltonian Berge cycle | [OAMD.BergeCount.T6](lean/Main.lean#L576) (line 576), [OAMD.BergeCount.sane](lean/Main.lean#L580) (line 580) |

## How to read the formal statements

- The vertices are the numbers 0 to n−1. A hypergraph is a finite set of finite vertex sets, so its edges are different from each other. The condition
  "size at most r" also admits the empty set as an edge, which changes nothing in the theorems.
- `Ore H m` says that any two different non-adjacent vertices have shadow degrees with sum at least m. Condition (O_d) is the case m = n + d.
- Differences are avoided in Lean, because natural numbers cannot be negative. In `card_ge` the hypotheses d ≤ 2r − 3 and n > (r−1)(2r−1) − d appear as d + 3 ≤ 2r and
  (r−1)(2r−1) < n + d. In `few_edges` d ≤ 2r − 7 and n = 2(r−2)² − d appear as d + 7 ≤ 2r and n + d = 2(r−2)². In `complete_shadow_a` n = r² − 3r + 4 appears as n + 3r = r² + 4.
- In `few_edges`, `complete_shadow_b` and `complete_shadow_a` the number q is the number of elements of a finite field F. In `prime_range` F is the field of the numbers modulo a prime.
- `HamBerge H` gives the vertices and edges of the cycle as two injective functions on 0, ..., n−1. The condition `(j : ℕ) = (i + 1) % n` says that j follows i in the cyclic order.
- `lean/Audit.lean` writes out Theorems 1, 2 and 3, Corollary 4 (d) and the two statements on Question 30 in basic terms, without the definitions of this study, and derives them
  from the declarations above.
- Lean covers the sharper bound in the first sentence of Theorem 1: `card_ge` states and proves it for all r ≥ 2 and 0 ≤ d ≤ 2r − 3. This matters because the session that made the blind check also
  found this bound and its proof.

## What Lean does not check

- That a field with q elements exists for every prime power q. This is a textbook fact.
- The numbers of edges 2(q² + q + 1), q² + q + 1 and n − 1 in Theorems 2 and 3. Lean states only that there are fewer than n edges.
- Corollary 4 (b) and (c), the step from r′ to a larger r, and the prime number theorem.
- That N_d(r) exists as a largest number, except for r = 3 and d = 0, 1. For other r Lean has the bounds and not a definition of N_d(r).
- The worked example and the remarks in Section 7. `tests/check.py` computes the worked example, the examples for even q and Construction 31 for small k = r.
- That the formal definitions match the wording of [1]. AI systems compared them with the source. No human has.
- Novelty, credit and the text itself.
