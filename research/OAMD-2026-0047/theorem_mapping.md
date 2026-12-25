# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| S resolves the vertices of G (Section 1) | [OAMD.ResolvingTime.Resolves](lean/Main.lean#L67) (line 67) |
| S resolves the edges of G (Section 1) | [OAMD.ResolvingTime.EResolves](lean/Main.lean#L2400) (line 2400) |
| P(M > t), the variance, vertex version (Sections 1, 11) | [OAMD.ResolvingTime.surv](lean/Main.lean#L77) (line 77), [OAMD.ResolvingTime.variance](lean/Main.lean#L110) (line 110) |
| The same for an arbitrary family of sets, and the variance in the edge version | [OAMD.ResolvingTime.survP](lean/Main.lean#L1644) (line 1644), [OAMD.ResolvingTime.varP](lean/Main.lean#L1648) (line 1648), [OAMD.ResolvingTime.varianceE](lean/Main.lean#L2704) (line 2704) |
| Both series converge | [OAMD.ResolvingTime.summable_surv](lean/Main.lean#L114) (line 114), [OAMD.ResolvingTime.summable_survP](lean/Main.lean#L1685) (line 1685) |
| **Theorem 1**, all three cases, with the equality statements | [OAMD.ResolvingTime.min_variance_vertices](lean/Main.lean#L2376) (line 2376); restated in [Audit.vertices](lean/Audit.lean#L77) (line 77) |
| Theorem 1, odd n, together with strictness of the bound n/(n−1)² for all other graphs | [OAMD.ResolvingTime.min_variance](lean/Main.lean#L797) (line 797) |
| Theorem 1, even n | [OAMD.ResolvingTime.min_variance_even](lean/Main.lean#L2276) (line 2276) |
| **Theorem 2**, all three cases, with the equality statements | [OAMD.ResolvingTime.min_variance_edges](lean/Main.lean#L2757) (line 2757); restated in [Audit.edges](lean/Audit.lean#L86) (line 86) |
| **Theorem 3**, number of ordered bad pairs at least 2(n−3) | [OAMD.ResolvingTime.badPairs_ge](lean/Main.lean#L1556) (line 1556); restated in [Audit.many_bad_pairs](lean/Audit.lean#L97) (line 97) |
| Splitting off the first waiting time (Section 4), as an identity between series | [OAMD.ResolvingTime.var_split](lean/Main.lean#L153) (line 153) |
| Lemma 4, for every upward closed family with at least one bad pair | [OAMD.ResolvingTime.varP_pairs](lean/Main.lean#L1848) (line 1848) |
| Lemma 5, the part p > p₀ | [OAMD.ResolvingTime.varP_ge_even](lean/Main.lean#L2016) (line 2016) |
| The path: value of the variance, and a graph with a resolving vertex is a path (Section 5) | [OAMD.ResolvingTime.var_path](lean/Main.lean#L2201) (line 2201) |
| The even cycle: bad pairs, triples, value of the variance (Section 5) | [OAMD.ResolvingTime.cyc_badPairs](lean/Main.lean#L2127) (line 2127), [OAMD.ResolvingTime.cyc_triples](lean/Main.lean#L2096) (line 2096), [OAMD.ResolvingTime.var_even_cycle](lean/Main.lean#L2175) (line 2175) |
| A graph without bad pairs has no vertex of degree three (end of Section 6) | [OAMD.ResolvingTime.deg2_of_pairs](lean/Main.lean#L510) (line 510) |
| A connected graph in which every vertex has exactly two neighbours is a cycle (Section 6) | [OAMD.ResolvingTime.exists_cycle_iso](lean/Main.lean#L736) (line 736) |
| Exceptional vertices (Section 7) | [OAMD.ResolvingTime.Exc](lean/Main.lean#L879) (line 879) |
| Step 2: four neighbours | [OAMD.ResolvingTime.no_exc_of_four](lean/Main.lean#L1534) (line 1534) |
| Facts (F1), (F2) | [OAMD.ResolvingTime.Exc.coord](lean/Main.lean#L894) (line 894), [OAMD.ResolvingTime.Exc.good](lean/Main.lean#L886) (line 886) |
| Facts (F3), (F4), (F5) | [OAMD.ResolvingTime.Exc.nbrV](lean/Main.lean#L940) (line 940), [OAMD.ResolvingTime.Exc.nbrV'](lean/Main.lean#L957) (line 957), [OAMD.ResolvingTime.Exc.nxtW](lean/Main.lean#L971) (line 971) |
| Step 4: near neighbours differ | [OAMD.ResolvingTime.near_ne](lean/Main.lean#L1035) (line 1035) |
| Step 5 | [OAMD.ResolvingTime.caseA](lean/Main.lean#L1163) (line 1163), with the induction of Case 2c in [OAMD.ResolvingTime.claimS](lean/Main.lean#L1094) (line 1094) |
| Step 6 | [OAMD.ResolvingTime.caseB](lean/Main.lean#L1341) (line 1341) |
| At most two exceptional vertices | [OAMD.ResolvingTime.no_three](lean/Main.lean#L1512) (line 1512) |
| Paths and cycles have the same resolving sets in both versions (Section 9) | [OAMD.ResolvingTime.path_edges](lean/Main.lean#L2488) (line 2488), [OAMD.ResolvingTime.cyc_edges](lean/Main.lean#L2636) (line 2636) |
| A vertex of degree three spoils n−1 pairs in the edge version (Section 9) | [OAMD.ResolvingTime.badE_ge](lean/Main.lean#L2450) (line 2450) |
| The graphs of Proposition 6 | [OAMD.ResolvingTime.Gr](lean/Main.lean#L2937) (line 2937) |
| The two bounds for P(M > t) in Section 10 | [OAMD.ResolvingTime.surv_Gr_le](lean/Main.lean#L3462) (line 3462), [OAMD.ResolvingTime.le_surv_Gr](lean/Main.lean#L3524) (line 3524) |
| **Proposition 6** | [OAMD.ResolvingTime.complete_graph_not_maximal](lean/Main.lean#L3623) (line 3623); consequence for arbitrarily large n in [Audit.complete_graph_not_maximal](lean/Audit.lean#L136) (line 136) |
| The exact variance for the complete graph (Section 10) | [OAMD.ResolvingTime.variance_top_eq](lean/Main.lean#L3636) (line 3636) |
| Check of the definitions: the values 2/3, 5/16 and 6/25 for the path on 4 and the cycles on 5 and 12 vertices | [Audit.small_values](lean/Audit.lean#L122) (line 122) |

## How to read the formal statements

- Graphs are Mathlib's simple graphs on a finite type with n elements, and `dist` is Mathlib's graph
  distance. The path and the cycle are Mathlib's `pathGraph n` and `cycleGraph n`. "Only for the cycle"
  is stated as: the variance equals the bound if and only if G is isomorphic to `cycleGraph n`.
- P(M > t) is defined as the number of sequences of t vertices whose entries do not resolve G, divided
  by n^t. The variance is the sum of (2t+1)·P(M > t) over t ≥ 0, minus the square of the sum of P(M > t).
- `badPairs` counts ordered pairs, so it is twice the number of bad pairs in the paper.
- `var_split` and `varP_pairs` work with these series. They replace the argument with independent waiting
  times in Section 4.
- `lean/Audit.lean` restates Theorems 1, 2 and 3 and a consequence of Proposition 6 in basic terms, without the definitions
  of `lean/Main.lean`, and derives them from the declarations above.

## What Lean does not check

- That the formal definitions match the wording of the source. AI systems compared them with the source.
  No human has.
- That the two series give the usual variance of a random variable. This is a standard fact.
- The shorter proof for even n ≥ 6 in Section 6, with its bound (n+2)(n−4)/12.
- The orders n ≤ 3.
- The intermediate steps of the worked example and the table in Section 3. The program `tests/check.py` confirms the table.
- That n−3 is attained for n = 4, 5, 6 but not for n = 7, 8, 9 (Section 8), and that the complete graph and the star are the
  only maximisers for 4 ≤ n ≤ 9 in the vertex version (Section 10). These come from exhaustive computation with
  `tests/exhaustive.c`.
- The bound n/(n−1)² + 2n/(n−2)² for the other graphs in Section 9. Lean proves that their variance is larger than 2n/(n−2)²,
  which is enough for Theorem 2.
- The star, the statements about large n, the simulation, and everything quoted from Stone's manuscript in Section 10.
- Novelty, credit and the text itself.
