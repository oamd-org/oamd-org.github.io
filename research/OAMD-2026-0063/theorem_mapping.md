# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it. Throughout, G is a finite simple graph without induced four-cycles.

| Claim in the paper | Lean declaration |
|---|---|
| No induced four-cycle (Section 1), and the same condition as "the cycle on four vertices is not an induced subgraph" | [OAMD.CliqueTriangles.NoInducedC4](lean/Main.lean#L30) (line 30), [OAMD.CliqueTriangles.noInducedC4_iff](lean/Main.lean#L35) (line 35) |
| Neighbours of x in S, twice the number of edges in S, six times the number of triangles in S (Section 4) | [OAMD.CliqueTriangles.nb](lean/Main.lean#L92) (line 92), [OAMD.CliqueTriangles.D](lean/Main.lean#L98) (line 98), [OAMD.CliqueTriangles.Tr](lean/Main.lean#L101) (line 101) |
| Fact (F): common neighbours of two distinct non-adjacent vertices number at most ω | [OAMD.CliqueTriangles.codeg](lean/Main.lean#L128) (line 128) |
| Step 1: there is a subset of S without edges of size a with m ≤ a²ω | [OAMD.CliqueTriangles.exists_indep](lean/Main.lean#L139) (line 139) |
| Step 1: the sum over J, in the form 2 Σ d_S(x) + kω ≤ 2m + k²ω | [OAMD.CliqueTriangles.sum_bound](lean/Main.lean#L233) (line 233) |
| Lemma 1, for twice the number of edges | [OAMD.CliqueTriangles.edges_le](lean/Main.lean#L296) (line 296) |
| Lemma 2 | [OAMD.CliqueTriangles.sum_sq_le](lean/Main.lean#L365) (line 365) |
| Lemma 3, for six times the number of triangles, with u = ω^(1/4) and c = m^(1/4) | [OAMD.CliqueTriangles.tri_le](lean/Main.lean#L409) (line 409) |
| Step 4: each triangle has a vertex outside H or lies inside H | [OAMD.CliqueTriangles.split](lean/Main.lean#L495) (line 495) |
| Step 4: the two estimates and their sum | [OAMD.CliqueTriangles.main_aux](lean/Main.lean#L536) (line 536) |
| The sum of all degrees is 2E | [OAMD.CliqueTriangles.D_univ](lean/Main.lean#L593) (line 593) |
| Six times the number of triangles is at most the number of ordered triangles | [OAMD.CliqueTriangles.six_le_Tr](lean/Main.lean#L601) (line 601) |
| **Theorem 1**, T ≤ 9 ω^(3/4) n^(1/4) E | [OAMD.CliqueTriangles.triangles_le](lean/Main.lean#L647) (line 647), [audit_triangles](lean/Audit.lean#L57) (Audit, line 57) |
| Theorem 1 without roots, T⁴ ≤ 6561 ω³ n E⁴ | [OAMD.CliqueTriangles.triangles_pow_le](lean/Main.lean#L687) (line 687), [audit_triangles_pow](lean/Audit.lean#L65) (Audit, line 65) |
| Definitions of ε, τ and κ for n ≥ 3 (Section 1) | [OAMD.CliqueTriangles.eps](lean/Main.lean#L702) (line 702), [OAMD.CliqueTriangles.tau](lean/Main.lean#L706) (line 706), [OAMD.CliqueTriangles.kap](lean/Main.lean#L710) (line 710) |
| **Theorem 1 for densities**, n ≥ 3, τ ≤ 27 κ^(3/4) ε n/(n−2) | [OAMD.CliqueTriangles.density_le](lean/Main.lean#L730) (line 730), [audit_densities](lean/Audit.lean#L72) (Audit, line 72) |
| Corollary 2, lower end: τ ≤ 81 κ^(3/4) ε for n ≥ 3 | [OAMD.CliqueTriangles.admissible](lean/Main.lean#L757) (line 757), [audit_densities](lean/Audit.lean#L72) (Audit, line 72) |
| **Corollary 3** for E > 0 and t = 3T/E, a clique with at least t^(4/3) / (81 n^(1/3)) vertices | [OAMD.CliqueTriangles.clique_ge](lean/Main.lean#L768) (line 768), [audit_clique](lean/Audit.lean#L83) (Audit, line 83) |

## How to read the formal statements

- The theorems are about every simple graph without an induced four-cycle on a finite vertex type `V`. `Fintype.card V` is n, `G.edgeSet.ncard` is E, `(G.cliqueSet 3).ncard`
  is T, and `G.cliqueNum` is ω. The powers 3/4, 1/4, 4/3 and 1/3 are real powers.
- `NoInducedC4` says: whenever a, b, c, d form a four-cycle with a ≠ c and b ≠ d, then a and c are adjacent or b and d are adjacent.
- The steps of the proof use whole-number counts. `D G S` is the sum of the degrees inside S, which is 2e(S), and `Tr G S` counts ordered triangles, which is 6t(S).
  So Lemma 1 appears with the constant 3 and Lemma 3 with the constant 36. For the whole vertex set Lean proves D = 2E and 6T ≤ Tr. The inequality suffices for the proof.
- The densities need n ≥ 3. Corollary 3 needs at least one edge.
- `Audit.lean` spells out four-cycles, cliques, the clique number, triangles and densities without the definitions of this study, and derives its statements from the
  theorems above.

## What Lean does not check

- That the formal statements match the text. An AI session compared them.
- The upper end 4/5 in Corollary 2. It is Corollary 3 of OAMD-2026-0015.
- The comparisons at the end of Section 2 and the worked example in Section 3. The program `tests/check.py` checks their numbers.
- Section 5, on why the proof stops at 3/4.
- The remarks in Section 6: the short derivation from the theorem of Gyárfás, Hubenko and Solymosi, the order bound for each fixed clique bound from the edge estimates of Fox and coauthors and of Loh and coauthors, the constant 5 that follows from Holmsen's theorem, and the better constants found by separate AI sessions.
- Credit and the text itself.
