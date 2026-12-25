# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| The five coordinates, the weights and the three equations (3) (Section 3) | [OAMD.TriangleDensity.Pt](lean/Main.lean#L30) (line 30), [OAMD.TriangleDensity.lam](lean/Main.lean#L40) (line 40), [OAMD.TriangleDensity.R](lean/Main.lean#L43) (line 43) |
| No weight is zero, and the weights add up to zero (Section 3) | [OAMD.TriangleDensity.lam_ne](lean/Main.lean#L48) (line 48), [OAMD.TriangleDensity.lam_sum](lean/Main.lean#L53) (line 53) |
| The graph (Section 3) | [OAMD.TriangleDensity.Vtx](lean/Main.lean#L156) (line 156), [OAMD.TriangleDensity.Gr](lean/Main.lean#L159) (line 159) |
| Given u, a′ and c′ there is exactly one u′ (first half of fact (4)) | [OAMD.TriangleDensity.R_nxt](lean/Main.lean#L246) (line 246), [OAMD.TriangleDensity.eq_nxt](lean/Main.lean#L248) (line 248) |
| Step 1: at most one common neighbour of a neighbouring type | [OAMD.TriangleDensity.no_square](lean/Main.lean#L57) (line 57) |
| Step 2: if u → v and v → w and the third first equation hold, then w → u | [OAMD.TriangleDensity.close](lean/Main.lean#L252) (line 252) |
| Step 3: common neighbours of the two different types are adjacent | [OAMD.TriangleDensity.link](lean/Main.lean#L122) (line 122) |
| Steps 1 and 3 combined: common neighbours of two different vertices of one type are pairwise adjacent | [OAMD.TriangleDensity.common](lean/Main.lean#L176) (line 176) |
| Step 4: no induced four-cycle | [OAMD.TriangleDensity.no_c4](lean/Main.lean#L217) (line 217), [OAMD.TriangleDensity.c4_free](lean/Main.lean#L225) (line 225) |
| Step 5: 3q⁷ edges | [OAMD.TriangleDensity.card_edges](lean/Main.lean#L308) (line 308) |
| Step 5: q⁸ triangles | [OAMD.TriangleDensity.card_triangles](lean/Main.lean#L408) (line 408) |
| Step 5: clique number 3 | [OAMD.TriangleDensity.cliqueNum_eq](lean/Main.lean#L413) (line 413) |
| Definitions of ε, τ and κ (Section 1) | [OAMD.TriangleDensity.eps](lean/Main.lean#L428) (line 428), [OAMD.TriangleDensity.tau](lean/Main.lean#L432) (line 432), [OAMD.TriangleDensity.kap](lean/Main.lean#L436) (line 436) |
| Theorem 1: no induced four-cycle, clique number 3, and the counts | [OAMD.TriangleDensity.exact_family](lean/Main.lean#L441) (line 441), [audit_family](lean/Audit.lean#L93) (Audit, line 93) |
| Theorem 1: κ = q⁻⁵ and τ = q ε / (3q⁵ − 2) | [OAMD.TriangleDensity.family_densities](lean/Main.lean#L477) (line 477) |
| Corollary 2: (1) fails for every q ≥ 9 | [OAMD.TriangleDensity.bound_fails](lean/Main.lean#L501) (line 501) |
| Question 4 has a negative answer, q = 11 with 483153 vertices | [OAMD.TriangleDensity.upper_bound_fails](lean/Main.lean#L525) (line 525), [audit_question_four](lean/Audit.lean#L103) (Audit, line 103) |
| Corollary 3: no constant C works | [OAMD.TriangleDensity.no_linear_bound](lean/Main.lean#L566) (line 566), [audit_no_constant](lean/Audit.lean#L119) (Audit, line 119) |
| Corollary 3: τ > κ^(4/5) ε / 3 with κ as small as we like, written as κ⁴ε⁵ < 243 τ⁵ | [OAMD.TriangleDensity.power_lower](lean/Main.lean#L536) (line 536) |
| Check of the definitions: all three densities of a complete graph are 1 | [OAMD.TriangleDensity.complete_graph](lean/Main.lean#L593) (line 593) |

## How to read the formal statements

- The graph is defined over any field `K`. The main theorems assume that `K` is finite and that
  `2 ≠ 0` in `K`, and `Nat.card K` is the number q of its elements. The results for `q = 11` and those in
  Corollary 3 use the field `ZMod p` for a prime p.
- "No induced four-cycle" is expressed in `Main.lean` as: there is no embedding of the cycle graph on four
  vertices as an induced subgraph. `Audit.lean` says it directly: whenever a, b, c, d form a four-cycle
  with a ≠ c and b ≠ d, then a and c are adjacent or b and d are adjacent.
- `ncard` counts the elements of a finite set. Edges are unordered pairs, and triangles are sets of
  three vertices.
- `bound_fails` and `upper_bound_fails` state (1) after multiplication by its denominator. In
  `Audit.lean` the statement for `q = 11` has the denominator, as in the source.
- `Audit.lean` spells out the clique number, the densities, the triangles and the four-cycles without
  the definitions of this study, and derives its three statements from the theorems above.

## What Lean does not check

- That the formal statements match the wording of the source. AI systems compared them by reading both. No human has.
- Inequality (2) and the plain-language reading of the bound.
- That every single edge lies in exactly q triangles. Lean checks the total number.
- That a field with q elements exists for every odd prime power q. This is a standard fact.
- The second half of fact (4), Step 2 as a statement about all three pairs of arrows, the inequality τ > κ^(4/5) ε / 3 for every G_q (Lean has it for arbitrarily large primes q), and the last sentence of Corollary 3 about the exponents α. They are proved in the text.
- The worked example in Section 4 and the decimal numbers in Section 6. The program `tests/check.py`
  checks them.
- Section 7, including the argument from known theorems on simplicial complexes and buildings, and everything in Section 8. This
  includes the statement about 3-Leray complexes, the upper estimates, the remark on maximal cliques, the
  graphs with s copies of each vertex and the remarks on gluing and on the bound for cliques. The program checks the claim for s ≥ 4 in exact arithmetic.
- Novelty, credit and the text itself.
