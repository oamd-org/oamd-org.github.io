# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| Adjacent vertices, shadow degree, degree condition with a general bound, Hamiltonian Berge cycle (Section 1) | [OAMD.OreBerge.Adj](lean/Main.lean#L22) (line 22), [OAMD.OreBerge.deg](lean/Main.lean#L28) (line 28), [OAMD.OreBerge.Ore](lean/Main.lean#L31) (line 31), [OAMD.OreBerge.HamBerge](lean/Main.lean#L39) (line 39) |
| The conjecture with constant d in place of 1. For d = 1 it is Conjecture 7 of [1] | [OAMD.OreBerge.Claim](lean/Main.lean#L44) (line 44) |
| A Hamiltonian Berge cycle needs at least n edges (Section 4) | [OAMD.OreBerge.HamBerge.card_le](lean/Main.lean#L47) (line 47) |
| The four examples (Section 4) | [OAMD.OreBerge.H6](lean/Main.lean#L55) (line 55), [OAMD.OreBerge.H7](lean/Main.lean#L56) (line 56), [OAMD.OreBerge.H8](lean/Main.lean#L57) (line 57), [OAMD.OreBerge.H9](lean/Main.lean#L58) (line 58) |
| Their edges have size three, they have 4, 6, 7 and 8 edges, and they satisfy the degree condition | [OAMD.OreBerge.h6](lean/Main.lean#L61) (line 61), [OAMD.OreBerge.h7](lean/Main.lean#L62) (line 62), [OAMD.OreBerge.h8](lean/Main.lean#L63) (line 63), [OAMD.OreBerge.h9](lean/Main.lean#L64) (line 64) |
| Theorem 1. The cases n = 6 and n = 7 are due to [2] | [OAMD.OreBerge.counterexamples](lean/Main.lean#L70) (line 70) |
| The example on six vertices has four edges and all sums equal to n + 2 (Section 4) | [OAMD.OreBerge.six_vertices](lean/Main.lean#L88) (line 88) |
| The conjecture is false with d = 0, 1 and 2. For d = 0 this is Remark 1 of [1]. For d = 1 and d = 2 it was first shown in [2] | [OAMD.OreBerge.claim_false](lean/Main.lean#L82) (line 82) |
| Theorem 2, Step 1: if every edge has size at most three, the degrees sum to at most 6 times the number of edges | [OAMD.OreBerge.sum_deg_le](lean/Main.lean#L98) (line 98) |
| Theorem 2, Step 3: only p = 5, r = 4 remains | [OAMD.OreBerge.arith](lean/Main.lean#L118) (line 118) |
| Theorem 2, including the case n = 10 | [OAMD.OreBerge.card_ge](lean/Main.lean#L125) (line 125) |
| For n at least 6, a hypergraph with edges of size at most three that satisfies the degree condition can have fewer than n edges exactly when n is at most 9 | [OAMD.OreBerge.few_edges_iff](lean/Main.lean#L208) (line 208) |
| Check of the definitions: all triples on six vertices satisfy the degree condition and have a Hamiltonian Berge cycle | [OAMD.OreBerge.T6](lean/Main.lean#L220) (line 220), [OAMD.OreBerge.sane](lean/Main.lean#L224) (line 224) |

## How to read the formal statements

- The vertices are the numbers 0 to n−1. A hypergraph is a finite set of finite vertex sets, so its
  edges are different from each other. The condition "size at most three" also admits the empty set as
  an edge, which changes nothing in the theorems.
- `Ore H m` says that any two different non-adjacent vertices have shadow degrees with sum at least m. The
  conjecture uses m = n + 1.
- `HamBerge H` gives the vertices and edges of the cycle as two injective functions on 0, ..., n−1. The
  condition `(j : ℕ) = (i + 1) % n` says that j follows i in the cyclic order.
- `lean/Audit.lean` writes out the refutation for d = 1 and for d = 2, Theorem 1,
  Theorem 2 and the "exactly when" statement in basic terms, without the definitions of this study,
  and derives them from the declarations above.

## What Lean does not check

- That the formal definitions match the wording of [1]. AI systems compared them with the source. No human has.
- The descriptions of the examples as faces of an octahedron and as part of the Fano plane.
- The single shadow degrees, and that the least sums listed for n = 7, 8 and 9 are attained. `tests/check.py` computes them.
- That the six-vertex example has the same adjacent pairs as the one in [2], up to names.
- The remark in Section 2 that the bound on the size of the edges is needed.
- The random search for n = 10, 11 and 12. It is not exhaustive and proves nothing.
- Anything about whether the conjecture holds for n ≥ 10.
- Novelty, credit and the text itself.
