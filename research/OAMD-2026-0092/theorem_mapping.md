# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| Symmetric doubly stochastic matrix, similar matrices, DS in Δₙˢ (Section 1) | [DSGraph.SDS](lean/Main.lean#L50) (line 50), [DSGraph.Similar](lean/Main.lean#L47) (line 47), [DSGraph.MatrixDS](lean/Main.lean#L53) (line 53) |
| Vertex, irreducible matrix, the matrix Cₙ, the segments of Conjecture 5.1 (Section 1) | [DSGraph.IsVertex](lean/Main.lean#L998) (line 998), [DSGraph.Irred](lean/Main.lean#L1002) (line 1002), [DSGraph.Cn](lean/Main.lean#L1005) (line 1005), [DSGraph.OnSegments](lean/Main.lean#L1009) (line 1009) |
| A matrix with all the claims of Theorem 1 | [DSGraph.IrreducibleCounterexample](lean/Main.lean#L1014) (line 1014) |
| Formula (1) of Section 4: αJ + βI + γwwᵀ (γ is negative here) | [DSGraph.Fam](lean/Main.lean#L501) (line 501) |
| Step 1: nonnegative with row sums 1, trace | [DSGraph.fam_SDS](lean/Main.lean#L1017) (line 1017), [DSGraph.fam_trace](lean/Main.lean#L1028) (line 1028) |
| Step 2: every B has the form (2) | [DSGraph.transfer](lean/Main.lean#L521) (line 521), [DSGraph.sq_sum_zero](lean/Main.lean#L503) (line 503), [DSGraph.sq_sum](lean/Main.lean#L511) (line 511) |
| Step 3: odd order, every uᵢ is 0, 1 or −1, and how often | [DSGraph.odd_half](lean/Main.lean#L709) (line 709), [DSGraph.odd_vals](lean/Main.lean#L735) (line 735), [DSGraph.odd_counts](lean/Main.lean#L751) (line 751) |
| Step 4: even order, the claim, T = 0, and how often each value occurs | [DSGraph.even_pt](lean/Main.lean#L802) (line 802), [DSGraph.even_vals](lean/Main.lean#L812) (line 812), [DSGraph.even_counts](lean/Main.lean#L898) (line 898) |
| The same values equally often: the same vector up to the order | [DSGraph.perm_of_card](lean/Main.lean#L691) (line 691), [DSGraph.fam_perm](lean/Main.lean#L702) (line 702) |
| A is DS in Δₙˢ (Steps 2 to 4) | [DSGraph.odd_DS](lean/Main.lean#L775) (line 775), [DSGraph.even_DS](lean/Main.lean#L955) (line 955) |
| Step 5: the test for vertices | [DSGraph.not_vertex_of_four](lean/Main.lean#L1035) (line 1035) |
| Step 6: the segments | [DSGraph.off_segments](lean/Main.lean#L1100) (line 1100), [DSGraph.fam_off](lean/Main.lean#L1137) (line 1137) |
| **Theorem 1(a)**, odd n ≥ 5 and 0 < t ≤ 1/n | [DSGraph.odd_family](lean/Main.lean#L1150) (line 1150), [Audit.odd_order](lean/Audit.lean#L151) (line 151) |
| **Theorem 1(b)**, even n ≥ 4 and ρ > n − 2 | [DSGraph.even_family](lean/Main.lean#L1190) (line 1190), [Audit.even_order](lean/Audit.lean#L187) (line 187) |
| **An irreducible counterexample for every n ≥ 4** | [DSGraph.every_order](lean/Main.lean#L1249) (line 1249), [Audit.every_order](lean/Audit.lean#L139) (line 139) |
| The printed matrices of order four and five | [DSGraph.A4_counterexample](lean/Main.lean#L1343) (line 1343), [DSGraph.A5_counterexample](lean/Main.lean#L1364) (line 1364), [Audit.order_four](lean/Audit.lean#L248) (line 248), [Audit.order_five](lean/Audit.lean#L251) (line 251) |
| Adjacency matrix, DS graph (Section 1) | [DSGraph.adj](lean/Main.lean#L44) (line 44), [DSGraph.GraphDS](lean/Main.lean#L65) (line 65) |
| The complete multipartite graph with m parts of size r (Section 5) | [DSGraph.K](lean/Main.lean#L57) (line 57) |
| It is k-regular with k = r(m − 1), and connected | [DSGraph.K_regular](lean/Main.lean#L455) (line 455), [DSGraph.K_diam](lean/Main.lean#L467) (line 467), [DSGraph.K_connected](lean/Main.lean#L476) (line 476) |
| It is DS (Section 5) | [DSGraph.K_sq](lean/Main.lean#L393) (line 393), [DSGraph.key](lean/Main.lean#L254) (line 254), [DSGraph.iso_of_key](lean/Main.lean#L327) (line 327), [DSGraph.K_graphDS](lean/Main.lean#L409) (line 409) |
| The matrices Q, W and B = WNWᵀ for Q = (2/m)J − I (Section 5) | [DSGraph.Q](lean/Main.lean#L75) (line 75), [DSGraph.T](lean/Main.lean#L78) (line 78), [DSGraph.W](lean/Main.lean#L105) (line 105), [DSGraph.W_sq](lean/Main.lean#L120) (line 120), [DSGraph.N](lean/Main.lean#L130) (line 130), [DSGraph.B](lean/Main.lean#L134) (line 134), [DSGraph.B_apply](lean/Main.lean#L141) (line 141) |
| B is symmetric doubly stochastic and similar to N, and N is not DS in Δₙˢ | [DSGraph.B_SDS](lean/Main.lean#L180) (line 180), [DSGraph.N_similar_B](lean/Main.lean#L214) (line 214), [DSGraph.N_not_MatrixDS](lean/Main.lean#L216) (line 216) |
| **Theorem 2 without its last sentence**. The statement in `Main.lean` is about this graph, `K m r`. The one in `Audit.lean` says only that there is a graph with these properties | [DSGraph.question_one_negative](lean/Main.lean#L487) (line 487), [Audit.question_one](lean/Audit.lean#L81) (line 81) |

## How to read the formal statements

- `Similar A B` says that B = XAY for real matrices X and Y with XY = YX = 1. For symmetric matrices this is the same as having the same spectrum. That step is not in Lean.
- `MatrixDS A` says: every symmetric doubly stochastic matrix that is similar to A is A with renamed places. `GraphDS G` says: every graph on the same vertex set whose adjacency matrix is similar to that of G is isomorphic to G.
- `IsVertex P` says that P is symmetric doubly stochastic and is not the midpoint of two different symmetric doubly stochastic matrices.
- `Irred A` says: for every set of places that is neither empty nor everything, some entry between the set and the rest is not 0.
- `OnSegments A` says: there are a real u with 0 ≤ u ≤ 1 and, for the second and third kind of segment, a vertex P such that A = uI + (1 − u)Cₙ, A = uI + (1 − u)P or A = uCₙ + (1 − u)P.
- `odd_family` and `even_family` hold on every finite set of places. The vector w is described by its values, its sum and its sum of squares. `Audit.odd_order` and `Audit.even_order` give the matrices with explicit entries.
  In the first, `none` is the place with w = 0, and the pair (b, k) is place k in the set with the sign b.
- In `K m r` the vertices are the pairs (a, i) with a in {0, …, m − 1} and i in {0, …, r − 1}. Two pairs are adjacent if their first entries differ. `question_one_negative` holds for all natural numbers m ≥ 3 and r ≥ 2.
- The definition of DS is not empty and not always true: `K_graphDS` and `every_order` give objects that have the property, and `N_not_MatrixDS` gives matrices that do not.
- `lean/Audit.lean` restates the results with its own definitions, written with entries and sums, and derives them from the declarations above. It also prints the axioms used.

## What Lean does not check: written proofs only

- That 4 is the least order in Theorem 1. For n = 3 this is Theorem 3.7 of the source.
- The remark at the end of Section 4, on 1 < ρ ≤ (n − 2)/2.
- That all entries off the diagonal are positive for t < 1/n in Theorem 1(a).
- The last sentence of Theorem 2, that there are uncountably many matrices with this spectrum, no two of them permutation similar.
- Theorem 3, both parts, and Theorem 4.
- That symmetric matrices with the same spectrum are similar, and the spectra printed in the text.
- The explanations in Section 3, and the octahedron and hexagon example in Section 5. The program `tests/check.py` checks the printed matrices with exact arithmetic and some angles in floating point.
- That the formal definitions match those of the source. An AI system compared them. No human has.
- Every statement about the work of others, novelty, credit and the text itself.
