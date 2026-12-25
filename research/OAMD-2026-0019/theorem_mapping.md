# What Lean checks

Each row gives a claim of the text and the Lean declarations that state or prove it.

| Claim in the text | Lean declaration |
|---|---|
| Definitions of edge size, crossing, copy, saturated, division without crossing edges, connected (Section 1) | [OAMD.Profile.Uniform](lean/Main.lean#L32) (line 32), [OAMD.Profile.Cross](lean/Main.lean#L33) (line 33), [OAMD.Profile.Copy](lean/Main.lean#L34) (line 34), [OAMD.Profile.Sat](lean/Main.lean#L36) (line 36), [OAMD.Profile.Closed](lean/Main.lean#L38) (line 38), [OAMD.Profile.Connected](lean/Main.lean#L221) (line 221) |
| A disconnected host with an edge, of order at most n | [OAMD.Profile.Host](lean/Main.lean#L299) (line 299) |
| All degrees are at least D | [OAMD.Profile.MinDeg](lean/Main.lean#L2685) (line 2685) |
| Exceptional degrees and the number M(r) (Section 2) | [OAMD.Profile.Saves](lean/Main.lean#L3786) (line 3786), [OAMD.Profile.reach](lean/Main.lean#L2861) (line 2861) |
| Part (a): orders that occur, largest finite m(H), bound for all connected patterns with degrees at least D | [OAMD.Profile.degree_threshold](lean/Main.lean#L3853) (line 3853) |
| The case r ≥ 4 and 3 ≤ D ≤ r of part (a) | [OAMD.Profile.middle_degrees](lean/Main.lean#L3890) (line 3890) |
| Part (b) | [OAMD.Profile.uniformity_three](lean/Main.lean#L3907) (line 3907) |
| Part (d): m(H) = h for a connected pattern with a vertex of degree one and h > r ≥ 2 | [OAMD.Profile.leaf_exact](lean/Main.lean#L3821) (line 3821) |
| Lemma 1 | [OAMD.Profile.split_size](lean/Main.lean#L2731) (line 2731) |
| Lemma 2: criterion, formula with a window of split sizes, and the bound 2h−2s | [OAMD.Profile.existence](lean/Main.lean#L422) (line 422), [OAMD.Profile.sharp](lean/Main.lean#L408) (line 408), [OAMD.Profile.ceiling_degree](lean/Main.lean#L2752) (line 2752) |
| Lemma 3: bags and link counts, in the form of counting identities | [OAMD.Profile.local_edges](lean/Main.lean#L2768) (line 2768), [OAMD.Profile.group_total](lean/Main.lean#L1048) (line 1048), [OAMD.Profile.incidence_identity](lean/Main.lean#L1141) (line 1141) |
| Lemma 3, item 4: leaf bags have at least s vertices | [OAMD.Profile.leaf_size](lean/Main.lean#L2786) (line 2786) |
| Lemma 4 for D ≥ 3 | [OAMD.Profile.middle_size](lean/Main.lean#L2804) (line 2804) |
| Section 6: counting types and links | [OAMD.Profile.split_selection](lean/Main.lean#L1611) (line 1611), [OAMD.Count.type_cap](lean/Main.lean#L1839) (line 1839), [OAMD.Profile.endpoint_degree](lean/Main.lean#L2865) (line 2865) |
| Section 6 and the conclusion of Section 7 for D ≥ 3 | [OAMD.Profile.lower_tight](lean/Main.lean#L2973) (line 2973) |
| The same for D = 2, with the proof of OAMD-2026-0003 | [OAMD.Profile.host_endpoint](lean/Main.lean#L1968) (line 1968), [OAMD.Profile.degree_lower](lean/Main.lean#L3826) (line 3826) |
| Section 7: the shape of the two joining edges | [OAMD.Profile.pair_core](lean/Main.lean#L2899) (line 2899) |
| Section 7: each pair is provided once, facts (iii) and (iv) | [OAMD.Weights.rigid_sums](lean/Main.lean#L2476) (line 2476) |
| Lemma 5, last step (sums 1, 3, 5, 7 without 2) | [OAMD.Weights.no_seven](lean/Main.lean#L2505) (line 2505) |
| Lemma 5 | [OAMD.Weights.weight_bound](lean/Main.lean#L2567) (line 2567) |
| Section 8: orders at least ds | [OAMD.Profile.binary_degree](lean/Main.lean#L3300) (line 3300) |
| Section 8: order ds−1 from any suitable list A and number w | [OAMD.Profile.save_one](lean/Main.lean#L3568) (line 3568) |
| Section 8: the lists for r = 4, 5 and r = 2p | [OAMD.Profile.save_even](lean/Main.lean#L3687) (line 3687) |
| Section 8: the list for r = 2p+1 ≥ 9 | [OAMD.Profile.save_odd](lean/Main.lean#L3718) (line 3718) |
| Section 8: the list for r = 16 | [OAMD.Profile.save_sixteen](lean/Main.lean#L3769) (line 3769) |
| Section 8: order ds−1 for every exceptional D | [OAMD.Profile.save_all](lean/Main.lean#L3788) (line 3788) |

## How to read the formal statements

- A hypergraph is a finite set of finite vertex sets. The vertices are all elements of a finite type, so isolated
  vertices are allowed. A host of order m has the vertices 0 to m−1.
- `Host r H n` says that there is a disconnected host with an edge of order **at most** n. The statement
  "`Host r H n` holds exactly when 2h−2s ≤ n" says that m(H) = 2h−2s.
- The theorems take any number s with C(s−2, r−1) < D ≤ C(s−1, r−1), and any d with 2^(d−1) ≤ r < 2^d. The hypotheses
  give s ≥ r+1. They use subtraction that stops at zero, which plays no role here because s ≥ 2.
- `lean/Audit.lean` defines a pattern and a host of order exactly m in basic terms, without the definitions of this study. It
  restates parts (a) and (b) and the formula in (d) with them, with M(r) written out, and derives them from the declarations above. The largest finite m(H)
  is restated there for r ≥ 4 only. For r = 3 it is proved in `lean/Main.lean`. The audit file also checks that a
  number s exists for all r ≥ 2 and D ≥ 1, and the least orders 17, 21, 109 and 115 for (r, D) = (4, 5), (4, 11),
  (16, 15505) and (16, 54265).
- For the lower bound Lean uses a smallest set of separating edges that provides all types. The text uses all separating edges.
  Lean uses the two link counts of the tree and does not define a tree.

## What Lean does not check

- Part (c), on ordinary graphs, and the claim in part (d) that every order h > r occurs. Both are written proofs.
- That s is the least order of a nonempty r-graph with all degrees at least D.
- The number of exceptional degrees in the table, and the lists of least orders for r = 4 and exceptional degrees for r = 5 and 8.
- That the drawing in Lemma 3 is a tree.
- The worked example. The program `tests/check.py` checks its degrees and splits.
- The comparison with other work, novelty, and the text itself.
