# What Lean checks

Each row gives a claim of the paper and the Lean declarations that state or prove it. The names in the last column are in the namespace `OAMD.EventGraphAudit`.

| Claim in the paper | lean/Main.lean | lean/Audit.lean |
|---|---|---|
| Density matrix, pure state (Section 1) | [OAMD.EventGraph.IsState](lean/Main.lean#L142) (line 142), [OAMD.EventGraph.IsPure](lean/Main.lean#L148) (line 148) |   |
| States realise a list; $Q(G)$, $Q(G)\vert_{\rm pure}$ (Section 1) | [OAMD.EventGraph.Realises](lean/Main.lean#L335) (line 335), [OAMD.EventGraph.Q](lean/Main.lean#L339) (line 339), [OAMD.EventGraph.Qpure](lean/Main.lean#L343) (line 343) | [quantum](lean/Audit.lean#L21) (line 21), [pure](lean/Audit.lean#L26) (line 26) |
| $Q(G)\vert_{\rm inc}$ (Section 1) | [OAMD.EventGraph.SetIncoherent](lean/Main.lean#L538) (line 538), [OAMD.EventGraph.Qinc](lean/Main.lean#L543) (line 543) | [incoherent](lean/Audit.lean#L31) (line 31) |
| Lists of labellings and $C(G)$ (Section 1) | [OAMD.EventGraph.IsDeterministic](lean/Main.lean#L348) (line 348), [OAMD.EventGraph.C](lean/Main.lean#L353) (line 353) | [polytope](lean/Audit.lean#L38) (line 38) |
| The lists of labellings are the lists of Definition 6.3 of the thesis (Section 1) | [OAMD.EventGraph.isDeterministic_iff](lean/Main.lean#L1876) (line 1876) | [labellings_iff](lean/Audit.lean#L51) (line 51) |
| $K_4$ minor (Section 2) | [OAMD.EventGraph.HasK4Minor](lean/Main.lean#L381) (line 381) | [K4Minor](lean/Audit.lean#L44) (line 44) |
| **Theorem 1** | [OAMD.EventGraph.incoherent_classification](lean/Main.lean#L872) (line 872) | [incoherent_iff](lean/Audit.lean#L62) (line 62) |
| **Theorem 2**, the equivalences | [OAMD.EventGraph.quantum_classification](lean/Main.lean#L1859) (line 1859) | [quantum_iff](lean/Audit.lean#L74) (line 74) |
| **Theorem 2**, the last sentence | [OAMD.EventGraph.convex_of_partialTwoTree](lean/Main.lean#L1412) (line 1412), [OAMD.EventGraph.partialTwoTree_of_no_minor](lean/Main.lean#L1846) (line 1846) | [quantum_eq_pure](lean/Audit.lean#L70) (line 70) |
| **Theorem 3** | [OAMD.EventGraph.four_state_bound](lean/Main.lean#L281) (line 281) | [four_states](lean/Audit.lean#L99) (line 99) |
| $Q(K_4)$ and $Q(K_4)\vert_{\rm pure}$ are not convex (Section 3) | only in the second file | [complete_four](lean/Audit.lean#L80) (line 80) |
| $Q(P)\vert_{\rm inc}$ is not convex for the path $P$ with four vertices (Section 3) | only in the second file | [path_four](lean/Audit.lean#L91) (line 91) |
| The two inclusions (1) (Section 5, Step 1) | [OAMD.EventGraph.Q_subset_hull](lean/Main.lean#L1386) (line 1386), [OAMD.EventGraph.Qinc_subset_C](lean/Main.lean#L605) (line 605) |   |
| Lists of labellings are realised by basis vectors (Section 5, Step 1) | [OAMD.EventGraph.deterministic_mem_Qpure](lean/Main.lean#L367) (line 367), [OAMD.EventGraph.deterministic_mem_Qinc](lean/Main.lean#L589) (line 589) |   |
| A $K_4$ minor makes all four statements fail (Section 5, Steps 2 to 4) | [OAMD.EventGraph.minor_obstruction](lean/Main.lean#L402) (line 402), [OAMD.EventGraph.not_convex_of_minor](lean/Main.lean#L455) (line 455) |   |
| Overlap 1 forces equal states (Section 5, Step 3) | [OAMD.EventGraph.eq_of_trace_mul_eq_one](lean/Main.lean#L227) (line 227) |   |
| Three pure states satisfy $D\ge0$ (Section 6, Step 1) | [OAMD.EventGraph.tri_of_vectors](lean/Main.lean#L1048) (line 1048) |   |
| The three-state region is convex (Section 6, Step 2) | [OAMD.EventGraph.tri_convex](lean/Main.lean#L1004) (line 1004) |   |
| Adding one vector (Section 6, Step 3) | [OAMD.EventGraph.exists_coeff](lean/Main.lean#L1022) (line 1022), [OAMD.EventGraph.extend](lean/Main.lean#L1091) (line 1091) |   |
| Without $K_4$ minor: a vertex with at most two neighbours, and the order of the vertices (Section 6, Step 4) | [OAMD.EventGraph.minor_of_three](lean/Main.lean#L1477) (line 1477), [OAMD.EventGraph.minor_lift](lean/Main.lean#L1674) (line 1674), [OAMD.EventGraph.exists_order](lean/Main.lean#L1736) (line 1736), [OAMD.EventGraph.partialTwoTree_of_no_minor](lean/Main.lean#L1846) (line 1846) |   |
| $Q(H)\vert_{\rm pure}=T(H)$ (Section 6, Step 5) | [OAMD.EventGraph.Qpure_subset_triRegion](lean/Main.lean#L1223) (line 1223), [OAMD.EventGraph.triRegion_subset_Qpure](lean/Main.lean#L1241) (line 1241) |   |
| The two cases in the proof of Theorem 1 (Section 7) | [OAMD.EventGraph.no_path](lean/Main.lean#L679) (line 679), [OAMD.EventGraph.no_triangle](lean/Main.lean#L692) (line 692), [OAMD.EventGraph.cube_subset_Qinc](lean/Main.lean#L789) (line 789) |   |
| The exact range of $bc$ (Section 8, last remark) | [OAMD.EventGraph.diamond_range](lean/Main.lean#L1926) (line 1926) | [diamond](lean/Audit.lean#L107) (line 107) |

## How to read the formal statements

- A graph is a `SimpleGraph` on a finite type `V`. A list of overlaps is a function `G.edgeSet → ℝ`. The size `n` of the matrices is arbitrary and is part of the existence statement.
- The values are real numbers, and the trace is a complex number. The definitions say that the trace equals the given real number. Membership in $[0,1]$ then follows and is not a separate condition.
- A family is incoherent if one unitary matrix `U` makes all matrices `U * ρ v * Uᴴ` diagonal.
- Labels are vertices of the graph, `c : V → V`. This is no restriction, because a labelling uses at most as many labels as there are vertices.
- A $K_4$ minor is a function `f : V → Option (Fin 4)`. The vertices with the value `some i` form the set number `i`, and vertices with the value `none` are not used. Each set is connected and therefore not empty.
- "Every edge has an endpoint of degree one" is written as: for every edge `u v`, all neighbours of `u` are equal to `v`, or all neighbours of `v` are equal to `u`.
- In `four_states` the inequality is between complex numbers. In Mathlib `z ≤ w` means that the real parts satisfy the inequality and the imaginary parts are equal.
- The statements are not empty. `complete_four` and `path_four` give graphs on which convexity fails. Graphs without edges have none of the obstructions, and there the sets have a single element.
- `lean/Audit.lean` states the results without the definitions of `lean/Main.lean`. Its own abbreviations use only notions from Mathlib.

## What Lean does not check

- Corollary 4, and the statement that three real dimensions are enough.
- The equivalence of "every edge has an endpoint of degree one" with "every component is a star or a single vertex".
- In Section 8: the analysis of the proof in the thesis, the statements on Corollary 7.16, Corollary 7.14 and Conjecture 7.21, and the remarks on linear tests, mixing, closure, infinite dimension and fixed dimension.
- That the three-state conditions allow $0\le bc\le\tfrac12$ in the last remark of Section 8. Lean checks only the exact range.
- That the formal definitions match the wording of the thesis. AI systems compared them with the source. No human has.
- The program `tests/check.py` uses floating point numbers and random matrices. It proves nothing.
- Novelty, credit and the text itself.
