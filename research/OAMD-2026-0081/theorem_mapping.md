# What Lean checks

Each row gives a claim of the paper and the Lean declarations that state or prove it. The names in the last column are in the namespace `OAMD.FiveStatesAudit`.

| Claim in the paper | lean/Main.lean | lean/Audit.lean |
|---|---|---|
| Density matrix, pure state (Section 1) | [OAMD.FiveStates.IsState](lean/Main.lean#L31) (line 31), [OAMD.FiveStates.IsPure](lean/Main.lean#L37) (line 37) |   |
| States realise a list; $Q(G)$, $Q(G)\vert_{\rm pure}$ (Section 1) | [OAMD.FiveStates.Realises](lean/Main.lean#L311) (line 311), [OAMD.FiveStates.Q](lean/Main.lean#L315) (line 315), [OAMD.FiveStates.Qpure](lean/Main.lean#L319) (line 319) | [Overlaps](lean/Audit.lean#L17) (line 17), [quantum](lean/Audit.lean#L21) (line 21), [pure](lean/Audit.lean#L26) (line 26) |
| $Q(G)\vert_{\rm pure}$ is contained in $Q(G)$ (Section 1) | only in the second file | [pure_subset_quantum](lean/Audit.lean#L31) (line 31) |
| **Theorem 1** | [OAMD.FiveStates.complete_five](lean/Main.lean#L456) (line 456) | [five_states](lean/Audit.lean#L40) (line 40) |
| **Theorem 2** | [OAMD.FiveStates.boundary_not_pure](lean/Main.lean#L368) (line 368) | [contains_five](lean/Audit.lean#L48) (line 48) |
| No five pure states have the overlaps of Theorem 1, for any five states without mention of a graph (Section 3) | [OAMD.FiveStates.no_five_pure](lean/Main.lean#L88) (line 88) |   |
| $\psi_j=\alpha_j\psi_1+\beta_j\psi_2$ (Section 3) | [OAMD.FiveStates.in_span](lean/Main.lean#L50) (line 50) |   |
| The formula for $\vert\langle\psi_j,\psi_k\rangle\vert^2$ (Section 3) | [OAMD.FiveStates.overlap_formula](lean/Main.lean#L61) (line 61) |   |
| Three nonzero vectors in the plane, here of the same length, are not pairwise perpendicular (Section 3) | [OAMD.FiveStates.no_three](lean/Main.lean#L76) (line 76) |   |
| The inequality (1) (Section 3) | [OAMD.FiveStates.two_overlaps_le](lean/Main.lean#L286) (line 286) |   |
| The states $\rho_1$, $\rho_2$, $\tfrac12I$ and their overlaps (Sections 3 and 4) | [OAMD.FiveStates.M](lean/Main.lean#L326) (line 326), [OAMD.FiveStates.M_state](lean/Main.lean#L328) (line 328), [OAMD.FiveStates.ov](lean/Main.lean#L337) (line 337), [OAMD.FiveStates.M_trace](lean/Main.lean#L344) (line 344) |   |
| Conjecture 7.21 is false for "any event graph" (Section 6) | only in the second file | [conjecture_false](lean/Audit.lean#L55) (line 55) |
| $Q(G)\vert_{\rm pure}=Q(G)$ is false for "any $G$" (Section 6) | only in the second file | [belief_false](lean/Audit.lean#L61) (line 61) |

## How to read the formal statements

- A graph is a `SimpleGraph` on a type `V`. A list of overlaps is a function `G.edgeSet → ℝ`. The size `n` of the matrices is arbitrary and is part of the existence statement in the two sets.
- The values are real numbers, and the trace is a complex number. The definitions say that the trace equals the given real number. Membership in $[0,1]$ then follows and is not a separate condition.
- The boundary is Mathlib's `frontier` for the usual topology of $\mathbb R^E$, where $E$ is the set of edges.
- In `five_states` the vertices are `0` to `4`, and the pair with overlap $0$ is `s(0, 1)`. The paper numbers the vertices from 1 to 5.
- In `contains_five` the five pairwise adjacent vertices are given by a function `f : Fin 5 → V`. The graph may be infinite. The third claim there says that the list is in the closure of the set of lists with values in $[0,1]$ that are not in $Q(G)$.
- `conjecture_false` and `belief_false` are about finite graphs only, as in the thesis. They say that the statement does not hold for all finite graphs.
- `lean/Audit.lean` states the results without the definitions of `lean/Main.lean`. Its own abbreviations use only notions from Mathlib.

## What Lean does not check

- Theorem 3 and Lemma 4. They are only written.
- The statement that five is the smallest number of vertices, which uses Theorem 3.
- The picture with vectors in $\mathbb R^3$ in Section 3.
- In Section 6: the replacement of one state at a time, the need for $d\ge3$, the family with only one mixed state, the remarks on how the boundary is read, on nearby lists and on linear tests, and the remark on forbidden minors.
- The argument with mutually unbiased bases in Section 8.
- That the formal definitions match the wording of the thesis. AI systems compared them with the source. No human has.
- The program `tests/check.py` uses floating point numbers and random matrices. It proves nothing.
- Novelty, credit and the text itself.
