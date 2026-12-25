# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it. The statements
were known before this note. See `novelty_assessment.md`.

| Claim in the paper | Lean declaration |
|---|---|
| Definition of a dominating set and of a unique minimum dominating set (Section 1) | [OAMD.UniqueDom.IsDom](lean/Main.lean#L26) (line 26), [OAMD.UniqueDom.IsUMD](lean/Main.lean#L30) (line 30) |
| The sets X, Y_w and S_w (Section 5) | [OAMD.UniqueDom.X](lean/Main.lean#L59) (line 59), [OAMD.UniqueDom.Y](lean/Main.lean#L63) (line 63), [OAMD.UniqueDom.T](lean/Main.lean#L67) (line 67) |
| S_w is dominating, and the formula for its size (Section 5, Step 1) | [OAMD.UniqueDom.T_dom](lean/Main.lean#L74) (line 74), [OAMD.UniqueDom.T_card_eq](lean/Main.lean#L185) (line 185) |
| The counting inequality (Step 2) | [OAMD.UniqueDom.deg_le](lean/Main.lean#L112) (line 112), [OAMD.UniqueDom.sum_deg_le](lean/Main.lean#L139) (line 139) |
| The main case (Step 3) | [OAMD.UniqueDom.case_one](lean/Main.lean#L154) (line 154) |
| A non-isolated vertex of D has a neighbour outside D (Step 4) | [OAMD.UniqueDom.exists_nbr_not_mem](lean/Main.lean#L38) (line 38) |
| The exceptional case (Steps 4, 4a and 4b) | [OAMD.UniqueDom.case_two](lean/Main.lean#L244) (line 244) |
| **Theorem 1**, the upper bound | [OAMD.UniqueDom.upper_bound](lean/Main.lean#L515) (line 515) |
| The graph B(q,s,t) and its set D (Sections 3 and 4) | [OAMD.UniqueDom.W](lean/Main.lean#L544) (line 544), [OAMD.UniqueDom.B](lean/Main.lean#L581) (line 581), [OAMD.UniqueDom.D0](lean/Main.lean#L616) (line 616) |
| B(q,s,t) is bipartite, has no isolated vertex and has (s+1)t edges (Section 4, Step 1) | [OAMD.UniqueDom.bip](lean/Main.lean#L607) (line 607), [OAMD.UniqueDom.no_iso](lean/Main.lean#L746) (line 746), [OAMD.UniqueDom.edges](lean/Main.lean#L720) (line 720) |
| D is the unique minimum dominating set of B(q,s,t) (Section 4, Step 2) | [OAMD.UniqueDom.dom_D0](lean/Main.lean#L622) (line 622), [OAMD.UniqueDom.uniq_D0](lean/Main.lean#L637) (line 637) |
| All properties of B(q,s,t) together, with q+1+s+t vertices and domination number q+1 | [OAMD.UniqueDom.family](lean/Main.lean#L863) (line 863) |
| **Theorem 2**, and Theorem 1 for graphs without isolated vertices, as an exact maximum | [OAMD.UniqueDom.max_edges](lean/Main.lean#L869) (line 869) |
| The conjectured formula with the number of summands as a parameter; as displayed; in the second reading (Section 1) | [OAMD.UniqueDom.knSum](lean/Main.lean#L759) (line 759), [OAMD.UniqueDom.knPrinted](lean/Main.lean#L765) (line 765), [OAMD.UniqueDom.kn](lean/Main.lean#L768) (line 768) |
| The formula as displayed is not larger than the second reading, for γ ≥ 2 | [OAMD.UniqueDom.knPrinted_le](lean/Main.lean#L770) (line 770) |
| The sum of ⌈i/2⌉ (Section 6) | [OAMD.UniqueDom.sum_half'](lean/Main.lean#L795) (line 795) |
| The conjectured bound is smaller than the exact maximum for γ ≥ 4 and n ≥ 5γ−4 (Section 6) | [OAMD.UniqueDom.kn_lt](lean/Main.lean#L810) (line 810) |
| **Corollary 3 (a)** for every such n, both readings | [OAMD.UniqueDom.conjecture_false](lean/Main.lean#L888) (line 888) |
| The conjecture for one value of γ, as a statement; its failure for each γ ≥ 4, both readings | [OAMD.UniqueDom.Conjecture](lean/Main.lean#L884) (line 884), [OAMD.UniqueDom.conjecture_fails](lean/Main.lean#L894) (line 894) |
| **Corollary 3 (b)** | [OAMD.UniqueDom.kn_three](lean/Main.lean#L839) (line 839), [OAMD.UniqueDom.conjecture_three](lean/Main.lean#L931) (line 931) |
| The conjecture is true for γ = 2, a theorem of the source, proved again as a test of the definitions | [OAMD.UniqueDom.conjecture_two](lean/Main.lean#L902) (line 902) |
| A graph with 14 vertices, γ = 4 and 28 edges exists, and both readings give 26 (Section 3) | [OAMD.UniqueDom.counterexample_14](lean/Main.lean#L935) (line 935) |

## How to read the formal statements

- A graph is a `SimpleGraph` of the library Mathlib on a finite type. Bipartite is Mathlib's
  `IsBipartite`, which means that two colours suffice. The number of edges is the size of the edge set.
- `IsUMD G D` says that D is dominating and that every dominating set with at most |D| elements is
  equal to D. This is the same as saying that D is the only dominating set of smallest size.
- `Attains n g e` says that some bipartite graph with n vertices and no isolated vertex has a unique
  minimum dominating set, that this set has g elements, and that the graph has e edges.
- In the formula, `(g+1)/2`, `g/2` and `(i+1)/2` are divisions of natural numbers, rounded down.
  They are ⌈γ/2⌉, ⌊γ/2⌋ and ⌈i/2⌉. Subtraction of natural numbers stops at 0. `lean/Audit.lean` proves
  that this gives the usual rounding and the two integer formulas for Φ.
- `lean/Audit.lean` restates the upper bound, the fact that it is attained, the failure of the
  conjecture for all γ ≥ 4 in both readings, the case γ = 3 and the 14-vertex example in basic terms,
  without the definitions of this study. It derives them from the declarations above.

## What Lean does not check

- That the formal definitions match the wording of the source, and which reading of Φ is intended. AI systems compared them by reading both. No human has.
- The formula for the difference in Section 6. Lean proves the inequality and, for γ = 3, the equality.
- The table in Section 2. The program `tests/check.py` recomputes it.
- That the picture in Section 3 shows the graph B(3,6,4). It was drawn by a program from the list of edges.
- That the graphs of the source attain its formula. The program checks small cases.
- Everything in Section 9, including the formula for all n ≥ 3γ quoted from the repository FlareZ123/sniper.
- That the graph with 13 vertices of Demonstrandum Research is a counterexample. The program checks it.
- Credit and the text itself.
