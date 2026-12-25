# What Lean checks

Each row gives a claim of the paper and the Lean declarations that state or prove it.

| Claim in the paper | Lean declaration |
|---|---|
| The piece that contains the target (Section 1) | [OAMD.TreeSearch.comp](lean/Main.lean#L41) (line 41) |
| Probability that the player to move wins, for a fixed target (Section 1) | [OAMD.TreeSearch.firstWin](lean/Main.lean#L50) (line 50), [OAMD.TreeSearch.firstWin_eq](lean/Main.lean#L57) (line 57) |
| f(A, t) and S(A) (Section 3) | [OAMD.TreeSearch.exc](lean/Main.lean#L2195) (line 2195), [OAMD.TreeSearch.total](lean/Main.lean#L2343) (line 2343) |
| Sides of a subtree (Section 2) | [OAMD.TreeSearch.side](lean/Main.lean#L1907) (line 1907), [OAMD.TreeSearch.sides](lean/Main.lean#L1991) (line 1991), [OAMD.TreeSearch.mem_sides](lean/Main.lean#L1994) (line 1994) |
| Fact (a) of Section 3 | [OAMD.TreeSearch.sides_compl](lean/Main.lean#L2019) (line 2019), [OAMD.TreeSearch.sides_lam](lean/Main.lean#L2028) (line 2028) |
| Fact (b) | [OAMD.TreeSearch.card_below](lean/Main.lean#L2131) (line 2131), [OAMD.TreeSearch.card_sbelow](lean/Main.lean#L2157) (line 2157), [OAMD.TreeSearch.card_not_mem](lean/Main.lean#L2128) (line 2128), [OAMD.TreeSearch.card_sides](lean/Main.lean#L2174) (line 2174) |
| Fact (c) | [OAMD.TreeSearch.sides_tr](lean/Main.lean#L2046) (line 2046), [OAMD.TreeSearch.side_trace](lean/Main.lean#L1982) (line 1982) |
| Fact (d) | [OAMD.TreeSearch.Sys.famcard](lean/Main.lean#L205) (line 205) |
| Recursion (1) | [OAMD.TreeSearch.exc_rec](lean/Main.lean#L2197) (line 2197) |
| Recursion (2) | [OAMD.TreeSearch.exc_rec2](lean/Main.lean#L2297) (line 2297), [OAMD.TreeSearch.total_rec](lean/Main.lean#L2349) (line 2349) |
| S(A) ≥ 0 | [OAMD.TreeSearch.Sys.nonneg](lean/Main.lean#L172) (line 172) |
| The list of properties used by the induction, and its proof for trees | [OAMD.TreeSearch.Sys](lean/Main.lean#L100) (line 100), [OAMD.TreeSearch.treeSys](lean/Main.lean#L2377) (line 2377) |
| Low trees; the induction hypothesis and its use | [OAMD.TreeSearch.Sys.Low](lean/Main.lean#L122) (line 122), [OAMD.TreeSearch.Sys.Below](lean/Main.lean#L127) (line 127), [OAMD.TreeSearch.Sys.good](lean/Main.lean#L174) (line 174), [OAMD.TreeSearch.Sys.not_low](lean/Main.lean#L743) (line 743) |
| Lemma 1(i), 1(ii) | [OAMD.TreeSearch.Sys.uniqLow](lean/Main.lean#L231) (line 231), [OAMD.TreeSearch.Sys.uniqNest](lean/Main.lean#L748) (line 748) |
| Theorem 2(O), induction step (Section 4) | [OAMD.TreeSearch.Sys.stepO](lean/Main.lean#L329) (line 329) |
| Formula (3) | [OAMD.TreeSearch.Sys.dec](lean/Main.lean#L657) (line 657) |
| The function B, and (4), (5) | [OAMD.TreeSearch.Sys.B](lean/Main.lean#L124) (line 124), [OAMD.TreeSearch.Sys.arB1](lean/Main.lean#L796) (line 796), [OAMD.TreeSearch.Sys.arB2](lean/Main.lean#L802) (line 802) |
| Inequality (6) | [OAMD.TreeSearch.Sys.qpPart](lean/Main.lean#L817) (line 817) |
| Theorem 2(R), induction step (Section 5) | [OAMD.TreeSearch.Sys.stepQ'](lean/Main.lean#L1085) (line 1085) |
| The sets U, W and the special side (Section 6), and (7), (8) | [OAMD.TreeSearch.Sys.bu](lean/Main.lean#L1196) (line 1196), [OAMD.TreeSearch.Sys.ws](lean/Main.lean#L1205) (line 1205), [OAMD.TreeSearch.Sys.zs](lean/Main.lean#L1201) (line 1201), [OAMD.TreeSearch.Sys.zs_uniq](lean/Main.lean#L1230) (line 1230), [OAMD.TreeSearch.Sys.ws_zs_bu](lean/Main.lean#L1441) (line 1441), [OAMD.TreeSearch.Sys.ws_sum](lean/Main.lean#L1414) (line 1414) |
| The three lower bounds in Section 6 | [OAMD.TreeSearch.Sys.rootPart](lean/Main.lean#L1458) (line 1458), [OAMD.TreeSearch.Sys.crossPart](lean/Main.lean#L1528) (line 1528), [OAMD.TreeSearch.Sys.nestPart](lean/Main.lean#L1239) (line 1239) |
| The two brackets in Section 6 | [OAMD.TreeSearch.Sys.arF](lean/Main.lean#L1623) (line 1623), [OAMD.TreeSearch.Sys.arG](lean/Main.lean#L1636) (line 1636) |
| Theorem 2(Q), induction step (Section 6) | [OAMD.TreeSearch.Sys.stepQ](lean/Main.lean#L1679) (line 1679) |
| The whole induction (Theorem 2) | [OAMD.TreeSearch.Sys.below](lean/Main.lean#L1838) (line 1838), [OAMD.TreeSearch.Sys.odd_bound](lean/Main.lean#L1851) (line 1851) |
| **Theorem 1** | [OAMD.TreeSearch.odd_lower](lean/Main.lean#L2431) (line 2431) |
| P(T) ≥ 1/2 for every tree (due to Stone) | [OAMD.TreeSearch.half_le_random](lean/Main.lean#L2419) (line 2419) |
| The value of P(Sₙ) for every n (due to Boppana and Lewis) | [OAMD.TreeSearch.IsStar](lean/Main.lean#L2447) (line 2447), [OAMD.TreeSearch.star_value](lean/Main.lean#L2524) (line 2524) |
| **P(Sₙ) ≤ P(T) for every tree T with n vertices** | [OAMD.TreeSearch.star_le_tree](lean/Main.lean#L2541) (line 2541) |

## How to read the formal statements

- A tree is a Mathlib `SimpleGraph` with `IsTree` on a finite type of vertices. Its order n is `Fintype.card V`.
- `firstWin G t S` is a rational number: the probability that the player to move wins if the target is `t` and the current vertex set is `S`. It is defined by the rule of the game. The guess is uniform in `S`. The guess `t` wins. After
  any other guess `v` the opponent moves in the component of `t` in `S` without `v`.
- P(T) is the average of `firstWin G t univ` over all targets `t`. This is how the uniformly random target enters.
- `lean/Audit.lean` states the results again without any definition of `Main.lean`. There the component is defined by reachability in the induced subgraph, and the winning probability is any function that satisfies the rule of the
  game. `audit_exists` shows that such a function exists. The main statements are `audit_odd` (Theorem 1), `audit_half`, `audit_star` and `audit_star_le_tree`. `audit_star_isTree` shows that the star is a tree. The file prints the axioms used.
- `Sys` is an abstract list of properties. It is not an assumption of the theorems: `treeSys` proves the list for every graph without cycles. The parts (O), (Q) and (R) of Theorem 2 are proved for such systems. In `Main.lean` part (R) is called `stepQ'`.
- The lemma behind (2) counts ordered pairs, as the text does. `Sys.dec` is formula (3) multiplied by 2.

## What Lean does not check

- The upper half of Conjecture 5.3, P(T) ≤ P(Pₙ). It is Stone's result. So Lean does not check the whole conjecture.
- Section 7: the values of double stars (Proposition 3) and the remarks on equality.
- The values of the double star and the path with n = 5. The program `tests/check.py` computes them.
- That the formal rule of the game matches the game in the source. An AI system compared them. No human has.
- Every statement about the work of others, novelty, credit and the text itself.
