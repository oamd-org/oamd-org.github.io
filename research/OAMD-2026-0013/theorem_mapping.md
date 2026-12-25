# From the paper to Lean

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| Admissible families and supported numbers | [OAMD.Omit.supported](lean/Main.lean#L1344) (line 1344), [OAMD.Gram.linear](lean/Main.lean#L82) (line 82), [OAMD.Gram.form](lean/Main.lean#L85) (line 85), [OAMD.Gram.semipos](lean/Main.lean#L45) (line 45) |
| The value in the table of Theorem 1 | [OAMD.Realize.answer](lean/Main.lean#L1975) (line 1975) |
| Theorem 1, existence and value of the largest supported number | [OAMD.Realize.classification](lean/Main.lean#L1984) (line 1984) |
| Theorem 1, last statement, in the form $\lvert x_{k+1}\rvert^2R^3\le R^k$ for every $k\ge0$ | [OAMD.Realize.finite](lean/Main.lean#L2104) (line 2104) |
| Corollary 2 | [OAMD.Realize.cyclic](lean/Main.lean#L2154) (line 2154) |
| Every mode is compared with at least one mode | [OAMD.Realize.tested](lean/Main.lean#L2095) (line 2095) |
| No supported number exceeds 1 (Step 1) | [OAMD.Realize.capOne](lean/Main.lean#L1693) (line 1693) |
| Edges and inequality (1) (Step 2) | [OAMD.Omit.Edge](lean/Main.lean#L988) (line 988) |
| Every weight is at most 1 (Step 2) | [OAMD.Omit.unitCap](lean/Main.lean#L1005) (line 1005) |
| A good edge follows an arc, and its first mode is compared with every other mode (Step 2) | [OAMD.Omit.half](lean/Main.lean#L995) (line 995), [OAMD.Omit.follows](lean/Main.lean#L1001) (line 1001), [OAMD.Omit.fast](lean/Main.lean#L1015) (line 1015) |
| Walks and their products (Step 2) | [OAMD.Omit.Walk](lean/Main.lean#L1207) (line 1207) |
| A trajectory gives a walk (Step 2) | [OAMD.Omit.makeEdge](lean/Main.lean#L1304) (line 1304), [OAMD.Omit.chain](lean/Main.lean#L1318) (line 1318) |
| Inequality (2) (Step 3) | [OAMD.Gram.stepFraction](lean/Main.lean#L105) (line 105) |
| The numbers $p_j$ with sum at most the dimension (Step 4) | [OAMD.Gram.leverageMap](lean/Main.lean#L300) (line 300) |
| Lemma 3 and Lemma 4 | [OAMD.Omit.productBound](lean/Main.lean#L1021) (line 1021) |
| The matrix $M$ of Lemma 4 is singular | [OAMD.Opt.singular](lean/Main.lean#L916) (line 916) |
| A singular matrix as in Lemma 4 has $\prod(1+u_j)\ge4$ | [OAMD.Dependence.bound](lean/Main.lean#L461) (line 461) |
| Inequality (3) and its consequences (Step 6) | [OAMD.Direction.forward](lean/Main.lean#L746) (line 746) |
| $\Delta\ge K$ (Step 6) | [OAMD.Direction.det](lean/Main.lean#L767) (line 767) |
| The angle between $v_1$ and $v_2$ (Step 6) | [OAMD.Direction.angle](lean/Main.lean#L635) (line 635) |
| The coefficients $c_1,c_2$ (Step 6) | [OAMD.Direction.coeff](lean/Main.lean#L620) (line 620), [OAMD.Direction.eliminate](lean/Main.lean#L666) (line 666) |
| Inequalities (4) and (5) (Step 6) | [OAMD.Direction.geometry](lean/Main.lean#L777) (line 777) |
| Inequality (6) and the conclusion from (7) (Step 6) | [OAMD.Direction.ratio](lean/Main.lean#L709) (line 709), [OAMD.Direction.combine](lean/Main.lean#L720) (line 720) |
| Lemma 5 as an inequality for three forms and three unit vectors | [OAMD.Direction.triangle](lean/Main.lean#L823) (line 823) |
| Lemma 5 for walks | [OAMD.Omit.wedge](lean/Main.lean#L1097) (line 1097) |
| Inequality (7), for all $\tau\ge0$, by another proof | [OAMD.Asymmetry.scalar](lean/Main.lean#L530) (line 530) |
| Inequality (7), by the argument of Step 7 | [OAMD.Asymmetry.byHand](lean/Main.lean#L2034) (line 2034) |
| The product of three consecutive weights is at most $(4/5)^3$ (Step 8) | [OAMD.Omit.consecutive](lean/Main.lean#L1227) (line 1227) |
| Four edges to different modes have product at most $32/125$ (Step 8) | [OAMD.Omit.block](lean/Main.lean#L1180) (line 1180) |
| Closed walks with two and three edges (Step 8) | [OAMD.Omit.two](lean/Main.lean#L1090) (line 1090), [OAMD.Omit.three](lean/Main.lean#L1136) (line 1136) |
| Products of walks, second and third row (Step 8) | [OAMD.Omit.priceWalk](lean/Main.lean#L1244) (line 1244) |
| Products of walks, fourth and fifth row (Step 8) | [OAMD.Omit.shortWalk](lean/Main.lean#L1354) (line 1354) |
| Bound along a trajectory, last four rows (Step 9) | [OAMD.Omit.pathBound](lean/Main.lean#L1394) (line 1394) |
| No supported number exceeds $R$, last four rows (Step 9) | [OAMD.Omit.ceiling](lean/Main.lean#L1433) (line 1433) |
| The family of the worked example satisfies all comparisons (Step 10) | [OAMD.PathExample.comparison](lean/Main.lean#L1553) (line 1553) |
| Its growth over $k$ steps (Step 10) | [OAMD.PathExample.horizon](lean/Main.lean#L1597) (line 1597) |
| Third row of the table: value and attainment | [OAMD.PathExample.exactPath](lean/Main.lean#L1637) (line 1637) |
| Families from unit vectors with $c_i=1$ (Step 10) | [OAMD.Realize.build](lean/Main.lean#L1742) (line 1742) |
| Loop, and no arc (Step 10) | [OAMD.Realize.oneLabel](lean/Main.lean#L1809) (line 1809) |
| Opposite arcs, and one arc (Step 10) | [OAMD.Realize.pair](lean/Main.lean#L1837) (line 1837) |
| Triangle (Step 10) | [OAMD.Realize.tri](lean/Main.lean#L1897) (line 1897) |

## How to read the formal statements

- Modes are the numbers $0,\dots,N-1$. The relation `D i j` says that $i\to j$ is an arc, that is, the comparison from $i$ to $j$ is omitted. The hypothesis `single` says that at most one arc leaves each mode.
- A vector is a function on two indices. The energy matrix $P_i$ is written as the identity plus a symmetric bilinear form $B_i$. The condition that $P_i$ lies between $I$ and $2I$ becomes two statements: $B_i$ and $I-B_i$ are both positive semidefinite.
- In `answer` the third value is described by `r^3 = 81/200` and the fourth by `r^2 = 1/2`. Supported numbers are nonnegative, so each condition fixes one number.
- A loop counts as the case $i=j$ of two opposite arcs $i\to j\to i$, as in the first row of the table.
- The variables `x` and `t` in the last inequalities stand for $e$ and $\tau$ of the paper.
- `productBound`, `wedge` and the statements on walks assume that $D$ has no loops and no opposite arcs. `wedge` also assumes that $D$ has no triangle. Lemmas 3 to 5 of the paper are stated without these assumptions. Step 8 uses them only in this situation.
- [Audit.lean](lean/Audit.lean) writes the main statements out again without any definition from the proof file. It also states each of the five cases separately, with explicit hypotheses, and the smallest instance of the third case.

## Claims Lean does not check

- That the largest number supported by one family is the square of the joint spectral radius of its maps.
- The remark at the end of Step 2, that the relaxation to walks loses nothing for given energies.
- The table of energies in the worked example. The family itself, its comparisons and its growth are checked.
- That (7) holds with equality at $e=1/3$, $\tau=0$.
- In the section on limits: the effect of another factor or of other bounds on the energies, and the rate 1 along a directed cycle with at most $d$ arcs in $\mathbf R^d$.
- That the formal definitions say what the text says. AI systems compared them by reading both. No human has.
- Every statement about earlier work, and, in the section on prior work, the bound $2^{-1/(m+1)}$ for a longest chain of $m$ arcs.

The program [check.py](tests/check.py) checks the families of Step 10 numerically, searches over energies for larger rates, and checks the expansion in Step 7 in exact arithmetic. Its result is in [output.txt](tests/output.txt).
