# From the paper to Lean

Names are in the namespace `OAMD.Gram` unless another one is shown. In Lean the energy matrix $P_i$ is written as the identity plus a symmetric bilinear form $B_i$. The condition that $P_i$ lies between $I$ and $2I$ becomes two statements: $B_i$ and $I-B_i$ are both positive semidefinite. The maps $F_i$ are linear maps on lists of $d$ real numbers. The set of supported numbers is `rates n d`, defined at [line 559](lean/Main.lean#L559), and $R_m$ is `frameRate d m`, defined at [line 1552](lean/Main.lean#L1552). [Audit.lean](lean/Audit.lean) writes the main statements out again without any definition from the proof file.

| Claim in the paper | Lean name | Line |
|---|---|---|
| Theorem 1, for every $u$ in the stated range | [frameCeiling](lean/Main.lean#L1776) | 1776 |
| Theorem 2, exact value and attainment | [frameExact](lean/Main.lean#L1918) | 1918 |
| Step 8, vectors with squared overlaps at most $h$ | [frameSupport](lean/Main.lean#L1867) | 1867 |
| $S(10,5)=9/10$ | [tenExact](lean/Main.lean#L1908) | 1908 |
| $S(10,5)\le9/10$ | [tenCeiling](lean/Main.lean#L1796) | 1796 |
| One family supports $9/10$ | [tenAttain](lean/Main.lean#L1904) | 1904 |
| The ten vectors $v_{ij}$ have length one and squared overlaps at most $1/9$ | [tenPoints](lean/Main.lean#L1833) | 1833 |
| $S(d+1,d)=d^2/(d^2+1)$ | [exactRate](lean/Main.lean#L1287) | 1287 |
| The condition holds for $n=d+1$, $d\ge2$ | [halfPower](lean/Main.lean#L1075) | 1075 |
| The case $n=2$, $d=1$ | [scalarCeiling](lean/Main.lean#L1213) | 1213 |
| Simplex vectors with inner products $-1/d$ | [simplex](lean/Main.lean#L439) | 439 |
| The energy never increases (Step 1) | [priceStep](lean/Main.lean#L1101) | 1101 |
| Loss in one good step (Step 3) | [stepFraction](lean/Main.lean#L1059) | 1059 |
| Weights $p_i$ with sum at most $d$ (Step 4) | [leverageMap](lean/Main.lean#L1429) | 1429 |
| Tangent inequality for $g$ (Step 5) | [tangentProject](lean/Main.lean#L1395) | 1395 |
| Product bound from the weights (Step 5) | [projectedMean](lean/Main.lean#L1465) | 1465 |
| A stretch of $m>d$ good steps multiplies the energy by at most $R_m^m$ (Steps 2 to 5) | [goodBlock](lean/Main.lean#L1554) | 1554 |
| $(R_m^m)^{d+1}\le2^{-(m-d)}$ (Step 6) | [OAMD.Runs.residual](lean/Main.lean#L1637) | 1637 |
| Stretch with $m>d$ and the bad step after it (Step 6) | [interrupted](lean/Main.lean#L1688) | 1688 |
| Cutting a sequence into pieces (Step 7) | [wordBound](lean/Main.lean#L1703) | 1703 |
| $r^{k+n+1}\le u^k$ for supported $r$ (Step 7) | [wordEnergy](lean/Main.lean#L1750) | 1750 |

In `frameExact` the squared inner products are only required to be at most $(n-d)/(d(n-1))$. By the Welch bound this is the same as equality for every pair, but Lean does not need that fact.

The last statement in [Audit.lean](lean/Audit.lean#L82) is a consequence of Theorem 1 that the paper does not state: with ten modes, a supported number above $9/10$ needs at least six coordinates.

## Claims Lean does not check

- That $n$ unit vectors in $\mathbf R^d$ always have a pair with squared inner product at least $(n-d)/(d(n-1))$.
- The summed inequality $\sum_jz_j\le d$ in the form printed in Step 4. Lean uses the weights $p_j$ directly.
- The description of the ten vectors by six points and two teams. [The numeric check](tests/check.py) confirms that the inner products agree.
- That the largest number supported by one family is the square of its joint spectral radius.
- That nothing is lost when $2\le n\le d$.
- The section on where the condition matters: the existence of equiangular vectors for $(n,d)=(14,7)$, $(36,15)$, $(6,3)$ and $(28,7)$, which is quoted from the literature, the values and bounds that follow from it, and the inequality $S(n,d)\ge2^{-1/d}$. The numeric check confirms the family behind the last one for $n=28$ and $d=7$.
- Every statement about earlier work.
