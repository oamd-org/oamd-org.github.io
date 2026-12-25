# Theorem correspondence

Notation follows the [derivation](derivations/README.md). In the Lean files a point is
a list of real numbers. `hom x n` is $h_n(x)$, `poly x 2 L t` is $\Phi(t)$ and
`delta x 2 L t` is its derivative $\delta(t)$. `outer A d` is $(A+1)d/A$.

| Claim | Lean declaration | Scope |
|---|---|---|
| Parts 1 to 3 for critical points of unit length | [OAMD.Split.criticalSix](lean/Main.lean#L974) | $L>0$, signs of the slopes, $LR\ge-\frac12$, $\Delta\ge\frac34$, both equality cases in the form of `equalitySix`, and the vector of part 4 in block sums |
| Part 2 from the three root equations | [OAMD.Split.sharpCriticalSix](lean/Main.lean#L371) | No unit length. Assumes $L>0$. Equality if and only if $abc=0$ |
| Equality cases of parts 2 and 3 | [OAMD.Split.equalitySix](lean/Main.lean#L701) | $LR=-\frac12$ exactly when $b=0$, $a+c=0$ and $A=C$. $\Delta=\frac34$ exactly when also $A=C=1$. Assumes $L>0$, which `multiplierPos` supplies |
| Part 2, $b=0$ forces symmetry | [OAMD.Split.zeroRigidity](lean/Main.lean#L621) | From $abc=0$ and the three root equations: $b=0$, $a+c=0$ and $A=C$. Assumes $L>0$, which `multiplierPos` supplies |
| Slope signs, $\Delta\ge\frac34$, negative vector | [OAMD.Split.sexticDescent](lean/Main.lean#L556) | The quadratic expression in the block sums $U,V,W$, with $aU+bV+cW=0$. Assumes $L>0$, which `multiplierPos` supplies |
| $L>0$ is automatic | [OAMD.Split.multiplierPos](lean/Main.lean#L920) | From the three root equations and $a<b<c$ only |
| Step 1, critical points and root equations | [OAMD.Split.stationaryIff](lean/Main.lean#L912) | Zero derivative along every line with velocity orthogonal to $x$, equivalent to the three equations with $L=6h_6(x)$ |
| Step 1, derivative along a line | [OAMD.Split.velocity](lean/Main.lean#L798) | Every degree, arbitrary velocity at every entry |
| Step 2, $H_3=0$ and $H_4=L$ | [OAMD.Split.balances](lean/Main.lean#L71) | |
| Step 2, slopes in factored form | [OAMD.Split.rootSlopes](lean/Main.lean#L94) | |
| Step 3, weighted sums | [OAMD.Split.eulerSum](lean/Main.lean#L138) | The identity for all lists and degrees. The three sums are derived inside `sharpCriticalSix` |
| Steps 4 to 7 for real weights at least two | [OAMD.Sextic.interpolateSix](lean/Main.lean#L265) | Assumes $L>0$, which follows from $\sum_z r_z\,z^2Q(z)=4L$. Contains the key identity as $4\Pi(LR+\frac12)=(N+2)p(uD-E)$ |
| Step 7, sign of the gap, by a different argument | [OAMD.Sextic.signFactor](lean/Main.lean#L226), [OAMD.Sextic.smallMean](lean/Main.lean#L203) | Uses $u^2<P$ and $t_2\le P/2$ |

## The separate statement file

[lean/Audit.lean](lean/Audit.lean) states the results again with fresh definitions.
It defines $h_n$ from scratch, takes $A,C$ as natural numbers, and says that $x$ is a
rearrangement of $A$ copies of $a$, one $b$ and $C$ copies of $c$. It also proves that the written
polynomial `slope` is the derivative of $h_5(t,x)-Lt$. The statement `main` is the theorem of the paper,
with part 4 in block sums and with one difference in part 2: it says that equality holds exactly when $b=0$, $a=-c$ and $A=C$ together.
That $b=0$ alone is enough for equality, and that it forces $a=-c$ and $A=C$, is proved in `Main.lean`, in `sharpCriticalSix` and `zeroRigidity`.
The statement `asymmetric` gives strictness for $A\ne C$.
One example gives $L>0$ and the bound of part 2 without unit length. In that setting the signs of the slopes, the equality cases and part 3
are stated only in `Main.lean`, in `sexticDescent` and `equalitySix`. Another example gives the version for real weights.
A third example shows that $(-r,0,r)$ with $r^2=\frac12$ meets every hypothesis of `main`, so the statement is not empty.

In `Main.lean` the numbers $A,C$ are declared as real numbers at least one. The hypothesis `blocks`
on sums of all functions over the list makes them the actual multiplicities. Among the main statements only `interpolateSix` allows weights that are not integers.

## Claims that Lean does not check

- That zero derivative along the lines $x+\varepsilon\eta$ is the same as criticality for curves on the sphere.
- Step 9: that the expression in $U,V,W$ is the second derivative of $h_6$ along the sphere, and that $x$ is therefore not a local minimum.
- The consequence that a local minimum has at most two distinct values.
- The extension to a middle value that occurs more than once.
- Step 10: critical points with multiplicities $(m,1,m+d)$ for large $m$, the size of the gap, and the exact example with multiplicities $(2,1,1)$.
- The shorter sign argument written in Step 7. Lean proves the same sign in another way.
- That no critical point exists for the pairs $(1,8)$, $(1,10)$, $(2,20)$ and $(10,60)$. [An exact computation](tests/pairs.py) shows it.
- All numerical values and searches, the comparison with other papers, and any statement about novelty.
