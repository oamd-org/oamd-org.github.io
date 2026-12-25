# From the paper to Lean

Names without a prefix are in the namespace `OAMD.Quartic`. The function
`works a b x` is the inequality at the vector $x$, and `loss a b x` is $F$.
[Audit.lean](lean/Audit.lean) restates the main theorems with all definitions
written out.

| Claim in the paper | Lean name | Line |
|---|---|---|
| Theorem, one pair of group sizes suffices | [fixedOriginal](lean/Main.lean#L1193) | 1193 |
| The same with the sums written out | [Audit.lean](lean/Audit.lean#L34) | 34 |
| Theorem, the test for each $n\ge3$ | [originalCriterion](lean/Main.lean#L1215) | 1215 |
| The same with all definitions written out | [Audit.lean](lean/Audit.lean#L14) | 14 |
| Sharp weights, allowed and with equality | [tightWeights](lean/Main.lean#L1326) | 1326 |
| Neither sharp weight can be increased while the other is kept | [Audit.lean](lean/Audit.lean#L92) | 92 |
| Worked example for $n=4$ | [four](lean/Main.lean#L1360) | 1360 |
| Failure of the same weights for $n=5$ | [five](lean/Main.lean#L1374) | 1374 |
| Newton's identities (Step 1) | [newton](lean/Main.lean#L143) | 143 |
| $h$ is the sum over $i\le j\le k\le l$ (Step 1) | [indexed](lean/Main.lean#L238) | 238 |
| The formula for $F$ (Step 1) | [lossPower](lean/Main.lean#L988) | 988 |
| Two different values suffice (Step 2) | [twoValueMin](lean/Main.lean#L801) | 801 |
| $F$ for two group sizes (Step 3) | [lossLevels](lean/Main.lean#L1042) | 1042 |
| $F=s^4(c-K_{ij}G(y))$ (Step 3) | [collapse](lean/Main.lean#L1062) | 1062 |
| The prescribed sizes force the test (Step 4) | [necessity](lean/Main.lean#L1122) | 1122 |
| Groups of equal size (Step 4) | [balancedSafe](lean/Main.lean#L954) | 954 |
| All group sizes (Step 4) | [allSplits](lean/Main.lean#L1142) | 1142 |
| The number under the root is positive (Step 5) | [critical](lean/Main.lean#L837) | 837 |
| The largest value of $G$ (Step 5) | [maxGain](lean/Main.lean#L864) | 864 |
| The test decides $c\ge KG(y)$ for all $y$ (Step 5) | [checkAll](lean/Main.lean#L911) | 911 |
| $c=KG(t)$ for the sharp weights (Step 6) | [frontier](lean/Main.lean#L1255) | 1255 |
| $D>0$ and $A>0$ at the vector of equality (Step 6) | [positiveDefects](lean/Main.lean#L1286) | 1286 |
| Weights that work for every $n$ (Step 7) | [allWeights](lean/Main.lean#L449) | 449 |
| The same with all definitions written out | [Audit.lean](lean/Audit.lean#L103) | 103 |

## Claims Lean does not check

- The explicit counterexamples for weights that are not allowed. Lean proves that a counterexample with the prescribed group sizes exists. The formula for it is a written proof, supported by [numeric tests](tests/check.py).
- The intermediate values $h=11$, $D=27/4$ and $A=7$ of the worked example. Lean checks that $F=0$ there.
- The short proof of Step 7 in the paper. Lean has its own proof of the same statement.
- Every statement about earlier work, including the best bound without extra terms.
