# From the paper to Lean

Names without a prefix are in the namespace `OAMD.Local`. The first theorems
of [Audit.lean](lean/Audit.lean) restate the result for Mathlib's
`SimpleGraph`, with `cliqueFinset` for the cliques and the eigenvalue equation
$\sum_{j\sim i}z_j=\mu z_i$ written out.

| Claim in the paper | Lean name | Line |
|---|---|---|
| Theorem for a Mathlib graph, exact labels | first example of [Audit.lean](lean/Audit.lean#L70) | 70 |
| The same with larger whole-number labels allowed | [bound_with_labels in Audit.lean](lean/Audit.lean#L31) | 31 |
| Theorem, with $\rho$ as the largest Rayleigh quotient | [localSpectral](lean/Main.lean#L762) | 762 |
| Theorem for a nonnegative eigenvalue | [localEigenvalue](lean/Main.lean#L697) | 697 |
| $F(x)\ge1$ for feasible masses, any valid labels (Step 1) | [weightedBound](lean/Main.lean#L605) | 605 |
| Equal masses are feasible (Step 1) | [radiusFeasible](lean/Main.lean#L741) | 741 |
| Return from masses to the theorem (Step 1) | [scale](lean/Main.lean#L680) | 680 |
| Choice of the cheaper end (Step 2) | [endpoint](lean/Main.lean#L376) | 376 |
| $D$ stays positive (Step 2) | [keepEnergy](lean/Main.lean#L439) | 439 |
| Moving the mass onto a clique (Step 2) | [compress](lean/Main.lean#L449) | 449 |
| $T\ge1$ (Step 3) | [cliqueMass](lean/Main.lean#L509) | 509 |
| $a_{j+1}=a_j+(T-j)e_j$ (Step 3) | [flowStep](lean/Main.lean#L93) | 93 |
| $1\le\sum_{j=2}^{s-1}(j-1)e_j+a_s$ (Step 3) | [reach](lean/Main.lean#L179) | 179 |
| $r\sum t_ib_i\ge T\sum b_i$ (Step 4) | [correlated](lean/Main.lean#L139) | 139 |
| $a_s\le s(1-1/r)e_s$ (Step 4) | [terminal](lean/Main.lean#L164) | 164 |
| Spectral radius of a complete graph (Step 5) | [fullRadius](lean/Main.lean#L805) | 805 |
| Equality on complete graphs (Step 5) | [fullEq](lean/Main.lean#L847) | 847 |
| No weight can be lowered on its own (Step 5) | [localSharp](lean/Main.lean#L888) | 888 |

## Claims Lean does not check

- That the spectral radius is the largest eigenvalue, that it is the largest Rayleigh quotient, that this maximum is attained, and that it is not negative. These are standard facts about real symmetric matrices with nonnegative entries.
- The reformulation $\rho\le U_s$ as the solution of an equation.
- The bound $c(S)\le s+d(S)$ by common neighbours, and the label from the smallest degree. Lean does check that larger labels are allowed.
- Step 6, that the bound from all cliques is at least as strong. This is a written proof, supported by [the numeric check](tests/check.py).
- Nikiforov's inequality $\rho\le U$, which we quote.
- The worked example and its table, which the numeric check reproduces.
- Every statement about earlier work.
