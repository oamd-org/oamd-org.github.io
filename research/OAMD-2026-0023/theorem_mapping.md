# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| Definition of $M_\alpha$ and of the Schwarzian derivative (Section 1) | [OAMD.SchwarzianNorm.IsAlphaConvex](lean/Main.lean#L37) (line 37), [OAMD.SchwarzianNorm.schwarzian](lean/Main.lean#L45) (line 45) |
| The function $z/\sqrt{1-z^2}$ (Section 2) | [OAMD.SchwarzianNorm.simple](lean/Main.lean#L55) (line 55) |
| It belongs to $M_{1/2}$ (Section 2) | [OAMD.SchwarzianNorm.simple_mem](lean/Main.lean#L107) (line 107) |
| Its Schwarzian derivative (Section 2) | [OAMD.SchwarzianNorm.simple_schwarzian](lean/Main.lean#L144) (line 144) |
| Its Schwarzian norm is exactly 3 (Section 2) | [OAMD.SchwarzianNorm.simple_norm](lean/Main.lean#L159) (line 159) |
| $\operatorname{Re}J>0$ and $D\ne0$ (Step 1) | [OAMD.SchwarzianNorm.core_pos](lean/Main.lean#L303) (line 303), [OAMD.SchwarzianNorm.D_ne](lean/Main.lean#L323) (line 323), [OAMD.SchwarzianNorm.J_re_pos](lean/Main.lean#L328) (line 328) |
| The integral defining $q$, its derivative and the equation $zq'=k(1-Jq)$ (Step 2) | [OAMD.SchwarzianNorm.H_hasDerivAt](lean/Main.lean#L375) (line 375), [OAMD.SchwarzianNorm.H_ode](lean/Main.lean#L426) (line 426), [OAMD.SchwarzianNorm.q_ode](lean/Main.lean#L485) (line 485) |
| $\operatorname{Re}q>0$ (Step 3) | [OAMD.SchwarzianNorm.re_pos_of_ode](lean/Main.lean#L187) (line 187), [OAMD.SchwarzianNorm.q_re_pos](lean/Main.lean#L499) (line 499) |
| The function $f$ and $f\in M_{1/n}$ (Step 4) | [OAMD.SchwarzianNorm.f](lean/Main.lean#L471) (line 471), [OAMD.SchwarzianNorm.f_mem](lean/Main.lean#L568) (line 568) |
| The formula for $Sf$ (Section 5) | [OAMD.SchwarzianNorm.S_formula](lean/Main.lean#L610) (line 610) |
| The lower bound for $q$ (Step 5) | [OAMD.SchwarzianNorm.b_deriv](lean/Main.lean#L697) (line 697), [OAMD.SchwarzianNorm.rho_bound](lean/Main.lean#L755) (line 755) |
| The choice of $\gamma$ and the bound $\Omega(r)$ (Step 6) | [OAMD.SchwarzianNorm.gam](lean/Main.lean#L816) (line 816), [OAMD.SchwarzianNorm.Y](lean/Main.lean#L819) (line 819), [OAMD.SchwarzianNorm.Om](lean/Main.lean#L823) (line 823), [OAMD.SchwarzianNorm.Om_le](lean/Main.lean#L828) (line 828) |
| Continuity of $\Omega$ at 1 and the comparison (Steps 6 and 7) | [OAMD.SchwarzianNorm.Om_cont](lean/Main.lean#L961) (line 961), [OAMD.SchwarzianNorm.Om_one](lean/Main.lean#L930) (line 930) |
| Theorem 1, for every integer $n\ge1$ | [OAMD.SchwarzianNorm.exceeds](lean/Main.lean#L1008) (line 1008) |
| The conjectured value is not the least upper bound, for every integer $n\ge1$ | [OAMD.SchwarzianNorm.conjecture_false](lean/Main.lean#L1017) (line 1017) |

## How to read the formal statements

- In the general part the file uses $m$ with $n=m+1$ and $m\ge0$. The letter `g` stands for $\gamma$ and `kap` for
  $\kappa$. All of Steps 1 to 7 are formalised with the exponent $k=n$, an integer.
- `IsAlphaConvex` asks that $f$ is differentiable on the open unit disc, $f(0)=0$, $f'(0)=1$, $f(z)\ne0$ for
  $z\ne0$, $f'(z)\ne0$, and that the real part in the definition of $M_\alpha$ is positive for $z\ne0$. At $z=0$ the
  paper uses the limit, which is always 1. Lean assigns 0 to a quotient with denominator 0, so the point is left out.
- `simple_norm` says that 3 is the greatest element of the set of values $|Sf(z)|(1-|z|^2)^2$ for this function.
- `conjecture_false` concerns the set of all values $|Sf(z)|(1-|z|^2)^2$ with $f\in M_{1/n}$ and $|z|<1$. Its least upper
  bound is the supremum of the norms in the conjecture. The step between the two wordings is elementary and is not
  formalised.
- `lean/Audit.lean` restates membership and norm of the example, Theorem 1 and the failure of the conjecture using only
  Mathlib, without the definitions of this study, and derives them from the declarations above.

## What Lean does not check

- That the formal definitions match the wording of the source. AI systems compared them by reading both. No human has.
- Theorem 2 for real $\alpha$ that are not of the form $1/n$.
- In Section 3: the true value 2 for $n=1$, the argument for $n=2,3$ from the Fekete–Szegő inequality, the bound for the values at the origin when $n\ge4$, the function built from
  $z/(1-z^2)$, and the remark on the formula printed in the source.
- That $\gamma=1$ gives the $\alpha$-Koebe function, and anything about the norm of that function.
- Section 7: the lower bound $V(c)$, its derivative, the exact values for $c=1/2$, the numerical table, and the upper bound $6-4\alpha$.
  `tests/check.py` compares them in floating-point arithmetic.
- Novelty, credit and the text itself.
