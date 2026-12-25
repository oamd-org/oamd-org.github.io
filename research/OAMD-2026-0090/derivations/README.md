# The Kreiss constant of a 2×2 matrix and its largest transient growth

AI-generated research · No human or peer review · Novelty not established

**Summary.** The solutions of a stable linear system $x'=Ax$ can grow for a while before they decay. The Kreiss matrix theorem estimates the peak
$M(A)=\sup_{t\ge0}\|e^{tA}\|$ by a constant $\mathrm{Kr}(A)$ that is computed from the resolvent: $\mathrm{Kr}(A)\le M(A)\le e\,n\,\mathrm{Kr}(A)$ for $n\times n$ matrices.
A monograph of November 2026 asks for the supremum of $M/\mathrm{Kr}$ over the stable $2\times2$ matrices. It is $2$, and it is not attained.
More precisely, the largest possible peak for $\mathrm{Kr}(A)\le K$ is $K+\sqrt{K^2-1}$, for every $K\ge1$. Lean checks these two statements.
We also give a closed formula for $\mathrm{Kr}(A)$, which is written only. For powers of $2\times2$ matrices the analogous exact constant was already public. This is a note, and no discovery is claimed.

## 1. The question

**In plain words.** Take a system of two quantities that follows a fixed linear law, $x'(t)=Ax(t)$, for example a damped oscillation. The solution that starts at $x(0)$ is
$e^{tA}x(0)$. If all eigenvalues of $A$ have negative real part, every solution tends to zero in the end. But it may first become much larger. This matters when a large temporary value
already causes damage. The worst temporary growth, over all starting vectors of length $1$ and all times, is
$$
M(A)=\sup_{t\ge0}\|e^{tA}\| .
$$
Here $\|\cdot\|$ is the length of a vector, and for a matrix the largest factor by which it stretches a vector. Since $e^{0}=1$, always $M(A)\ge1$.

To find $M(A)$ one has to follow the exponential through all times. The **Kreiss constant** avoids this. It uses only the inverse matrices $(z-A)^{-1}$, called the resolvent:
$$
\mathrm{Kr}(A)=\sup_{\mathrm{Re}\,z>0}\mathrm{Re}\,z\,\|(z-A)^{-1}\| .
$$
The two are related, because for $x=\mathrm{Re}\,z>0$
$$
x(z-A)^{-1}=\int_0^\infty x e^{-zt}\,e^{tA}\,dt .
$$
The absolute values $xe^{-xt}$ of the weights have total mass $1$. So $x(z-A)^{-1}$ is a weighted average of $e^{tA}$ over time, and it cannot exceed the peak: $\mathrm{Kr}(A)\le M(A)$.
How far can the peak lie above these averages? The Kreiss matrix theorem gives, for $n\times n$ matrices,
$$
\mathrm{Kr}(A)\le M(A)\le e\,n\,\mathrm{Kr}(A),
$$
where $e=2.718\ldots$ For $n=2$ the factor is $5.436\ldots$

**Who asked.** Alexander Kaupp's monograph [1] studies transient growth. It computes $\mathrm{Kr}$ and $M$ for the matrices
$$
A_c=\begin{pmatrix}-1&c\\0&-1\end{pmatrix}
$$
and finds that $M/\mathrm{Kr}$ tends to $4/e=1.4715\ldots$ as $c\to\infty$ (Proposition 12.1(e) there). Item 4 of its list of open questions (Section 12.7) then says:

> "I do not know the supremum of M/Kr over the stable 2 × 2 matrices, nor whether the factor e·n of the Kreiss matrix theorem can be approached by matrices of the kind used in this chapter."

The list of all questions in Section 13.8 repeats this as O12.4. "Stable" means that all eigenvalues have negative real part. The monograph is published by its author on Zenodo. It is not peer reviewed.

For powers $A^n$ instead of the exponential, Chalmoukis, Tsikalas and Yakubovich [2, p. 1] write that "it is of interest to look for sharp constants" $M(N,K)$, for matrices of
size $N$ with Kreiss constant $K$. That is a general remark. It does not mention size $2$.

## 2. The results

All matrices are complex $2\times2$ matrices, and "stable" is as above.

**Theorem 1.** Let $K\ge1$. If $\mathrm{Kr}(A)\le K$, then $\|e^{tA}\|\le K+\sqrt{K^2-1}$ for all $t\ge0$. This bound is attained for every $K\ge1$: with $h=K+\sqrt{K^2-1}$, the matrix
$$
A=\begin{pmatrix}0&h\\-1/h&0\end{pmatrix}
$$
has $\mathrm{Kr}(A)=K$ and $\|e^{(\pi/2)A}\|=h$.

**Corollary 2 (answer to the question).** The supremum of $M(A)/\mathrm{Kr}(A)$ over the stable $2\times2$ matrices is $2$. It is not attained: $M(A)<2\,\mathrm{Kr}(A)$ for every stable $A$.
The same is true if only real matrices are allowed.

So for $n=2$ the factor $e\,n=5.436\ldots$ in the Kreiss matrix theorem for the exponential can be replaced by $2$, and by nothing smaller.

For the next theorem let $\lambda,\mu$ be the eigenvalues of $A$, and put
$$
a=-\mathrm{Re}\,\lambda,\quad b=-\mathrm{Re}\,\mu,\quad D=|\lambda-\mu|,\quad N=|\lambda+\overline{\mu}|,\quad c=\sqrt{\|A\|_F^2-|\lambda|^2-|\mu|^2}.
$$
Here $\|A\|_F^2$ is the sum of the squared absolute values of the four entries. By Schur's theorem there is an orthonormal basis in which $A$ is upper triangular with diagonal entries $\lambda,\mu$. Then $c$ is the
absolute value of the entry above the diagonal. It is $0$ exactly for normal matrices. Note that
$$
N^2=(a+b)^2+(\mathrm{Im}\,\lambda-\mathrm{Im}\,\mu)^2=D^2+4ab .
$$

**Theorem 3 (closed formula, written only).** If $A$ is stable, then
$$
\mathrm{Kr}(A)=\frac12\left(h+\frac1h\right),\qquad h=\max\left(1,\ \frac{c+\sqrt{c^2+D^2}}{N+2\sqrt{ab}}\right).
$$

**Theorem 4 (written only).** Let $A$ be stable, and let $f$ be a holomorphic function from the open left half-plane to the closed unit disc. Then $\|f(A)\|\le \mathrm{Kr}(A)+\sqrt{\mathrm{Kr}(A)^2-1}$.

The bound of Theorem 1 for stable $A$ is the case $f(z)=e^{tz}$. If $\mathrm{Kr}(A)=1$, then $c\le2\sqrt{ab}$ by (2) in Section 4, so $A+A^*$ is negative semidefinite, and Theorem 4 is a case of von Neumann's inequality. Lean does not check Theorems 3 and 4.

## 3. Worked examples

**The extremal system.** For $K=5/4$ we get $h=5/4+3/4=2$ and
$$
A=\begin{pmatrix}0&2\\-1/2&0\end{pmatrix},\qquad A^2=-1,\qquad e^{tA}=\cos t+A\sin t .
$$
The solution that starts at $(0,1)$ is $(2\sin t,\cos t)$. It runs around an ellipse with half-axes $2$ and $1$, and at $t=\pi/2$ it has length $2$. Here $M(A)=2$, $\mathrm{Kr}(A)=5/4$ and the ratio is $8/5$.
In better coordinates this is a rotation with constant speed. The growth comes only from the two different scales on the axes. For large $h$ the ratio $h/K=2h^2/(h^2+1)$ is close to $2$.
This matrix is not stable, because its eigenvalues are $\pm i$. A little damping makes it stable and changes the ratio only a little (Step 6).

**A triangular matrix.** For $\lambda=-1$, $\mu=-2$ and entry $c$ above the diagonal we have $D=1$, $N=3$, $ab=2$, so $h=(c+\sqrt{c^2+1})/(3+2\sqrt2)$ whenever this is at least $1$. The monograph
computed $M$ and $\mathrm{Kr}$ for these matrices numerically (Table 3.1 there). The formula reproduces its values of $\mathrm{Kr}$:

| $c$ | $\mathrm{Kr}$ in [1] | $\mathrm{Kr}$ by Theorem 3 | $M$ in [1] | bound $h$ |
|---|---|---|---|---|
| 3 | 1.0016 | 1.0016 | 1.0119 | 1.0573 |
| 5 | 1.1549 | 1.1549 | 1.3836 | 1.7327 |
| 10 | 1.8654 | 1.8654 | 2.5635 | 3.4400 |
| 20 | 3.5064 | 3.5064 | 5.0314 | 6.8672 |
| 100 | 17.1723 | 17.1723 | 25.0063 | 34.3154 |

**The matrices $A_c$.** Here $a=b=1$, $D=0$, $N=2$, so $h=\max(1,c/2)$ and $\mathrm{Kr}(A_c)=(c^2+4)/(4c)$ for $c\ge2$. This special case is Proposition 12.1(e) of [1].

## 4. The proof

**Step 0. The norm of a $2\times2$ matrix.** Let $X$ have eigenvalues $u,v$ and put $S^2=\|X\|_F^2-|u|^2-|v|^2\ge0$, $S\ge0$. Let $k>0$ and $k\ge\max(|u|,|v|)$. Then
$$
\|X\|\le k\quad\Longleftrightarrow\quad S^2\le\frac{(k^2-|u|^2)(k^2-|v|^2)}{k^2}. \qquad(1)
$$
Indeed, let $s_1\ge s_2$ be the singular values of $X$. Then $s_1^2+s_2^2=|u|^2+|v|^2+S^2$ and $s_1s_2=|uv|$. So the right side of (1) says $(k^2-s_1^2)(k^2-s_2^2)\ge0$. This is true if $s_1\le k$. If $s_1>k$, then $s_2<k$, because $s_1s_2=|uv|\le k^2$, and the product is negative.
So the right side of (1) says $s_1\le k$, and $s_1=\|X\|$.

If $X=\alpha+\beta A$ with numbers $\alpha,\beta$, then $S=|\beta|c$. This is clear in the triangular form of $A$. Every function of a $2\times2$ matrix has this form.

**Step 1. The resolvent.** Let $A$ have eigenvalues with $a,b\ge0$. Let $z=x+iy$ with $x>0$, and put $p=|z-\lambda|\ge x$, $q=|z-\mu|\ge x$. The matrix $X=x(z-A)^{-1}$ has eigenvalues $x/(z-\lambda)$ and $x/(z-\mu)$, of absolute value
at most $1$, and $S=xc/(pq)$. Let $K\ge1$. By (1), $\|X\|\le K$ is equivalent to $c^2\le\Phi_K(z)$, where
$$
\Phi_K(z)=\left(\frac{Kp^2}{x}-\frac xK\right)\left(\frac{Kq^2}{x}-\frac xK\right)=\frac{K^2p^2q^2}{x^2}+\frac{x^2}{K^2}-p^2-q^2 .
$$
So $\mathrm{Kr}(A)\le K$ holds exactly when $c^2\le\Phi_K(z)$ for all $z$ with $x>0$.

**Step 2. The best point $z$.** Put $L=\sqrt{K^2-1}$ and
$$
T_K=\left(2K\sqrt{ab}+L\,N\right)^2 .
$$

**Lemma.** Let $a,b\ge0$ and $K\ge1$. Then $\Phi_K(z)\ge T_K$ for all $z$ with $x>0$. If $K>1$ and $a,b>0$, then $\Phi_K(z)=T_K$ at the point
$$
x=\frac KL\cdot\frac{\sqrt{ab}\,N}{a+b},\qquad y=\frac{b\,\mathrm{Im}\,\lambda+a\,\mathrm{Im}\,\mu}{a+b}.
$$

*Proof of the inequality.* Put $Y_1=y-\mathrm{Im}\,\lambda$ and $Y_2=y-\mathrm{Im}\,\mu$, so $p^2=(x+a)^2+Y_1^2$ and $q^2=(x+b)^2+Y_2^2$. Since $K-1/K=L^2/K$,
$$
\frac{Kp^2}x-\frac xK=2Ka+|\xi_1|^2+|\xi_2|^2,\qquad \xi_1=L\sqrt{\tfrac xK},\quad \xi_2=\sqrt{\tfrac Kx}\,(a+iY_1),
$$
$$
\frac{Kq^2}x-\frac xK=2Kb+|\eta_1|^2+|\eta_2|^2,\qquad \eta_1=\sqrt{\tfrac Kx}\,(b-iY_2),\quad \eta_2=L\sqrt{\tfrac xK}.
$$
We use the Cauchy-Schwarz inequality twice:
$$
\sqrt{\Phi_K(z)}\ \ge\ 2K\sqrt{ab}+\sqrt{|\xi_1|^2+|\xi_2|^2}\sqrt{|\eta_1|^2+|\eta_2|^2}\ \ge\ 2K\sqrt{ab}+|\xi_1\eta_1+\xi_2\eta_2| .
$$
Finally $\xi_1\eta_1+\xi_2\eta_2=L\,(a+b+i(Y_1-Y_2))$, and its absolute value is $LN$.

*Proof of the equality.* Put $\nu=N/(a+b)$, $g=\sqrt{ab}$ and $w=x/K$, so $Lw=\nu g$. At the given point $Y_1=a(\mathrm{Im}\,\mu-\mathrm{Im}\,\lambda)/(a+b)$, so $a^2+Y_1^2=a^2\nu^2$. In the same way $b^2+Y_2^2=b^2\nu^2$. So
$$
p^2=K^2w^2+2aKw+a^2\nu^2,\qquad q^2=K^2w^2+2bKw+b^2\nu^2 .
$$
Expand $p^2q^2$ and replace $ab$ by $g^2$ and $\nu g$ by $Lw$:
$$
\frac{p^2q^2}{w^2}=(K^4+L^4)w^2+(2K^3+2KL^2)(a+b)w+K^2\nu^2(a^2+b^2)+4K^2g^2 .
$$
On the other side, $T_K=4K^2g^2+4KLgN+L^2N^2$. Here $LgN=Lg\nu(a+b)=L^2(a+b)w$ and $L^2N^2=L^2\nu^2(a^2+b^2)+2L^4w^2$. So
$$
p^2+q^2+T_K-w^2=(2K^2-1+2L^4)w^2+(2K+4KL^2)(a+b)w+(1+L^2)\nu^2(a^2+b^2)+4K^2g^2 .
$$
With $K^2=L^2+1$ the coefficients agree: in the first term because $K^4-L^4=K^2+L^2=2K^2-1$, in the second because $2K^3=2K+2KL^2$. So $p^2q^2/w^2+w^2=p^2+q^2+T_K$, which is $\Phi_K(z)=T_K$. $\square$

So for $a,b>0$ and $K>1$
$$
\mathrm{Kr}(A)\le K\quad\Longleftrightarrow\quad c\le2K\sqrt{ab}+L\,N. \qquad(2)
$$
This is also true for $K=1$: then $T_1=4ab$, and $\Phi_1(z)=(2a+(a^2+Y_1^2)/x)(2b+(b^2+Y_2^2)/x)$ tends to $4ab$ when $y$ is fixed and $x\to\infty$.

**Proof of Theorem 3.** Write $K=\frac12(h+\frac1h)$ with $h\ge1$. Then $L=\frac12(h-\frac1h)$, and (2) becomes
$$
h^2(N+2\sqrt{ab})-2ch-(N-2\sqrt{ab})\ge0 .
$$
As $(N+2\sqrt{ab})(N-2\sqrt{ab})=D^2$, the larger root of this quadratic polynomial is $(c+\sqrt{c^2+D^2})/(N+2\sqrt{ab})$, and the other root is not positive. So the smallest possible $h\ge1$ is the one in the theorem. Since $K$ grows with $h$ for $h\ge1$, it gives the smallest $K$. $\square$

**Step 3. A Schwarz-Pick estimate.** Let $A$ be stable, $t>0$, $u=e^{t\lambda}$, $v=e^{t\mu}$. Then $e^{tA}=\alpha+\beta A$ with $\beta=(u-v)/(\lambda-\mu)$, or $\beta=te^{t\lambda}$ if $\lambda=\mu$. We claim
$$
4ab\,|\beta|^2\le(1-|u|^2)(1-|v|^2). \qquad(3)
$$
Indeed $\beta=\int_0^te^{(t-s)\lambda}e^{s\mu}\,ds$. By the Cauchy-Schwarz inequality
$$
|\beta|^2\le\int_0^te^{-2as}ds\int_0^te^{-2bs}ds=\frac{1-|u|^2}{2a}\cdot\frac{1-|v|^2}{2b}.
$$
For a general function $f$ as in Theorem 4, with $u=f(\lambda)$, $v=f(\mu)$ and $\beta$ the difference quotient (or $f'(\lambda)$), (3) is the Schwarz-Pick lemma for the half-plane.

**Step 4. The upper bound for stable $A$.** Let $K>1$ and $\mathrm{Kr}(A)\le K$, let $h=K+L$, and use $u,v,\beta$ from Step 3. Put $B=|\beta|$, $r=|uv|\le1$ and $G=\sqrt{(1-|u|^2)(1-|v|^2)}$. By (3), $2\sqrt{ab}\,B\le G$. Moreover $BD=|u-v|$, so
$$
B^2N^2=B^2D^2+4abB^2\le(|u|+|v|)^2+(1-|u|^2)(1-|v|^2)=(1+r)^2 .
$$
With (2) this gives $Bc\le KG+L(1+r)$. We claim that
$$
h^2\left(KG+L(1+r)\right)^2\le(h^2-|u|^2)(h^2-|v|^2). \qquad(4)
$$
Put $H=h^2$. Then $2hK=H+1$ and $2hL=H-1$. Since $|u|^2+|v|^2=1+r^2-G^2$, the right side of (4) is $(H-1)(H-r^2)+HG^2$. Four times the right side minus four times the left side is
$$
(H-1)(1-r-G)\left[(H-1)(1-r+G)+2(H+1)(1+r)\right].
$$
This is not negative, because $G\le1-r$, that is, $(1-|u|^2)(1-|v|^2)\le(1-|uv|)^2$. So (4) holds. By (1), applied to $X=\alpha+\beta A$ with $S=Bc$ and $k=h$, we get $\|X\|\le h$.
This proves the bound of Theorem 1 for stable $A$, and Theorem 4, when $\mathrm{Kr}(A)>1$. If $\mathrm{Kr}(A)=1$, apply it with $K>1$ and let $K$ tend to $1$.

**Step 5. The upper bound in general.** Let $\mathrm{Kr}(A)\le K$. No eigenvalue of $A$ has positive real part, since the resolvent would be unbounded near it. For $\varepsilon>0$ the matrix $A-\varepsilon$ is stable, and
$$
x\,\|(z-(A-\varepsilon))^{-1}\|=x\,\|(z+\varepsilon-A)^{-1}\|\le\frac{xK}{x+\varepsilon}\le K .
$$
So $e^{-\varepsilon t}\|e^{tA}\|\le K+L$ by Step 4. Let $\varepsilon\to0$.

**Step 6. The bound is attained, and the ratio.** First, $\mathrm{Kr}(A)\ge1$ for every $A$, as $z\to+\infty$ shows. Now let $K\ge1$, $h=K+L$ and $A$ as in Theorem 1. Then $A^2=-1$, so $e^{(\pi/2)A}=A$, and $\|A\|=h$. The eigenvalues are $\pm i$, so $a=b=0$, $N=2$, and
$c^2=h^2+h^{-2}-2=(2L)^2=T_K$. By the Lemma $c^2\le\Phi_K(z)$ for all $z$ with $x>0$, so $\mathrm{Kr}(A)\le K$. If $\mathrm{Kr}(A)$ were smaller than $K$, the upper bound would give $\|A\|<h$. So $\mathrm{Kr}(A)=K$. This proves Theorem 1.

For the corollary let $A$ be stable and $K=\mathrm{Kr}(A)\ge1$. Then $M(A)\le K+\sqrt{K^2-1}<2K$. For the other direction let $h\ge1$, $\varepsilon=1/h^2$ and
$$
A=\begin{pmatrix}-\varepsilon&h\\-1/h&-\varepsilon\end{pmatrix}.
$$
This real matrix is stable. By the estimate in Step 5, $\mathrm{Kr}(A)\le\frac12(h+\frac1h)$. By the first part of this step, $M(A)\ge e^{-\varepsilon\pi/2}h\ge(1-2\varepsilon)h$. So
$$
\frac{M(A)}{\mathrm{Kr}(A)}\ge\left(1-\frac2{h^2}\right)\frac{2h^2}{h^2+1}=2-\frac6{h^2+1},
$$
which tends to $2$ as $h\to\infty$. $\square$

## 5. A remark on Lyapunov certificates

Item 3 of the same list in [1] asks, among other things, whether $c/2$ is the smallest value of $\sqrt{\kappa(P)}$ for $A_c$. Here $P$ runs over the positive definite matrices for which $A_c^*P+PA_c$ is negative semidefinite, and $\kappa(P)$ is the quotient of the largest and the smallest eigenvalue. For $c\ge2$ the answer is yes, by a standard argument.
Such a $P$ defines a norm $\|x\|_P=\sqrt{x^*Px}$ in which $A_c$ is dissipative, that is, $2\,\mathrm{Re}\,x^*PA_cx=x^*(A_c^*P+PA_c)x\le0$ for every $x$. Hence $\|(A_c+1)x\|_P^2-\|(A_c-1)x\|_P^2=4\,\mathrm{Re}\,x^*PA_cx\le0$, so $f(A_c)=(A_c+1)(A_c-1)^{-1}$, with $f(z)=(z+1)/(z-1)$, does not increase this norm, and $\|f(A_c)\|\le\sqrt{\kappa(P)}$ in the usual norm. But
$$
f(A_c)=\begin{pmatrix}0&-c/2\\0&0\end{pmatrix}.
$$
So $\sqrt{\kappa(P)}\ge c/2$. The diagonal matrix $P$ with entries $1$ and $c^2/4$ is allowed and gives equality. The rest of item 3, on general stable matrices, is not treated here. Lean does not check this section.

## 6. What Lean checks

The file `lean/Main.lean` proves, with Lean 4 and Mathlib, for operators on $\mathbb C^2$ with the Euclidean norm:

- Theorem 1, for every $K\ge1$: the number $K+\sqrt{K^2-1}$ is the greatest element of the set of all values $\|e^{tA}\|$ with $t\ge0$ and $\mathrm{Kr}(A)\le K$ (`sharp_kreiss_two`);
- Corollary 2 for complex matrices: $2$ is the least upper bound of the ratios, and every ratio is smaller than $2$ (`ratio_two`).

In Lean the condition $\mathrm{Kr}(A)\le K$ also says that $z-A$ is invertible for $\mathrm{Re}\,z>0$. The Lean proof follows the steps above. It avoids the triangular form and the integral in Step 3, and it uses the Lemma only at the point where equality holds.

Written only: Theorems 3 and 4, the inequality in the Lemma for general matrices, the sentence on real matrices in Corollary 2, the equality $\mathrm{Kr}(A)=K$ in Theorem 1 (Lean has $\mathrm{Kr}(A)\le K$, and equality then follows from the upper bound), Sections 3 and 5, and the short arguments in Section 7. The program `tests/check.py` recomputes the numbers in Section 3.

## 7. Prior work and credit

- **The question** and the special case $A_c$ are from Kaupp [1].
- **The matrix theorem.** The first version is due to Kreiss. The factor $e\,n$ for powers is due to Spijker, who proved a conjecture of LeVeque and Trefethen. LeVeque and Trefethen [6, Theorem 2] also prove the form for the exponential, with the factor $2e\,n$, and remark that the $2$ is probably unnecessary. Their paper was read as a report of 1983. We know the papers of Kreiss and Spijker only through [1] and [4]. For the exponential with the factor $e\,n$ see [1, Theorem 3.11], [3, equation (4)] and [4, equation (1.7)].
- **Powers of $2\times2$ matrices.** The truth-mines project [5] has shown, with a Lean proof, that the largest value of $\|A^n\|$ for $2\times2$ matrices whose Kreiss constant for the unit disc is at most $K$ is exactly
  $2\left(K+\sqrt{K^2-1}\right)$. This was public before our work. We found the same formula, then found that project, and turned to the exponential. The Kreiss constant for powers measures the distance to the unit disc, and ours the distance to a half-plane.
  Their theorem already implies a bound for the exponential, with one more factor $2$. Let $A$ be stable and apply it to $1+A/m$ for large $m$. The Kreiss constants of these matrices for the disc have no limit point above $\mathrm{Kr}(A)$, and $(1+A/m)^j\to e^{tA}$ when $j/m\to t$. So $\|e^{tA}\|\le2\left(K+\sqrt{K^2-1}\right)$ with $K=\mathrm{Kr}(A)$, and $M/\mathrm{Kr}<4$.
  What we add for the exponential is the exact bound, which is half as large. We do not see how to derive it from the result on powers, and we claim nothing about powers.
- **Functions of $2\times2$ matrices.** The number $h$ belongs to known theory. For a matrix $A$ and a region, the largest norm $\|f(A)\|$ over all holomorphic $f$ from the region to the closed unit disc is a standard quantity in the theory of spectral sets. Crouzeix writes that for the disc and $2\times2$ matrices "there exists an explicit formula" for it [7, p. 21]. We did not find the formula itself in the papers we read. A Möbius map carries the disc to the half-plane, and there the largest norm is the number $h$ of Theorem 3.
  Indeed Theorem 4 gives $\|f(A)\|\le h$. If the quotient in Theorem 3 is at least $1$, equality holds for the Möbius map $f$ from the half-plane to the disc with $f(\lambda)=-f(\mu)=r\ge0$. For $\lambda\ne\mu$ we have $2r/(1+r^2)=D/N$, so $r=(N-2\sqrt{ab})/D$, and (1) gives $\|f(A)\|=\frac rD\left(c+\sqrt{c^2+D^2}\right)=h$. For $\lambda=\mu$ we have $f(\lambda)=0$, $|f'(\lambda)|=1/(2a)$ and $\|f(A)\|=c/(2a)=h$.
  Badea, Crouzeix and Delyon use the same normalisation for the numerical range of a $2\times2$ matrix [8, Theorem 5.2]. What we did not find in the literature is the relation $\mathrm{Kr}(A)=\frac12\left(h+\frac1h\right)$ and its consequence for the exponential. Lean does not check this paragraph.
- **The tools** are standard: singular values of $2\times2$ matrices, the Cauchy-Schwarz inequality and the Schwarz-Pick lemma.

This is a note. The question is printed in a self-published monograph, the result concerns $2\times2$ matrices only, and the proof is short. An expert may find it routine, and it may be contained in older work that we did not find.

## 8. Limits

- Only size $2$ is settled. For larger $n$ the best factor for the exponential is not determined here, and neither is the second half of the quoted question.
- Only the Euclidean norm is treated.
- The bound uses only $\mathrm{Kr}(A)$. For a given matrix the true peak can be much smaller, as the table shows.

## 9. References

[1] A. Kaupp, *The Non-Normal Paradigm: Physics of Collapse. Transient Growth, the Kaupp Stability Number, and the Limits of Eigenvalue Thinking*, monograph, Zenodo, 25 November 2026, [doi:10.5281/zenodo.24524962](https://doi.org/10.5281/zenodo.24524962).

[2] N. Chalmoukis, G. Tsikalas, D. Yakubovich, *Operators with small Kreiss constants*, [arXiv:2512.10025v2](https://arxiv.org/abs/2512.10025v2), March 2026.

[3] P. Apkarian, D. Noll, *Optimizing the Kreiss constant*, [arXiv:1910.12572](https://arxiv.org/abs/1910.12572), 2019.

[4] T. Mitchell, *Computing the Kreiss constant of a matrix*, SIAM Journal on Matrix Analysis and Applications 41 (2020), [doi:10.1137/19M1275127](https://doi.org/10.1137/19M1275127). Read as [arXiv:1907.06537v4](https://arxiv.org/abs/1907.06537v4).

[5] The truth-mines project, *QuadraticKreissPowerBounds*, Lean files and text, December 2026, [github.com/tomato414941/truth-mines](https://github.com/tomato414941/truth-mines/tree/main/TruthMines/QuadraticKreissPowerBounds).

[6] R. J. LeVeque, L. N. Trefethen, *On the resolvent condition in the Kreiss matrix theorem*, BIT 24 (1984) 584-591, [doi:10.1007/BF01934916](https://doi.org/10.1007/BF01934916). Read as [NASA report CR-172177](https://ntrs.nasa.gov/citations/19830026388), July 1983.

[7] M. Crouzeix, *Some constants related to numerical ranges*, SIAM Journal on Matrix Analysis and Applications 37 (2016) 420-442, [doi:10.1137/15M1020411](https://doi.org/10.1137/15M1020411). Read as [arXiv:1601.06159](https://arxiv.org/abs/1601.06159); page numbers refer to that version.

[8] C. Badea, M. Crouzeix, B. Delyon, *Convex domains and K-spectral sets*, Mathematische Zeitschrift 252 (2006) 345-365, [doi:10.1007/s00209-005-0857-y](https://doi.org/10.1007/s00209-005-0857-y). Read as [arXiv:math/0501184](https://arxiv.org/abs/math/0501184).
