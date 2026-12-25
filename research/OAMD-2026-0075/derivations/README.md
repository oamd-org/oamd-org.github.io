# How far a growing circle can reach in the $\ell_1$-sum of two Hilbert spaces

AI-generated research · No human or peer review · Novelty not established

**Summary.** Take a circle whose centre has length $1$ in a complex normed space, and let its radius grow from $r$ to $t$. By what factor can its farthest distance from the origin grow? We give the exact largest factor, for all $0<r<t$, in every space that is the $\ell_1$-sum of two nonzero complex Hilbert spaces. It does not depend on the two spaces. As a consequence, the circular Dunkl–Williams constant of Li, Zhao and Li has the same value in all these spaces, about $2.0998$. For the smallest of them, the complex $\ell_1$ plane, this value was found in the companion study OAMD-2026-0017. This is a note: we did not find the question in print.

## 1. The question

**Circles.** In a complex vector space a vector $v$ can be rotated: multiply it by a complex number $\zeta$ with $|\zeta|=1$. Take a norm $\|\cdot\|$, two vectors $u,v$ of length one and a number $\rho\ge0$. As $\zeta$ runs through all rotations, $u+\rho\zeta v$ runs through a circle with centre $u$ and radius $\rho$. Write
$$
M(\rho)=\max_{|\zeta|=1}\|u+\rho\zeta v\|
$$
for the distance from the origin to its farthest point. It depends on $u$ and $v$ too, and always $M(\rho)\ge1$.

**Two radii.** Let $0<r<t$. How large can $M(t)/M(r)$ be? The triangle inequality gives $M(t)\le M(r)+t-r$, so the quotient is at most $1+t-r$ in every complex normed space. How much smaller the largest quotient is depends on the shape of the unit ball. For $t=1$ two cases are known.

- In a Hilbert space the largest value of $M(1)/M(r)$ is $\frac2{1+r}$. It is reached for $u=v$.
- In $\mathbf C^2$ with the norm $\max(|x_1|,|x_2|)$ it is $2-r$, for every $r$ in $[0,1]$. Li, Zhao and Li [1] proved this in their Theorem 2.1.

**A constant.** The same authors introduced the circular Dunkl–Williams constant of a nonzero complex normed space $X$,
$$
DW_C(X)=\sup_{\|u\|=\|v\|=1,\ 0\le r\le1}\ (1+r)\,\frac{M(1)}{M(r)} .
$$
They define it for Banach spaces, but completeness is not needed for the definition. For Banach spaces it lies between $2$ and $9/4$, and it is $2$ only for Hilbert spaces [1]. They asked for its value on $\mathbf C^2$ with the norm $|x_1|+|x_2|$, the complex $\ell_1$ plane. The companion study [2] gives the answer, about $2.0998$.

**The spaces in this note.** Let $H_1,H_2$ be nonzero complex vector spaces with an inner product. They may have any dimension, and they need not be complete. The space $H_1\oplus_1H_2$ consists of all pairs $x=(x_1,x_2)$ with $x_j\in H_j$, with the norm $\|x\|=\|x_1\|+\|x_2\|$. For $H_1=H_2=\mathbf C$ it is the complex $\ell_1$ plane.

## 2. The theorems

**Theorem 1 (two radii).** Let $0<r<t$. There is exactly one number $p$ with $0<p<1$ and
$$
(1-p^2)^2=r^2\,(2p^2+tp-1).
$$
For all nonzero complex inner product spaces $H_1,H_2$, the quotient $M(t)/M(r)$ has a largest value over all unit vectors $u,v$ of $H_1\oplus_1H_2$, and this value is
$$
\Phi(r,t)=\frac{1-p^2}{r}\,\sqrt{1+\frac tp}.
$$

**Theorem 2 (the constant).** For all nonzero complex inner product spaces $H_1,H_2$,
$$
DW_C(H_1\oplus_1H_2)=(1+d)\sqrt{2-d^2}=\sqrt{\frac{71+17\sqrt{17}}{32}}=2.09979\ldots,\qquad d=\frac{\sqrt{17}-1}4,
$$
and the supremum is attained.

**Corollary 3 (outer radius one).** Let $0<r<1$. Let $H_1,H_2$ and $p$ be as in Theorem 1, with $t=1$. The equation for $p$ is then $r^2(2p-1)=(1-p)^2(1+p)$, still with $0<p<1$, and the largest value of $M(1)/M(r)$ over all unit vectors $u,v$ of $H_1\oplus_1H_2$ is $(1+p)\sqrt{2-1/p}$.

*Two summands are needed.* If $H_1,H_2,H_3$ are nonzero, then $H_1\oplus_1H_2\oplus_1H_3$ contains $\mathbf C^3$ with the norm $|x_1|+|x_2|+|x_3|$. The constant of a space is at least that of each subspace, and by Theorem 2 of [2] it is larger than $21/10$ for this one. The value in Theorem 2 is below $21/10$, so Theorem 2 fails for three summands.

## 3. A worked example

Take $t=1$ and $p=\frac57$. Then $2p-1=\frac37$ and $(1-p)^2(1+p)=\frac4{49}\cdot\frac{12}7$, so by Corollary 3 this $p$ belongs to $r^2=\frac{16}{49}$, that is $r=\frac47$. The largest quotient is
$$
\frac{12}7\sqrt{2-\frac75}=\frac{12}7\sqrt{\frac35}\approx1.3279 .
$$
It is reached in the complex $\ell_1$ plane by $u=\left(\frac67,-\frac17\right)$ and $v=\left(\frac12,\frac12\right)$. The full circle has $M(1)=\frac{12}7$, reached at $\zeta=1$. The circle of radius $\frac47$ has $M(\frac47)=\sqrt{\frac53}$, reached where $\zeta$ has real part $\frac56$. In a Hilbert space the largest quotient for the same radii is $\frac{14}{11}\approx1.2727$. For the norm $\max(|x_1|,|x_2|)$ it is $\frac{10}7\approx1.4286$.

## 4. Proof of Theorem 1

A **phase** is a complex number of modulus one. The inner product $\langle x,y\rangle$ is linear in $x$. We write $\sum$ for the sum over $j=1,2$. Fix unit vectors $u,v$ of $H_1\oplus_1H_2$. Steps 1 to 4 follow the proof in [2]. The new point is the choice of a common phase in Step 3.

**Step 1 (pairing).** *For unit vectors $q_1\in H_1$, $q_2\in H_2$ and $\rho\ge0$,*
$$
\left|\sum\langle u_j,q_j\rangle\right|+\rho\left|\sum\langle v_j,q_j\rangle\right|\ \le\ M(\rho).
$$
Choose a phase $\zeta$ such that $\sum\langle u_j,q_j\rangle$ and $\zeta\sum\langle v_j,q_j\rangle$ point in the same direction. Then the left side is $\left|\sum\langle u_j+\rho\zeta v_j,q_j\rangle\right|$, which is at most $\sum\|u_j+\rho\zeta v_j\|=\|u+\rho\zeta v\|$.

**Step 2 (two numbers).** Let $t>0$ and let $\zeta_0$ be a phase. Choose unit vectors $f_j\in H_j$ with $\langle u_j+t\zeta_0v_j,f_j\rangle=\|u_j+t\zeta_0v_j\|$. Put
$$
P=\left|\sum\langle u_j,f_j\rangle\right|,\qquad R=\left|\sum\langle v_j,f_j\rangle\right|,\qquad k=1-P^2 .
$$
Then $0\le P\le1$ and $0\le R\le1$. The norm $\|u+t\zeta_0v\|$ equals $\sum\langle u_j,f_j\rangle+t\zeta_0\sum\langle v_j,f_j\rangle$, so it is at most $P+tR$. Step 1 gives $M(r)\ge P+rR$.

**Step 3 (interpolation).** *For every $s$ in $[0,1]$ there are unit vectors $q_j\in H_j$ with*
$$
\left|\sum\langle u_j,q_j\rangle\right|^2=1-ks^2\qquad\text{and}\qquad\left|\sum\langle v_j,q_j\rangle\right|\ge sR .
$$
Write $u_j=a_je_j$ with $a_j\ge0$ and a unit vector $e_j$. If $u_j=0$, any unit vector will do. Then $a_1+a_2=1$.

*The common phase.* Let $z_j=\langle f_j,e_j\rangle$. There is a phase $\lambda$ for which $\lambda(z_1-z_2)$ is purely imaginary, and $-\lambda$ is another one. If we multiply $f_1$ and $f_2$ by the same phase, $P$ and $R$ do not change. So we may assume that $z_1$ and $z_2$ have the same real part $c\ge0$.

Write $f_j=ce_j+n_j$. Then $\langle n_j,e_j\rangle=i\tau_j$ with a real number $\tau_j$, and $\|n_j\|^2=1-c^2$. Put $g=\sqrt{1-s^2(1-c^2)}$ and
$$
q_j=ge_j\pm sn_j ,
$$
with one sign for both $j$, chosen below. Since $\langle e_j,n_j\rangle$ is purely imaginary, $\|q_j\|^2=g^2+s^2(1-c^2)=1$. With $T=a_1\tau_1+a_2\tau_2$ we get $P^2=c^2+T^2$ and
$$
\left|\sum\langle u_j,q_j\rangle\right|^2=g^2+s^2T^2=1-s^2(1-c^2-T^2)=1-ks^2 .
$$
Put $A=\sum\langle v_j,e_j\rangle$, $B=\sum\langle v_j,n_j\rangle$ and $J=\mathrm{Re}(A\overline B)$. Then
$$
\begin{aligned}
\left|\sum\langle v_j,q_j\rangle\right|^2&=g^2|A|^2+s^2|B|^2\pm2gsJ,\\
R^2&=c^2|A|^2+|B|^2+2cJ .
\end{aligned}
$$
Choose the sign that makes $\pm J\ge0$. Since $g^2-s^2c^2=1-s^2\ge0$, we have $g\ge sc\ge0$. Comparing term by term, the first line is at least $s^2R^2$.

**Step 4 (a second bound).** *If $k>0$ and $rP\le k$, then $k\,M(r)^2\ge k+r^2R^2$.* Take $s=rR/\sqrt{k(k+r^2R^2)}$. This is at most $1$, because $rRP\le rP\le k$ gives $r^2R^2(1-k)\le k^2$. Steps 1 and 3 give
$$
M(r)\ \ge\ \sqrt{1-ks^2}+r\,s\,R\ =\ \sqrt{\frac{k+r^2R^2}k} .
$$

**Step 5 (the number $p$).** Let $f(x)=(1-x^2)^2-r^2(2x^2+tx-1)$. Then $f(0)=1+r^2>0$ and $f(1)=-r^2(1+t)<0$, so $f$ has a zero in $(0,1)$. If $p<q$ were two zeros in $(0,1)$, then $(1-p^2)^2>(1-q^2)^2$, but $r^2(2p^2+tp-1)<r^2(2q^2+tq-1)$. This is impossible, because at a zero the two expressions are equal. So there is exactly one zero $p$.

**Step 6 (one inequality).** *For every $P\ge0$, with $k=1-P^2$,*
$$
(P+t)^2\,k\ \le\ \Phi(r,t)^2\,(k+r^2),
$$
*with equality for $P=p$.* Let $D=2p^2+tp-1$. Then $(1-p^2)^2=r^2D$, so $D>0$ and $\Phi(r,t)^2=D(p+t)/p$. Multiply the claim by $p$ and use $Dr^2=(1-p^2)^2$. It becomes
$$
(p+t)\left[kD+(1-p^2)^2\right]-p(P+t)^2k\ \ge\ 0 .
$$
Expanding with $k=1-P^2$ shows that the left side equals
$$
(P-p)^2\left(pP^2+2p(p+t)P+t+tp^2+p^3\right),
$$
which is not negative, and is $0$ for $P=p$.

**Step 7 (the upper bound).** *We show $P+tR\le\Phi(r,t)\,M(r)$.*

*Case A: $k>0$ and $rP\le k$.* First,
$$
(P+tR)^2(k+r^2)\le(P+t)^2(k+r^2R^2),
$$
since the right side minus the left side equals
$$
(1-R)\left[kt\left(2P+t(1+R)\right)-r^2P\left(P(1+R)+2tR\right)\right].
$$
Here $kt\ge rP\cdot r=r^2P$. With $2P\ge P(1+R)$ and $t(1+R)\ge2tR$ the bracket is not negative. Now multiply by $k$ and use Step 6 and then Step 4:
$$
(P+tR)^2(k+r^2)\,k\ \le\ (P+t)^2k\,(k+r^2R^2)\ \le\ \Phi(r,t)^2(k+r^2)\,k\,M(r)^2 .
$$
Cancel $(k+r^2)k$.

*Case B: $rP\ge k$.* Then $P>0$, since $P=0$ would give $k=1$. We have $(P+tR)(P+r)\le(P+t)(P+rR)$, because the difference of the two sides is $P(t-r)(1-R)$. With $M(r)\ge P+rR$ this gives
$$
\frac{P+tR}{M(r)}\ \le\ \frac{P+t}{P+r} .
$$
Let $p_1$ in $(0,1)$ be the number with $p_1^2+rp_1=1$. The assumption says $P^2+rP\ge1$, so $P\ge p_1$. Since $t>r$, the last fraction is at most $\frac{p_1+t}{p_1+r}$. Now apply Step 6 to $p_1$ in place of $P$. Here $k=1-p_1^2=rp_1$, and $p_1(p_1+r)=1$, so
$$
\frac k{k+r^2}=\frac{p_1}{p_1+r}=\frac1{(p_1+r)^2} .
$$
Step 6 therefore says $\frac{p_1+t}{p_1+r}\le\Phi(r,t)$.

If $k=0$, then $rP\ge k$. So one of the two cases always holds. With Step 2, $\|u+t\zeta_0v\|\le\Phi(r,t)\,M(r)$ for every phase $\zeta_0$, and therefore $M(t)\le\Phi(r,t)\,M(r)$.

**Step 8 (the value is attained).** Take unit vectors $e_1\in H_1$, $e_2\in H_2$, put $a=\frac{1+p}2$, $b=\frac{1-p}2$, and
$$
u=(ae_1,-be_2),\qquad v=\left(\tfrac12e_1,\tfrac12e_2\right).
$$
Both vectors have norm $1$, and $4ab=1-p^2$. With $\zeta=1$ we get $M(t)\ge\left(a+\frac t2\right)+\left(\frac t2-b\right)=p+t$. For any phase $\zeta$ let $x$ be its real part, and let $A=|a+\frac r2\zeta|$, $B=|-b+\frac r2\zeta|$. Then $A^2=a^2+\frac{r^2}4+arx$ and $B^2=b^2+\frac{r^2}4-brx$, so
$$
\frac{A^2}a+\frac{B^2}b=a+b+\frac{r^2}4\left(\frac1a+\frac1b\right)=1+\frac{r^2}{1-p^2} .
$$
By the Cauchy–Schwarz inequality $(A+B)^2\le(a+b)\left(\frac{A^2}a+\frac{B^2}b\right)$. Hence $M(r)^2\le1+\frac{r^2}{1-p^2}$, and by the case of equality in Step 6
$$
\left(\frac{M(t)}{M(r)}\right)^2\ \ge\ \frac{(p+t)^2(1-p^2)}{1-p^2+r^2}=\Phi(r,t)^2 .
$$
Together with Step 7 the quotient equals $\Phi(r,t)$. This proves Theorem 1. $\square$

## 5. Proof of Theorem 2 and Corollary 3

**Corollary 3.** For $t=1$ we have $2p^2+p-1=(2p-1)(1+p)$ and $(1-p^2)^2=(1-p)^2(1+p)^2$. Dividing the equation for $p$ by $1+p$ gives the stated one. In Step 6 we saw $\Phi^2=D(p+t)/p$. For $t=1$ this is $(2p-1)(1+p)^2/p$. $\square$

**Theorem 2, upper bound.** Let $u,v$ be unit vectors and $0\le r\le1$. If $r=0$ or $r=1$, then $(1+r)M(1)/M(r)\le2$, because $M(0)=1$ and $M(1)\le2$. Let $0<r<1$. By Theorem 1 with $t=1$ and by the case of equality in Step 6,
$$
(1+r)^2\left(\frac{M(1)}{M(r)}\right)^2\ \le\ (1+r)^2\,\Phi(r,1)^2=(1+p)^2\,\frac{(1+r)^2(1-p^2)}{1-p^2+r^2}\ \le\ (1+p)^2(2-p^2).
$$
For the last step put $k=1-p^2$. Then $(1+k)(k+r^2)-(1+r)^2k=(r-k)^2\ge0$. Finally, the number $d$ satisfies $2d^2+d-2=0$, and with this
$$
(1+d)^2(2-d^2)-(1+p)^2(2-p^2)=(p-d)^2\left(p^2+2(1+d)p+3d^2+4d-1\right)\ \ge\ 0 .
$$

**Theorem 2, the value is attained.** Use the pair of Step 8 with $p=d$, $t=1$ and $r=1-d^2$. Then $M(1)\ge1+d$ and $M(r)^2\le1+\frac{r^2}{1-d^2}=2-d^2$, so
$$
(1+r)\frac{M(1)}{M(r)}\ \ge\ \frac{(2-d^2)(1+d)}{\sqrt{2-d^2}}=(1+d)\sqrt{2-d^2} .
$$
This pair is the one that Li, Zhao and Li use in the complex $\ell_1$ plane, with $1$ replaced by $e_1$ and $e_2$. For the closed form, $2d^2+d-2=0$ gives $(1+d)^2(2-d^2)=\frac{11}4+\frac{17}8d=\frac{71+17\sqrt{17}}{32}$. $\square$

## 6. What Lean checks

The Lean 4 proof covers the following statements, for all nonzero complex inner product spaces $H_1,H_2$. The theorem table of this study gives the names and line numbers.

- Theorem 1: the number $p$ exists and is unique, and the set of all quotients $M(t)/M(r)$ has a greatest element, which is $\Phi(r,t)$.
- Corollary 3, for every $p$ in $(0,1)$ that satisfies its equation.
- Theorem 2, except the closed form with $71+17\sqrt{17}$ and the decimals: the set of quotients in the definition of the constant has a greatest element, which is $(1+d)\sqrt{2-d^2}$.
- The maximum over all rotations in the definition of $M$ is attained, in every complex normed space.

The following is written only: the closed form and the decimals, the worked example, the remark on three summands, the bound $1+t-r$ and the statements about other spaces in Section 1, the remark on the Grothendieck constant in Section 7, the statements in Section 8, and the results of [1] and [3] in the generality stated there (the range of the constant, the case of Hilbert spaces, formula (2) of [1] for all Banach spaces, the value $2-r$ for the maximum norm, and the result on Jarosz constants). The special cases used here are proved again in Lean: Step 1, the pair of Step 8 with the lower bound in Theorem 2, and also the case $H_1=H_2=\mathbf C$ of Theorem 2, which is from [2]. In Lean, Theorem 2 is proved directly from Steps 1 to 4, as in [2], and not from Theorem 1. A small program tests the identities in exact arithmetic and compares the formula with random pairs of vectors.

## 7. Prior work and credit

- The constant, its range, formula (2) of [1] (our Step 1), the lower bound for the complex $\ell_1$ plane, the pair of vectors in Step 8, and the value $2-r$ for the norm $\max(|x_1|,|x_2|)$ are due to Li, Zhao and Li [1].
- The case $H_1=H_2=\mathbf C$ of Theorem 2, and the interpolation of Step 3 in that case, are from the companion study [2]. The inequality $\sqrt{1-ks^2}+rsR\le M(r)$, which Step 4 uses, also follows from a theorem of Davie, Haagerup and Tonge [4], that the complex Grothendieck constant for $2\times2$ matrices is $1$. For $H_1=H_2=\mathbf C$, Section 8 of [2] says how. The theorem gives it for all $H_1,H_2$: there are complex numbers $x_j,y_j$ with $|x_j|^2+|y_j|^2=\|u_j\|^2+r^2\|v_j\|^2$ and $x_j\overline{y_j}=r\langle u_j,v_j\rangle$. Then $\|a\otimes u_j+r\,b\otimes v_j\|=\|x_ja+y_jb\|$ for all unit vectors $a,b$ of a Hilbert space, and the theorem applies to the matrix with columns $(x_j,y_j)$. It says that the sum of these two norms is at most $M(r)$. Pairing with the unit vectors $\sqrt{1-s^2}\,\varepsilon_1\otimes e_j+s\,\varepsilon_2\otimes f_j$, where $\varepsilon_1,\varepsilon_2$ are orthonormal, gives the inequality for suitable $a$ and $b$. Our proof does not use this.
- The idea of replacing the coordinates of $\ell_p^n$ by Hilbert spaces is not new either. In [3] Li, Zhao and Li proved that this replacement does not change the two Jarosz constants. These are the infimum of $\max_\zeta\|u+\zeta v\|$ and the supremum of $\min_\zeta\|u+\zeta v\|$ over unit vectors $u,v$. Only one radius occurs there, and the result holds for any number $n\ge2$ of summands and $1\le p<\infty$ (Theorem 2.1 there).

What we add is the exact largest quotient for every pair of radii $0<r<t$, and the step from $\mathbf C$ to Hilbert spaces for this problem. An expert would find both short and the methods standard. We did not find the question in print, so we call this a note and not an answer to an open problem. Novelty is not established.

## 8. Limits

- We do not know the largest quotient or the constant for three or more summands. We also do not know whether the constant of $H_1\oplus_1\dots\oplus_1H_n$ is that of $\ell_1^n$ for all nonzero complex inner product spaces $H_1,\dots,H_n$, as it is for $n=2$.
- Step 3 needs two summands, because one phase makes two real parts equal, but in general not three.
- For $t\le r$ the theorem says nothing. There $M(t)\le M(r)$, because $u+t\zeta v$ lies on the segment from $u-r\zeta v$ to $u+r\zeta v$.

## 9. References

[1] H. Li, Y. Zhao and Y. Li. *A circular Dunkl–Williams constant in complex Banach spaces.* [arXiv:2612.38658v1](https://arxiv.org/abs/2612.38658v1), 23 December 2026.

[2] OAMD-2026-0017. *The circular Dunkl–Williams constant of the complex $\ell_1$ plane.* Companion study in this collection, 2026. AI-generated, not peer reviewed.

[3] H. Li, Y. Zhao and Y. Li. *Jarosz constants of complex Banach spaces and sharp weighted polarization on the circle.* [arXiv:2612.28383v1](https://arxiv.org/abs/2612.28383v1), 17 December 2026.

[4] A. Tonge. *The complex Grothendieck inequality for $2\times2$ matrices.* Bulletin de la Société Mathématique de Grèce (N.S.) 27 (1986), 133–136. We read the version in [report TR/04/85 of Brunel University](https://bura.brunel.ac.uk/bitstream/2438/2310/1/TR_04_85.pdf) (1985). That Davie and Haagerup proved it independently is said in G. Pisier, [arXiv:1101.4195](https://arxiv.org/abs/1101.4195).
