# The best block coefficient for the quadratic mean of a sectorial matrix

## 1. The question

The absolute value of a complex number $z$ controls $z$, and absolute values add up well:
$|z+w|\le|z|+|w|$. A square complex matrix $T$ also has an absolute value, $|T|=(T^*T)^{1/2}$. It is the
positive semidefinite square root of $T^*T$, where $T^*$ is the conjugate transpose. But
$|A+B|\le|A|+|B|$ is false for matrices in general. Here $X\le Y$ means that $Y-X$ is positive
semidefinite.

A common repair uses a larger square matrix. A positive semidefinite matrix $P$ **dominates** $T$ if

$$\begin{pmatrix}P&T\\ T^*&P\end{pmatrix}\ge0 .$$

The set of all such $P$ is called $\mathcal D(T)$. Domination adds up: if $P_1$ dominates $T_1$ and $P_2$
dominates $T_2$, then $P_1+P_2$ dominates $T_1+T_2$. So bounds for sums follow from bounds for single
matrices, and one wants $P$ as small as possible.

Good candidates for $P$ treat $T$ and $T^*$ alike. For $p\ge1$ the **symmetric power mean** of order $p$ is

$$|T|_p=\Bigl(\frac{|T|^p+|T^*|^p}{2}\Bigr)^{1/p},\qquad |T|_2=\Bigl(\frac{T^*T+TT^*}{2}\Bigr)^{1/2}.$$

This study is about $|T|_2$, the quadratic mean. For every matrix $T$, the multiple $\sqrt2\,|T|_2$ dominates $T$.
The number $\sqrt2$ cannot be lowered in general. The $2\times2$ matrix with a $1$ in the upper right corner and
zeros elsewhere has $|T|_2=\frac1{\sqrt2}I$, and $\lambda I$ dominates it only if $\lambda\ge1$.

M. Alakhrass [1] asked how much better one can do for matrices that behave more like positive numbers. For
$0\le\alpha<\pi/2$, a matrix $T$ is **sectorial of angle $\alpha$** if every number $x^*Tx$ with $\|x\|=1$ lies in
the sector

$$S_\alpha=\{z\in\mathbb C:\ \operatorname{Re}z>0,\ |\operatorname{Im}z|\le(\tan\alpha)\operatorname{Re}z\}.$$

Lemma 5.1 of [1] proves that $c_p(\alpha)\,|T|_p$ dominates $T$ for every $p\ge1$, where
$c_p(\alpha)=\min\{2^{1/p},1/\cos\alpha\}$. Theorem 5.1 of [1] turns this into triangle inequalities for sums.
Remark 5.1 of [1], which looks at the case $p=2$ first, ends with the sentence:

> The optimality of the finite-$p$ coefficient $c_p(\alpha_k)$ for general positive sectorial angles
> remains open.

**What was known before this study.** For $0<\alpha<\pi/2$ the coefficient $c_p(\alpha)$ is not optimal for any $p\ge1$. This is not our
finding. A Zenodo record of Z. He [6] of 5 December 2026, now removed, gave the smaller coefficient
$d_p(\alpha)=(2/(1+\cos^{2p}\alpha))^{1/p}$. We know only its abstract, which adds: "The result does not determine the least coefficient at
positive angles". A public note [2] of 17 December 2026 proposed the same $d_p(\alpha)$, with a sketch of a proof, and called the best
coefficient "a separate question". Section 7 of our note [3] gives a full written proof that $d_p(\alpha)$ is a valid coefficient for every $p\ge1$. A theorem of Drury [7] shows that $\sqrt{1+\sin^2\alpha}$ is a valid coefficient for every $p\ge1$ (Section 9).
For $p=1$ it cannot be lowered. That is shown in our verified note [3], which is not claimed as a discovery.

**What this study adds.** For $p=2$ we find the best coefficient exactly. For every angle with $0<\alpha<\pi/2$ it is smaller than $c_2(\alpha)$, $d_2(\alpha)$ and
$\sqrt{1+\sin^2\alpha}$. For $\alpha=0$ all these numbers are $1$. For $0<\alpha<\pi/2$ and every order $p$ other than $1$ and $2$ the best coefficient stays open.

**Notation.** In [1] and here, $c_p(\alpha)$ is the number $\min\{2^{1/p},1/\cos\alpha\}$. For $0<\alpha<\pi/2$ it is larger than the least constant. For $\alpha=0$ it is $1$, and this is the least constant for
every $p\ge1$: here $T$ is positive definite, so $|T|_p=T$, and the $1\times1$ matrix $T=(1)$ needs the coefficient $1$. We write $\mu$ for the least
constant at $p=2$.

## 2. The theorem

**Theorem** (order $p=2$). Let $0<\alpha<\pi/2$ and $s=\sin\alpha$. Let $g>1$ be the number with $g+1/g=2+s^2$, that is
$g=\frac12(2+s^2+s\sqrt{4+s^2})$. Put

$$\mu=\frac{g}{\sqrt{2g-1}}=\Bigl(1+\frac{2s^2}{2-s^2+s\sqrt{4+s^2}}\Bigr)^{1/2}.$$

1. For every size $n$ and every $n\times n$ matrix $T$ that is sectorial of angle $\alpha$, the matrix $\mu\,|T|_2$
   dominates $T$. The same holds for $\mu\,P$ whenever $P\ge|T|_2$. In particular it holds for $\mu\,|T|_p$ with any $p\ge2$.
2. There is a $2\times2$ matrix $T$, sectorial of angle $\alpha$, for which $\gamma\,|T|_2$ does not dominate $T$ for
   any $\gamma<\mu$.
3. $1<\mu<\sqrt{1+\sin^2\alpha}<d_2(\alpha)<\min\{\sqrt2,1/\cos\alpha\}=c_2(\alpha)$.

Parts 1 and 2 say that $\mu$ is the least number $\gamma$ such that $\gamma|T|_2$ dominates $T$ for all $T$ in the class. This is a statement about
$p=2$ only. For $p>2$ part 1 gives a valid coefficient, and we do not claim that it is the best one.
"Best" always refers to this condition, unless we say otherwise. The number $\mu$ is also the least one for each fixed size $n\ge2$: put the $2\times2$ matrix and an identity matrix on the diagonal. For size one the least number is $1$. For $\alpha=0$ it is also $1$,
because then $T$ is positive definite and $|T|_2=T$. All numbers in part 3 are then equal to $1$, so part 3 needs $\alpha>0$.

| Angle $\alpha$ | Best for $p=2$ (this study) | Best for $p=1$ [3] | $d_2(\alpha)$ from [6], [2] | $c_2(\alpha)$ from [1] |
|---|---|---|---|---|
| $30^\circ$ | $1.0862$ | $1.1180$ | $1.1314$ | $1.1547$ |
| $45^\circ$ | $2/\sqrt3\approx1.1547$ | $1.2247$ | $1.2649$ | $1.4142$ |
| $60^\circ$ | $1.2158$ | $1.3229$ | $1.3720$ | $1.4142$ |

The function $g/\sqrt{2g-1}$ increases for $g>1$, and $g$ increases with $\alpha$. As $\alpha$ tends to $90^\circ$, $g$ tends to
$\varphi^2$, where $\varphi=(1+\sqrt5)/2$ is the golden ratio, and $\mu$ tends to $\varphi^2/\sqrt{2\varphi^2-1}=\sqrt\varphi\approx1.2720$.
So for every angle below $90^\circ$ the best coefficient stays below $\sqrt\varphi$, while a general matrix can need $\sqrt2$.

## 3. A worked example

Take $\alpha=45^\circ$. Then $s^2=\frac12$, $g=2$ and $\mu=2/\sqrt3$. With the golden ratio $\varphi$ let

$$T=\begin{pmatrix}\varphi^2&i\\ i&\varphi^{-2}\end{pmatrix}.$$

*It is sectorial of angle $45^\circ$.* For $z=(z_1,z_2)$ the real part of $z^*Tz$ is $\varphi^2|z_1|^2+\varphi^{-2}|z_2|^2$, which is
positive for $z\ne0$. The imaginary part is $2\operatorname{Re}(\bar z_1z_2)$. Its modulus is at most the real part, because
$2|z_1||z_2|\le\varphi^2|z_1|^2+\varphi^{-2}|z_2|^2$.

*Its quadratic mean.* The off-diagonal entries of $T^*T$ and $TT^*$ cancel in the sum, and
$\frac12(T^*T+TT^*)$ is diagonal with entries $\varphi^4+1=3\varphi^2$ and $\varphi^{-4}+1=3\varphi^{-2}$. So $|T|_2$ is diagonal
with entries $\sqrt3\,\varphi$ and $\sqrt3/\varphi$.

*It needs the full coefficient.* If $\gamma|T|_2$ dominates $T$, then
$\gamma\,(x^*|T|_2x+w^*|T|_2w)\ge2\operatorname{Re}(w^*Tx)$ for all vectors $x,w$. Take $x=(1,-i/\varphi)$ and $w=(1,i/\varphi)$. Then
$x^*|T|_2x=w^*|T|_2w=\sqrt3(\varphi+\varphi^{-3})=3\sqrt3/\varphi$ and $w^*Tx=\varphi^2+2\varphi^{-1}-\varphi^{-4}=6/\varphi$. So
$\gamma\ge6/(3\sqrt3)=2/\sqrt3$.

## 4. Notation and the first step

Write $\langle a,b\rangle=b^*a$, $S=|T|_2$, $t=\tan\alpha$, and $T=R+iJ$ with $R,J$ Hermitian. Since $T^*T+TT^*=2(R^2+J^2)$,

$$S^2=R^2+J^2 .$$

Being sectorial of angle $\alpha$ means $R>0$ and $-tR\le J\le tR$. The matrix $S$ is invertible, because $Sx=0$ gives $\|Rx\|^2+\|Jx\|^2=0$,
so $Rx=0$ and $x=0$. A positive semidefinite $P$ dominates $T$ exactly when
$\langle Px,x\rangle+\langle Pw,w\rangle\ge2\operatorname{Re}\langle Tx,w\rangle$ for all $x,w$. This is the definition of a positive semidefinite
block matrix, evaluated at the pair $(w,-x)$.

**Step 1. A trace inequality.** For every $n\times n$ matrix $Z$,

$$\operatorname{Re}\operatorname{tr}\bigl(Z^*RZR+Z^*JZJ\bigr)\ \le\ \operatorname{tr}\bigl(Z^*SZS\bigr).\qquad(1)$$

If $X_1\otimes X_2$ stands for the linear map $Z\mapsto X_1ZX_2$ on matrices, this says $\frac12(T\otimes T^*+T^*\otimes T)\le S\otimes S$.

*Proof.* The linear map $W(Z)=SZS-RZR-JZJ$ is self-adjoint for the inner product $\operatorname{tr}(X^*Y)$. If (1) fails, $W$ has a
negative eigenvalue: $W(Z)=\ell Z$ with $Z\ne0$ and $\ell<0$. Put $Y=S^{-1}ZS$, so $SY=ZS$. Then

$$\operatorname{Re}\operatorname{tr}Y^*(RZR+JZJ)=\operatorname{tr}\bigl(Y^*SZS\bigr)-\ell\operatorname{Re}\operatorname{tr}(Y^*Z)>\operatorname{tr}\bigl((ZS)^*ZS\bigr),$$

because $\operatorname{tr}(Y^*Z)=\operatorname{tr}(SZ^*S^{-1}Z)=\|S^{-1/2}ZS^{1/2}\|_2^2>0$, where $\|X\|_2^2=\operatorname{tr}X^*X$. On the other hand
$\operatorname{tr}(Y^*RZR)=\operatorname{tr}((RY)^*(ZR))$, and the same holds for $J$. From
$2\operatorname{Re}\operatorname{tr}(X_1^*X_2)\le\|X_1\|_2^2+\|X_2\|_2^2$ we get

$$\begin{aligned}\operatorname{Re}\operatorname{tr}Y^*(RZR+JZJ)&\le\tfrac12\operatorname{tr}\bigl(Y^*(R^2+J^2)Y\bigr)+\tfrac12\operatorname{tr}\bigl(Z(R^2+J^2)Z^*\bigr)\\
&=\tfrac12\|SY\|_2^2+\tfrac12\|ZS\|_2^2=\|ZS\|_2^2 .\end{aligned}$$

This is a contradiction. $\square$

## 5. Proof of part 1

**Step 2. Two dimensions are enough.** We show $|\langle Tx,w\rangle|^2\le \mu^2\langle Sx,x\rangle\langle Sw,w\rangle$ for all $x,w$. This gives
$2\operatorname{Re}\langle Tx,w\rangle\le \mu(\langle Sx,x\rangle+\langle Sw,w\rangle)$, which is part 1 for $S$, and then also for every $P\ge S$.

Let $x\ne0$. For $Z=xx^*$ inequality (1) reads $|\langle Tx,x\rangle|^2\le\langle Sx,x\rangle^2$. As $\mu\ge1$, this settles the case where $w$ is
a multiple of $x$. Otherwise choose $x_1,x_2$ with the same span as $x,w$, with $\langle Sx_1,x_1\rangle=\langle Sx_2,x_2\rangle=1$,
$\langle Sx_1,x_2\rangle=0$ and $x$ a multiple of $x_1$. Let $M=\begin{pmatrix}m_{11}&m_{12}\\ m_{21}&m_{22}\end{pmatrix}$ with
$m_{ij}=\langle Tx_j,x_i\rangle$, and $M=A+iB$ with $A,B$ Hermitian. For $Z=\sum_{i,j}\zeta_{ij}x_ix_j^*$ with a Hermitian $2\times2$ matrix
$\zeta$, inequality (1) becomes

$$\operatorname{tr}(\zeta A\zeta A)+\operatorname{tr}(\zeta B\zeta B)\le\operatorname{tr}(\zeta^2).\qquad(2)$$

Also $A>0$ and $-tA\le B\le tA$. If $x=\xi x_1$ and $w=\beta_1x_1+\beta_2x_2$, the Cauchy–Schwarz inequality gives
$|\langle Tx,w\rangle|^2\le|\xi|^2(|\beta_1|^2+|\beta_2|^2)(|m_{11}|^2+|m_{21}|^2)$, and $\langle Sx,x\rangle=|\xi|^2$,
$\langle Sw,w\rangle=|\beta_1|^2+|\beta_2|^2$. So it remains to prove

$$|m_{11}|^2+|m_{21}|^2\le \mu^2 .\qquad(3)$$

Put $D=|\det M|$ and

$$\delta=\det A+\det B=\operatorname{Re}(m_{11}\overline{m_{22}})-\tfrac12\bigl(|m_{12}|^2+|m_{21}|^2\bigr).$$

The numbers $\operatorname{tr}M^*M$, $D$ and $\delta$ do not change when $M$ is multiplied by a complex number of modulus $1$. Condition (2) does not
change either, since its left side is $\operatorname{Re}\operatorname{tr}(\zeta M\zeta M^*)$.

**Step 3. The main inequality:** $\operatorname{tr}M^*M\le2$, $D\le1$ and

$$\operatorname{tr}M^*M\ \le\ 1-\delta+D(1+\delta).\qquad(4)$$

*Proof.* The first claim is (2) for $\zeta=I$, and $2D\le\operatorname{tr}M^*M$ always holds. For (4) multiply $M$ by a number of modulus $1$ so that
$\operatorname{tr}M$ is real. Every Hermitian $2\times2$ matrix has the form
$\begin{pmatrix}y_0+y_3&y_1-iy_2\\ y_1+iy_2&y_0-y_3\end{pmatrix}$ with a real number $y_0$ and a real vector $y=(y_1,y_2,y_3)$. Let
$(a_0,a)$ and $(0,b)$ belong to $A$ and $B$ in this way, and put $u=a_0^2$, $v=|a|^2$, $\omega=|b|^2$. Then

$$\operatorname{tr}M^*M=2(u+v+\omega),\qquad\delta=u-v-\omega,\qquad\operatorname{Re}\det M=u-v+\omega .$$

If $\zeta$ belongs to $(y_0,y)$, then $\operatorname{tr}(\zeta A)=2(a_0y_0+a\cdot y)$. With $\operatorname{tr}X^2=(\operatorname{tr}X)^2-2\det X$ for
$X=\zeta A$ and $X=\zeta B$, condition (2) becomes

$$2(a_0y_0+a\cdot y)^2+2(b\cdot y)^2\le(1+\delta)y_0^2+(1-\delta)|y|^2 .\qquad(5)$$

The choices $(1,0)$ and $(0,y)$ show $-1\le\delta\le1$. Now take $y_0=(1-\delta)a_0$ and $y=(1+\delta)a$, and let
$E=(1-\delta)u+(1+\delta)v\ge0$. Then (5) without the term $2(b\cdot y)^2$ reads $2E^2\le(1-\delta^2)E$. So $2E\le1-\delta^2$, also when
$E=0$. Here $2E=2(u+v)-2\delta(u-v)$ and $u-v=\frac12(\delta+u-v+\omega)$. Hence $2(u+v)\le1+\delta(u-v+\omega)$. Add
$2\omega=(u-v+\omega)-\delta$ to both sides:

$$\operatorname{tr}M^*M\le1-\delta+(1+\delta)(u-v+\omega)=1-\delta+(1+\delta)\operatorname{Re}\det M .$$

As $1+\delta\ge0$ and $\operatorname{Re}\det M\le D$, this proves (4). $\square$

**Step 4. The sector gives** $\delta\ge(1-2s^2)D$. We return to the original $M$, before it was multiplied by a number. Write
$M=A^{1/2}(I+iG)A^{1/2}$ with $G$ Hermitian. The eigenvalues of $G$ lie between $-t$ and $t$, so they are $\tan\theta_1,\tan\theta_2$ with
$|\theta_1|,|\theta_2|\le\alpha$. Then $\delta=\det A\,(1+\tan\theta_1\tan\theta_2)$ and
$D=\det A\,|1+i\tan\theta_1||1+i\tan\theta_2|$. So

$$\delta=D\cos(\theta_1-\theta_2)\ge D\cos2\alpha=(1-2s^2)D .$$

**Step 5. The end.** By (4), Step 4 and $D\le1$, $\operatorname{tr}M^*M\le1+D-\delta(1-D)\le1+2s^2D+(1-2s^2)D^2$. Let
$X=|m_{11}|^2+|m_{21}|^2$ and $Y=|m_{12}|^2+|m_{22}|^2$. Then $X+Y=\operatorname{tr}M^*M$, and $D^2\le XY$ by Hadamard's inequality. For $X>0$
we obtain

$$X+\frac{D^2}X\le1+2s^2D+(1-2s^2)D^2 .\qquad(6)$$

Let $e=\mu^2-1=\frac{(g-1)^2}{2g-1}$. From $s^2=\frac{(g-1)^2}g$ one gets

$$\frac1{\mu^2}-1+2s^2=\frac{2g-1}{g^2}-1+\frac{2(g-1)^2}{g}=\frac{(g-1)^2(2g-1)}{g^2}=\frac{s^4}e .$$

Therefore

$$\mu^2+\frac{D^2}{\mu^2}-1-2s^2D-(1-2s^2)D^2=\frac{(e-s^2D)^2}e\ge0 .$$

Together with (6) this gives $X+D^2/X\le \mu^2+D^2/\mu^2$, that is
$(X-\mu^2)\bigl(1-\frac{D^2}{X\mu^2}\bigr)\le0$. If $X>\mu^2$, then $X\mu^2>1\ge D^2$ and the left side would be positive. So $X\le \mu^2$, which
is (3).

For $p\ge2$ one has $|T|_2\le|T|_p$ (Proposition 2.3 of [1]), so part 1 covers $\mu\,|T|_p$. $\square$

## 6. Proof of parts 2 and 3

**The extremal matrix.** Here $1<g<3$, because $(g-1)^2=s^2g<g$. Also $g(1-s^2)=3g-1-g^2>0$. Put
$h=\sqrt{2g-1}$, $k=\sqrt{3g-1}$, $l=\sqrt{3-g}$, and

$$T=\begin{pmatrix}A&iB\\ iB&C\end{pmatrix},\quad A=\frac{h^2l+k}2,\quad C=\frac{h^2l-k}2,\quad B=(g-1)^{3/2},$$

$$S=\begin{pmatrix}s_1&0\\0&s_2\end{pmatrix},\quad s_1=\frac{h(k+l)}2,\quad s_2=\frac{h(k-l)}2 .$$

In this section $A,B,C$ are these numbers, not the matrices of Section 5.

*$T$ is sectorial of angle $\alpha$.* One computes $AC=(g-1)(3g-1-g^2)$. This is positive and $A>0$, so $C>0$. Moreover
$\frac{B^2}{AC}=\frac{(g-1)^2}{3g-1-g^2}=\frac{s^2}{1-s^2}=\tan^2\alpha$. For a vector $z$ the real part of $z^*Tz$ is $A|z_1|^2+C|z_2|^2$ and the
imaginary part is $2B\operatorname{Re}(\bar z_1z_2)$, of modulus at most $2\tan\alpha\sqrt{AC}\,|z_1||z_2|\le\tan\alpha\,(A|z_1|^2+C|z_2|^2)$.

*$S=|T|_2$.* The matrix $\frac12(T^*T+TT^*)$ is diagonal with entries $A^2+B^2$ and $C^2+B^2$, and
$s_1^2=\frac{(2g-1)(g+1+kl)}2=A^2+B^2$, $s_2^2=\frac{(2g-1)(g+1-kl)}2=C^2+B^2$. Since $k>l$, both $s_1$ and $s_2$ are positive.

*The bound.* As $\mu=g/h$,

$$\mu s_1-A=\frac{(g-1)(k-l)}2,\qquad \mu s_2+C=\frac{(g-1)(k+l)}2,$$

$$(\mu s_1-A)(\mu s_2+C)=\frac{(g-1)^2(k^2-l^2)}4=(g-1)^3=B^2 .$$

Let $\kappa=\mu s_1-A>0$, $x=(B,-i\kappa)$ and $w=(B,i\kappa)$. Then
$\langle Sx,x\rangle=\langle Sw,w\rangle=s_1B^2+s_2\kappa^2$ and $\langle Tx,w\rangle=AB^2+2B^2\kappa-C\kappa^2$. If $\gamma S$ dominates $T$, then
$\gamma(s_1B^2+s_2\kappa^2)\ge AB^2+2B^2\kappa-C\kappa^2$. The right side equals $\mu(s_1B^2+s_2\kappa^2)$, because the difference is
$\kappa B^2+\kappa^2(\mu s_2+C)-2B^2\kappa=0$. So $\gamma\ge \mu$. For $\alpha=45^\circ$ this is the example of Section 3.

**Part 3.** The number $e=\mu^2-1=2s^2/(2-s^2+s\sqrt{4+s^2})$ is positive, and it is smaller than $s^2$ because $\sqrt{4+s^2}>s$. With $u=s^2$,
$2-(1+u)(1+(1-u)^2)=u^2(1-u)>0$, which says $1+s^2<d_2(\alpha)^2$. Finally $d_2(\alpha)<\sqrt2$, and $d_2(\alpha)<1/\cos\alpha$ because
$2\cos^2\alpha<1+\cos^4\alpha$. $\square$

## 7. What follows for sums

**A better triangle inequality.** Theorem 5.1 of [1] uses its coefficient only through Lemma 5.1 of [1]. So for $p=2$ all its conclusions hold
with the smaller coefficient. The abstract of [6] makes the same step for $d_p(\alpha)$. If $T_1,\dots,T_m$ are sectorial of angles $\alpha_1,\dots,\alpha_m$ and $\mu(\alpha)$ is the number of our theorem,
with $\mu(0)=1$, then for every unitarily invariant norm

$$\Bigl\|\sum_kT_k\Bigr\|\le\Bigl\|\sum_k\mu(\alpha_k)\,|T_k|_2\Bigr\| .\qquad(7)$$

**Is the coefficient best for sums?** This is a different question. Let all angles be equal to $\alpha$ and take the operator norm. Then $\mu(\alpha)$ is the least real
number $\gamma$ such that $\|\sum_kT_k\|\le\gamma\,\|\sum_k|T_k|_2\|$ for all finite sums of matrices of all sizes. In other words, it is the least
coefficient $\gamma\ge0$ that can replace $\mu(\alpha)$ in (7). Without the condition $\gamma\ge0$ this would be false, because the coefficient in (7) stands inside the
norm, and $-\mu(\alpha)$ gives the same right side. For $\alpha=0$ every $T_k$ is positive definite, so $|T_k|_2=T_k$ and the least number is $1$. From here on let $0<\alpha<\pi/2$. The argument is that of Section 6, Step 7 of our note [3], with $|T|_2$ in place of
$|T|_1$. We repeat it. Let $T$ and $S=|T|_2$ be as in Section 6 and
$M=S^{-1/2}TS^{-1/2}$. A multiple $\gamma S$ dominates $T$ exactly when $\|M\|\le\gamma$ (Proposition 2.1 of [1]), so $\|M\|=\mu$. Let
$\rho=\|S^{-1}\|$, let $E\ge0$ satisfy $E^2=\rho I-S^{-1}$, and fix an integer $r\ge1$ with $r\ge\|ESE\|$. For $j=1,\dots,r$ and each sign let
$L_{j,\pm}$ be the column of $r+1$ blocks of size $2\times2$ whose first block is $S^{-1/2}$, whose block number $j+1$ is $\pm E$, and whose
other blocks are zero. Then $L_{j,\pm}^*L_{j,\pm}=\rho I$, so $V_{j,\pm}=\rho^{-1/2}L_{j,\pm}$ has orthonormal columns, and
$T_{j,\pm}=V_{j,\pm}TV_{j,\pm}^*$ has $|T_{j,\pm}|_2=V_{j,\pm}SV_{j,\pm}^*$. In the sum over all $j$ and both signs, terms with a single
factor $\pm E$ cancel. So $\rho\sum|T_{j,\pm}|_2$ is block diagonal with the blocks $2rI,2ESE,\dots,2ESE$ and has norm $2r$, while the first diagonal
block of $\rho\sum T_{j,\pm}$ is $2rM$, of norm $2r\mu$. Hence

$$\Bigl\|\sum T_{j,\pm}\Bigr\|\ge \mu\,\Bigl\|\sum|T_{j,\pm}|_2\Bigr\| .$$

The matrices $T_{j,\pm}$ are singular, so they are not sectorial. Replace each by $T_{j,\pm}+\varepsilon(I-V_{j,\pm}V_{j,\pm}^*)$ with $\varepsilon>0$. This is
unitarily similar to the block diagonal matrix with blocks $T$ and $\varepsilon I$, so it is sectorial of angle $\alpha$. Both norms change continuously,
and $\varepsilon\to0$ shows that every coefficient $\gamma\ge0$ valid for all sums satisfies $\gamma\ge \mu$. The same holds for inequality (3) of [1], a bound for $|\sum_kT_k|$ that contains a geometric mean and is not our (3), because it implies
the operator norm bound.

The proof uses $2r$ matrices of size $2(r+1)$, where $r$ depends on $\alpha$, for example 4 matrices of size 6 at $45^\circ$. So for each angle $\mu$ is also
the best coefficient for sums of $2r$ matrices. It stays the best one for every larger fixed number, because one can add matrices $\varepsilon I$ to the sum.
We do not claim that $2r$ is the smallest such number. The argument does not cover other norms. For the trace norm the coefficient $1$ is enough, since
$\operatorname{tr}|T|=\operatorname{tr}|T|_1\le\operatorname{tr}|T|_2$ and the trace norm satisfies the triangle inequality.

## 8. What Lean checks

The Lean 4 proof covers the following statements. The line numbers are in the theorem table of this study.

- Part 1 for all sizes, for $|T|_2$ and for every positive semidefinite $P\ge|T|_2$.
- Part 2, with the matrices of Section 6.
- The combined statement that $\mu$ is the least coefficient valid for all sizes together.
- The inequalities $1<\mu$, $\mu<\sqrt{1+\sin^2\alpha}$, $\mu<\sqrt2$, $\mu<1/\cos\alpha$ and $\mu<d_2(\alpha)$, and the equality of the two formulas for $\mu$.
- The facts used on the way, among them inequality (1), inequality (4) and Step 4 in real coordinates.

In Lean, $|T|_2$ is described as a positive semidefinite $S$ with $S^2=\frac12(T^*T+TT^*)$. The sector condition is the one of Section 1,
for unit vectors. Lean proves Step 4 by a direct computation with determinants instead of eigenvalues.

The following is written only: that a positive semidefinite square root exists and is unique, that $|T|_2\le|T|_p$ for $p\ge2$, the
inequality $\sqrt{1+\sin^2\alpha}<d_2(\alpha)<c_2(\alpha)$ as a separate statement, the limit $\sqrt\varphi$, the remarks on fixed sizes and on $\alpha=0$, all of Section 7, the derivation from Drury's theorem in Section 9, and the comparison with the wording of the source. The table, the worked example and the construction of Section 7 are checked
numerically by `tests/check.py`.

## 9. Prior work and credit

The problem, the coefficients $c_p(\alpha)$, the block method for sectorial sums and the statement that optimality is open are due to
Alakhrass [1]. The symmetric power means were introduced by Bourin and Zhang [4], as [1] reports. That $2^{1/p}$ is sharp in the triangle
inequality for arbitrary matrices is in [5], again as [1] reports.

**Smaller coefficients.** The coefficient $d_p(\alpha)$ appeared first in the record [6] and twelve days later in the note [2]. The record [6] was removed
from Zenodo on 18 December 2026. Its abstract is still in the DataCite register. We could not read the full text.

**Drury's theorem.** For a matrix $Z$ let $w(Z)$ be the largest value of $|x^*Zx|$ over unit vectors $x$. Drury [7] proved
$\|Z\|\le\sqrt{1+\sin^2\alpha}\;w(Z)$ for every $Z$ that is sectorial of angle $\alpha$, and that equality occurs. We know the paper through Li and
Wang [8], who prove the bound again and find all $2\times2$ matrices with equality. Both [6] and [2] point to this theorem. Apply it to
$Z=S^{-1/2}TS^{-1/2}$ with $S=|T|_p$. This matrix is sectorial of the same angle, and
$|\langle Tx,x\rangle|\le\langle|T|_1x,x\rangle\le\langle Sx,x\rangle$ gives $w(Z)\le1$. So $\|Z\|\le\sqrt{1+\sin^2\alpha}$, which means that
$\sqrt{1+\sin^2\alpha}$ is a valid coefficient for every $p\ge1$. The abstract of [6] says that Drury's bound already shows that $c_p(\alpha)$ is not
optimal for $1\le p\le2$. The note [3] adds a matrix which shows that the number cannot be lowered for $p=1$.

For $p=2$ and $0<\alpha<\pi/2$ this argument does not give the best value. The condition $w(Z)\le1$ corresponds to inequality (1) for test matrices of the form $xx^*$ only.
The full inequality (1) says more, and it gives the smaller number $\mu$. Reducing the problem to size two is also a step in [7], as [8] reports.

**What is standard and what we add.** Inequality (1) is an instance of a known principle: a Hermitian matrix $Z$ for which the block matrix with
rows $(X,Z)$ and $(Z,Y)$ is positive semidefinite lies below the geometric mean of $X$ and $Y$. It is applied to
$X=S^2\otimes I$ and $Y=I\otimes S^2$ with $S=|T|_2$, whose geometric mean is $S\otimes S$. What we add is the use of (1) to reduce the problem to size two without loss, the
inequality (4) there, and the extremal matrix. The construction for sums is from our note [3], and this study came out of a numerical remark there.

We found no earlier statement of the exact value for $p=2$. Novelty is not established. The question is three weeks old, and others are
working on it.

## 10. Limits

In this section $0<\alpha<\pi/2$.

- The exact value is known to us for $p=1$ and $p=2$ only. For all other orders the best coefficient is open. The matrices
  $\begin{pmatrix}x&it\\ it&1/x\end{pmatrix}$ with $t=\tan\alpha$ and $x\ge1$ give lower bounds for every order. For the orders $1.5$, $3$, $4$ and $8$ a
  numerical search over matrices of size two and three, at a few angles, found nothing larger than these lower bounds. This is no proof, and that search is not part of the files of
  this study. Our proof starts from $|T|_2^2=R^2+J^2$, and we know no replacement for this at other orders.
- "Best" refers to one number for the whole class of matrices of a given angle. Many matrices in the class need less.
- For sums, "best" means one coefficient $\gamma\ge0$ for every number and every size of the matrices, in the operator norm. Section 7 covers every fixed number of matrices that is large enough for the angle. For a single matrix we do not know the best constant in inequality (3) of [1].
- For every $p>2$ our $\mu$ is a valid coefficient, but we do not claim that it is the best one there. For a fixed angle and all large enough $p$ it is not, since the coefficient of [1] satisfies $c_p(\alpha)\le2^{1/p}<\mu$ there.
- We compared the first arXiv version of [1], the only one listed on 25 December 2026.

## 11. References

[1] M. Alakhrass. *Triangle inequalities for sectorial matrix sums.*
[arXiv:2612.03832v1](https://arxiv.org/abs/2612.03832v1), 2 December 2026.

[2] *Improve Alakhrass's finite-p sectorial matrix triangle coefficient.* Issue 45250 in the public repository
the-omega-institute/trureturing, 17 December 2026. [Link](https://github.com/the-omega-institute/trureturing/issues/45250).

[3] OAMD. *The best block coefficient for the average modulus of a sectorial matrix.* Verified note
[OAMD-2026-0042](https://oamd-org.github.io/research/OAMD-2026-0042/), 2026. AI-generated and not peer reviewed.

[4] J.-C. Bourin and T. Zhang. *Matrix triangle inequalities: past, present, and future.*
[arXiv:2610.30538](https://arxiv.org/abs/2610.30538), 2026.

[5] M. Alakhrass. *Power moduli and sharp hybrid matrix triangle inequalities.*
[arXiv:2611.39002](https://arxiv.org/abs/2611.39002), 2026.

[6] Z. He. *Strict improvement of Alakhrass's finite-power triangle coefficient for sectorial matrix sums.* Zenodo, 5 December 2026,
removed 18 December 2026. [Abstract at DataCite](https://api.datacite.org/dois/10.5281/zenodo.24859663).

[7] S. Drury. *A numerical radius inequality for sector operators.* Linear Algebra Appl. 687 (2024), 108–116.
[doi:10.1016/j.laa.2024.01.019](https://doi.org/10.1016/j.laa.2024.01.019).

[8] C.-K. Li and K.-Z. Wang. *Norm of an operator with numerical range in a sector.* Linear Algebra Appl. 708 (2025), 173–192.
[arXiv:2409.18135](https://arxiv.org/abs/2409.18135).
