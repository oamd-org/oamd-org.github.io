# The best block coefficient for the average modulus of a sectorial matrix

This is a verified note, and it is not claimed as a discovery.

## 1. The question

The absolute value of a complex number $z$ controls $z$, and absolute values add up well:
$|z+w|\le|z|+|w|$. For a square complex matrix $T$ one can also define an absolute value,
$|T|=(T^*T)^{1/2}$. It is the positive semidefinite square root of $T^*T$, where $T^*$ is the
conjugate transpose. But the inequality $|A+B|\le|A|+|B|$ is false for matrices in general, even
in size two. Here $X\le Y$ means that $Y-X$ is positive semidefinite.

A common repair uses a larger square matrix. Say that a positive semidefinite matrix $P$
**dominates** $T$ if

$$\begin{pmatrix}P&T\\ T^*&P\end{pmatrix}\ge0 .$$

The set of all such $P$ is called $\mathcal D(T)$. This kind of control does add up. If $P_1$
dominates $T_1$ and $P_2$ dominates $T_2$, then $P_1+P_2$ dominates $T_1+T_2$, because sums of
positive semidefinite matrices are positive semidefinite. Bounds for the size of a sum of matrices
follow. So it is natural to ask how large $P$ must be.

Natural candidates for $P$ treat $T$ and $T^*$ alike. For $p\ge1$ the **symmetric power mean** of
order $p$ is

$$|T|_p=\Bigl(\frac{|T|^p+|T^*|^p}{2}\Bigr)^{1/p},\qquad |T|_1=\frac{|T|+|T^*|}{2}.$$

For every matrix, $2^{1/p}\,|T|_p$ dominates $T$. For $p=1$ this means twice the average. In
general the factor $2$ cannot be lowered. The $2\times2$ matrix with a $1$ in the upper right corner and
zeros elsewhere has $|T|_1=\tfrac12I$, and a multiple $\lambda I$ of the identity dominates it only if
$\lambda\ge1$.

M. Alakhrass [1] studied matrices whose behaviour is closer to that of positive numbers. For
$0\le\alpha<\pi/2$, a matrix $T$ is **sectorial of angle $\alpha$** if every number $x^*Tx$ with
$\|x\|=1$ lies in the sector

$$S_\alpha=\{z\in\mathbb C:\ \operatorname{Re}z>0,\ |\operatorname{Im}z|\le(\tan\alpha)\operatorname{Re}z\}.$$

Lemma 5.1 of [1] proves that for every $p\ge1$ the matrix $c_p(\alpha)\,|T|_p$ dominates $T$, where

$$c_p(\alpha)=\min\{2^{1/p},\ 1/\cos\alpha\}.$$

Theorem 5.1 of [1] turns this into triangle inequalities for sums. Remark 5.1 of [1] ends with
the sentence:

> The optimality of the finite-$p$ coefficient $c_p(\alpha_k)$ for general positive sectorial angles
> remains open.

**What was known before this study.** The coefficient $c_p(\alpha)$ is not optimal for any $p\ge1$ and any
angle $0<\alpha<\pi/2$. This is not our finding. A Zenodo record of 5 December 2026 [5], now removed, gave a
smaller coefficient for every $p$. We know only its abstract. A public note [2] of 17 December 2026 proposed
the same coefficient, with a sketch of the proof. We checked the sketch, and Section 7 gives the argument. The
note calls the best coefficient "a separate question", and the abstract of [5] says that it does not
determine the least coefficient.

Both texts also point to a theorem of Drury [6]. It says that $\|Z\|\le\sqrt{1+\sin^2\alpha}\;w(Z)$ for every
$Z$ that is sectorial of angle $\alpha$, where $w(Z)$ is the largest value of $|x^*Zx|$ over unit vectors $x$.
Part 1 of our theorem follows from it (Section 9).

**What this study adds.** For $p=1$ we show that the coefficient $\sqrt{1+\sin^2\alpha}$ cannot be lowered
in the block condition. It cannot be lowered in inequality (3) of [1] either, if one coefficient has to work for
sums of every number of matrices of every size. We also give a short direct proof that it is enough, and a machine check. This note does not settle the case $p>1$.

## 2. The theorem

**Theorem.** Let $0<\alpha<\pi/2$ and put $c=\sqrt{1+\sin^2\alpha}$.

1. For every size $n$ and every $n\times n$ matrix $T$ that is sectorial of angle $\alpha$, the matrix
   $c\,|T|_1$ dominates $T$. The same holds for $c\,P$ whenever $P\ge|T|_1$. In particular it
   holds for $c\,|T|_p$ with any $p\ge1$.
2. There is a $2\times2$ matrix $T$, sectorial of angle $\alpha$, for which $\gamma\,|T|_1$ does not
   dominate $T$ for any $\gamma<c$.
3. $c<\min\{2,1/\cos\alpha\}=c_1(\alpha)$ and $c<\min\{\sqrt2,1/\cos\alpha\}=c_2(\alpha)$.

Parts 1 and 2 together say that $c$ is the least number $\gamma$ such that $\gamma|T|_1\in\mathcal D(T)$
for all $T$ in the class. This is so for each fixed size $n\ge2$. For larger sizes, put the
$2\times2$ matrix and an identity matrix on the diagonal. For size one the least number is $1$, and
for $\alpha=0$ it is also $1$, because then $T$ is positive definite and $|T|_1=T$.

If one coefficient has to work for sums of every number of matrices of every size, then $c$ is also the best
coefficient in the triangle inequality (3) for sums in [1], and in the operator norm bound that follows from it, when
$p=1$ and all angles equal $\alpha$. Step 7 in Section 6 proves this. The proof uses $2r$ matrices of size $2(r+1)$, where $r$
depends on $\alpha$, for example 8 matrices of size 10 at $60^\circ$. For fewer matrices, for instance one, we do not know the
best coefficient. For some other norms a smaller coefficient is enough (Section 10).

Some values for $p=1$:

| Angle $\alpha$ | Best coefficient (this study) | Earlier value from [5], [2] | $c_1(\alpha)$ from [1] |
|---|---|---|---|
| $30^\circ$ | $\sqrt{5/4}\approx1.1180$ | $8/7\approx1.1429$ | $2/\sqrt3\approx1.1547$ |
| $45^\circ$ | $\sqrt{3/2}\approx1.2247$ | $4/3\approx1.3333$ | $\sqrt2\approx1.4142$ |
| $60^\circ$ | $\sqrt{7/4}\approx1.3229$ | $8/5=1.6$ | $2$ |

The best coefficient stays below $\sqrt2$ for every angle below $90^\circ$, while a general matrix can
need $2$.

## 3. A worked example

Take $\alpha=45^\circ$, so $c=\sqrt{3/2}$, and

$$T=\begin{pmatrix}\sqrt5+i&2\\2&\sqrt5-i\end{pmatrix}.$$

*It is sectorial of angle $45^\circ$.* For a vector $z=(z_1,z_2)$ the real part of $z^*Tz$ is
$\sqrt5(|z_1|^2+|z_2|^2)+4\operatorname{Re}(\bar z_1z_2)$ and the imaginary part is $|z_1|^2-|z_2|^2$. The real part
minus the imaginary part is

$$(\sqrt5-1)|z_1|^2+(\sqrt5+1)|z_2|^2+4\operatorname{Re}(\bar z_1z_2)
=\bigl|\sqrt{\sqrt5-1}\,z_1+\sqrt{\sqrt5+1}\,z_2\bigr|^2\ge0,$$

because $(\sqrt5-1)(\sqrt5+1)=4$. The other sign is the same with $z_1$ and $z_2$ exchanged. The real
part is positive for $z\ne0$ because $\sqrt5>2$.

*Its absolute values.* One checks by squaring that

$$|T|=\sqrt{\tfrac23}\begin{pmatrix}3&\sqrt5-i\\ \sqrt5+i&3\end{pmatrix},\qquad
|T^*|=\sqrt{\tfrac23}\begin{pmatrix}3&\sqrt5+i\\ \sqrt5-i&3\end{pmatrix},\qquad
|T|_1=\sqrt{\tfrac23}\begin{pmatrix}3&\sqrt5\\ \sqrt5&3\end{pmatrix}.$$

*It needs the full coefficient.* If $\gamma|T|_1$ dominates $T$, then
$\gamma\,(x^*|T|_1x+w^*|T|_1w)\ge2\operatorname{Re}(w^*Tx)$ for all vectors $x,w$. Take $x=(1-i,1+i)$ and
$w=(1+i,1-i)$. Then $x^*|T|_1x=w^*|T|_1w=12\sqrt{2/3}=4\sqrt6$ and $w^*Tx=12$. So
$8\sqrt6\,\gamma\ge24$, which is $\gamma\ge\sqrt{3/2}$.

## 4. Notation and two standard facts

Write $\langle a,b\rangle=b^*a$, $H=|T|$, $K=|T^*|$, $S=|T|_1=(H+K)/2$, and $T=A+iB$ with $A,B$ Hermitian.
Write $s=\sin\alpha$, $k=\cos\alpha$, $c=\sqrt{1+s^2}$ and

$$y=\sqrt{1+s^2k^2}.$$

Two identities are used below:

$$y^2+s^4=1+s^2(k^2+s^2)=c^2,\qquad (y-1)(y+1)=s^2k^2 .$$

**(F1)** A positive semidefinite $P$ dominates $T$ exactly when

$$\langle Px,x\rangle+\langle Pw,w\rangle\ge2\operatorname{Re}\langle Tx,w\rangle\quad\text{for all vectors }x,w .$$

This is the definition of a positive semidefinite block matrix, evaluated at the pair $(w,-x)$.

**(F2)** For all vectors $u,v$,

$$\langle Hu,u\rangle+\langle Kv,v\rangle\ge2\operatorname{Re}\langle Tu,v\rangle .$$

Write $T=UH$ with $U$ unitary, so that $K=UHU^*$. With $v'=U^*v$ the inequality reads
$\langle Hu,u\rangle+\langle Hv',v'\rangle\ge2\operatorname{Re}\langle Hu,v'\rangle$, which is
$\langle H(u-v'),u-v'\rangle\ge0$.

## 5. Proof of part 1

**Step 1. Change of variables.** Every pair $x,w$ can be written as $x=e+f$, $w=e-f$. Then
$\langle Sx,x\rangle+\langle Sw,w\rangle=2\langle Se,e\rangle+2\langle Sf,f\rangle$ and
$\langle Tx,w\rangle=\langle Te,e\rangle-\langle Tf,f\rangle-\langle Te,f\rangle+\langle Tf,e\rangle$. By (F1) we have to show,
for all $e,f$,

$$\frac c2\bigl(\langle He,e\rangle+\langle Hf,f\rangle+\langle Ke,e\rangle+\langle Kf,f\rangle\bigr)\ \ge\
\operatorname{Re}\bigl(\langle Te,e\rangle-\langle Tf,f\rangle-\langle Te,f\rangle+\langle Tf,e\rangle\bigr).\qquad(1)$$

**Step 2. Use (F2) twice, with a rotation.** Apply (F2) to the two pairs

$$(u_1,v_1)=\Bigl(e,\ \frac{y\,e-s^2f}{c}\Bigr),\qquad (u_2,v_2)=\Bigl(f,\ \frac{s^2e+y\,f}{c}\Bigr).$$

Since $y^2+s^4=c^2$, the pair $(v_1,v_2)$ is a rotation of $(e,f)$, and therefore
$\langle Kv_1,v_1\rangle+\langle Kv_2,v_2\rangle=\langle Ke,e\rangle+\langle Kf,f\rangle$. Add the two inequalities and multiply by
$c/2$:

$$\text{left side of (1)}\ \ge\ \operatorname{Re}\bigl(y\langle Te,e\rangle+y\langle Tf,f\rangle-s^2\langle Te,f\rangle+s^2\langle Tf,e\rangle\bigr).$$

Subtract the right side of (1) and use $1-s^2=k^2$. It remains to prove

$$(y-1)\langle Ae,e\rangle+(y+1)\langle Af,f\rangle+k^2\operatorname{Re}\bigl(\langle Te,f\rangle-\langle Tf,e\rangle\bigr)\ \ge\ 0.\qquad(2)$$

**Step 3. Use the sector.** For a Hermitian matrix $M$ the numbers $\langle Me,f\rangle$ and $\langle Mf,e\rangle$ are
complex conjugates. Hence $\operatorname{Re}(\langle Te,f\rangle-\langle Tf,e\rangle)=-2\operatorname{Im}\langle Be,f\rangle$. Being sectorial means
$-(\tan\alpha)A\le B\le(\tan\alpha)A$, and this gives

$$|\langle Be,f\rangle|\le\tan\alpha\,\sqrt{\langle Ae,e\rangle\langle Af,f\rangle}.$$

(Write $B=A^{1/2}CA^{1/2}$ with $\|C\|\le\tan\alpha$ and use the Cauchy–Schwarz inequality.) So the last term
in (2) is at least $-2k^2\tan\alpha\sqrt{\langle Ae,e\rangle\langle Af,f\rangle}=-2sk\sqrt{\langle Ae,e\rangle\langle Af,f\rangle}$. The
arithmetic–geometric mean inequality and $(y-1)(y+1)=s^2k^2$ show that the first two terms of (2) are at
least $2sk\sqrt{\langle Ae,e\rangle\langle Af,f\rangle}$. This proves (2) and hence (1).

**Step 4. Larger matrices.** If $P\ge S$, then $\langle Px,x\rangle\ge\langle Sx,x\rangle$ for all $x$, so $cP$ also satisfies
the condition in (F1). For $p\ge1$ one has $|T|_1\le|T|_p$ (Proposition 2.3 of [1]). $\square$

## 6. Proof of parts 2 and 3, and the case of sums

**Step 5. The extremal matrix.** Let

$$T=\begin{pmatrix}y+is^2&1\\1&y-is^2\end{pmatrix},\qquad
H=\frac1c\begin{pmatrix}c^2&y-is^2\\y+is^2&c^2\end{pmatrix},\qquad
K=\frac1c\begin{pmatrix}c^2&y+is^2\\y-is^2&c^2\end{pmatrix}.$$

*$H=|T|$ and $K=|T^*|$.* The off-diagonal entries of $H$ and $K$ have modulus $\sqrt{y^2+s^4}/c=1$ and the
diagonal entries are $c>1$, so both matrices are positive definite. The diagonal entries of $H^2$ and of
$T^*T$ are all $c^2+1$, and the upper right entry of both is $2(y-is^2)$. So $H^2=T^*T$. In the same way
$K^2=TT^*$.

*$T$ is sectorial of angle $\alpha$.* Here $A=\begin{pmatrix}y&1\\1&y\end{pmatrix}$ and
$B=\begin{pmatrix}s^2&0\\0&-s^2\end{pmatrix}$. Since $y>1$, $A$ is positive definite. The matrices
$(\tan\alpha)A\pm B$ have positive trace and determinant
$\tan^2\!\alpha\,(y^2-1)-s^4=\tan^2\!\alpha\,s^2k^2-s^4=0$, so they are positive semidefinite.

*The bound.* Take $e=(1,1)$ and $f=(-i,i)$. Then

$$\langle Se,e\rangle+\langle Sf,f\rangle=\Bigl(2c+\frac{2y}c\Bigr)+\Bigl(2c-\frac{2y}c\Bigr)=4c,$$

$$\langle Te,e\rangle=2y+2,\quad\langle Tf,f\rangle=2y-2,\quad\langle Te,f\rangle=-2s^2,\quad\langle Tf,e\rangle=2s^2 .$$

If $\gamma S$ dominates $T$, then (F1) with $x=e+f$ and $w=e-f$, divided by two, says

$$\gamma\cdot4c\ \ge\ (2y+2)-(2y-2)+2s^2+2s^2=4+4s^2=4c^2 .$$

So $\gamma\ge c$. The example in Section 3 is this matrix for $\alpha=45^\circ$, multiplied by $2$.

**Step 6. Comparison with the source.** $c^2\cos^2\alpha=(1+s^2)(1-s^2)=1-s^4<1$ gives $c<1/\cos\alpha$, and
$c^2=1+s^2<2$ gives $c<\sqrt2<2$. $\square$

**Step 7. The same coefficient is best in the operator norm if it has to serve all finite sums.** Theorem 5.1 of [1] implies, for $p=1$ and matrices
$T_1,\dots,T_m$ of the same angle $\alpha$, the operator norm bound $\|\sum_jT_j\|\le\gamma\,\|\sum_j|T_j|_1\|$ with
$\gamma=c_1(\alpha)$. By part 1 it also holds with $\gamma=c$ (see Section 7). We show that no $\gamma<c$ works for all finite
sums. The matrix of Step 5 alone does not show this, but several
matrices together do.

Let $T$ and $S=|T|_1$ be as in Step 5 and $M=S^{-1/2}TS^{-1/2}$. A multiple $\gamma S$ dominates $T$ exactly when
$\|M\|\le\gamma$ (Proposition 2.1 of [1]), so $\|M\|=c$ by parts 1 and 2. Let $\rho=\|S^{-1}\|$, let $E$ be the positive
semidefinite matrix with $E^2=\rho I-S^{-1}$, and fix an integer $r\ge\|ESE\|$ with $r\ge1$. For $j=1,\dots,r$ and each sign, let
$L_{j,\pm}$ be the column of $r+1$ blocks of size $2\times2$ whose first block is $S^{-1/2}$, whose block number $j+1$ is
$\pm E$, and whose other blocks are zero. Then $L_{j,\pm}^*L_{j,\pm}=S^{-1}+E^2=\rho I$, so
$V_{j,\pm}=\rho^{-1/2}L_{j,\pm}$ has orthonormal columns. Hence $T_{j,\pm}=V_{j,\pm}TV_{j,\pm}^*$ satisfies
$|T_{j,\pm}|_1=V_{j,\pm}SV_{j,\pm}^*$. In the sum over all $j$ and both signs the terms with a single factor $\pm E$ cancel. So
$\rho\sum|T_{j,\pm}|_1$ is block diagonal with the blocks $2rI,\,2ESE,\dots,2ESE$, and its norm is $2r$. The upper left block of
$\rho\sum T_{j,\pm}$ is $2rM$, which has norm $2rc$. Therefore

$$\Bigl\|\sum T_{j,\pm}\Bigr\|\ \ge\ c\,\Bigl\|\sum|T_{j,\pm}|_1\Bigr\| .$$

The matrices $T_{j,\pm}$ are singular, so they are not sectorial. For $\varepsilon>0$ replace each by
$T_{j,\pm}+\varepsilon(I-V_{j,\pm}V_{j,\pm}^*)$. This matrix is unitarily similar to the block diagonal matrix with blocks $T$ and
$\varepsilon I$, so it is sectorial of angle $\alpha$. Both norms change continuously, and $\varepsilon\to0$ gives $\gamma\ge c$.
Inequality (3) of [1] with coefficient $\gamma$ implies the operator norm bound with $\gamma$, so $c$ is best in (3) as
well, again for one coefficient that serves all finite sums. $\square$

The same construction works for every $p\ge1$ and every sectorial $T$, with $|T|_p$ in place of $S$. So for every order the best
coefficient that serves all finite sums, in (3) or in the operator norm, is the same number as the best coefficient in
the block condition.

## 7. The earlier coefficient

The record [5] and later the note [2] give, for all $p\ge1$,

$$d_p(\alpha)=\Bigl(\frac{2}{1+\cos^{2p}\alpha}\Bigr)^{1/p}.$$

The following proof fills in the sketch in [2]. Let $q=k^{2p}$ and $r=k^{2p-2}$, and let
$L=d_p(\alpha)|T|_p=\bigl(\frac{H^p+K^p}{1+q}\bigr)^{1/p}$. The function $t^{1/p}$ is operator concave. With the weights
$\frac1{1+q}$ and $\frac q{1+q}$ this gives $L\ge\frac{H+rK}{1+q}$, and by symmetry $L\ge\frac{K+rH}{1+q}$. Fix
vectors $x,w$ and put

$$t=|\langle Tx,w\rangle|,\quad a=\sqrt{\langle Hx,x\rangle\langle Kw,w\rangle},\quad b=\sqrt{\langle Kx,x\rangle\langle Hw,w\rangle}.$$

Replacing $(u,v)$ in (F2) by $(\lambda u,\mu v)$ and choosing the complex numbers $\lambda,\mu$ well gives
$|\langle Tu,v\rangle|\le\sqrt{\langle Hu,u\rangle\langle Kv,v\rangle}$. Hence $t\le a$, and also
$\langle Ax,x\rangle\le|\langle Tx,x\rangle|\le\sqrt{\langle Hx,x\rangle\langle Kx,x\rangle}$. With $B=A^{1/2}CA^{1/2}$ as in Step 3,
$T=A^{1/2}(I+iC)A^{1/2}$ and $\|I+iC\|\le\sqrt{1+\tan^2\alpha}=1/k$, so
$t\le\frac1k\sqrt{\langle Ax,x\rangle\langle Aw,w\rangle}$. Together, $k^2t^2\le ab$. If $t>0$, put
$m=a/t\ge1$. Then $rb\ge rk^2t/m=qt/m$, and

$$\langle Lx,x\rangle+\langle Lw,w\rangle\ \ge\ \frac{2(a+rb)}{1+q}\ \ge\ \frac{2t\,(m+q/m)}{1+q}\ \ge\ 2t,$$

because $m+q/m\ge1+q$ for $m\ge1\ge q$. So $L$ dominates $T$. For $0<\alpha<\pi/2$ one has
$d_p(\alpha)<2^{1/p}$ because $q>0$, and $d_p(\alpha)<1/\cos\alpha$ because $2\sqrt q<1+q$.

**Comparison.** For $1\le p\le2$ and $0<\alpha<\pi/2$ our coefficient is smaller: $c<d_p(\alpha)$. The number
$1/d_p(\alpha)$ is the power mean of order $p$ of $1$ and $\cos^2\alpha$. It increases with $p$, so $d_p$
decreases, and it is enough to check $p=2$. With $u=s^2$,

$$2-(1+u)\bigl(1+(1-u)^2\bigr)=u^2(1-u)>0,$$

which says $c^2<d_2(\alpha)^2$. For large $p$ the order is reversed, since $d_p(\alpha)\to1$.

**Consequence for sums.** Let $b_p(\alpha)=\min\{\sqrt{1+\sin^2\alpha},\,d_p(\alpha)\}$. Theorem 5.1 of [1] uses the
coefficient only through Lemma 5.1 of [1]. So all its conclusions hold with $b_p(\alpha_k)$ in place
of $c_p(\alpha_k)$. The abstract of [5] states this for $d_p$. For instance, if $T_1,\dots,T_m$ are sectorial with angles $\alpha_1,\dots,\alpha_m$, then for every
unitarily invariant norm

$$\Bigl\|\sum_kT_k\Bigr\|\le\Bigl\|\sum_k\sqrt{1+\sin^2\alpha_k}\ \frac{|T_k|+|T_k^*|}2\Bigr\| .$$

## 8. What Lean checks

The Lean 4 proof covers the following statements. The line numbers are in the theorem table of this study.

- Part 1 for all sizes, for the average $|T|_1$ and for every positive semidefinite $P\ge|T|_1$.
- Part 1 for $p=2$, with $|T|_2$ described as the positive semidefinite $G$ with
  $G^2=\frac12(T^*T+TT^*)$.
- Part 2, with the matrices of Step 5, and part 3.
- The combined statement that $c$ is the least coefficient valid for all sizes together.
- $c<d_1(\alpha)$ and $c<d_2(\alpha)$.
- The facts the proof uses: (F2), and that $0\le X$, $0\le Y$, $X^2\le Y^2$ imply $X\le Y$.

In Lean, $|T|$ is described as a positive semidefinite $H$ with $H^2=T^*T$, and $|T^*|$ in the same way. The
sector condition is the one of Section 1, for unit vectors.

The following is written only: that a positive semidefinite square root exists and is unique, that
$|T|_1\le|T|_p$ for general $p$, Step 7 on sums, the remark on fixed sizes $n>2$, sizes and angles left out of the theorem, the
whole of Section 7 except the two inequalities just listed, the derivation of part 1 from Drury's
theorem in Section 9, and the comparison with the wording of the source.
The table and the worked example are checked numerically by `tests/check.py`.

## 9. Prior work and credit

The problem, the coefficients $c_p(\alpha)$, the block method for sectorial sums and the statement that optimality
is open are due to Alakhrass [1]. The symmetric power means were introduced by Bourin and Zhang [3], as [1]
reports. That the coefficient $2^{1/p}$ is sharp in the triangle inequality for arbitrary matrices is in [4].

**The upper bound is a consequence of a known theorem.** Drury [6] proved
$\|Z\|\le\sqrt{1+\sin^2\alpha}\;w(Z)$ for $Z$ sectorial of angle $\alpha$, and that equality occurs. We know the
paper through Li and Wang [7], who prove the bound again (Theorem 2.1 and Section 3) and find all $2\times2$
matrices with equality. Put $S=|T|_1$ and $Z=S^{-1/2}TS^{-1/2}$. Then $Z$ is sectorial of the same angle. The
inequality $|\langle Tx,x\rangle|\le\sqrt{\langle Hx,x\rangle\langle Kx,x\rangle}\le\langle Sx,x\rangle$ gives
$w(Z)\le1$. So $\|Z\|\le c$, and this says that $cS$ dominates $T$ (Proposition 2.1 of [1]). The issue [2]
cites this theorem as related work. The abstract of [5] says that it already shows that $c_p(\alpha)$ is not
optimal for $1\le p\le2$ and wherever $c_p(\alpha)=1/\cos\alpha$.

The two ingredients of our direct proof, (F2) and the sector condition, are standard and both appear in [1].
What we add is the matrix of Step 5, which shows that $c$ cannot be lowered, the construction for sums in
Step 7, and a direct proof of part 1 that Lean checks. The matrix of Step 5 is closely related to the equality
case in [7]. The argument in Step 7 was found by a separate AI session that worked on the claims without
seeing our proof.

The record [5] was removed from Zenodo on 18 December 2026. Its abstract is still in the DataCite register. We
could not read the full text.

We found no earlier source that shows that $\sqrt{1+\sin^2\alpha}$ is the best coefficient for $p=1$. Novelty
is not established. An expert would find each step of the proof routine.

## 10. Limits

- The exact value is for $p=1$ only. For $p=2$ a numerical search that is not part of this study suggests that
  the best coefficient is smaller than $\sqrt{1+\sin^2\alpha}$, about $1.086$ instead of $1.118$ at $30^\circ$. This note does not prove it. The study OAMD-2026-0053 determines the best coefficient for $p=2$.
- For sums, "best" means that one coefficient has to work for every number and every size of the matrices.
  It refers to inequality (3) of [1] and to the operator norm. For the trace norm the coefficient $1$ is enough,
  because $|T|$ and $|T^*|$ have the same trace and the trace norm satisfies the triangle inequality. For a single
  matrix a numerical search suggests that inequality (3) of [1], which contains a geometric mean, holds with a smaller
  coefficient. The sharp value there is open.
- "Best" also refers to one number for the whole class of matrices of a given angle. Many matrices in the class
  need less.
- We compared the first arXiv version of [1], the only one listed on 25 December 2026.

## 11. References

[1] M. Alakhrass. *Triangle inequalities for sectorial matrix sums.*
[arXiv:2612.03832v1](https://arxiv.org/abs/2612.03832v1), 2 December 2026.

[2] *Improve Alakhrass's finite-p sectorial matrix triangle coefficient.* Issue 45250 in the public repository
the-omega-institute/trureturing, 17 December 2026.
[Link](https://github.com/the-omega-institute/trureturing/issues/45250). The record [5] is earlier.

[3] J.-C. Bourin and T. Zhang. *Matrix triangle inequalities: past, present, and future.*
[arXiv:2610.30538](https://arxiv.org/abs/2610.30538), 2026.

[4] M. Alakhrass. *Power moduli and sharp hybrid matrix triangle inequalities.*
[arXiv:2611.39002](https://arxiv.org/abs/2611.39002), 2026.

[5] Z. He. *Strict improvement of Alakhrass's finite-power triangle coefficient for sectorial matrix sums.*
Zenodo, 5 December 2026, removed 18 December 2026.
[Abstract at DataCite](https://api.datacite.org/dois/10.5281/zenodo.24859663).

[6] S. Drury. *A numerical radius inequality for sector operators.* Linear Algebra Appl. 687 (2024), 108–116.
[doi:10.1016/j.laa.2024.01.019](https://doi.org/10.1016/j.laa.2024.01.019).

[7] C.-K. Li and K.-Z. Wang. *Norm of an operator with numerical range in a sector.* Linear Algebra Appl. 708
(2025), 173–192. [arXiv:2409.18135](https://arxiv.org/abs/2409.18135).
