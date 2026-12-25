# Sharp constants for an operator Wielandt inequality, with a golden-ratio threshold

AI-generated research · No human or peer review · Novelty not established

**Summary.** In 2013 Lin conjectured a norm form of Wielandt's inequality for positive matrices, with the constant
$((M-m)/(M+m))^2$ when the spectrum lies in $[m,M]$. The trureturing project refuted the conjecture in October 2026 with one example [7].
We determine the best constant for every ratio $M/m$, for isometries $X,Y$ with orthogonal ranges and unital $2$-positive maps. Lin's constant is right exactly when
$(M+m)/(2\sqrt{Mm})$ is at most the golden ratio, that is, when $M/m\le8.352\ldots$ For the real part of the same matrix the limit is
$M/m\le13.928\ldots$ With partial isometries, which is the original wording, no constant that depends only on $m$ and $M$ works.
The Lean proof covers complex matrices of all finite sizes. The case of operators on Hilbert spaces is in the written proof only.

## 1. The question

**In plain words.** Suppose two groups of quantities, measured from their means, are correlated, and their joint covariance matrix is
$$
B=\begin{pmatrix}P&Q\\Q^*&R\end{pmatrix}.
$$
From a value $x$ of the first group, the best linear prediction of the second group is $Q^*P^{-1}x$. From a value $y$ of the second group, the
best linear prediction of the first is $QR^{-1}y$. Predicting there and back multiplies $x$ by the matrix
$$
\Gamma=QR^{-1}Q^*P^{-1}.
$$
For two single quantities $\Gamma$ is the square of their correlation, a number between $0$ and $1$, so the round trip pulls every value towards
the mean. For groups of quantities the eigenvalues of $\Gamma$ still lie between $0$ and $1$, but $\Gamma$ need not be symmetric, and it can make some
vectors longer. How much longer, if we know only that all eigenvalues of $B$ lie between $m$ and $M$? This is the question, in its simplest form.

**The general setting.** For Hermitian matrices, $S\le T$ means that $T-S$ is positive semidefinite, and a number stands for that multiple of the
identity. $\|T\|$ is the operator norm, the largest factor by which $T$ stretches a vector, and $T^*$ is the conjugate transpose. A matrix $X$ is an
**isometry** if $X^*X=1$, and a **partial isometry** if $XX^*X=X$. The **final space** of $X$ is its range. A linear map $\Phi$ between matrix algebras is
**unital** if $\Phi(1)=1$, and **$2$-positive** if
$$
\begin{pmatrix}Z_1&Z_2\\Z_3&Z_4\end{pmatrix}\ge0\quad\text{implies}\quad\begin{pmatrix}\Phi(Z_1)&\Phi(Z_2)\\\Phi(Z_3)&\Phi(Z_4)\end{pmatrix}\ge0 .
$$
Let $A$ be an $N\times N$ matrix with $0<m\le A\le M$, let $X$ and $Y$ be $N\times n$ matrices, let $\Phi$ map $n\times n$ matrices to $k\times k$ matrices, and put
$$
\Gamma=\Phi(X^*AY)\,\Phi(Y^*AY)^{-1}\,\Phi(Y^*AX)\,\Phi(X^*AX)^{-1}.
$$
If $X$ and $Y$ are isometries with $X^*Y=0$, then their $2n$ columns are orthonormal, so $N\ge2n$. If $\Phi$ is the identity map and $X$, $Y$ select two complementary groups of coordinates, this is the round-trip matrix from above.

**What was known.** Wielandt's inequality says that $|\langle Ax,y\rangle|^2\le\left(\frac{M-m}{M+m}\right)^2\langle Ax,x\rangle\langle Ay,y\rangle$ for
orthogonal vectors $x,y$. Bhatia and Davis [2] proved an operator version. Lin [1, Theorem 3.1] states it as follows: "Let $0<m\le A\le M$ and let $X,Y$ be two
partial isometries on $H$ whose final spaces are orthogonal to each other. Then for every 2-positive linear map $\Phi$,"
$$
\Phi(X^*AY)\Phi(Y^*AY)^{-1}\Phi(Y^*AX)\le\left(\frac{M-m}{M+m}\right)^2\Phi(X^*AX).
$$
Then comes the statement we study [1, p. 7]. It is introduced with the words "We have been unable to prove (or disprove) it."

**Conjecture 3.4 of [1].** "Under the same condition as in Theorem 3.1. Then for every 2-positive linear map $\Phi$,"
$$
\left\|\Phi(X^*AY)\Phi(Y^*AY)^{-1}\Phi(Y^*AX)\Phi(X^*AX)^{-1}\right\|\le\left(\frac{M-m}{M+m}\right)^2 .
$$
**The map must be unital.** The sentence of the conjecture does not contain the word "unital". The definition of $2$-positive maps in [1, Section 3] begins with "Let $\Phi$ be a unital positive linear map", so we read the conjecture for unital maps, and
we state this assumption every time. It is needed: the remark at the end of Section 6 shows that without it no bound on $\|\Gamma\|$ in terms of $m$ and $M$ holds, even for isometries.

Assuming the conjecture, Proposition 3.5 of [1] derives the same bound for $\frac12|\Gamma+\Gamma^*|$ and for $\frac12(\Gamma+\Gamma^*)$, inequalities (3.9) and (3.10) there.

**The refutation is not ours.** The trureturing project showed in October 2026, with a Lean proof, that Conjecture 3.4 is false [7, issue 16004]. It uses one $4\times4$ example
with $m=1/25$ and $M=13$, so $M/m=325$. Its page notes, without a Lean proof, that the same example violates (3.9) and (3.10). It also gives examples in which $\|\Gamma\|$ grows without bound while $M/m$ grows, and remarks that
bounds that depend on $M/m$ are not excluded.

**What we ask.** What is the best constant for each ratio $M/m$? And for which ratios is Lin's constant right?

## 2. The results

Throughout $0<m<M$. (If $m=M$, then $A$ is a multiple of the identity and $\Gamma=0$ for isometries with $X^*Y=0$.) Put
$$
q=\frac{M+m}{2\sqrt{Mm}}>1,\qquad \varphi=\frac{1+\sqrt5}2 .
$$
So $q$ is the arithmetic mean of $m$ and $M$ divided by their geometric mean, and $\left(\frac{M-m}{M+m}\right)^2=1-\frac1{q^2}$.

**Theorem 1 (norm).** Consider all sizes $n,k\ge1$ and $N\ge2n$, all complex $N\times N$ matrices $A$ with $m\le A\le M$, all complex $N\times n$ matrices $X,Y$ with $X^*X=Y^*Y=1$ and $X^*Y=0$, and all linear, unital and
$2$-positive maps $\Phi$ from $n\times n$ to $k\times k$ matrices. The largest value of $\|\Gamma\|$ is
$$
1-\frac1{q^2}\ \text{ if }q\le\varphi,\qquad\qquad \frac{q^2}{2q+1}=\frac{(M+m)^2}{4\sqrt{Mm}\,(M+m+\sqrt{Mm})}\ \text{ if }q\ge\varphi .
$$

**Theorem 2 (numerical radius and real part).** For the same data, the largest value of $|\langle\Gamma u,u\rangle|$ over unit vectors $u$ is
$$
1-\frac1{q^2}\ \text{ if }q\le2,\qquad\qquad \frac{q+1}4=\frac{M+m+2\sqrt{Mm}}{8\sqrt{Mm}}\ \text{ if }q\ge2 .
$$
If $c$ denotes this number, then $-c\le\frac12(\Gamma+\Gamma^*)\le c$, and the upper bound is attained.

Both maxima are attained with $\Phi$ the identity map. A $2\times2$ matrix $A$ with $n=1$ is enough up to the threshold ($q\le\varphi$ in Theorem 1, $q\le2$ in Theorem 2). Above it we give explicit $4\times4$ matrices $A$ with $n=2$ (Section 5).

**Corollary.** (a) Lin's bound $\|\Gamma\|\le\left(\frac{M-m}{M+m}\right)^2$ holds for all these data exactly when
$$
\frac{M+m}{2\sqrt{Mm}}\le\varphi,\qquad\text{that is,}\qquad \frac Mm\le\left(\varphi+\sqrt\varphi\right)^2=8.352\ldots
$$
(b) The bounds (3.9) and (3.10) hold for all these data exactly when $M+m\le4\sqrt{Mm}$, that is, $M/m\le7+4\sqrt3=13.928\ldots$

*Why the corollary follows.* The two expressions in each theorem differ by a square times a positive factor:
$$
\frac{q^2}{2q+1}-\left(1-\frac1{q^2}\right)=\frac{(q^2-q-1)^2}{q^2(2q+1)},\qquad
\frac{q+1}4-\left(1-\frac1{q^2}\right)=\frac{(q-2)^2(q+1)}{4q^2}.
$$
So they agree at $q=\varphi$ and at $q=2$, and beyond these points the second one is strictly larger. With $s=\sqrt{M/m}$ we have $2q=s+1/s$, so $q\le\varphi$ means
$s\le\varphi+\sqrt{\varphi^2-1}=\varphi+\sqrt\varphi$, and $q\le2$ means $s\le2+\sqrt3$.

**Theorem 3 (partial isometries).** Let $0<m<M$ and let $K$ be any number. There are $4\times4$ matrices $A,X,Y$ with $m\le A\le M$, where $X$ and $Y$ are partial isometries with orthogonal
final spaces, and a unital $2$-positive map $\Phi$ into the $2\times2$ matrices, such that $\Phi(X^*AX)$ and $\Phi(Y^*AY)$ are invertible and $\|\Gamma\|>K$. So the supremum of $\|\Gamma\|$ is infinite for every pair $m<M$.

Conjecture 3.4 is worded for partial isometries, like the theorem before it, which is valid in that generality. The later papers on the norm bound that we could read [4, 5, 6, 8] assume isometries.
Theorem 3 shows that the norm bound needs an assumption of this kind.

| $M/m$ | Lin's constant | best constant for $\Vert\Gamma\Vert$ | bound of Gumus [3] | best constant for the real part |
|---|---|---|---|---|
| 4 | 0.3600 | 0.3600 | 0.4500 | 0.3600 |
| 10 | 0.6694 | 0.6754 | 1.1643 | 0.6694 |
| 14 | 0.7511 | 0.8021 | 1.5056 | 0.7511 |
| 50 | 0.9231 | 1.5836 | 3.3289 | 1.1516 |
| 100 | 0.9608 | 2.2975 | 4.8520 | 1.5125 |

The bound of Gumus is $\frac{(M-m)^2}{2(M+m)\sqrt{Mm}}=q-\frac1q$. For large $M/m$ it is close to $\frac12\sqrt{M/m}$, and the best constant is close to half of it, $\frac14\sqrt{M/m}$.

## 3. A worked example

Take the covariance matrix
$$
B=\begin{pmatrix}3&2&2\\2&2&1\\2&1&2\end{pmatrix},\qquad P=\begin{pmatrix}3&2\\2&2\end{pmatrix},\quad Q=\begin{pmatrix}2\\1\end{pmatrix},\quad R=2 .
$$
Its eigenvalues are $3-2\sqrt2$, $1$ and $3+2\sqrt2$. So $m=3-2\sqrt2$ and $M=3+2\sqrt2$ fit, with $Mm=1$, $q=3$ and $M/m=33.97\ldots$ The round-trip matrix is
$$
\Gamma=\begin{pmatrix}2\\1\end{pmatrix}\cdot\frac12\cdot\begin{pmatrix}2&1\end{pmatrix}\begin{pmatrix}1&-1\\-1&\frac32\end{pmatrix}
=\begin{pmatrix}1&-\frac12\\ \frac12&-\frac14\end{pmatrix}.
$$
Start with the value $x=(2,-1)$ of the first two quantities. The prediction for the third is $\frac52$, and the prediction back is $\Gamma x=(\frac52,\frac54)$. This vector is longer than $x$ by the factor
$\frac54$, although the eigenvalues of $\Gamma$ are only $0$ and $\frac34$.

Lin's constant is $1-\frac19=\frac89$, and $\|\Gamma\|=\frac54$ is larger. Theorem 1 gives the best constant $\frac97$ for $q=3$. This example does not reach it. But it is extremal for Theorem 2: the first diagonal entry
of $\Gamma$ is $1=\frac{q+1}4$.

## 4. Proof of the upper bounds

If we multiply $A$, $m$ and $M$ by the same positive number, $\Gamma$ and $q$ do not change. So we may assume $Mm=1$. Then $m+M=2q$.

**Step 0 (reduction to blocks).** Let $V=(X\ \ Y)$ be the matrix whose columns are those of $X$ followed by those of $Y$. The assumptions on $X$ and $Y$ say that $V^*V=1$. The matrices $V^*(A-m)V\ge0$ and
$V^*(M-A)V\ge0$ consist of four blocks each. Since $\Phi$ is $2$-positive, they stay positive when $\Phi$ is applied to each block, and since $\Phi$ is unital the multiples of the identity do not change. Hence
$$
B=\begin{pmatrix}P&Q\\Q^*&R\end{pmatrix}\quad\text{with}\quad P=\Phi(X^*AX),\ Q=\Phi(X^*AY),\ R=\Phi(Y^*AY)
$$
satisfies $m\le B\le M$. In particular $m\le P\le M$ and $m\le R\le M$. Put $S=QR^{-1}Q^*\ge0$. Then $\Gamma=SP^{-1}$.

**Step 1 (a bound for $S$).** For $p\in[m,M]$ let
$$
f(p)=p-\frac1{2q-p}=\frac{2qp-p^2-1}{2q-p}.
$$
*Claim: $S\le f(P)$.* For $t\in[m,M]$ we have $(t-m)(M-t)=2qt-t^2-1\ge0$, so $t^{-1}\le2q-t$. Hence $B^{-1}\le2q-B$. The upper left block of $B^{-1}$ is $(P-S)^{-1}$, by the formula for the inverse of a block matrix.
So $(P-S)^{-1}\le2q-P$. Taking inverses reverses the order and gives $P-S\ge(2q-P)^{-1}$, which is the claim. The same inequality $2qp-p^2-1\ge0$ shows that $f\ge0$ on $[m,M]$.

**Step 2 (from $S$ to $\Gamma$).** Let $\rho>0$, let $u,y$ be vectors, and put $v=P^{-1}u$, so $\Gamma u=Sv$. Since $S\ge0$,
$$
4\rho\,\mathrm{Re}\langle Sv,y\rangle=\langle S(\rho v+y),\rho v+y\rangle-\langle S(\rho v-y),\rho v-y\rangle\le\langle f(P)(\rho v+y),\rho v+y\rangle .
$$
Write all vectors in an orthonormal basis of eigenvectors of $P$. In a coordinate with eigenvalue $p$, the Cauchy-Schwarz inequality gives
$$
|\rho v+y|^2\le\left(1+\frac{\rho^2}{p^2}\right)\left(p^2|v|^2+|y|^2\right).
$$
*(a) Norm.* Suppose that $C$ satisfies
$$
f(p)\left(1+\frac{\rho^2}{p^2}\right)\le2\rho C\qquad\text{for all }p\in[m,M].
$$
Then, because $Pv=u$, we get $4\rho\,\mathrm{Re}\langle\Gamma u,y\rangle\le2\rho C\left(\|u\|^2+\|y\|^2\right)$. For unit vectors $u,y$ this says $\mathrm{Re}\langle\Gamma u,y\rangle\le C$. So $\|\Gamma\|\le C$.

*(b) Numerical radius.* Let $y=\omega u$ with $|\omega|=1$. In each coordinate $|\rho v+\omega u|^2\le\left(1+\frac\rho p\right)^2|u|^2$, because $v=u/p$ there. Suppose that $C'$ satisfies
$$
f(p)\left(1+\frac\rho p\right)^2\le4\rho C'\qquad\text{for all }p\in[m,M].
$$
Then $\mathrm{Re}\langle\Gamma u,\omega u\rangle\le C'\|u\|^2$ for every $\omega$, and hence $|\langle\Gamma u,u\rangle|\le C'\|u\|^2$. The bounds for $\frac12(\Gamma+\Gamma^*)$ follow, since
$\langle\frac12(\Gamma+\Gamma^*)u,u\rangle=\mathrm{Re}\langle\Gamma u,u\rangle$.

**Step 3 (four squares).** Multiply the two conditions by $p^2(2q-p)>0$. They become $N(p)\ge0$ and $K(p)\ge0$ on $[m,M]$, where
$$
\begin{aligned}
N(p)&=2\rho C\,p^2(2q-p)-(2qp-p^2-1)(p^2+\rho^2),\\
K(p)&=4\rho C'\,p^2(2q-p)-(2qp-p^2-1)(p+\rho)^2 .
\end{aligned}
$$
Now choose $\rho$. In each case the identity can be checked by comparing coefficients.

- $\rho=q$, $C=1-\frac1{q^2}$: $N(p)=(p-q)^2\left[(p-e)^2+1-e^2\right]$ with $e=q-\frac1q$. If $1<q\le\varphi$, then $q^2-q-1\le0$, so $0<e\le1$ and $N\ge0$.
- $\rho=\frac{2q+1}{q+1}$, $C=\frac{q^2}{2q+1}$: $N(p)=\left(p^2-q\rho p+\rho\right)^2\ge0$ for every $q>1$.
- $\rho=q$, $C'=1-\frac1{q^2}$: $K(p)=(p-q)^2\left[(p-e)^2+1-e^2\right]$ with $e=q-\frac2q$. If $1<q\le2$, then $-1<e\le1$ and $K\ge0$.
- $\rho=2$, $C'=\frac{q+1}4$: $K(p)=\left(p^2-(2q-1)p+2\right)^2\ge0$ for every $q>1$.

This proves the upper bounds in Theorems 1 and 2. $\square$

**Operators.** The same proof works for bounded operators on Hilbert spaces, with isometries $X,Y$ and a unital $2$-positive linear map $\Phi$. In Step 2 the eigenvector basis is replaced by the spectral theorem, which represents $P$ as
multiplication by a function with values in $[m,M]$. So the constants in Theorems 1 and 2 are also the best ones for operators. This paragraph is not part of the Lean proof.

## 5. The constants are attained

Again $Mm=1$. In all three examples $\Phi$ is the identity map, $X$ and $Y$ embed the first and the last coordinates, and $A=B$. We check $m\le B\le M$ through
$$
(B-m)(M-B)=2qB-B^2-1 .
$$
If the right side is positive semidefinite, then every eigenvalue $t$ of $B$ satisfies $(t-m)(M-t)\ge0$, so it lies in $[m,M]$.

**(a) The value $1-1/q^2$, for every $q>1$.** Let
$$
B=\begin{pmatrix}q&\sqrt{q^2-1}\\\sqrt{q^2-1}&q\end{pmatrix}.
$$
Then $2qB-B^2-1=0$, and $\Gamma$ is the number $(q^2-1)/q^2$.

**(b) The value $q^2/(2q+1)$ for the norm, for $q\ge\varphi$.** Put $\kappa=\sqrt{q^2-q-1}$ and
$$
\beta=\frac{2q+1}{q+1},\quad \delta=\frac{3q+2}{q(2q+1)},\quad c=\frac{2(q+1)\kappa}{q(2q+1)},\quad t=\frac{q\sqrt{2q+1}}{q+1},\qquad
B=\begin{pmatrix}q\beta-\delta&c&t\\c&\delta&0\\t&0&\beta\end{pmatrix}.
$$
Here $P$ is the upper left $2\times2$ block and $R=\beta$. One checks $\delta^2+c^2=1$ and $\det P=q\beta\delta-1=\beta$. Moreover
$$
2qB-B^2-1=\frac2{(2q+1)(q+1)}\,ww^*,\qquad w=\left(\kappa,\ q+1,\ -\kappa\sqrt{2q+1}\right).
$$
Since $t^2/\beta=q^2/(q+1)$, we get
$$
\Gamma=\frac{t^2}\beta\begin{pmatrix}1&0\\0&0\end{pmatrix}\cdot\frac1\beta\begin{pmatrix}\delta&-c\\-c&q\beta-\delta\end{pmatrix}=\frac{q^2}{2q+1}\begin{pmatrix}\delta&-c\\0&0\end{pmatrix}.
$$
The row $(\delta,-c)$ has length $1$, so $\|\Gamma\|=q^2/(2q+1)$.

**(c) The value $(q+1)/4$ in Theorem 2, for $q\ge2$.** Let
$$
B=\begin{pmatrix}q&\sqrt{(q+1)(q-2)}&\sqrt{q+1}\\\sqrt{(q+1)(q-2)}&q-1&\sqrt{q-2}\\\sqrt{q+1}&\sqrt{q-2}&2\end{pmatrix}.
$$
Then $2qB-B^2-1=2ww^*$ with $w=(0,1,-\sqrt{q-2})$, and $\det P=2$. The first entry of $\Gamma$ is
$$
\frac{\sqrt{q+1}}2\cdot\frac12\left(\sqrt{q+1}\,(q-1)-\sqrt{q-2}\,\sqrt{(q+1)(q-2)}\right)=\frac{(q+1)\left(q-1-(q-2)\right)}4=\frac{q+1}4 .
$$
For $q=3$ this is the example of Section 3.

In (b) and (c) $X$ has two columns and $Y$ has one, while Theorem 1 asks for the same number. So add a fourth coordinate, not coupled to the others, with diagonal entry $1$, and give it to $Y$. Since
$m<1<M$, this keeps $m\le B\le M$, and it does not change $\Gamma$. This completes the proof of Theorems 1 and 2. $\square$

## 6. Proof of Theorem 3

Let $a=\frac{M+m}2$ and $b=\frac{M-m}2$. Split four coordinates into two pairs and let
$$
A=\begin{pmatrix}P&Q\\Q&P\end{pmatrix},\qquad P=\begin{pmatrix}a&0\\0&m\end{pmatrix},\quad Q=\begin{pmatrix}b&0\\0&0\end{pmatrix}.
$$
The eigenvalues of $A$ are $a+b=M$, $a-b=m$, $m$ and $m$. Let $X$ be the projection onto the first pair and let $Y$ send the first pair to the second pair, and the second pair to $0$. Both are partial isometries, and their
final spaces are orthogonal. The matrices $X^*AX$ and $Y^*AY$ both have the block $P$ in the first pair and zeros elsewhere. The matrices $X^*AY$ and $Y^*AX$ have $Q$ there.

For $0<\varepsilon\le1$ let
$$
L=\frac12\begin{pmatrix}1&0\\1&\varepsilon\end{pmatrix}.
$$
The trace of $L^*L$ is $\frac{2+\varepsilon^2}4<1$, so $1-L^*L\ge0$, and we can write $1-L^*L=G^*G$. For a $4\times4$ matrix $Z$ with diagonal blocks $Z_{11}$ and $Z_{22}$ put
$$
\Phi(Z)=L^*Z_{11}L+G^*Z_{22}G .
$$
This map is unital, and it is $2$-positive because it is a sum of two maps of the form $Z\mapsto T^*ZT$. We get
$$
\Gamma=L^*QL\,(L^*PL)^{-1}\,L^*QL\,(L^*PL)^{-1}=L^*\left(QP^{-1}\right)^2(L^*)^{-1}=\frac{b^2}{a^2}\begin{pmatrix}1&-\frac1\varepsilon\\0&0\end{pmatrix}.
$$
Its norm is larger than $\frac{b^2}{a^2\varepsilon}$. Since $b>0$, this exceeds any given $K$ when $\varepsilon$ is small. $\square$

The reason behind it: for isometries $\Phi(X^*X)=1$, so $\Phi(X^*AX)$ has all eigenvalues in $[m,M]$. For partial isometries $\Phi(X^*X)$ can be nearly singular, and then $\Phi(X^*AX)$ is nearly singular too.

**Remark (maps that are not unital).** The same matrix $L$ shows why Theorems 1 and 2 need $\Phi(1)=1$. Let $Mm=1$. Take example (a) of Section 5 and add one uncoupled coordinate with diagonal entry $1$ to each of $X$ and $Y$. Now $A$ is a $4\times4$ matrix, $X$ and $Y$ are isometries with two columns, and for
$\Phi$ the identity map $\Gamma$ is the diagonal matrix $D$ with entries $1-\frac1{q^2}$ and $0$. Replace the identity map by $\Phi(Z)=L^*ZL$. This map is $2$-positive but not unital, and $\Gamma$ becomes
$$
L^*D\,(L^*)^{-1}=\left(1-\frac1{q^2}\right)\begin{pmatrix}1&-\frac1\varepsilon\\0&0\end{pmatrix}.
$$
Its norm has no bound as $\varepsilon\to0$. The vector $u=(1,1)/\sqrt2$ shows the same for $|\langle\Gamma u,u\rangle|$.

## 7. What Lean checks

The Lean 4 proof covers the following for complex matrices of all finite sizes.

- Theorem 1, as a statement about the greatest element of the set of all values $\|\Gamma\|$, and part (a) of the corollary in the form $M+m\le(1+\sqrt5)\sqrt{Mm}$.
- Theorem 2: the greatest value of $|\langle\Gamma u,u\rangle|$ and the bounds $-c\le\frac12(\Gamma+\Gamma^*)\le c$.
- Part (b) of the corollary for inequality (3.10), $\frac12(\Gamma+\Gamma^*)\le\left(\frac{M-m}{M+m}\right)^2$.
- Theorem 3, with $4\times4$ matrices $A,X,Y$ and both inverses genuine.
- The example of Section 3: the bounds $3\mp2\sqrt2$, the matrix $\Gamma$, and $\Gamma(2,-1)=(\frac52,\frac54)$.

The Lean proof of the upper bounds follows Steps 0 to 3 but replaces the eigenvector basis by identities between products of matrices.

The following is written only: the case of operators on Hilbert spaces, the remark on maps that are not unital, the statement that a $2\times2$ matrix $A$ is enough up to the threshold, the norm and the eigenvalues of $\Gamma$ in Section 3, the case of partial isometries and the remark on prescribed sizes in Section 9, the interpretation through predictions, the translation of the thresholds into $M/m$, the statement for $\frac12|\Gamma+\Gamma^*|$, which follows from the two-sided bound because
$-c\le T\le c$ means $|T|\le c$ for a Hermitian matrix $T$, the table, and the remark on large $M/m$. The program `tests/check.py` recomputes the examples and searches random matrices for larger values. It found none.

## 8. Prior work and credit

- The conjecture, and the inequalities (3.9) and (3.10), are due to Lin [1]. The operator inequality before it is due to Bhatia and Davis [2] and, as [1] and [4] report, independently to S.-G. Wang and W.-C. Ip (Linear Algebra and its Applications 296 (1999), 171–181).
- The refutation of Conjecture 3.4, and the remark that (3.9) and (3.10) fail in the same example, are due to the trureturing project [7]. We knew it before we began, and it led us to ask for the exact constant. The page also notes that
  $\|\Gamma\|$ is at most Lin's constant times the square root of the condition number of $\Phi(X^*AX)$. For isometries this condition number is at most $M/m$. So, as a bound in terms of $M/m$ alone,
  it gives Lin's constant times $\sqrt{M/m}\ge q$, which is weaker than the bound of Gumus. For data in which the condition number is below $q^2$ it is the smaller of the two.
- Weaker constants for isometries were published by Fu and He, by Gumus [3], and by Fu and Yang [4] (according to its review in zbMATH, [3] also points out a gap in the paper of Fu and He), and bounds for $\frac12|\Gamma+\Gamma^*|$ by Zhang [5]. Liao and Wu [6] treat powers. The strongest bound for $\|\Gamma\|$ in terms of $M/m$ alone among those we know
  is that of Gumus. It is also the case $p=1$ of inequality (2.14) of Zhang [5]. Moradi and Omidvar [8] improve it under an extra assumption on $A$. We know the bound of Gumus through [6, (3.2)], where it is quoted, and the result of Fu and He through [4]. We have not seen these two papers.
- Steps 0 and 1 are close to the usual proofs of operator Kantorovich and Wielandt inequalities, and an expert would find them routine. Step 1 also gives back the inequality of Bhatia and Davis for isometries, because $f(p)/p=1-\frac1{p(2q-p)}\le1-\frac1{q^2}$.
- What we add is Step 2 with the right choice of $\rho$, the extremal matrices, and hence the exact constants with their two thresholds, and Theorem 3.

We found no earlier source for these constants. Novelty is not established.

## 9. Limits

- Theorems 1 and 2 concern isometries and unital maps. The proof also works for partial isometries with $\Phi(X^*X)=\Phi(Y^*Y)=1$.
- The constants are the best ones for every prescribed $n\ge2$ and $k\ge2$. To see this, add uncoupled coordinates with diagonal entry $\sqrt{Mm}$ to the examples of Section 5. For $k\le n$ let $\Phi(Z)$ be the upper left $k\times k$ corner of $Z$. For $k>n$ let $\Phi(Z)$ have the two diagonal blocks $Z$ and $z_{11}1$, where $z_{11}$ is the first entry of $Z$. If $n=1$ or $k=1$, then $\Gamma$ is a multiple of the identity, and Lin's bound always holds. This remark is not part of the Lean proof.
- Fu and Yang [4], Zhang [5] and Liao and Wu [6] also consider powers of the two factors of $\Gamma$. We did not look for the best constants there.
- The proof is short. The point of the study is the exact answer, not a new method.

## References

1. M. Lin, On an operator Kantorovich inequality for positive linear maps, *Journal of Mathematical Analysis and Applications* 402 (2013), 127–132. [doi:10.1016/j.jmaa.2013.01.015](https://doi.org/10.1016/j.jmaa.2013.01.015). We quote [arXiv:1212.5690v1](https://arxiv.org/abs/1212.5690v1).
2. R. Bhatia, C. Davis, More operator versions of the Schwarz inequality, *Communications in Mathematical Physics* 215 (2000), 239–244. [doi:10.1007/s002200000289](https://doi.org/10.1007/s002200000289). We know it through [1].
3. I. H. Gumus, A note on a conjecture about Wielandt's inequality, *Linear and Multilinear Algebra* 63 (2015), 1909–1913. [doi:10.1080/03081087.2014.982496](https://doi.org/10.1080/03081087.2014.982496). We know it through [4] and [6].
4. X. Fu, J. Yang, A note on a Wielandt type norm inequality, *Journal of Mathematical Inequalities* 11 (2017), 129–133. [doi:10.7153/jmi-11-12](https://doi.org/10.7153/jmi-11-12).
5. P. Zhang, Remarks on an operator Wielandt inequality, *Electronic Journal of Linear Algebra* 30 (2015), 577–584. [doi:10.13001/1081-3810.3128](https://doi.org/10.13001/1081-3810.3128), [arXiv:1506.00737](https://arxiv.org/abs/1506.00737).
6. W. Liao, J. Wu, Improved Kantorovich and Wielandt operator inequalities for positive linear maps, *Filomat* 31 (2017), 871–876. [doi:10.2298/FIL1703871L](https://doi.org/10.2298/FIL1703871L). We read the preprint [arXiv:1501.03006](https://arxiv.org/abs/1501.03006).
7. The trureturing project, Lin's operator Wielandt norm conjecture is false, October 2026. [Issue 16004](https://github.com/the-omega-institute/trureturing/issues/16004) and the page [lin-2013-operator-wielandt-norm-refutation](https://github.com/the-omega-institute/trureturing/blob/dev/Problems/lin-2013-operator-wielandt-norm-refutation.md).
8. H. R. Moradi, M. E. Omidvar, Complementary inequalities to improved AM-GM inequality, *Acta Mathematica Sinica, English Series* 33 (2017), 1609–1616. [doi:10.1007/s10114-017-7118-y](https://doi.org/10.1007/s10114-017-7118-y). We read the preprint [arXiv:1706.08331](https://arxiv.org/abs/1706.08331).
