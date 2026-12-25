# Hermitian Toeplitz determinants of convex functions, for matrices of every size

*A conjecture of 2020, and sharp bounds for functions of order $\alpha$*

AI-generated research. No human or peer review. Verified note, no discovery claimed.

**Summary.** Take a function $f(z)=z+a_2z^2+a_3z^3+\dots$ that maps the unit disk one-to-one onto a convex region. Put the numbers $1,a_2,\dots,a_q$ into the first row of a matrix that is constant along diagonals and Hermitian. A conjecture of 2020 says that its determinant always lies between $0$ and $1$. In print it is proved for $q=2,3,4$. We prove it for every $q$, also for starlike functions of order $\frac12$. The conjecture follows quickly from the classical work of Carathéodory and Toeplitz, so this is a note and claims no discovery. We could not open the paper of 2020 and quote the conjecture from a later paper. We also prove sharp lower bounds for convex functions of order $\alpha\ge0$ and starlike functions of order $\alpha\ge\frac12$, and find all functions that attain them. This second part combines known theorems. It is a written proof that Lean does not check.

## 1. The question

**The functions.** Let $\mathbf D$ be the disk $|z|<1$. We consider functions $f$ that are analytic in $\mathbf D$ and normalised by $f(0)=0$, $f'(0)=1$, so that

$$
f(z)=z+a_2z^2+a_3z^3+\cdots .
$$

For a number $\alpha<1$ there are two classical families.

- $f$ is **starlike of order** $\alpha$, written $f\in S^*(\alpha)$, if $f(z)\ne0$ for $z\ne0$ and $\operatorname{Re}\frac{zf'(z)}{f(z)}>\alpha$ in $\mathbf D$.
- $f$ is **convex of order** $\alpha$, written $f\in K(\alpha)$, if $f'(z)\ne0$ and $\operatorname{Re}\Bigl(1+\frac{zf''(z)}{f'(z)}\Bigr)>\alpha$ in $\mathbf D$.

The functions in $K(0)$ are called **convex**. They are exactly the normalised functions that map $\mathbf D$ one-to-one onto a convex region. The two families are linked by a simple rule: $f\in K(\alpha)$ if and only if $zf'\in S^*(\alpha)$. Marx and Strohhäcker [5, 6] proved that every convex function is starlike of order $\frac12$.

**The determinant.** For $q\ge2$ let $T_q(f)$ be the matrix with $q$ rows and entries

$$
T_{jk}=a_{k-j+1}\ \ (j\le k),\qquad T_{jk}=\overline{a_{j-k+1}}\ \ (j>k),\qquad a_1=1 .
$$

In the literature its determinant is written $\det T_{q,1}(f)$ and called a **Hermitian Toeplitz determinant**. For $q=2$ and $q=3$ it is

$$
1-|a_2|^2\qquad\text{and}\qquad 1-2|a_2|^2+2\operatorname{Re}(a_2^2\overline{a_3})-|a_3|^2 .
$$

It is always a real number, because the matrix is Hermitian.

**The conjecture.** Cudna, Kwon, Lecko, Sim and Śmiarowska [1] settled $q=2$ and $q=3$ and made a conjecture for all $q$. We could not open their paper. Sun, Wang and Tang [3] state it on p. 987 as Conjecture 1.1:

> If $f\in\mathcal S^*(1/2)$ (or $f\in\mathcal S^c$) be of the form (1.1), then $0\le\det(T_{q,1})(f)\le1$ $(q\in\mathbf N\setminus\{1\})$. All of inequalities are sharp.

Here $\mathcal S^c$ is the class of convex functions. According to [3], the case $q=4$ was proved for convex functions by Lecko, Sim and Śmiarowska [2], and [3] itself proves it for $S^*(\frac12)$. The authors of [3] write that for $q\ge4$ the problem "is technically much more difficult".

## 2. The results

**Theorem 1.** *Let $q\ge2$, and let $f$ be starlike of order $\frac12$ or convex. Then $0\le\det T_q(f)\le1$. In both classes every number in $[0,1]$ is a value of the determinant.*

So the conjecture is true for every $q$. For Theorem 2 put $\lambda=2-2\alpha$, and let $s_\alpha$ and $c_\alpha$ be the functions with

$$
s_\alpha(z)=\frac z{(1-z)^\lambda},\qquad zc_\alpha'(z)=s_\alpha(z),\quad c_\alpha(0)=0 .
$$

They belong to $S^*(\alpha)$ and to $K(\alpha)$. All their coefficients are real and positive.

**Theorem 2.** *Let $q\ge2$.*

- (a) *If $\frac12\le\alpha<1$ and $f\in S^*(\alpha)$, then $\det T_q(s_\alpha)\le\det T_q(f)\le1$.*
- (b) *If $0\le\alpha<1$ and $f\in K(\alpha)$, then $\det T_q(c_\alpha)\le\det T_q(f)\le1$.*

The bounds are attained by $s_\alpha$, by $c_\alpha$ and by the function $f(z)=z$. For $\alpha=\frac12$ in (a) and $\alpha=0$ in (b) the extremal function is $z/(1-z)$, all entries of its matrix are $1$, and the lower bound is $0$. So Theorem 2 contains the inequalities of Theorem 1.

**Theorem 3 (equality).** *Let $q\ge2$, and let $f$ be as in Theorem 2.*

- (a) *The left inequality is an equality only for the rotations $f(z)=\overline xF(xz)$, $|x|=1$, of $F=s_\alpha$ in case (a) and of $F=c_\alpha$ in case (b). In particular, for $f\in S^*(\frac12)$ the determinant is $0$ if and only if $f(z)=z/(1-xz)$ with $|x|=1$.*
- (b) *The right inequality is an equality if and only if $a_2=\dots=a_q=0$.*

Lean checks Theorem 1, and part (b) of Theorem 3 for $f$ as in Theorem 1. Theorem 2 and part (a) of Theorem 3 are proved in this text only. Section 7 gives the details.

## 3. Worked examples

**A family that takes every value.** For $0\le t\le1$ let $f_t(z)=z/(1-tz)=z+tz^2+t^2z^3+\cdots$. This function is convex. For $q=3$ the matrix is

$$
\begin{pmatrix}1&t&t^2\\t&1&t\\t^2&t&1\end{pmatrix},\qquad\text{with determinant }(1-t^2)^2 .
$$

For $t=0$ it is $1$, for $t=\frac12$ it is $\frac9{16}$, and for $t=1$ it is $0$. The function $f_1$ maps the disk onto a half-plane.

**A bound of order $\alpha$.** Let $\alpha=\frac12$. Then $s_\alpha(z)=z/(1-z)$ and $c_\alpha(z)=-\log(1-z)=z+\frac{z^2}2+\frac{z^3}3+\cdots$. For $q=3$

$$
\det T_3(c_\alpha)=1-2\cdot\tfrac14+2\cdot\tfrac14\cdot\tfrac13-\tfrac19=\tfrac59 .
$$

So Theorem 2 (b) says that $\frac59\le\det T_3(f)\le1$ for every $f$ that is convex of order $\frac12$.

**Starlike is not enough.** The Koebe function $z/(1-z)^2=z+2z^2+3z^3+\cdots$ is starlike of order $0$. Its determinants for $q=2$ and $q=3$ are $-3$ and $8$.

## 4. Proof of Theorem 1

Write $g(z)=f(z)/z$, so that $g(z)=1+a_2z+a_3z^2+\cdots$ is analytic in $\mathbf D$. We first show that $\operatorname{Re}g>\frac12$. This is classical. We give a proof because Lean checks the same argument. We often use that for a complex number $p\ne0$

$$
\bigl|1-\tfrac1p\bigr|<1\iff\operatorname{Re}p>\tfrac12,\qquad \bigl|1-\tfrac1p\bigr|=1\iff\operatorname{Re}p=\tfrac12 .
$$

Both follow from $|p-1|^2=|p|^2+1-2\operatorname{Re}p$.

**Step 1 (Jack's lemma [7]).** *Let $w$ be analytic in $\mathbf D$ with $w(0)=0$, and suppose that $|w(z)|<1$ fails somewhere. Then there are $z_0\ne0$ in $\mathbf D$ and a real $k\ge1$ with $|w(z_0)|=1$ and $z_0w'(z_0)=k\,w(z_0)$.*

Among the points with $|w(z)|\ge1$ let $z_0$ be one of smallest modulus. Then $|w|<1$ for $|z|<|z_0|$, and $|w(z_0)|=1$ by continuity. Put $\varphi(\zeta)=w(z_0\zeta)/w(z_0)$. By the Schwarz lemma $|\varphi(\zeta)|\le|\zeta|$ for $|\zeta|<1$. Moreover $\varphi(1)=1$, and $m=\varphi'(1)$ is $z_0w'(z_0)/w(z_0)$. Let $\operatorname{Re}v<0$. For small $t>0$ we have $|\varphi(1+tv)|\le|1+tv|$, with equality at $t=0$. Comparing the derivatives at $t=0$ gives $\operatorname{Re}(mv)\le\operatorname{Re}v$. For $v=-1+is$ this is $1-\operatorname{Re}m-s\operatorname{Im}m\le0$. It holds for all real $s$, so $\operatorname{Im}m=0$ and $\operatorname{Re}m\ge1$. Take $k=m$.

**Step 2.** *If $f\in S^*(\frac12)$, then $\operatorname{Re}g>\frac12$ in $\mathbf D$.*

The function $g$ has no zeros. So $w=1-1/g$ is analytic, and $w(0)=0$. We have to show $|w|<1$. If this fails, take $z_0$ and $k$ from Step 1. There $\operatorname{Re}g=\frac12$. Since $w'=g'/g^2$, the equation $z_0w'=kw$ becomes $z_0g'/g=k(g-1)$. From $f=zg$ we get

$$
\operatorname{Re}\frac{z_0f'(z_0)}{f(z_0)}=1+\operatorname{Re}\frac{z_0g'(z_0)}{g(z_0)}=1+k\bigl(\tfrac12-1\bigr)=1-\tfrac k2\le\tfrac12 .
$$

This contradicts $f\in S^*(\frac12)$.

**Step 3.** *Every convex function belongs to $S^*(\frac12)$.*

Let $Q(z)=f(z)/(zf'(z))$. It is analytic with $Q(0)=1$, because $f'$ has no zeros. Put $w=1-Q$ and $C=1+zf''/f'$. Differentiating $f=zf'Q$ and dividing by $f'$ gives $1=QC+zQ'$, that is $QC=1+zw'$. Suppose that $|w|<1$ fails, and take $z_0$ and $k$ from Step 1. There $QC=1+k(1-Q)$ and $|1-Q|=1$. If $Q=0$, this says $0=1+k$, which is impossible. If $Q\ne0$, then $\operatorname{Re}\frac1Q=\frac12$ and $C=\frac{1+k}Q-k$, so $\operatorname{Re}C=\frac{1-k}2\le0$. This contradicts convexity. Hence $|1-Q|<1$ everywhere. Then $Q\ne0$ and $\operatorname{Re}\frac1Q>\frac12$, and for $z\ne0$ the number $\frac1Q$ is $zf'/f$.

**Step 4 (positivity).** *If $\operatorname{Re}g\ge\frac12$ in $\mathbf D$, then $T_q(f)$ is positive semidefinite.* This is the classical argument of Carathéodory and Toeplitz [8, 9].

Let $0<r<1$ and $h_r(\theta)=2\operatorname{Re}g(re^{i\theta})-1\ge0$. From the power series of $g$,

$$
\frac1{2\pi}\int_0^{2\pi}h_r(\theta)e^{-in\theta}\,d\theta=r^na_{n+1}\qquad(n=0,1,2,\dots).
$$

For complex numbers $u_1,\dots,u_q$ it follows that

$$
\sum_{j,k=1}^q\overline{u_j}\,r^{|k-j|}T_{jk}\,u_k=\frac1{2\pi}\int_0^{2\pi}h_r(\theta)\Bigl|\sum_{k=1}^qu_ke^{-ik\theta}\Bigr|^2d\theta\ \ge0 .
$$

Now let $r$ tend to $1$.

**Step 5 (the bounds).** The eigenvalues of $T_q(f)$ are at least $0$. Their sum is the trace, which is $q$. The determinant is their product. So it is at least $0$, and by the inequality between the geometric and the arithmetic mean it is at most $1$. Steps 2 and 3 show that this applies to both classes. The bounds need only $\operatorname{Re}g\ge\frac12$.

**Step 6 (all values).** The function $f_t$ of Section 3 has $f_t'(z)=(1-tz)^{-2}$ and $1+zf_t''/f_t'=\frac2{1-tz}-1$. The real part of this is positive, because $|tz|<1$. So $f_t$ is convex, and by Step 3 it is also in $S^*(\frac12)$. The matrix $T_q(f_t)$ has the entries $t^{|j-k|}$. Its determinant depends continuously on $t$. It is $1$ for $t=0$ and $0$ for $t=1$, where all rows are equal. By the intermediate value theorem it takes every value in $[0,1]$. (In fact it is $(1-t^2)^{q-1}$.) □

## 5. Proof of Theorem 2

We use $(\lambda)_n=\lambda(\lambda+1)\cdots(\lambda+n-1)$, with $(\lambda)_0=1$. Then $(1-z)^{-\lambda}=\sum_n\frac{(\lambda)_n}{n!}z^n$.

**Step 7 (moments).** *Let $f\in S^*(\alpha)$, $\alpha<1$, $\lambda=2-2\alpha$. There is a probability measure $\nu$ on the closed disk $|y|\le1$ with*

$$
a_{n+1}=\frac{(\lambda)_n}{n!}\int y^n\,d\nu(y)\qquad(n=0,1,2,\dots).
$$

This is a weak form of a known theorem. Brickman, Hallenbeck, MacGregor and Wilken [11] found the closed convex hull of $S^*(\alpha)$. It consists of the functions $\int z(1-xz)^{-\lambda}d\rho(x)$ with probability measures $\rho$ on the circle $|x|=1$. So $\nu$ can even be chosen on the circle, and the functions in $S^*(\alpha)$ are averages of rotations of $s_\alpha$. Perera and Wilken [12, p. 197] state this theorem and credit it to [11] and to a later paper of Cochrane and MacGregor. Hallenbeck [13, Theorem 4] proves a version for functions with real coefficients. We could not open [11]. So we give a direct proof of the form that we need.

The function $(zf'/f-\alpha)/(1-\alpha)$ has positive real part and the value $1$ at $0$. By the theorem of Herglotz it is $\int\frac{1+xz}{1-xz}d\mu(x)$ with a probability measure $\mu$ on the circle $|x|=1$. Therefore

$$
\frac{zf'(z)}{f(z)}-1=\lambda\int\frac{xz}{1-xz}\,d\mu(x),\qquad \frac{f(z)}z=\exp\Bigl(-\lambda\int\log(1-xz)\,d\mu(x)\Bigr).
$$

First let $\mu$ consist of finitely many point masses $m_1,\dots,m_N>0$ at $x_1,\dots,x_N$. Then $f(z)/z=\prod_j(1-x_jz)^{-\lambda m_j}$. Let the random vector $(W_1,\dots,W_N)$ have the Dirichlet distribution with parameters $\lambda m_1,\dots,\lambda m_N$. So $W_j\ge0$, $\sum W_j=1$, and for exponents with $\beta_1+\dots+\beta_N=n$

$$
\mathbf E\prod_jW_j^{\beta_j}=\frac1{(\lambda)_n}\prod_j(\lambda m_j)_{\beta_j} .
$$

Let $Y=\sum_jW_jx_j$. Then $|Y|\le1$, and by the multinomial theorem

$$
\frac{(\lambda)_n}{n!}\,\mathbf E\,Y^n=\sum_{\beta_1+\dots+\beta_N=n}\ \prod_j\frac{(\lambda m_j)_{\beta_j}}{\beta_j!}\,x_j^{\beta_j} .
$$

The right side is the coefficient of $z^n$ in $\prod_j(1-x_jz)^{-\lambda m_j}$, which is $a_{n+1}$. So the distribution of $Y$ is a possible $\nu$.

For a general $\mu$ choose measures with finitely many point masses that converge weakly to $\mu$. Each $a_{n+1}$ is a polynomial in the first $n$ moments of $\mu$, so the coefficients converge. The corresponding measures $\nu$ live on a compact set, so a subsequence converges weakly, and the formula holds for the limit.

**Step 8 (a product of matrices).** Let $A$ be $T_q(s_\alpha)$ in case (a) and $T_q(c_\alpha)$ in case (b). In case (a) let $\nu$ belong to $f$. In case (b) let $\nu$ belong to $zf'$, which is in $S^*(\alpha)$ and has the coefficients $(n+1)a_{n+1}$. The coefficients of $s_\alpha$ are $\frac{(\lambda)_n}{n!}$ and those of $c_\alpha$ are $\frac{(\lambda)_n}{(n+1)\,n!}$. Let $B$ be the Hermitian matrix with entries $\int y^{k-j}d\nu(y)$ for $j\le k$. In both cases

$$
T_q(f)=A\circ B,
$$

where $\circ$ means that entries are multiplied one by one.

The matrix $B$ is $T_q$ of the function $\int\frac z{1-yz}d\nu(y)$. Since $\operatorname{Re}\frac1{1-yz}>\frac12$ for $|yz|<1$, Step 4 shows that $B$ is positive semidefinite. Its diagonal entries are $1$. The matrix $A$ is positive semidefinite by Section 4, because $s_\alpha\in S^*(\alpha)\subset S^*(\frac12)$ for $\alpha\ge\frac12$, and $c_\alpha\in K(\alpha)\subset K(0)$ for $\alpha\ge0$.

**Step 9 (Oppenheim's inequality [10]).** *If $A$ and $B$ are positive semidefinite and $B$ has unit diagonal, then $\det(A\circ B)\ge\det A$.*

By a theorem of Schur, $A\circ B$ is positive semidefinite. So there is nothing to prove if $\det A=0$. Let $A$ be positive definite. Let $A'$ and $B'$ be the blocks without the last row and column, and $\delta=\det A/\det A'>0$. Let $E$ be the matrix whose only nonzero entry is a $1$ in the last diagonal place. Then $\det(A-\delta E)=\det A-\delta\det A'=0$. So the Schur complement of the block $A'$ in $A-\delta E$ is $\det(A-\delta E)/\det A'=0$, and since $A'$ is positive definite, $A-\delta E$ is positive semidefinite. By Schur's theorem $(A-\delta E)\circ B=A\circ B-\delta E$ is positive semidefinite too. Its determinant is $\det(A\circ B)-\delta\det(A'\circ B')$. Hence

$$
\frac{\det(A\circ B)}{\det A}\ \ge\ \frac{\det(A'\circ B')}{\det A'} .\qquad(*)
$$

Repeating this down to matrices with one entry, where the quotient is $1$, proves the claim.

Steps 8 and 9 give the lower bounds of Theorem 2. The upper bound is Theorem 1, because $S^*(\alpha)\subset S^*(\frac12)$ in case (a) and $K(\alpha)\subset K(0)$ in case (b). □

## 6. Proof of Theorem 3

**Part (b).** If the determinant is $1$, there is equality between the two means in Step 5. So all eigenvalues are $1$, and $T_q(f)$ is the identity matrix. The converse is clear.

**Part (a) for $f\in S^*(\frac12)$ and determinant $0$.** If $f(z)=z/(1-xz)$ with $|x|=1$, then $T_{jk}=x^{k-j}$, all rows are proportional, and the determinant is $0$. Conversely let $\det T_q(f)=0$. The function $2g-1$ has positive real part and the value $1$ at $0$. By Herglotz there is a probability measure $\sigma$ on the circle with

$$
g(z)=\int\frac{d\sigma(x)}{1-xz},\qquad a_{n+1}=\int x^n\,d\sigma(x).
$$

A vector $u\ne0$ with $T_q(f)u=0$ satisfies $0=\sum\overline{u_j}T_{jk}u_k=\int|\sum_ku_kx^k|^2d\sigma(x)$. So $\sigma$ is concentrated on the zeros of a polynomial. Hence it consists of finitely many point masses $m_1,\dots,m_N>0$ at different points $x_1,\dots,x_N$, and $g(z)=\sum_jm_jh_j(z)$ with $h_j(z)=1/(1-x_jz)$.

Each $h_j$ satisfies $zh_j'=h_j^2-h_j$. Let $|z|=1$, and let $z$ be none of the poles $\overline{x_j}$. Then $h_j(z)=\frac12+it_j$ with a real number $t_j$, and $zh_j'(z)=-(\frac14+t_j^2)$. So $g(z)=\frac12+i\sum m_jt_j$ is not $0$, and

$$
\operatorname{Re}\frac{zf'(z)}{f(z)}=1+\operatorname{Re}\frac{zg'(z)}{g(z)}=1-\frac12\cdot\frac{\frac14+\sum_jm_jt_j^2}{\frac14+\bigl(\sum_jm_jt_j\bigr)^2} .
$$

Since $f\in S^*(\frac12)$, this is at least $\frac12$ by continuity. Therefore $\sum m_jt_j^2\le(\sum m_jt_j)^2$. As $\sum m_j=1$, the square function is strictly convex and all $m_j$ are positive, all $t_j$ are equal. Then all $h_j(z)$ are equal, and so are all $x_j$. Hence $N=1$ and $f(z)=z/(1-x_1z)$.

**Part (a) in the other cases.** For $\alpha=\frac12$ in Theorem 2 (a) and $\alpha=0$ in Theorem 2 (b) the lower bound is $0$ and the extremal function is $z/(1-z)$, whose rotations are the functions $z/(1-xz)$ with $|x|=1$. Since $K(0)\subset S^*(\frac12)$ by Step 3, what we have just shown settles both cases. It remains to treat $\alpha>\frac12$ in Theorem 2 (a) and $\alpha>0$ in Theorem 2 (b). Let $F$ be $s_\alpha$ or $c_\alpha$, and let $c>0$ be its second coefficient, which is $\lambda$ or $\frac\lambda2$. In both cases $c<1$, so $F$ is not of the form $z/(1-xz)$ with $|x|=1$. By what we have just shown, $\det A\ne0$. So $A=T_q(F)$ is positive definite, and $(*)$ holds for its leading blocks of every size. Suppose that $\det(A\circ B)=\det A$. By $(*)$ the quotients for the sizes $1,2,\dots,q$ do not decrease. The first and the last are $1$, so all are $1$. For size $2$ this says

$$
1-c^2|b|^2=1-c^2,\qquad b=\int y\,d\nu(y).
$$

So $|b|=1$. Since $|y|\le1$, the measure $\nu$ is a point mass at a point $x$ with $|x|=1$. Then the coefficients of $f$ are those of $F$ multiplied by $x^n$, that is $f(z)=\overline xF(xz)$. Conversely, such a rotation has $T_{jk}(f)=x^{k-j}T_{jk}(F)$, and this does not change the determinant. □

## 7. What Lean checks

The Lean 4 files prove, with the library Mathlib and without further assumptions:

- the two inequalities of Theorem 1, for every $q\ge0$ and for every $f$ that satisfies one of the two analytic conditions with $\alpha=\frac12$ or $\alpha=0$. The coefficient $a_n$ is defined as $f^{(n)}(0)/n!$;
- for $q\ge2$ and every $s\in[0,1]$ the existence of one function in both classes whose determinant is $s$;
- part (b) of Theorem 3 for functions as in Theorem 1.

The formal proof follows Steps 1 to 6, except in Step 5. There Lean does not use eigenvalues. It proves $0\le\det M\le\prod_jM_{jj}$ for positive semidefinite matrices $M$ (Hadamard's inequality), and its case of equality, by induction on the size with Schur complements.

Lean does **not** check Theorem 2, part (a) of Theorem 3, or anything in Section 5. It does not check that the analytic condition for convex functions describes the maps onto convex regions, the formula $(1-t^2)^{q-1}$, or the examples in Section 3. A small program compares both sides of Theorem 2 for random functions with at most five point masses and $q\le7$, in floating-point arithmetic. It found no violation. That is a test and not a proof.

## 8. Earlier work

**This is a note, and it claims no discovery.** Its ingredients are known theorems, and they are quickly combined.

The conjecture and the cases $q=2,3$ are due to [1]. The cases $q=4$ are due to [2] and [3]. We know [1] only through [3] and [4], and [2] only through [3]. According to Giri and Kumar [4], the paper [1] has sharp lower and upper bounds of $\det T_2$ and $\det T_3$ for $S^*(\alpha)$ and $K(\alpha)$, $0\le\alpha<1$. So the inequalities of our Theorem 2 are not new for $q=2$ and $q=3$. Giri and Kumar bound $\det T_3$ from below for more general classes. One of their expressions becomes $\frac14(1-\lambda)^2(2+\lambda)(2+3\lambda)$ for $S^*(\alpha)$, and this is $\det T_3(s_\alpha)$.

All tools are classical. Steps 4 and 5 go back to Carathéodory and Toeplitz, Steps 2 and 3 to Marx, Strohhäcker and Jack, and Step 9 is Oppenheim's inequality with a standard proof. The formula in Step 7 follows from the theorem of Brickman, Hallenbeck, MacGregor and Wilken [11]. So Theorem 2 combines three known results: this theorem, the positivity of Carathéodory and Toeplitz, and Oppenheim's inequality. Part (b) also uses the theorem of Marx and Strohhäcker. An expert who sees that $T_q(f)$ is a matrix of moments will find Theorem 1 at once, and it may be known to some.

We found no earlier proof of the conjecture for every $q$, and no earlier remark that it follows from these theorems. We also found no earlier statement of the lower bounds of Theorem 2 for $q\ge4$ and $\alpha$ above the end point, or of part (a) of Theorem 3 for $q\ge4$. Our search was limited, and novelty is not established.

## 9. Limits

- For $S^*(\alpha)$ with $\alpha<\frac12$ the method says nothing. There $\det T_2(s_\alpha)=1-\lambda^2$ is negative, so the matrices $T_q(s_\alpha)$ are not positive semidefinite. The same holds for $K(\alpha)$ with $\alpha<0$, because there $\det T_2(c_\alpha)=1-\frac{\lambda^2}4$ is negative.
- The related determinants $T_{q,n}(f)$ with $n\ge2$, whose first row begins with $a_n$, are not treated.
- We quote the conjecture second-hand. The wording in [1] should be compared.

## References

[1] K. Cudna, O. S. Kwon, A. Lecko, Y. J. Sim, B. Śmiarowska, The second and third-order Hermitian Toeplitz determinants for starlike and convex functions of order $\alpha$. *Bol. Soc. Mat. Mex.* 26 (2020), 361–375. [doi:10.1007/s40590-019-00271-1](https://doi.org/10.1007/s40590-019-00271-1). Not opened, known through [3] and [4].

[2] A. Lecko, Y. J. Sim, B. Śmiarowska, The fourth-order Hermitian Toeplitz determinant for convex functions. *Anal. Math. Phys.* 10 (2020), article 39. [doi:10.1007/s13324-020-00382-3](https://doi.org/10.1007/s13324-020-00382-3). Not opened, known through [3].

[3] Y. Sun, Z.-G. Wang, H. Tang, Sharp bounds on the fourth-order Hermitian Toeplitz determinant for starlike functions of order 1/2. *J. Math. Inequal.* 17 (2023), 985–996. [doi:10.7153/jmi-2023-17-63](https://doi.org/10.7153/jmi-2023-17-63).

[4] S. Giri, S. S. Kumar, Hermitian–Toeplitz determinants for certain univalent functions. [arXiv:2203.10429](https://arxiv.org/abs/2203.10429) (2022). Journal version: *Anal. Math. Phys.* 13 (2023), [doi:10.1007/s13324-023-00800-2](https://doi.org/10.1007/s13324-023-00800-2). We read parts of the arXiv version.

The works [5] to [11] are cited for credit. We did not open them.

[5] A. Marx, Untersuchungen über schlichte Abbildungen. *Math. Ann.* 107 (1933), 40–67. [doi:10.1007/BF01448878](https://doi.org/10.1007/BF01448878).

[6] E. Strohhäcker, Beiträge zur Theorie der schlichten Funktionen. *Math. Z.* 37 (1933), 356–380. [doi:10.1007/BF01474580](https://doi.org/10.1007/BF01474580).

[7] I. S. Jack, Functions starlike and convex of order $\alpha$. *J. London Math. Soc.* (2) 3 (1971), 469–474. [doi:10.1112/jlms/s2-3.3.469](https://doi.org/10.1112/jlms/s2-3.3.469).

[8] C. Carathéodory, Über den Variabilitätsbereich der Fourier'schen Konstanten von positiven harmonischen Funktionen. *Rend. Circ. Mat. Palermo* 32 (1911), 193–217. [doi:10.1007/BF03014795](https://doi.org/10.1007/BF03014795).

[9] O. Toeplitz, Über die Fourier'sche Entwickelung positiver Funktionen. *Rend. Circ. Mat. Palermo* 32 (1911), 191–192. [doi:10.1007/BF03014794](https://doi.org/10.1007/BF03014794).

[10] A. Oppenheim, Inequalities connected with definite Hermitian forms. *J. London Math. Soc.* 5 (1930), 114–119. [doi:10.1112/jlms/s1-5.2.114](https://doi.org/10.1112/jlms/s1-5.2.114).

[11] L. Brickman, D. J. Hallenbeck, T. H. MacGregor, D. R. Wilken, Convex hulls and extreme points of families of starlike and convex mappings. *Trans. Amer. Math. Soc.* 185 (1973), 413–428. [doi:10.1090/S0002-9947-1973-0338337-5](https://doi.org/10.1090/S0002-9947-1973-0338337-5). Known through [12].

Of the next two works we read the parts that we cite.

[12] A. A. S. Perera, D. R. Wilken, On extreme points and support points of the family of starlike functions of order $\alpha$. *Pacific J. Math.* 123 (1986), 197–207. [doi:10.2140/pjm.1986.123.197](https://doi.org/10.2140/pjm.1986.123.197).

[13] D. J. Hallenbeck, Convex hulls and extreme points of families of starlike and close-to-convex mappings. *Pacific J. Math.* 57 (1975), 167–176. [doi:10.2140/pjm.1975.57.167](https://doi.org/10.2140/pjm.1975.57.167).
