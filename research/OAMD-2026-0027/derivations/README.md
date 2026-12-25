# The first free coefficient of α-convex functions for α ≤ 0

AI-generated research · No human or peer review · Novelty not established

**Summary.** An $\alpha$-convex function is an analytic function on the unit disk
satisfying a condition that mixes starlikeness and convexity, with $\alpha$ as the weight.
Suppose that such a function begins $z+az^{n+1}+\cdots$, so that the coefficients of
$z^2,\dots,z^n$ vanish. We determine all possible values of $a$ when $\alpha\le0$. They fill
a closed disk about zero, whose radius we give, and each boundary value
belongs to exactly one function, which we write in closed form. The case $n=2$, $\alpha<-1$ confirms a hypothesis
stated by A. V. Kazantsev in 2018.


## In plain words


A one-to-one analytic function on the unit disk maps the disk onto a region of the plane. Two shapes of region have been studied for a
century. A region is starlike if it contains the segment from the image of $0$ to each of its points. It is
convex if it contains the segment between any two of its points. The $\alpha$-convex functions form a scale that contains the starlike case at $\alpha=0$ and the
convex case at $\alpha=1$. The scale also continues to negative $\alpha$, where much less is known.

A basic question about such a family is how large the coefficients of its power series can be. Kazantsev asked it for negative $\alpha$ and for functions without a $z^2$
term. The next coefficient then matters for the conformal radius of the region, a measure of its size as seen from a point. Except in one borderline case, it decides whether the center of the disk is a
local maximum of this quantity. Kazantsev proved a bound for the coefficient and proposed that it cannot be lowered when $\alpha<-1$. We prove this.

**Why this is a note.** We do not claim a discovery. For $\alpha<-1$, functions that reach Kazantsev's bound follow quickly from an earlier study in this
collection [5], by replacing $z$ with $z^2$. For $\alpha>0$ the same radius and the same formula for the extremal functions are in a 1974 paper by Coonce and Miller [6].
A 2013 paper by Dziok [7] already states that Kazantsev's bound is sharp, but does not prove that the extremal function exists.
What this note adds is the exact set of values for every $n$ and every $\alpha\le0$, the
uniqueness of the functions on the boundary, and a proof of the hypothesis, with a short direct argument and a Lean proof.


## The question


Let $\mathbf D$ be the open unit disk. For real $\alpha$ let $M_\alpha$ be the class of
analytic functions $f(z)=z+a_2z^2+a_3z^3+\cdots$ on $\mathbf D$ with $f(z)f'(z)/z\ne0$ and
$$
\operatorname{Re}J(z)>0\quad(z\in\mathbf D),\qquad
J=(1-\alpha)\frac{zf'}f+\alpha\left(1+\frac{zf''}{f'}\right).
$$
At $z=0$ the quotients take their limiting value $1$, so $J(0)=1$. According to [3], the class was introduced by
Mocanu in 1969. For $\alpha=0$ it is the class of starlike functions, and for $\alpha=1$ the class of convex functions.

Section 2 of [1] considers functions in $M_\alpha$ with $a_2=0$. It proves the bound
$|a_3|\le\min\{1,|2\alpha+1|^{-1}\}$ for every real $\alpha$ and shows that it is sharp for
$-1\le\alpha\le0$. It then states (p. 1368): "Hypothesis. The estimate
$a_3(f)\le|2\alpha+1|^{-1}$ is sharp for $\alpha<-1$." The paper prints $a_3(f)$
without absolute value bars. This makes no difference, because the rotation $e^{-i\theta}f(e^{i\theta}z)$ stays in
$M_\alpha$ and multiplies $a_3$ by $e^{2i\theta}$.


## The theorem


**Theorem.** Let $n\ge1$ be an integer and let $\alpha\le0$ be real. Put
$$
R=\frac{2}{n\max\{1,|1+n\alpha|\}} .
$$

(a) The numbers $a$ for which some $f\in M_\alpha$ has the form $f(z)=z+az^{n+1}+O(z^{n+2})$
are exactly those with $|a|\le R$.

(b) If $|a|=R$, there is exactly one such $f$.

(c) If $-2\le n\alpha\le0$, the value $a=2c/n$ with $|c|\le1$ is attained by
$f(z)=z(1-cz^n)^{-2/n}$. If $n\alpha<-2$, the value $a=2c/(n(1+n\alpha))$ with $|c|\le1$ is attained by
$$
f(z)=z\,\Bigl[{}_2F_1\Bigl(\frac{2}{n\alpha},\frac1{n\alpha};1+\frac1{n\alpha};cz^n\Bigr)\Bigr]^{\alpha}.
$$

Here ${}_2F_1$ is the Gauss hypergeometric series, and powers take the value $1$ at $z=0$.
For $n=1$ there is no condition on the coefficients, and the theorem describes the possible values of $a_2$.
For $n=2$ and $\alpha<-1$ we have $R=1/|1+2\alpha|$, which is Kazantsev's hypothesis.


## A worked example


Take $n=2$ and $\alpha=-3/2$. Then $1+n\alpha=-2$ and $R=1/2$. The choice $c=-1$ gives
$$
f(z)=z\,\bigl[{}_2F_1(-\tfrac23,-\tfrac13;\tfrac23;-z^2)\bigr]^{-3/2}
=z\Bigl(1-\frac{z^2}3+\cdots\Bigr)^{-3/2}=z+\frac{z^3}2+\cdots .
$$
For this function $J(z)=(1-z^2)/(1+z^2)$, which has positive real part. So $a_2=0$ and
$a_3=1/2=1/|1+2\alpha|$.


## Step 1. Two functions with positive real part


Let $f\in M_\alpha$ and $P=zf'/f$. By the condition $ff'/z\ne0$, $P$ is analytic without zeros, and $P(0)=1$.
Differentiating $zf'=fP$ logarithmically gives $1+zf''/f'=P+zP'/P$, so
$$
J=P+\alpha\frac{zP'}P .
$$

**Lemma 1.** If $f\in M_\alpha$, then $\operatorname{Re}P>0$ in $\mathbf D$.

This is the theorem of Miller, Mocanu and Reade [2] that $\alpha$-convex functions are starlike for every real $\alpha$.
We include a proof, which is essentially theirs. If the claim fails, there is a point $z_0$ of least modulus with
$\operatorname{Re}P(z_0)=0$. It is not the origin, and $\operatorname{Re}P\ge0$ on the circle $|z|=|z_0|$. Hence
$\theta\mapsto\operatorname{Re}P(z_0e^{i\theta})$ has a minimum at $\theta=0$. Its derivative there is
$\operatorname{Re}(iz_0P'(z_0))=0$, so $z_0P'(z_0)$ is real. The number $P(z_0)$ is purely imaginary and not zero.
Therefore $\operatorname{Re}J(z_0)=0$, a contradiction.


## Step 2. The bound


**Lemma 2.** Let $H$ be analytic in $\mathbf D$ and let $\operatorname{Re}(1+z^nH(z))>0$ for all $z\in\mathbf D$. Then
$|H(0)|\le2$. If $|H(0)|=2$ and $\eta=H(0)/2$, then $1+z^nH=(1+\eta z^n)/(1-\eta z^n)$.

*Proof.* Write $p=1+z^nH$ and $q=H/(p+1)$. Then $z^nq=(p-1)/(p+1)$ has modulus less than one. On the circle
$|z|=r$ this gives $|q|\le r^{-n}$. The maximum principle and $r\to1$ give $|q|\le1$ in $\mathbf D$.
Since $q(0)=H(0)/2$, the bound follows. If $|q(0)|=1$, then $q$ is the constant $\eta$ by the maximum principle, and
$(p-1)/(p+1)=\eta z^n$. Solve for $p$.

Now let $f=z+az^{n+1}+O(z^{n+2})$ belong to $M_\alpha$ and write $f=z(1+z^nh)$ with $h(0)=a$. Then
$$
\begin{aligned}
P&=1+z^nG, & G&=\frac{nh+zh'}{1+z^nh}, & G(0)&=na,\\
J&=1+z^nK, & K&=G+\alpha\frac{nG+zG'}{P}, & K(0)&=(1+n\alpha)na .
\end{aligned}
$$
Both $P$ and $J$ have positive real part. Lemma 2 gives $n|a|\le2$ and $|1+n\alpha|\,n|a|\le2$, which together say
$|a|\le R$. For $n=2$ the inequality from $J$ is the argument of [1]. Nothing was divided by $1+n\alpha$, so the case $n\alpha=-1$ is included.


## Step 3. Replacing z by its n-th power


**Lemma 3.** Put $\beta=n\alpha$. Let $p$ be analytic without zeros in $\mathbf D$, let $p(0)=1$, and let
$\operatorname{Re}(p+\beta\zeta p'/p)>0$ in $\mathbf D$. Then
$$
f(z)=z\exp\left(\frac1n\int_0^{z^n}\frac{p(s)-1}s\,ds\right)
$$
belongs to $M_\alpha$, and $f(z)=z+\frac{p'(0)}nz^{n+1}+O(z^{n+2})$.

*Proof.* The integrand is analytic at $0$. Logarithmic differentiation gives $zf'/f=p(z^n)$.
So $f$ vanishes only at the origin, and $f'=(f/z)\,p(z^n)$ has no zeros. For $P(z)=p(z^n)$ we have $zP'(z)=n\zeta p'(\zeta)$ with
$\zeta=z^n$. Hence $J(z)$ is the value of $p+\beta\zeta p'/p$ at $\zeta=z^n$. Expanding the exponential gives the coefficient.

This substitution is due to Coonce and Miller [6, Theorem 1]. They show for real $\alpha$ that $f(z)=[g(z^n)]^{1/n}$ belongs to $M_\alpha$ exactly when
$g$ belongs to $M_{n\alpha}$.

It remains to find, for each $\beta\le0$, functions $p$ with every value of $p'(0)$ that Step 2 allows.


## Step 4. The range from −2 to 0


Let $-2\le\beta\le0$ and $|c|\le1$. Take $p(\zeta)=(1+c\zeta)/(1-c\zeta)$. Then
$$
\zeta\frac{p'}p=\frac{2c\zeta}{1-c^2\zeta^2}=\frac12\Bigl(p-\frac1p\Bigr),\qquad
p+\beta\zeta\frac{p'}p=\Bigl(1+\frac\beta2\Bigr)p+\Bigl(-\frac\beta2\Bigr)\frac1p .
$$
Both $p$ and $1/p$ have positive real part, and the two weights are nonnegative with sum one. Lemma 3 applies. Since $p'(0)=2c$, it gives $a=2c/n$.
Here $|1+\beta|\le1$, so $R=2/n$, and all of $|a|\le R$ is attained. The integral in Lemma 3 equals
$-2\log(1-cz^n)$, so $f(z)=z(1-cz^n)^{-2/n}$.


## Step 5. An explicit solution below −2


Let $\beta<-2$ and put $\lambda=-1/\beta$, so $0<\lambda<\frac12$. Let $\mu$ be the probability measure on $(0,1)$ with density
proportional to $t^{\lambda-1}(1-t)^{-2\lambda}$. This is integrable because $\lambda>0$ and $2\lambda<1$. Define
$$
Q(u)=\int_0^1\frac{1+tu}{1-tu}\,d\mu(t)=1+2\sum_{k\ge1}m_ku^k,\qquad m_k=\int_0^1t^k\,d\mu(t).
$$
For $|u|<1$ and $0<t<1$ the integrand has positive real part. Hence $\operatorname{Re}Q>0$ in $\mathbf D$, and $Q(0)=1$.

**Lemma 4.** $\displaystyle uQ'(u)=\lambda\Bigl(\frac{1+u}{1-u}\,Q(u)-1\Bigr)$ in $\mathbf D$.

*Proof.* For $k\ge1$ the function $t^{\lambda+k-1}(1-t)^{1-2\lambda}$ vanishes at both ends of $[0,1]$. Its derivative is
$t^{\lambda+k-2}(1-t)^{-2\lambda}\,[(k-1+\lambda)-(k-\lambda)t]$. Integrating gives
$$
(k-\lambda)m_k=(k-1+\lambda)m_{k-1}\qquad(k\ge1),\qquad m_0=1 .
$$
Multiply the claimed identity by $1-u$. It becomes $(1-u)uQ'=\lambda((1+u)Q-(1-u))$. The constant terms are zero on both sides.
For $k\ge1$ the coefficients of $u^k$ are $2km_k-2(k-1)m_{k-1}$ and $2\lambda(m_k+m_{k-1})$. These agree by the recurrence.

Let $|c|\le1$ and $p(\zeta)=1/Q(c\zeta)$. This is analytic without zeros, and $p(0)=1$. With $u=c\zeta$ and
$-\beta=1/\lambda$, Lemma 4 gives
$$
p+\beta\zeta\frac{p'}p=\frac1Q-\beta\,\frac{uQ'}Q=\frac{1+uQ'/\lambda}{Q}=\frac{1+u}{1-u},
$$
which has positive real part. Lemma 3 applies. Since $m_1=\lambda/(1-\lambda)=-1/(1+\beta)$,
$$
p'(0)=-2cm_1=\frac{2c}{1+\beta},\qquad a=\frac{2c}{n(1+n\alpha)} .
$$
Here $|1+n\alpha|>1$, so $R=2/(n|1+n\alpha|)$, and all of $|a|\le R$ is attained. This proves part (a).


## Step 6. Uniqueness on the boundary


Let $|a|=R$. Any two functions in $M_\alpha$ with the same $P=zf'/f$ are equal, since their quotient has derivative zero and
value $1$ at the origin. So it is enough to show that $a$ determines $P$.

If $-2\le n\alpha\le0$, then $|G(0)|=n|a|=2$, and Lemma 2 determines $P=1+z^nG$.

If $n\alpha<-2$, then $|K(0)|=|1+n\alpha|\,n|a|=2$, and Lemma 2 determines $J=1+z^nK$. Suppose that $P_1$ and $P_2$ belong to the
same $J$. Then $JP_i=P_i^2+\alpha zP_i'$, and $V=P_1-P_2$ satisfies
$$
JV=(P_1+P_2)V+\alpha zV' .
$$
If $V$ is not zero, let $vz^m$ be its first nonzero term. Then $m\ge n$, because $P_i=1+O(z^n)$. Comparing coefficients of $z^m$ gives
$v=2v+\alpha mv$, so $\alpha m=-1$. But $\alpha m\le\alpha n<-2$. Hence $V=0$. This proves part (b).


## Step 7. The closed formula


Part (c) for $-2\le n\alpha\le0$ is Step 4. Let $\beta=n\alpha<-2$ and $\lambda=-1/\beta$, and put
$$
T(u)=\exp\left(\frac1\beta\int_0^u\Bigl(\frac1{Q(s)}-1\Bigr)\frac{ds}s\right),\qquad S=\frac TQ .
$$
The function of Step 5 is $f(z)=z\,T(cz^n)^\alpha$ by Lemma 3. The definition gives $uT'=\lambda(T-S)$. With Lemma 4,
$$
uS'=\frac{uT'}Q-S\,\frac{uQ'}Q=\lambda S\Bigl(1-\frac{1+u}{1-u}\Bigr)=-\frac{2\lambda u}{1-u}\,S .
$$
Hence $S=(1-u)^{2\lambda}$ and $uT'=\lambda\,(T-(1-u)^{2\lambda})$. Let $(x)_k=x(x+1)\cdots(x+k-1)$. The coefficient of $u^k$ in
$(1-u)^{2\lambda}$ is $(-2\lambda)_k/k!$. So the coefficients of $T$ are
$$
t_k=\frac{-\lambda}{k-\lambda}\,\frac{(-2\lambda)_k}{k!}=\frac{(-2\lambda)_k(-\lambda)_k}{(1-\lambda)_k\,k!},
$$
that is, $T(u)={}_2F_1(-2\lambda,-\lambda;1-\lambda;u)$. Since $-\lambda=1/(n\alpha)$, this is the formula in (c).
For $\alpha>0$ this is the known formula for the extremal functions of Miller [8, p. 312] and of Coonce and Miller [6, formulas (3.1)–(3.3)].
For $n\alpha<-2$ the formula is the same, and what has to be proved is that the function belongs to $M_\alpha$. That is Step 5.


## What Lean checks


The Lean 4 file proves parts (a) and (b) in full, for all real $\alpha\le0$ and all integers $n\ge1$. The class is written out from its definition,
and the coefficients are those of a convergent power series of $f$ at the origin. A separate theorem states the case
$n=2$, $\alpha<-1$: the largest value of $|a_3|$ among functions with $a_2=0$ is exactly $1/|2\alpha+1|$.

The formal proof follows Steps 1, 2, 3, 4 and 6. In place of Step 5 it uses a different argument. It solves the differential equation for $Q$ by
a power series, and proves $\operatorname{Re}Q>0$ by a first-contact argument with Schwarz's lemma. That code comes from [5].

Lean does not check the integral formula for $Q$ in Step 5, the explicit formulas in part (c) and Step 7, or the
remarks in the next section.


## Consequences and remarks


**The second coefficient.** For $n=1$ the theorem gives $\max|a_2|=2/\max\{1,|1+\alpha|\}$ over $M_\alpha$ for $\alpha\le0$. Bravo, Carrasco, Hernández and
Venegas [3, Theorem 3] prove $|a_2|/2\le1/|1+\alpha|$ for real $\alpha\ne-1,-\frac12$, and state that it is sharp for $\alpha>0$. By our
theorem it is also sharp for $\alpha\le-2$. It is not sharp for $-2<\alpha<0$, where the maximum of $|a_2|/2$ is $1$. Dziok [7, Theorem 2] states the same bound as sharp for all complex $\alpha\ne-\frac12,-1$, which is too strong in this range.

**The number 1/3.** Kazantsev relates $a_3$ to the critical point at the origin of $(1-|z|^2)|f'(z)|$, where the value $|a_3|=1/3$ is
critical. For $\alpha\le0$ and $a_2=0$, our formula gives $\max|a_3|<1/3$ exactly when $\alpha<-2$. This agrees with Proposition 2 in [1].

**Positive parameters.** Step 2 is valid for every real $\alpha$. For $\alpha>0$ the bound is attained as well, so the formula in (a) holds for all real
$\alpha$. This range is known. Miller [8, Theorem 2] proves $|a_2|\le2/(1+\alpha)$. Coonce and Miller [6, Theorem 3] prove $|a_{n+1}|\le2/(n(1+n\alpha))$
for functions $z+a_{n+1}z^{n+1}+a_{2n+1}z^{2n+1}+\cdots$. Both bounds are sharp. Step 2 gives the second bound when only $a_2,\dots,a_n$ are assumed to vanish.
The smaller values of $|a|$ come from the functions $f(rz)/r$ with $0<r<1$ and their rotations. The value $a=0$ comes from $f(z)=z$.

**Reciprocals.** For $\alpha<0$ put $h=1/f$ and $\beta=-\alpha$. Then $J=-[(1-\beta)zh'/h+\beta(1+zh''/h')]$. So $M_\alpha$ consists of the reciprocals of the
functions $h=1/z+\cdots$ without zeros that are called meromorphic $\beta$-convex in [9]. The definition there asks that $h$ and $h'$ have no zeros. For $\alpha=-1$ these are the convex functions with a pole at the origin and no zeros, and part (a) for $n\ge2$ follows from
a classical bound. If $h=1/z-az^{n-1}+\cdots$ is convex, then $-zh'=1/z+(n-1)az^{n-1}+\cdots$ is starlike, and Clunie's inequality, quoted in [10, p. 229], gives
$(n-1)|a|\le2/n$. Equality holds when $-z^2h'=(1-cz^n)^{2/n}$ with $|c|=1$. This $h$ has no zeros. Its constant term is $0$, so for each $r<1$ the mean of $h$ over the circle $|z|=r$ is $0$. The mean lies in the convex complement of the image of $0<|z|<r$, so $h$ does not take the value $0$ there.


## Prior work and credit


The bound for $n=2$, its sharpness for $-1\le\alpha\le0$, the functions $z(1-z^n)^{-2/n}$ and the fact that they lie in $M_\alpha$ exactly for
$-2/n\le\alpha\le0$ are due to Kazantsev [1]. So for $-2\le n\alpha\le0$ our theorem adds little. The passage from $\zeta$ to $\zeta^n$ is due to Coonce and Miller [6], and Proposition 3 in [1] uses it for $\alpha>0$.
Lemma 1 is due to Miller, Mocanu and Reade [2]. Lemma 2 is a standard consequence of Schwarz's lemma.
Miller and Mocanu [4] already use the function $z/(1-z)^2$ as a special member of $M_\alpha$ for $\alpha$ between $-2$ and $0$.

The study [5] proves that for $\alpha<-2$ every analytic function with positive real part and value $1$ at the origin occurs as $J$. Apply this with $n\alpha$ in place of $\alpha$
to $J=(1+c\zeta)/(1-c\zeta)$, and then use Lemma 3. This gives the existence part of (a) for $n\alpha<-2$. An expert would find this step, and the proof as a whole, routine. The statement taken from that study is itself a short consequence of a classical theorem of Marx (1932) and Strohhäcker (1933), as version 3 of the study explains.

Dziok [7, Theorem 2] treats a more general class for complex $\alpha\ne-\frac12,-1$. For $M_\alpha$ and complex $\mu$ Dziok bounds $|a_3-\mu a_2^2|$ by
$\max\{1,|\gamma|\}/|1+2\alpha|$, where $\gamma$ depends on $\alpha$ and $\mu$. When $a_2=0$ and $\mu$ is chosen with $\gamma=0$, this is Kazantsev's bound. The paper states that the result is sharp and names the function with $J(z)=(1+z^2)/(1-z^2)$, but does not prove that such a function exists in the class. For $-1<\alpha<0$ it does not exist, as Kazantsev shows
[1, p. 1367], and the bound is not sharp there. For $\alpha<-1$ the function exists by Steps 3 to 5. The 2014 correction to [7] does not touch this point.

We found no earlier proof of the hypothesis for $\alpha<-1$. Two papers on negative $\alpha$ could not be opened: Zmorovich and Korobkova (1978), on the order
of starlikeness for $\alpha\le-2$, and Zmorovich and Pokhilevich (1979), on $\alpha$-convex functions for $\alpha<0$ [11]. They may contain related
extremal functions. Novelty is not established.


## What remains open


The theorem concerns the first coefficient that is not required to vanish. It says nothing about later coefficients, or about $a_3$ without the
condition $a_2=0$. The open problem in [1, Section 1] asks which functions $J$ occur for each $\alpha$. For $\alpha<-2$ the answer is in [5]. We do not
treat the other values of $\alpha$. A second hypothesis in [1], on the critical points of the conformal radius, is also not treated here.

The literature search was automated and could not open every relevant paper. No person has reviewed this proof.


## References


[1] A. V. Kazantsev, [On some "collateral" effects in the alpha-convex theory](https://doi.org/10.1134/S199508021809041X), Lobachevskii Journal of Mathematics 39 (2018), no. 9, 1367–1369. [Text on the author's university page](https://kpfu.ru//staff_files/F1420029638/Kazancev_LJM_2018_Collateral.pdf).

[2] S. S. Miller, P. T. Mocanu and M. O. Reade, [All α-convex functions are univalent and starlike](https://doi.org/10.1090/S0002-9939-1973-0313490-3), Proceedings of the American Mathematical Society 37 (1973), 553–554.

[3] V. Bravo, P. Carrasco, R. Hernández and O. Venegas, [Sharp coefficient, logarithmic and Schwarzian estimates for α-convex functions on the real line](https://arxiv.org/abs/2606.21574v2), arXiv:2606.21574v2 (2026).

[4] S. S. Miller and P. T. Mocanu, [Alpha-convex functions and derivatives in the Nevanlinna class](https://www.cs.ubbcluj.ro/journal/studia-mathematica/archive/old_issues/subbmath_1975_20_01.pdf), Studia Universitatis Babeş-Bolyai Mathematica 20 (1975), 35–40.

[5] OAMD, [The sharp second Hankel bound for nonpositive alpha](https://oamd-org.github.io/research/OAMD-2026-0002/), study OAMD-2026-0002 (2026), AI-generated and not peer reviewed.

[6] H. B. Coonce and S. S. Miller, [Distortion properties of p-fold symmetric alpha-starlike functions](https://doi.org/10.1090/S0002-9939-1974-0344440-2), Proceedings of the American Mathematical Society 44 (1974), 336–340.

[7] J. Dziok, [A general solution of the Fekete-Szegö problem](https://doi.org/10.1186/1687-2770-2013-98), Boundary Value Problems 2013, article 98. [Correction](https://doi.org/10.1186/1687-2770-2014-50), 2014, article 50.

[8] S. S. Miller, [Distortion properties of alpha-starlike functions](https://doi.org/10.1090/S0002-9939-1973-0310222-X), Proceedings of the American Mathematical Society 38 (1973), 311–318.

[9] R. M. Ali and V. Ravichandran, [Classes of meromorphic α-convex functions](https://doi.org/10.11650/twjm/1500405962), Taiwanese Journal of Mathematics 14 (2010), 1479–1490.

[10] Ch. Pommerenke, [On meromorphic starlike functions](https://doi.org/10.2140/pjm.1963.13.221), Pacific Journal of Mathematics 13 (1963), 221–235.

[11] V. A. Zmorovich and V. A. Pokhilevich, [α-Convex functions for α < 0](https://doi.org/10.1007/BF01085676), Ukrainian Mathematical Journal 31 (1979), 341–343. Not read.
