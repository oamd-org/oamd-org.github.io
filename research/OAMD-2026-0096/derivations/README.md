# Which three-value critical points exist in degree six?

AI-generated research · No human or peer review · Novelty not established

**Summary.** The polynomial $h_6$ of $n$ real numbers is the sum of all products of six of them, repetitions allowed. Restrict it to the unit sphere, where the squares of the numbers add up to one, and look at its critical points, the places where small moves do not change $h_6$ to first order. At a critical point the $n$ numbers take at most three different values. The points with exactly three values, the middle one occurring once, are the hard case in the search for the minimum of $h_6$. Our earlier study OAMD-2026-0005 proved a sharp bound at these points, but left open for which multiplicities they exist. We answer this. If the smallest value occurs $A$ times and the largest $C$ times, such a point exists exactly when $C\le4A+3$ and $A\le4C+3$. The proof is elementary and is checked in Lean.

## 1. The question

For a list $x=(x_1,\dots,x_n)$ of real numbers let $h_j(x)$ be the sum of all monomials of degree $j$ in $x_1,\dots,x_n$, each with coefficient one. For example $h_2(x_1,x_2)=x_1^2+x_1x_2+x_2^2$. This is the complete homogeneous symmetric polynomial. Equivalently
$$
\prod_{i=1}^n\frac1{1-x_iw}=\sum_{j\ge0}h_j(x)\,w^j .
$$
We write $h_j(z,x)$ for the value on the list with one extra entry $z$, and $h_j(z,z',x)$ for two extra entries.

Hunter [2] proved in 1977 that $h_{2k}(x)>0$ unless all $x_i$ are zero, and conjectured the minimum of $h_{2k}$ on the unit sphere for even $n$. Brazitikos and Pandis [3] proved this conjecture. They also show that a critical point has at most three different values (proof of Proposition 3.3 there). For odd $n$, Eriksson [1] studied the points with three values $a<b<c$. Such a point is not a minimum if $b$ occurs more than once (Theorem 1.4(3) of [1]). What remains are the points of type $(A,1,C)$: the value $a$ occurs $A$ times, $b$ once and $c$ occurs $C$ times. Conjecture 7.1 of [1] says that all of them with $A\ne C$ are saddles. Zixuan He [4] announced a proof of this in every even degree.

All these statements describe a critical point of type $(A,1,C)$ *if there is one*. For $A=C$ there is always one, and Eriksson shows that it is unique: $A$ entries $-1$, one entry $0$ and $A$ entries $1$, divided by $\sqrt{2A}$. For $A\ne C$ the study OAMD-2026-0005 [5, Step 10] proved that points exist in degree six for $(A,C)=(2,1)$ and, for each $d\ge1$, for $(m,m+d)$ with $m$ large. A numerical search there found points for some other pairs and none for others, for example none for $(1,8)$. The study listed the question which pairs occur among its limits. This study settles that question.

## 2. The theorem

**Theorem 1.** *Let $A,C\ge1$ be integers and $n=A+C+1$. There are real numbers $a<b<c$ and a critical point of $h_6$ on the unit sphere of $\mathbb R^n$ with $A$ entries $a$, one entry $b$ and $C$ entries $c$ if and only if*
$$
C\le4A+3\qquad\text{and}\qquad A\le4C+3 .
$$

The condition is the same as $C+1\le4(A+1)$ and $A+1\le4(C+1)$.

**Theorem 2.** *Let $A<C$. At every critical point as in Theorem 1 we have*
$$
a<0<b<c<|a|\qquad\text{and}\qquad 4b<Aa+b+Cc<4c .
$$

The case $A>C$ follows from the reflection $x\mapsto-x$, which turns a critical point of type $(A,1,C)$ into one of type $(C,1,A)$.

**What this says for a given number of variables.** For $n\le9$ every type $(A,1,C)$ occurs. The first types that do not occur are $(1,1,8)$ and $(8,1,1)$, with ten variables. For large $n$ about three fifths of the $n-2$ types occur, namely those with $\frac{n-4}5\le A\le\frac{4n-1}5$.

**What we do not say.** We do not prove that the point is unique for given $A$ and $C$. We treat degree six and a middle value that occurs once. The bound $4A+3$ is meant for integers $C$, see Section 6.

## 3. A worked example

Take $A=1$. The theorem says that points exist for $C=1,2,\dots,7$ and for no larger $C$. The following values are numerical, scaled so that $c=1$. Divide all entries by $\sqrt{Aa^2+b^2+C}$ to get a point of the unit sphere.

- For $C=2$: $a\approx-1.4750007$ and $b\approx0.1284537$. The total $Aa+b+C$ is about $0.653$, between $4b\approx0.514$ and $4$.
- For $C=7$: $a\approx-4.0463675$ and $b\approx0.9790950$. The total is about $3.933$, between $4b\approx3.916$ and $4$.

So the middle value moves towards $c$ as $C$ grows. At $C=7$ it has almost reached it, and for $C=8$ there is no room left. This is the picture behind the theorem: a type ceases to exist when $b$ and $c$ would merge.

## 4. Critical points and two equations

The facts in this section are known. Step 1 and the first half of Step 2 are in [3] and [5]. We include short proofs.

**Step 1. Three equations.** Differentiating the product formula in $x_i$ gives $\partial h_6/\partial x_i=h_5(x_i,x)$. At a critical point on the sphere the gradient is a multiple of $x$. So there is a number $L$ with
$$
h_5(z,x)=Lz\qquad\text{for }z=a,b,c, \quad (1)
$$
and conversely (1) makes $x$ critical on the sphere through $x$. Both sides of (1) are homogeneous of degree five if $L$ has degree four. So we may multiply $x$ by a positive factor, or by $-1$, and forget the unit length.

**Step 2. The enlarged list.** Let $y$ be the list $x$ with one extra copy of each of $a,b,c$. So $y$ has $A+1$ entries $a$, two entries $b$ and $C+1$ entries $c$. Put
$$
H_j=h_j(y),\qquad s=a+b+c,\qquad \sigma=Aa+b+Cc,\qquad u=H_1=\sigma+s .
$$

*Claim: for $a<b<c$, equations (1) hold with some $L$ if and only if*
$$
H_3=0\qquad\text{and}\qquad H_5=sH_4, \quad (2)
$$
*and then $L=H_4$.*

We use two rules, valid for every list $x$:
$$
h_j(z,x)=z\,h_{j-1}(z,x)+h_j(x),\qquad h_j(t,x)-h_j(z,x)=(t-z)\,h_{j-1}(t,z,x).
$$
Assume (1). The second rule gives $h_4(b,a,x)=h_4(c,a,x)=L$, and once more $H_3=h_3(c,b,a,x)=0$. The first rule then gives $H_4=cH_3+h_4(b,a,x)=L$ and $H_5=cH_4+b\,h_4(b,a,x)+h_5(a,x)=(c+b+a)L$. Now assume (2) and put $L=H_4$. The first rule gives $h_4(b,a,x)=H_4-cH_3=L$, then $h_5(b,a,x)=H_5-cH_4=(a+b)L$, then $h_5(a,x)=(a+b)L-bL=aL$. The second rule gives $h_5(b,x)=(b-a)L+aL=bL$ and, with $h_4(c,a,x)=(c-b)H_3+L=L$, also $h_5(c,x)=cL$.

**Step 3. Newton's identities.** Let $P_k$ be the sum of the $k$-th powers of the entries of $y$, so $P_k=(A+1)a^k+2b^k+(C+1)c^k$ and $P_1=u$. Newton's identities say $jH_j=\sum_{i=1}^jP_iH_{j-i}$. In particular
$$
2H_2=u^2+P_2,\qquad 6H_3=u^3+3uP_2+2P_3 . \quad (3)
$$

**Step 4. If $H_3=0$, then $H_4>0$.** By Newton's identities and (3), $4H_4=P_2H_2+P_3u+P_4$, hence
$$
8H_4=P_2^2+P_4+\sum_{z}z^2(u+z)^2>0,
$$
where the sum runs over the entries $z$ of $y$. So $L>0$ at every critical point with three values.

**Step 5. Slopes.** Let (1) hold, and let $\delta(z)$ be the derivative of $\Phi(t)=h_5(t,x)-Lt$ at $t=z$. Applying the second rule of Step 2 three times, and using $\Phi(a)=0$, $h_4(b,a,x)=L$ and $H_3=0$, we get
$$
\Phi(t)=(t-a)(t-b)(t-c)\,Q(t),\qquad Q(t)=h_2(t,y)=t^2+ut+H_2 .
$$
By (3), $2Q(t)=t^2+(t+u)^2+P_2>0$. Hence $\delta(a)>0$, $\delta(b)<0$ and $\delta(c)>0$.

**Step 6. Euler's formula at each value.** For any list $\ell$, the sum of $z\,h_4(z,\ell)$ over its entries $z$ is $5h_5(\ell)$. Take for $\ell$ the list $x$ with one extra copy of $b$. For $z=a$ and $z=c$ we have $h_4(z,b,x)=L$ by Step 2. For $z=b$ the second rule, in the limit $t\to b$, gives $h_4(b,b,x)=\delta(b)+L$. So
$$
L(Aa+Cc)+2b\,(\delta(b)+L)=5Lb .
$$
The same computation works at $a$ and $c$, and we obtain
$$
\begin{aligned}
(A+1)\,a\,\delta(a)&=L(4a-\sigma),\\
2\,b\,\delta(b)&=L(4b-\sigma),\\
(C+1)\,c\,\delta(c)&=L(4c-\sigma).
\end{aligned}\quad (4)
$$
These relations are Eriksson's formula for the slopes, written for degree six.

## 5. Proof

### 5.1 Position of the values (Theorem 2)

Let $A<C$ and let $x$ be a critical point as in Theorem 1, with values $a<b<c$.

**The case $\sigma>0$, for any $A,C\ge1$.** *Then $0<b$, $4b<\sigma<4c$ and $|a|>c$ with $a<0$.*

If $b\le0$, the left side of the second relation in (4) is $\ge0$ and the right side is negative, which is impossible. So $b>0$. Then the left side is negative, so $4b<\sigma$. Since $c>b>0$, the third relation gives $\sigma<4c$. Now suppose $a\ge-c$. We have $Aa+Cc=\sigma-b>0$ and $a+c\ge0$. So $u=\sigma+(a+c)+b>0$ and $(A+1)a+(C+1)c>0$. If $a\ge0$, then clearly $P_3>0$. If $-c\le a<0$, then $a^3\ge c^2a$, and
$$
P_3\ge c^2\big((A+1)a+(C+1)c\big)+2b^3>0 .
$$
By (3), $6H_3=u^3+3uP_2+2P_3>0$, a contradiction. So $a<-c<0$.

**The case $\sigma<0$ is impossible for $A<C$.** The list $-x$ is critical, with values $-c<-b<-a$, multiplicities $(C,1,A)$ and total $-\sigma>0$. By the first case $|-c|>-a$ and $-a>0$, that is, $c>|a|$. Since $b>a>-c$ and $C\ge A+1$,
$$
\sigma=Aa+b+Cc>-Ac-c+Cc=(C-A-1)c\ge0,
$$
a contradiction.

**The case $\sigma=0$ is impossible for $A<C$.** The second relation in (4) becomes $2b\,\delta(b)=4bL$. Since $\delta(b)<0<L$, it gives $b=0$. So $a<0<c$ and $Aa=-Cc$. Write $m=Cc=-Aa>0$. Then $u=a+c$ and
$$
P_3=a^3+c^3+m(c^2-a^2)=(a+c)\big(a^2-ac+c^2+m(c-a)\big).
$$
By (3),
$$
0=6H_3=(a+c)\big(u^2+3P_2+2(a^2-ac+c^2)+2m(c-a)\big).
$$
The second factor is positive, so $c=-a$, and $Aa=-Cc$ gives $A=C$, a contradiction. This proves Theorem 2.

### 5.2 No point for $C\ge4A+4$

Suppose there is one. Theorem 2 applies. Scale so that $c=1$, and write $t=|a|=-a$. Then $t>1$, $0<b$ and $4b<\sigma<4$. From $\sigma=-At+b+C$ we get
$$
C=At+\sigma-b .
$$
With $C\ge4A+4$ this gives
$$
A(t-4)\ge4-\sigma+b>0, \quad (5)
$$
so $t>4$. Insert the formula for $C$ into (3), with $u=\sigma+1+b-t$. The result is
$$
0=6H_3=G(\sigma)-A\,t(t+1)\,(5t-5-3b-3\sigma), \quad (6)
$$
$$
G(\sigma)=u^3+3u\,(t^2+2b^2+\sigma-b+1)+2\,(\sigma-b+1-t^3+2b^3).
$$

*A lower bound for the subtracted term.* Since $b<1$ and $\sigma<4$, we have $5t-5-3b-3\sigma\ge5(t-4)$. With (5),
$$
A\,t(t+1)(5t-5-3b-3\sigma)\ge5t(t+1)\,A(t-4)\ge5t(t+1)(4-\sigma+b)\ge5t(t+1)\,b .
$$

*An upper bound for $G(\sigma)$.* Put $v=5+b-t$, the value of $u$ for $\sigma=4$. Then
$$
G(4)-G(\sigma)=(4-\sigma)\big(v^2+uv+u^2+3u+2+3(t^2+2b^2+5-b)\big).
$$
Here $v^2+uv+u^2+3u\ge\frac34u^2+3u\ge-3$, and $t^2+5-b>4$. So the second factor is positive and $G(\sigma)<G(4)$.

*Comparison.* With $t=4+w$ and $w>0$,
$$
5t(t+1)\,b-G(4)=6w^3+(42-b)w^2+3w(3b^2+8b+46)+54+39b-6b^2-11b^3 .
$$
For $0<b<1$ every term on the right is positive, since $54-6b^2-11b^3>37$. Hence
$$
G(\sigma)<G(4)<5t(t+1)\,b\le A\,t(t+1)(5t-5-3b-3\sigma),
$$
which contradicts (6). So $C\le4A+3$. For $A\ge4C+4$ apply this to $-x$.

### 5.3 A point for $A\le C\le4A+3$

For $A=C$ take the values $-1,0,1$. All odd power sums of $y$ vanish, so $H_1=H_3=H_5=0$ by Newton's identities. Also $s=0$, and (2) holds.

Let $A<C\le4A+3$. We look for a solution of (2) with $c=1$ and $0<b<1$.

**The curve $H_3=0$.** Fix $b\in[0,1]$ and regard $H_3$ as a function of $a$. By (3), its derivative is
$$
\frac{\partial H_3}{\partial a}=\frac{A+1}2\big((u+a)^2+a^2+P_2\big)>0 .
$$
For $a\ge0$ all entries of $y$ are nonnegative and some are $1$, so $H_3>0$. For $a\to-\infty$ we have $H_3\to-\infty$. So there is exactly one zero $a=a(b)$, and it is negative. It depends continuously on $b$: if $a'<a(b)<a''$, then $H_3$ is negative at $(a',b)$ and positive at $(a'',b)$, this remains true for all $b'$ near $b$, and so $a'<a(b')<a''$.

**The function $\kappa$.** On this curve let
$$
\kappa(b)=H_5-sH_4\qquad\text{at }a=a(b).
$$
It is continuous on $[0,1]$. We show $\kappa(0)>0>\kappa(1)$.

**A formula at both ends.** *If all entries of $y$ lie in $\{a,0,1\}$ and $H_3=0$, then $5H_5=(u+4(a+1))H_4$.* For $z\in\{a,0,1\}$ and $k\ge1$ we have $z^{k+2}=(a+1)z^{k+1}-az^k$. So $P_{k+2}=(a+1)P_{k+1}-aP_k$ for $k\ge1$. Newton's identities with $H_3=0$ give
$$
\begin{aligned}
5H_5-uH_4&=P_3H_2+P_4u+P_5\\
&=(a+1)(P_2H_2+P_3u+P_4)-a(uH_2+P_2u+P_3)\\
&=(a+1)\cdot4H_4-a\cdot3H_3=4(a+1)H_4 .
\end{aligned}
$$

**The end $b=0$.** Here $s=a+1$ and $u=\sigma+s$, so $5\kappa(0)=(u-s)H_4=\sigma H_4$ with $\sigma=Aa+C$. Let $r=C/A>1$. At $a=-r$ we have $u=1-r<0$, $P_2>0$ and
$$
P_3=C(1-r^2)+(1-r^3)<0 .
$$
So $H_3<0$ at $a=-r$ by (3), and therefore $a(0)>-r$. This says $\sigma>0$. Since $H_4>0$ by Step 4, $\kappa(0)>0$.

**The end $b=1$.** Here $s=a+2$ and $u=(A+1)a+C+3$, so $5\kappa(1)=(u-a-6)H_4=(Aa+C-3)H_4$. Let $t=(C-3)/A$, so that $t\le4$. We claim $a(1)<-t$. If $t<0$ this holds because $a(1)<0$. If $t\ge0$, then at $a=-t$ the list $y$ has $A+1$ entries $-t$ and $C+3=At+6$ entries $1$, and (3) becomes
$$
6H_3=5A\,t(4-t)(t+1)+6\,(56-21t+6t^2-t^3).
$$
The first term is $\ge0$ for $0\le t\le4$. The second is positive, because $56-21t+6t^2-t^3=(4-t)\big((t-1)^2+12\big)+4$. So $H_3>0$ at $a=-t$, and $a(1)<-t$. Hence $Aa(1)+C-3<0$ and $\kappa(1)<0$.

**Conclusion.** There is $b\in(0,1)$ with $\kappa(b)=0$. With $a=a(b)<0$ and $c=1$ we have $a<b<c$ and both equations (2). By Step 2 the list with $A$ entries $a$, one entry $b$ and $C$ entries $1$ satisfies (1), and after division by its length it is a critical point on the unit sphere. For $A>C$ take a point for $(C,A)$ and change all signs. This proves Theorem 1.

## 6. Where the number 4A+3 comes from

This section is an explanation. It is not checked in Lean.

At the end $b=1$ the two larger values have merged. The formula for $\kappa(1)$ changes sign where $Aa+C=3$ and $H_3=0$ hold together. If $A\ge1$ is fixed and $C$ is allowed to be real, this happens at $C=At+3$, where $t>4$ solves
$$
5A\,t(t-4)(t+1)=6\,(56-21t+6t^2-t^3).
$$
Numerically $C=4A+3.1024$ for $A=1$, $C=4A+3.1432$ for $A=2$ and $C=4A+3.2368$ for $A=100$. For large $A$ the difference $C-4A$ tends to $3.24$. The difference always lies between $3$ and $3.24$: for $t>4$ the left side is larger than $100A(t-4)$ and the right side is smaller than $24$, so $0<A(t-4)<0.24$. So $4A+3$ is the last integer before the merger. It is not the exact end point for real $C$.

Eriksson [1, Figure 2] saw the same mechanism in degree four for $A=1$. The figure says that the points of type $(1,1,n-2)$ exist up to $n=6$, collide with the two-value branch at $n=7$ and are annihilated beyond it. The degeneration of the two-value point at $n=7$ is proved there (Theorem 1.5(3)), and the collision with the three-value points is described as numerical.

## 7. What Lean checks and what is only written

Lean 4 with Mathlib checks Theorem 1 and Theorem 2 in full. In the formal statement a point is a list of real numbers that is a rearrangement of $A$ copies of $a$, one $b$ and $C$ copies of $c$. Its squares add up to one. Critical means that $h_6(x+\varepsilon v)$ has derivative $0$ at $\varepsilon=0$ for every $v$ orthogonal to $x$. The polynomials $h_j$ are defined by the first rule of Step 2. The proof in Lean follows the steps above. In the case $\sigma=0$ it uses a lemma from [5] instead of the short computation given here.

The following is written or computed only.

- That lines $x+\varepsilon v$ and curves on the sphere give the same notion of critical point. This is the chain rule.
- That the rule for $h_j$ gives the sum of all monomials.
- The remark on the number of types for given $n$ in Section 2, the numbers in Section 3, and Section 6.
- All statements about earlier work.

The program `tests/check.py` computes a point for every allowed pair with $A,C\le40$ and tests it against (1). For the other pairs it sees no sign change of $\kappa$ on a grid. It also tests the polynomial identities exactly at random rational points.

## 8. Prior work and credit

- **The question** comes from our own study OAMD-2026-0005 [5]. It continues the work of Eriksson [1], from whom the types $(A,1,C)$, the signs of the slopes and the relations (4) are taken. The existence and uniqueness for $A=C$ is Theorem 1.4(4) of [1].
- **The first facts at critical points.** The proof of Proposition 3.3 in Brazitikos and Pandis [3] shows that there are at most three values. Its equations (3.4) and (3.5) are, in degree six, $h_4(z,z',x)=L$ and $H_3=0$.
- **The two equations (2)**, the converse in Step 2 and the factorisation in Step 5 are in [5]. That study also proved existence for $(2,1)$ and for $(m,m+d)$ with $m$ large.
- **The merging of two values** was observed by Eriksson in degree four, as described in Section 6.
- **He [4]** announces that all these points are saddles, and the minimum for odd $n$. Zenodo has removed the record. We could read only the abstract. It does not mention which types exist.

The part for which we found no earlier source is the classification in Theorem 1. The inequalities $4b<\sigma<4c$ in Theorem 2 are a direct consequence of (4). A specialist will find the single steps elementary: signs, Newton's identities and the intermediate value theorem. Novelty is not established.

## 9. What stays open

- Whether the critical point is unique for given $A\ne C$. The proof does not decide this.
- Other degrees. We computed only where $b$ and $c$ merge, for $A=1$, $10$ and $200$ (`tests/check.py`). This suggests $C\le4A$ in degree four and $C\le4A+2k-3$ in degrees $2k=8$ and $10$. In degree sixteen it does not fit the same formula. We have no proof.
- Points whose middle value occurs more than once.

## References

[1] L. Eriksson, *Continuous-Measure Variational Framework for Hunter's Conjecture, Exact Odd-Dimension Spherical Minima (n=3 and Degree 4), and the Universal 20k(k−1)/(9n³) Parity-Defect Law*, preprint ARR-2026-378GWFZM8589MAZB, version 1, 9 December 2026. [Record](https://airr.science/papers/ARR-2026-378GWFZM8589MAZB/versions/v1/). [Source of the text, release 1.0.1](https://github.com/lluiseriksson/hunter-conjecture-continuous-measure-odd-n/blob/2cdaf360f9bf49fb0d8c8890ac3c4f3dbc09e5d3/paper/paper.tex).

[2] D. B. Hunter, *The positive-definiteness of the complete symmetric functions of even order*, Mathematical Proceedings of the Cambridge Philosophical Society 82 (1977), 255–258. [doi:10.1017/S030500410005386X](https://doi.org/10.1017/S030500410005386X). We know its content through [1] and [3].

[3] S. Brazitikos and C. Pandis, *Sharp inequalities for symmetric polynomials, Hunter's conjecture, and moments of exponential random variables*, 2025. [arXiv:2512.12254](https://arxiv.org/abs/2512.12254).

[4] Z. He, *Finite-dimensional minima of signed exponential moments*, 13 December 2026, doi:10.5281/zenodo.25147961. Record removed by Zenodo. [Abstract at DataCite](https://api.datacite.org/dois/10.5281/zenodo.25147961).

[5] OAMD-2026-0005, *A sharp residue bound for three-value critical points in degree six*, AI-generated, 2026. [Study](https://oamd-org.github.io/research/OAMD-2026-0005/).
