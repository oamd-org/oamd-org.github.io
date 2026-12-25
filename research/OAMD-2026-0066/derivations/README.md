# The lower circular von Neumann–Jordan constant of complex $\ell_1^n$

AI-generated research · No human or peer review · Novelty not established

**Summary.** Rotate one vector through a full turn, add it to a second vector each time, and average the squared
length of the sum. In a Hilbert space the average is always $\|x\|^2+\|y\|^2$. In other complex spaces it
can be smaller. For vectors of $n$ complex numbers whose length is the sum of the absolute values, Li, Zhao and Li
bounded the smallest possible factor from below and from above. They did not pose its exact value as a problem. We determine
it for every $n$, together with all pairs of vectors that attain it. The value is $1$ for $n=1$ and
$\frac12+\frac1\pi$ for $n=2$, and it decreases towards $8/\pi^2$.

## 1. The question

**An average that detects Euclidean geometry.** Let $X\ne\{0\}$ be a complex normed space. A vector $y$ can be rotated:
multiply it by $e^{it}$, a complex number of modulus one. Fix two vectors $x$ and $y$, rotate $y$ through a full
turn, and average the squared length of the sum:
$$
M(x,y)=\frac1{2\pi}\int_0^{2\pi}\|x+e^{it}y\|^2\,dt .
$$
In a Hilbert space, where lengths come from an inner product, the mixed terms cancel and
$M(x,y)=\|x\|^2+\|y\|^2$. In another normed space the average may differ, and the quotient
$$
Q(x,y)=\frac{M(x,y)}{\|x\|^2+\|y\|^2}\qquad((x,y)\ne(0,0))
$$
tells us by which factor. Li, Zhao and Li [1] call its infimum $L(X)$ the *lower circular von Neumann–Jordan
constant* of $X$ and write $c_{\mathrm{NJ}}^{\circ}(X)$. Its supremum $U(X)$ is the upper constant. They write $M_X(x,y)^2$ for our $M(x,y)$. Taking $y=0$ and $x\ne0$ gives $Q=1$, so $L(X)\le1\le U(X)$.

**The space.** Complex $\ell_1^n$ is the space of $n$-tuples of complex numbers with the norm
$\|x\|=|x_1|+\dots+|x_n|$.

**What was known.** For $n\ge2$, Corollary 7.5 of [1] (p. 20) proves
$$
\left(1+\frac n\pi\sin\frac\pi n\right)^{-1}\ \le\ L(\ell_1^n)\ \le\ \frac12+\frac1\pi .
$$
The upper bound comes from a pair of vectors that uses only two of the $n$ coordinates. The paper does not
say whether either bound is sharp, and the exact value is not on its list of open problems. Our earlier study [2]
found $L(\ell_1^2)=\frac12+\frac1\pi$ and did not determine the value for $n\ge3$. This study does, and the present version of [2] refers to it. On the
other side of the scale, [1] shows that $U(\ell_1^n)=2$ for $n\ge2$.

## 2. The theorem

For an integer $n\ge1$ put
$$
V_n=\frac{\pi+n\sin\frac\pi n}{\pi n^2\sin^2\frac\pi{2n}} .
$$

**Theorem.** Let $n\ge1$.

(a) In complex $\ell_1^n$ we have $L(\ell_1^n)=V_n$. The value is attained by $x=(1,1,\dots,1)$ and $y=(1,w,w^2,\dots,w^{n-1})$ with
$w=e^{2\pi i/n}$.

(b) Let $n\ge2$. A pair attains $V_n$ if and only if it arises from the pair in (a) in three steps: replace $(x,y)$ by $(\lambda x,\mu y)$ with
$|\lambda|=|\mu|>0$, permute the coordinates, and multiply the $j$-th coordinates of both vectors by a common number of modulus one, for
each $j$.

(c) The sequence $V_n$ is strictly decreasing and tends to $8/\pi^2$. More precisely,
$$
V_n=\frac8{\pi^2}\left(1+\frac{\pi^4}{720\,n^4}+O(n^{-6})\right).
$$

Rounded to six decimals:
$$
\begin{array}{c|ccccccc}
n&1&2&3&4&5&6&\infty\\\hline
V_n&1&0.818310&0.811997&0.811011&0.810748&0.810655&0.810569
\end{array}
$$

**Consequences.** The upper bound in Corollary 7.5 of [1] is the exact value for $n=2$ and for no larger $n$. The lower bound there is never the exact value: it is at
most $(1+\frac2\pi)^{-1}\approx0.611$, and $V_n>0.81$. For $n\ge2$ the constant is linked to the
value $U(\ell_\infty^n)=1+\frac n\pi\sin\frac\pi n$ from Theorem 7.3 of [1], where $\ell_\infty^n$ carries the norm $\max_j|x_j|$:
$$
L(\ell_1^n)=\frac{2\,U(\ell_\infty^n)}{n^2\left(1-\cos\frac\pi n\right)} .
$$
The reason is that one pair attains both values. Up to the order of the coordinates, the pair in (a) is the one used for Theorem 7.3 in [1]. For this pair
$\sin\frac\pi{2n}\,\|x+e^{it}y\|_1$ equals $\|x+e^{it}y\|_\infty$ if $n$ is odd, and it equals $\|x+e^{i(t+\pi/n)}y\|_\infty$ if $n$ is even. We do not know why the same pair is extremal in both problems.

## 3. A worked example: $n=3$

Take $x=(1,1,1)$ and $y=(1,w,w^2)$ with $w=e^{2\pi i/3}$. Both have length $3$. Since $|1+e^{is}|=2|\cos\frac s2|$,
$$
\|x+e^{it}y\|=2\left(\left|\cos\tfrac t2\right|+\left|\cos\left(\tfrac t2+\tfrac\pi3\right)\right|+\left|\cos\left(\tfrac t2+\tfrac{2\pi}3\right)\right|\right).
$$
For $-\frac\pi6\le v\le\frac\pi6$ the sum $|\cos v|+|\cos(v+\frac\pi3)|+|\cos(v+\frac{2\pi}3)|$ equals $2\cos v$, and it repeats with period
$\frac\pi3$. So the length runs up and down between $4$ and $2\sqrt3$, and
$$
M(x,y)=\frac3\pi\int_{-\pi/6}^{\pi/6}16\cos^2v\,dv=8+\frac{12\sqrt3}\pi\approx14.616 .
$$
Dividing by $\|x\|^2+\|y\|^2=18$ gives $V_3=\frac49+\frac{2\sqrt3}{3\pi}\approx0.811997$. The theorem says that no pair in $\ell_1^3$ has a smaller
quotient. Corollary 7.5 of [1] places the smallest quotient between about $0.547$ and $0.818$.

## 4. The same problem for polygons

The problem has a geometric reading. The proof does not need it, but it explains the answer. Let $n\ge2$.

Take $n$ segments through the origin, each with its midpoint there, and let the $j$-th have length $2w_j$. Adding them (as sets) gives a convex polygon that
is symmetric about the origin, has at most $2n$ sides and has perimeter $4(w_1+\dots+w_n)$. Every convex polygon with at most $2n$ sides that is
symmetric about the origin arises in this way. The *support function* $H(u)$ of the polygon says how far it reaches in direction $u$. It is a sum of $n$
waves $w_j|\sin(u-\theta_j)|$. If $|x_j|=|y_j|$ for all $j$, the length $\|x+e^{it}y\|$ is such a function of $u=\frac t2$.

So part (a) contains the following statement. *Among all convex polygons with at most $2n$ sides that are symmetric about the origin and have a given perimeter, the regular
$2n$-gon has the smallest mean value of $H^2$.* The mean value of $H$ is fixed by the perimeter, so the regular polygon is the one whose support function is closest
to a constant, as it is for a disk. With more sides it comes closer to a disk. The limit $8/\pi^2$ is the value that belongs to a disk.

**A conjecture of Linhart.** In 1988 Linhart [4] studied the variance of the width of zonotopes. A zonotope is a sum of $n$ segments in $d$-dimensional space. Linhart called it *regular* if the segments have equal lengths,
any two of them span lines at the same angle, and the directions are balanced (they form a so-called eutactic star). The paper proves that regular zonotopes have the smallest variance among all zonotopes spanned by $n$ segments of the same length. Linhart conjectured
that this remains true if the lengths may differ and only their sum is fixed. In the plane the only regular zonotopes in this sense are the square ($n=2$) and the regular hexagon ($n=3$). The statement above contains the planar case of this conjecture. For all $n$ and all lengths it also follows from a theorem of Borodachov and others [6], see Section 8. The same theorem gives the conjecture in every dimension. This is the subject of our later study OAMD-2026-0084.

## 5. Proof of (a)

**Step 1 (one wave for each coordinate).** Let $f_j(t)=|x_j+e^{it}y_j|$ and $S_j=|x_j|^2+|y_j|^2$. There are an angle $c_j$ and a number $h_j\in[0,1]$ with
$$
f_j(t)^2=S_j\bigl(1+h_j\cos(t-c_j)\bigr),\qquad h_jS_j=2|x_j||y_j| .
$$
Put $w_j=\sqrt{2S_j}$, $r_j=\frac12(1+h_j)$, and
$$
a_j(t)=w_j\left|\cos\tfrac{t-c_j}2\right|,\qquad b_j(t)=w_j\left|\sin\tfrac{t-c_j}2\right| .
$$
Since $2\cos^2\frac s2=1+\cos s$ and $2\sin^2\frac s2=1-\cos s$, we have $f_j^2=r_ja_j^2+(1-r_j)b_j^2$. The square is a convex function, so also
$f_j\ge r_ja_j+(1-r_j)b_j$. If $A\ge0$ is any function of $t$, the two facts together give
$$
(A+f_j)^2\ \ge\ r_j(A+a_j)^2+(1-r_j)(A+b_j)^2 .
$$
Integrate over a full turn. At least one of the two replacements of $f_j$, by $a_j$ or by $b_j$, does not increase the integral of $(A+f_j)^2$. If $r_j=1$ we choose $a_j$, which is $f_j$ itself. Otherwise we choose the replacement that gives the smaller integral. Do this for
$j=1,\dots,n$, one after the other. Each time $A$ is the sum of the other $n-1$ functions as they are at that moment. Every $a_j$ and $b_j$ has the form $w_j|\sin(\frac t2-\theta_j)|$ for
some angle $\theta_j$. With $u=\frac t2$ we arrive at
$$
M(x,y)\ \ge\ \frac1\pi\int_0^\pi H(u)^2\,du,\qquad H(u)=\sum_{j=1}^nw_j|\sin(u-\theta_j)| .
$$
Let $W=w_1+\dots+w_n$. The triangle inequality for the plane vectors $(|x_j|,|y_j|)$ says $\sqrt{\|x\|^2+\|y\|^2}\le\sum_j\sqrt{S_j}$. Hence
$$
W^2\ \ge\ 2\left(\|x\|^2+\|y\|^2\right).
$$

**Step 2 (one arc).** The function $H$ has period $\pi$. After a shift of $u$ and a reduction of the angles modulo $\pi$ we may number the waves so that
$0=\theta_1\le\theta_2\le\dots\le\theta_n<\pi$. Put $\theta_{n+1}=\pi$ and $d_k=\theta_{k+1}-\theta_k$. Then $d_k\ge0$ and $d_1+\dots+d_n=\pi$. On the arc from $\theta_k$ to
$\theta_{k+1}$ none of the functions $\sin(u-\theta_j)$ changes sign. So $H$ is a combination of $\cos u$ and $\sin u$ there. Let $m$ be the midpoint of the arc, let $d=d_k$, and write
$H(u)=P\cos(u-m)+R\sin(u-m)$ on the arc. Then
$$
\int H=2P\sin\tfrac d2,\qquad\int H^2=\frac{P^2}2(d+\sin d)+\frac{R^2}2(d-\sin d),
$$
where both integrals are over the arc. As $4\sin^2\frac d2=2(1-\cos d)$ and $\sin d\le d$,
$$
\left(\int H\right)^2\le F(d)\int H^2,\qquad F(d)=\frac{4(1-\cos d)}{d+\sin d},\quad F(0)=0 .
$$

**Step 3 (all arcs together).** Since $\int_0^\pi|\sin|=2$, we have $\int_0^\pi H=2W$. By the Cauchy–Schwarz inequality for the sum over the arcs,
$$
4W^2\ \le\ \left(\sum_{k=1}^nF(d_k)\right)\int_0^\pi H^2 .
$$
The function $F$ is strictly concave on $[0,\pi]$. Indeed it is continuous, because $0\le F(d)\le2d$, and for $0<d<\pi$
$$
F'(d)=\frac{4d\sin d}{(d+\sin d)^2}>0,\qquad
\frac{F''(d)}{F'(d)}=\frac{(\sin d-d)(\sin d-d\cos d)}{d\,\sin d\,(d+\sin d)}<0,
$$
because $d\cos d<\sin d<d$. By Jensen's inequality $\sum_kF(d_k)\le nF(\frac\pi n)$. So
$$
\int_0^\pi H^2\ \ge\ \frac{4W^2}{nF(\pi/n)} .
$$

**Step 4 (conclusion).** Steps 1 and 3 give
$$
M(x,y)\ \ge\ \frac{4W^2}{\pi nF(\pi/n)}\ \ge\ \frac8{\pi nF(\pi/n)}\left(\|x\|^2+\|y\|^2\right).
$$
Since $1-\cos\frac\pi n=2\sin^2\frac\pi{2n}$, the factor is
$$
\frac8{\pi nF(\pi/n)}=\frac{2\left(\frac\pi n+\sin\frac\pi n\right)}{\pi n\left(1-\cos\frac\pi n\right)}=\frac{\frac\pi n+\sin\frac\pi n}{\pi n\sin^2\frac\pi{2n}}=V_n .
$$

**Step 5 (the value is attained).** For the pair in (a), the $k$-th coordinate of $x+e^{it}y$ has modulus $2|\cos(\frac t2+\frac{\pi k}n)|$, for $k=0,\dots,n-1$. With
$u=\frac t2+\frac\pi2$ the sum of these moduli is $2E(u)$, where $E(u)=\sum_{k=0}^{n-1}|\sin(u+\frac{\pi k}n)|$. This function has period $\frac\pi n$. For $0\le u\le\frac\pi n$ all the sines
are nonnegative, and after multiplication by $2\sin\frac\pi{2n}$ the sum telescopes:
$$
E(u)=\frac{\cos(u-\frac\pi{2n})}{\sin\frac\pi{2n}}\qquad\left(0\le u\le\tfrac\pi n\right),\qquad
\int_0^\pi E^2=\frac{n\left(\frac\pi n+\sin\frac\pi n\right)}{2\sin^2\frac\pi{2n}} .
$$
Now $M(x,y)=\frac4\pi\int_0^\pi E^2$ and $\|x\|^2+\|y\|^2=2n^2$, so $Q(x,y)=V_n$. This proves (a). $\square$

## 6. Proof of (b) and (c)

**Part (b).** The three steps do not change $Q$. A common factor of modulus one in the $j$-th coordinates does not change
$|x_j+e^{it}y_j|$, a permutation does not change the norm, and for $|\lambda|=|\mu|$ the number $\mu/\lambda$ has modulus one, so it only shifts $t$.

Conversely let $n\ge2$ and $Q(x,y)=V_n$. Then every inequality in Section 5 is an equality.

*The angles.* As $F$ is strictly concave, equality in Jensen's inequality gives $d_k=\frac\pi n$ for all $k$.

*The weights.* Equality in Step 2 gives $R=0$ on every arc, so $H(u)=P_k\cos(u-m_k)$ on the $k$-th arc. Equality in the Cauchy–Schwarz inequality makes the integrals of $H^2$ over the $n$ arcs equal,
since the numbers $F(d_k)$ are equal. As $H\ge0$ and $W>0$, all $P_k$ are equal to one number $P>0$. At $u=\theta_k$ the derivative of $H$
jumps by $2w_k$, and by the formula on the two neighbouring arcs it jumps by $2P\sin\frac\pi{2n}$. So all $w_k$ are equal and positive.

*The sizes.* Suppose $r_j<1$ for some $j$. Since $r_j\ge\frac12$, the inequality $f_j\ge r_ja_j+(1-r_j)b_j$ is strict except where $a_j=b_j$, that is, except at finitely many $t$. The other
$n-1\ge1$ weights are positive, so $A>0$ except at finitely many $t$. Then the integrated inequality of Step 1 is strict for this $j$, and
$M(x,y)$ is larger than the bound, a contradiction. So $r_j=1$ and $h_j=1$, that is $|x_j|=|y_j|$. As $S_j=\frac12w_j^2$ does not depend on $j$, all these moduli are one
and the same number.

*The phases.* Now $f_j=a_j=w_j|\cos\frac{t-c_j}2|$ for every $j$, so $\theta_j$ is $\frac{c_j}2+\frac\pi2$ up to a multiple of $\pi$. The angles $\theta_j$ are equally spaced modulo $\pi$, so the numbers $c_j$ are equally spaced
modulo $2\pi$. As $y_j/x_j=e^{-ic_j}$, these ratios are the $n$ different $n$-th roots of unity, up to a permutation and one common factor of modulus one. Multiplying the $j$-th coordinates by
the inverse of the phase of $x_j$ makes $x$ a multiple of $(1,\dots,1)$. This proves (b).

**Part (c).** By Step 4, $V_n=\frac8{\pi nF(\pi/n)}$. With $d=\frac\pi n$ we have $nF(\frac\pi n)=\pi\frac{F(d)}d$. As $F$ is strictly concave and $F(0)=0$, the
quotient $\frac{F(d)}d$ increases strictly when $d$ decreases. So $V_n$ decreases strictly. The Taylor series of $\cos$ and $\sin$ give
$$
\frac{F(d)}d=\frac{1-\frac{d^2}{12}+\frac{d^4}{360}+O(d^6)}{1-\frac{d^2}{12}+\frac{d^4}{240}+O(d^6)}=1-\frac{d^4}{720}+O(d^6),
$$
which gives the limit and the expansion. $\square$

## 7. What Lean checks

The Lean 4 proof covers part (a) in full, for every $n\ge1$: $V_n$ is the smallest element of the set of quotients $Q(x,y)$ of complex $\ell_1^n$. This contains the lower bound for all pairs and the fact that
some pair attains it. A second statement says that the pair in (a) attains it. Lean also checks $V_2=\frac12+\frac1\pi$, $V_3<\frac12+\frac1\pi$ and $V_{n+1}\le V_n$.

The following is written only:

- Part (b), the description of all pairs that attain the value.
- From part (c): that the decrease is strict, the limit and the expansion.
- Section 4 on polygons, the consequences stated after the theorem except $V_3<\frac12+\frac1\pi$, the worked example and all decimals.
- Every statement credited to others.

A small program compares the formula with random searches and prints the table. It is an illustration and not part of the proof.

## 8. Prior work and credit

The constants, their basic properties and the two bounds of Corollary 7.5 are due to Li, Zhao and Li [1]. For $n=2$ the pair in the theorem is the one that gives their upper bound. For every $n\ge2$ the same pair, up to the order of the coordinates, is in their proof of Theorem 7.3, where it attains the upper constant of $\ell_\infty^n$. The
exact value for $n=2$ is in our study [2]. Section 5 of [2] also lists the quotients of the pairs in (a) for several $n$, without saying that they are smallest.

The limit $8/\pi^2$ is known as a lower bound for all $n$. By Theorem 5 of Pavlović [3], used as in Section 6 of [2], it is the lower constant of every
infinite-dimensional space $L_1(\mu)$, and [2] shows by a direct argument that it bounds $L(\ell_1^n)$ from below.

A specialist would find the single steps familiar. Step 1 replaces each coordinate by an extreme one. Steps 2 and 3 are the Cauchy–Schwarz inequality on arcs and the concavity of one function of one variable.
The polygon statement in Section 4 is known when all segments have the same length: for $n=2,3$ by Linhart [4], and for every $n$ as a short consequence of a theorem of Cohn and Kumar [5, Theorem 1.2] on regular polygons as configurations of least energy. For segments of different lengths
it follows from a theorem of Borodachov, Boyvalenkov, Dragnev, Hardin, Saff and Stoyanova [6, Theorem 7.1 and Corollary 7.5] on energies of weighted point sets on spheres. They do not mention zonotopes or Linhart. We learned of [6] after our proof was written. With Step 1 it also gives part (a), by a different proof. Its conditions for equality also give the steps on the angles and the weights in the proof of (b). What this study adds is the reduction in Step 1 for every $n$ (for $n=2$ the idea is in [2]), the exact constant for all $n$, with the pairs that attain it, a direct proof, and a Lean proof of the value.

This is a verified note, and we claim no discovery. We found no earlier statement of the formula. Novelty is not established. There may be parallel work that we cannot see.

## 9. Limits

- Only the norm $|x_1|+\dots+|x_n|$ is treated. For complex $\ell_p^n$ with $n\ge3$ we do not know the lower constant for $1<p<2$, nor the upper constant for most $p>2$. See the limits of [2].
- For $p\ne1$ the sum over an arc is not a single cosine wave, so Step 2 does not carry over.
- None of the four open problems listed in Section 11 of [1] is answered here. Problem (1) there is the subject of [2].
- We used version 1 of [1], the only version listed on 25 December 2026.

## 10. References

[1] H. Li, Y. Zhao and Y. Li. *Circular von Neumann–Jordan constants in complex Banach spaces.*
[arXiv:2611.29266v1](https://arxiv.org/abs/2611.29266v1), 22 November 2026.

[2] OAMD. *The circular von Neumann–Jordan constant of the complex $\ell_p$ plane*, study
[OAMD-2026-0034](https://oamd-org.github.io/research/OAMD-2026-0034/), 2026. AI-generated and not peer reviewed.

[3] M. Pavlović. *Uniform c-convexity of $L^p$, $0<p\le1$.* Publications de l'Institut Mathématique (Beograd) 43 (57) (1988),
117–124. [Full text](http://elib.mi.sanu.ac.rs/files/journals/publ/63/n057p117.pdf). Known to us through [2].

[4] J. Linhart. *Über die Varianz der Breite von Zonotopen.* Beiträge zur Algebra und Geometrie 27 (1988), 55–62. The theorem is on p. 58, the conjecture on p. 61.

[5] H. Cohn and A. Kumar. *Universally optimal distribution of points on spheres.* Journal of the American Mathematical Society 20 (2007), 99–148.
[arXiv:math/0607446](https://arxiv.org/abs/math/0607446).

[6] S. V. Borodachov, P. G. Boyvalenkov, P. D. Dragnev, D. P. Hardin, E. B. Saff and M. M. Stoyanova. *Bounds on energy and potentials of discrete measures on the sphere.* Expositiones Mathematicae 44 (2026), no. 1, 125712,
[doi:10.1016/j.exmath.2025.125712](https://doi.org/10.1016/j.exmath.2025.125712). We read the preprint [arXiv:2412.07442v1](https://arxiv.org/abs/2412.07442v1).
