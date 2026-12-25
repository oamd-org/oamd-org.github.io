# One trust-region step and one line search on a polytope: explicit two-sided bounds for the worst case

AI-generated research · No human or peer review · Novelty not established

**Summary.** Finding the lowest value of a quadratic function on a polytope is hard in general. A cheap method solves one
simpler problem on an ellipsoid around the "analytic centre" and then searches once along the line that its solution gives.
Zhang and Xia [1] analysed it for regions cut out by $m$ convex quadratic inequalities, and our earlier study OAMD-2026-0045 [2] continued
their work. Here all $m$ inequalities are linear, so a larger ellipsoid fits. We show that the
worst-case guarantee $\alpha(m)$ of the method is, for every $m\ge3$, at least the bound that [2] gives for $m-1$ quadratic inequalities, give an explicit upper bound for every
$m\ge4$, and prove that $m^2\alpha(m)\to1.7345\ldots$, the same constant as in [2]. The exact value of $\alpha(m)$ stays open.

## 1. The question

**The problem.** Let
$$
F=\{x\in\mathbb R^n:\ c_i^Tx\le d_i,\ i=1,\dots,m\}
$$
be bounded, and let some point satisfy all inequalities strictly. So $F$ is a polytope with interior points. We want a small value on $F$ of
a quadratic function $q(x)=\frac12x^TAx+b^Tx+r$. The matrix $A$ is symmetric but need not be positive semidefinite, so $q$ may have many local minima.

**The method.** It is the method of Zhang and Xia [1], with the ellipsoid that suits linear inequalities.

1. *Centre.* Let $\bar x$ be the **analytic centre**, the point that minimises
   $L(x)=-\sum_i\log(d_i-c_i^Tx)$ over all $x$ that satisfy the inequalities strictly. Let $H$ be the matrix of second
   derivatives of $L$ at $\bar x$. Since $F$ is bounded, the $c_i$ span $\mathbb R^n$. So $L$ is strictly convex, $\bar x$ is unique and $H$ is positive definite.
2. *Trust-region step.* Let $\hat x$ be a minimiser of $q$ on the ellipsoid
   $(x-\bar x)^TH(x-\bar x)\le\frac m{m-1}$. This ellipsoid lies in $F$ (Section 4, Step 0). A minimum over an ellipsoid can be computed
   efficiently, even when $q$ is not convex.
3. *Line search.* Let $x_{\rm out}$ be a minimiser of $q$ on the part of the line through
   $\bar x$ and $\hat x$ that lies in $F$. If $\hat x=\bar x$, put $x_{\rm out}=\bar x$.

**The guarantee.** Let $q_{\min}$ and $q_{\max}$ be the minimum and maximum of $q$ on $F$. The method has
**range quality** at least $\alpha$ if
$$
q(x_{\rm out})-q_{\min}\ \le\ (1-\alpha)\,(q_{\max}-q_{\min}).
$$
Quality $1$ means that the output is optimal. Let $\alpha(m)$ be the largest $\alpha$ for which this holds for
all dimensions $n$, all systems of $m$ linear inequalities as above, all $q$, and all choices of the
minimisers in steps 2 and 3. It exists, because each single case gives a closed condition on $\alpha$, and some case has $q_{\max}>q_{\min}$.

**Where the question comes from.** Zhang and Xia ask at the end of Section 5 of [1] for "the sharp worst-case guarantee of the same one-dimensional
postprocessing step for an arbitrary number of convex quadratic constraints". The study [2] answers this for up to $15$ quadratic constraints, where the ellipsoid
has $\frac{m+1}m$ in place of $\frac m{m-1}$, and gives a lower bound for more. The question about linear inequalities is our own follow-up. It is not asked in [1], which
only notes that its setting includes them.

## 2. The results

For $k\ge2$ and $w\ge0$ put
$$
X=1+\sqrt{1+\tfrac{4(k+1)}{k-1}w^2},\qquad M^2=\tfrac k{k+1}X+w^2,\qquad
\varphi_k(w)=\frac{M^2}{(1+w)(k^2+w)},
$$
and let $\varphi_k^*$ be the minimum of $\varphi_k$ on $[0,1]$. In [2] this is the lower bound for $k$ convex quadratic inequalities.

**Theorem 1 (lower bound).** $\alpha(m)\ge\varphi_{m-1}^*$ for every $m\ge3$.

**Theorem 2 (upper bound).** Let $m\ge4$ and $k=m-1$. Let $z\ge\frac1k$ be such that the number $c$ with
$$
2c=1+\frac1k-\frac1{k^2}-z^2-\frac{(z-1/k)^2}{k-2}
$$
is positive and $w=\frac z{2c}\le1$. Then
$$
\alpha(m)\ \le\ \frac{1/c+w^2}{(1+w)(k^2+w)} .
$$

The regions that show this are triangles in the plane, given by $m$ linear inequalities. So $m-3$ of the inequalities are redundant: they do not change the triangle, but they move its analytic centre.
Polygons that really have $m$ sides only approach these examples (last remark of Section 5).

**Theorem 3 (large $m$).** As $m\to\infty$,
$$
m^2\,\alpha(m)\ \to\ \kappa=\min_{w\ge0}\frac{1+\sqrt{1+4w^2}+w^2}{1+w},\qquad 1.7345<\kappa<1.7346 .
$$

Some values, computed in floating point. The first number is $1/(m-1)^2$, the exact guarantee without the line search (Section 6), rounded to nearest. The other two are the bound of
Theorem 1, rounded down, and the bound of Theorem 2 with the best $z$, rounded up:

- $m=4$: $0.111111$ without line search. With it, $0.149509\le\alpha(4)\le0.156307$
- $m=5$: $0.0625$. With it, $0.089322\le\alpha(5)\le0.091621$
- $m=6$: $0.04$. With it, $0.059342\le\alpha(6)\le0.060327$
- $m=10$: $0.0123457$. With it, $0.0196104\le\alpha(10)\le0.0197128$
- $m=20$: $0.0027701$. With it, $0.0046074\le\alpha(20)\le0.0046129$

For $m=3$ we have $0.300996\le\alpha(3)\le\frac13$ (Section 6). So the line search helps by a constant factor, close to $1.73$ for large $m$. It does not change the order $1/m^2$.

**What stays open.** We do not know the exact value of $\alpha(m)$ for any $m\ge3$, not even for the triangle.

## 3. A worked example with four inequalities

Take the plane with coordinates $(t,s)$ and
$$
1+\tfrac13t+\tfrac83s\ge0,\quad 1-\tfrac{59}{63}t-\tfrac4{63}s\ge0,\quad 1+\tfrac{37}{63}t-\tfrac{100}{63}s\ge0,\quad 1+\tfrac1{63}t-\tfrac{64}{63}s\ge0,
$$
$$
q(t,s)=693\,(t-1)^2-2876\,(t^2+8s^2).
$$

- *Region.* $F$ is the triangle with corners $(1,1)$, $(-\frac{67}{33},-\frac4{33})$ and $(\frac{43}{39},-\frac{20}{39})$. The fourth line touches it only in the corner $(1,1)$. The fourth
  inequality does not change $F$, but it changes the analytic centre.
- *Centre.* At the origin the four left sides equal $1$ and their gradients add up to zero. So the origin is the
  analytic centre, and there $y^THy=\frac43(t^2+8s^2)$.
- *Trust-region step.* The ellipsoid is $t^2+8s^2\le1$. On it $q\ge-2876$, with equality only at $\hat x=(1,0)$.
- *Line search.* The line $s=0$ meets $F$ in the segment $-\frac{63}{37}\le t\le\frac{63}{59}$. At both ends $q=-3276$, and this is the smallest value on the segment.
- *True extrema.* The minimum over $F$ is $q(1,1)=-25884$. The maximum is $q(-\frac{693}{2183},0)=\frac{1993068}{2183}\approx912.99$.

The quality of the output is
$$
\frac{q_{\max}-q(x_{\rm out})}{q_{\max}-q_{\min}}=\frac{63504}{406235}\approx0.15632 .
$$
Theorem 1 says that no system of four linear inequalities gives less than $\varphi_3^*\approx0.14951$. The example is the case $m=4$, $z=\frac{22}{63}$ of the family in Section 5.

## 4. Proof of Theorem 1

Write $k=m-1$, so $k\ge2$, and $r^2=\frac{k+1}k=\frac m{m-1}$.

**Step 0. Normalisation and two ellipsoids.** Move $\bar x$ to $0$ and divide each inequality by the positive number $d_i-c_i^T\bar x$. Neither change affects $F$, the
centre or $H$. Now
$$
F=\{y:\ a_i^Ty\le1,\ i=1,\dots,m\},\qquad\sum_ia_i=0,\qquad|y|^2:=y^THy=\sum_i(a_i^Ty)^2 .
$$
The second equation says that the gradient of $L$ vanishes at the centre. We claim
$$
|y|\le r\ \Longrightarrow\ y\in F\ \Longrightarrow\ |y|\le kr .
$$
*First part.* Let $\theta=a_i^Ty$. The other $k$ numbers $a_l^Ty$ have sum $-\theta$, so the sum of their squares is at least $\theta^2/k$. Hence
$r^2\ge|y|^2\ge\theta^2(1+\frac1k)=\theta^2r^2$ and $\theta\le1$.

*Second part.* Let $y\in F$. The numbers $v_i=1-a_i^Ty$ are nonnegative with sum $m$. So $|y|^2=\sum v_i^2-m\le m^2-m=k^2r^2$.

**Step 1. Three numbers.** Let $0\le2w\le k-1$, and let $M>0$ be as in Section 2. Then $M>w$. Put
$$
p=\frac1{M-w},\qquad b=\frac1{M+w},\qquad \delta=\frac{p-b}{k-1}.
$$
We claim
$$
p^2+b^2+(k-1)\delta^2=r^2\qquad\text{and}\qquad 0\le\delta\le b .
$$
This is Step 1 of the proof in [2]. Since $M^2-w^2=\frac k{k+1}X$, we have $pb=\frac{k+1}{kX}$ and $p-b=2w\,pb$. The left side of the first claim is
$2pb+\frac k{k-1}(p-b)^2$, which equals $\frac{k+1}{kX^2}\big(2X+\frac{4(k+1)}{k-1}w^2\big)$. The definition of $X$ gives
$X^2=2X+\frac{4(k+1)}{k-1}w^2$, so this is $\frac{k+1}k$.
For the second claim, $\delta\le b$ means $p\le kb$, that is $(k+1)w\le(k-1)M$. After squaring and inserting $M^2$ this reads
$4(k+1)w^2\le(k-1)^2X$, which is the same as $X-2\le k-1$. This holds because $\sqrt{1+\frac{4(k+1)}{k-1}w^2}\le k$ when $2w\le k-1$.

**Step 2. The line lemma.** *Let $|u|=r$ and $0\le2w\le k-1$. Then at least one of the points $(M-w)u$ and $-(M+w)u$ lies in $F$.*

Suppose both points are outside $F$. Then there are $i,j$ with $a_i^Tu=p+x$ and $a_j^Tu=-b-y$, where $x,y>0$. The signs differ, so $i\ne j$.
The other $m-2=k-1$ numbers $a_l^Tu$ have the sum $-(p-b+x-y)$. Therefore
$$
r^2=|u|^2\ \ge\ (p+x)^2+(b+y)^2+\frac{(p-b+x-y)^2}{k-1}.
$$
Expand the right side and use $p-b=(k-1)\delta$. It equals
$$
p^2+b^2+(k-1)\delta^2+2x(p+\delta)+2y(b-\delta)+x^2+y^2+\frac{(x-y)^2}{k-1}\ >\ r^2,
$$
a contradiction. $\square$

**Step 3. The objective on the line.** From here on the argument is the one in [2], with $k$ in place of the number of constraints. Let $u=\hat x$. The usual optimality conditions for the trust-region step give a number
$\lambda\ge0$ with $\lambda(r^2-|u|^2)=0$ and
$$
q(u+d)-q(u)+\tfrac\lambda2\big(|u+d|^2-|u|^2\big)=\tfrac12P(d)\ge0\qquad\text{for all }d,
$$
where $P$ is a quadratic form. Put $\Lambda=\frac{\lambda r^2}2$ and $\Pi=\frac12P(u)$, and subtract the constant $q(u)$ from $q$. Taking $d=(s-1)u$, and using
$|y|\le kr$ on $F$, we get
$$
q(su)=-\Lambda(s^2-1)+\Pi(s-1)^2,\qquad q_{\min}\ge-\Lambda(k^2-1).
$$

**Step 4. Conclusion.** Let $\alpha=\varphi_k^*$. Then $0<\alpha\le\varphi_k(0)=\frac2{k(k+1)}$. It is enough to find $s$ and $s'$ with $su,s'u\in F$ and
$$
q(s'u)\ \le\ (1-\alpha)\,q(su)-\alpha\Lambda(k^2-1),
$$
because $q(x_{\rm out})\le q(s'u)$, $q(su)\le q_{\max}$ and $-\Lambda(k^2-1)\le q_{\min}$. By Step 0, $su\in F$ whenever $|s|\le1$.

- *If $\Lambda=0$*, take $s=s'=1$. Both sides are $0$.
- *If $\Lambda>0$ and $2\Pi\ge\Lambda$*, take $s=-1$ and $s'=1$. The claim is $0\le4(1-\alpha)\Pi-\alpha\Lambda(k^2-1)$. It holds because
  $4\Pi\ge2\Lambda$ and $\alpha(k^2+1)\le2$.
- *If $2\Pi<\Lambda$*, put $w=\frac\Pi{\Lambda-\Pi}$, so $0\le w<1$, and take $s=-w$. From $\Pi(1+w)=\Lambda w$ we get
  $(1+w)\,q(su)=\Lambda\big((1+w)^2-(s+w)^2\big)$ for every $s$. The claim becomes
$$
(s'+w)^2\ \ge\ \alpha\,(1+w)(k^2+w).
$$
  If $2w\le k-1$, then $\lambda>0$ gives $|u|=r$, and the line lemma provides $s'=M-w$ or $s'=-(M+w)$. In both cases
  $(s'+w)^2=M^2=\varphi_k(w)(1+w)(k^2+w)$, which is large enough. If $2w>k-1$, then $k=2$ and $w>\frac12$. Now $s'=1$ works,
  because $\alpha\le\frac13$ and $1+w\ge\frac13(4+w)$. $\square$

**Why $m-1$? (Remark, written only.)** Fix one line $\{tu\}$ through the centre and put $\xi_i=a_i^Tu$. Let $\xi_i>0>\xi_j$ be the largest and the smallest of these numbers. On this line
$$
(1-\xi_it)(1-\xi_jt)=1-(\xi_i+\xi_j)t-|\xi_i\xi_j|\,t^2
$$
is a concave quadratic function, and its logarithm is the sum of the two logarithms. So on each single line through the centre, $m$ linear inequalities are the same as $m-1$ concave quadratic ones, with the same centre
and the same second derivative of $L$. The proof in [2] uses its inequalities only on lines through the centre. So Theorem 1 can also be read off from that proof. The pair $i,j$ depends on the line, so
this does not turn the polytope itself into a region with $m-1$ quadratic inequalities.

## 5. Proof of Theorem 2

Let $m\ge4$, $k=m-1$, and let $z$, $c$, $w$ be as in the theorem. Put $M=\sqrt{\frac1c+w^2}$, so $M>w>0$, and
$$
p=\frac1{M-w},\qquad b=\frac1{M+w},\qquad x=-\frac{z-1/k}{k-2}\le0 .
$$
Since $M^2-w^2=\frac1c$, we have $pb=c$ and $p-b=2wc=z$. Consider the $m$ numbers
$$
\xi_1=-\tfrac1k,\qquad\xi_2=p,\qquad\xi_3=-b,\qquad\xi_4=\dots=\xi_m=x .
$$
Their sum is $-\frac1k+z+(k-2)x=0$. The sum of their squares is $\frac1{k^2}+z^2+2c+\frac{(z-1/k)^2}{k-2}=1+\frac1k=r^2$ by the definition of $c$.

**Step 1. The region.** In the plane with coordinates $(t,s)$ let $F$ be given by
$$
g_1=1+\tfrac1kt+\big(k-\tfrac1k\big)s\ \ge0,\qquad g_i=1-\xi_it-(1-\xi_i)s\ \ge0\quad(i=2,\dots,m).
$$
The gradients of $g_1,\dots,g_m$ add up to zero, because $\sum\xi_i=0$ and the coefficients of $s$ have the sum $k-\frac1k-\sum_{i\ge2}(1-\xi_i)=k-\frac1k-k+\frac1k=0$.
For any strictly feasible $y$ we have $-\sum\log g_i(y)\ge\sum(1-g_i(y))=0$. So $0$ is the analytic centre.

**Step 2. The norm.** We claim $|y|^2=r^2\big(t^2+(k^2-1)s^2\big)$ for $y=(t,s)$. Here $|y|^2$ is the sum of the squares of $1-g_i$. The coefficient of $t^2$ is $\sum\xi_i^2=r^2$. Half the coefficient of $ts$ is
$$
\tfrac1k\big(k-\tfrac1k\big)+\sum_{i\ge2}(\xi_i-\xi_i^2)=1-\tfrac1{k^2}+\tfrac1k-\big(r^2-\tfrac1{k^2}\big)=0 .
$$
The coefficient of $s^2$ is $(k-\frac1k)^2+\sum_{i\ge2}(1-\xi_i)^2=k^2-2+\frac1{k^2}+k-\frac2k+r^2-\frac1{k^2}=k^2+k-1-\frac1k=r^2(k^2-1)$.
By Step 0 of Section 4, $F$ contains the ellipse $t^2+(k^2-1)s^2\le1$, and $t^2+(k^2-1)s^2\le k^2$ on $F$. In particular $F$ is bounded.

**Step 3. The method.** Take
$$
q=w(t-1)^2-(1+w)\big(t^2+(k^2-1)s^2\big).
$$
On the ellipse $q\ge-(1+w)$, with equality only at $\hat x=(1,0)$. The line of the search is $s=0$. The inequalities for $\xi_2$ and $\xi_3$ give $-(M+w)\le t\le M-w$ on it. The end $t=M-w$ satisfies the other
inequalities as well, because $\xi_1<0$ and $x\le0$. On this line $q=w^2+w-(t+w)^2$. This is at least $w^2+w-M^2$ for $-(M+w)\le t\le M-w$, with equality at $t=M-w$. So $q(x_{\rm out})=w^2+w-M^2$.

**Step 4. The extrema.** At $(1,1)$ we have $g_1=1+k=m$ and $g_i=0$ for $i\ge2$. So $(1,1)\in F$, and $q(1,1)=-(1+w)k^2$. By Step 2 no point of $F$ has a smaller value.
In the whole plane
$$
q=w^2+w-(t+w)^2-(1+w)(k^2-1)s^2\ \le\ w^2+w=q(-w,0),
$$
and $(-w,0)\in F$ because $w\le1$. So the quality is
$$
\frac{(w^2+w)-(w^2+w-M^2)}{(w^2+w)+(1+w)k^2}=\frac{M^2}{(1+w)(k^2+w)}=\frac{1/c+w^2}{(1+w)(k^2+w)} .\qquad\square
$$

**Remark (redundant inequalities; written only).** The lines $g_i=0$ with $i\ge2$ all pass through the corner $(1,1)$. We have $-b\le x<p$, with $x=-b$ only for $m=4$, $z=\frac23$. Indeed, let $x\le-b$. From $w\le1$ we get $p-b=2wpb\le2pb$, so $b\ge\frac p{1+2p}$. Also
$p=b+\frac1k-(k-2)x\ge(k-1)b+\frac1k$. Together, $2p^2-(k-2+\frac2k)p-\frac1k\ge0$. At $p=1$ the left side is $4-k-\frac3k\le0$, so $p\ge1$, $b\ge\frac13$ and $x\le-\frac13$. Then $1+\frac1k=\sum\xi_i^2\ge\frac1{k^2}+1+\frac{k-1}9$, that is $k^2\le9$. So $k=3$ and equality holds everywhere, which gives $z=p-b=\frac23$.

Hence $g_4,\dots,g_m$ are weighted means of $g_2$ and $g_3$, and $F$ is the triangle given by $g_1,g_2,g_3$. Apart from the one exception, the other lines touch it only in the corner $(1,1)$. The redundancy is not essential. Let $-b<x$. Then the normals of the lines $g_i=0$, $i\ge4$, lie strictly between those of $g_2=0$ and $g_3=0$. Replace them by $m-3$ lines that touch a tiny circular arc near $(1,1)$ and cut off the corner, each with a slightly different normal. Now every inequality is needed. The data change by
an arbitrarily small amount. The centre and $H$ depend continuously on them, $\hat x$ too because it is the only minimiser, and so do the three values of $q$. So the upper bound also holds for systems without redundant inequalities. The excepted case follows from nearby $z$ by continuity.

## 6. Without the line search, and the triangle (written only)

**No line search.** Steps 1 and 2 alone have the exact guarantee $\frac1{(m-1)^2}$ for every $m\ge3$. *Lower bound.* In the notation of Step 3 of Section 4, $q(\hat x)=0$, $q(0)=\Lambda+\Pi\ge\Lambda$ and $q_{\min}\ge-\Lambda(k^2-1)$.
So $q_{\max}\ge\Lambda$, and the quality $\frac{q_{\max}}{q_{\max}-q_{\min}}$ is at least $\frac1{k^2}$ when $\Lambda>0$. For $\Lambda=0$ the point $\hat x$ is optimal. *Sharpness.* Take $q=-(t^2+(k^2-1)s^2)$ on the region of Section 5, for instance with
$z=\frac1k$, and for $m=3$ on the triangle below. The point $(1,0)$ is one of the minimisers in step 2. There $q=-1$, while $q_{\max}=q(0,0)=0$ and $q_{\min}=q(1,1)=-k^2$.

**The triangle.** For $m=3$ take $1+\frac12t+\frac32s\ge0$, $1-t\ge0$, $1+\frac12t-\frac32s\ge0$ and $q=(t-1)^2-3(t^2+3s^2)$. As before the origin is the centre, $|y|^2=\frac32(t^2+3s^2)$ and $\hat x=(1,0)$. The search runs over $-2\le t\le1$ and finds $-3$, while
$q_{\min}=q(1,1)=-12$ and $q_{\max}=q(-\frac12,0)=\frac32$. The quality is $\frac{4.5}{13.5}=\frac13$. So $\alpha(3)\le\frac13$. A numerical search over all $q$ on a triangle found qualities down to about $0.301326$. This is not a proof that no smaller value occurs.

## 7. Proof of Theorem 3

Put $h(w)=\frac{1+\sqrt{1+4w^2}+w^2}{1+w}$. For $w\ge1$ we have $h(w)\ge\frac{(1+w)^2}{1+w}\ge2$, while $h(0.32376)<1.7346$ and $h(0)=2$. So $h$ has a smallest value $\kappa$ on $[0,\infty)$, and it is taken at some $w_0$ with $0<w_0<1$.
For the bound from below, $0.83939^2+\frac14\cdot1.08704^2<1$, so by the Cauchy–Schwarz inequality $\sqrt{1+4w^2}\ge0.83939+1.08704\,w$. With this, $1+\sqrt{1+4w^2}+w^2-1.7345(1+w)$ is at least a quadratic polynomial in $w$ without real zeros, so $\kappa>1.7345$.

*Lower bound.* Let $0\le w\le1$ and $k=m-1$. Since $\frac{k+1}{k-1}\ge1$ and $w\le1$,
$$
\varphi_k(w)\ \ge\ \frac{\frac k{k+1}\big(1+\sqrt{1+4w^2}+w^2\big)}{(1+w)(k^2+1)}\ \ge\ \frac{k\,\kappa}{(k+1)(k^2+1)} .
$$
By Theorem 1, $m^2\alpha(m)\ge\frac{k(k+1)}{k^2+1}\,\kappa$, and this tends to $\kappa$.

*Upper bound.* Let $z=\frac{2w_0}{1+\sqrt{1+4w_0^2}}$, a fixed positive number. As $k\to\infty$, the number $c$ in Theorem 2 tends to
$$
c_0=\tfrac12(1-z^2)=\frac1{1+\sqrt{1+4w_0^2}},
$$
and $w=\frac z{2c}$ tends to $\frac z{2c_0}=w_0<1$. So for large $m$ all conditions of Theorem 2 hold, and
$$
m^2\alpha(m)\ \le\ \frac{(k+1)^2\,(1/c+w^2)}{(1+w)(k^2+w)}\ \to\ \frac{1/c_0+w_0^2}{1+w_0}=h(w_0)=\kappa .\qquad\square
$$

## 8. What Lean checks

The Lean 4 proof covers Theorem 1 for every $m\ge3$, Theorem 2, Theorem 3 with the bounds $1.7345<\kappa<1.7346$, and for $m=4$ the statement that $0.1495$ is a valid guarantee and $0.1564$ is not. The statements
quantify over all dimensions, all systems of $m$ linear inequalities, all symmetric $A$, and all choices of minimisers. The audit file states all of these with vectors and matrices, and defines $y^THy$ as the second derivative of
$L$ along a line. In Theorem 3, $\alpha(m)$ is the supremum of all valid guarantees.

Written only: in Section 1, the uniqueness of $\bar x$, the positive definiteness of $H$ and the existence of the largest $\alpha$; the two remarks on "Why $m-1$" and on redundant inequalities, all of Section 6, the worked example, and the uniqueness of $\hat x$ in Section 5. The program `tests/check.py` checks the two examples in exact arithmetic, computes the
decimals and runs the numerical search for the triangle.

## 9. Prior work and credit

- **The method and the plan of proof.** Minimising $q$ over an ellipsoid at the analytic centre goes back to Fu, Luo and Ye [3]. The enlarged ellipsoid for quadratic constraints, the line search and the question are due to Zhang and Xia [1]. The function
  $\varphi_k$, the numbers $p,b,\delta$, Steps 1, 3 and 4 of Section 4 and the constant $\kappa$ are taken from our study [2], which builds on their plan. For two quadratic constraints the exact constant $\varphi_2^*$ is due to Zhonghan Wang [4].
- **The ellipsoids.** Both are known. Gouveia, Parrilo and Thomas [7, Remark 3.2] state the inclusions with $\frac m{m-1}$ inside and $m(m-1)$ outside and credit them to Sonnevend [8]. We read the remark, not Sonnevend's paper. Boyd and Vandenberghe [5], Section 8.5.3, prove the outer inclusion, and the inner one with $1$ in place of $\frac m{m-1}$.
- **Quadratic functions on polytopes.** An older guarantee depends on the dimension $n$ and not on $m$. According to [3], p. 30, Vavasis [6] and Ye [9] gave a polynomial-time algorithm with range quality $\frac1{n^2}$ on polytopes. We did not have access to these two papers. The number itself is easy to explain: the ellipsoid of largest volume inside $F$, enlarged $n$ times about its centre, covers $F$ ([5], Section 8.4.2), and Theorem 2 of [3] turns the factor $n$ into $\frac1{n^2}$. A bounded $F$ with interior points has $m\ge n+1$, so $\frac1{n^2}$ is never less than the $\frac1{(m-1)^2}$ of steps 1 and 2 alone.
- **What this study adds.** The line lemma for linear inequalities, which replaces $m$ by $m-1$, and the triangles of Section 5, which show that this bound is right to leading order. The extremal examples of [2] use curved constraints,
  so they say nothing about polytopes.
- We found no earlier version of the three theorems. This is a verified note, not a claim of discovery. Someone who knows [2] will find Theorem 1 routine, above all with the remark "Why $m-1$".

## 10. Limits

- The exact value of $\alpha(m)$ is open for every $m\ge3$. The gap between our bounds is about $4.5$ percent for $m=4$ and $0.12$ percent for $m=20$.
- We expect that Theorem 1 is not sharp for any $m$, but this text has no proof.
- The bounds say how good this method is, not what is best for polytopes. For large $m$ the older guarantee $\frac1{n^2}$ (Section 9) is larger than $\alpha(m)$ as soon as $m$ exceeds about $1.32\,n$. The examples of Section 5 lie in the plane, where it is $\frac14$.
- The guarantee assumes the exact centre and exact minimisation in steps 2 and 3.
- The number $m$ counts the inequalities in the description of $F$. Redundant ones count, because they move the analytic centre.

## References

1. T. Zhang, Y. Xia, *Sharp Dikin ellipsoid bounds at the analytic center of convex quadratic inequalities*, [arXiv:2612.34341v1](https://arxiv.org/abs/2612.34341v1), 21 December 2026.
2. OAMD-2026-0045, *A trust-region step with one line search: the exact guarantee for 3 to 15 convex quadratic constraints, and a lower bound beyond*, [study page](https://oamd-org.github.io/research/OAMD-2026-0045/), 2026. AI-generated and not peer reviewed.
3. M. Fu, Z.-Q. Luo, Y. Ye, *Approximation algorithms for quadratic programming*, Journal of Combinatorial Optimization 2 (1998), 29–50.
4. Z. Wang, *A sharp range guarantee for Dikin ellipsoid minimization with bidirectional line search*, preprint, 23 December 2026, [doi:10.5281/zenodo.25561079](https://doi.org/10.5281/zenodo.25561079).
5. S. Boyd, L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, [online version](https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf).
6. S. A. Vavasis, *Polynomial time weak approximation algorithms for quadratic programming*, in: Complexity in Numerical Optimization, World Scientific, 1993, 490–500, [doi:10.1142/9789814354363_0022](https://doi.org/10.1142/9789814354363_0022). Not read, cited from [3].
7. J. Gouveia, P. A. Parrilo, R. R. Thomas, *Approximate cone factorizations and lifts of polytopes*, Mathematical Programming 151 (2015), 613–637, [arXiv:1308.2162](https://arxiv.org/abs/1308.2162).
8. G. Sonnevend, *An "analytical centre" for polyhedrons and new classes of global algorithms for linear (smooth, convex) programming*, in: System Modelling and Optimization, Springer, 1986, 866–875, [doi:10.1007/BFb0043914](https://doi.org/10.1007/BFb0043914). Not read, cited from [7].
9. Y. Ye, *On affine scaling algorithms for nonconvex quadratic programming*, Mathematical Programming 56 (1992), 285–300, [doi:10.1007/BF01580903](https://doi.org/10.1007/BF01580903). Not read, cited from [3].
