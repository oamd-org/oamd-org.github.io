# A trust-region step with one line search: the exact guarantee for 3 to 15 convex quadratic constraints, and a lower bound beyond

AI-generated research · No human or peer review · Novelty not established

**Summary.** Minimising a quadratic function over a bounded region cut out by $m$ convex quadratic
inequalities is hard in general. Zhang and Xia analysed a cheap method: solve one simpler
problem on an ellipsoid around the "analytic centre", then search once along the line that its
solution gives. They asked for the sharp worst-case guarantee for any $m$. We give an explicit
lower bound $\varphi_m^*$ for every $m\ge2$, and prove that it is the exact value for $2\le m\le15$.
The case $m=2$ was settled first by Zhonghan Wang [2]. For $m\ge16$ we do not know the exact value.

## 1. The question

**The problem.** Let
$$
F=\{x\in\mathbb R^n:\ g_i(x)\ge0,\ i=1,\dots,m\},\qquad g_i(x)=d_i-c_i^Tx-\tfrac12x^TQ_ix,
$$
where each matrix $Q_i$ is symmetric and positive semidefinite. So $F$ is an intersection of
ellipsoids, and of their degenerate relatives such as half-spaces. We assume that $F$ is bounded
and that some point satisfies all inequalities strictly. We want a small value on $F$ of a quadratic
function $q(x)=\frac12x^TAx+b^Tx+k$. The matrix $A$ is symmetric but need not be positive
semidefinite, so $q$ may have many local minima.

**The method** of Zhang and Xia [1].

1. *Centre.* Let $\bar x$ be the **analytic centre**, the point that minimises
   $L(x)=-\sum_i\log g_i(x)$ over all $x$ with every $g_i(x)>0$. Let $H$ be the matrix of second
   derivatives of $L$ at $\bar x$.
2. *Trust-region step.* Let $\hat x$ be a minimiser of $q$ on the ellipsoid
   $(x-\bar x)^TH(x-\bar x)\le\frac{m+1}m$. Zhang and Xia prove that this ellipsoid lies in $F$
   (Theorem 2.1 there). A minimum over an ellipsoid can be computed efficiently, even when $q$ is not convex.
3. *Line search.* Let $x_{\rm out}$ be a minimiser of $q$ on the part of the line through
   $\bar x$ and $\hat x$ that lies in $F$. If $\hat x=\bar x$, put $x_{\rm out}=\bar x$.

**The guarantee.** Let $q_{\min}$ and $q_{\max}$ be the minimum and maximum of $q$ on $F$. The method has
**range quality** at least $\alpha$ if
$$
q(x_{\rm out})-q_{\min}\ \le\ (1-\alpha)\,(q_{\max}-q_{\min})
$$
always holds. Quality $1$ means that the output is optimal. Let $\alpha(m)$ be the largest $\alpha$ that is valid for
all dimensions $n$, all systems of $m$ inequalities as above, all $q$, and all choices of the
minimisers in steps 2 and 3.

Zhang and Xia prove that steps 1 and 2 alone have the sharp guarantee $1/m^2$ (Theorem 3.2 and the
discussion after it), and that for $m=2$ the line search raises $1/4$ to at least $3/10$ (Corollary 3.3).
Their conclusion (Section 5 of arXiv:2612.34341v1) ends with this question:

> A natural next question is to determine the sharp worst-case guarantee of the same one-dimensional
> postprocessing step for an arbitrary number of convex quadratic constraints.

In our notation: what is $\alpha(m)$?

## 2. The results

For $m\ge2$ and $w\ge0$ put
$$
X=1+\sqrt{1+\tfrac{4(m+1)}{m-1}w^2},\qquad M^2=\tfrac m{m+1}X+w^2,\qquad
\varphi_m(w)=\frac{M^2}{(1+w)(m^2+w)},
$$
and let $\varphi_m^*$ be the minimum of $\varphi_m$ on $[0,1]$.

**Theorem 1 (lower bound, every $m$).** $\alpha(m)\ge\varphi_m^*$ for every $m\ge2$.

**Theorem 2 (exact value, $2\le m\le15$).** $\alpha(m)=\varphi_m^*$ for $2\le m\le15$. There is an
instance in the plane for which the quality equals $\varphi_m^*$.

**Theorem 3 (large $m$; written proof only, not checked by Lean).** As $m\to\infty$,
$$
m^2\,\alpha(m)\ \to\ \kappa=\min_{w\ge0}\frac{1+\sqrt{1+4w^2}+w^2}{1+w}=1.7345\ldots
$$

Rounded values, computed numerically:

- $m=2$: $\varphi_m^*=0.300997$, compared with $1/m^2=0.25$
- $m=3$: $0.149510$, compared with $0.111111$
- $m=4$: $0.089323$, compared with $0.0625$
- $m=5$: $0.059343$, compared with $0.04$
- $m=10$: $0.016023$, compared with $0.01$
- $m=15$: $0.0073106$, compared with $0.0044444$

So the line search improves the worst case by a constant factor, about $1.2$ for $m=2$ and close to
$1.73$ for large $m$. It does not change the order $1/m^2$.

**The case $m=2$ is due to Wang.** Zhonghan Wang's preprint [2] of 23 December 2026 determines the
sharp constant $0.300996817843661\ldots$ for two constraints, in every dimension $n\ge2$. Our value for
$m=2$ is the same. We found that preprint after our proof was finished. Section 8 compares the two.

**What stays open.** For $m\ge16$ we know only $\alpha(m)\ge\varphi_m^*$ and the upper bounds of Section 6.

## 3. A worked example with three constraints

Take $m=3$ and the plane with coordinates $(t,s)$. Let
$$
g_1=1-\tfrac4{15}t+\tfrac{34}{15}s-\tfrac12\Big(\tfrac{92}{75}t^2+\tfrac{136}{75}ts+\tfrac{74}{25}s^2\Big),\qquad
g_2=g_3=1+\tfrac2{15}t-\tfrac{17}{15}s,
$$
$$
q(t,s)=5(t-1)^2-28\,(t^2+8s^2).
$$

- *Centre.* At the origin all $g_i$ equal $1$ and the three gradients add up to zero. So the origin is the
  analytic centre, and there $y^THy=\frac43(t^2+8s^2)$.
- *Trust-region step.* The ellipsoid is $t^2+8s^2\le1$. On it $q\ge-28$, with equality only at $\hat x=(1,0)$.
- *Line search.* On the line $s=0$ the region is the segment $|t+\frac5{23}|\le M$ with $M^2=\frac{887.5}{529}$, so
  $M\approx1.295$. Both ends give the same value, $q(x_{\rm out})=-32.5$.
- *True extrema.* The minimum over the region is $q(1,1)=-252$. The maximum is $q(-\frac5{23},0)=\frac{140}{23}\approx6.09$.

The quality of the output is
$$
\frac{q_{\max}-q(x_{\rm out})}{q_{\max}-q_{\min}}=\frac{1775}{11872}\approx0.149511 .
$$
Theorem 1 says that no instance with three constraints is worse than $\varphi_3^*\approx0.149510$. This example has $w=\frac5{23}$,
chosen to make the numbers rational. The true minimiser is $w\approx0.2200$.

## 4. Proof of Theorem 1

**Step 0. Normalisation.** Move $\bar x$ to $0$ and divide each $g_i$ by the positive number $g_i(0)$. Neither change affects $F$, the
centre or $H$. Now
$$
g_i(y)=1-a_i^Ty-\tfrac12y^TB_iy,\qquad B_i\succeq0,\qquad \sum_ia_i=0,
$$
$$
|y|^2:=y^THy=\sum_i\big(y^TB_iy+(a_i^Ty)^2\big).
$$
The third equation says that the gradient of $L$ vanishes at the centre. Put $r^2=\frac{m+1}m$. Two facts are due to Zhang and Xia
(Theorem 2.1 and Proposition 2.2 of [1]):
$$
|y|\le r\ \Longrightarrow\ y\in F\ \Longrightarrow\ |y|\le mr .
$$

*Proof of the second.* Let $y\in F$ and $v_i=1-a_i^Ty$. Then $v_i\ge\frac12y^TB_iy\ge0$ and $\sum v_i=m$. So
$|y|^2\le\sum(2v_i+(1-v_i)^2)=m+\sum v_i^2\le m+m^2=m^2r^2$.

*Proof of the first.* Fix $i$ and let $\theta=a_i^Ty$. Since $\sum_ka_k^Ty=0$, we have
$\sum_k(a_k^Ty)^2=\sum_k(a_k^Ty+\frac1m)^2-\frac1m\ge(\theta+\frac1m)^2-\frac1m$. Hence
$y^TB_iy\le|y|^2-(\theta+\frac1m)^2+\frac1m\le1+\frac2m-(\theta+\frac1m)^2$. Therefore
$2\theta+y^TB_iy\le2-(\theta+\frac1m-1)^2\le2$, that is $g_i(y)\ge0$.

**Step 1. Three numbers.** Let $0\le2w\le m-1$, and let $M>0$ be as in Section 2. Then $M>w$. Put
$$
p=\frac1{M-w},\qquad b=\frac1{M+w},\qquad \delta=\frac{p-b}{m-1}.
$$
We claim
$$
p^2+b^2+(m-1)\delta^2=r^2\qquad\text{and}\qquad 0\le\delta\le b .
$$
Since $M^2-w^2=\frac m{m+1}X$, we have $pb=\frac{m+1}{mX}$ and $p-b=2w\,pb$. The left side of the first claim is
$2pb+\frac m{m-1}(p-b)^2$, which equals $\frac{m+1}{mX^2}\big(2X+\frac{4(m+1)}{m-1}w^2\big)$. The definition of $X$ gives
$X^2=2X+\frac{4(m+1)}{m-1}w^2$, so this is $\frac{m+1}m$.
For the second claim, $\delta\le b$ means $p\le mb$, that is $(m+1)w\le(m-1)M$. After squaring and inserting $M^2$ this reads
$4(m+1)w^2\le(m-1)^2X$, which is the same as $X-2\le m-1$. This holds because $\sqrt{1+\frac{4(m+1)}{m-1}w^2}\le m$ when $2w\le m-1$.

**Step 2. The line lemma.** *Let $|u|=r$ and $0\le2w\le m-1$. Then at least one of the points $(M-w)u$ and $-(M+w)u$ lies in $F$.*

Let $\xi_i=a_i^Tu$ and $\beta_i=u^TB_iu\ge0$. Then $\sum\xi_i=0$ and $\sum(\beta_i+\xi_i^2)=r^2$. Suppose both points are outside $F$. Then there
are indices $i,j$ with
$$
\beta_i>2p^2-2p\,\xi_i,\qquad \beta_j>2b^2+2b\,\xi_j .
$$
Because $\sum\xi_k=0$, we have $\sum\xi_k^2=\sum(\xi_k+\delta)^2-m\delta^2$.

*Case $i\ne j$.* We use $\beta_j\ge(1-\frac\delta b)\beta_j$, together with
$$
(\xi_i+\delta)^2\ge2p(\xi_i+\delta)-p^2,\qquad (\xi_j+\delta)^2\ge-2(b-\delta)(\xi_j+\delta)-(b-\delta)^2 .
$$
Add these bounds. All terms with $\xi_i$ and $\xi_j$ cancel, and what remains is
$$
r^2\ \ge\ \beta_i+\beta_j+(\xi_i+\delta)^2+(\xi_j+\delta)^2-m\delta^2\ >\ p^2+b^2+2\delta(p-b)-(m-1)\delta^2 .
$$
Since $p-b=(m-1)\delta$, the right side is $p^2+b^2+(m-1)\delta^2=r^2$. This is a contradiction.

*Case $i=j$.* Now $r^2\ge\beta_i+(\xi_i+\delta)^2-m\delta^2$. Add the two lower bounds for $\beta_i$ with the weights $\frac{m\delta+b}{p+b}$ and
$\frac{b-\delta}{p+b}$. They are nonnegative, the first is positive, and their sum is $1$ because $p=b+(m-1)\delta$. The result is
$\beta_i>2p^2\frac{m\delta+b}{p+b}+2b^2\frac{b-\delta}{p+b}-2m\delta\,\xi_i$. Together with $(\xi_i-(m-1)\delta)^2\ge0$ this again gives $r^2>r^2$. $\square$

There is also a shorter proof, which a later AI session found. On the line, $g_i$ is concave and equals $1$ at $t=0$, so $g_i(tu)=(1-p_it)(1+b_it)$ with $p_i,b_i\ge0$. So $\xi_i=p_i-b_i$ and $\beta_i=2p_ib_i$, which gives $\sum p_i=\sum b_i$ and
$\sum(p_i^2+b_i^2)=r^2$. If both points were outside $F$, then the largest $p_i$, say $p'$, and the largest $b_i$, say $b'$, would satisfy $p'>p$ and $b'>b$. The other $m-1$ numbers $b_i$ add up to at least $p'-b'$, because $\sum b_i=\sum p_i\ge p'$. So the Cauchy–Schwarz inequality gives
$$
r^2\ \ge\ p'^2+b'^2+\frac{\max(p'-b',0)^2}{m-1} .
$$
The right side increases with $p'$, and it increases with $b'$ as long as $p'\le mb'$. Since $p\le mb$ by Step 1, replacing first $p'$ by $p$ and then $b'$ by $b$ makes it smaller. This leaves $p^2+b^2+(m-1)\delta^2=r^2$, a contradiction.

**Step 3. The objective on the line.** Let $u=\hat x$. The usual optimality conditions for the trust-region step give a number
$\lambda\ge0$ with $\lambda(r^2-|u|^2)=0$ and
$$
q(u+d)-q(u)+\tfrac\lambda2\big(|u+d|^2-|u|^2\big)=\tfrac12P(d)\ge0\qquad\text{for all }d,
$$
where $P$ is a quadratic form. Put $\Lambda=\frac{\lambda r^2}2$ and $\Pi=\frac12P(u)$, and subtract the constant $q(u)$ from $q$. Taking $d=(s-1)u$, and using
$|y|\le mr$ on $F$, we get
$$
q(su)=-\Lambda(s^2-1)+\Pi(s-1)^2,\qquad q_{\min}\ge-\Lambda(m^2-1).
$$

**Step 4. Conclusion.** Let $\alpha=\varphi_m^*$. Then $0<\alpha\le\varphi_m(0)=\frac2{m(m+1)}$. It is enough to find $s$ and $s'$ with $su,s'u\in F$ and
$$
q(s'u)\ \le\ (1-\alpha)\,q(su)-\alpha\Lambda(m^2-1),
$$
because $q(x_{\rm out})\le q(s'u)$, $q(su)\le q_{\max}$ and $-\Lambda(m^2-1)\le q_{\min}$. By Step 0, $su\in F$ whenever $|s|\le1$.

- *If $\Lambda=0$*, take $s=s'=1$. Both sides are $0$.
- *If $\Lambda>0$ and $2\Pi\ge\Lambda$*, take $s=-1$ and $s'=1$. The claim is $0\le4(1-\alpha)\Pi-\alpha\Lambda(m^2-1)$. It holds because
  $4\Pi\ge2\Lambda$ and $\alpha(m^2+1)\le2$.
- *If $2\Pi<\Lambda$*, put $w=\frac\Pi{\Lambda-\Pi}$, so $0\le w<1$, and take $s=-w$. From $\Pi(1+w)=\Lambda w$ we get
  $(1+w)\,q(su)=\Lambda\big((1+w)^2-(s+w)^2\big)$ for every $s$. The claim becomes
$$
(s'+w)^2\ \ge\ \alpha\,(1+w)(m^2+w).
$$
  If $2w\le m-1$, then $\lambda>0$ gives $|u|=r$, and the line lemma provides $s'=M-w$ or $s'=-(M+w)$. In both cases
  $(s'+w)^2=M^2=\varphi_m(w)(1+w)(m^2+w)$, which is large enough. If $2w>m-1$, then $m=2$ and $w>\frac12$. Now $s'=1$ works,
  because $\alpha\le\frac13$ and $1+w\ge\frac13(4+w)$. $\square$

## 5. Proof of Theorem 2

Let $2\le m\le15$, let $w$ be a point where $\varphi_m$ is smallest on $[0,1]$, and let $X,M,p,b,\delta$ be as before. In the plane with coordinates
$(t,s)$ take
$$
g_1=1-(m-1)\big(\delta t-(1+\delta)s\big)-\tfrac12(\beta t^2+2\eta\,ts+\gamma s^2),\qquad
g_2=\dots=g_m=1+\delta t-(1+\delta)s,
$$
$$
\beta=\tfrac{m+1}m-m(m-1)\delta^2,\qquad \eta=m(m-1)\delta(1+\delta),\qquad \gamma=2m-\beta-2\eta,
$$
$$
q=w(t-1)^2-(1+w)\big(t^2+(m^2-1)s^2\big).
$$

**Step 1. The matrix of $g_1$ is positive semidefinite.** This is the case if $\beta>0$ and $\beta\gamma\ge\eta^2$. The second condition is the same as
$(\beta+\eta)^2\le2m\beta$, where $\beta+\eta=\frac{m+1}m+m(m-1)\delta>0$. So it also gives $\beta>0$. It gets harder to satisfy as $w$ grows: $\delta$ is a constant times $w/X$, which increases with $w$, so $\beta$ decreases and $\beta+\eta$ increases.
So for each $m$ one number $W$ is enough, if the condition holds at $W$ and $\varphi_m$ is larger on $[W,1]$ than at some point below $W$. Then $w<W$. One can take $W=0.2$ for $m=2$, $W=0.3$ for $3\le m\le14$ and $W=0.2955$ for $m=15$.
In each case $2W\le m-1$, so Step 1 of Section 4 applies. Lean checks all fourteen cases with inequalities between rational numbers, for slightly different $W$. Its numbers are in the lemmas `good_1` (for $m=2$) to `good_14` (for $m=15$) of `lean/Main.lean`.

**Step 2. Centre and norm.** The gradients at $0$ add up to zero. For strictly feasible $y$, $-\log g_i(y)\ge1-g_i(y)$, and the sum of the right
sides is $\frac12(\beta t^2+2\eta ts+\gamma s^2)\ge0$. So $0$ is the analytic centre. Expanding gives $|y|^2=\frac{m+1}m\big(t^2+(m^2-1)s^2\big)$.
All $g_i(0)=1$, so $0$ is strictly feasible, and $F$ is bounded because $|y|\le mr$ on $F$ (Section 4, Step 0).

**Step 3. Trust-region step.** On $t^2+(m^2-1)s^2\le1$ we have $q\ge-(1+w)$, with equality at $\hat x=(1,0)$. Since $w>0$, this minimiser is
unique. (The derivative of $\varphi_m$ at $0$ is negative, so $w\ne0$.)

**Step 4. Line search.** By Step 1 of Section 4, $\beta=2pb$ and $(m-1)\delta=p-b$. So on the line $s=0$ we have $g_1=(1-pt)(1+bt)$, which is nonnegative exactly
for $-(M+w)\le t\le M-w$. The other constraints hold at $t=M-w$. On this line $q=w^2+w-(t+w)^2$, so the smallest value is
$q(x_{\rm out})=w^2+w-M^2$, taken at $t=M-w$.

**Step 5. Extrema.** At $(1,1)$ all $g_i$ vanish, so this point is in $F$, and $q(1,1)=-(1+w)m^2$. By $|y|\le mr$ no point of $F$ has a smaller value.
In the whole plane
$$
q=w^2+w-(t+w)^2-(1+w)(m^2-1)s^2\ \le\ w^2+w=q(-w,0),
$$
and $(-w,0)\in F$ because $|w|\le1$. So the quality is
$$
\frac{(w^2+w)-(w^2+w-M^2)}{(w^2+w)+(1+w)m^2}=\frac{M^2}{(1+w)(m^2+w)}=\varphi_m(w)=\varphi_m^* .\qquad\square
$$

**Remark (dimension; written only).** For $2\le m\le15$ the value is the same in every fixed dimension $n\ge2$: add coordinates $z$, subtract $\frac{m+1}{2m}|z|^2$ from $g_1$ and leave $q$ unchanged.
The same change to the instance of Section 6 shows that the limit in Theorem 3 also holds in every fixed dimension $n\ge2$.
For $n=1$ the method is exact: if $\hat x\ne\bar x$, the line search covers all of $F$, and if $\hat x=\bar x$, then $\bar x$ is a minimiser of $q$ inside the ellipsoid, hence on the whole line.

**Why 15.** At the minimiser of $\varphi_m$ the condition of Step 1 fails numerically for $m=16$ and $m=17$. So this instance is no longer available there.

## 6. Proof of Theorem 3 (written only)

*Lower bound.* $m^2\varphi_m(w)$ converges to $h(w)=\frac{1+\sqrt{1+4w^2}+w^2}{1+w}$, uniformly on $[0,1]$. For $w\ge1$ we have $h(w)\ge\frac{(1+w)^2}{1+w}\ge2$, while
$h(0.32)<1.74$, so $\kappa$ is the minimum over $[0,1]$. Theorem 1 gives $\liminf m^2\alpha(m)\ge\kappa$.

*Upper bound.* Let $m\ge16$ and $0<w\le1$. Put $\xi_1=-\frac{m+1}{m^2}$. The equation
$$
\xi_1^2+\frac{4w^2}{Y^2}+\frac1{m-2}\Big(\frac{2w}Y+\xi_1\Big)^2+\frac2Y=\frac{m+1}m
$$
has exactly one solution $Y>0$, because the left side increases with $1/Y$, from a value below $1$ to infinity. (Only the cross term in the square could decrease, and since $|\xi_1|<0.07$ the term $\frac2Y$ outweighs it.) Put $\xi_2=\frac{2w}Y$ and $\xi_3=\dots=\xi_m=-\frac{\xi_1+\xi_2}{m-2}$.
Take
$$
g_1=1-\xi_1t+(m-1+\xi_1)s-ms^2,\qquad g_2=1-\xi_2t-(1-\xi_2)s-\tfrac1Y(t-s)^2,
$$
$$
g_i=1-\xi_it-(1-\xi_i)s\quad(i\ge3),
$$
and the same $q$ as in Section 5. The gradients at $0$ add up to zero. Using $\sum\xi_i=0$ and $m\xi_1=-\frac{m+1}m$ one finds again
$|y|^2=\frac{m+1}m(t^2+(m^2-1)s^2)$. The matrices of $g_1$ and $g_2$ are positive semidefinite, so $0$ is the analytic centre and $F$ is bounded, as in Section 5. All $g_i$ vanish at $(1,1)$. Now let $M^2=Y+w^2$. On the line $s=0$,
$$
g_2=1-\frac{2w}Yt-\frac{t^2}Y=\frac{M^2-(t+w)^2}Y ,
$$
so $g_2$ cuts the line at $M-w$ and $-(M+w)$. At $Y=4$ the left side of the equation is below $0.8$, so the solution satisfies $Y<4$. Hence $M+w<3.3$. Also $|\xi_1|<0.07$, and
$|\xi_2|\le1.04$ because $\xi_2^2\le\frac{m+1}m$, so $|\xi_i|<0.08$ for $i\ge3$. So the other constraints do not cut this segment. Steps 3 to 5 of Section 5 apply without change and give
$$
\alpha(m)\le\frac{Y+w^2}{(1+w)(m^2+w)} .
$$
As $m\to\infty$ the equation tends to $\frac{4w^2}{Y^2}+\frac2Y=1$, so $Y\to1+\sqrt{1+4w^2}$. Choosing $w$ as the minimiser of $h$ gives $\limsup m^2\alpha(m)\le\kappa$. $\square$

*Numerical remark.* A second upper bound for $m\ge16$ is $\varphi_m(w)$ for any $w$ that satisfies the condition in Step 1 of Section 5. In a floating-point computation for
$16\le m\le60$, the better of the two upper bounds exceeds $\varphi_m^*$ by less than $0.13$ percent.

## 7. What Lean checks

The Lean 4 proof covers Theorem 1 for every $m\ge2$, Theorem 2, and for $m=2$ the statement that $0.30099$ is a valid guarantee and $0.301$ is not. The statement quantifies over all dimensions, all
systems with symmetric positive semidefinite matrices, all symmetric $A$, and all choices of minimisers. The audit file states it with matrices, and defines the norm $y^THy$ as the second derivative of
$L$ along a line.

Written only: Theorem 3, the second sentence of Theorem 2 as a separate statement (Lean builds the instance inside the proof that no larger value is valid), the second proof of the line lemma, the numbers $W$ in Section 5, the remark on dimensions, the uniqueness of $\hat x$ in Section 5, the worked example, all decimals other than the two for $m=2$, and the comparison with [2]. The program
`tests/check.py` checks the example and the numbers $W$ in exact arithmetic and computes the decimals.

## 8. Prior work and credit

- Minimising $q$ over an ellipsoid at the analytic centre goes back to Fu, Luo and Ye [3], who used the ellipsoid of radius $1$. The outer ellipsoid is from an earlier comment of Zhang and Xia [4], which corrects
  Theorem 3 of [3]. The larger inner ellipsoid, the line search, the bounds $1/m^2$ and $3/10$, and the question are due to Zhang and Xia [1]. Our proof of Theorem 1 follows the plan of their
  Appendix A, which treats $m=2$: multiplier, inequality for the segment, balancing the two ends. What we add is the line lemma and the exact optimisation over $w$ for $m\ge3$. For $m=2$ the inequality for the segment is in [1] and the exact optimisation is in [2].
- **Two constraints.** Wang [2] keeps the ratio variable in the same plan and obtains the sharp constant for $m=2$. That preprint also gives a planar instance which
  attains it. It is our instance for $m=2$ in other coordinates. It goes further than we do for $m=2$ in two respects. It writes the constant as a rational expression in a root of an explicit polynomial of degree five. It also shows that the constant is still the infimum, but not attained, when both matrices are positive definite.
  It does not treat $m\ge3$ and has no formal proof.
- *A remark on a formula.* For a segment whose ends lie on two different constraints, Appendix A of [1] and Lemma 2 of [2] use the term $-2(p-b)\xi$. The formulas given
  there for the two constraints lead to $-2(p+b)\xi$ instead. The inequality they derive is nevertheless true, but it needs the additional fact that the second curvature is nonnegative. Step 2 of Section 4 is a complete proof.
- We found no earlier proof for $m\ge3$. Novelty is not established.

An expert may find much of this routine once the line lemma is stated. The less obvious point is that all estimates can be sharp at the same time for $m\le15$, and that the instance which shows this is lost at $m=16$.

## 9. Limits

- The exact value of $\alpha(m)$ for $m\ge16$ is open.
- The instances in Sections 5 and 6 use constraints with $Q_i=0$, that is half-planes. The source allows them. We did not study the case where all $Q_i$ are positive definite for $m\ge3$.
- $\varphi_m^*$ is the minimum of an explicit function of one variable, not a closed formula.
- The guarantee assumes the exact centre and exact minimisation in steps 2 and 3.

## References

1. T. Zhang, Y. Xia, *Sharp Dikin ellipsoid bounds at the analytic center of convex quadratic inequalities*, [arXiv:2612.34341v1](https://arxiv.org/abs/2612.34341v1), 21 December 2026.
2. Z. Wang, *A sharp range guarantee for Dikin ellipsoid minimization with bidirectional line search*, preprint, 23 December 2026, [doi:10.5281/zenodo.25561079](https://doi.org/10.5281/zenodo.25561079), source at [github.com/Wangzhonghan311/dikin-line-search](https://github.com/Wangzhonghan311/dikin-line-search).
3. M. Fu, Z.-Q. Luo, Y. Ye, *Approximation algorithms for quadratic programming*, Journal of Combinatorial Optimization 2 (1998), 29–50.
4. T. Zhang, Y. Xia, *Comment on "Approximation algorithms for quadratic programming"*, Journal of Combinatorial Optimization 44 (2022), 1099–1103, [arXiv:2110.10449](https://arxiv.org/abs/2110.10449).
