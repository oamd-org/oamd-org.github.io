# The earth mover's correlation of a bivariate normal pair

*A conjecture of Móri and Székely on moving mass, and the exact value where it fails*

**Summary.** Móri and Székely defined a measure of dependence for two random quantities: the least cost of moving their joint distribution to the distribution that they would have if they were independent. In 2020 they conjectured a formula for this number when the pair is jointly normal. The formula is not always true. Our main result is the exact value, in closed form and for the Manhattan distance, in all cases where the formula fails. It has a written proof only. For the Manhattan distance and a correlation other than $0$, the formula is true exactly when the two standard deviations differ enough for the given correlation. For equal variances it is false for every correlation except $0$ and $\pm1$. This range also follows in a few lines from a classical duality theorem (Section 9), but we did not find it in the literature. We give an elementary proof: a cheaper plan that moves a small part of the mass around a cycle. Lean, a program that checks proofs, confirms the exact range after a routine change of units and order.

## 1. The question

**Dependence as moving cost.** Imagine the joint distribution of two random numbers $X$ and $Y$ as a pile of sand on the plane. If $X$ and $Y$ were independent, with the same separate distributions, the pile would have another shape. How much work is it to change the first pile into the second? Moving one unit of sand from $(x,y)$ to $(x',y')$ costs $|x-x'|+|y-y'|$. If $X$ and $Y$ are independent, nothing has to be moved. The more they depend on each other, the more work is needed.

**The definition.** T. F. Móri and G. J. Székely [1] made this into a number. For real random variables with finite means let
$$
\mathrm{eCov}(X,Y)=\inf\ \mathbb E\big(|X-X'|+|Y-Y'|\big).
$$
The infimum is over all ways to define, together with $(X,Y)$, a pair $(X',Y')$ of independent variables such that $X'$ has the distribution of $X$ and $Y'$ has the distribution of $Y$. Such a joint construction is called a plan or a coupling. The earth mover's variance is $\mathrm{eVar}(X)=\mathrm{eCov}(X,X)$. By Theorem 3.2 of [1] it equals $\mathbb E|X-X''|$, where $X''$ is an independent copy of $X$. The **earth mover's correlation** is
$$
\mathrm{eCor}(X,Y)=\frac{\mathrm{eCov}(X,Y)}{\min\big(\mathrm{eVar}(X),\mathrm{eVar}(Y)\big)} .
$$
For variables that are not constant it lies between $0$ and $1$, and it is $0$ exactly when they are independent [1].

**The conjecture.** The bivariate normal distribution is the basic model of two dependent quantities. For it, Theorem 3.5 of [1] proves that eCor is at most $\sqrt{1-\sqrt{1-\varrho^2}}$, where $\varrho$ is the usual correlation. Directly after it (page 260 of the journal version) the authors write:

> **Conjecture 1.** Let $(X,Y)$ be bivariate normal with correlation $\varrho(X,Y)=\varrho$. Then $\mathrm{eCor}(X,Y)=\left[1-\sqrt{1-\varrho^2}\right]^{1/2}$.

Their Conjecture 2 says that in the infimum, "under general conditions", one can suppose $X=X'$ or $Y=Y'$. In the picture, every grain moves vertically only, or every grain moves horizontally only. Theorem 3.7 of [1] shows that Conjecture 2 implies Conjecture 1. The conclusion of [1] calls both conjectures "challenges for further research aiming easier computations of eCor". Conjecture 1 is repeated in a survey of 2021 [2]. A survey by Catalano and Lavenant of 2026 [3, Section 5.2] says that even for a Gaussian vector $(X,Y)$ on the plane "there is no known analytical expression for the index".

**The distance between pairs.** The definition in [1] allows more general distances $d$ between pairs. It names the sum $|x-x'|+|y-y'|$, the Manhattan distance, as the example, and it uses this distance to derive its lower bound (Remark 3.2). Conjecture 1 does not name a distance. We use the Manhattan distance. Section 7 shows that the disproof covers every distance that [1] allows.

## 2. The results

Let $(X,Y)$ be bivariate normal with standard deviations $\sigma_X,\sigma_Y>0$ and correlation $\varrho$, and put
$$
\varrho^*=\frac{2\sigma_X\sigma_Y}{\sigma_X^2+\sigma_Y^2}.
$$
This number is at most $1$, and it is $1$ exactly when the standard deviations are equal.

**Theorem 1 (when the conjecture is true).** Let $|\varrho|<1$. Then $\mathrm{eCor}(X,Y)=\sqrt{1-\sqrt{1-\varrho^2}}$ if and only if $\varrho=0$ or $|\varrho|\ge\varrho^*$. If $0<|\varrho|<\varrho^*$, then eCor is strictly smaller.

In particular, for equal variances Conjecture 1 is false for every $\varrho$ with $0<|\varrho|<1$. For $\varrho=\pm1$ the formula gives $1$, which is correct by Theorem 3.8 of [1]. For the Manhattan distance it also follows from Section 4: for $\varrho=1$ we have $s=0$, the vertical plan costs $\sqrt2\,m$, and (2) with $q=1$ gives the same number as a lower bound. The case $\varrho=-1$ is its mirror image.

**Theorem 2 (the true value below the threshold).** If $|\varrho|\le\varrho^*$ and $|\varrho|<1$, then
$$
\mathrm{eCor}(X,Y)=\frac{\sqrt{\sigma_X^2+\sigma_Y^2}-\sqrt{\sigma_X^2+\sigma_Y^2-2|\varrho|\sigma_X\sigma_Y}}{\sqrt2\,\min(\sigma_X,\sigma_Y)} .
$$
For equal variances this is $\mathrm{eCor}(X,Y)=1-\sqrt{1-|\varrho|}$.

For example, let the variances be equal and $\varrho=\frac12$. The conjectured value is $\sqrt{1-\sqrt{3/4}}\approx0.3660$, and the true value is $1-\sqrt{1/2}\approx0.2929$. For small $\varrho$ and equal variances the conjectured value is close to $|\varrho|/\sqrt2$, and the true value is close to $|\varrho|/2$.

Lean checks Theorem 1 in the normalised case of Section 4: $\sigma_Y=1\le\sigma_X=r$, means $0$, $\varrho\ne0$. The reduction to this case and the case $\varrho=0$ are written steps (Section 8). In Theorem 2, in the same case, Lean checks that eCor is at least the value on the right. That it is not larger is proved in Section 6 and not in Lean.

## 3. A worked example: four grains of sand

Take equal variances and $\varrho=\frac{12}{13}$, so that $\sqrt{1-\varrho^2}=\frac5{13}$. Let $x$ and $z$ be independent standard normal variables. Then $(x,\ \frac{12}{13}x+\frac5{13}z)$ is a normal pair with correlation $\frac{12}{13}$, and $(x,z)$ is an independent pair. The plan behind the conjecture keeps $x$ and moves the second coordinate from $\frac{12}{13}x+\frac5{13}z$ to $z$. All movement is vertical.

Look at four grains, given by $(x,z)=(0,507)$, $(0,195)$, $(388,75)$ and $(388,387)$. The large numbers only avoid fractions. All coordinates can be divided by the same large number. The plan moves

| from | to | cost |
|---|---|---|
| $(0,195)$ | $(0,507)$ | $312$ |
| $(0,75)$ | $(0,195)$ | $120$ |
| $(388,387)$ | $(388,75)$ | $312$ |
| $(388,507)$ | $(388,387)$ | $120$ |

The total is $864$. Now compare the lists of starting points and end points. The point $(0,195)$ is in both lists, and so is $(388,387)$. So two grains can stay where they are. The other two move horizontally: from $(0,75)$ to $(388,75)$ and from $(388,507)$ to $(0,507)$. The new total is $388+388=776$. The same end positions are filled at a lower cost.

The normal density is positive everywhere. So there is a small amount of mass near each of these points, and the plan can be improved by the same exchange. That is the whole idea of the disproof. For smaller correlations the cycle needs more points.

## 4. Preparation and lower bound

**Normalisation.** Adding constants to $X$ and $Y$ changes nothing. Replacing $Y$ by $-Y$ changes the sign of $\varrho$ and leaves eCor unchanged, and so does exchanging $X$ and $Y$. Multiplying both variables by the same positive constant multiplies eCov and both variances eVar by it. So we may assume $\varrho\ge0$, means $0$, $\sigma_Y=1$ and $\sigma_X=r\ge1$. Then $\varrho^*=2r/(1+r^2)$. For $\varrho=0$ both theorems hold with value $0$. Let $0<\varrho<1$, and put
$$
s=\sqrt{1-\varrho^2},\qquad k=\frac{1+s}{\varrho}=\frac{\varrho}{1-s}>1 .
$$
Then $k+\frac1k=\frac2\varrho$. Since $t\mapsto t+\frac1t$ increases for $t\ge1$,
$$
r\ge k\iff r+\tfrac1r\ge\tfrac2\varrho\iff\varrho\ge\varrho^* . \qquad (1)
$$

Let $x,z$ be independent standard normal variables. We may take
$$
(X,Y)=(rx,\ \varrho x+sz),\qquad (X',Y')=(rx,\ z)\ \text{ in distribution}.
$$
Write $m=\mathbb E|x|=\sqrt{2/\pi}$. If $a,b$ are constants, then $ax+bz$ is normal with variance $a^2+b^2$, so $\mathbb E|ax+bz|=m\sqrt{a^2+b^2}$. Hence $\mathrm{eVar}(Y)=\sqrt2\,m$ and $\mathrm{eVar}(X)=\sqrt2\,m\,r$, and the smaller of the two is $\sqrt2\,m$.

**The vertical plan.** Use the same $x$ and $z$ for both pairs. The cost is $\mathbb E|\varrho x-(1-s)z|=m\sqrt{\varrho^2+(1-s)^2}=m\sqrt{2(1-s)}$. Division by $\sqrt2\,m$ gives $\mathrm{eCor}\le\sqrt{1-s}$. This is the proof of Theorem 3.5 in [1].

**Lemma 1 (lower bound).** For every $q$ with $0\le q\le r$,
$$
\mathrm{eCov}(X,Y)\ \ge\ m\left(\sqrt{1+q^2}-\sqrt{1+q^2-2q\varrho}\right). \qquad (2)
$$

*Proof.* Put $f(u,v)=-|v-\frac qr u|$. As $\frac qr\le1$, the triangle inequality gives $f(u,v)-f(u',v')\le|u-u'|+|v-v'|$ for all points. So for every plan
$$
\mathbb E\big(|X-X'|+|Y-Y'|\big)\ \ge\ \mathbb E f(X,Y)-\mathbb E f(X',Y')=\mathbb E|z-qx|-\mathbb E|(\varrho-q)x+sz| ,
$$
and $(\varrho-q)^2+s^2=1+q^2-2q\varrho$. $\square$

## 5. Proof of Theorem 1

**The conjecture is true for $\varrho\ge\varrho^*$.** By (1), $k\le r$, so we may put $q=k$ in (2). Since $\varrho k=1+s$ and $1+k^2=\frac{2k}\varrho=\frac2{1-s}$, we get $1+k^2-2k\varrho=\frac2{1-s}-2(1+s)=\frac{2s^2}{1-s}$. The right side of (2) is
$$
m\,(1-s)\sqrt{\frac{2}{1-s}}=m\sqrt{2(1-s)} .
$$
This is the cost of the vertical plan. So the vertical plan is optimal and $\mathrm{eCor}=\sqrt{1-s}$.

**The conjecture is false for $0<\varrho<\varrho^*$.** Now $r<k$. We show that the vertical plan is not optimal. For $p=(x,z)$ let $V(p)=(rx,\varrho x+sz)$ be the starting point and $U(p)=(rx,z)$ the end point in the vertical plan.

*Step 1: a cycle of points.* On the line $\{(x,z):z=kx\}$ nothing moves, because $\varrho x+skx=kx$. More generally, a point with $z=kx+w$ has the starting point $(rx,kx+sw)$ and the end point $(rx,kx+w)$. Since $0<s<1$ and $k>r$, there is an $n\ge1$ with
$$
s^n<\frac{k-r}{k+r},\qquad\text{that is,}\qquad k\,\frac{1-s^n}{1+s^n}>r .
$$
Put $H=k/(1+s^n)$. We use the $2n$ points
$$
a_i=(0,\ s^iH),\qquad b_i=(1,\ k-s^iH)\qquad(i=0,\dots,n-1).
$$
Their starting points are $V(a_i)=(0,s^{i+1}H)$ and $V(b_i)=(r,k-s^{i+1}H)$. So $V(a_i)=U(a_{i+1})$ and $V(b_i)=U(b_{i+1})$ for $i<n-1$. The vertical plan sends each $V(p)$ to $U(p)$, with total cost
$$
2\sum_{i=0}^{n-1}(s^i-s^{i+1})H=2H(1-s^n)=2k\,\frac{1-s^n}{1+s^n}>2r .
$$
Arrange the points in the cyclic order $a_0,\dots,a_{n-1},b_0,\dots,b_{n-1}$, and send $V(p)$ to $U(p^+)$ instead, where $p^+$ is the next point. All these moves cost nothing, with two exceptions. The first is from $V(a_{n-1})=(0,s^nH)$ to $U(b_0)=(r,k-H)=(r,s^nH)$. The second is from $V(b_{n-1})=(r,k-s^nH)=(r,H)$ to $U(a_0)=(0,H)$. Each costs $r$. So the new total is $2r$, which is smaller. In the example of Section 3, $n=2$.

*Step 2: from points to mass.* Call the $2n$ points $p_1,\dots,p_{2n}$ in cyclic order. For a small vector $v$ let
$$
D(v)=\sum_{j}\Big(c\big(V(p_j+v),U(p_{j+1}+v)\big)-c\big(V(p_j+v),U(p_j+v)\big)\Big),
$$
where $c$ is the Manhattan distance. This function is continuous, and $D(0)<0$ by Step 1. Choose a ball $B$ around $0$ such that $D(v)\le\frac12D(0)$ on $B$. The law $\mu$ of $(x,z)$ has a density with a positive lower bound on every bounded set. So there is an $\varepsilon>0$ such that, for the measure $\lambda=\varepsilon\cdot(\text{area on }B)$, the sum of the $2n$ translates of $\lambda$ by $p_1,\dots,p_{2n}$ is at most $\mu$.

Change the vertical plan as follows. For $v\in B$, the mass $\lambda(dv)$ that starts at $V(p_j+v)$ now goes to $U(p_{j+1}+v)$ and no longer to $U(p_j+v)$. The rest stays as it was. For each $v$ the starting points and the end points are the same as before, only matched differently. So this is again a plan between the same two distributions. Its cost is the cost of the vertical plan plus $\int_BD\,d\lambda<0$. Hence $\mathrm{eCov}(X,Y)<m\sqrt{2(1-s)}$ and $\mathrm{eCor}(X,Y)<\sqrt{1-s}$. $\square$

## 6. Proof of Theorem 2

Let $0<\varrho\le\varrho^*$, so $r\le k$ by (1). With $q=r$, (2) gives eCor $\ge$ the value in Theorem 2, after division by $\sqrt2\,m$. We have to find a plan that attains this bound.

It is convenient to write points as $(x,y)$ with $X=rx$ and $Y=y$, so that both coordinates are standard normal. Let $g_t$ be the density of a normal pair with standard normal coordinates and correlation $t$. We must move the mass $g_\varrho$ to $g_0$, and the cost from $(x,y)$ to $(x',y')$ is $r|x-x'|+|y-y'|$. For this section only, let $r$ be any number with $\frac1k\le r\le k$. We put $D=g_\varrho-g_0$ and $D(A)=\int_AD$.

**Step 1: an order.** Write $(x,y)\preceq(x',y')$ if one of the following holds:

- both points satisfy $y\ge rx$, and $x\ge x'$, $y\le y'$,
- both points satisfy $y\le rx$, and $x\le x'$, $y\ge y'$.

So $(x,y)$ is on the same side of the line $y=rx$ as $(x',y')$, and both coordinates have been moved towards the line. This is a partial order on the plane, and it is a closed set of pairs. If $(x,y)\preceq(x',y')$, then
$$
r|x-x'|+|y-y'|=|y'-rx'|-|y-rx| .
$$
So a plan in which almost surely $(x,y)\preceq(x',y')$ has the cost $\mathbb E|y'-rx'|-\mathbb E|y-rx|$. This is the right side of (2) for $q=r$, and such a plan is optimal.

Call a Borel set $A$ a lower set if it contains with each point all points below it in the order. By Strassen's theorem for closed partial orders, in the form of Kamae, Krengel and O'Brien [4], such a plan exists if
$$
D(A)\ge0\quad\text{for every lower set } A. \qquad (3)
$$
The line $y=rx$ has measure $0$, so we may treat the two sides separately. The reflection $(x,y)\mapsto(y,x)$ exchanges the sides, keeps $D$ and changes $r$ to $\frac1r$, which is again in $[\frac1k,k]$. So let $A$ lie in $\{y\ge rx\}$.

For $a\in[-\infty,\infty)$ and $h\in(-\infty,\infty]$ put
$$
T(a,h)=\{(x,y):x\ge a,\ y\le h,\ y\ge rx\} .
$$
For finite $a,h$ with $h\ge ra$ this is the triangle of all points below $(a,h)$ in the order. The lower set $A$ is the union of the triangles $T(z)$ with $z\in A$. A countable dense subset of points $z\in A$ gives $A$ up to a part of its boundary. The boundary consists of a nondecreasing curve and a part of the line, so it has measure $0$. Hence it is enough to prove $D(A)\ge0$ for finite unions of sets $T(a_i,h_i)$.

**Step 2: two facts.** Let $p$ and $\Phi$ be the density and the distribution function of the standard normal law.

(F1) *If $xy>0$ and $\frac1k\le\frac yx\le k$, then $D(x,y)>0$.* Taking logarithms, $D(x,y)>0$ is equivalent to $x^2+y^2-\frac2\varrho xy<\frac{2s^2}{\varrho^2}\ln\frac1s$. The right side is positive. By $k+\frac1k=\frac2\varrho$, the left side is $(y-kx)(y-\frac xk)$, which is at most $0$ here. We call this set of points the cone.

(F2) *Let $F(x,y)=\int_{-\infty}^yD(x,u)\,du$. Then $F(x,y)\ge0$ if and only if $y\ge kx$, and $F(x,y)\le0$ if and only if $y\le kx$.* Indeed $F(x,y)=p(x)\left[\Phi\left(\frac{y-\varrho x}s\right)-\Phi(y)\right]$, and $\frac{y-\varrho x}s\ge y$ means $(1-s)y\ge\varrho x$. Also $F(x,\infty)=0$. By symmetry the same holds for $G(x,y)=\int_{-\infty}^xD(u,y)\,du$ with $x$ and $y$ exchanged: $G(x,y)\ge0$ if and only if $x\ge ky$, and $G(x,y)\le0$ if and only if $x\le ky$.

**Step 3: one triangle.** *We have $D(T(a,h))\ge0$.* By continuity let $a$ and $h$ be finite, and let $h>ra$.

*Case $a\ge0$.* We integrate over vertical slices. For $x\in[a,\frac hr]$ the slice is $\int_{rx}^hD(x,y)\,dy$. If $h\le kx$, the slice lies in the cone (for $x>0$), and it is $\ge0$ by (F1). If $h>kx$, it is $F(x,h)-F(x,rx)\ge0$ by (F2), because $rx\le kx$.

*Case $h\le0$.* We integrate over horizontal slices. For $y\le h$ the slice is $\int_a^{y/r}D(x,y)\,dx$, if $\frac yr\ge a$. If $a\ge ky$, it lies in the cone (for $y<0$). If $a<ky$, it is $G(\frac yr,y)-G(a,y)\ge0$ by (F2), because $\frac yr\ge ky$ for $y\le0$.

*Case $a=-b<0<h$.* Fix $b$ and $h$ and let $W(r)=D(T(-b,h))$ as a function of $r\in[\frac1k,k]$. When the line turns, the triangle changes along the line only:
$$
W'(r)=-\int_{-b}^{h/r}xD(x,rx)\,dx=\int_0^bxD(x,rx)\,dx-\int_0^{h/r}xD(x,rx)\,dx ,
$$
because $D(-x,-y)=D(x,y)$. By (F1) the integrands are positive for $x>0$. So $W'\le0$ for $r\le\frac hb$ and $W'\ge0$ for $r\ge\frac hb$, and $W(r)\ge W(r_0)$, where $r_0$ is the point of $[\frac1k,k]$ nearest to $\frac hb$.

- If $r_0=\frac hb$, the line is the diagonal of the rectangle $[-b,b]\times[-h,h]$. The triangle and its reflection at the origin form this rectangle, so $W(r_0)$ is half of $D([-b,b]\times[-h,h])$. This is $\ge0$ by Šidák's inequality. For completeness: by Plackett's identity the derivative of $\int_{[-b,b]\times[-h,h]}g_t$ with respect to $t$ is $2\left(g_t(b,h)-g_t(b,-h)\right)$, which is $\ge0$ for $t\ge0$.
- If $r_0=k<\frac hb$, the vertical slices are $F(x,h)-F(x,kx)=F(x,h)$ for $-b\le x\le\frac hk$, and $h\ge kx$. They are $\ge0$ by (F2).
- If $r_0=\frac1k>\frac hb$, the horizontal slices are $G(ky,y)-G(-b,y)=-G(-b,y)$ for $-\frac bk\le y\le h$, and $-b\le ky$. They are $\ge0$ by (F2).

**Step 4: finite unions.** Fix $n$. The number $D(T(z_1)\cup\dots\cup T(z_n))$ is a continuous function of $z_1,\dots,z_n$, where each $z_i=(a_i,h_i)$ is in the compact set of all $(a,h)\in[-\infty,\infty]^2$ with $h\ge ra$. (The set $T(a,h)$ is empty for $a=\infty$ or $h=-\infty$.) So the minimum is attained. Suppose it is negative, and call it $M$. Among all unions of at most $n$ sets with $D=M$ take one with the smallest number $N$ of sets. By Step 3, $N\ge2$. No set contains another one, and none has measure $0$. So we can order them with $a_1<a_2<\dots$ and $h_1<h_2<\dots$. In particular $a_2$ and $h_1$ are finite.

If $h_1\le ra_2$, then $T(z_1)$ meets the other sets in a set of measure $0$. As $D(T(z_1))\ge0$, the union of the others has $D\le M$ with fewer sets, a contradiction. So $h_1>ra_2$. All the strict inequalities stay true when we change $a_2$ or $h_1$ a little.

*Case $h_1\ge0$.* We vary $a=a_2$. The derivative of $D(A)$ is $-E(a)$ with
$$
E(a)=\int_{h_1}^{h_2}D(a,y)\,dy=p(a)\,e(a),
$$
$$
e(a)=\Phi\left(\tfrac{h_2-\varrho a}s\right)-\Phi\left(\tfrac{h_1-\varrho a}s\right)-\Phi(h_2)+\Phi(h_1).
$$
At the minimum $e(a)=0$ and $e'(a)\le0$. Since $e'(a)=\frac\varrho s\left[p\left(\frac{h_1-\varrho a}s\right)-p\left(\frac{h_2-\varrho a}s\right)\right]$, this gives $|h_2-\varrho a|\le|h_1-\varrho a|$. So $h_2$ is finite and $h_1+h_2\le2\varrho a$. As $h_2>h_1\ge0$, we have $a>0$. Then $h_1>ra\ge\frac ak$, and $h_2<(2\varrho-\frac1k)a\le ka$, because $k+\frac1k=\frac2\varrho\ge2\varrho$. So the segment from $(a,h_1)$ to $(a,h_2)$ lies in the cone, and $E(a)>0$ by (F1). This contradicts $e(a)=0$.

*Case $h_1<0$.* We vary $h=h_1$. The derivative of $D(A)$ is $\int_{a_1}^{a_2}D(x,h)\,dx=p(h)\,e(h)$ with
$$
e(h)=\Phi\left(\tfrac{a_2-\varrho h}s\right)-\Phi\left(\tfrac{a_1-\varrho h}s\right)-\Phi(a_2)+\Phi(a_1).
$$
At the minimum $e(h)=0$ and $e'(h)\ge0$, so $|a_1-\varrho h|\le|a_2-\varrho h|$. So $a_1$ is finite and $a_1+a_2\ge2\varrho h$. Here $a_2<\frac{h}r\le\frac hk<0$, hence $a_1\ge2\varrho h-a_2>(2\varrho-\frac1k)h\ge kh$. The segment from $(a_1,h)$ to $(a_2,h)$ lies in the cone, and the derivative is positive. This is again a contradiction.

So the minimum is not negative. This proves (3), and with it Theorem 2. $\square$

## 7. Remarks

**Other distances.** The source [1] allows every metric $d$ between pairs that satisfies $d((x,u),(x,v))=|u-v|$, $d((x,u),(y,u))=|x-y|$ and $d((x,x),(u,v))\ge|u-v|$. By the triangle inequality, with $(x',y)$ as an intermediate point, every such $d$ is at most the Manhattan distance. So eCov for $d$ is at most eCov for the Manhattan distance, and by Theorem 3.2 of [1] the denominator is the same. Hence Conjecture 1 is false for every allowed distance whenever $0<|\varrho|<\varrho^*$. The range where it is true, and the value in Theorem 2, are proved here for the Manhattan distance only.

**Conjecture 2.** A normal pair with $0<|\varrho|<\varrho^*$ does not satisfy it: otherwise the proof of Theorem 3.7 in [1] would give the formula of Conjecture 1. So the normal law with equal variances is not among the "general conditions" in question.

**Change of one unit.** Theorem 1 shows that $\mathrm{eCor}(X,cY)$ can depend on the constant $c>0$. For a normal pair with $0<|\varrho|<1$ it is smaller than $\sqrt{1-\sqrt{1-\varrho^2}}$ when $c\sigma_Y=\sigma_X$, and equal to it when $c$ is very large. The conclusion of [1] conjectures that, under general conditions such as Banach space values, eCor does not change when a similarity is applied to each variable separately (axiom (b) there). With the Manhattan distance this already fails for real normal variables.

**The lower bound in the source.** For equal variances the source derives $\left|1-\sqrt{1-\varrho}\right|\le\mathrm{eCor}(X,Y)$. By Theorem 2 this bound is the exact value for $\varrho\ge0$. The survey [2, p. 16 of the accepted text] says that Conjecture 2 would give equality in this bound for normal pairs. In [1] Conjecture 2 gives equality in the upper bound (Theorem 3.7), and the survey itself conjectures that on the page before. So we take the sentence for a slip.

## 8. What Lean checks

The Lean files define the standard normal law by its density, the normal pair, plans, eCov, eVar and eCor, and they prove:

- Theorem 1 for $\sigma_X=r\ge1$, $\sigma_Y=1$, means $0$ and $0<|\varrho|<1$: the formula of Conjecture 1 holds if and only if $2r\le|\varrho|(1+r^2)$, and otherwise eCor is strictly smaller. This includes the lower bound of Lemma 1, the cycle, and the change of the plan.
- The inequality "$\ge$" in Theorem 2, in the same normalisation.
- One step of the rest of Theorem 2: a plan that moves all mass towards the line $y=rx$ is optimal, and its cost is the difference of the two mean values (Section 6, Step 1).

In Lean the normal pair is the law of $(rx,\ \varrho x+\sqrt{1-\varrho^2}\,z)$ for independent standard normal $x,z$, a plan is a measure with the two given marginals, eCov is the infimum of the costs of all plans, and eVar is defined as $\mathbb E|X-X''|$. AI systems compared these definitions with the source. No human has.

The following is written only: that the law just described is the bivariate normal law with these standard deviations and this correlation, that $\mathrm{eCov}(X,X)=\mathbb E|X-X''|$ (Theorem 3.2 of [1]), the value $m=\sqrt{2/\pi}$ (which is not needed), the reduction of general means and standard deviations to the normalised case, the case $\varrho=0$, the case $\varrho=\pm1$, the inequality "$\le$" in Theorem 2 (that is, the use of Strassen's theorem, and Steps 2 to 4 of Section 6), the example of Section 3, the approximations in Section 2, all of Section 7, and the two arguments in Section 9 (the lower bound from the special case, and Theorem 1 from the duality theorem).

A small program checks the example with integers, compares the formulas numerically, and tests (3) on random finite unions. A second program solves a discrete version of the problem on a grid of $45\times45$ points. For $11$ choices of $(\varrho,r)$ the least cost on the grid agrees with the discrete form of the predicted plan or bound in all six decimals shown.

## 9. Prior work and credit

The definitions, the upper bound $\sqrt{1-\sqrt{1-\varrho^2}}$, the vertical plan and the lower bound for equal variances are due to Móri and Székely [1].

Nies, Staudt and Munk [5] study measures of dependence of this kind. They show that Conjecture 3 of [1] is false and that Conjecture 2 fails for suitable one-to-one functions. They write that they believe the equality in Conjecture 2 "only holds in somewhat special situations". They do not discuss Conjecture 1. The source itself shows with a sample of four points that Conjecture 2 needs conditions (Example 3.6). So the failure of Conjectures 2 and 3 in general was known. For the squared Euclidean distance the least cost between a normal pair and its independent version has an explicit formula [5, Example 3.3].

Puccetti and Rüschendorf [6] construct optimal plans between two bivariate normal distributions when the cost is the Euclidean distance. The preparation of this text did not open the paper. A literature check by another AI session read the authors' preprint and reported the following. Theorem 6.4 there covers general normal pairs, so in principle also a normal pair and its independent version. But the Euclidean distance is not one of the distances that [1] allows, because it violates $d((x,x),(u,v))\ge|u-v|$. The Manhattan distance and eCor do not occur in the preprint.

One special case is closer. For equal variances, Theorem 4.6 there gives an optimal plan from correlation $-\varrho$ to $+\varrho$ in which all mass moves parallel to the axes. The cost of this plan is therefore the same for the Manhattan distance, namely $\frac2{\sqrt\pi}\left(\sqrt{1+\varrho}-\sqrt{1-\varrho}\right)$ for variances $1$. It is optimal for that distance too, because the Manhattan distance is never smaller than the Euclidean one. By the triangle inequality and symmetry, $\mathrm{eCor}(X,Y)\ge\frac12\left(\sqrt{1+\varrho}-\sqrt{1-\varrho}\right)$ for $\varrho\ge0$. This is weaker than Lemma 1, and it does not decide Conjecture 1.

The tools are standard. An expert would recognise Lemma 1 as the easy half of Kantorovich duality, Step 2 of Section 5 as the usual proof that optimal plans are cyclically monotone, and Step 1 of Section 6 as an application of Strassen's theorem.

**Theorem 1 follows in a few lines from the duality theorem.** The first draft of this study used this argument for the disproof. The present text uses the cycle, which Lean checks. Later another AI session found the argument again, when it looked for general theorems that imply our results. By [5, (2.3)] and a compactness argument, a plan between two laws with finite means is optimal only if some function $u$ satisfies $|u(p)-u(q)|\le c(p,q)$ for all points, where $c$ is the Manhattan distance, and rises by the full cost along almost every move. For the Euclidean distance this criterion is Theorem 2.2 in the preprint of [6], where it is used to find optimal plans for normal pairs. The authors trace the form for general costs to a paper of Rüschendorf of 1991. (We know this from the literature check.) For the vertical plan the equality holds for every move, by continuity. The grain at $(rx,kx+sw)$ moves to $(rx,kx+w)$. Adding up over $w,sw,s^2w,\dots$ gives $u(rx,kx+w)=u(rx,kx)+|w|$. Compare $x=0$ and $x=1$ at the same height $y$, and put $K=u(r,k)-u(0,0)$. For $y>k$ the difference $u(r,y)-u(0,y)$ is $K-k$, and for $y<0$ it is $K+k$. Both are at most $r$ in absolute value, so $k\le r$. Conversely, for $k\le r$ the function $|y-\frac krX|$ shows that the vertical plan is optimal. So the disproof is a routine step for a specialist, and no cycle is needed. We did not find it in the literature.

**What we add** is above all the exact value below the threshold, which rests on the proof of (3). We also add the answer to Conjecture 1 with the exact range, and an elementary proof of it by a cycle, which Lean checks.

We found no earlier proof or disproof of Conjecture 1. Apart from the sentence of the survey [2] discussed in Section 7, we found no earlier statement of the value in Theorem 2. Novelty is not established.

## 10. Limits

- The exact value and the range where the conjecture is true are proved for the Manhattan distance only.
- The upper bound in Theorem 2 is not checked by Lean. It uses Strassen's theorem as a quoted result.
- We do not give an explicit optimal plan below the threshold. The proof shows only that it exists.
- The normal vectors here have two real coordinates. Vectors $X$, $Y$ of higher dimension are not treated.
- The value of eCor for samples from a normal law is not discussed.

## References

1. T. F. Móri and G. J. Székely. *The Earth Mover's Correlation.* Annales Universitatis Scientiarum Budapestinensis, Sectio Computatorica 50 (2020), 249–268. Preprint: [arXiv:2009.04313v1](https://arxiv.org/abs/2009.04313v1).
2. M. Arató, G. O. H. Katona, G. Michaletzky, T. F. Móri, J. Pintz, T. Rudas, G. J. Székely and G. Tusnády. *Rényi 100, Quantitative and qualitative (in)dependence.* Acta Mathematica Hungarica 165 (2021), 218–273, [doi:10.1007/s10474-021-01164-4](https://doi.org/10.1007/s10474-021-01164-4). We read the [accepted text](https://real.mtak.hu/132431/), Section 5.
3. M. Catalano and H. Lavenant. *Measures of Dependence based on Wasserstein distances.* [arXiv:2510.06034v2](https://arxiv.org/abs/2510.06034v2) (2026).
4. T. Kamae, U. Krengel and G. L. O'Brien. *Stochastic inequalities on partially ordered spaces.* Annals of Probability 5 (1977), 899–912, [doi:10.1214/aop/1176995659](https://doi.org/10.1214/aop/1176995659). Quoted from the general literature. We did not open it for this study.
5. T. G. Nies, T. Staudt and A. Munk. *Transport Dependency: Optimal Transport Based Dependency Measures.* Annals of Applied Probability 35 (2025), 2292–2362, [doi:10.1214/25-AAP2172](https://doi.org/10.1214/25-AAP2172). Quoted from the preprint [arXiv:2105.02073](https://arxiv.org/abs/2105.02073).
6. G. Puccetti and L. Rüschendorf. *General construction and classes of explicit $L^1$-optimal couplings.* Bernoulli 29 (2023), 839–874, [doi:10.3150/22-BEJ1481](https://doi.org/10.3150/22-BEJ1481). Known to us through the literature check described in Section 9.
