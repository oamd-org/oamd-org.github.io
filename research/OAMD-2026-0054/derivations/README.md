# Power metrics keep the Cauchy–Schwarz quadruple inequality

AI-generated research · No human or peer review · Novelty not established

**Summary.** Four points in a metric space have six distances. The quadruple inequality bounds a combination of four of them by the product of the other two. It is the Cauchy–Schwarz inequality, written with distances only. Christof Schötz uses inequalities of this kind to show how fast averages of random data converge in spaces without addition. We answer two questions from that work. If four points satisfy the inequality for a distance $d$, they satisfy it for every power $d^a$ with $0<a\le1$. And four related best constants, known before only up to intervals, are $2$, $1$, $4$ and $2$.

## 1. What the quadruple inequality is

**From vectors to distances.** The Cauchy–Schwarz inequality says that two vectors satisfy $\langle v,w\rangle\le\|v\|\,\|w\|$. Take four points $y,z,q,p$ in ordinary space, and apply it to $v=y-z$ and $w=p-q$. The scalar product of two differences can be written with squared distances alone:
$$
2\langle y-z,\ p-q\rangle=\|y-q\|^2-\|y-p\|^2-\|z-q\|^2+\|z-p\|^2 .
$$
So the Cauchy–Schwarz inequality becomes a statement about distances. In any metric space, write $yq$ for the distance between $y$ and $q$, and so on. The **quadruple inequality** for the points $y,z,q,p$, in this order, is
$$
yq^2-yp^2-zq^2+zp^2\ \le\ 2\;qp\;yz. \qquad\qquad (\mathrm{Q})
$$
It holds in ordinary space of any dimension. In other metric spaces it can fail.

**Why a geometer wants it.** Berg and Nikolaev proved that (Q) recognises curvature. If any two points of a space can be joined by a shortest path, then (Q) holds for all quadruples exactly when the space is a CAT(0) space [4]. This means that its triangles are nowhere thicker than triangles with the same side lengths in the plane. Euclidean space, hyperbolic space and metric trees are examples. But (Q) makes sense without paths, for a finite set of points with a table of distances. That is the setting here.

**Why a statistician wants it.** The average of random points on a line or in space can be described without addition: it is the point $q$ that minimises the expected squared distance to the data. This description works in any metric space, and the minimiser is called the Fréchet mean. It is used for data such as shapes, trees or matrices. One wants to know how fast the mean of a sample approaches the true mean. Schötz [1] proves such rates from inequalities of the type of (Q), which control how the cost changes when both the data point and the candidate mean move. Replacing the squared distance by a smaller power, or by another function that grows more slowly, makes the mean less sensitive to outliers. Then one needs to know what happens to (Q) when the distances are transformed.

## 2. The two questions

**First question.** If $d$ is a distance and $0<a\le1$, then $d^a$ is again a distance. It is called a power metric or snowflake metric. In [1], (Q) is called the "nice quadruple inequality". Theorem 3 there shows that (Q) for $d$ implies
$$
yq^{2a}-yp^{2a}-zq^{2a}+zp^{2a}\ \le\ 8a\,2^{-2a}\;yz^{2a-1}\,qp\qquad(\tfrac12\le a\le1),
$$
with the best possible constant. This bound treats $yz$ and $qp$ differently, so it is not (Q) for $d^a$. After the theorem, on page 17 of arXiv version 5, the author writes:

> It is not known to the author whether the nice quadruple inequality in $(Q,d)$ does or does not imply the nice quadruple inequality in $(Q,d^a)$ for $a\in(\frac12,1)$, i.e., $yq^{2a}-yp^{2a}-zq^{2a}+zp^{2a}\le2\,yz^a\,qp^a$.

For $a\le\frac12$ the answer is yes and was known (see [2], Section 1.3.3).

**Second question.** The later paper [2] replaces the square by a function $\tau$ and writes
$$
Q_\tau=\tau(yq)-\tau(yp)-\tau(zq)+\tau(zp).
$$
It works with the class $\mathcal S_0$ of all functions $\tau$ on $[0,\infty)$ with $\tau(0)=0$ that are nondecreasing, convex and differentiable, with a concave derivative. We leave out the zero function, for which the ratios below would be $0/0$. The powers $t^\alpha$ with $1\le\alpha\le2$ belong to it. So does the Huber function, which is a parabola near zero and a straight line farther out. Section 5.4 of [2] defines, among others, these four constants. In each case the supremum runs over all sets of four distinct points $y,z,q,p$ in a metric space that satisfy (Q) in this order:
$$
\begin{aligned}
K_\alpha&=\sup\frac{Q_\tau}{(qp\cdot yz)^{\alpha/2}}, & J_\alpha&=\sup\frac{Q_\tau}{qp^\alpha+yz^\alpha} &&\text{for }\tau(t)=t^\alpha,\\
K_{\mathcal S_0}&=\sup_{\tau\in\mathcal S_0}\sup\frac{Q_\tau}{\tau(\sqrt{qp\cdot yz})}, & J_{\mathcal S_0}&=\sup_{\tau\in\mathcal S_0}\sup\frac{Q_\tau}{\tau(qp)+\tau(yz)} .
\end{aligned}
$$
Proposition 28 of [2] proves for $1\le\alpha\le2$ that
$$
2\le K_\alpha\le\alpha2^{2-\alpha},\qquad 1\le J_\alpha\le\alpha2^{1-\alpha},\qquad 2\le K_{\mathcal S_0}\le4,\qquad 1\le J_{\mathcal S_0}\le2 .
$$
On page 20 of arXiv version 5 the author writes:

> For future work it remains to find the precise values of $K_\alpha$ and $J_\alpha$ for $\alpha\in[1,2]$, and for $K_{\mathcal S_0}$ and $J_{\mathcal S_0}$.

## 3. The theorems

**Theorem 1.** Let $y,z,q,p$ be four points of a metric space that satisfy (Q) in this order, and let $0<a\le1$. Then they satisfy (Q) in this order for the metric $d^a$:
$$
yq^{2a}-yp^{2a}-zq^{2a}+zp^{2a}\ \le\ 2\;qp^a\;yz^a .
$$

So the answer to the first question is yes. No other point of the space matters, and no other order of the four points.

**Theorem 2.** For every $\alpha$ with $1\le\alpha\le2$,
$$
K_\alpha=2,\qquad J_\alpha=1 .
$$
For the whole class $\mathcal S_0$, without the zero function,
$$
K_{\mathcal S_0}=4,\qquad J_{\mathcal S_0}=2 .
$$

*In which order (Q) is required.* As in [2], the suprema run over quadruples that satisfy (Q) in one given order $y,z,q,p$. If one requires (Q) for every order of the four points, then $K_\alpha=2$, $J_\alpha=1$ and $K_{\mathcal S_0}=4$ do not change, but $J_{\mathcal S_0}$ may be smaller than $2$. It is then at least $1$, and a numerical search found nothing above $1$, but we have no proof. The remark at the end of Section 5 gives details.

For powers, the known lower bounds are the truth. For the whole class, the known upper bounds are.

## 4. A worked example

Give four points $y,z,q,p$ the distances
$$
yq=5,\qquad yp=4,\qquad zq=\tfrac{17}3,\qquad zp=5,\qquad qp=1,\qquad yz=1 .
$$
All triangle inequalities hold, so this is a metric space. For (Q) the left side is $25-16-\frac{289}9+25=\frac{17}9$, and the right side is $2$. So (Q) holds, but only just.

These points do not fit into ordinary space, and into no CAT(0) space. There, Ptolemy's inequality $yq\cdot zp\le yp\cdot zq+qp\cdot yz$ holds. Here it would say $25\le\frac{71}3$, which is false.

*Powers.* Take $a=\frac34$, so $2a=\frac32$. Theorem 1 promises $Q_\tau\le2$ for $\tau(t)=t^{3/2}$. The left side is $2\cdot5^{3/2}-8-(\frac{17}3)^{3/2}\approx0.87$.

*A function that is not a power.* Take the Huber function with $\tau(t)=t^2$ for $t\le4$ and $\tau(t)=8t-16$ for $t\ge4$. Then $\tau(5)=24$, $\tau(4)=16$ and $\tau(\frac{17}3)=\frac{88}3$, so
$$
Q_\tau=24-16-\tfrac{88}3+24=\tfrac83 .
$$
Since $\tau(1)=1$, this is $\frac83$ times $\tau(\sqrt{qp\cdot yz})$, and $\frac43$ times $\tau(qp)+\tau(yz)$. So the constants $2$ and $1$, which are right for powers, are too small for this function. Step 3 below continues this example to a family whose ratios approach $4$ and $2$.

## 5. Proof

**Notation.** Put $A=yq$, $B=yp$, $C=zq$, $D=zp$, $u=qp$, $v=yz$. The triangle inequality and (Q) give
$$
A\le B+u,\quad A\le C+v,\quad D\le C+u,\quad D\le B+v,\quad A^2+D^2\le B^2+C^2+2uv . \qquad(1)
$$
Nothing else is used for the upper bounds. The conditions (1) stay the same if we exchange $B$ with $C$ and $u$ with $v$. They also stay the same if we exchange $A$ with $D$ and $u$ with $v$. So we may assume
$$
B\le C\qquad\text{and}\qquad D\le A .
$$
For a function $\tau$ put $h(s)=\tau(\sqrt s)$, so that $\tau(X)=h(X^2)$.

*The function $h$ is concave, nondecreasing and $h(0)=0$, for every $\tau\in\mathcal S_0$.* Its derivative at $s=x^2>0$ is $\tau'(x)/(2x)$. Since $\tau'$ is concave and $\tau'(0)\ge0$, the quotient $\tau'(x)/x$ does not increase with $x$. For $\tau(t)=t^\alpha$ we have $h(s)=s^{\alpha/2}$.

We use two consequences. The increment $h(s+k)-h(s)$, for fixed $k\ge0$, does not increase with $s$. And $h(s+k)\le h(s)+h(k)$.

If $\tau\in\mathcal S_0$ is not the zero function, then $\tau(t)>0$ for all $t>0$, so no ratio in Section 2 has denominator $0$. For suppose that $\tau(t_0)=0$ with $t_0>0$. Then $\tau=0$ and $\tau'=0$ on $[0,t_0]$. A concave function that vanishes on $[0,t_0]$ is not positive anywhere beyond $t_0$. So $\tau'\le0$, and since $\tau$ is nondecreasing, $\tau=0$ everywhere.

**Step 1 (all orders of the distances but one).** *If $A\ge C$ or $D^2\le B^2+2uv$, then $Q_\tau\le2\tau(\sqrt{uv})$ for every $\tau\in\mathcal S_0$.*

Write $w=uv$.

- Let $A\le C$. Then $D^2\le B^2+2w$: this is the second assumption, or it follows from (1) when $A=C$. So $h(D^2)\le h(B^2)+2h(w)$, and $h(A^2)\le h(C^2)$.
- Let $A>C$ and $D\ge B$. Put $e=A^2-C^2$ and $f=D^2-B^2$. By (1), $e+f\le2w$. So $h(A^2)+h(D^2)\le h(C^2)+h(B^2)+h(e)+h(f)$, and $h(e)+h(f)\le2h(\frac{e+f}2)\le2h(w)$ by concavity.
- Let $A>C$ and $D<B$. Then $D<B\le C$. With $e=A^2-C^2$ we get $h(A^2)-h(C^2)\le h(D^2+e)-h(D^2)$. By (1), $D^2+e\le B^2+2w$, so $h(D^2+e)\le h(B^2)+2h(w)$.

In each case, adding up gives the claim.

**The critical order.** It remains to treat $A<C$ together with
$$
\kappa=D^2-B^2-2uv>0 .
$$
Then $B<D\le A<C$. Put $\delta=D-B>0$. By (1), $\delta\le v$, and $\delta\le A-B\le u$.

**Step 2 (the upper bounds 4 and 2 for the class).** These bounds are in [2]. Here is a short proof. Since $\tau$ is convex and $B\le A$, we have $\tau(D)-\tau(B)\le\tau(A+\delta)-\tau(A)$. Hence $Q_\tau\le\tau(A+\delta)-\tau(C)$. By (1),
$$
(A+\delta)^2-C^2\ \le\ (A+\delta)^2-A^2-D^2+B^2+2uv\ =\ 2(A-B)\delta+2uv\ \le\ 4uv .
$$
So $\tau(A+\delta)\le h(C^2+4uv)\le\tau(C)+4h(uv)$, which means $Q_\tau\le4\tau(\sqrt{uv})$. Together with Step 1 this holds in all cases, so $K_{\mathcal S_0}\le4$. Since $\sqrt{uv}\le\frac{u+v}2$ and $\tau$ is nondecreasing and convex, $2\tau(\sqrt{uv})\le\tau(u)+\tau(v)$. So $J_{\mathcal S_0}\le2$.

**Step 3 (4 and 2 cannot be lowered).** Let $R\ge1$ and $t=\frac R{R+2}$. Take four points with
$$
yq=zp=R+1,\qquad yp=R,\qquad zq=R+1+t,\qquad qp=yz=1 .
$$
The triangle inequalities hold because $0<t<1$. Put $g=1-t=\frac2{R+2}$. In (Q), the right side minus the left side is
$$
2-\bigl(2(R+1)^2-R^2-(R+1+t)^2\bigr)=4-2(R+2)g+g^2=g^2\ \ge\ 0 .
$$
So (Q) holds. Let $\tau$ be the Huber function with $\tau(t)=t^2$ for $t\le R$ and $\tau(t)=2Rt-R^2$ for $t\ge R$. Its derivative is $2\min(t,R)$, which is nonnegative, nondecreasing and concave, so $\tau\in\mathcal S_0$. The distances $yq,yp,zq,zp$ all lie in the linear part. Therefore
$$
Q_\tau=2R\,(yq-yp-zq+zp)=2R(1-t)=\frac{4R}{R+2},\qquad \tau(1)=1 .
$$
The two ratios are $\frac{4R}{R+2}$ and $\frac{2R}{R+2}$. They tend to $4$ and $2$ as $R\to\infty$. The example in Section 4 is $R=4$.

**Step 4 (powers in the critical order).** Let $\tau(t)=t^\alpha$ with $1\le\alpha\le2$, so $h(s)=s^{\alpha/2}$. Put $\beta=2-\alpha$, which lies in $[0,1]$. We are in the critical order and have to show $Q_\tau\le2(uv)^{\alpha/2}$.

*(a) Fewer variables.* By (1), $C^2\ge A^2+\kappa$. Put $y_0=(B+u)^2+\kappa$. Since $A\le B+u$ and increments of $h$ do not increase,
$$
h(C^2)-h(A^2)\ \ge\ h(A^2+\kappa)-h(A^2)\ \ge\ h(y_0)-h((B+u)^2) .
$$
Put $s=uv-u\delta\ge0$ and
$$
c^2=y_0+2s=(B+u+\delta)^2-4u\delta .
$$
We have $u\delta\le u^2\le y_0$. So the increments of $h$ from $y_0$ to $y_0+s$, and from there to $y_0+2s$, are both at most $h(u\delta+s)-h(u\delta)=h(uv)-h(u\delta)$. This gives $h(c^2)+2h(u\delta)\le h(y_0)+2h(uv)$. Combining the two displays, it is enough to prove
$$
(x+\delta)^\alpha+(x+u)^\alpha\ \le\ x^\alpha+c^\alpha+2w^\alpha \qquad(2)
$$
for $x=B$, $T=x+u+\delta$, $w=\sqrt{u\delta}$ and $c^2=T^2-4w^2$. (From here on, $w$ has this meaning.) Here $x>0$, because $B=0$ would give $\kappa=\delta^2-2uv<0$. Also $c\ge x+u$, because $c^2\ge y_0\ge(B+u)^2$.

*(b) Two estimates.* Let $m=x+\frac{u+\delta}2$. Then
$$
\begin{aligned}
x^\alpha+T^\alpha-(x+u)^\alpha-(x+\delta)^\alpha&\ \ge\ \alpha(\alpha-1)\,w^2\,m^{-\beta}, &&(3)\\
T^\alpha-c^\alpha&\ \le\ \alpha\,w^2\,(c^{-\beta}+T^{-\beta}). &&(4)
\end{aligned}
$$
For (3), the left side is the integral of $\alpha(\alpha-1)(x+r+s)^{-\beta}$ over $0\le r\le u$, $0\le s\le\delta$. The function $t^{-\beta}$ is convex, the average of $x+r+s$ over this rectangle is $m$, and the area is $w^2$. So Jensen's inequality gives (3). For (4), the left side is $\frac\alpha2\int r^{-\beta/2}\,dr$ over the interval from $c^2$ to $T^2$, whose length is $4w^2$. The integrand is convex, so the trapezoid rule gives an upper bound, and this is (4).

*(c) The end.* We compare three numbers with $w^{-\beta}$.

- $m\le x+u\le c$, so $m^{-\beta}\ge c^{-\beta}$.
- $w\le u\le c$, so $c^{-\beta}\le w^{-\beta}$.
- $T\ge u+\delta\ge2w$, so $T^{-\beta}\le2^{-\beta}w^{-\beta}\le(1-\frac\beta2)w^{-\beta}=\frac\alpha2w^{-\beta}$. The middle inequality holds because $2^{-\beta}$ is convex in $\beta$ and the two sides agree at $\beta=0$ and $\beta=1$.

By (3) and (4), the right side of (2) minus the left side is at least
$$
\begin{aligned}
&w^2\bigl[2w^{-\beta}+\alpha(\alpha-1)c^{-\beta}-\alpha c^{-\beta}-\alpha T^{-\beta}\bigr]
=w^2\bigl[2w^{-\beta}-\alpha\beta c^{-\beta}-\alpha T^{-\beta}\bigr]\\
&\qquad\ge\ w^\alpha\bigl[2-\alpha(2-\alpha)-\tfrac{\alpha^2}2\bigr]=\tfrac12(2-\alpha)^2w^\alpha\ \ge\ 0 .
\end{aligned}
$$
This proves (2). With Step 1, $Q_\tau\le2(uv)^{\alpha/2}$ in all cases.

**Step 5 (conclusion).** For $\frac12\le a\le1$, Theorem 1 is the last inequality with $\alpha=2a$. For $0<a<\frac12$, use the triangle inequalities in (1) and subadditivity of $s\mapsto s^{2a}$: they give $Q_\tau\le2u^{2a}$ and $Q_\tau\le2v^{2a}$ for $\tau(t)=t^{2a}$, and the smaller of $u^{2a}$ and $v^{2a}$ is at most $u^av^a$. This proves Theorem 1.

For Theorem 2, we have shown $K_\alpha\le2$. Since $2(uv)^{\alpha/2}\le u^\alpha+v^\alpha$, also $J_\alpha\le1$. The lower bounds are in [2], where $y=p$ and $z=q$. To have four distinct points, we take $y=0$, $z=1+\varepsilon$, $q=1$, $p=\varepsilon$ on the real line, with $0<\varepsilon<1$. They satisfy (Q), and $Q_\tau=2-2\varepsilon^\alpha$, $qp=1-\varepsilon$, $yz=1+\varepsilon$. As $\varepsilon\to0$ the two ratios tend to $2$ and $1$. With Steps 2 and 3 this proves Theorem 2. $\square$

**A remark on the order of the points.** In [2], (Q) is required for the four points in one given order (Definition 2 there). One could ask for (Q) in every order. Then $K_\alpha=2$ and $J_\alpha=1$ are unchanged, because points on a line satisfy (Q) in every order. The value $K_{\mathcal S_0}=4$ is unchanged too. To see this, fix $0<v<\frac12$ and take $qp=1$, $yz=v$, $yp=R$, $yq=R+1-2v$, $zp=R+v$ and $zq^2=yq^2+2Rv+v^2-2v$, with the Huber function of Step 3. For every $R\ge1$ this is a metric space in which (Q) holds in every order. Here is why. First, $yq\le zq\le yq+v$, and the other triangle inequalities follow at once. In every order, (Q) says that two of the three sums $yq^2+zp^2$, $yp^2+zq^2$, $qp^2+yz^2$ differ by at most twice the product of the two distances in the third sum. The first two sums differ by $2v=2\,qp\,yz$. The first minus the third is $2RK$ with $K=R+1-v-\frac{2v(1-v)}R\ge1$. Since $zq^2-K^2=\frac{4v(1-v)^2(R-v)}{R^2}>0$, it is less than $2R\,zq=2\,yp\,zq$. The second minus the third is $2RK-2v>0$, which is $8v(1-v)$ less than $2\,yq\,zp$.

As $R\to\infty$, $zq-yq$ tends to $v$ from below, $Q_\tau$ tends to $4v(1-v)$, and $\tau(\sqrt v)=v$. So the ratio tends to $4(1-v)$, and $v$ can be as small as we like. For $J_{\mathcal S_0}$ we know only that it lies between $J_\alpha=1$ and $2$ in this stricter reading. The four points of Step 3 do not satisfy (Q) in every order. A numerical search with the Huber function found no ratio above $1$. This is not a proof, and the search is not part of the program in `tests`.

## 6. What Lean checks

The Lean 4 files prove Theorem 1 and Theorem 2 as stated, for actual metric spaces. The four constants are stated as least upper bounds. The class $\mathcal S_0$ is stated with actual derivatives. The proof covers Steps 1 to 5, including the bounds credited to [2]. For (3) and (4) it uses derivatives instead of integrals. The table in `theorem_mapping.md` gives names and line numbers.

The following is written only: the link to the Cauchy–Schwarz inequality in Section 1, the fact that $d^a$ is again a distance, the worked example, the fact that $\tau(t)>0$ for $t>0$ unless $\tau$ is the zero function, the remark on the order of the points, the comparison with CAT(0) spaces, the argument in Section 7 for exponents up to $a_0$, and every statement credited to others that is not used in the proof. A small program checks the examples with exact fractions or with 60 digits, and tests the bounds for powers with $1\le\alpha\le2$ and for the class on random numbers that satisfy (1).

## 7. Prior work and credit

**What is due to Schötz.** The two questions, the class $\mathcal S_0$, the four constants, the intervals for them, the lower bounds for powers and the upper bounds for the class are in [1] and [2].

**The closest result.** In September 2026, Schötz [3] proved a stronger inequality for all $\tau\in\mathcal S_0$, for quadruples that satisfy (Q) and also a form of Ptolemy's inequality. Corollary 5.1 there contains $Q_\tau\le2\tau(\sqrt{qp\cdot yz})$ and $Q_\tau\le\tau(qp)+\tau(yz)$ for all quadruples in CAT(0) spaces. So for CAT(0) spaces Theorem 1 follows from [3], and there the constants for the whole class are $2$ and $1$.

**What remains for this study.** Both questions ask about four points that satisfy (Q), without Ptolemy's inequality. Besides (Q), the results of [3] need the inequality $(yq+zp)^2\le(yp+zq)^2+4\,qp\,yz$. It follows from (Q) and Ptolemy's inequality together. In a metric space it can fail, even if (Q) holds in every order. One example is in Table 1 of [3]: the distances $yq=3$, $zp=4$, $yp=2$, $zq=4$, $yz=3$, $qp=1$. Here it would say $49\le48$, and Ptolemy's inequality would say $12\le11$. For such points Theorem 3.1 of [3] cannot be applied directly. For exponents $a\le a_0=\frac{\ln2}{2\ln(3/2)}\approx0.8548$ there is a short way around, given next. The constants for the class also change: with (Q) in one given order they are $4$ and $2$ by Theorem 2, instead of $2$ and $1$. Paper [3] mentions neither the first question nor the names $K$ and $J$.

**Exponents up to 0.8547 follow quickly from [3].** Use the notation of Section 5 and put $g=\sqrt{uv}$, $s=\frac12(B+C)$, $m=\frac12(A+D)$. If $g=0$, then $y=z$ or $q=p$ and $Q_\tau=0$, so let $g>0$. We claim
$$
m\le s+\frac{g^2}{s+g}.\qquad(5)
$$
Let $B\le C$ and $e=m-s>0$ (for $m\le s$ there is nothing to show). Write $A=B+a_1$, $D=B+d_1$, $x=\frac12(a_1+d_1)$. Then $a_1\le u$ and $d_1\le v$, and $C\ge B$ means $e\le x$. Inequality (Q) says exactly $2e(s+x)\le g^2+a_1d_1$. Here $a_1d_1\le x^2$, and $a_1d_1\le g^2$ because $x>0$. If $x\ge g$, then $e(s+g)\le e(s+x)\le g^2$. If $x<g$, then $e(s+g)\le\frac12(g^2+x^2)+x(g-x)\le g^2$. This proves (5). The number $\sqrt{s^2+g^2}$ is also at most $s+\frac{g^2}{s+g}$. Let $T$ be the larger of it and $m$. Theorem 3.1 of [3] is a statement about six numbers. We apply it to $A,D,B,C$ and $\sqrt{T^2-s^2}$ in place of both $u$ and $v$. Its conditions hold, because $A^2+D^2-B^2-C^2\le2g^2\le2(T^2-s^2)$ and $A+D=2m\le2T$. It gives
$$
Q_\tau\le2\bigl(\tau(T)-\tau(s)\bigr)\le2\Bigl(\tau\Bigl(s+\frac{g^2}{s+g}\Bigr)-\tau(s)\Bigr)\qquad\text{for all }\tau\in\mathcal S_0 .
$$
Let $\alpha_0=\ln2/\ln\frac32\approx1.7095$. For $\tau(t)=t^\alpha$ with $1\le\alpha\le\alpha_0$ the right side is at most $2g^\alpha$. To see this let $g=1$. We need $\frac{1+s+s^2}{1+s}\le(1+s^\alpha)^{1/\alpha}$ for $s\ge0$. The right side does not increase with $\alpha$, so let $\alpha=\alpha_0$. Putting $1/s$ for $s$ divides both sides by $s$, so let $s=e^{2y}$ with $y\ge0$. Then the claim is $H(y)\ge0$ for $H(y)=\ln(2\cosh\alpha y)-\alpha\ln\frac{4\cosh^2y-1}{2\cosh y}$. With $t=\tanh y$ and $R=\frac{t(5-t^2)}{3+t^2}$ we get $H'(y)=\alpha(\tanh\alpha y-R)$. Here $R<1$ for $0<t<1$, because $3+t^2-t(5-t^2)=(t-1)^2(t+3)$. So $H'(y)$ has the sign of $G=\alpha y-\operatorname{artanh}R$, and $\frac{dG}{dt}=\frac{9\alpha-15-(\alpha+1)t^2}{(1-t^2)(9-t^2)}$. Since $\frac53<\alpha<2$, the function $G$ first rises from $0$ and then falls to $-\infty$. So $H$ first rises and then falls. Here $H(0)=\ln2-\alpha\ln\frac32=0$, and $H(y)$ tends to $0$ as $y\to\infty$. So $H\ge0$. This is Theorem 1 for $\frac12\le a\le a_0$, where $a_0=\frac12\alpha_0\approx0.8548$, and it gives $K_\alpha=2$ and $J_\alpha=1$ for $1\le\alpha\le\alpha_0$. Paper [3] does not state this. The argument cannot reach further. For $B=\frac12$, $A=C=D=\frac32$ and $u=v=1$ the last bound is $2\bigl((\frac32)^\alpha-1\bigr)$, which is more than $2$ for $\alpha>\alpha_0$. So for powers the part of our result that needs the proof of Section 5 is $a_0<a<1$.

**What an expert would find routine.** Step 1 is the standard comparison of sums of a concave function. The example in Step 3 is very short. The part that needs an idea is Step 4, where one has to find a chain of estimates that is exact at $\alpha=2$.

A Lean version of [2] by Google DeepMind, in the public repository `formal-papers-2023`, uses the same definition of the four constants and proves the intervals of Proposition 28.

**Older relatives.** Enflo introduced the roundness of a metric space. The space has roundness $\alpha$ if, for any two pairs of points, the two distances inside the pairs, raised to the power $\alpha$, add up to at most the sum of the four distances between the pairs, raised to the same power. So $J_\alpha\le1$ says that four points with (Q) satisfy this inequality for the pairs $y,q$ and $z,p$. In general, roundness does not pass from an exponent to all smaller ones: Doust and Weston [5] describe a four-point example of Enflo. For subsets of a Hilbert space the answer to the first question is classical, because $d^a$ with $0<a\le1$ again embeds in a Hilbert space. This follows from Schoenberg's embedding theorem and the facts on negative type stated in [5]. For CAT(0) spaces the answer also follows from classical theorems. Gromov showed that for four points $y,z,q,p$ of a CAT(0) space there are four points in the plane for which the distances that correspond to $yz,zq,qp,yp$ are not larger and those that correspond to $yq,zp$ are not smaller (see [6], page 2). The plane satisfies (Q) for the $a$-th power of the distance, by Schoenberg's theorem, and so the CAT(0) space does too.

We found no earlier answer to either question for general metric spaces. Novelty is not established.

## 8. Limits and doubts

- **CAT(0) spaces are not new.** For them, which are the main use of (Q), the answer to the first question already follows from [3]. The same holds for every quadruple that satisfies (Q) and the form of Ptolemy's inequality in Theorem 3.1 of [3]. What this study adds concerns quadruples with (Q) for which that inequality fails. No such quadruple lies in a CAT(0) space. Even for them the exponents $a\le a_0\approx0.8548$ follow quickly from [3], as Section 7 shows.
- **The values $4$ and $2$ for the class rest on a short example**, four points and the Huber function. $J_{\mathcal S_0}=2$ is proved for (Q) in one given order, as in [2]. If (Q) is required in every order, the value may be smaller, and we do not know it.
- **The journal version of [2] omits the second question.** The question is in all five arXiv versions. The latest is of 8 June 2026.
- **We could not open the journal's PDF of [1].** The first question is quoted from arXiv version 5, and it is in all five arXiv versions, with small differences in spelling.
- We do not prove new convergence rates for Fréchet means.
- We do not say for which quadruples Theorem 1 is an equality.

## 9. References

[1] C. Schötz. *Convergence rates for the generalized Fréchet mean via the quadruple inequality.* Electronic Journal of Statistics 13 (2019), no. 2, 4280–4345, [doi:10.1214/19-EJS1618](https://doi.org/10.1214/19-EJS1618). We used [arXiv:1812.08037v5](https://arxiv.org/abs/1812.08037v5), 14 June 2023.

[2] C. Schötz. *Quadruple inequalities: between Cauchy–Schwarz and triangle.* Mathematical Inequalities & Applications 27 (2024), no. 4, 809–832, [doi:10.7153/mia-2024-27-57](https://doi.org/10.7153/mia-2024-27-57). Theorem and page numbers are those of [arXiv:2307.01361v5](https://arxiv.org/abs/2307.01361v5), 8 June 2026.

[3] C. Schötz. *The trapezoid comparison inequality in metric spaces with curvature bounded above.* [arXiv:2609.02284v1](https://arxiv.org/abs/2609.02284v1), 2 September 2026.

[4] I. D. Berg and I. G. Nikolaev. *Quasilinearization and curvature of Aleksandrov spaces.* Geometriae Dedicata 133 (2008), 195–218, [doi:10.1007/s10711-008-9243-3](https://doi.org/10.1007/s10711-008-9243-3). We know this result through [1] and [2].

[5] I. Doust and A. Weston. *Roundness and generalized roundness of subsets of S¹.* [arXiv:2612.22029v1](https://arxiv.org/abs/2612.22029v1), 14 December 2026. We know the results of Enflo and Schoenberg through this paper.

[6] T. Toyoda. *An intrinsic characterization of five points in a CAT(0) space.* [arXiv:1907.09074v3](https://arxiv.org/abs/1907.09074v3). We know Gromov's result through this paper.
