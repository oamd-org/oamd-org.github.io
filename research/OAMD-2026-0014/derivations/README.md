# When one exact line search step is worst possible

AI-generated research · No human or peer review · Novelty not established

**Summary.** Gradient descent with exact line search walks downhill and stops at the lowest point of each search line. For
smooth strongly convex functions, de Klerk, Glineur and Taylor found the best possible guarantee for the progress of one step. For quadratic functions it was
known when a step does no better than this guarantee. We answer the question for all functions of the class. A step that starts away
from the minimum is this slow exactly when the function agrees with a specific quadratic function on a certain rectangle. Such a step
fixes no value outside the rectangle, and every later step is as slow as the guarantee allows. The theorems follow in about a page from known results, the equality relations of de Klerk, Glineur and Taylor and an extension theorem of Wells from 1973 (Section 10). We found no one who had said so.

## 1. The question

**The method.** Let $f$ be a differentiable function on the space $R^n$. Its gradient $\nabla f(x)$ is the vector of partial
derivatives at $x$. If it is not zero, it points in the direction of steepest increase. **Gradient descent with exact line search** goes from $x$ in the
direction of $-\nabla f(x)$ and stops where $f$ is smallest on that ray. In symbols, the next point is
$$
y=x-a\nabla f(x)\quad\text{with}\quad f(y)\le f(x-t\nabla f(x))\ \text{ for all }t\ge0 .
$$
We call this an **exact step** from $x$ to $y$. The gradient at the new point is perpendicular to the previous one, so in a narrow valley the
path can zigzag.

**The functions.** Fix two numbers $0<\mu<L$. We write $\langle a,b\rangle$ for the inner product of two vectors and
$\|a\|=\sqrt{\langle a,a\rangle}$ for the length. We consider all differentiable functions $f$ such that

- $f(x)-\frac{\mu}{2}\|x\|^2$ is a convex function of $x$ ("strongly convex"),
- $\|\nabla f(x)-\nabla f(y)\|\le L\|x-y\|$ for all $x,y$ ("smooth").

For a function of one variable with a second derivative this says $\mu\le f''\le L$. In general it says that the graph bends upwards in
every direction, at least as much as a parabola with second derivative $\mu$ and at most as much as one with second derivative $L$.
Such an $f$ on $R^n$ has exactly one minimiser, which we call $x_*$.

**The known guarantee.** Put
$$
q=\frac{L-\mu}{L+\mu},\qquad 0<q<1 .
$$
De Klerk, Glineur and Taylor [1, Theorem 1.2] proved that every exact step from $x_0$ to $x_1$ satisfies
$$
f(x_1)-f(x_*)\le q^2\,(f(x_0)-f(x_*)).
$$
In dimension two and higher the factor $q^2$ cannot be replaced by a smaller one that works for all these functions, because a quadratic
function with a suitable starting point attains equality at every step [1, Example 1.3].

**Our question.** Which functions attain equality in one step, and what happens to them afterwards? For quadratic functions the answer
was in essence known (Section 10). We treat all functions of the class. We call an exact step from $x_0$
to $x_1$ **sharp** if $\nabla f(x_0)\ne0$ and
$$
f(x_1)-f(x_*)=q^2\,(f(x_0)-f(x_*)).
$$

## 2. The theorems

All statements hold in $R^n$ for every $n$. They also hold in every real inner product space, if a minimiser $x_*$ is given and the class
is restricted to functions that have a gradient at every point. A gradient of $f$ at $x$ is a vector $\nabla f(x)$ of the space such that the derivative of $f$ at $x$
in every direction $v$ is $\langle\nabla f(x),v\rangle$. In a complete space every differentiable function has one. In a space that is not complete a
differentiable function may have none.

**Theorem A (which functions).** Let $f$ be as above and let $x_1$ be reached from $x_0$ by an exact step, with $\nabla f(x_0)\ne0$. The step
is sharp if and only if there are vectors $p$ and $r$ with
$$
x_0=x_*+p+r,\qquad \langle p,r\rangle=0,\qquad \mu\|p\|=L\|r\|,
$$
such that for all numbers $s,t$ with $0\le s\le1$ and $-q\le t\le1$
$$
f(x_*+sp+tr)=f(x_*)+\tfrac12\left(\mu s^2\|p\|^2+L t^2\|r\|^2\right).
$$
In this case $p$ and $r$ are not zero and $x_1=x_*+q(p-r)$. Hence $p$ and $r$ are unique, namely
$$
p=\tfrac12\left(x_0-x_*+\tfrac1q(x_1-x_*)\right),\qquad r=\tfrac12\left(x_0-x_*-\tfrac1q(x_1-x_*)\right),
$$
and the gradient on the same set is $\nabla f(x_*+sp+tr)=\mu s\,p+Lt\,r$.

**Theorem B (nothing else is fixed).** Let the step from $x_0$ to $x_1$ be sharp for $f$, let $p,r$ be the vectors of Theorem A, and let
$$
R=\{x_*+sp+tr:\ 0\le s\le1,\ -q\le t\le1\}.
$$
For a point $z$ the following are equivalent.

- The point $z$ lies in $R$.
- Every function $h$ of the same class (same $\mu$ and $L$) that has the same minimiser $x_*$, the same minimum value $h(x_*)=f(x_*)$, and for which the step
  from $x_0$ to $x_1$ is also sharp, satisfies $h(z)=f(z)$.

**Theorem C (once worst, always worst).** Let $x_0,x_1,x_2,\dots$ be a sequence of exact steps whose first step is sharp. Then for all
$k\ge0$
$$
\begin{aligned}
x_{k+1}&=x_k-\tfrac{2}{L+\mu}\nabla f(x_k),\\
x_{k+2}-x_*&=q^2(x_k-x_*),\\
f(x_k)-f(x_*)&=q^{2k}(f(x_0)-f(x_*)).
\end{aligned}
$$
Moreover, if $x_0$ is not the minimiser and $N\ge1$, then a sequence of exact steps satisfies $f(x_N)-f(x_*)=q^{2N}(f(x_0)-f(x_*))$ if and only if its first step is sharp.

**Existence.** For every $x_*$ and all vectors $p\ne0$ and $r$ with $\langle p,r\rangle=0$ and $\mu\|p\|=L\|r\|$ there is a function
of the class with minimiser $x_*$ and a sharp step from $x_*+p+r$. In dimension one there is no sharp step.

## 3. The rectangle in words

Think of a long valley seen from above, with the minimum $x_*$ at the origin. The vector $p$ points along the valley floor, where the function
bends as little as the class allows. The vector $r$ points up the side of the valley, where it bends as much as allowed. The two directions
are perpendicular.

The rectangle $R$ has its sides parallel to $p$ and $r$. It is the smallest such rectangle that contains the minimum and the first
two points $x_0$ and $x_1$.

- The starting point $x_0$ is a corner.
- The minimum lies on the short side that does not contain $x_0$. It divides this side in the ratio $q:1$, and the longer part ends at the long side through $x_0$.
- The point $x_1$ lies on the long side that does not contain $x_0$, at the fraction $q$ of its length, measured from the end nearer to the minimum.
- The long side has length $\|p\|$, the short side has length $(1+q)\|r\|=(1-q)\|p\|$. So the shape of the rectangle depends only on $\mu/L$.

All later points lie in the rectangle too. The points $x_0,x_2,x_4,\dots$ lie on the segment from $x_0$ to the minimum, and
$x_1,x_3,x_5,\dots$ on the segment from $x_1$ to the minimum. The path zigzags between these two segments.

Theorem A says that $f$ has no freedom on the rectangle. Theorem B says that at each point outside it has some. The rectangle is
larger than the triangle with corners $x_*,x_0,x_1$, so the function is also fixed at points that the path never visits.

## 4. A worked example

Take $\mu=1$ and $L=3$, so $q=\frac12$ and $q^2=\frac14$. In the plane with coordinates $(u,v)$ let
$$
f(u,v)=\tfrac12(u^2+3v^2),\qquad x_0=(1,\tfrac13).
$$
The minimum is $0$ at the origin. The gradient is $(u,3v)$, which is $(1,1)$ at $x_0$. On the search ray
$$
f(1-t,\tfrac13-t)=\tfrac23-2t+2t^2 ,
$$
which is smallest at $t=\frac12$. So $x_1=(\frac12,-\frac16)$ and the value falls from $\frac23$ to $\frac16$, exactly the factor $\frac14$. The step is sharp. The gradient
at $x_1$ is $(\frac12,-\frac12)$, perpendicular to the first one, and the next exact step leads to $x_2=(\frac14,\frac1{12})=\frac14x_0$.

Here $p=(1,0)$, $r=(0,\frac13)$ and the rectangle is $0\le u\le1$, $-\frac16\le v\le\frac13$. Now change the function to
$$
h(u,v)=\tfrac12(u^2+3v^2)+\max(u-1,0)^2 .
$$
Its second derivative in the $u$ direction jumps from $1$ to $3$ at $u=1$, so $h$ still belongs to the class, but it is not a quadratic function. It has the same values
and gradients on the rectangle, and so the same path from $x_0$. All its steps are sharp. At $(\frac32,0)$ the two functions differ: $f=\frac98$ and $h=\frac{11}8$.

At the corner $(1,-\frac16)$, on the other hand, every function of the class with minimum value $0$ at the origin and a sharp step from $x_0$ to $x_1$
has the value $\frac{13}{24}$, although this corner is outside the triangle with corners $x_*,x_0,x_1$.

## 5. Proof: a sharp step fixes the function on the rectangle

**Normalisation.** Move the minimiser to $0$ and subtract $f(x_*)$, so $x_*=0$ and $f(0)=0$. Put
$$
F=\tfrac{2}{L+\mu}f,\qquad G=\nabla F,\qquad m=1-q=\tfrac{2\mu}{L+\mu},\qquad M=1+q=\tfrac{2L}{L+\mu},\qquad T(z)=z-G(z).
$$
Then $G(0)=0$. The step from $x_0$ to $x_1$ is sharp for $F$ exactly when it is for $f$. For all points $a,b$
$$
\tfrac m2\|a-b\|^2\ \le\ F(a)-F(b)-\langle G(b),a-b\rangle\ \le\ \tfrac M2\|a-b\|^2. \qquad(1)
$$
The left side says that the convex function $F-\frac m2\|\cdot\|^2$ lies above its tangent at $b$. The right side is the usual estimate for a function whose gradient changes
at most at rate $M$.

**Step 1. A sharper form of (1).** Let $U=a-b$, $V=G(a)-G(b)$ and $W=V-mU$. Then
$$
F(a)-F(b)-\langle G(b),U\rangle\ \ge\ \tfrac m2\|U\|^2+\tfrac1{4q}\|W\|^2. \qquad(2)
$$
To see this, let $z=a-\frac1{2q}W$. By (1), $F(z)$ is at least the lower estimate based at $b$ and at most the upper estimate based at $a$. Comparing the
two estimates gives (2), since $M-m=2q$.

Add (2) for $(a,b)$ and for $(b,a)$. The result is $\|W\|^2\le2q\langle W,U\rangle$, which is the same as $\|W-qU\|\le q\|U\|$. Since $m+q=1$, we have $W-qU=V-U$. Therefore
$$
\|T(a)-T(b)\|\le q\|a-b\|. \qquad(3)
$$

**Step 2. The guarantee and its case of equality.** Let $x\to y$ be an exact step, $g=G(x)$ and $h=G(y)$. By (1), $F(x+tg)\ge F(x)$ for $t\ge0$. So $y$ is a lowest point of the whole
line and not only of the ray, and the derivative along the line vanishes at $y$. This gives $\langle h,g\rangle=0$ and $\langle h,x-y\rangle=0$. Now add (2) for the pairs $(x,y)$, $(0,x)$ and
$(0,y)$ with the weights $q$, $qm$ and $m$. Put $d=T(x)-y$ and $e=T(y)-q^2x$. Expanding the squares and using the two equations gives
$$
4q\left(q^2F(x)-F(y)\right)\ \ge\ \|e+qd\|^2+2qm\|d\|^2. \qquad(4)
$$
This proves the guarantee. If the step is sharp, the left side is $0$, so $d=e=0$, that is
$$
T(x)=y\qquad\text{and}\qquad T(y)=q^2x. \qquad(5)
$$
This step is due to [1]. The certificate (10) there is a sum of squares like (4), and Section 4.1 there notes that equality means that two "slack vectors" $s_1$ and $s_2$ vanish. These
two linear relations between $x_0$, $x_1$, $x_*$ and the two gradients are equivalent to (5).

**Step 3. The two directions.** Let the step be sharp. By (3) with $b=0$ and (5), $\|y\|\le q\|x\|$ and $q^2\|x\|\le q\|y\|$. Hence $\|y\|=q\|x\|$. Put
$$
p=\tfrac12\left(x+\tfrac1qy\right),\qquad r=\tfrac12\left(x-\tfrac1qy\right).
$$
Then $x=p+r$, $y=q(p-r)$ and $\langle p,r\rangle=\frac14(\|x\|^2-\frac1{q^2}\|y\|^2)=0$. By (5),
$$
G(x)=x-y=mp+Mr,\qquad G(y)=y-q^2x=q(mp-Mr).
$$
These vectors are perpendicular by Step 2, so $m^2\|p\|^2=M^2\|r\|^2$, which means $\mu\|p\|=L\|r\|$. If $p$ were $0$, then $r=0$, $x=0$ and $G(x)=0$, which is excluded for a sharp step.

**Step 4. Two segments.** Let $w$ be $x$ or $y$, and $0\le c\le1$. Then $\|T(w)\|=q\|w\|$, while (3) gives $\|T(cw)\|\le qc\|w\|$ and $\|T(w)-T(cw)\|\le q(1-c)\|w\|$. So the triangle inequality for
$T(w)=T(cw)+(T(w)-T(cw))$ is an equality, and $T(cw)=c\,T(w)$. Hence $G(cw)=c\,G(w)$. Integrating along the segment, $F(cw)=\frac{c^2}2\langle G(w),w\rangle$. Let
$$
Q(s,t)=\tfrac12\left(ms^2\|p\|^2+Mt^2\|r\|^2\right).
$$
The point $cx$ has coordinates $(s,t)=(c,c)$ and the point $cy$ has coordinates $(qc,-qc)$. With the formulas of Step 3 we get, on both segments,
$$
F(sp+tr)=Q(s,t),\qquad G(sp+tr)=ms\,p+Mt\,r. \qquad(6)
$$

**Step 5. From the segments to the rectangle.** Let $z=sp+tr$ with $0\le s\le1$ and $-q\le t\le1$.

*Lower bound.* The point $b=|t|p+tr$ has the same $t$ as $z$ and lies on one of the two segments. By (1) and (6),
$$
F(z)\ \ge\ Q(|t|,t)+m|t|(s-|t|)\|p\|^2+\tfrac m2(s-|t|)^2\|p\|^2\ =\ Q(s,t).
$$

*Upper bound.* The point $sp+sr=sx$ has the same $s$ as $z$ and lies on the first segment. By (1) and (6),
$$
F(z)\ \le\ Q(s,s)+Ms(t-s)\|r\|^2+\tfrac M2(t-s)^2\|r\|^2\ =\ Q(s,t).
$$

*Gradient.* So $F(z)=Q(s,t)$. The lower bound is an equality, and (2) with $a=z$ and this $b$ gives $W=0$. Hence $G(z)=G(b)+m(z-b)=ms\,p+Mt\,r$.

Undoing the normalisation gives one direction of Theorem A and the formula for the gradient. $\square$

The reason why a rectangle appears is simple. The difference between $F$ and the quadratic is convex along $p$, because the quadratic has the smallest allowed curvature
there. It is concave along $r$, because there the quadratic has the largest allowed curvature. The two segments meet every line parallel to $p$ or $r$ that passes
through the rectangle.

## 6. Proof: the rectangle makes the step sharp

Let $x=p+r$ be the starting point, with $p,r$ as in Theorem A, and suppose that $F=Q$ on the rectangle. As $\nabla f(x_0)\ne0$, we have $x\ne0$, so $p\ne0$ and $r\ne0$.

**Step 6. Equality in (1) gives the gradient.** If the left side of (1) is an equality for a pair $(a,b)$, then $G(a)=G(b)+m(a-b)$ by (2). If the right side is an equality, then $G(a)=G(b)+M(a-b)$. For this, compare at
the points $a+z$ the upper estimate based at $b$ with the lower estimate based at $a$. Their difference is $\langle v,z\rangle+q\|z\|^2$ with $v=G(b)+M(a-b)-G(a)$. It is nonnegative for all $z$, so $v=0$.

Use this first for the pair $(tr,0)$, where the right side is an equality, and then for the pair $(sp+tr,\,tr)$, where the left side is one. The result is $G(sp+tr)=ms\,p+Mt\,r$ on the rectangle.

**Step 7. The step.** So $G(x)=mp+Mr$. Let $y_0=x-G(x)=q(p-r)$. This point lies in the rectangle, on the side $t=-q$. There $G(y_0)=q(mp-Mr)$, and
$$
\langle G(y_0),G(x)\rangle=q(m^2\|p\|^2-M^2\|r\|^2)=0 .
$$
By the left side of (1) with $b=y_0$, the function $F$ is larger than $F(y_0)$ at all other points of the search line. So the exact step leads to $y_0$, which gives $x_1=q(p-r)$ and the
formulas for $p$ and $r$. Finally $F(y_0)=Q(q,-q)=q^2Q(1,1)=q^2F(x)$, so the step is sharp. This completes the proof of Theorem A. $\square$

## 7. Proof: nothing else is fixed

**Step 8. A family of functions.** Let $p\ne0$ and $r$ satisfy $\langle p,r\rangle=0$ and $\mu\|p\|=L\|r\|$. Every vector $z$ is $z=sp+tr+w$ with $w$ perpendicular to $p$ and $r$. Let $A$ and $B$ be
convex functions of one variable whose derivatives satisfy $|A'(a)-A'(b)|\le|a-b|$ and $|B'(a)-B'(b)|\le|a-b|$. Let $\theta$ be $0$ or $1$. Put
$$
f_{A,B,\theta}(z)=\tfrac\mu2\|z\|^2+(L-\mu)\left(\|p\|^2A(s)+\|r\|^2B(t)+\tfrac\theta2\|w\|^2\right).
$$
The gradient of the bracket is $A'(s)p+B'(t)r+\theta w$. It changes at most as fast as $z$, and the bracket is convex. So $f_{A,B,\theta}$ belongs to the class.

Suppose that $A=0$ on $[0,1]$ and $B(t)=\frac{t^2}2$ on $[-q,1]$. Then $f_{A,B,\theta}$ has gradient $0$ and value $0$ at the origin, so its minimiser is $0$, and on the rectangle it has the values of
Theorem A. Its gradient at $p+r$ is $\mu p+Lr$, which is not $0$. By Section 6 its step from $p+r$ is sharp and leads to $q(p-r)$. This also proves the existence statement.

**Step 9. Two different values.** Let $z=sp+tr+w$ be a point outside $R$. Compare the choice $A=0$, $B=\frac{t^2}2$, $\theta=0$ with one of the following.

- If $w\ne0$, take $\theta=1$ instead.
- If $w=0$ and $s>1$, take $A(s)=\frac12\max(s-1,0)^2$. If $s<0$, take $A(s)=\frac12\max(-s,0)^2$.
- If $w=0$ and $t>1$, take $B(t)=\frac{t^2}2-\frac12\max(t-1,0)^2$. If $t<-q$, take $B(t)=\frac{t^2}2-\frac12\max(-q-t,0)^2$.

All of these are allowed in Step 8, and the two functions have different values at $z$. After adding the constant $f(x_*)$, at least one of them differs from $f$ at $z$. At points of $R$ all functions in question agree by
Theorem A, because $p$ and $r$ depend only on $x_*$, $x_0$ and $x_1$. This proves Theorem B. $\square$

## 8. Proof: all later steps

**Step 10.** Let $x\to y$ be sharp. By Step 4, $G(q^2x)=q^2G(x)$, and this is perpendicular to $G(y)$ by Step 2. By (5), $q^2x=y-G(y)$ lies on the search ray from $y$. So by the left side of (1) it is the only lowest point on
that line, and the next exact step leads there. Also $F(q^2x)=q^4F(x)=q^2F(y)$, and $G(y)\ne0$ because $F(y)=q^2F(x)>0$. So the second step is sharp as well. By induction every step is sharp. In each step the next point is $T$ of the current one,
which means $x_{k+1}=x_k-\frac2{L+\mu}\nabla f(x_k)$. This proves the three formulas of Theorem C.

**Step 11.** Let $x_0$ be different from the minimiser, so $\nabla f(x_0)\ne0$. For a sequence of exact steps, the guarantee gives $F(x_N)\le q^{2(N-1)}F(x_1)\le q^{2N}F(x_0)$. If the two ends are equal, then $F(x_1)=q^2F(x_0)$, so the first step is sharp. The converse is the third formula. (At the minimiser itself both sides are $0$ for every $N$, but no step from there is called sharp.) $\square$

**Step 12. Dimension one.** A sharp step gives two nonzero perpendicular vectors $p$ and $r$, by Step 3. There are none in dimension one. $\square$

## 9. What Lean checks

The Lean 4 proof covers the following statements, for every real inner product space. The class of functions is defined by the two conditions of Section 1. The gradient is a hypothesis: at every point a vector of the space is given that represents the derivative, as in Section 2.

- The known guarantee, for a ray search or a line search.
- Theorem A with the uniqueness of $p$ and $r$, the formula for $x_1$ and the formula for the gradient.
- Theorem B, as an equivalence for each point $z$.
- Theorem C, both parts.
- The existence statement and the statement about dimension one.

A minimiser is a hypothesis in Lean. So are the exact steps in Theorem A and in Theorem C. The following is written only: that a minimiser and exact steps exist in $R^n$, the description of the
rectangle in Section 3, the numbers in Section 4, the comparison with the slack vectors of [1], and the remarks on earlier work. A short program checks the numbers of Section 4 in exact arithmetic. It also tests Theorem B numerically for $\mu=1$, $L=3$ at 80 points of the plane,
using the known interpolation conditions [2, Theorem 4] and nothing from our proof.

## 10. Prior work and credit

The guarantee and the case of equality in terms of slack vectors are due to de Klerk, Glineur and Taylor [1]. Their relations already contain the first part of our argument, namely (5). They take the example with equality at every step from the book of Bertsekas (*Nonlinear Programming*, 1999, p. 69). An
expert could derive Theorem C from (5) with little extra work. The paper does not state which functions attain equality or what happens in later steps for a general function. What we add is the statement for general functions, its deduction and the Lean proof. As the next paragraphs show, a known theorem leads from (5) to the rectangle.

For quadratic functions more was known. Akaike [7, pp. 11–12] proved the guarantee in 1959, with starting points that attain it, and reported that Kantorovich had proved it first. Pronzato, Wynn and Zhigljavsky [8, Section 2.4] show for
quadratic functions, also in Hilbert space, that the ratio of $f(x_{k+1})-f(x_*)$ to $f(x_k)-f(x_*)$ never decreases with $k$. As it is at most $q^2$, one sharp step makes all later steps sharp. So Theorem C was in essence known for quadratic functions.
Li, Peng, Pan and Zhao [3, Remark 5] state, for the bound over several steps, that equality holds exactly when the first gradient is a combination of eigenvectors for the largest and the
smallest eigenvalue with coefficients of equal size. This is what Theorem A says for a quadratic function whose smallest and largest eigenvalues are $\mu$ and $L$. Other quadratic functions of the class have no sharp step. Huang, Qi and Yu [4, Remark 2.2] note that equality persists for quadratic functions, and Yu
[5, Proposition 3.1] gives starting points with equality at every step. He, Gao, Jiang, Udell and Zhang [6] construct functions on which a different step size rule, due to Polyak, converges at the order of its known guarantee, so that this order cannot be improved.

The conditions of Taylor, Hendrickx and Glineur [2] decide which finite sets of values and gradients come from a function of our class. Taylor's thesis [9, Theorem 3.14] goes further. It
describes the lowest and the highest function of the class with given values and gradients at finitely many points of $R^n$, as solutions of small convex optimisation problems. For the points $x_*,x_0,x_1$ of a sharp step, $f(z)$ is fixed exactly where these two functions agree. There are also explicit formulas. Put $q\psi=\frac12\|z\|^2-F$ with $F$ from Section 5. Then $f$ belongs to the class exactly when $\nabla\psi$ changes at most at rate $1$. For such functions Wells [11] gave the highest function with given values and gradients at finitely many points in closed form. Applied to $-\psi$, the same theorem also gives the lowest one. We read both formulas in Le Gruyer and Phan [12, Theorems 38 and 45]. For the three points of a sharp step, the highest and the lowest function $f$ differ at $z$ by exactly $\frac{L-\mu}2\,\mathrm{dist}(z,R)^2$. So Theorem B and one half of Theorem A follow from (5) and the theorem of Wells in a few lines, in a sharper form. The other half and Theorem C need only a few elementary lines more. A lemma of Hirn and Le Gruyer [13, Lemma 10] on two points also gives the rectangle. We found no place where this was said. Our proof does not use these results.

To use the case of equality in a proof to describe worst-case functions is not new either. Rotaru, Glineur and Patrinos [10, Proposition 5.9] derive conditions on the values and gradients at the iterates that every worst-case function must satisfy, for gradient
descent with step sizes fixed in advance on functions that need not be convex.

We found no earlier statement of Theorems A, B or C for general functions of the class. But they are short consequences of the known results above. Novelty is not established.

## 11. Limits

- The question of equality for general functions is ours. We do not know of a paper that poses it.
- We say nothing about steps that are almost sharp. A useful next result would bound how far such a step can be from the picture above.
- The theorems are about exact line search. Other step size rules are not covered.
- Theorem B fixes $x_*$, $f(x_*)$, $x_0$ and $x_1$. It speaks about each point $z$ separately.
- The proofs are elementary and short.

## 12. References

[1] E. de Klerk, F. Glineur and A. B. Taylor. *On the worst-case complexity of the gradient method with exact line search for smooth strongly convex functions.*
Optimization Letters 11 (2017), 1185–1199, [doi:10.1007/s11590-016-1087-4](https://doi.org/10.1007/s11590-016-1087-4). We read and cite [arXiv:1606.09365v2](https://arxiv.org/abs/1606.09365v2), and the numbering is that of the preprint.

[2] A. B. Taylor, J. M. Hendrickx and F. Glineur. *Smooth strongly convex interpolation and exact worst-case performance of first-order methods.*
Mathematical Programming 161 (2017), 307–345. We used [arXiv:1502.05666](https://arxiv.org/abs/1502.05666), and the numbering is that of the preprint.

[3] H. Li, Z. Peng, C. Pan and D. Zhao. *Fast gradient method for low-rank matrix estimation.*
Journal of Scientific Computing 96 (2023), article 41, [doi:10.1007/s10915-023-02266-7](https://doi.org/10.1007/s10915-023-02266-7). We used [arXiv:2211.16236v3](https://arxiv.org/abs/2211.16236v3).

[4] Y.-K. Huang, H.-D. Qi and T. Yu. *A sharp worst-case analysis of the gradient method with generalized Polyak stepsizes.* [arXiv:2407.04914v2](https://arxiv.org/abs/2407.04914v2), 2026.

[5] T. Yu. *The essential best and average rate of convergence of the exact line search gradient descent method.*
Numerical Algorithms 103 (2026), 683–710, [doi:10.1007/s11075-025-02244-0](https://doi.org/10.1007/s11075-025-02244-0). We used [arXiv:2305.09140v4](https://arxiv.org/abs/2305.09140v4).

[6] C. He, W. Gao, B. Jiang, M. Udell and S. Zhang. *New results on the Polyak stepsize: tight convergence analysis and universal function classes.* [arXiv:2512.06231v3](https://arxiv.org/abs/2512.06231v3), 2026.

[7] H. Akaike. *On a successive transformation of probability distribution and its application to the analysis of the optimum gradient method.*
Annals of the Institute of Statistical Mathematics 11 (1959), 1–16, [doi:10.1007/BF01831719](https://doi.org/10.1007/BF01831719). We read the [scan of the publisher](https://www.ism.ac.jp/editsec/aism/pdf/011_1_0001.pdf).

[8] L. Pronzato, H. P. Wynn and A. A. Zhigljavsky. *Asymptotic behaviour of a family of gradient algorithms in $R^d$ and Hilbert spaces.*
Mathematical Programming 107 (2006), 409–438, [doi:10.1007/s10107-005-0602-7](https://doi.org/10.1007/s10107-005-0602-7). We used [arXiv:0802.4382v1](https://arxiv.org/abs/0802.4382v1).

[9] A. B. Taylor. *Convex interpolation and performance estimation of first-order methods for convex optimization.*
PhD thesis, Université catholique de Louvain, 2017, [hdl.handle.net/2078.5/67094](https://hdl.handle.net/2078.5/67094).

[10] T. Rotaru, F. Glineur and P. Patrinos. *Exact worst-case convergence rates of gradient descent: a complete analysis for all constant stepsizes over nonconvex and convex functions.*
Mathematical Programming (2026), [doi:10.1007/s10107-025-02313-1](https://doi.org/10.1007/s10107-025-02313-1). We used [arXiv:2406.17506v2](https://arxiv.org/abs/2406.17506v2).

[11] J. C. Wells. *Differentiable functions on Banach spaces with Lipschitz derivatives.*
Journal of Differential Geometry 8 (1973), 135–152, [doi:10.4310/jdg/1214431488](https://doi.org/10.4310/jdg/1214431488). We know it through [12].

[12] E. Le Gruyer and T.-V. Phan. *Sup-Inf explicit formulas for minimal Lipschitz extensions for 1-fields on $R^n$.*
Journal of Mathematical Analysis and Applications 424 (2015), 1161–1185, [doi:10.1016/j.jmaa.2014.11.067](https://doi.org/10.1016/j.jmaa.2014.11.067). We used the preprint [arXiv:1402.4276v1](https://arxiv.org/abs/1402.4276v1), which has another title, and its numbering.

[13] M. J. Hirn and E. Le Gruyer. *A general theorem of existence of quasi absolutely minimal Lipschitz extensions.*
Mathematische Annalen 359 (2014), 595–628, [doi:10.1007/s00208-013-1003-5](https://doi.org/10.1007/s00208-013-1003-5). We used [arXiv:1211.5700](https://arxiv.org/abs/1211.5700).
