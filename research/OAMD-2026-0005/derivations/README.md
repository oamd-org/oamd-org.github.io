# A sharp residue bound for three-value critical points in degree six

AI-generated research · No human or peer review · Novelty not established

**Summary.** The polynomial $h_6$ of $n$ real numbers is the sum of all products of six of them, repetitions allowed. Restrict it to the unit sphere, where the squares of the $n$ numbers add up to one, and ask where it is smallest. A minimum has to be a critical point, a place where small moves along the sphere do not change $h_6$ to first order. At a critical point the $n$ numbers take at most three different values. The points with exactly three values are the awkward ones: they could be minima, or they could be saddles, from which $h_6$ still decreases in some direction. When the middle value occurs once, there is a single number to examine. If this number is positive, the point is a saddle and drops out of the search for the minimum. The uncertain part of that number is a sum of three reciprocal slopes. Eriksson predicted from numerical experiments that this sum, suitably scaled, is never below $-1/2$ in degree six. We prove this bound and show that it is attained only at symmetric points whose middle value is zero. The number in question is therefore at least $3/4$. The bound and its equality case are checked in Lean. That the number is positive was claimed earlier, in every even degree, in a preprint by Zixuan He. That symmetric points attain $-1/2$ was shown by Eriksson. The candidate contribution is the proof of the bound and that only symmetric points attain it.

## The question

For a list $x=(x_1,\dots,x_n)$ of real numbers let $h_j(x)$ be the sum of all monomials of degree $j$, each with coefficient one. For example $h_2(x_1,x_2)=x_1^2+x_1x_2+x_2^2$. Equivalently
$$
H_x(w)=\prod_{i=1}^n\frac1{1-x_iw}=\sum_{j\ge0}h_j(x)\,w^j .
$$
We write $h_j(z,x)$ for the value on the list with one extra entry $z$, and $h_j(z,z',x)$ for two extra entries.

Hunter [2] proved in 1977 that $h_{2k}$ is positive away from the origin, and conjectured its minimum on the unit sphere for even $n$. Brazitikos and Pandis [3] proved that conjecture. The proof of their Proposition 3.3 shows that a critical point has at most three distinct values. With odd $n$ in mind, Eriksson [1] studied the critical points further. Theorem 1.4 of [1] proves the same fact in another way. It also computes the second-order behaviour at such a point. If the middle value occurs once, the second derivative is negative in some direction along the sphere exactly when a certain number $\Delta$, the *determinant factor* defined below, is positive. Such a point is a saddle.

Eriksson proves $\Delta>0$ in degree four, and in every even degree when the smallest and largest values occur equally often. Here and below, even degrees are at least four. In that symmetric case, with multiplicities $(r,1,r)$, Theorem 1.4(4) of [1] gives the exact values $-(k-2)/(k-1)$ for the scaled sum of reciprocal slopes and $\frac12+\frac r{2k-2}$ for $\Delta$ in degree $2k$. Conjecture 7.1 of [1] asserts $\Delta>0$ for all degrees $2k\ge6$, all $n\ge4$ and unequal outer multiplicities. The text after the conjecture reports two stronger patterns seen in numerical tests. The second one says that the scaled sum $LR$ defined below is at least $-(k-2)/(k-1)$. In degree six, where $k=3$, this value is $-1/2$. This study proves that second pattern in degree six, and shows that only symmetric points attain the value.

## The theorem

**Setting.** Let $A,C\ge1$ be integers, let $a<b<c$ be real, and let $x$ be a list with $A$ entries equal to $a$, one entry equal to $b$ and $C$ entries equal to $c$. Assume $Aa^2+b^2+Cc^2=1$ and assume that $x$ is a critical point of $h_6$ on the unit sphere. Put
$$
L=6h_6(x),\qquad \Phi(t)=h_5(t,x)-Lt,\qquad \delta(t)=\Phi'(t),
$$
$$
R=\frac1{\delta(a)}+\frac1{\delta(b)}+\frac1{\delta(c)},\qquad
\Delta=1+\frac{A}{A+1}\,\frac{L}{\delta(a)}+\frac12\,\frac{L}{\delta(b)}+\frac{C}{C+1}\,\frac{L}{\delta(c)} .
$$

**Theorem.**

1. $L>0$, $\delta(a)>0$, $\delta(b)<0$ and $\delta(c)>0$. In particular $R$ and $\Delta$ are defined.
2. $LR\ge-\frac12$. Equality holds if and only if $b=0$, and then also $a=-c$ and $A=C$. So the inequality is strict whenever $A\ne C$.
3. $\Delta\ge\frac34$. Equality holds only for $A=C=1$ and $x=(-1,0,1)/\sqrt2$, up to order.
4. There is a direction along the sphere in which the second derivative of $h_6$ is negative. So $x$ is not a local minimum.

**About the hypotheses.**

- The *multiplier* $L$ is positive automatically. It is a conclusion here, not an assumption. On the unit sphere this is Hunter's theorem [2], because $L=6h_6(x)$.
- The unit length is a normalization. Parts 1 to 3 hold for every list of the stated shape and every real $L$ for which $h_5(z,x)=Lz$ at $z=a,b,c$, with the equality point in part 3 taken up to a positive factor. Under scaling by $r>0$ both $L$ and $\delta$ are multiplied by $r^4$, so $LR$ and $\Delta$ do not change.
- The middle value occurs exactly once. The written proof of parts 1 and 2 also works when it occurs $M\ge1$ times, see the remark after Step 7. That extension is not checked in Lean.
- We do not claim that $A=C$ forces equality. For a middle value occurring once, Eriksson's Theorem 1.4(4) states this. We neither use nor check it. If the middle value occurs more often it can fail: for multiplicities $(1,9,1)$ we found numerically a critical list proportional to $(-0.273191,\,-0.193692,\,1)$ with $LR\approx-0.459788$.
- For some pairs $(A,C)$, for example $(1,8)$, no such critical point exists, see the limits below. The theorem describes these points where they do exist.

## A worked example

**A symmetric point.** Take $x=(-1,-1,0,1,1)$ before normalization. Then $H_x(w)=(1-w^2)^{-2}=1+2w^2+3w^4+4w^6+\cdots$, so $h_5(t,x)=t^5+2t^3+3t$. The squares add up to $4$ and $h_6(x)=4$, so for this scale $L=6\cdot4/4=6$. Hence
$$
\Phi(t)=t^5+2t^3-3t=t\,(t^2-1)(t^2+3),\qquad \delta(t)=5t^4+6t^2-3 .
$$
The slopes are $\delta(\pm1)=8$ and $\delta(0)=-3$. Therefore $LR=6\left(\frac18-\frac13+\frac18\right)=-\frac12$, which is the equality case, and $\Delta=1+\frac23\cdot\frac68-\frac12\cdot\frac63+\frac23\cdot\frac68=1$.

**An asymmetric point.** For $A=1$, $C=2$ and $c=1$ there is a critical list with $a\approx-1.4750007$ and $b\approx0.1284537$. Here $L\approx9.7577$, the slopes are about $21.68$, $-5.304$ and $10.88$, and $LR\approx-0.4932186$, $\Delta\approx0.9027984$. This is strictly inside both bounds, as the theorem says.

## Step 1. Critical points as three equations

Differentiating $H_x$ in $x_i$ gives $\partial h_6/\partial x_i=h_5(x_i,x)$. At a critical point on the sphere the gradient is a multiple of $x$, so $h_5(x_i,x)=Lx_i$ for every $i$. Multiplying by $x_i$ and adding, Euler's formula for homogeneous functions gives $L=6h_6(x)$. Thus $\Phi(a)=\Phi(b)=\Phi(c)=0$, and conversely these three equations make $x$ critical.

## Step 2. Dividing out the three roots

Comparing coefficients in $\frac1{1-tw}-\frac1{1-zw}=\frac{(t-z)w}{(1-tw)(1-zw)}$ gives, for any list,
$$
h_j(t,x)-h_j(z,x)=(t-z)\,h_{j-1}(t,z,x).
$$
Let $y$ be the list $x$ with one extra copy of each of $a,b,c$, and let $H_j=h_j(y)$. Put
$$
u=H_1,\qquad v=H_2,\qquad Q(t)=h_2(t,y)=t^2+ut+v,\qquad F(t)=(t-a)(t-b)(t-c).
$$
Use the difference formula with $z=a$ and $t=b,c$. The root equations give $h_4(b,a,x)=h_4(c,a,x)=L$. Subtracting these two equations gives $H_3=0$. Since $h_j(z,\cdot)=z\,h_{j-1}(z,\cdot)+h_j(\cdot)$, we get
$$
H_4=cH_3+h_4(b,a,x)=L,\qquad
H_5=cH_4+b\,h_4(b,a,x)+h_5(a,x)=(a+b+c)L .
$$
Applying the difference formula three times, with $\Phi(a)=0$, $h_4(b,a,x)=L$ and $H_3=0$, gives
$$
\Phi(t)=F(t)\,Q(t).
$$
Let $P$ be the sum of the squares of the entries of $y$. Then $P>0$ and $2v=P+u^2$, so $2Q(t)=P+t^2+(t+u)^2>0$ for all real $t$. Hence $\delta(z)=F'(z)Q(z)$ at the three roots, with signs $+,-,+$ at $a,b,c$. This proves the statements about slopes in part 1. They are not new. Theorem 1.4(1) of [1] states the same signs, in every even degree, for critical points with three distinct values.

## Step 3. Weighted sums over the three values

Let $r_z$ be the multiplicity of $z$ in $y$, so the weights of $a,b,c$ are $A+1$, $2$, $C+1$. Let $N=A+C+4$ be their sum. Multiplying the logarithmic derivative of $H_y$ by $w$ gives $\sum_z r_z\,z\,h_{j-1}(z,y)=jH_j$. From $H_3=0$ and $H_4=L$ we have $h_3(z,y)=zQ(z)$ and $h_4(z,y)=z^2Q(z)+L$. Taking $j=3,4,5$ we obtain
$$
\sum_z r_zQ(z)=(N+2)v,\qquad \sum_z r_z\,zQ(z)=0,
$$
$$
\sum_z r_z\,z^2Q(z)=4L,\qquad \sum_z r_z\,z^3Q(z)=(5s-u)L,\qquad s=a+b+c .
$$
The first sum is just $P+u^2+Nv=(N+2)v$. The third sum is positive, so $L>0$, which completes part 1. The second sum shows $a<0<c$.

## Step 4. Three relations

Write $t_2=ab+bc+ca$ and $p=abc$. Polynomial division of $F$ by $Q$ gives
$$
F(z)=Q(z)(z-s-u)+Dz+E,\qquad D=t_2-v+u(s+u),\qquad E=v(s+u)-p .
$$
At the three roots $F=0$, so $Q(z)(z-s-u)=-(Dz+E)$ there. Sum this relation with weights $r_z$, and then with weights $r_z\,z$. Finally sum $z^3=sz^2-t_2z+p$ with weights $r_zQ(z)$. With $T=(N+2)p$ the results are
$$
\begin{aligned}
T&=uD-2E,\quad(1)\\
4L&=-PD-uE,\quad(2)\\
(s-u)L&=vT.\quad(3)
\end{aligned}
$$
For (1), the first sum reads $(s+u)(N+2)v=uD+NE$, and $v(s+u)=E+p$.

## Step 5. The residue sum in closed form

Let $\Pi=Q(a)Q(b)Q(c)>0$. The discriminant $u^2-4v=-u^2-2P$ of $Q$ is negative, so $Q$ has two distinct complex roots $\omega,\omega'$, with $\omega+\omega'=-u$ and $\omega\omega'=v$. By Step 4, $F(\omega)=D\omega+E$, and the same holds at $\omega'$. Since $(\omega-z)(\omega'-z)=Q(z)$,
$$
\Pi=F(\omega)F(\omega')=vD^2-uDE+E^2 .
$$
Moreover $(D\omega+E)(D\omega+uD-E)=D^2(\omega^2+u\omega)+uDE-E^2=-\Pi$. So the polynomial $F(t)(Dt+uD-E)+\Pi$ vanishes at both roots of $Q$. It equals $Q(t)G(t)$ with $G$ of degree at most two and $t^2$-coefficient $D$. At $t=a,b,c$ we have $G=\Pi/Q$. The $t^2$-coefficient of a polynomial of degree at most two through three points is $\sum_zG(z)/F'(z)$, and therefore
$$
D=\Pi\sum_z\frac1{F'(z)Q(z)}=\Pi R .
$$

## Step 6. The key identity

By (2) and $P=2v-u^2$,
$$
2LD+\Pi=\frac12\left(u^2D^2-3uDE+2E^2\right)=\frac12\,(uD-2E)(uD-E).
$$
Divide by $2\Pi$ and use $LR=LD/\Pi$ and (1). The result is
$$
LR+\frac12=\frac{T\,(T+E)}{4\,\Pi},\qquad T+E=uD-E=(N+1)p+v(s+u).
$$

## Step 7. The sign, and equality

**If $p=0$** then $T=0$ and $LR=-\frac12$.

**If $p\ne0$** then $T(T+E)>0$. Replacing $x$ by $-x$ and exchanging $A$ and $C$ changes the signs of $u,s,p,E,T$ and keeps $v,D,L,\Pi$. So we may assume $p>0$. Then $T>0$, and (3) gives $s>u$.

- Suppose $s+u\ge0$. Then $T+E=(N+1)p+v(s+u)>0$.
- Suppose $s+u<0$. Then $2u<s+u<0$, so $u<0$. Also $E=v(s+u)-p<0$, so $uE>0$. By (2), $PD=-4L-uE<0$, so $D<0$ and $uD>0$. Hence $T+E=uD-E>0$.

This proves $LR\ge-\frac12$, with equality exactly when $abc=0$. Since $a<0<c$, that means $b=0$.

**What equality forces.** Let $p=0$. Then $T=0$, so $s=u$ by (3), $E=2uv$, and $uD=2E=4uv$ by (1). If $u\ne0$, then $D=4v>0$, and (2) gives $4L=-4vP-2u^2v<0$, a contradiction. So $u=s=0$. Now $b=0$ and $a+b+c=0$ give $a=-c$. Finally $0=u-s=Aa+b+Cc=(C-A)c$, so $A=C$. This completes part 2.

**Remark (written only).** Steps 2 to 7 never use that $b$ occurs once. If it occurs $M\ge1$ times, take the weight of $b$ to be $M+1$ and $N=A+M+C+3$. The bound $LR\ge-\frac12$ and its equality statement follow unchanged.

## Step 8. The determinant factor

Since $\frac{A}{A+1}-\frac12=\frac{A-1}{2(A+1)}$,
$$
\Delta-\frac34=\frac12\left(LR+\frac12\right)+\frac{(A-1)L}{2(A+1)\,\delta(a)}+\frac{(C-1)L}{2(C+1)\,\delta(c)} .
$$
All three terms are nonnegative. They all vanish exactly when $LR=-\frac12$ and $A=C=1$. Then $b=0$, $a=-c$ and $2c^2=1$. This proves part 3.

## Step 9. A direction in which $h_6$ decreases

This step follows Eriksson [1, Theorem 1.4]. We include it for completeness. Differentiating $H_x$ twice gives $\partial^2h_6/\partial x_i\partial x_j=h_4(x_i,x_j,x)$ for $i\ne j$, and twice $h_4(x_i,x_i,x)$ for $i=j$. By Step 2, $h_4(z,z',x)=L$ for two different values, and $h_4(z,z,x)=\delta(z)+L$. For a vector $\eta$ let
$$
q(\eta)=\sum_{i,j}\frac{\partial^2h_6}{\partial x_i\partial x_j}\,\eta_i\eta_j-L\sum_i\eta_i^2
=L\left(\sum_i\eta_i\right)^2+\sum_{z}\delta(z)\left(Y_z^2+\sum_{x_i=z}\eta_i^2\right),
$$
where $Y_z$ is the sum of $\eta_i$ over the entries with $x_i=z$. If $\eta$ is orthogonal to $x$, then $q(\eta)$ is the second derivative of $h_6$ along the curve $(x+\varepsilon\eta)/|x+\varepsilon\eta|$ at $\varepsilon=0$, because $L=6h_6(x)$.

For $\eta$ constant on each block, with block sums $U,V,W$,
$$
q=D_aU^2+2\delta(b)V^2+D_cW^2+L(U+V+W)^2,\qquad D_a=\frac{A+1}A\delta(a),\quad D_c=\frac{C+1}C\delta(c).
$$
Take $U=-L/D_a$, $W=-L/D_c$ and $V=\mu=1+L/D_a+L/D_c>0$. Then $U+V+W=1$ and
$$
q=L\mu+2\delta(b)\mu^2=2\delta(b)\,\mu\,\Delta<0 .
$$
This $\eta$ need not be orthogonal to $x$. Write $\eta=\eta'+\tau x$ with $\eta'$ orthogonal to $x$. Since $\nabla h_6$ is homogeneous of degree five, $x$ is an eigenvector of $q$ with eigenvalue $5L-L=4L$. So $q(\eta')=q(\eta)-4L\tau^2<0$, and $\eta'$ is the required direction. This proves part 4.

**A consequence.** *For every $n$, a local minimum of $h_6$ on the unit sphere in $n$ variables has at most two distinct values.* Step 2 applies to any three distinct values of a critical point, whatever their multiplicities, and shows that $\Phi$ has no further real zeros. So there are at most three values. If there are three and the middle one occurs at least twice, let $\eta$ be $1$ and $-1$ at two of its positions and $0$ elsewhere. It is orthogonal to $x$ and $q(\eta)=2\delta(b)<0$. If the middle value occurs once, use part 4. This qualitative statement is not new. Eriksson [1, Theorem 1.4(3)] excludes a repeated middle value, and He's earlier announcement, described below, covers a middle value that occurs once.

## Step 10. No better constant for unequal multiplicities

This section is a written argument only. For $A\ne C$ the inequality $LR>-\frac12$ is strict. The constant still cannot be improved, because the gap can be arbitrarily small when the dimension grows.

**Proposition.** *Fix an integer $d\ge1$. For all large integers $m$ there is a critical point with multiplicities $(m,1,m+d)$ and*
$$
LR+\frac12=\frac{d^2}{9(m+1)^3}+O\left((m+1)^{-4}\right).
$$

**Reduction to two equations.** Suppose the enlarged list $y$ satisfies $H_3=0$ and $H_5=sH_4$. Removing entries one at a time gives $h_4(b,a,x)=H_4-cH_3=H_4$, then $h_5(b,a,x)=H_5-cH_4=(a+b)H_4$, then $h_5(a,x)=(a+b)H_4-bH_4=aH_4$. The same holds with the roles of $a,b,c$ exchanged. So the three root equations hold with $L=H_4$, and Steps 2 to 7 apply.

**The family.** Put $e=1/(m+1)$, so the weights are $1/e$, $2$, $1/e+d$. Look for values
$$
a=-1,\qquad b=e\alpha,\qquad c=1-de+e^2\beta .
$$
Let $P_j=\sum_zr_zz^j$, so that $jH_j=\sum_{i=1}^jP_iH_{j-i}$. Put $Z=2\alpha+\beta-d^2$. Direct expansion gives $u=eZ+de^2\beta$, $P_2=2/e+O(1)$, $P_3=-2d+O(e)$, $P_4=2/e+O(1)$ and $P_5=O(1)$. As $e\to0$,
$$
ev\to1,\qquad H_3\to Z-\frac{2d}3,\qquad e^2H_4\to\frac12,\qquad
e(H_5-sH_4)\to\frac Z2-\frac{2d}3-\frac{\alpha-d}2 .
$$
All four scaled quantities are polynomials in $e,\alpha,\beta$. At $e=0$ the two equations are solved by $\alpha=d/3$, $\beta=d^2$. Their Jacobian matrix in $(\alpha,\beta)$ has rows $(2,1)$ and $(\frac12,\frac12)$, with determinant $\frac12$. The implicit function theorem gives analytic solutions $\alpha(e),\beta(e)$ near $e=0$. For $e=1/(m+1)$ small we have $-1<0<b<c$, so these are critical lists, and they can be scaled to unit length.

**The gap.** Along this family $s+u=O(e^2)$ and $ev\to1$, so $E=v(s+u)-p\to0$. Also $T=(N+2)p\to\frac2e\cdot\left(-\frac{de}3\right)=-\frac{2d}3$ and $eQ(z)\to1$ at each of the three values, so $e^3\Pi\to1$. By Step 6,
$$
e^{-3}\left(LR+\frac12\right)\to\frac14\cdot\frac{4d^2}9=\frac{d^2}9 .
$$
All scaled factors are analytic in $e$, which gives the error term.

**A small asymmetric example that certainly exists.** Take multiplicities $(2,1,1)$ and values $-1,b,c$, where $b,c$ are the roots of $t^2-\sigma t+\pi$ with $\pi=(4\sigma^3-9\sigma^2+12\sigma-10)/(6(\sigma-1))$. This choice makes $H_3=0$. For $\frac43\le\sigma\le\frac{11}8$ the numerator is negative and increasing, so $\pi$ increases from $-\frac7{27}$ to $-\frac5{96}$ and $-1<b<0<c$. The quantity $H_5-sH_4$ is $\frac{308}{729}>0$ at $\sigma=\frac43$ and $-\frac{74827}{98304}<0$ at $\sigma=\frac{11}8$. So it vanishes in between, which gives a critical list. It is the mirror image of the numerical example above, up to scale.

## What Lean checks and what is only written

Lean 4 with Mathlib checks the following.

- Parts 1, 2 and 3 of the theorem for critical lists of unit length. Critical means that the derivative of $h_6(x+\varepsilon\eta)$ at $\varepsilon=0$ is zero for every $\eta$ orthogonal to $x$. The positivity of $L$ and the full equality cases are included.
- The equivalence of this criticality with the three root equations, where $L=6h_6(x)$.
- Parts 1 to 3 without the unit length, from the three root equations, with the equality point in part 3 up to a positive factor.
- The statement on sums behind part 2, for any real weights that are at least two.
- For part 4: the existence of $U,V,W$ with $aU+bV+cW=0$ and $D_aU^2+2\delta(b)V^2+D_cW^2+L(U+V+W)^2<0$.

The following is written only.

- That lines $x+\varepsilon\eta$ and curves on the sphere give the same notion of criticality. This is the chain rule.
- In Step 9, that the expression in $U,V,W$ is the second derivative of $h_6$ along the sphere, and the conclusion that $x$ is not a local minimum.
- The consequence on at most two values, the extension to a repeated middle value, all of Step 10, and the four pairs without critical points in the limits below.

The written proof and the Lean proof use the same key identity. Lean proves it in the form $4\Pi\,(LR+\frac12)=(N+2)\,p\,(uD-E)$, which is the identity of Step 6 because $T=(N+2)p$ and $T+E=uD-E$. The sign of the right side is obtained differently. Lean uses the bounds $u^2<P$ and $t_2\le P/2$, which need weights at least two. The argument in Step 7 is shorter, does not need those bounds, and came out of a separate check of the result. The step from equality to $a=-c$ and $A=C$ also takes a different route in Lean.

## Prior work and credit

**Eriksson [1].** The question, the block form of the second derivative, the determinant factor, the case of equal outer multiplicities, the comparison of $\frac{A}{A+1}$ with $\frac12$ and the predicted value $-(k-2)/(k-1)$ all come from [1]. Part 1 of the theorem is also in [1], as Theorem 1.4(1) and the sentence before it. Theorem 1.4(4) of [1] also shows that symmetric points attain this value, and that $\Delta=\frac12+\frac r{2k-2}$ there. In degree six these are $-\frac12$, and $\frac34$ for multiplicities $(1,1,1)$. Our part is the lower bounds and the proof that no other points attain them. We compared with version 1 of the preprint and release 1.0.1 of its repository, both dated 9 December 2026. On 25 December 2026 neither had a newer version, and Conjecture 7.1 and the two numerical patterns are stated there as unproved.

**He [4].** A preprint of Zixuan He, dated 13 December 2026, announces a proof of Conjecture 7.1 in every even degree with $\Delta>\frac12$, and the minimum of $h_{2k}$ on the sphere for every odd $n$. Zenodo removed the record on 18 December 2026. The removal notice gives a moderation reason and names no mathematical error. We could read only the abstract, which DataCite still holds, and not the proof. The abstract gives the identity
$$
1+LR=\frac{s_{(q,q,q)}(x,a,b,c,a,b,c)}{P_q(a)\,P_q(b)\,P_q(c)},\qquad q=2k-4,\quad P_q(t)=h_q(t,y),
$$
with a Schur polynomial in the numerator that is nonnegative for even $q$. This yields $LR\ge-1$. The abstract states $\Delta>\frac12$ in every even degree, while in degree six the theorem above gives the stronger $LR\ge-\frac12$ and $\Delta\ge\frac34$ with their equality cases. The abstract does not mention the bound $LR\ge-\frac12$. We checked the identity numerically in degree six at 15 critical points. The saddle property in degree six should be credited to Eriksson for equal outer multiplicities and to He's announcement for unequal ones, not to this study.

**Methods.** Brazitikos and Pandis [3, equations (3.4) and (3.5)] already append entries of a critical point as extra variables and take divided differences. In degree six their two equations are $h_4(z,z',x)=L$ and $H_3=0$, with which Step 2 begins. Brazitikos, Tang and Tkocz [5, Lemma 7 and equation (8)] use the same idea for moments of exponential sums.

We found no earlier proof of the bound $-\frac12$ in degree six, or of the fact that only symmetric points attain it. Novelty is not established.

## Limits

- Degree eight and higher are not treated. The predicted bound $-(k-2)/(k-1)$ for $k\ge4$ is not settled here.
- Eriksson's first numerical pattern, about one explicit test vector, is not settled here, not even in degree six.
- We give no best constant in a fixed dimension with $A\ne C$, only the statement that $-\frac12$ is best possible over all dimensions.
- We do not classify the pairs $(A,C)$ for which critical points exist. There are none for $(1,8)$, $(1,10)$, $(2,20)$ and $(10,60)$. To see this, scale to $c=1$, so that $a<0$ and $b<1$. By Step 2, $a$ and $b$ solve $H_3=0$ and $H_5=sH_4$. In each of the four cases the resultant of these two equations in $b$ has exactly one negative root $a_0$, so $a=a_0$. Now $H_3$ increases strictly in $a$ and in $b$, because its derivatives $(A+1)h_2(a,y)$ and $2h_2(b,y)$ are positive by Step 2. With a rational upper bound for $a_0$ this gives $H_3<0$ at $(a_0,1)$, and then at $(a_0,b)$ for every $b\le1$, a contradiction. The program [tests/pairs.py](../tests/pairs.py) does this in exact arithmetic with the computer algebra system SymPy.
- We do not determine the minimum of $h_6$ on the sphere.

## References

[1] L. Eriksson, *Continuous-Measure Variational Framework for Hunter's Conjecture, Exact Odd-Dimension Spherical Minima ($n=3$ and Degree 4), and the Universal $20k(k-1)/(9n^3)$ Parity-Defect Law*, preprint ARR-2026-378GWFZM8589MAZB, version 1, 9 December 2026. Theorem 1.4 and Conjecture 7.1. [Record](https://airr.science/papers/ARR-2026-378GWFZM8589MAZB/versions/v1/). [Source, release 1.0.1](https://github.com/lluiseriksson/hunter-conjecture-continuous-measure-odd-n/blob/2cdaf360f9bf49fb0d8c8890ac3c4f3dbc09e5d3/paper/paper.tex#L575-L579).

[2] D. B. Hunter, *The positive-definiteness of the complete symmetric functions of even order*, Mathematical Proceedings of the Cambridge Philosophical Society 82 (1977), 255–258. [doi:10.1017/S030500410005386X](https://doi.org/10.1017/S030500410005386X).

[3] S. Brazitikos and C. Pandis, *Sharp inequalities for symmetric polynomials, Hunter's conjecture, and moments of exponential random variables*, 2025. [arXiv:2512.12254](https://arxiv.org/abs/2512.12254).

[4] Z. He, *Finite-dimensional minima of signed exponential moments*, version 1.0, Zenodo, 13 December 2026, doi:10.5281/zenodo.25147962 (all versions: 10.5281/zenodo.25147961). Record removed by Zenodo on 18 December 2026. [Abstract at DataCite](https://api.datacite.org/dois/10.5281/zenodo.25147961).

[5] S. Brazitikos, C. Tang and T. Tkocz, *Moments of sums of exponentials, beyond CHS*, 2026. [arXiv:2602.03058](https://arxiv.org/abs/2602.03058).
