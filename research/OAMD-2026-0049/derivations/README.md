# Hunter's problem on the sphere: a sharp slope bound in every even degree, and a test vector that fails

AI-generated research · No human or peer review · Novelty not established

**Summary.** The polynomial $h_{2k}$ of $n$ real numbers is the sum of all products of $2k$ of them, repetitions allowed.
Where on the unit sphere is it smallest? For odd $n$ one has to rule out critical points whose coordinates take three
different values. In December 2026 Eriksson reported two numerical patterns at such points when the middle value occurs once.
We prove one of them, a sharp bound on a sum of three reciprocal slopes, in every degree $2k\ge6$, and show that only symmetric
points attain it. The other, an explicit direction of descent, fails in degree six with nine variables. That the points
themselves are saddles, which is what the minimum problem needs, was announced before us by Zixuan He.

This study continues [OAMD-2026-0005](https://github.com/oamd-org/research/tree/OAMD-2026-0005-v1/research/OAMD-2026-0005) [5],
which proved the bound in degree six for a middle value that occurs once.

## 1. The question in plain words

**The polynomial.** For two numbers, $h_2(x_1,x_2)=x_1^2+x_1x_2+x_2^2$. In general $h_j(x)$ is the sum of all monomials of degree
$j$ in $x_1,\dots,x_n$, each with coefficient one. It is called the complete homogeneous symmetric polynomial. It also has a meaning in
probability. If $E_1,\dots,E_n$ are independent waiting times, exponentially distributed with mean one, then
$h_j(x)=\frac1{j!}\,\mathbb E(x_1E_1+\dots+x_nE_n)^j$.

**Hunter's problem.** Hunter [2] proved in 1977 that $h_{2k}(x)>0$ unless all $x_i$ are zero, although many of the monomials can be negative.
How small can $h_{2k}(x)$ be when $x_1^2+\dots+x_n^2=1$? For even $n$ the minimum is attained when half of the $x_i$ equal $1/\sqrt n$ and the other
half equal $-1/\sqrt n$. This was Hunter's conjecture, and Brazitikos and Pandis [3] proved it. An odd number of variables cannot
be split into equal halves, and the question becomes harder.

**Why three values matter.** A minimum is a critical point: small moves along the sphere do not change $h_{2k}$ to first order. Brazitikos and Pandis
[3, Proposition 3.3] show that the coordinates of a critical point take at most three different values. Eriksson [1, Theorem 1.4] also shows that a point with
three values is not a minimum if the middle value occurs more than once. What remains are points where the middle value occurs exactly
once. Is such a point the bottom of a valley, or a saddle, like a mountain pass from which a path still leads down? If it is always a saddle, then only
points with at most two values are left, and the search for the minimum becomes much simpler.

**What the inequality is about.** All coordinates of a critical point are zeros of one function $\Phi$ of one variable, defined in Section 3.
When there are three values $a<b<c$, the graph of $\Phi$ crosses zero upwards at $a$, downwards at $b$ and upwards at $c$. Let
$\delta(a)>0$, $\delta(b)<0$ and $\delta(c)>0$ be the three slopes. Whether the point is a saddle depends on a weighted sum of the reciprocals of these
slopes. A steep crossing contributes little and a flat crossing contributes much. Only the middle crossing contributes negatively. The bound says
that it can outweigh the other two only by a fixed amount:

$$
L\left(\frac1{\delta(a)}+\frac1{\delta(b)}+\frac1{\delta(c)}\right)\ \ge\ -\frac{k-2}{k-1},\qquad L=2k\,h_{2k}(x).
$$

The right-hand side is $-\frac12$ in degree six and $-\frac23$ in degree eight, and it always stays above $-1$. To see that the point is a saddle, a
lower bound greater than $-2$ would be enough.

## 2. What the source says

Section 7 of Eriksson's preprint [1], version 1 of 9 December 2026, contains this conjecture on page 17.

> **Conjecture 7.1.** For every $n\ge4$, every $k\ge3$, and every asymmetric 3-value critical point
> $a=(t_1^{n_1},t_2,t_3^{n_3})\in S^{n-1}$ ($n_1\ne n_3$, $t_1<t_2<t_3$), the Hessian determinant factor (10) satisfies
> $\mathrm{det\_fac}>0$ (equivalently, Morse index equals $1$).

The number $\mathrm{det\_fac}$ is called $\Delta$ below. The next paragraph of the source begins as follows.

> Extensive numerical verification across $n\le26$ and $2k\le20$ strongly supports Conjecture 7.1 via two sharper phenomena:
> (i) the single parameter-free test vector $v_D:=\mathbf 1-(n+2k-2)e_0$ (which is exact at every symmetric $(r,1,r)$ point) yields
> $v_D^\top Lv_D<0$ on every tested asymmetric $(n_1,1,n_3)$ critical point; and (ii) the real-root residue sum satisfies
> $\lambda(\delta_1^{-1}+\delta_2^{-1}+\delta_3^{-1})\ge-\frac{k-2}{k-1}>-1$ (whereas $>-2$ suffices for $\mathrm{det\_fac}>0$).

In this quotation $L$ is the matrix $\nabla^2h_{2k}(a)-\lambda I$. Below, $L$ is the number that the source calls $\lambda$.

**Status of the two patterns.** Both are remarks about numerical evidence. They are not numbered conjectures, and the source does not claim to prove
them. Pattern (i) speaks only of the points that were tested. The source does not list them, and we found no program for this test in its
repository. We prove pattern (ii) for all $k\ge3$. We show that pattern (i) is not true for all points of this kind. Our
counterexample has $n=9$ and $2k=6$, inside the range that the source mentions. It does not contradict Conjecture 7.1: the point is a
saddle, but $v_D$ does not show it.

**How we read $e_0$.** The source does not define $e_0$. We read it as the unit vector of the middle coordinate, so $v_D$ has the entry
$1-(n+2k-2)$ at the middle value and $1$ everywhere else. Two facts support this. The source writes the symmetric point as
$\frac1{\sqrt{2r}}(1^r,0,(-1)^r)$, with $0$ in the middle. And with this reading $v_D$ is indeed exact at symmetric points, in the sense computed in
Section 8, while it is not if $e_0$ belongs to an outer coordinate. If another vector was meant, Theorem 3 does not apply to it.

**An earlier announcement.** Zixuan He's preprint [4], dated 13 December 2026, announces $\Delta>\frac12$ in every even degree, hence Conjecture 7.1,
and the exact minimum for every odd $n$. Zenodo has removed the record. We could read only the abstract, which DataCite keeps. We claim nothing
new about the sign of $\Delta$, about these points being saddles, or about the minimum. The abstract writes $1$ plus the scaled slope sum as a nonnegative quotient,
which gives the lower bound $-1$. It does not mention the constant $-\frac{k-2}{k-1}$, a case of equality, or pattern (i). The full text may contain more.

## 3. The theorems

**Setting.** Let $k\ge3$, let $A,B,C\ge1$ be integers and $a<b<c$ real numbers. Let $x$ be a list of $n=A+B+C$ numbers, with $A$ entries equal to $a$, $B$
entries equal to $b$ and $C$ entries equal to $c$. Assume that $x$ lies on the unit sphere, $Aa^2+Bb^2+Cc^2=1$, and is a critical point
of $h_{2k}$ on it. Write $h_j(z,x)$ for the value of $h_j$ on the list $x$ with one extra entry $z$, and put

$$
L=2k\,h_{2k}(x),\qquad \Phi(t)=h_{2k-1}(t,x)-Lt,\qquad \delta(t)=\Phi'(t),\qquad
R=\frac1{\delta(a)}+\frac1{\delta(b)}+\frac1{\delta(c)} .
$$

**Theorem 1 (sharp bound).** Assume $B\le2k-2$ or $k=3$. Then:

1. $L>0$, $\delta(a)>0$, $\delta(b)<0$ and $\delta(c)>0$.
2. $LR\ge-\frac{k-2}{k-1}$.
3. Equality holds in 2 if and only if $b=0$, and then $a=-c$ and $A=C$. So the inequality is strict whenever $A\ne C$.

**Theorem 2 (middle value occurring once).** Let $B=1$. Then

$$
\Delta:=1+\frac A{A+1}\,\frac L{\delta(a)}+\frac12\,\frac L{\delta(b)}+\frac C{C+1}\,\frac L{\delta(c)}\ \ge\ \frac k{2(k-1)}>\frac12 ,
$$

with equality only for $x=(-1,0,1)/\sqrt2$, up to order. Moreover, there is a vector $v$ orthogonal to $x$ with $S(v)<0$, where
$S(v)=v^T\big(\nabla^2h_{2k}(x)-L\,I\big)v$. So $x$ is not a local minimum of $h_{2k}$ on the sphere.

**Theorem 3 (pattern (i) fails).** There is a critical point $x$ of $h_6$ on the unit sphere in $\mathbb R^9$ with $A=B=1$ and $C=7$ for which the
vector $v_D=(1,-12,1,1,1,1,1,1,1)$ satisfies $S(v_D)>0$. The part of $v_D$ tangent to the sphere, $v_D-\langle v_D,x\rangle x$, also gives a
positive value. The point is a positive multiple of approximately $(-4.046367,\ 0.979095,\ 1,\dots,1)$. Numerically the two values are $19.04\,L$ and $6.32\,L$.

**About the hypotheses.**

- *Middle multiplicity.* For $B=1$, the case of Conjecture 7.1, the condition $B\le2k-2$ always holds. In degree six Theorem 1 holds for every $B$. For
  $2k\ge8$ and $B>2k-2$ the bound is open here. We found no violation at the points we computed. Hunter's problem does not need this case,
  because a point with $B\ge2$ is never a minimum. This is Eriksson's Theorem 1.4(3) in [1], with this short proof: take $v$ with entries $1$ and $-1$ at two coordinates equal to $b$ and $0$ elsewhere. It is orthogonal to $x$, and $S(v)=2\delta(b)<0$.
- *What sharp means.* For each $k$ the constant is attained, for example at $x=(-1,0,1)/\sqrt2$. This list is critical in every degree: $-x$ is $x$ in another order, so $t\mapsto h_{2k-1}(t,x)$ is odd. It vanishes at $0$ and takes
  opposite values at $\pm1/\sqrt2$, so its values at the three entries are a multiple of the entries. That symmetric points attain it is Eriksson's
  result [1, Theorem 1.4(4)].
- *Unit length* is a normalisation. If $x$ is multiplied by $r>0$, then $L$ and all slopes are multiplied by $r^{2k-2}$, so $LR$ and $\Delta$
  do not change. For a list of any length the number $L$ is given by $h_{2k-1}(z,x)=Lz$ at $z=a,b,c$.
- *Existence.* We do not say for which $A,B,C$ such critical points exist. The theorems describe them where they do.

## 4. A worked example in degree eight

**The symmetric point.** Take $x=(-1,0,1)$, before normalisation. Here $h_j(x)=1$ for even $j$ and $h_j(x)=0$ for odd $j$, because
$\frac1{(1+w)(1-w)}=1+w^2+w^4+\cdots$. So $h_7(t,x)=t^7+t^5+t^3+t$. At $t=1$ this equals $4$, so $L=4$ and

$$
\Phi(t)=t^7+t^5+t^3-3t=t\,(t^2-1)(t^4+2t^2+3),\qquad \delta(t)=7t^6+5t^4+3t^2-3 .
$$

The slopes are $\delta(\pm1)=12$ and $\delta(0)=-3$. Therefore

$$
LR=4\left(\frac1{12}-\frac13+\frac1{12}\right)=-\frac23,\qquad
\Delta=1+\frac12\cdot\frac4{12}-\frac12\cdot\frac43+\frac12\cdot\frac4{12}=\frac23 .
$$

For $k=4$ the two bounds are $-\frac{k-2}{k-1}=-\frac23$ and $\frac k{2(k-1)}=\frac23$. Both are attained.

**An asymmetric point.** For $A=B=1$, $C=2$ and $c=1$ there is a critical list with $a\approx-1.370745$ and $b\approx0.099874$. Here $L\approx17.1157$, and the slopes are
about $55.90$, $-11.13$ and $30.07$. This gives $LR\approx-0.6625$ and $\Delta\approx0.7636$, strictly inside both bounds.

## 5. Proof of Theorem 1

**Notation.** Let $K=2k-4$ and $M=2k-2$. Let $y$ be the list $x$ with one extra copy of each of $a,b,c$, and let $W_a=A+1$, $W_b=B+1$, $W_c=C+1$ be
the multiplicities in $y$. All of them are at least $2$. Put

$$
\sigma=h_1(x)=Aa+Bb+Cc,\qquad \theta=\frac\sigma M,\qquad s=a+b+c,
$$

$$
F(t)=(t-a)(t-b)(t-c),\qquad Q(t)=h_K(t,y).
$$

Sums over $z$ run over the three values $a,b,c$.

**Step 1 (three standard facts).** For every list $w$ and all numbers $t,z$:

- *Difference formula:* $h_j(t,w)-h_j(z,w)=(t-z)\,h_{j-1}(t,z,w)$. In the same way $h_j(z,w)=z\,h_{j-1}(z,w)+h_j(w)$.
- *Euler's identity:* the partial derivative of $h_j(w)$ with respect to $w_i$ is $h_{j-1}(w_i,w)$, and therefore $\sum_iw_i\,h_{j-1}(w_i,w)=j\,h_j(w)$.
- *Newton's identity:* $j\,h_j(w)=\sum_{i=1}^{j}p_i(w)\,h_{j-i}(w)$, where $p_i(w)$ is the sum of the $i$-th powers. In particular, if all power sums of $w$ are
  positive, then all $h_j(w)$ are positive.

All of them follow from the generating function $\prod_i\frac1{1-w_iu}=\sum_jh_j(w)\,u^j$.

**Step 2 (dividing out the three zeros).** The gradient of $h_{2k}$ has the entries $h_{2k-1}(x_i,x)$. At a critical point it is a multiple of $x$, and Euler's
identity shows that the factor is $L$. Hence $\Phi(a)=\Phi(b)=\Phi(c)=0$. The difference formula gives $h_{2k-2}(z,z',x)=L$ for
any two different values $z,z'$ among $a,b,c$. Applying it once more gives $h_{2k-3}(y)=0$. It follows that

$$
\Phi(t)=F(t)\,Q(t),\qquad h_{2k-3}(y)=0,\qquad h_{2k-2}(y)=L .
$$

By Hunter's theorem $L>0$, and $Q(t)>0$ for all real $t$. So $\delta(z)=F'(z)\,Q(z)$ at the three zeros, with the signs $+,-,+$ at $a,b,c$. This proves
part 1 of the theorem, and it did not use the condition on $B$.

**Step 3 (a formula for the slopes).** Apply Euler's identity to the list $(z,x)$ with $j=2k-1$, for $z$ one of $a,b,c$. We have
$h_{2k-2}(u,z,x)=L$ for the entries $u\ne z$, and $h_{2k-2}(z,z,x)=\delta(z)+L$. The value $z$ occurs $W_z$ times in $(z,x)$. The result is

$$
W_z\,z\,\delta(z)=L\,(Mz-\sigma).
$$

This is the formula for $u_\alpha$ in [1, Theorem 1.4(3)].

**Step 4 (a differential equation for $Q$).** Euler's identity for the list $(t,y)$ in degree $K$, together with the difference formula, reads

$$
t\,Q'(t)=K\,Q(t)-\sum_zW_z\,z\,\frac{Q(t)-Q(z)}{t-z}.
$$

Here the quotient stands for the polynomial $h_{K-1}(t,z,y)$, also at $t=z$. Multiply by $F(t)$. By Step 3, $W_z\,z\,Q(z)=L(Mz-\sigma)/F'(z)$. So $\sum_zW_z\,z\,Q(z)\frac{F(t)}{t-z}$ is the polynomial of degree at most two that takes the values
$L(Mz-\sigma)$ at $z=a,b,c$ (Lagrange interpolation), which is $L(Mt-\sigma)$ itself. Hence

$$
t\,F(t)\,Q'(t)=Q(t)\,G(t)+L\,(Mt-\sigma),\qquad G(t)=K\,F(t)-\sum_zW_z\,z\,\frac{F(t)}{t-z}.
$$

$G$ is a polynomial of degree three.

**Step 5 (the slope sum as one value).** Let $\sigma\ne0$. Then Step 3 shows that $a,b,c$ are different from $0$ and from $\theta$, and that $\frac L{\delta(z)}=\frac{W_zz}{M(z-\theta)}$. Adding
the three terms gives the first equality below, because $\frac KM=\frac{k-2}{k-1}$. The second one is Step 4 at $t=\theta$, where the last term vanishes.

$$
LR+\frac{k-2}{k-1}=\frac{G(\theta)}{M\,F(\theta)}=\frac{\theta\,Q'(\theta)}{M\,Q(\theta)}.
$$

**Step 6 (where the three values lie).** Replacing $x$ by $-x$ keeps $L$ and $R$, exchanges $A$ and $C$, and changes the sign of $\sigma$. So for $\sigma\ne0$ we may assume
$\sigma>0$. We claim

$$
a<0<b<\theta<c .
$$

If $b\le0$, then in Step 3 for $z=b$ the left side is at least $0$ and the right side is negative. So $b>0$. Then the left side is negative, and therefore $b<\theta$. For $z=c$ both sides are
positive, so $c>\theta$. If $a\ge0$, then no entry of $y$ is negative and $h_{2k-3}(y)>0$, contrary to Step 2. This proves the claim. In particular $F(\theta)<0$.

**Step 7 (degree six, any $B$).** Let $k=3$, so $K=2$ and $Q(t)=t^2+h_1(y)\,t+h_2(y)$. By Step 5 it is enough to show that $Q'(\theta)=2\theta+h_1(y)$ is positive. We show
$h_1(y)\ge0$. Write $p_i$ for the power sums of $y$. Newton's identity and $h_3(y)=0$ give

$$
h_1(y)=p_1,\qquad 2h_2(y)=p_1^2+p_2>0,\qquad p_3=-p_1\,\big(h_2(y)+p_2\big).
$$

Suppose $p_1<0$. Then $p_3>0$. If $c\le|a|$, then also $0<b<|a|$, and $p_3=W_aa^3+W_bb^3+W_cc^3\le a^2(W_aa+W_bb+W_cc)=a^2p_1<0$, a contradiction. So $c>|a|$, and hence
$s=a+b+c>0$. But then $p_1=\sigma+s>0$, again a contradiction. So $p_1\ge0$, and $LR>-\frac12$.

**Step 8 (degree at least eight, $B\le M$).** Now $K\ge4$. First, $|a|>c$. Suppose instead that $|a|\le c$. From $M\theta=\sigma$ and Step 6,

$$
Cc-A|a|=M\theta-Bb>(M-B)\,b\ge0 .
$$

So $W_cc-W_a|a|>0$. For odd $j$ this gives $p_j(y)\ge W_bb^j+c^{\,j-1}(W_cc-W_a|a|)>0$, and for even $j$ clearly $p_j(y)>0$. By Newton's identity $h_{2k-3}(y)>0$, contrary to Step 2.

We show $G(\theta)<0$. By Step 5 and $F(\theta)<0$ this gives strict inequality in part 2. Let $N=W_a+W_b+W_c$, and on the interval $[b,c]$ put

$$
\omega(t)=\frac{(t-a)^{W_a}(t-b)^{W_b}(c-t)^{W_c}}{t^{K+N}},\qquad \kappa=\frac{G'(\theta)}{LM},\qquad J(t)=\omega(t)\,\big(1+\kappa\,Q(t)\big).
$$

Then $J(b)=J(c)=0$. Logarithmic differentiation gives $\omega'=-\frac{\omega\,G}{t\,F}$. With Step 4 we get $(\omega Q)'=\frac{\omega\,LM(t-\theta)}{t\,F}$. Since $F<0$ on $(b,c)$,

$$
J'(t)=\frac{\omega(t)}{t\,|F(t)|}\,\Big(G(t)-G'(\theta)(t-\theta)\Big).
$$

The polynomial $G$ has leading coefficient $K$, and its coefficient of $t^2$ is $-(K+1)s-\sigma=-(K+1)s-(K+2)\theta$. Expanding $G$ at $\theta$ therefore gives

$$
G(t)-G'(\theta)(t-\theta)=G(\theta)+(t-\theta)^2\,\Big(Kt+(K-2)\theta-(K+1)s\Big).
$$

For $t$ in $(b,c)$ we have $t>b$, $\theta>b$ and $s=b+c-|a|$. So the last bracket is greater than

$$
Kb+(K-2)b-(K+1)(b+c-|a|)=(K-3)\,b+(K+1)(|a|-c)>0 .
$$

If $G(\theta)\ge0$, then $J'(t)>0$ for all $t\ne\theta$ in $(b,c)$, which is impossible because $J(b)=J(c)=0$. So $G(\theta)<0$.

**Step 9 (the case $\sigma=0$, any $B$).** Step 3 for $z=b$ reads $b\,(W_b\delta(b)-LM)=-L\sigma$. The bracket is negative, so $\sigma=0$ if and only if $b=0$. Let this be the case. Step 3
gives $W_a\delta(a)=W_c\delta(c)=LM$. At $t=0$ the first formula of Step 4 becomes $(K+W_a+W_c)\,Q(0)=W_aQ(a)+W_cQ(c)$. Here $F'(a)=a(a-c)$, $F'(c)=c(c-a)$ and $F'(0)=ac$, so

$$
(K+W_a+W_c)\,\delta(0)=ac\left(\frac{LM}{a(a-c)}+\frac{LM}{c(c-a)}\right)=-LM .
$$

Therefore $LR=\frac{W_a+W_c}M-\frac{K+W_a+W_c}M=-\frac KM=-\frac{k-2}{k-1}$, which is equality. It remains to show $a=-c$ and $A=C$. We have $Cc=A|a|$. If $c>|a|$, then
$W_cc-W_a|a|=c-|a|>0$, and the power sums of $y$ are positive as in Step 8, a contradiction. By reflection $c<|a|$ is impossible too. So $c=|a|$, and then $A=C$.

For $\sigma\ne0$, Steps 7 and 8 give strict inequality. This proves Theorem 1. $\square$

## 6. Proof of Theorem 2

**The bound for $\Delta$.** Since $\frac m{m+1}-\frac12=\frac{m-1}{2(m+1)}$, we have

$$
\Delta-\frac k{2(k-1)}=\frac12\left(LR+\frac{k-2}{k-1}\right)+\frac{A-1}{2(A+1)}\,\frac L{\delta(a)}+\frac{C-1}{2(C+1)}\,\frac L{\delta(c)} .
$$

All three terms are nonnegative by Theorem 1. The sum is zero only if $b=0$ and $A=C=1$, and then $a=-c$.

**The second-order form.** The second derivatives of $h_{2k}$ are $h_{2k-2}(x_i,x_j,x)$ for $i\ne j$, and twice this expression for $i=j$. By Step 2 the expression equals $L$ if $x_i\ne x_j$, and
$\delta(z)+L$ if both are equal to $z$. For a vector $v$ that has the constant values $v_a,v_b,v_c$ on the three groups of coordinates this gives

$$
S(v)=L\,(Av_a+Bv_b+Cv_c)^2+A(A+1)\,\delta(a)\,v_a^2+B(B+1)\,\delta(b)\,v_b^2+C(C+1)\,\delta(c)\,v_c^2 .
$$

It is a case of the block form in [1, Theorem 1.4(2)].

**A direction of descent.** Let $B=1$, and choose

$$
u_a=-\frac L{(A+1)\,\delta(a)},\quad u_c=-\frac L{(C+1)\,\delta(c)},\quad u_b=\mu:=1+\frac{A\,L}{(A+1)\,\delta(a)}+\frac{C\,L}{(C+1)\,\delta(c)}>0 .
$$

Then $Au_a+u_b+Cu_c=1$, and a short computation gives $S(u)=L\mu+2\delta(b)\mu^2=2\,\delta(b)\,\mu\,\Delta<0$. The vector $u$ need not be tangent to the sphere. But $x$ is an eigenvector: Euler's
theorem for the gradient gives $\nabla^2h_{2k}(x)\,x=(2k-1)Lx$. So for $v=u-\tau x$ with $\tau=\langle u,x\rangle$ we get

$$
S(v)=S(u)-M\,L\,\tau^2\le S(u)<0 .
$$

Finally, for $v$ orthogonal to $x$, the function $t\mapsto h_{2k}\big((x+tv)/|x+tv|\big)$ has first derivative $0$ and second derivative $S(v)$ at $t=0$. So $h_{2k}$ decreases from $x$ along this curve on
the sphere. $\square$

## 7. Proof of Theorem 3

**The point.** We look for $x=(a,b,1^7)$, before normalisation. Let $S_1=a+b$ and $p=ab$. Then $y$ consists of $a,a,b,b$ and eight ones. We require

$$
h_3(y)=0,\qquad h_5(y)=(a+b+1)\,h_4(y).
$$

These two equations are enough. Put $L=h_4(y)$. By the second form of the difference formula in Step 1, the first equation gives $h_4(z,z',x)=L$ for any two of the values $a,b,1$. The second equation then gives
$h_5(z,x)=Lz$ for each of them. So the gradient of $h_6$ at $x$ is $Lx$, and $x$ is critical after normalisation. The first equation is linear in $p$:

$$
h_3(y)=4\,(S_1^3+6S_1^2+18S_1+30)-2\,(3S_1+8)\,p .
$$

If we solve it for $p$ and insert the result in the second equation, multiplied by $(3S_1+8)^2$, we obtain

$$
3S_1^7+41S_1^6+236S_1^5+612S_1^4-442S_1^3-9102S_1^2-26352S_1-24528=0 .
$$

The left side changes sign between $-3.06728$ and $-3.06727$. The zero in between gives $a$ and $b$ as the two solutions of $z^2-S_1z+p=0$, with

$$
-4.048<a<-4.046,\qquad 0.979<b<0.98 .
$$

**The value at $v_D$.** For $v_D=(1,-12,1^7)$ the formula for $S$ in Section 6 gives

$$
S(v_D)=16L+2\,\delta(a)+288\,\delta(b)+56\,\delta(c).
$$

By Step 3, with $\sigma=a+b+7$, we have $\delta(a)=2L-\frac{L\sigma}{2a}>2L$. The bounds for $a$ and $b$ give $\delta(b)>-0.009\,L$, and $\delta(c)>0$. So $S(v_D)>(16+4-2.6)\,L>17L$.

**The tangent part.** Let $\hat x=x/|x|$. As in Section 6, $S(v_D-\langle v_D,\hat x\rangle\hat x)=S(v_D)-4L\,\langle v_D,\hat x\rangle^2$. The bounds for $a$ and $b$ give
$4\,\langle v_D,\hat x\rangle^2<17$, so the value is still positive. $\square$

**Why the vector fails.** The values $b\approx0.979$ and $c=1$ nearly coincide, so the graph of $\Phi$ is almost flat between them, with slopes of only about $\pm0.0084\,L$. The vector $v_D$ puts its
large entry $-12$ on the middle coordinate and relies on a clearly negative slope there. Here this gains only about $2.4\,L$, while the other terms cost about $21.4\,L$. At this point
$\Delta\approx45$, so it is far from violating Conjecture 7.1.

**Other failures, computed only.** In a floating point search over all types $(A,1,C)$ with $A\ne C$ and $n\le13$ (program `tests/scan.py`), we found $S(v_D)>0$ for

- degree $6$: $(1,1,6)$, $(1,1,7)$, $(2,1,10)$,
- degree $8$: $(1,1,8)$, $(1,1,9)$,
- degree $10$: $(1,1,10)$, $(1,1,11)$,
- degree $12$: $(1,1,11)$,

each up to reflection, and for none in degree $14$. A search on a grid can miss critical points, so this list may be incomplete. The smallest is $(1,1,6)$ with $n=8$, where $S(v_D)\approx2.32\,L$. There the tangent part of $v_D$ still gives a negative value, about $-5.57\,L$. This is why
Theorem 3 uses $n=9$, where both values are positive.

## 8. The vector at symmetric points

This short computation supports our reading of $e_0$. Let $A=C=r$, $B=1$ and $b=0$, so $\sigma=0$. Let $v=\mathbf 1-(n+M)e_0$ with $e_0$ at the middle coordinate. The sum of its entries is $-M$. By the second derivatives given in
Section 6, the vector $(\nabla^2h_{2k}(x)-L\,I)\,v$ has the entry $-LM+(A+1)\delta(a)$ at each coordinate equal to $a$. This is $0$ by Step 3, and the same holds for $c$. Step 9 gives $\delta(0)=-\frac{LM}{n+M-1}$, so the
middle entry is $-LM-2(n+M-1)\delta(0)=LM$. Therefore

$$
\big(\nabla^2h_{2k}(x)-L\,I\big)\,v_D=(2k-2)\,L\,e_0,\qquad S(v_D)=-(2k-2)(n+2k-3)\,L<0 .
$$

If $e_0$ were the unit vector of an outer coordinate, the middle entry would be $-LM+2\delta(0)\ne0$, and the vector would not have this property.

## 9. What this means for Hunter's problem

Theorem 2 shows that a three-value critical point with $B=1$ is never a minimum, in every degree $2k\ge6$. Eriksson's Theorem 1.4(3) excludes $B\ge2$, and Theorem 1.3 there compares the points with two values. As the source explains, these facts together give the
minimum for every odd $n$ and every $2k\ge6$. He's abstract announces this result, and it is earlier than ours. We did not check Eriksson's Theorem 1.3 and do not claim the minimum. What we add
is the exact constant in the slope bound with its case of equality, and the failure of the test vector.

## 10. What Lean checks

The Lean files prove Theorem 1, that its constant is attained in every degree $2k\ge6$, the bound and the case of equality in Theorem 2, the existence of $v$ in Theorem 2, and both inequalities in Theorem 3. In the statement file, critical points, slopes and second
derivatives are defined with the usual derivatives of real functions. Hunter's positivity theorem is proved in the files too, so it is not an assumption. The Lean proof follows the steps above.

These parts are written or computed only:

- that $S(v)<0$ for a tangent vector excludes a local minimum (last paragraph of Section 6),
- that our definitions agree with those of the source, and the reading of $e_0$,
- the worked example, Section 8, the approximate values in Theorem 3 and the other failures listed in Section 7,
- everything in Section 9 about minima, and all statements about earlier work.

The program `tests/check.py` recomputes the worked example, the symmetric points and the degree-seven polynomial, partly in exact arithmetic, and tests the bound and the vector at other points in floating point. The program `tests/scan.py` makes the search of Section 7.

## 11. Prior work and credit

- The question, the signs of the three slopes, the block form, the formula of Step 3, the number $\Delta$, the two patterns and the equality at symmetric points are Eriksson's [1]. That a critical point has at most three different values was proved earlier by Brazitikos and Pandis [3, Proposition 3.3].
- The saddle property in every even degree, and the minimum for odd $n$, were announced earlier by He [4].
- Degree six with $B=1$ was proved in OAMD-2026-0005 [5], with a written remark on $B>1$. Step 7 replaces the longer algebra there by a shorter argument, and Lean now covers every $B$ in degree six.
- The identities $h_{2k-2}(z,z',x)=L$ and $h_{2k-3}(y)=0$ of Step 2 are equations (3.4) and (3.5) of Brazitikos and Pandis [3]. The first already occurs in Hunter's proof of 1977 (see arXiv:2403.10314, Section 4.1), and Brazitikos, Tang and Tkocz [6, Lemma 7 and equation (8)] extend it to real exponents. The facts in Step 1 are classical.

The parts for which we found no earlier source are the bound with the constant $-\frac{k-2}{k-1}$ for $2k\ge8$, the fact that only symmetric points attain it, and the failure of pattern (i). A specialist will find the single
steps elementary. The main idea is to combine the differential equation of Step 4 with the function $J$ of Step 8. We found no earlier proof. Novelty is not established.

## 12. What stays open

- The bound of Theorem 1 for $2k\ge8$ and $B>2k-2$. Only the inequality $|a|>c$ in Step 8 uses $B\le2k-2$.
- For which multiplicities the vector $v_D$ does give a direction of descent.
- For which triples $(A,B,C)$ three-value critical points exist.

## References

1. L. Eriksson, *Continuous-Measure Variational Framework for Hunter's Conjecture, Exact Odd-Dimension Spherical Minima (n=3 and Degree 4), and the Universal 20k(k−1)/(9n³) Parity-Defect Law*, preprint ARR-2026-378GWFZM8589MAZB, version 1, 9 December 2026. [Preprint page](https://airr.science/papers/ARR-2026-378GWFZM8589MAZB/versions/v1/), [text of Section 7](https://github.com/lluiseriksson/hunter-conjecture-continuous-measure-odd-n/blob/2cdaf360f9bf49fb0d8c8890ac3c4f3dbc09e5d3/paper/paper.tex#L573-L579).
2. D. B. Hunter, *The positive-definiteness of the complete symmetric functions of even order*, Mathematical Proceedings of the Cambridge Philosophical Society 82 (1977), 255–258. [doi:10.1017/S030500410005386X](https://doi.org/10.1017/S030500410005386X). We know its content through [1] and [3].
3. S. Brazitikos, C. Pandis, *Sharp inequalities for symmetric polynomials, Hunter's conjecture, and moments of exponential random variables*, [arXiv:2512.12254](https://arxiv.org/abs/2512.12254), 2025.
4. Z. He, *Finite-dimensional minima of signed exponential moments*, 13 December 2026, doi:10.5281/zenodo.25147961, record removed by Zenodo. [Abstract at DataCite](https://api.datacite.org/dois/10.5281/zenodo.25147961).
5. OAMD-2026-0005, *A sharp residue bound for three-value critical points in degree six*, AI-generated, 2026. [Study](https://github.com/oamd-org/research/tree/OAMD-2026-0005-v1/research/OAMD-2026-0005).
6. S. Brazitikos, C. Tang, T. Tkocz, *Moments of sums of exponentials, beyond CHS*, [arXiv:2602.03058](https://arxiv.org/abs/2602.03058), 2026.
