# The sharp second Hankel bound for nonpositive α


**Summary.** An $\alpha$-convex function is an analytic function on the unit disk
satisfying a condition that mixes starlikeness and convexity, with $\alpha$ as the weight.
We determine the maximum of $|a_2a_4-a_3^2|$ for normalized
$\alpha$-convex functions throughout $\alpha\le0$. The answer is constant
from $-2$ to $0$, which follows easily from known results. Below $-2$, a single quadratic gives the answer.
The change at $-2$ has an analytic explanation. On the lower side one can
prescribe a whole disk map freely. For $-2<\alpha<0$ even its linear
coefficient faces an extra restriction.


We compare with the conjecture on page 12 of Bravo, Carrasco, Hernández
and Venegas, arXiv:2606.21574v2 (22 October 2026) [1]. We make no
assertion about other versions or other results of that work.

Let $f(z)=z+\sum_{n\ge2}a_nz^n$ be analytic on the unit disk and let
$M_\alpha$ require positive real part throughout the disk for
$$
J_\alpha=(1-\alpha)\frac{zf'}f+\alpha\left(1+\frac{zf''}{f'}\right).
$$
Away from the origin we require both denominators to be nonzero.
At zero use the removable value 1. The functions in $M_\alpha$ are the $\alpha$-convex functions.
For $\alpha=0$ they are the starlike functions, which map the disk one-to-one onto a region that contains, with each
point, the segment from that point to $0$. For $\alpha=1$ they are the convex functions, which map the disk one-to-one onto a convex region.
The number $a_2a_4-a_3^2$ is the determinant with rows $(a_2,a_3)$ and $(a_3,a_4)$. It is called the second Hankel determinant of $f$.

We show that for every $-2\le\alpha\le0$
$$
\max_{f\in M_\alpha}|a_2a_4-a_3^2|=1.
$$
This includes the three negative parameters where the proposed rational
formula has poles. At every other point of the *open* interval that
formula strictly overestimates the answer.


## The formula below $-2$

For $\alpha\le-2$ put $t=-1-\alpha\ge1$ and
$$
\begin{aligned}
 C&=3t^3(3t+2), & D&=C(2t+1)^2,\\
 L&=4t^2(2t+1)^2, & B&=2t^2(7t^2+4t-2),\\
 K&=(t+2)(7t^3-16t^2-28t-8),\\
 F&=B+L-2C=12t^3(t+1), & G&=K+B+L-C .
\end{aligned}
$$
Write $M(u)=C+Fu-Gu^2$. Set $u_*=1$ if $2G\le F$, and
$u_*=F/(2G)$ otherwise. The precise answer is
$$
\max_{f\in M_\alpha}|a_2a_4-a_3^2|=\frac{M(u_*)}{D}.
$$
At $\alpha=-2$ the formulas agree. At $\alpha=-3$ we have
$(C,F,G,D)=(192,288,192,4800)$, so the maximum is $1/16$ at $u_*=3/4$.
The result below $-2$ confirms the value proposed in [1] there.


## Why starlikeness applies


Write $P=zf'/f$. A zero of $f$ of multiplicity $m$ at a nonzero $z_0$
would give residue $(m-\alpha)z_0$ in $J_\alpha$, impossible here.
A zero of $f'$ away from such zeros likewise gives a pole for $\alpha<0$.
For $\alpha=0$ positivity of $\Re P$ already excludes those zeros.
Thus $P$ is analytic and nonvanishing with $P(0)=1$, and logarithmic
differentiation gives $J_\alpha=P+\alpha zP'/P$.

If $\Re P$ ever reached zero, take a point $z_0$ of smallest modulus
with this property, using compactness of a closed subdisk containing a zero.
Along the circle through it the real part has a minimum there, so
$\Re(i z_0P'(z_0))=0$. Hence $z_0P'(z_0)$ is real and $P(z_0)$ is purely
imaginary and nonzero. This forces $\Re J_\alpha(z_0)=0$, a contradiction.
This is the part of the classical starlikeness inclusion that we need.


## Coefficient bound


Set $w=(P-1)/(P+1)$. This is an analytic disk map with $w(0)=0$.
Replacing $f$ by $e^{-i\theta}f(e^{i\theta}z)$ preserves the class
and multiplies the determinant by $e^{4i\theta}$. Choose the rotation
so $w(z)=rz+bz^2+cz^3+\cdots$ with $0\le r\le1$.

There exist $|x|,|y|\le1$ with
$$
b=(1-r^2)x,\qquad c=(1-r^2)((1-|x|^2)y-rx^2).
$$
Indeed $g=w/z$ has modulus at most one by Schwarz's lemma. If $r=1$,
$g$ is constant. Otherwise $h=(g-r)/(z(1-rg))$ has modulus at most
one by the same lemma. Put $x=h(0)$. Schwarz–Pick at zero gives
$h'(0)=(1-|x|^2)y$ for some such $y$, also valid when $|x|=1$ since
then $h$ is constant. Expand $g=(r+zh)/(1+rzh)$.

From $P=1+2rz+2(b+r^2)z^2+2(c+2rb+r^3)z^3+\cdots$ and $zf'=Pf$
we obtain
$$
a_2=2r,\quad a_3=3r^2+b,\quad a_4=4r^3+\tfrac{10}3rb+\tfrac23 c.
$$
Thus the determinant before absolute values is
$$
-r^4+\tfrac23r^2 b-b^2+\tfrac43rc.
$$
With $v=|x|$, the triangle inequality after substitution bounds its modulus by
$$
r^4+(1-r^2)\left[\tfrac23 r^2v+(1+r^2/3)v^2+\tfrac43r(1-v^2)\right].
$$
The coefficient of $v^2$ in brackets is $(1-r)(3-r)/3\ge0$.
Replacing $v$ by one therefore gives $r^4+(1-r^2)(1+r^2)=1$.


## Attainment


The Koebe map $k(z)=z/(1-z)^2$ has $P=(1+z)/(1-z)$ and
$zP'/P=2z/(1-z^2)=(P-1/P)/2$. Consequently
$$
J_\alpha[k]=(1+\alpha/2)P-(\alpha/2)P^{-1}.
$$
Injectivity follows since $k(z)=k(v)$ implies $(z-v)(1-zv)=0$.
Both $P$ and its reciprocal have positive real part on the disk.
Their weights are nonnegative and sum to one throughout the closed
parameter interval. Hence $k\in M_\alpha$ and $|2\cdot4-3^2|=1$.


## Comparison with the proposed formula


The proposed answer dominates $|N_+(\alpha,u)/D(\alpha)|$ for all
$0\le u\le1$, with
$$
\begin{aligned}
N_+&=-4(13\alpha^2+10\alpha+1)u^2
 +4(\alpha+1)^2(4\alpha^2+7\alpha+1)u-3(\alpha+1)^3(3\alpha+1),\\
D&=3(\alpha+1)^3(2\alpha+1)^2(3\alpha+1).
\end{aligned}
$$
For clarity, the other numerator is
$$
N_-=4\alpha(7\alpha^3+24\alpha^2+15\alpha+2)u^2
-12\alpha(\alpha+1)^3u-3(\alpha+1)^3(3\alpha+1).
$$
Both absolute ratios attain maxima by continuity on the compact
interval whenever $D\ne0$. The proposed value is the larger of these
two maxima.

For $-1<\alpha<0$, omitting $-1/2,-1/3$, take $u=0$. The absolute
ratio is $1/(2\alpha+1)^2>1$, already 4 at $\alpha=-1/4$.
For $-2<\alpha<-1$ take $u=1$ and write $t=-1-\alpha\in(0,1)$.
Then $D=3t^3(2t+1)^2(3t+2)>0$ and
$$
N_+(\alpha,1)+D=-(1-t)(16+80t+140t^2+136t^3+96t^4+36t^5)<0.
$$
Thus the same strict comparison holds. No optimization of the second
branch is needed. This disproves the claimed equality on the indicated
set. It does not disprove a loose upper bound there.

The Schur data used above parametrize the Cayley transform of $P$.
The source instead starts with the transform of $J_\alpha$. Maximizing over
disk maps for that transform needs a separate realizability argument.
Kazantsev [6, Sect. 1] excludes the quadratic input below. Write
$E=(J_\alpha-1)/(J_\alpha+1)$. If $w=c z^n+O(z^{n+1})$, then
$E=(1+n\alpha)c z^n+O(z^{n+1})$ with $|c|\le1$ by Schwarz's lemma.
Thus $|E'(0)|<1$ on $-2<\alpha<0$. On $-1<\alpha<0$, $E'(0)=0$
also forces $w'(0)=0$ and $|E''(0)/2|\le |1+2\alpha|<1$. The
choices $u=1$ and $u=0,x=1$ in the respective tests cannot occur.


## What must still be proved

When $\alpha<-2$ the coefficient obstruction disappears. For $\alpha\ge0$ every eligible
input is known to occur [4, p. 39, citing 13]. Following the image question
in [6], we show that the same holds here. This is a short consequence of classical
theorems, as the section on sources explains. We give a direct proof, which is
the one that Lean checks. We then compute the
determinant in its Schur parameters, optimize over the complex disks,
and give a maximizing input. The image assertion here concerns only this strict range.


## Inverting the differential expression

Fix $\alpha<-2$ and set $\lambda=-1/\alpha\in(0,1/2)$.
Take any analytic map $E$ from the open disk into itself fixing zero,
and put $Y=(1+E)/(1-E)$. Thus $Y(0)=1$ and $\Re Y>0$.
To achieve $J_\alpha=Y$, put $Q=1/P$. The differential equation is
$$
 zQ'=\lambda(YQ-1),\qquad Q(0)=1 .
$$
Choose an analytic primitive $B_0$ of $\lambda(Y-1)/z$ with
$B_0(0)=0$. The quotient has a removable singularity. Write
$e^{-B_0}=1+\sum_{k\ge1}d_kz^k$. Set
$$
 R=1-\sum_{k\ge1}\frac{\lambda d_k}{k-\lambda}z^k,
 \qquad Q=e^{B_0}R .
$$
The multipliers are bounded by one, so $R$ is analytic throughout
the disk. By coefficients $zR'=\lambda(R-e^{-B_0})$. Differentiating
the product gives the equation above.


## Why the reciprocal has no poles

Suppose $\Re Q$ first reaches zero at $z_0$ of smallest modulus. The same
angular minimum argument as in the starlike argument makes $z_0Q'(z_0)$ real.
If $Q(z_0)=i b$, the imaginary part of the equation gives
$0=\lambda b\Re Y(z_0)$. Thus $Q(z_0)=0$ and $z_0Q'(z_0)=-\lambda$.
Define
$$
 V(\zeta)=\frac{1-Q(z_0\zeta)}{1+Q(z_0\zeta)} .
$$
The denominator cannot vanish on the closed unit disk, where the
real part of $Q(z_0\zeta)$ is nonnegative. The map extends across that
disk, satisfies $|V|\le1$ there, and $V(0)=0$, $V(1)=1$.
Schwarz's lemma gives $\Re V(s)\le s$ for $0<s<1$. Hence
$$
 2\lambda=V'(1)=\lim_{s\uparrow1}\frac{1-\Re V(s)}{1-s}\ge1 ,
$$
a contradiction. It follows that $\Re Q>0$ everywhere.

This step is a case of a known theorem of Miller and Mocanu [15, Theorem 2.3b], with
$\psi(q,s;z)=s-\lambda Y(z)q+\lambda$ and the comparison function $(1+z)/(1-z)$. At its boundary value
$i\rho$ the theorem asks that $\psi\ne0$ for $s=-m(1+\rho^2)/2$ and every $m\ge1$. For $\rho\ne0$ the imaginary
part of $\psi$ is $-\lambda\rho\,\Re Y(z)\ne0$. For $\rho=0$ we have $\psi=\lambda-m/2<0$, since $\lambda<1/2$.


## Reconstruction

Set $P=1/Q$ and
$$
 f(z)=z\exp\left(\int_0^z \frac{P(s)-1}{s}\,ds\right).
$$
The integrand extends across zero. A primitive exists on the disk.
Then $f'(0)=1$, $f$ has no other zero, and $zf'=Pf$ implies $f'$ never
vanishes. Substitution gives $J_\alpha=Y$. The strict inequality
$\alpha<-2$ was used above, to rule out a zero of $\Re Q$. At $-2$ we already have the Koebe witness.


## The determinant in the new disk variables

For $\alpha<-2$ expand $E=rz+bz^2+cz^3+\cdots$, again rotating
so $0\le r\le1$. Here $E$ is the Cayley transform of $J_\alpha$.
Writing $P=1+pz+qz^2+hz^3+\cdots$, compare the first three coefficients
in $J_\alpha=P+\alpha zP'/P=(1+E)/(1-E)$ to get
$$
\begin{aligned}
(1+\alpha)p&=2r,\\
(1+2\alpha)q&=2(r^2+b)+\alpha p^2,\\
(1+3\alpha)h&=2(r^3+2rb+c)+\alpha(3pq-p^3).
\end{aligned}
$$
From $zf'=Pf$ one gets $a_2=p$, $2a_3=q+p^2$ and $3a_4=h+pq+pa_3$.
Consequently $a_2a_4-a_3^2=ph/3-q^2/4-p^4/12$. Substitute the three
equations and collect terms with the notation of the theorem to obtain
$$
 D(a_2a_4-a_3^2)=Kr^4+Br^2b+Lrc-Cb^2 .
$$
With $u=r^2$, apply the Schur step from the starlike argument to $E$. Put
$$
 T=C+(L-C)u,\quad a=Ku^2,\quad d=Bu(1-u),\quad
 e=(1-u)T,\quad j=Lr(1-u).
$$
We seek the maximum over $|x|,|y|\le1$ of the modulus of
$$
 a+dx-ex^2+j(1-|x|^2)y .
$$
Here $d,e,j\ge0$ since $B,C,L>0$. For $x=-1$ this equals
$-M(u)$ before taking the modulus. Expanding at $x=1,-1$ gives
respectively $N_+,N_-$ in the comparison. Since $F>0$, direct maximization
of the quadratic $M$ gives the stated $u_*$. Each minus choice occurs
for $E=z(r-z)/(1-rz)$, which maps the disk into itself even at $r=1$
and has $b=r^2-1$, $c=r(r^2-1)$. The inverse gives the desired $f$.
It remains to prove the upper bound $M(u_*)$.


## The case $K\le0$

For $v=|x|$ the triangle bound is $-a+dv+ev^2+j(1-v^2)$.
Subtracting this from $M(u)$ leaves $(1-v)[d+(e-j)(1+v)]$.
The bracket is nonnegative at both ends of $-1\le v\le1$.
Indeed at $v=-1$ it is $d$, and at $v=1$ it is
$(1-u)[2C-2Lr+(B+2L-2C)r^2]$. The quadratic is positive because
$$
2C(B+2L-2C)-L^2=8t^4(31t^4+41t^3+3t^2-10t-2)>0.
$$
This proves the bound by linearity in $v$.


## The case $K>0$

Here $t>3$ since for $1\le t\le3$ one has
$7t^3-16t^2-28t-8\le5t^2-28t-8<0$. Hence
$2C-L=2t^2(t^2-2t-2)>0$ and $K+C-L=-4(3t^3+16t^2+16t+4)<0$.
Thus $T-Lr=(1-r)(C-(L-C)r)\ge0$ and $j\le e$.
At $u=0$ the modulus is at most $C=M(0)$, and at $u=1$ it is
$K<L-C<C$. Assume $0<u<1$, so $a,d,e>0$.


## From the unit circle to the closed disk

Write $s=\Re x$ and $w=|x|^2$. Direct expansion gives
$$
 P_0(s,w)=|a+dx-ex^2|^2=(a+ew)^2+d^2w+2d(a-ew)s-4aes^2 .
$$
Suppose $P_0(s,1)\le R^2$ for $-1\le s\le1$ with $R\ge0$.
The choices $s=0,-1$ give $R\ge a+e$ and $R\ge e+d-a$.
We claim $P_0(s,w)\le[R-e(1-w)]^2$. The difference is affine in
$w$ on $[s^2,1]$, so only $w=s^2$ remains. There we need
$|a+ds-es^2|\le R-e(1-s^2)$. The lower inequality follows from
$e-a-ds\le R$. The upper follows by writing
$$
 P_0(s,1)=(a+e+ds-2es^2)^2+(1-s^2)(d-2es)^2 .
$$
This proves the claim. Adding $j(1-w)y$ preserves the bound $R$
by the triangle inequality.


## Two circle estimates

For $-1\le s\le1$ use the two exact identities
$$
\begin{aligned}
 4ae[(a+e)^2(1+d^2/(4ae))-P_0(s,1)]&=[4aes+d(e-a)]^2,\\
 (e+d-a)^2-P_0(s,1)&=2(1+s)[d(e-a)-4ae+2ae(1+s)] .
\end{aligned}
$$
When $d(e-a)\ge4ae$, $e>a$ and the second identity gives
$R=e+d-a=M(u)$. Otherwise the first gives
$$
 R=V(u)=(a+e)\sqrt{1+\frac{B^2(1-u)}{4KT}} .
$$
At $d(e-a)=4ae$ both bounds are equal since the first square
vanishes at $s=-1$.


## Why complex phases cannot improve the answer

The larger circle estimate $V$ is decreasing on the interior.
Its first factor is positive and equals
$$
 a+e=C+(L-2C)u+(K+C-L)u^2.
$$
Both nonconstant coefficients are negative. Its second factor is
decreasing because $((1-u)/T)'=-L/T^2<0$. To compare with the
real choice, factor the transition condition as
$$
 d(e-a)-4ae = u(1-u)\left[B(e-a)-4KuT\right] .
$$
The bracket is a polynomial with value $BC>0$ at zero. If the
left side is negative, there is a point $v$ strictly between $0$
and $u$ where the bracket vanishes. At that point both estimates
coincide. Therefore
$$
 V(u)\le V(v)=M(v)\le M(u_*) .
$$
This controls all phases and completes the proof. There is no need
to assume uniqueness of the transition. The value at $-2$ follows
from the starlike argument, with $u_*=1$ giving the same answer.


## Formal correspondence

The declaration `OAMD.Complete.allNegative` gives the maximum
over actual Taylor coefficients for every $\alpha\le0$. The class
requires both displayed fractions to be defined away from zero.
The separate audit expands the hypotheses and piecewise expression.
It includes $\alpha=-3,-2,-1/2$.

In the `OAMD` namespace, `Joint.greatest` checks the complex
optimization. `Lift.taylorUpper` connects it to normalized analytic
functions, including arbitrary complex first coefficients.
`Inverse.realize` constructs the inverse for $\alpha<-2$.
`Complete.witness` proves analytic attainment.
`Schur.gap` checks the strict comparison where the proposed
formula is defined in $(-2,0)$. The explanation of the forbidden
endpoint choices in the comparison is a written observation.

## Sources and status


[1] V. Bravo, P. Carrasco, R. Hernández and O. Venegas.
*Sharp coefficient, logarithmic and Schwarzian estimates for $\alpha$-convex functions on the real line*. arXiv:2606.21574v2, pp. 1 and 12–13.

[2] S. Miller, P. Mocanu and M. Reade.
*All $\alpha$-convex functions are univalent and starlike*.
Proc. Amer. Math. Soc. 37 (1973), 553–554.

[3] A. Janteng, S. A. Halim and M. Darus.
*Hankel determinant for starlike and convex functions*.
Int. J. Math. Anal. 1 (2007), 619–625.

[4] S. S. Miller and P. T. Mocanu. Alpha-convex functions and derivatives
in the Nevanlinna class. Studia Univ. Babeș-Bolyai Math. 20 (1975), 35–40.

[5] J. H. Choi, Y. C. Kim and T. Sugawa. A general approach to the
Fekete–Szegö problem. J. Math. Soc. Japan 59 (2007), 707–727.

[6] A. V. Kazantsev. On Some “Collateral” Effects in the Alpha-convex Theory.
Lobachevskii J. Math. 39 (2018), 1367–1369.

Inclusion and the starlike estimate are classical [2,3]. Miller and Mocanu
[4, pp. 35–36] already use the Koebe rotations in $M_\alpha$ for $-2\le\alpha\le0$, and record that
functions in $M_\alpha$ are bounded when $|\alpha|>2$. These facts give the central maximum directly.
The maximum over $x$ and $y$ at a fixed radius is not new. In the notation of [5] it is
$\Omega(0,j,a,-e,d/2)$, and [5, Theorem 3.1] gives its value. For $0<r<1$ this is $M(u)$ if $K\le0$ or $d(e-a)\ge4ae$,
and at most $V(u)$ otherwise. The final optimization over the radius is separate.
The outer value was proposed in [1]. We prove the global bound and
analytic attainment.

The existence of the maximizing function below $-2$ is a short consequence of a theorem of
Marx and Strohhäcker, quoted in [14, p. 14]: if $\Re(zk'/k)>\frac12$ on the disk, then
$\Re(k/z)>\frac12$. Let $h$ be normalized with $zh'/h=Y$ and put $k=z(h/z)^{1/2}$. Then
$zk'/k=(1+Y)/2$, so $|(h/z)^{-1/2}-1|<1$. Now $e^{-B_0}=(h/z)^{-\lambda}$ is the power
$2\lambda<1$ of $(h/z)^{-1/2}$. The binomial series gives $|e^{-B_0}-1|<1$, and Schwarz's lemma
improves this to $|e^{-B_0}-1|\le|z|$. Since
$R(z)-1=-\lambda\int_0^1t^{-\lambda-1}(e^{-B_0(tz)}-1)\,dt$, it follows that
$|R-1|\le\frac{\lambda}{1-\lambda}|z|<1$. So $R$ and $Q$ have no zeros, which is all that the
reconstruction needs. We found no earlier statement of this consequence.

The classical bounds in [7] may give a shorter
route to the upper estimate, as discussed below. Priority remains uncertain.

AI-generated research. No human or peer review. Lean checks
formal statements. Novelty and exposition require separate assessment.

## What classical coefficient bounds already give

Numerical tests suggest that the upper estimate below $-2$ also follows
from known inequalities.
For an analytic disk map $E=rz+bz^2+cz^3+\cdots$ with $0\le r\le1$ and
$w=1-r^2$, two classical bounds, due to Carlson [12] and restated by
Zaprawa [7], are
$$
|b|\le w,\qquad |c|\le w-\frac{|b|^2}{1+r}.
$$
Now let $b$ and $c$ be any complex numbers satisfying these two bounds,
whether or not a disk map produces them. In our numerical tests the largest value of
$|Kr^4+Br^2b+Lrc-Cb^2|$ is still $M(u_*)$, for nine values of $t$
from $1.01$ to $50$. This is a numerical observation, not a proof. It
suggests that the upper estimate is a consequence of the classical bounds
and a finite-dimensional optimization. We claim no new inequality for disk maps.
Our proof above does not use this observation. The classical bounds
do not produce a function in $M_\alpha$ that reaches the value.
That is the purpose of the inverse construction.

## A formula shared with the positive range

Write $a=\alpha$ and set
$$
H(a)=2+15a+24a^2+7a^3,\qquad
R(a)=\frac{2(1+8a+3a^2)}{(1+3a)H(a)}.
$$
For $0<a\le1$ this expression is already in the literature as an upper
bound for $|a_2a_4-a_3^2|$. Shanmugam, Stephen and Babalola [8, p. 108]
quote it as a known sharp bound, crediting G. Shanmugam and B. A. Stephen, Second Hankel determinant for
$\alpha$-starlike functions, International Journal of Mathematical Sciences and Engineering Applications 6 (2012), no. 5.
Deekonda and Thoutreddy [9, Theorem 1] state it on
$0\le a\le1$, and Sokół and Thomas [10, Theorem 1] do so as well.
At order zero the cases listed in [10, Theorem 2] cover only $a\ge0$.
Sokół, Majumder, Haldar and Panja [11] quote these results. They
credit the bound to G. Shanmugam, B. A. Stephen and K. G. Subramanian,
Second Hankel determinant for certain classes of analytic functions,
Bonfring International Journal of Data Mining 2 (2012), 57–60. We did not
check either 2012 source for this edition.

For $a<-2$ use the coefficients of $M(u)$ defined above. Substituting
$t=-1-a$ gives $G=4aH(a)$. When $2G\ge F$ we have $F>0$ and
$G>0$, so completing the square gives
$$
u_*=\frac{F}{2G},\qquad
\frac{M(u_*)}{D}=\frac{C+F^2/(4G)}{D}=R(a).
$$
For instance, $a=-3$ gives $u_*=3/4$ and $R(-3)=1/16$.
When $2G<F$ the maximum is at $u=1$ and the formula does not apply.
At $a=-2$ it would give $1/10$, while the sharp value is $1$. The
positive range therefore supplies the expression, but neither the bound
nor its attainment below $-2$.

## Further references

[7] P. Zaprawa, Inequalities for the coefficients of Schwarz functions, Bulletin of the Malaysian Mathematical Sciences Society
46 (2023), article 144, doi:10.1007/s40840-023-01538-7.

[8] G. Shanmugam, B. Adolf Stephen and K. O. Babalola, Third Hankel
determinant for alpha-starlike functions, Gulf Journal of Mathematics
2 (2014), 107–113.

[9] V. K. Deekonda and R. Thoutreddy, An upper bound to the second Hankel
determinant for functions in Mocanu class, Vietnam Journal of Mathematics
43 (2015), 541–549.

[10] J. Sokół and D. K. Thomas, The second Hankel determinant for
alpha-convex functions, Lithuanian Mathematical Journal 58 (2018),
212–218.

[11] J. Sokół, S. Majumder, G. Haldar and S. Panja, Alpha-convex functions
in complex Banach spaces, arXiv:2610.21260v1, pp. 3–4.

[12] F. Carlson, Sur les coefficients d'une fonction bornée dans le
cercle unité, Arkiv för Matematik, Astronomi och Fysik 27A(1) (1940), 1–8.

[13] S. S. Miller, P. T. Mocanu and M. O. Reade, Bazilevič functions and generalized convexity,
Revue Roumaine de Mathématiques Pures et Appliquées 19 (1974), 213–224.

[14] M. Elin, F. Jacobzon and N. Tuneski, The Fekete–Szegö problem and filtration of generators,
arXiv:2111.04176v1 (2021). It cites A. Marx, Math. Ann. 107 (1932), 40–67, and E. Strohhäcker,
Math. Z. 37 (1933), 356–380, which we have not read.

[15] S. S. Miller and P. T. Mocanu, Differential Subordinations: Theory and Applications, Marcel Dekker,
New York, 2000, Theorem 2.3b, p. 28. We read the theorem as restated in S. Anand, S. Kumar and V. Ravichandran,
arXiv:1904.00194, Theorem 2.1, not in the book.
