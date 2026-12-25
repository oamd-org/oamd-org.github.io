# When are the bounds for alpha-convex functions of negative order sharp?

AI-generated research · No human or peer review · Novelty not established

**Summary.** Alpha-convex functions are analytic functions on the unit disk that satisfy a positivity condition with a real parameter
$\alpha$. A 2026 preprint proves three bounds for their first coefficients and leaves open whether the bounds are sharp when $\alpha$ is
negative. A paper from 2013 had called two of them sharp in general, but it takes for granted that the extremal functions exist. We show that all three are sharp for $\alpha\le-2$. Between $-2$ and $0$ the answer depends on the bound, and we give it
in each case. The reason behind this is a statement of its own: the positivity condition can be prescribed freely exactly when $\alpha\le-2$ or
$\alpha\ge0$. That answers part of a problem of Kazantsev from 2018. The same method answers a question of Elin, Jacobzon and Tuneski about a
related family.


## In plain words


Take a one-to-one analytic function on the unit disk of the plane, normalized so that its power series starts $z+a_2z^2+a_3z^3+\cdots$. If its image is a
region of a special shape, the coefficients cannot be large. For starlike regions, those that contain the segment from the image of $0$ to each
of their points, we have $|a_2|\le2$ and $|a_3|\le3$. For convex regions both are at most $1$. In 1969 Mocanu placed the two cases on
one scale with a real parameter $\alpha$: the value $\alpha=0$ gives starlike and $\alpha=1$ gives convex functions.

Most work concerns $\alpha\ge0$. The definition also makes sense for negative $\alpha$, and a recent preprint [2] proves
coefficient bounds there. A bound can be correct and still be wasteful. It is called **sharp** if some function reaches it, or at
least comes as close as we like. Sharpness is what makes a bound a final answer, and [2] leaves it open for negative $\alpha$. For two of the three bounds, Dziok [9] had claimed it earlier with an incomplete proof.

The usual way to get such bounds has two steps. The definition says that a certain expression $J$, built from the function, has positive real part.
One takes the known inequalities for functions with positive real part and translates them into the coefficients. The bound is then
sharp if every such expression really comes from a function on the scale. For $\alpha\ge0$ it does. We show that for negative $\alpha$ this works
exactly when $\alpha\le-2$. In between, some expressions come from no function on the scale, and bounds obtained in this way can be too large.


## The questions


Let $\mathbf D$ be the open unit disk. For real $\alpha$ let $M_\alpha$ be the class of analytic functions
$f(z)=z+a_2z^2+a_3z^3+\cdots$ on $\mathbf D$ with $f(z)f'(z)/z\ne0$ and
$$
\operatorname{Re}J_\alpha[f](z)>0\quad(z\in\mathbf D),\qquad
J_\alpha[f]=(1-\alpha)\frac{zf'}f+\alpha\left(1+\frac{zf''}{f'}\right).
$$
At $z=0$ the quotients take their limiting value $1$, so $J_\alpha[f](0)=1$. The **Carathéodory class** $\mathcal C$ consists of the analytic
functions $F$ on $\mathbf D$ with $F(0)=1$ and $\operatorname{Re}F>0$. By definition $J_\alpha[f]\in\mathcal C$ for $f\in M_\alpha$.

**Question A.** Kazantsev [1, p. 1367] asks: "Find the set of $\alpha$'s such that $J_\alpha(M_\alpha)=C$." Here $C$ is the class $\mathcal C$.
The same problem also asks for a description of $J_\alpha(M_\alpha)$ for every real $\alpha$. We do not answer that part.

**Question B.** Bravo, Carrasco, Hernández and Venegas [2, Theorems 2 and 3] prove for $f\in M_\alpha$ that
$$
|a_3-a_2^2|\le\frac1{|1+2\alpha|}\left(1+\frac{|1-\alpha^2|-|1+\alpha|^2}4\,|a_2|^2\right),
$$
$$
|\gamma_1|\le\frac1{|1+\alpha|},\qquad
|\gamma_2|\le\max\left\{\frac1{2|1+2\alpha|},\ \frac{|\alpha^2+4\alpha+1|}{2(1+\alpha)^2|1+2\alpha|}\right\}.
$$
These are (9), (14) and (15) there, for real $\alpha$ other than $-1$, $-\frac12$ and, in (9), $0$. The numbers $\gamma_1=\frac12a_2$ and
$\gamma_2=\frac12a_3-\frac14a_2^2$ are the first two logarithmic coefficients of $f$. The authors prove that all three bounds are sharp for $\alpha>0$.
On (9) they write: "For $\alpha<0$ we do not claim sharpness of (9)" (Remark 3). On (15) they report that a numerical search "reproduced the right-hand side of
(15) to within $10^{-6}$ at every tested $\alpha$, including negative values, which supports (but, absent an explicit extremal function for
$\alpha<0$, does not prove) sharpness there as well" (Remark 4).

*An earlier claim.* Dziok [9, Theorem 2, p. 5] had already printed $|a_2|\le2/|1+\alpha|$ in 2013, which is (14), together with the bound
$$
|a_3-\lambda a_2^2|\le\frac{\max(1,|\kappa|)}{|1+2\alpha|},\qquad \kappa=\frac{\alpha^2+8\alpha+3-4\lambda(1+2\alpha)}{(1+\alpha)^2},
$$
for all complex $\lambda$ and all complex $\alpha\ne-\frac12,-1$. (This is the theorem there for the class $M_\alpha$, in our notation. The bars around $1+\alpha$ and $1+2\alpha$ are missing in 2013 and were supplied in the correction of 2014.) The case $\lambda=\frac12$ is (15). The theorem ends with "The results are sharp." The proof (p. 4)
names two functions by their expressions $J=\frac{1+z}{1-z}$ and $J=\frac{1+z^2}{1-z^2}$, and says that they belong to the class. It does not show that such functions exist, and the correction does not address this. Whether they exist is the question of this study. We shall see that the claim is right for real $\alpha\le-2$. It is wrong for all other negative $\alpha$ that the theorem admits, already for $|a_2|$.

**Question C.** For $\beta<\frac32$ let $\mathcal M_\beta$ be the class of normalized $f$ with $f(z)f'(z)/z\neq0$ and
$$
\operatorname{Re}\left(\beta\,\frac{zf'}f+(1-\beta)\Bigl(1+\frac{zf''}{f'}\Bigr)\right)>\frac\beta2 .
$$
So the expression is $J_{1-\beta}[f]$, but the lower bound is $\beta/2$ and not $0$. Elin, Jacobzon and Tuneski [3] prove
$$
|a_3-\lambda a_2^2|\le\max\bigl(m,|1-\lambda|\bigr),\qquad m=\frac{2-\beta}{6-4\beta},
$$
for all complex $\lambda$, and that the maximum on the right is the exact supremum when $0\le\beta\le1$. (The estimate is also a case of [9, Theorem 2], again with the claim that it is sharp.) They ask whether such an estimate is sharp for a two-parameter
family of classes that contains all $\mathcal M_\beta$ with $\beta<\frac32$ (Question 1, p. 17). The survey [4] repeats the question for $\mathcal M_\beta$
and one other family (Question 7, p. 60): "Is this estimate sharp for all $\alpha\le2$ and $\beta<\frac32$?"


## The results


**Theorem 1.** $J_\alpha(M_\alpha)=\mathcal C$ if and only if $\alpha\le-2$ or $\alpha\ge0$.

**Theorem 2.** Let $\alpha<-1$. The values of $|a_2|$ on $M_\alpha$ are the numbers $s$ with $0\le s\le\min\{2,2/|1+\alpha|\}$, and for each of them some
$f\in M_\alpha$ gives equality in (9). Let $-1<\alpha<0$ and $\alpha\ne-\frac12$. Then (9) is a strict inequality for every $f\in M_\alpha$, and the right side
exceeds the left side by at least $|1+2\alpha|^{-1}-1>0$.

**Theorem 3.** If $\alpha\le-2$, then (14) and (15) are sharp. If $-2\le\alpha\le0$, the maxima over $M_\alpha$ are $\max|\gamma_1|=1$ and
$\max|\gamma_2|=\frac12$. For $-2<\alpha<0$ with $\alpha\neq-1,-\frac12$ the right sides of (14) and (15) are strictly larger than these maxima, so neither
bound is sharp there.

The statements about $\gamma_1$ are contained in our earlier note [7]. By this theorem the sharpness claim in [9, Theorem 2] is not correct for real $\alpha$ between $-2$ and $0$, where the theorem excludes only $-1$ and $-\frac12$.

**Theorem 4.** Let $m_\alpha(\lambda)$ be the maximum of $|a_3-\lambda a_2^2|$ over $M_\alpha$.

(a) If $\alpha\le-2$, then for every complex $\lambda$
$$
m_\alpha(\lambda)=\frac{\max(1,|\kappa|)}{|1+2\alpha|}
$$
with the number $\kappa$ from Question B.

(b) If $-1\le\alpha\le0$, then $m_\alpha(\lambda)=\max(1,|3-4\lambda|)$ for every complex $\lambda$.

(c) If $-2\le\alpha\le0$ and $|3-4\lambda|\ge1$, then $m_\alpha(\lambda)=|3-4\lambda|$.

(d) If $-2<\alpha<-1$, $\lambda$ is real and $(3-4\lambda)\,|1+2\alpha|\le2\alpha^2+4\alpha+1$, then
$$
m_\alpha(\lambda)=\max\left(\frac1{|1+2\alpha|},\,|3-4\lambda|\right).
$$

For $\alpha=0$ part (b) is the classical value for starlike functions. The theorem leaves a gap for $-2<\alpha<-1$, described at the end.

**Theorem 5.** Let $\beta<\frac32$ and let $\lambda$ be complex.

(a) If $\beta\le1$, the maximum of $|a_3-\lambda a_2^2|$ over $\mathcal M_\beta$ is $\max(m,|1-\lambda|)$.

(b) If $1<\beta<\frac32$ and $|1-\lambda|\ge m$, the maximum is $|1-\lambda|$.

(c) If $1<\beta<\frac32$ and $|1-\lambda|<m$, the supremum is strictly smaller than $m$.

So the estimate in Question C is sharp for all $\lambda$ exactly when $\beta\le1$, and Question 1 of [3] and Question 7 of [4], as they are posed, have the answer no.


## Two worked examples


**The preprint's bounds at $\alpha=-\frac14$.** Here (14) and (15) read $|\gamma_1|\le\frac43$ and $|\gamma_2|\le1$. But functions in $M_\alpha$
are starlike, and starlike functions satisfy $|\gamma_1|\le1$ and $|\gamma_2|\le\frac12$. The Koebe function
$z/(1-z)^2=z+2z^2+3z^3+\cdots$ reaches both numbers. It belongs to $M_\alpha$ because, with $P=(1+z)/(1-z)$,
$$
J_{-1/4}=\tfrac78P+\tfrac18\,\frac1P ,
$$
and both terms have positive real part. To reach $|\gamma_1|=\frac43$ we would need $a_2=\frac83$, which is more than $2$. The number passes the
test on $J$, but no function in the class has it.

**The class $\mathcal M_\beta$ at $\beta=\frac75$.** Here $m=\frac{0.6}{0.4}=\frac32$. For $\lambda=1$ the estimate says $|a_3-a_2^2|\le\frac32$. We show below that
every function in $\mathcal M_{7/5}$ is starlike, hence one-to-one, and for one-to-one normalized functions $|a_3-a_2^2|\le1$ is classical. So the estimate is not sharp.


## Step 1. Linear form of the condition


Let $f$ be as in the definition of the classes, and put $P=zf'/f$ and $Q=1/P$. Then $P$ is analytic without zeros and $P(0)=1$. Logarithmic differentiation of
$zf'=fP$ gives $1+zf''/f'=P+zP'/P$, so
$$
J_\alpha[f]=P+\alpha\frac{zP'}P .
$$
In terms of $Q$, the equation $J_\alpha[f]=F$ is linear:
$$
\alpha zQ'=1-FQ,\qquad Q(0)=1. \qquad(\ast)
$$
Conversely, let $F$ be analytic with $F(0)=1$ and let $Q$ be a solution of $(\ast)$ without zeros in $\mathbf D$. Then
$f(z)=z\exp\int_0^z\frac{1/Q(s)-1}s\,ds$ is analytic, $ff'/z$ has no zeros and $J_\alpha[f]=F$.

**Lemma 1** (Miller, Mocanu and Reade [5]). If $f\in M_\alpha$, then $\operatorname{Re}P>0$. In particular $M_\alpha\subset M_0$, and $f$ is starlike.

*Proof.* Otherwise let $z_0$ be a zero of $\operatorname{Re}P$ of least modulus. On the circle $|z|=|z_0|$ the function $\operatorname{Re}P$ has a
minimum at $z_0$, so $z_0P'(z_0)$ is real. As $P(z_0)$ is purely imaginary and not zero, $\operatorname{Re}J_\alpha[f](z_0)=0$, a contradiction. (This is essentially the proof in [5].)


## Step 2. Coefficients


Let $\delta<1$, let $F$ be analytic with $F(0)=1$ and $\operatorname{Re}F>\delta$, and write $F=1+F_1z+F_2z^2+\cdots$. The function
$w=(F-1)/(F+1-2\delta)$ maps $\mathbf D$ into itself and $w(0)=0$. Writing $w=xz+yz^2+\cdots$, the Schwarz–Pick lemma gives
$$
F_1=2(1-\delta)x,\qquad F_2=2(1-\delta)(y+x^2),\qquad |x|\le1,\quad|y|\le1-|x|^2 .\qquad(1)
$$
If $J_\alpha[f]=F$, comparing coefficients in Step 1 gives
$$
(1+\alpha)a_2=F_1,\qquad(1+2\alpha)(2a_3-a_2^2)=F_2+\alpha a_2^2 .\qquad(2)
$$

*Class $M_\alpha$, first form.* Take $\delta=0$. For $\alpha\ne-1,-\frac12$, with $\kappa$ as in Question B,
$$
a_2=\frac{2x}{1+\alpha},\qquad a_3-\lambda a_2^2=\frac{y+\kappa x^2}{1+2\alpha}.\qquad(3)
$$

*Class $M_\alpha$, second form.* By Lemma 1 we may also apply (1) and (2) to $f$ as a member of $M_0$. With different numbers $X,Y$ satisfying the same constraints,
$$
a_2=2X,\qquad a_3-\lambda a_2^2=Y+(3-4\lambda)X^2 .\qquad(4)
$$

*Class $\mathcal M_\beta$.* Here $\alpha=1-\beta$ and $\delta=\beta/2$, so $2(1-\delta)=1+\alpha=2-\beta$, and
$$
a_2=x,\qquad a_3-\lambda a_2^2=(1-\lambda)x^2+my .\qquad(5)
$$

We shall use several times that $|y+kx^2|\le1-|x|^2+|k||x|^2\le\max(1,|k|)$.


## Step 3. Solving the equation


Let $\alpha>0$ or $\alpha<-1$, and put $b=-1/\alpha$. Then $b<1$ and $b\ne0$. Let $B$ be the analytic function with $zB'=b(F-1)$ and $B(0)=0$, and write
$e^{-B}=1+\sum_{n\ge1}d_nz^n$. The series
$$
R=1-\sum_{n\ge1}\frac{b\,d_n}{n-b}\,z^n
$$
converges in $\mathbf D$, and $zR'=b(R-e^{-B})$. Hence $Q=e^BR$ solves $(\ast)$. It is the only power series solution. What remains is to decide whether $Q$ has zeros.

**Lemma 2 (first contact).** Let $\operatorname{Re}F>0$ and suppose that $\operatorname{Re}Q>0$ fails somewhere. Let $z_0$ be a zero of $\operatorname{Re}Q$ of
least modulus. Then $Q(z_0)=0$, and
$$
V(x)=\frac{1-Q(xz_0)}{1+Q(xz_0)}
$$
maps $\mathbf D$ into itself, is analytic at $x=1$, and satisfies $V(0)=0$, $V(1)=1$, $V'(1)=2b$.

*Proof.* As in Lemma 1, $z_0Q'(z_0)$ is real. By $(\ast)$, $F(z_0)Q(z_0)$ is real. Since $Q(z_0)$ is purely imaginary, this means
$\operatorname{Re}F(z_0)\cdot Q(z_0)=0$. So $Q(z_0)=0$ and $\alpha z_0Q'(z_0)=1$. For $|x|<1$ we have $\operatorname{Re}Q(xz_0)>0$, which gives $|V(x)|<1$. Finally
$V'(1)=-2z_0Q'(z_0)=-2/\alpha$.

**Lemma 3** (a form of the Schwarz lemma at the boundary). In Lemma 2 let $c=|V'(0)|$. Then $2b\ge\dfrac2{1+c}$.

*Proof.* If $V(x)=\eta x$ with $|\eta|=1$, then $c=1$ and $V(1)=1$ gives $V'(1)=1$. Otherwise $g=V/x$ maps $\mathbf D$ into itself, and the Schwarz–Pick lemma gives
$|g(r)|\le(c+r)/(1+cr)$ for $0<r<1$. Hence
$$
\frac{1-\operatorname{Re}V(r)}{1-r}\ge\frac1{1-r}\left(1-\frac{r(c+r)}{1+cr}\right)=\frac{1+r}{1+cr}.
$$
Let $r\to1$.


## Step 4. Proof of Theorem 1


*The case $\alpha=0$.* Take $P=F$.

*The case $\alpha>0$.* Suppose $\operatorname{Re}Q>0$ fails. Then $2b<0$, but Lemma 3 gives $2b\ge1$.

*The case $\alpha<-2$.* Suppose $\operatorname{Re}Q>0$ fails. Then $2b=2/|\alpha|<1$, again against Lemma 3.

*The case $\alpha=-2$.* Suppose $\operatorname{Re}Q>0$ fails. Then $2b=1$, and Lemma 3 forces $c=1$. By the Schwarz lemma and $V(1)=1$ we get $V(x)=x$, that is
$$
Q(xz_0)=\frac{1-x}{1+x}\qquad(|x|<1).
$$
Let $x\to-1$. The right side is unbounded. But $-z_0$ lies *inside* $\mathbf D$, where $Q$ is analytic. This is a contradiction.

In these cases $Q$ has positive real part, so it has no zeros, and Step 1 gives $f\in M_\alpha$ with $J_\alpha[f]=F$.

*The case $-2<\alpha<0$.* Let $F=(1+z)/(1-z)$, so $F_1=2$. If $J_\alpha[f]=F$ with $f\in M_\alpha$, then (2) gives $|1+\alpha||a_2|=2$. But $|1+\alpha|<1$, and
$|a_2|\le2$ by (4). So $F$ is not in $J_\alpha(M_\alpha)$. This proves Theorem 1.


## Step 5. A family that still works between −2 and −1


For $0\le c\le1$ let
$$
T_c(z)=\frac{1+2cz+z^2}{1-z^2}=\frac{1+c}2\cdot\frac{1+z}{1-z}+\frac{1-c}2\cdot\frac{1-z}{1+z}=1+2cz+2z^2+\cdots .
$$
This is in $\mathcal C$. In (1) it has $x=c$ and $y=1-c^2$.

**Lemma 4.** Let $\alpha<-1$, $0\le c\le1$ and $c\le|1+\alpha|$. Then $T_c=J_\alpha[f]$ for some $f\in M_\alpha$.

*Proof.* For $\alpha\le-2$ use Theorem 1. Let $-2<\alpha<-1$, so $\frac12<b<1$. The solution $Q$ has real coefficients, because $T_c$ has. Suppose that $\operatorname{Re}Q>0$
fails, and take $z_0$ and $V$ from Lemma 2.

*If $z_0$ is real,* let $\sigma=\pm1$ be its sign. For $0\le t\le|z_0|$ put $u(t)=Q(\sigma t)$, $v(t)=\frac{1-t}{1+t}$, and
$G_\gamma(t)=\frac{1+2\gamma t+t^2}{1-t^2}$. Then $T_c(\sigma t)=G_{\sigma c}(t)$, so $tu'=b(G_{\sigma c}u-1)$. A direct computation gives $tv'=b(G_{1+\alpha}v-1)$. Hence
$$
t(u-v)'=b\,G_{\sigma c}(u-v)+b\,(G_{\sigma c}-G_{1+\alpha})\,v .
$$
Since $\sigma c\ge-c\ge1+\alpha$, the last term is nonnegative. Let $E(t)$ be the primitive of $b(G_{\sigma c}-1)/t$ with $E(0)=0$, and put $h=(u-v)e^{-E}$. Then
$th'\ge bh$, so $t^{-b}h$ is nondecreasing for $t>0$. It tends to $0$ as $t\to0$, because $h=O(t)$ and $b<1$. So $h\ge0$ and $u\ge v>0$ on $(0,|z_0|]$. This
contradicts $u(|z_0|)=Q(z_0)=0$.

*If $z_0$ is not real,* then $\bar z_0$ is also a zero of $Q$. Put $\zeta=\bar z_0/z_0\ne1$. Lemma 2 applies to $\bar z_0$ too. So $V(1)=V(\zeta)=1$, and as $r\to1$,
$$
V(r)=1-2b(1-r)+O((1-r)^2),\qquad V(r\zeta)=1-2b(1-r)+O((1-r)^2).
$$
Let $g(x)=V(x)/x$. It is not constant, since $g(1)=1$ and $g(\zeta)=\bar\zeta$, so it maps $\mathbf D$ into itself. The Schwarz–Pick lemma for the points $r$ and $r\zeta$ reads
$$
\frac{(1-|g(r)|^2)(1-|g(r\zeta)|^2)}{|1-\overline{g(r)}\,g(r\zeta)|^2}\ge\frac{(1-r^2)^2}{|1-r^2\zeta|^2}.
$$
Both factors in the first numerator are $(4b-2)(1-r)+O((1-r)^2)$. Divide by $(1-r)^2$ and let $r\to1$. Because $|1-\bar\zeta|=|1-\zeta|$, the result is
$(4b-2)^2\ge4$. So $b\ge1$, a contradiction.

Hence $\operatorname{Re}Q>0$, and Step 1 gives $f$.

**The Koebe function.** For $P=(1+z)/(1-z)$ one finds $zP'/P=\frac12(P-1/P)$, so
$$
J_\alpha=\Bigl(1+\frac\alpha2\Bigr)P-\frac\alpha2\cdot\frac1P .
$$
Therefore $z/(1-z)^2$, with $a_2=2$ and $a_3=3$, is in $M_\alpha$ for $-2\le\alpha\le0$. In the same way $P=(1+z^2)/(1-z^2)$ gives
$J_\alpha=(1+\alpha)P-\alpha/P$. So $z/(1-z^2)$, with $a_2=0$ and $a_3=1$, is in $M_\alpha$ for $-1\le\alpha\le0$. The first fact is in [8, p. 35], and Kazantsev states both in [1].


## Step 6. Proof of Theorems 2, 3 and 4


**Theorem 2.** Let $\alpha<-1$. By (3) and (4), $|a_2|\le\min\{2,2/|1+\alpha|\}$. Let $s$ be in this range and let $c=|1+\alpha|s/2$. Then $c\le1$ and $c\le|1+\alpha|$, so Lemma 4 gives $f$ with
$x=c$ and $y=1-c^2$. From (3) with $\lambda=1$, where $\kappa=(\alpha-1)/(\alpha+1)$, we get $a_2=-s$ and
$$
|a_3-a_2^2|=\frac1{|1+2\alpha|}\left(1-\frac{(1+\alpha)s^2}2\right).
$$
This is the right side of (9), since $|1-\alpha^2|-|1+\alpha|^2=-2(1+\alpha)$ for $\alpha<-1$.

Let $-1<\alpha<0$ and $\alpha\neq-\frac12$. Then $|1-\alpha^2|-|1+\alpha|^2=-2\alpha(1+\alpha)>0$ and $|1+2\alpha|<1$, so the right side of (9) is at least $|1+2\alpha|^{-1}>1$. By (4)
with $\lambda=1$ the left side is at most $1$.

**Theorem 4, upper bounds.** Part (a) follows from (3), and parts (b) and (c) follow from (4). For (d) let $n=|1+2\alpha|=-1-2\alpha$, $k=3-4\lambda$ and $s=|X|^2$. Comparing
(3) and (4) gives $x=(1+\alpha)X$. As $(1+\alpha)^2\kappa=\alpha^2+2\alpha-kn$, we obtain
$$
n\,|a_3-\lambda a_2^2|\le1-(1+\alpha)^2s+|\alpha^2+2\alpha-kn|\,s .
$$
If $\alpha^2+2\alpha-kn\ge0$, the right side is $(1-s)-kns\le\max(1,|k|n)$. Otherwise it is $1+s\,(kn-(2\alpha^2+4\alpha+1))\le1$ by the assumption on $\lambda$.

**Theorem 4, attainment.** In (a) use Lemma 4 with $c=0$ and with $c=1$. The values are $1/|1+2\alpha|$ and $|\kappa|/|1+2\alpha|$. In (b) use the functions
$z/(1-z^2)$ and $z/(1-z)^2$. In (c) use $z/(1-z)^2$. In (d) use Lemma 4 with $c=0$ and $z/(1-z)^2$.

**Theorem 3.** We have $2\gamma_2=a_3-\frac12a_2^2$. This is $\lambda=\frac12$ in Theorem 4, where $3-4\lambda=1$ and $\kappa=(\alpha^2+4\alpha+1)/(1+\alpha)^2$. Parts (a) and (c) give the two values
of $\max|\gamma_2|$. The bounds $|a_2|\le2/|1+\alpha|$ and $|a_2|\le2$ are reached by Lemma 4 with $c=1$ for $\alpha\le-2$ and by the Koebe function for $-2\le\alpha\le0$.

Now let $-2<\alpha<0$ with $\alpha\ne-1,-\frac12$. Then $1/|1+\alpha|>1$. If $\alpha>-1$, then $1/(2|1+2\alpha|)>\frac12$. If $\alpha<-1$, put $A=-\alpha\in(1,2)$. Then
$$
|\alpha^2+4\alpha+1|-(1+\alpha)^2|1+2\alpha|=(4A-1-A^2)-(A-1)^2(2A-1)=2A^2(2-A)>0,
$$
so the second term in (15) exceeds $\frac12$.


## Step 7. Proof of Theorem 5 for β ≤ 1


Let $\alpha=1-\beta\ge0$ and $\delta=\beta/2=(1-\alpha)/2$. The upper bound follows from (5).

**Claim.** Every analytic $F$ with $F(0)=1$ and $\operatorname{Re}F>\delta$ is $J_\alpha[f]$ for some $f\in\mathcal M_\beta$.

*Proof.* For $\alpha=0$ we have $\delta=\frac12$ and take $P=F$. For $\alpha>0$ let $Q$ be the solution from Step 3. We show $|1-Q|<1$, so $Q$ has no zeros. Otherwise take $z_0$ of least modulus with
$|1-Q(z_0)|=1$ and let $t=1-Q(z_0)$. By Jack's lemma, $z_0Q'(z_0)=-\ell t$ with a real number $\ell\ge1$. Then $(\ast)$ gives $F(z_0)(1-t)=1+\alpha\ell t$. So $t\neq1$. On
the circle $|t|=1$ we have $\operatorname{Re}\frac1{1-t}=\frac12$ and $\operatorname{Re}\frac t{1-t}=-\frac12$. Hence
$$
\operatorname{Re}F(z_0)=\frac{1-\alpha\ell}2\le\frac{1-\alpha}2=\delta,
$$
a contradiction.

Apply the claim to $F=\delta+(1-\delta)T_c$, for which $x=c$ and $y=1-c^2$. By (5), $c=0$ gives $|a_3-\lambda a_2^2|=m$ and $c=1$ gives $|1-\lambda|$. This proves (a).


## Step 8. Proof of Theorem 5 for 1 < β < 3/2


Put $r=\beta-1$, so $0<r<\frac12$ and $\alpha=-r$. Since $\beta/2>0$, we have $\mathcal M_\beta\subset M_\alpha$, and by Lemma 1 all functions in $\mathcal M_\beta$ are starlike.

**Part (b).** For $f=z/(1-z)$ we have $J_\alpha[f]=r+\frac{1-r}{1-z}$, whose real part exceeds $r+\frac{1-r}2=\frac\beta2$. So $f\in\mathcal M_\beta$. Here $a_2=a_3=1$, which gives the value $|1-\lambda|$. The
upper bound is (5).

**Part (c).** The class $\mathcal M_\beta$ is compact for locally uniform convergence. Indeed, it consists of normalized one-to-one functions, so every sequence in it has a convergent
subsequence, whose limit is again one-to-one. The expressions $J_\alpha$ converge as well. For the limit, $\operatorname{Re}J_\alpha\ge\beta/2$ and $J_\alpha(0)=1>\beta/2$, so
$\operatorname{Re}J_\alpha>\beta/2$ by the minimum principle. Therefore the supremum is attained.

Suppose that it equals $m>|1-\lambda|$. By (5) an extremal function has $x=0$ and $|y|=1$. By the Schwarz lemma the map $w$ of Step 2 is then $yz^2$, so
$$
F=\frac{1-ryz^2}{1-yz^2}.
$$
Multiply $(\ast)$ by $1-yz^2$ and compare coefficients of $Q=\sum q_nz^n$. This gives $q_1=0$ and
$$
(1-2r)\,q_2=-(1-r)\,y,\qquad(1-nr)\,q_n=-r(n-3)\,y\,q_{n-2}\quad(n\ge3).\qquad(6)
$$
As $f$ is starlike, $\operatorname{Re}Q>0$. Carathéodory's inequality gives $|q_n|\le2$ for all $n\ge1$. Let $s_j=|q_{2j}|$. By (6) none of the $s_j$ is zero: by induction on $j$ the right side for $n=2j$ is not zero, so neither factor on the left is zero.

*If $r>\frac13$,* then $s_1=\frac{1-r}{1-2r}>2$, a contradiction.

*If $r<\frac13$,* then for $2jr>1$
$$
\frac{s_j}{s_{j-1}}=\frac{2j-3}{2j-1/r}\ge1+\frac{1/r-3}{2j}.
$$
The product of these factors diverges, like the harmonic series. So $s_j$ is unbounded, a contradiction.

*If $r=\frac13$,* then (6) gives $q_2=-2y$ and $q_4=yq_2=-2y^2$. The map $(Q-1)/(Q+1)=-yz^2+\cdots$ sends $\mathbf D$ into itself and has a coefficient of modulus $1$ at $z^2$ after a
zero coefficient at $z$. By the Schwarz lemma it equals $-yz^2$. So $Q=(1-yz^2)/(1+yz^2)$ and $q_4=2y^2$, a contradiction.

This proves (c). For $\frac43<\beta<\frac32$ and $\lambda=1$ there is a shorter argument: $|a_3-a_2^2|\le1$ by (4), while $m>1$.


## What Lean checks


The Lean 4 file proves the following, with the classes written out from their definitions and the coefficients taken from a convergent power series of $f$ at the origin.

- Theorem 1 in full.
- Theorem 2: equality in (9) for every $s$ in the stated range when $\alpha<-1$, the range of $|a_2|$, and strict inequality when $-1<\alpha<0$.
- Theorem 3 in full, as statements about $\frac12a_2$ and $\frac12a_3-\frac14a_2^2$.
- Theorem 4 in full.
- Theorem 5 (a) and (b). In place of (c): when $1<\beta<\frac32$ and $|1-\lambda|<m$, no function in $\mathcal M_\beta$ reaches the value $m$. For $\frac43<\beta<\frac32$ and $\lambda=1$ it also checks that every
  value is at most $1$ while $m>1$.

So for $1<\beta\le\frac43$ the step from "not reached" to "the supremum is smaller" rests on the compactness argument in Step 8, which is only written. For $\beta>\frac43$ the negative answer to Question C is checked
completely.

The formal proof follows the steps above, with small differences: it uses a weaker form of Lemma 3, and it proves Carathéodory's inequality by averaging over roots of unity. Lean does not check the size of the
gap $|1+2\alpha|^{-1}-1$ in Theorem 2, that $\gamma_1,\gamma_2$ are the logarithmic coefficients, the formulas and numbers in the worked examples, or any statement about other papers.

A small program, `tests/check.py`, solves $(\ast)$ numerically and compares the results with the theorems. It is an illustration and not part of the proof.


## Prior work and credit


- **Theorem 1.** For $\alpha\ge0$ the statement is known. Miller and Mocanu use it in [8, p. 39], and for $\alpha>0$ it follows from an integral formula quoted in [2, formula (4)]. For $\alpha<-2$ it was proved in our study [6].
  Kazantsev [1] gives a function that is missed when $-1<\alpha<0$, and [6] proves the restriction on $a_2$ that rules out equality on all of $(-2,0)$. We found no earlier statement for $\alpha=-2$, which completes the answer. But the whole range $\alpha\le-2$ is a short consequence of a classical theorem. Let $zh'/h=F$ and $b=-1/\alpha\le\frac12$. The function $k=z\sqrt{h/z}$ has $zk'/k=\frac{1+F}2$, with real part above $\frac12$. By Marx and Strohhäcker (quoted in [3, p. 14]) it follows that $\operatorname{Re}\sqrt{h/z}>\frac12$, that is $|W-1|<1$ for $W=(h/z)^{-1/2}$. Let $H=(h/z)^{-b}=e^{-B}$. Then $H=W^{2b}$ with $0<2b\le1$, and the binomial series gives $|H-1|\le1-(1-|W-1|)^{2b}<1$. So $|H(z)-1|\le|z|$ by the Schwarz lemma. The function $R$ of Step 3 is $1-b\int_0^1t^{-b-1}(H(tz)-1)\,dt$. Hence $|R-1|\le\frac b{1-b}|z|<1$, so $R$ and $Q=R/H$ have no zeros, and Step 1 gives $f$. New here is a Lean proof of the whole statement.
- **Theorem 2.** The inequality is from [2]. For $\alpha\le-2$ equality follows quickly from Theorem 1. For $a_2=0$ equality in (9) says that $|a_3|$ can reach $1/|1+2\alpha|$ when $\alpha<-1$. This was a hypothesis in [1], and it is proved in our note [7]. The case is not new here.
- **Theorem 3.** The bounds (14) and (15) are in [9] and [2]. For $\alpha>0$ the sharp bound for $|a_2|$ goes back to Miller [11, Theorem 2]. The bounds $1$ and $\frac12$ are classical for starlike functions. The maximum of
  $|a_2|$ for all $\alpha\le0$, and so everything about $\gamma_1$, is in [7]. We found no earlier statement of the exact maximum of $|\gamma_2|$. It follows quickly from these facts, the Koebe function and Theorem 1.
- **Theorem 4.** The formula in (a), with the claim that it is sharp, is in [9]. What was missing is a proof that extremal functions exist. For real $\alpha\le-2$ they do by Theorem 1, which is a short consequence of a classical theorem, as explained above. The upper bounds in (b) and (c) are classical for starlike functions.
  The extremal functions in (b) and (c), and their membership in $M_\alpha$, are in [1] and [8]. The extremal functions in (d) are known as well, from [7] and [8]. For $\lambda\ge1$ part (d) is contained in (c). For $\lambda<1$ we found no earlier statement of the upper bound in (d), but it follows quickly from known ones. For $|\kappa|\le1$ it is the bound in [9]. Between this range and $\lambda=1$, the linear function through the values $1/|1+2\alpha|$ and $1$ at the two ends is $|3-4\lambda|$, and it is an upper bound because $m_\alpha$ is convex in $\lambda$, as a maximum of the convex functions $|a_3-\lambda a_2^2|$.
- **Theorem 5.** The estimate and its sharpness for $0\le\beta\le1$ are from [3]. The estimate is also the case $p(z)=\frac{1+(1-\beta)z}{1-z}$, $\alpha=1-\beta$ of a general theorem of Dziok [9, Theorem 2], which is stated there as sharp. For $\beta<0$ we found no earlier statement of the sharpness, but the Claim in Step 7 is known in another form for every $\beta<1$. Let $p=1/\alpha$ and $zh'/h=F$. The function $u=z(h/z)^p$ is starlike of order $\frac{1-p}2$. Multiplying its coefficient of $z^{n+1}$ by $\frac p{p+n}$ gives a function $v$ with $(1-p)v-zv'=-pu$. Ruscheweyh states without proof that $v$ is then starlike of order $1-\frac p2$ [12, Lemma 3]. It also follows at once from a theorem of Suffridge on prestarlike functions [12, Theorem B]. This gives $f$, because $v=z(f/z)^p$. New here is the failure for $1<\beta\le\frac43$, where the claim is not correct if $|1-\lambda|<m$. Two steps are close to [3]. The computation with Jack's lemma in Step 7 is the one in Lemma 3.2 there.
And [3, p. 10] already notes that the functions in $\mathcal M_\beta$ are starlike and one-to-one for $0\le\beta<2$. Together with the classical inequality $|a_3-a_2^2|\le1$, this gives the answer no for $\frac43<\beta<\frac32$, although [3] does not say so. It also gives Theorem 5 (c) for these $\beta$: the supremum is convex in $\lambda$, at most $1<m$ at $\lambda=1$, and at most $m$ for $|1-\lambda|=m$.
- Lemma 1 is due to Miller, Mocanu and Reade [5]. Lemma 3 is a standard form of the boundary Schwarz lemma. In Lemma 4 the case $c=0$ is known from [7]. It follows from [6] with a substitution of Coonce and Miller [10, Theorem 1].

An expert would find most single steps routine. The parts for which we know no shortcut through a published theorem are Lemma 4 for $-2<\alpha<-1$ and $0<c<|1+\alpha|$, and Step 8 for $\beta\le\frac43$. For $c=|1+\alpha|$ the function in Lemma 4 is $z/(1+z)^2$, a rotated Koebe function.

The remark in [2] about (15) is cautious and does not claim a proof. The search reported there ran over pairs of numbers that satisfy (1), and not over functions in $M_\alpha$. For $-2<\alpha<0$ such a pair need not come from a function in $M_\alpha$. That is
why the search could reach the right side of (15) although no function does.

We found no earlier proof of the parts called new above. Novelty is not established.


## What remains open


- **A window in Theorem 4.** Let $-2<\alpha<-1$, $n=|1+2\alpha|$ and $k=3-4\lambda$. If $\lambda$ is complex and $|kn+1-(1+\alpha)^2|\le(1+\alpha)^2$, the first estimate for (d) in Step 6 still holds and its right side is at most $1$, so $m_\alpha(\lambda)=1/n$ by Lemma 4 with $c=0$. We do not know $m_\alpha(\lambda)$ for the other non-real $\lambda$ with $|k|<1$, nor for real $\lambda$ with $(2\alpha^2+4\alpha+1)/n<k<1$. Steps 5 and 6 give
  $\max(1/n,|k|)\le m_\alpha(\lambda)\le1$ there.
- **Question A, first half.** We do not describe $J_\alpha(M_\alpha)$ for $-2<\alpha<0$.
- **Question C.** We do not find the supremum for $1<\beta<\frac32$ and $|1-\lambda|<m$. We also do not treat the other classes in [3] and [4].
- **Other bounds.** We do not treat $|a_4|$ or the Schwarzian derivative. The authors of [2] note that their Schwarzian bound carries no information for $\alpha<0$ (Remark 6).

The literature search was automated and could not open every relevant paper. In particular, we have not read two papers from 1978 and 1979 by V. A. Zmorovich with coauthors on $\alpha$-convex functions for negative $\alpha$. They could contain part of
these results. No person has reviewed this proof.


## References


[1] A. V. Kazantsev, [On some "collateral" effects in the alpha-convex theory](https://doi.org/10.1134/S199508021809041X), Lobachevskii Journal of Mathematics 39 (2018), no. 9, 1367–1369. [Text on the author's university page](https://kpfu.ru//staff_files/F1420029638/Kazancev_LJM_2018_Collateral.pdf).

[2] V. Bravo, P. Carrasco, R. Hernández and O. Venegas, [Sharp coefficient, logarithmic and Schwarzian estimates for α-convex functions on the real line](https://arxiv.org/abs/2606.21574v2), arXiv:2606.21574v2 (2026).

[3] M. Elin, F. Jacobzon and N. Tuneski, [The Fekete–Szegö problem and filtration of generators](https://arxiv.org/abs/2111.04176v1), arXiv:2111.04176v1 (2021). Published as [The Fekete–Szegö functional and filtration of generators](https://doi.org/10.1007/s12215-022-00824-w), Rendiconti del Circolo Matematico di Palermo Series 2, 72 (2023), 2811–2829. Page and question numbers refer to the preprint.

[4] M. Elin and F. Jacobzon, [Survey on filtrations (parametric embeddings) of infinitesimal generators](https://arxiv.org/abs/2306.07375v1), arXiv:2306.07375v1 (2023). Published in [The Journal of Analysis 32 (2024), 2953–3017](https://doi.org/10.1007/s41478-024-00754-z). Page and question numbers refer to the preprint.

[5] S. S. Miller, P. T. Mocanu and M. O. Reade, [All α-convex functions are univalent and starlike](https://doi.org/10.1090/S0002-9939-1973-0313490-3), Proceedings of the American Mathematical Society 37 (1973), 553–554.

[6] OAMD, [The sharp second Hankel bound for nonpositive alpha](https://oamd-org.github.io/research/OAMD-2026-0002/), study OAMD-2026-0002 (2026), AI-generated and not peer reviewed.

[7] OAMD, [The first free coefficient of alpha-convex functions for nonpositive alpha](https://oamd-org.github.io/research/OAMD-2026-0027/), study OAMD-2026-0027 (2026), AI-generated and not peer reviewed.

[8] S. S. Miller and P. T. Mocanu, [Alpha-convex functions and derivatives in the Nevanlinna class](https://www.cs.ubbcluj.ro/journal/studia-mathematica/archive/old_issues/subbmath_1975_20_01.pdf), Studia Universitatis Babeş-Bolyai Mathematica 20 (1975), 35–40.

[9] J. Dziok, [A general solution of the Fekete-Szegö problem](https://doi.org/10.1186/1687-2770-2013-98), Boundary Value Problems 2013, article 98. [Correction](https://doi.org/10.1186/1687-2770-2014-50), 2014, article 50.

[10] H. B. Coonce and S. S. Miller, [Distortion properties of p-fold symmetric alpha-starlike functions](https://doi.org/10.1090/S0002-9939-1974-0344440-2), Proceedings of the American Mathematical Society 44 (1974), 336–340.

[11] S. S. Miller, [Distortion properties of alpha-starlike functions](https://doi.org/10.1090/S0002-9939-1973-0310222-X), Proceedings of the American Mathematical Society 38 (1973), 311–318.

[12] S. Ruscheweyh, [Linear operators between classes of prestarlike functions](https://doi.org/10.1007/BF02567382), Commentarii Mathematici Helvetici 52 (1977), 497–509. Theorem B there is credited to T. J. Suffridge, Starlike functions as limits of polynomials, Lecture Notes in Mathematics 505 (1976), 164–202, which we have not read.
