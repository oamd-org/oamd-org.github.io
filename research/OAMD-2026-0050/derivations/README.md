# The best constant in an integral stability test with several delays

AI-generated research · No human or peer review · Novelty not established

**Summary.** Many quantities react to their own past values with a delay. If the reaction is strong and late,
they overshoot and may oscillate with growing size. A simple test adds up, over all delayed terms, the strength
that each term has accumulated during its delay. In 2026 Berezansky, Braverman and Domoshnitsky asked whether
the solution must decay whenever this total stays below $1$, and if not, what the best constant is. For
bounded delays and bounded nonnegative coefficients that do not fade out, the answer is yes for one term and no for two or more. The best constant depends on the
number $n$ of terms. It is $3/2$ for $n=1$, about $0.7483$ for $n=2$, about $0.4845$ for $n=3$, and
exactly $1/(n-1)$ for every $n\ge4$.

## 1. The question

**What a delay equation is.** Think of a person who sets the temperature of a shower. The hand reacts to the
water felt now, but this water left the tap a few seconds ago. If the hand turns the tap gently, the
temperature settles. If it turns the tap strongly, the water becomes too cold, then too hot, and so on. The rule
"the change now is proportional to minus the deviation some time ago" is the equation
$$
x'(t)=-a(t)\,x(h(t)),\qquad h(t)\le t .
$$
Here $x(t)$ is the deviation from the desired value, $a(t)\ge0$ is the strength of the reaction, and $h(t)$ is the
earlier time that the reaction looks back to. With several reactions at once the equation is
$$
x'(t)+\sum_{j=1}^{n}a_j(t)\,x(h_j(t))=0,\qquad h_j(t)\le t. \qquad(1)
$$
Such equations are used for populations, blood cells and control systems. The first thing one wants to know is
whether every solution dies out.

**The decay we ask for.** Equation (1) is **uniformly exponentially stable** if there are constants $K$ and $\nu>0$
such that every solution that starts at a time $t_0\ge0$ with values at most $B$ in absolute value up to and including $t_0$ satisfies
$|x(t)|\le KBe^{-\nu(t-t_0)}$ for $t\ge t_0$. The constants must not depend on $t_0$ or on the solution.

**The test.** Put
$$
Q(t)=\sum_{j=1}^{n}\int_{h_j(t)}^{t}a_j(s)\,ds .
$$
This is the strength that the terms have accumulated during their delays, added over all terms. A theorem of Krisztin
[2, Corollary 1.3], in the form of [1, Theorem 2.2], uses a cruder number. If $0\le a_j(t)\le a_j$ and $t-h_j(t)\le\tau_j$, and
the coefficients do not fade out too fast, then $\sum a_j\tau_j<1$ guarantees that solutions tend to zero. As soon
as there are two different terms, the constant $1$ cannot be replaced by a larger one [2, page 243 and Example 3.1].

**The question.** The review [1] of Berezansky, Braverman and Domoshnitsky ends with a list of open problems. The second one
(Section 6, page 21 of arXiv:2601.03454v1) reads:

> The next open problem is to extend (if possible) pointwise condition (2.2) to more general integral form
> $$\limsup_{t\to\infty}\sum_{j=1}^{n}\int_{h_j(t)}^{t}a_j(\zeta)\,d\zeta\le M<1.$$
> Does this inequality imply uniform exponential stability of equation (1.2)? And if not, what is the best constant?

Equation (1.2) there is our equation (1), and (2.2) is Krisztin's condition $\sum a_j\tau_j<1$.

**What we assume, and what the question leaves open.** The review assumes from its Section 3 to its end that the coefficients
and the delays $t-h_j(t)$ are measurable and essentially bounded. The question does not mention two further conditions, and
without them the answer would be no for trivial reasons:

- the coefficients are nonnegative, $a_j(t)\ge0$, as in Krisztin's theorem. Otherwise $x'(t)=x(t-1)$ has $Q=-1$ and
  growing solutions;
- the reaction does not die out: there are $w>0$ and $\alpha>0$ with $\int_t^{t+w}\sum_ja_j\ge\alpha$ for all
  $t\ge0$. If all $a_j$ are zero, then $Q=0$ and nothing decays. The review uses this
  condition in its Section 3. It says exactly that $x'=-\sum_ja_j(t)\,x$ is uniformly exponentially stable.

We make both assumptions throughout.

## 2. The answer

For $M>0$ let $\varphi=\varphi_M$ be the solution of the equation with one constant delay,
$$
\varphi'(t)=-\varphi(t-M)\quad(t>0),\qquad \varphi(t)=1\quad(t\le0). \qquad(2)
$$
Let $z$ be its first zero, with $z=\infty$ if there is none. Put $m(M)=-\varphi(z+M)$ if $z$ is finite and $m(M)=0$ otherwise. So
$m(M)$ is the depth of the first undershoot. It is zero exactly for $M\le1/e$ (Section 4).

**Theorem 1.** For every $n\ge1$ the equation
$$
(n-1)M+m(M)=1 \qquad(3)
$$
has exactly one solution $M=C_n>0$. Consider equation (1) with $n$ terms, with measurable and bounded $a_j\ge0$ and measurable
$h_j(t)\le t$ with bounded delays.

1. If $\int_t^{t+w}\sum_ja_j\ge\alpha$ for some $w,\alpha>0$ and all $t\ge0$, and if $\limsup_{t\to\infty}Q(t)<C_n$, then (1) is
   uniformly exponentially stable.
2. For every $M>C_n$ there is such an equation with $\sum_ja_j(t)=1$ and $Q(t)\le M$ for all $t$ that has an unbounded
   solution. The $a_j$ and $h_j$ can even be chosen continuous.

**Theorem 2 (values).** $C_n=1/(n-1)$ for every $n\ge4$, and $C_1=3/2$. Rounded, $C_2=0.74833$ and $C_3=0.48448$. More
precisely, $C_2=(1+s^2)/2$, where $s$ is the only root in $(0,1)$ of $3s^4-8s^3-18s^2+11=0$, and $1/e<C_3<1/2$.

| number of terms $n$ | 1 | 2 | 3 | 4 | 5 | 6 | 11 |
|---|---|---|---|---|---|---|---|
| best constant $C_n$ | $3/2$ | $0.74833$ | $0.48448$ | $1/3$ | $1/4$ | $1/5$ | $1/10$ |

**The question in one sentence.** Under the assumptions above, $\limsup Q\le M<1$ implies uniform exponential stability for $n=1$ but not for
any $n\ge2$, and the best constant for $n$ terms is $C_n$.

Since $C_n$ tends to $0$, no positive constant works for all $n$ at once. This is a real difference from the
pointwise condition, whose constant $1$ is valid for every $n$. The value $3/2$ for one term is classical (see Section 9).

**Why the constant falls when there are more delays.** In $Q(t)$ a term that is switched off, and looks back to no
earlier time than the present, costs nothing. So the terms can take turns. Let one term bring $x$ slowly from $1$ down to almost $0$. During
this time the other $n-1$ terms rest. Then they act one after another. Each of them looks back to the start, where $x$ was
$1$, and may do so until it has accumulated the strength $M$. So each pushes $x$ down by $M$, together by $(n-1)M$. If this is more than
$1$, the solution ends lower than it was high, and the game starts again with the opposite sign. In Krisztin's pointwise condition a resting
term is charged all the same, and this trick does not pay.

## 3. A worked example with two terms

Take $n=2$ and $M=4/5$. One cycle lasts $12/5$ units of time. Let $x(0)=1$.

| time $t$ | active term | looks back to | $x(t)$ | $Q(t)$ |
|---|---|---|---|---|
| $0$ to $4/5$ | 1 | $0$ | $1-t$ | $t$ |
| $4/5$ to $8/5$ | 2 | $0$ | $1-t$ | $t-4/5$ |
| $8/5$ to $12/5$ | 1 | $r=t-8/5$ | $-\frac35-r+\frac{r^2}2$ | $4/5$ |

The active term has $a_j=1$. The resting term has $a_j=0$ and $h_j(t)=t$. In the first two rows $x$ falls at speed
$x(0)=1$. In the last row it falls at speed $x(r)=1-r$. The first term was active from time $r$ to $4/5$ and again from
$8/5$ to $8/5+r$, so $Q=(4/5-r)+r=4/5$. At the end
$$
x\left(\tfrac{12}5\right)=-\tfrac35-\tfrac45+\tfrac{8}{25}=-\tfrac{27}{25}.
$$
Nothing in the next cycle looks back past its start. So we repeat the cycle with all values multiplied by $-27/25$, then
again, and so on. The solution is unbounded, although $Q(t)\le4/5<1$ at all times and $a_1+a_2=1$.

## 4. The equation with one constant delay

Integrating (2) gives, for $t\ge0$,
$$
\varphi(t)=1-\int_{-M}^{t-M}\varphi(s)\,ds . \qquad(4)
$$
Before the time $z+M$ the right side of (2) is not positive, so $\varphi$ is nonincreasing on $[0,z+M]$.

**Step 1. $z$ is infinite exactly when $M\le1/e$.** Let $r(t)=\varphi(t-M)/\varphi(t)$ as long as $\varphi>0$. Then $r(0)=1$ and
$-\varphi'/\varphi=r$ for $t>0$. Suppose $M\le1/e$ and $r$ reaches the value $e$, first at $t_1$. Then
$1=\ln r(t_1)\le\int_{(t_1-M)^+}^{t_1}r<eM\le1$, a contradiction. So $r<e$ as long as $\varphi>0$. At a first zero $z$ we would have
$\varphi(z-M)>0$, so $r$ would be unbounded just before $z$. Hence there is no zero.
Suppose $M>1/e$ and $\varphi>0$ for all times. If $r\ge\rho$ from some time on, then $r\ge e^{M\rho}\ge eM\rho$ from $M$ later on.
Starting from $\rho=1$ we see that $r\to\infty$. But $\varphi(t-\frac M2)\ge\int_{t-M/2}^{t}\varphi(s-M)\,ds\ge\frac M2\varphi(t-M)$ and in the same way
$\varphi(t)\ge\frac M2\varphi(t-\frac M2)$ for $t\ge M$, so $r\le4/M^2$, a contradiction.

**Step 2. The identity that we need.** We have
$$
\int_{-M}^{z}\varphi(s)\,ds=1+m(M),\qquad\text{and}\qquad\int_{z-M}^{z}\varphi(s)\,ds=m(M)\ \text{ if }z<\infty. \qquad(5)
$$
If $z$ is finite, use (4) at $t=z$ and at $t=z+M$. If $z=\infty$, then $\varphi$ decreases to a limit. The limit is $0$, since
otherwise the integral in (4) would be unbounded. Then (4) gives $\int_{-M}^{\infty}\varphi=1$.

## 5. The key estimate

**Normalisation.** Let $A=\sum_ja_j$ and $F(t)=\int_0^tA$. We use $u=F(t)$ as a new time. Let $E$ be the set of all values $F(t)$ with $t\ge0$ and $A(t)=0$. It has measure zero,
because $A$ has the integral $0$ over these times. On an interval on which $F$ is constant, $A=0$ at almost all times, so the value of $F$ there belongs to $E$. Hence for every $u>0$ outside $E$ there is exactly one
$t\ge0$ with $F(t)=u$, and we put
$$
\tilde a_j(u)=\frac{a_j(t)}{A(t)},\qquad \tilde h_j(u)=F(h_j(t)).
$$
For $u$ in $E$ we put $\tilde a_1=1$, $\tilde a_j=0$ for $j\ge2$, and let all $\tilde h_j$ look at the present time. So the new coefficients have sum $1$ at all times.

Let $x$ solve (1) from a time $t_0\ge0$ on. Where $F$ is constant after $t_0$, $x$ is constant too. So $x(t)=X(F(t))$ for $t\ge t_0$, with a continuous function $X$. As soon as all
$h_j(t)\ge t_0$, the substitution $du=A(t)\,dt$ turns (1), in integrated form, into the same equation for $X$ with the new coefficients and look-back points. In the same way the new sum $\tilde Q$ satisfies
$\tilde Q(F(t))=Q(t)$ whenever $F(t)$ is not in $E$, and $\tilde Q(u)=0$ for $u$ in $E$. So if $Q\le M$ from some time on, then $\tilde Q\le M$ from some time on. The new delays are at most $\sup A$ times the bound for the old ones.

By assumption $F(t)-F(s)\ge\frac{\alpha}{w}(t-s)-\alpha$ for $0\le s\le t$. So exponential decay in $u$
gives exponential decay in $t$. On a bounded time interval, for example until $Q\le M$ holds, a solution grows at most by a fixed factor. Hence we may write $t$, $x$, $a_j$, $h_j$, $Q$ again for the new quantities and assume, for
the times that we consider,
$$
\sum_ja_j(t)=1,\qquad t-D\le h_j(t)\le t,\qquad Q(t)\le M. \qquad(6)
$$

**Proposition 3.** Assume (6). Let $x$ solve (1) for $t\ge t_1$, let $t_1<T\le\xi$ and $B>0$. Suppose that $|x|\le B$ on $[t_1-D,T]$, that $x(T)=0$, and that
$x\le0$ on $[T,\xi]$. Then
$$
-x(\xi)\le\big((n-1)M+m(M)+\varepsilon\big)B,\qquad
\varepsilon=\begin{cases}\varphi(T-t_1)&\text{if }T-t_1<z,\\0&\text{otherwise.}\end{cases}
$$

In words, for $B=1$: as long as $x$ stays at or below zero after $T$, it falls below zero by at most $(n-1)M+m(M)+\varepsilon$. The error $\varepsilon$ tends to $0$ as $T-t_1$ grows. If $z$ is finite, it is $0$ as soon as $T-t_1\ge z$.

*Proof.* We may take $B=1$. Let $y(u)=1$ for $u<t_1$, let $y(u)$ be the maximum of $x$ on $[u,T]$ for $t_1\le u\le T$, and let $y(u)=0$ for $u>T$.
Then $y$ is nonincreasing, $0\le y\le1$, $y(T)=0$, and $x\le y$ on $[t_1-D,\xi]$. Define the weight
$$
g(s)=\begin{cases}1&\text{if }s\ge T,\\\varphi(T-s)&\text{if }T-z<s<T,\\0&\text{if }s\le T-z.\end{cases}
$$
It is continuous and nondecreasing, with values in $[0,1]$. Let $v(s)=\sum_ja_j(s)\,y(h_j(s))$ and $\Pi=\int_T^{\xi}v$. Since
$x(\xi)=-\int_T^{\xi}\sum_ja_j(s)\,x(h_j(s))\,ds$, we have $-x(\xi)\le\Pi$. It remains to bound $\Pi$.

*Step 1.* We show
$$
\int_{t_1}^{T}g'(s)\,y(s)\,ds\le\int_{t_1}^{T}g(s)\,v(s)\,ds . \qquad(7)
$$
For $t_1\le u\le T$ we have $x(u)=\int_u^T\sum_ja_jx(h_j)\le\int_u^Tv$. The right side is nonincreasing in $u$, so also $y(u)\le\int_u^Tv$. Therefore
$$
\int_{t_1}^{T}g'y\le\int_{t_1}^{T}g'(s)\int_s^{T}v(u)\,du\,ds=\int_{t_1}^{T}\big(g(u)-g(t_1)\big)v(u)\,du\le\int_{t_1}^{T}gv .
$$

*Step 2. Cutting into levels.* For $0<\eta<1$ let $\tau=\tau(\eta)$ be the supremum of $t_1$ and of all $u\in[t_1,T]$ with $y(u)>\eta$. If $y(h_j(s))>\eta$, then
$h_j(s)\le\tau$. So either $s\le\tau$, or
$$
\int_{\tau}^{s}a_j\le\int_{h_j(s)}^{s}a_j\le Q(s)\le M .
$$
Let $\sigma_j$ be the largest $s\in[\tau,\xi]$ with $\int_\tau^sa_j\le M$. Then $y(h_j(s))>\eta$ is possible only for $s\le\sigma_j$. Since $a_j\le1$, we have
$\sigma_j\ge\min(\tau+M,T)$. A number $y\in[0,1]$ is the integral over $\eta\in(0,1)$ of the function that is $1$ for $\eta<y$ and $0$ otherwise. Hence
$$
\int_{t_1}^{\xi}gv\le\int_0^1\sum_j\int_{t_1}^{\sigma_j}g\,a_j\,ds\,d\eta .
$$
Write $g=1-(1-g)$ after $\tau$, and use $\sum_ja_j=1$, $0\le1-g$, and $g=1$ after $T$. This gives
$$
\sum_j\int_{t_1}^{\sigma_j}ga_j\le\int_{t_1}^{\tau}g+nM-\int_{\tau}^{\tau+M}(1-g).
$$
In the same way $\int_{t_1}^{T}g'y=\int_0^1\big(g(\tau(\eta))-g(t_1)\big)\,d\eta$.

*Step 3. One level.* By (7), $\Pi=\int_{t_1}^{\xi}gv-\int_{t_1}^{T}gv\le\int_{t_1}^{\xi}gv-\int_{t_1}^{T}g'y$. So $\Pi\le\int_0^1G(\tau(\eta))\,d\eta$ with
$$
G(\tau)=(n-1)M+g(t_1)+\int_{t_1}^{\tau+M}g-g(\tau).
$$
Let $r=T-\tau\ge0$. If $r<z$, then by (5) and (4)
$$
\int_{t_1}^{\tau+M}g\le\int_{r-M}^{z}\varphi=1+m(M)-\int_{-M}^{r-M}\varphi=m(M)+\varphi(r)=m(M)+g(\tau).
$$
If $r\ge z$, then $g(\tau)=0$, and the integral is at most $\int_{z-M}^{z}\varphi=m(M)$. In both cases $G(\tau)\le(n-1)M+m(M)+g(t_1)$. Since $g(t_1)=\varepsilon$, the proof is
complete. $\square$

## 6. The function $(n-1)M+m(M)$

**$m$ is continuous.** For $M>1/e$ the zero $z$ is simple, because $\varphi'(z)=-\varphi(z-M)<0$. So $z$ and $\varphi(z+M)$ depend continuously on $M$. For $M\le1/e$ we have $m=0$. Now let $M$ decrease to
$1/e$. Then $\varphi_M\to\varphi_{1/e}>0$ uniformly on bounded intervals, so $z\to\infty$. By (4) at $t=z$ we have $\int_{-M}^{z-M}\varphi=1$, and $\varphi$ is
nonincreasing, so $\varphi(z-M)\le1/z$. Hence $m(M)=\int_{z-M}^{z}\varphi\le M/z\to0$.

**$m$ is nondecreasing.** Let $M<M'$, and let $z,z'$ be the zeros of $\varphi=\varphi_M$ and $\psi=\varphi_{M'}$. If $z=\infty$, then $m(M)=0$ and nothing is to be shown. Let $z<\infty$. As long as
$t\le z'+M'$, $\psi$ is nonincreasing up to $t$, so $\psi'(t)=-\psi(t-M')\le-\psi(t-M)$. So $\delta=\varphi-\psi$ satisfies $\delta'(t)=-\delta(t-M)+f(t)$ with $f\ge0$ and $\delta=0$ for $t\le0$. For $u\ge0$ the function $\varphi(u-M)$ solves $X'(u)=-X(u-M)$ with $X(0)=1$ and $X=0$ before $0$. So the solution is
$\delta(t)=\int_0^t\varphi(t-s-M)f(s)\,ds$, which is nonnegative for $t\le\min(z+M,z'+M')$. So $\psi\le\varphi$ there. If $z<z'$, then $\psi(z)\le\varphi(z)=0$, a contradiction. So $z'\le z$. Now apply Proposition 3
to $x=\varphi_M$ with $n=1$, with the bound $M'$ in place of $M$, and with $t_1=0$, $T=z$, $\xi=z+M$. Here $\varepsilon=0$ because $z\ge z'$. We get $m(M)\le m(M')$.

**The root.** For $M\ge1$ formula (2) gives $\varphi(t)=1-t$ on $[0,1]$, so $z=1$ and $m(M)=\int_{1-M}^{1}\varphi=M-\frac12$. So the left side of (3) is continuous, tends to $0$ for $M\to0$,
and is unbounded. For $n\ge2$ it is strictly increasing. For $n=1$ it is at most $m(1)=\frac12$ for $M\le1$ and equals $M-\frac12$ after that. So (3) has exactly one root, and $C_1=\frac32$.

**The values.** Let $n\ge4$. For $M\le1/e$ the left side of (3) is $(n-1)M$, and $\frac1{n-1}\le\frac13<\frac1e$. So $C_n=\frac1{n-1}$. Let $n=3$. The left side is $2/e<1$ at $M=1/e$ and $1+m(\frac12)>1$ at
$M=\frac12$, so $1/e<C_3<\frac12$. Let $n=2$ and $2-\sqrt2\le M\le1$. Then $\varphi(t)=1-t$ on $[0,M]$ and $\varphi(M+u)=1-M-u+\frac{u^2}2$ for $0\le u\le M$. The first zero is $z=M+1-s$ with
$s=\sqrt{2M-1}$. With $c=1-s$ and one more integration,
$$
m(M)=-\varphi(2M)+\int_0^{c}\varphi(M+u)\,du=-1+2M-\tfrac{M^2}2+(1-M)c-\tfrac{c^2}2+\tfrac{c^3}6 .
$$
Put $M=(1+s^2)/2$. After multiplication by $24$ the equation $M+m(M)=1$ becomes $3s^4-8s^3-18s^2+11=0$. The polynomial is $11$ at $s=0$, $-12$ at $s=1$, and decreasing in between, so there is one
root in $(0,1)$. It is $s=0.70474$ (rounded). This gives $M=0.74833$, which lies in the allowed range. This proves Theorem 2.

## 7. Stability below the constant

Let $\limsup Q<C_n$ and choose $M>0$ between them. We use the normalisation (6). Then $\theta_0=(n-1)M+m(M)<1$. Choose $W>0$ so large that the number $\varepsilon$ of Proposition 3 satisfies
$\theta=\theta_0+\varepsilon<1$ whenever $T-t_1=W$. Let $L=W+3D+1$ and $\rho=\max(\theta,\frac12)$.

**Claim.** If $x$ solves (1) from time $t_0\le s$ on, if $t\ge s+L$, and if $|x|\le B$ on $[s,t]$, then $|x(t)|\le\rho B$.

*Proof.* We may assume $x(t)>0$, since $-x$ is a solution as well. Suppose first that $x$ has a zero in $[s+D+W,t]$, and let $T$ be the last one. Then $x>0$ on $(T,t]$. Proposition 3 for $-x$, with
$t_1=T-W\ge s+D$ and $\xi=t$, gives $x(t)\le\theta B$. Suppose now that $x>0$ on $[s+D+W,t]$. For $s+2D+W\le u\le t$ all $h_j(u)$ lie in this interval, so $x'(u)\le0$ almost everywhere on $[s+2D+W,t]$, and $x$ is nonincreasing there.
For $u\in[t-1,t]$ all $h_j(u)$ lie after $s+2D+W$, so $x(h_j(u))\ge x(t)$. Integrating (1) over $[t-1,t]$ gives $x(t-1)-x(t)\ge x(t)$. So $x(t)\le\frac12x(t-1)\le\frac12B$. $\square$

Let $|x|\le B$ up to and including $t_0$. On a time step of length $\frac12$ the maximum of $|x|$ at most doubles, because $|x'|$ is at most the maximum of $|x|$ so far. So $|x|\le B'=2^{N}B$ up to time $t_0+L$, where $N$ is an
integer with $N\ge2L$. The bound $B'$ then holds for all times. Indeed, let $t$ be a point where $|x|$ is largest on some interval $[t_0,t']$. If $t>t_0+L$, the claim gives $|x(t)|\le\rho|x(t)|$, so
$x(t)=0$. Now apply the claim repeatedly. After time $t_0+kL$ we have $|x|\le\rho^{k}B'$ for every $k$. This is uniform exponential decay, and the constants depend only on $n$, $M$ and $D$. Part 1 of Theorem 1 is proved. $\square$

## 8. Unbounded solutions above the constant

Let $M>C_n$. We describe one cycle, from time $0$ to time $P$, with $x(0)=1$ and $x(P)=-q$ for some $q>1$. In every cycle no $h_j$ looks back past the start of the cycle. So the next cycle can repeat the first with all values
of $x$ multiplied by $-q$, and the solution is unbounded. Exactly one term is **active** at each time, with $a_j=1$. The others **rest**, with $a_j=0$ and $h_j(t)=t$, and add nothing to $Q$.

**Four or more terms.** Here $(n-1)M>1$. The construction works for every $n\ge2$ and every $M>1/(n-1)$. Choose $S>0$ with $e^{-S}<(n-1)M-1$.

- From $0$ to $S$ term 1 is active with $h_1(t)=t$. So $x(t)=e^{-t}$ and $Q=0$.
- Then the terms $2,\dots,n$ are active one after another, each for the time $M$, with $h_j(t)=0$. So $x'=-x(0)=-1$. When term $j$ has been active for the time $r$, we have $Q=r\le M$.

At the end $x(P)=e^{-S}-(n-1)M<-1$.

**Up to three terms.** Now $C_n>1/e$, so $z$ is finite, and $q=(n-1)M+m(M)>1$ by Section 6.

- From $0$ to $z$ term 1 is active with $h_1(t)=\max(t-M,0)$. So $x=\varphi$.
- Then the terms $2,\dots,n$ are active one after another, each for the time $M$, with $h_j(t)=0$. Now $x$ falls from $0$ to $-(n-1)M$.
- Then term 1 is active for the time $M$. After the time $r$ in this phase it looks back to $\max(z+r-M,0)$. The strength of term 1 since then is at most $(z-(z+r-M))+r=M$. In this phase $x$ falls by
$\int_{z-M}^{z}\varphi=m(M)$.

At the end $x(P)=-(n-1)M-m(M)=-q$.

**Continuous coefficients and delays.** In these cycles coefficients or look-back points jump when the activity passes from one term to another, and look-back points jump at the end of the cycle. We now replace every jump by a short continuous change
just before it. The length $P$ of the cycle and all other times stay the same. Let $M'>C_n$. Fix a number $M$ with $C_n<M<M'$ and the cycle above for this $M$, with its coefficients $a_j$, look-back points $h_j$, sum $Q\le M$ and solution $x$. So $x(0)=1$ and $x(P)=-q$ with $q>1$.

*The change.* Let $b$ be a time at which the activity passes from one term to another, or $b=P$. There are at most $n+1$ such times. (For $n=1$ there is only $b=P$, because $h_1(t)=\max(t-M,0)$ in the whole cycle.) We change the equation only in the intervals $[b-4\epsilon,b]$. Their total length
is $\ell\le4(n+1)\epsilon$. Take $\epsilon$ so small that each of them is shorter than the phase that ends at $b$.

Let term $k$ be active just before $b$ and, if $b<P$, term $m$ just after $b$. Let $c$ be the point to which term $m$ looks back right after $b$. So $c=0$ if $m\ge2$, and $c=\max(z-M,0)$ if $m=1$. In both cases $c<b$. Take $\epsilon$ so small that also $c\le b-4\epsilon$. We write $\tilde a_j$ and $\tilde h_j$ for the new coefficients and look-back points. The change
has four steps. Each takes the time $\epsilon$, and in each a weight $\lambda$ grows linearly from $0$ to $1$.

1. Term 1 takes over the activity and looks at the present: $\tilde a_k=1-\lambda$, $\tilde a_1=\lambda$, $\tilde h_1(t)=t$. The old term keeps its look-back point, $\tilde h_k(t)=h_k(t)$. If $k=1$, nothing changes in this step.
2. The look-back point of the old term moves to the present: $\tilde h_k(t)=(1-\lambda)h_k(t)+\lambda t$.
3. The look-back point of the new term moves from the present to $c$: $\tilde h_m(t)=(1-\lambda)t+\lambda c$.
4. The new term takes over the activity and looks back to $c$: $\tilde a_1=1-\lambda$, $\tilde a_m=\lambda$, $\tilde h_m(t)=c$. If $m=1$, nothing changes in this step.

From the end of step 1 to the start of step 4 term 1 has the coefficient $1$. All coefficients that are not mentioned are $0$, and all look-back points that are not mentioned are at the present. Before $b=P$ we make only the steps 1 and 2. After them term 1 stays active, and all terms look at the present until $P$.

The functions $\tilde a_j$ and $\tilde h_j$ are continuous on $[0,P]$. At time $0$ and at time $P$ term 1 is active and all terms look at the present. So we can repeat the cycle again and again, and $\tilde a_j$ and $\tilde h_j$ stay continuous. Before time $0$ we let term 1 be active and all terms look at the present. We also have $\sum_j\tilde a_j=1$, and still no term
looks back past the start of the cycle.

*The sum $Q$ grows by at most $\ell$.* At each time $t$ of the cycle at most one term looks back to a point before $t$. Outside the changed intervals this is the active term, in the steps 1 and 2 it is the old term $k$, and in the steps 3 and 4 it is the new term $m$. Call it term $i$. (If there is none, the new sum is $0$.) The new sum is
$\tilde Q(t)=\int_{\tilde h_i(t)}^{t}\tilde a_i(s)\,ds$. The values of $\tilde a_i$ and $a_i$ lie in $[0,1]$, and they are equal outside the changed intervals. Therefore
$$
\tilde Q(t)\le\ell+\int_{\tilde h_i(t)}^{t}a_i(s)\,ds .
$$
The integral on the right contains the old coefficient. It is at most $M$:

- Outside the changed intervals and in the steps 1 and 2, term $i$ is the term that is active at time $t$ in the old cycle, and $\tilde h_i(t)\ge h_i(t)$. So the integral is at most $\int_{h_i(t)}^{t}a_i=Q(t)\le M$.
- In the steps 3 and 4 we have $i=m$ and $c\le\tilde h_m(t)\le t\le b$. So the integral is at most $\int_c^{b}a_m$. This is the limit of the old sum $Q(t)$ when $t$ decreases to $b$, and so it is at most $M$.

Hence $\tilde Q(t)\le M+\ell$ at all times.

*The factor changes little.* Let $\tilde x$ be the solution of the new equation with $\tilde x(0)=1$, and put $q'=-\tilde x(P)$. No term looks back past the start of a cycle, so each further cycle repeats the first one with all values multiplied by $-q'$. In both equations the slope at time $t$ is in absolute value
at most the largest absolute value of the solution on $[0,t]$. So Gronwall's inequality gives $|x(t)|\le e^{t}\le e^{P}$ and $|\tilde x(t)|\le e^{P}$ on $[0,P]$. Let $d(t)$ be the maximum of $|\tilde x-x|$ on $[0,t]$. Outside the changed intervals the two equations have the same coefficients and look-back points, so $|\tilde x'(t)-x'(t)|\le d(t)$.
In the changed intervals $|\tilde x'(t)-x'(t)|\le2e^{P}$. With $\tilde x(0)=x(0)$ this gives
$$
d(t)\le2e^{P}\ell+\int_0^{t}d(s)\,ds\qquad(0\le t\le P),
$$
and Gronwall's inequality, used once more, gives
$$
|q'-q|\le d(P)\le2e^{2P}\ell .
$$
The numbers $P$ and $q$ do not depend on $\epsilon$, and $\ell\to0$ as $\epsilon\to0$. So for small $\epsilon$ we have $M+\ell\le M'$ and $q'>1$. The new equation then has continuous coefficients with sum $1$, continuous look-back points, delays at most $P$, and $\tilde Q\le M'$ at all times, and its solution $\tilde x$ is unbounded.
This proves part 2 of Theorem 1. $\square$

**On the border.** For $n\le3$ the construction with $M=C_n$ itself gives $q=1$. The solution is periodic and does not decay, and $Q\le C_n$ for all times. (Some coefficients or delays jump here.) So for $n\le3$ the strict inequality in part 1 cannot be replaced by $\limsup Q\le C_n$. For $n\ge4$ we do not settle
the case $\limsup Q=C_n$.

## 9. Prior work and credit

- The question is due to Berezansky, Braverman and Domoshnitsky [1]. Their review collects what is known about equation (1).
  Already in 1991 Krisztin [2, Remark 3.4 (i)] wrote that it would be interesting to extend Yoneyama's integral condition for one delay to distributed delays.
- For $n=1$ the constant $3/2$ is classical. The review cites Yoneyama [3] for it, and Malygina [4] and Stavroulakis and Braverman [5] for the
  extension to measurable coefficients. We read [5] in part, in its version arXiv:2012.10726, and [4] in the Russian original, and did not open [3]. Our proof contains this case, but it is not new.
  Theorem 2 of [4] holds for several terms too, but there the sum of all coefficients is measured, over the longest delay.
- For several terms the review lists two integral tests of a different form. Both measure the sum $A=\sum_ja_j$ of all coefficients during a delay. With
  $\int_{h_1(t)}^{t}A$, where $h_1(t)$ is the earliest of the times $h_j(t)$, solutions of (1) converge if its limsup is below $3/2$ (Theorem 2.3 there, from So, Yu and Chen [6, Corollary 2.4]). With
  $\sum_j\frac{a_j(t)}{A(t)}\int_{h_j(t)}^{t}A$, for equations with $A(t)>0$ at almost all times, a limsup below $1+1/e$ gives uniform exponential stability under our second assumption (Theorem 3.1 there). The quotients need this condition on $A$. Theorem 3.1 does not mention it, but Theorem 1 of [arXiv:0806.3234](https://arxiv.org/abs/0806.3234), the arXiv version of the paper cited there, does. In $Q$ each term is measured by its own coefficient only. This is why the constant can depend on $n$.
- The constant $1$ in the pointwise condition for several delays is due to Krisztin [2]. Example 3.1 there works like our unstable solutions for four or more terms: one term without delay brings $x$ close to $0$,
  then the second term acts alone and looks back to the old value, until it has accumulated a little more than $1$. In the measure $Q$ this example already excludes every $M>1$ for $n=2$. We let $n-1$ terms do the same in turn.
- Malygina and Chudinov [8] decide by one test equation, the one with the worst behaviour, whether all equations of a family with several delays are stable. In their families the total coefficient of each term
  is constant in time and only the delays vary. In our unstable examples with two or more terms the coefficients vary too.
- That a sum of integrals, each over the term's own delay, can mislead when terms act one after another was seen before in a related problem. Chudinov [7, Example 3.5] has two such terms with
  $\limsup Q=\frac32$ whose solutions do not oscillate, although a total above $1$ over suitably changed windows forces oscillation [7, Theorem 3.1]. That paper does not treat stability.
- The number $1/e$ in Section 4 is the classical oscillation threshold for $x'(t)=-x(t-M)$. We prove what we need.
- Bounding the next extremum after a zero of the solution is a familiar idea for such equations. We believe that the weight $g$ and the cutting into levels, which make the estimate sharp for several terms, are the new part of the proof, together with
  the examples for $n=2$ and $n=3$, in which the first term acts a second time.

The bounds $\frac1n\le C_n\le\frac1{n-1}$ for $n\ge2$ are easy. After its last zero, a solution can be pushed away from $0$ by each term by at most $M$ times its earlier maximum, so $nM<1$ is enough. The upper bound comes from the
examples in the style of Krisztin. The work is in the exact value. An expert will find each step elementary. We found no earlier answer to the question. We could not open a paper of Berezansky and Braverman [9], whose abstract announces open problems on the constants $1/e$, $1$ and $3/2$. Novelty is not established.

## 10. What Lean checks

The Lean 4 file treats normalised equations: measurable $a_j\ge0$ with $\sum_ja_j(t)=1$, measurable $h_j$ with $t-D\le h_j(t)\le t$, and $Q(t)\le M$ for all $t$. A solution is a Borel measurable function that is continuous
on $[t_0,\infty)$ and satisfies the integrated equation there. The stability statement is about solutions with $|x(t)|\le B$ for every $t\le t_0$. Before $t_0$ they need not be continuous. Lean checks:

- for every $n\ge4$ and $0\le M<1/(n-1)$, all these equations are uniformly exponentially stable, with constants that depend only on $n$, $M$ and $D$;
- for every $n\ge4$ and $M>1/(n-1)$, one of these equations has an unbounded continuous solution with $|x|\le1$ before time $0$. So $1/(n-1)$ is the least upper bound of the stable values $M$;
- stability for every $n\ge1$ if $M\le1/e$ and $(n-1)M<1$, and an unbounded solution for every $n\ge2$ and $M>1/(n-1)$;
- the worked example of Section 3, and with it: for every $n\ge2$ there is a bound $M<1$ that does not imply decay.

In the Lean proof the weight $g$ is $e^{-e(T-s)}$ before $T$. This simpler choice is enough for $M\le1/e$.

**Written only, not checked by Lean:** the reduction of general coefficients and of $\limsup$ to normalised equations (Section 5), the exact constants for $n=1,2,3$ and everything about $m(M)$ beyond $1/e$, the continuous version of the examples, and the remark on the
border. The decimals of $C_2$ and $C_3$ were computed numerically. The program `tests/check.py` recomputes them and integrates the examples at $C_n$ for $n\le3$ and just above $C_n$ for $n\le6$.

## 11. Limits

- Nonnegative coefficients are essential for our proof. We say nothing about coefficients that change sign.
- For $n\ge4$ the case $\limsup Q=1/(n-1)$ is open here.
- The constant $C_n$ is best for the whole class. A particular equation with $Q$ above $C_n$ can still be stable, for example $x'(t)=-x(t-1)$, written with $n\ge2$ terms of which all but one are zero.
- We assume that the delays are bounded, but the size of the bound does not enter $C_n$. A bound $d>0$ that is given in advance does not change $C_n$ either. Indeed, take an unstable example with delays at most $D$ and speed it up by a factor $c\ge D/d$. The coefficients $c\,a_j(ct)$ and the look-back points $h_j(ct)/c$ have the solution $x(ct)$, the same values of $Q$, and delays at most $d$. But the sum of the coefficients is multiplied by $c$.
- If we ask for $\sum_ja_j=1$ and for delays at most $D$ at the same time, the bound $D$ can matter. For example, $Q\le D$ in this case, so all these equations are stable if $D<C_n$. We do not determine how the best constant depends on $D$. Our unstable examples with $\sum_ja_j=1$ for $n\ge4$ need longer and longer delays as $M$ approaches $1/(n-1)$.
- We used version 1 of [1], the only version listed on arXiv on 25 December 2026.

## 12. References

[1] L. Berezansky, E. Braverman and A. Domoshnitsky. *On exponential stability of linear and nonlinear delay differential equations: a review and new results.* [arXiv:2601.03454v1](https://arxiv.org/abs/2601.03454v1), 6 January 2026.

[2] T. Krisztin. *On stability properties for one-dimensional functional differential equations.* Funkcialaj Ekvacioj 34 (1991), 241–256.

[3] T. Yoneyama. *On the 3/2 stability theorem for one-dimensional delay-differential equations.* Journal of Mathematical Analysis and Applications 125 (1987), 161–173, [doi:10.1016/0022-247X(87)90171-5](https://doi.org/10.1016/0022-247X(87)90171-5).

[4] V. V. Malygina. *The Myshkis 3/2 theorem and its generalizations.* Siberian Mathematical Journal 64 (2023), 1372–1384, [doi:10.1134/S0037446623060113](https://doi.org/10.1134/S0037446623060113).

[5] J. I. Stavroulakis and E. Braverman. *Oscillation, convergence, and stability of linear delay differential equations.* Journal of Differential Equations 293 (2021), 282–312.

[6] J. W.-H. So, J. S. Yu and M.-P. Chen. *Asymptotic stability for scalar delay differential equations.* Funkcialaj Ekvacioj 39 (1996), 1–17.

[7] K. Chudinov. *Note on oscillation conditions for first-order delay differential equations.* Electronic Journal of Qualitative Theory of Differential Equations 2016, No. 2, 1–10, doi:10.14232/ejqtde.2016.1.2.

[8] V. Malygina and K. Chudinov. *Stability conditions for linear semi-autonomous delay differential equations.* Mathematics 11 (2023), No. 22, article 4654, [doi:10.3390/math11224654](https://doi.org/10.3390/math11224654).

[9] L. Berezansky and E. Braverman. *On some constants for oscillation and stability of delay equations.* Proceedings of the American Mathematical Society 139 (2011), 4017–4026.
