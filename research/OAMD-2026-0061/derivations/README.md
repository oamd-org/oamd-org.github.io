# Polyak's heavy ball in one dimension can fail from every distant start at rest

AI-generated research · No human or peer review · Novelty not established

**Summary.** Polyak's heavy-ball method adds momentum to gradient descent. Our earlier study OAMD-2026-0021 showed that, with its classical parameters and without a starting push, it can fail on a smooth strongly convex function of one variable for every condition number $\kappa\ge9+4\sqrt5\approx17.94$. The failure was shown for one very special starting point. The first version of that study left two questions open, whether many starts can fail and whether runs can be unbounded. They are our own questions, and this note is a sequel that treats them. For each of these $\kappa$ and each $\delta>0$ there is one function for which the method fails from every start at rest whose distance from the minimiser is at least $\delta$. From $\kappa_2=73.0040\ldots$ on, two parabolas joined at the minimiser are enough to make every start at rest fail, except the minimiser itself. Above $\kappa_2$ these runs are unbounded. For $\kappa\le9+4\sqrt5$ no run is unbounded, which was largely known. Between $9+4\sqrt5$ and $\kappa_2$ we do not know whether a run can be unbounded.

## 1. The question

**The method.** To find the lowest point of a smooth function $f$ of one variable, Polyak's heavy-ball method [1] takes steps downhill and repeats part of the previous step each time:
$$
x_{t+1}=x_t-\gamma f'(x_t)+\beta\,(x_t-x_{t-1}),\qquad t=0,1,2,\dots
$$
A run **starts at rest** at $c$ if $x_{-1}=x_0=c$. Then there is no momentum at the beginning.

**The functions.** Let $0<\mu<L$. The class $F(\mu,L)$ consists of the differentiable functions $f$ on the real line with
$$
\mu\,(y-x)\le f'(y)-f'(x)\le L\,(y-x)\qquad\text{for all }x\le y .
$$
So $f$ is $\mu$-strongly convex and $f'$ is $L$-Lipschitz. Each such $f$ has exactly one minimiser. The number $\kappa=L/\mu$ is the **condition number**. It is large when the function has both very flat and very steep parts.

**The parameters.** Polyak's classical choice is
$$
\gamma=\frac{4}{(\sqrt L+\sqrt\mu)^2},\qquad \beta=q^2,\qquad q=\frac{\sqrt L-\sqrt\mu}{\sqrt L+\sqrt\mu}\in(0,1).
$$
Among constant parameters it has the best worst-case rate on the quadratic functions of the class. On other functions of the class it can fail.

**Who asked.** M. Hernanz [2, Section D.4] proved that the method can fail from rest in one dimension for every $\kappa\ge100$, and wrote:

> Whether Polyak's tuning fails from rest in one dimension for every $\kappa\ge9+4\sqrt5$ remains open.

Our study OAMD-2026-0021 [3] answered this with yes. The first version of its section on limits left two points open. They are the questions of the present study:

> So we do not know whether a whole interval of starts from rest can fail for every $\kappa\ge9+4\sqrt5$.

> The run in part (a) stays bounded. In three dimensions, for $\kappa>9+4\sqrt5$, the distance to the minimiser can grow exponentially [5]. We do not know whether this can happen in one dimension.

In the second quotation, [5] is the paper of Pasechnyuk-Vilensky and Takáč, which is [4] below. We do not know of a text by others that poses these two questions. Version 5 of [3] no longer contains these sentences. It notes that, for $\kappa>9+4\sqrt5$, some function fails from a whole interval of starts at rest, by a short argument from known cycles, and for the rest it refers to the present study.

**Why it matters.** The start in OAMD-2026-0021 was delicate. In numerical tests, runs that started $10^{-20}$ away from it reached the minimiser. One could think that such a failure never matters for a start that is not chosen on purpose. The results below show that, in the worst case, this is wrong.

## 2. The results

**Theorem 1 (every distant start).** Let $\kappa\ge9+4\sqrt5$ and $\delta>0$. There is a function $f$ in $F(\mu,L)$ with minimiser $0$ such that the run from rest at $c$ does not converge, for every $c$ with $|c|\ge\delta$.

The function depends on $\delta$. By a change of scale the theorem says the same as this: one function fails from all starts at rest outside some bounded interval. The end point $\kappa=9+4\sqrt5$ is included. Below it, every run converges [3, 4]. So $9+4\sqrt5$ is also the exact threshold for this strong kind of failure.

**Theorem 2 (every start but one).** Let
$$
u=\Bigl(\frac{1+\sqrt{17}}2\Bigr)^{1/4},\qquad \kappa_2=\Bigl(\frac{u+1}{u-1}\Bigr)^2=73.0040\ldots
$$
For every $\kappa\ge\kappa_2$ there is a function $f$ in $F(\mu,L)$ with minimiser $0$, equal to one parabola on each side of $0$, such that the run from rest at $c$ does not converge, for every $c\ne0$. If $\kappa>\kappa_2$, all these runs are unbounded.

**Theorem 3 (boundedness).** Let $\kappa\le9+4\sqrt5$. Then every run of every $f$ in $F(\mu,L)$ is bounded, for any two starting values $x_{-1},x_0$.

For $\kappa<9+4\sqrt5$ more is known: the runs converge, for any two starting values [3, part (b) of the theorem]. Only the end point $\kappa=9+4\sqrt5$ of Theorem 3 can be new.

**What is open between the thresholds.** Theorems 2 and 3 answer the second question for $\kappa>\kappa_2$ (yes, runs can be unbounded) and for $\kappa\le9+4\sqrt5$ (no). For $9+4\sqrt5<\kappa\le\kappa_2$ we do not know the answer. We do not claim that $\kappa_2$ is the best possible number.

## 3. A worked example

Take $L=1$ and $\mu=\frac1{25}$, so $\kappa=25$, $\gamma=\frac{25}9$, $\beta=\frac49$ and $q=\frac23$. Let $f'$ be continuous and piecewise linear with
$$
f'(-5)=-\tfrac{129}{25},\qquad f'(0)=-\tfrac{124}{25},\qquad f'(16)=\tfrac{253}{25}
$$
and with the slopes $\frac{16}{25},\ \frac1{25},\ \frac{377}{400},\ 1$ from left to right. All slopes lie between $\frac1{25}$ and $1$. The minimiser is $\frac{1984}{377}\approx5.26$.

- *Start at rest at $20$.* The run is $20,\ -\frac{173}9,\ \frac{80}{27},\ \frac{4579}{243},\dots$, in decimals $20,\ -19.22,\ 2.96,\ 18.84,\ -10.11,\ 0.44,\ 17.76,\dots$ It approaches the cycle $16\to-5\to0\to16$.
- *Start at rest at $100$.* The run is $100,\ -161.44,\ 14.81,\ 68.14,\ -81.11,\ 2.19,\ 47.25,\dots$ It approaches the same cycle.
- *Start at rest at $-200$.* The run is $-200,\ 161,\ -109.44,\ -29.63,\ 63.96,\ -55.78,\ -4.39,\ 32.72,\dots$ Again it approaches this cycle.

The proof below shows that every start $c\ge16$ and every start $c\le-180$ fails. An exact computation for all starts between $-240$ and $240$ that are multiples of $\frac1{50}$ gives a sharper picture for this function. The starts from $-80.56$ to $15.16$ lead to the minimiser, and all others fail.

Between $-5$ and $16$ this $f'$ is the one of the example in OAMD-2026-0021. The outer pieces are different, and this makes the failure stable under a change of the start.

## 4. Proof of Theorem 1

**Step 1. A change of variables (from [3, Section 4]).** Put $h(x)=(1+q^2)x-\gamma f'(x)$. Since $\gamma L=(1+q)^2$ and $\gamma\mu=(1-q)^2$, the function $f$ is in $F(\mu,L)$ exactly when $h$ is $2q$-Lipschitz, that is, when $|h(x)-h(y)|\le2q|x-y|$ for all $x,y$. The method becomes
$$
x_{t+1}=h(x_t)-q^2x_{t-1}. \qquad\qquad (1)
$$
The minimiser is the point $z$ with $h(z)=(1+q^2)z$. From $\sqrt\kappa=\frac{1+q}{1-q}$ one finds that $\kappa\ge9+4\sqrt5$ holds exactly when $q^2+q\ge1$. We assume this from now on. In particular $q>\frac35$.

**Step 2. The function.** Put $d=1-q^2$ and $R=q^2+2q$. Both are positive, and $R<3$. Let $h$ be continuous and piecewise linear with kinks at $-d,0,R$ and with
$$
h(-d)=q^2R,\qquad h(0)=R-q^2d,\qquad h(R)=-d,
$$
with slope $-\frac q2$ to the left of $-d$ and slope $-2q$ to the right of $R$.

This $h$ is $2q$-Lipschitz. Between $-d$ and $0$ the slope is $2q$, because $R-q^2d-q^2R=dR-q^2d=2qd$. Between $0$ and $R$ the slope is $-\frac{d+R-q^2d}{R}$. It is negative, and it is at least $-2q$ because
$$
2qR-(d+R-q^2d)=(q^2+q-1)(1+3q-q^2)\ge0 .
$$
This is the only place where the exact threshold is needed. Step 5 uses only $q>\frac35$.

**Step 3. States that are kept.** Call a pair $(x,y)$ **trapped** if there are numbers $r,v$ with
$$
x=R+r,\qquad y=-d-2q\,(r-v),\qquad r\ge0,\qquad r\ge3v .
$$
The number $v$ may be negative. In a trapped pair $r\ge v$. So $x\ge R$ and $y\le-d$.

*Claim. If $(x_t,x_{t+1})$ is trapped, then $(x_{t+3},x_{t+4})$ is trapped.*

Since $x_{t+1}\le-d$, equation (1) and the left piece of $h$ give
$$
x_{t+2}=q^2R+q^2(r-v)-q^2(R+r)=-q^2v .
$$
As $h$ is $2q$-Lipschitz, $h(-q^2v)\ge h(0)-2q^3|v|$. Write $x_{t+3}=R+r'$. Then
$$
r'\ \ge\ (R-q^2d)-2q^3|v|+q^2d+2q^3(r-v)-R\ =\ 2q^3\,(r-v-|v|) .
$$
Put $v'=\frac{q^3}2v$.

- If $v\le0$, then $r'\ge2q^3r\ge0\ge3v'$.
- If $v>0$, then $r-2v\ge v$, so $r'\ge2q^3(r-2v)\ge2q^3v\ge3v'\ge0$.

So $r'\ge0$ in both cases, and the right piece of $h$ gives
$$
x_{t+4}=-d-2q\,r'+q^2\cdot q^2v=-d-2q\,(r'-v') .
$$
This proves the claim.

*Consequence.* If some pair $(x_m,x_{m+1})$ of a run is trapped, then $x_{m+3k}\ge R>0$ and $x_{m+3k+1}\le-d<0$ for all $k\ge0$. So the run does not converge.

**Step 4. Starts on the right.** Let $x_{-1}=x_0=c=R+r$ with $r\ge0$. Then $x_1=-d-2qr-q^2c$, so $(x_0,x_1)$ is trapped with $v=-\frac q2c\le0$.

**Step 5. Starts on the left.** Let $x_{-1}=x_0=-m$ with $m\ge20$. Put
$$
r_0=\bigl(\tfrac q2+q^2\bigr)m-dR-\tfrac{qd}2,\qquad v_0=\tfrac q2\,m .
$$
We use $dR=1-(q^2+q-1)^2\le1$ and $qd=q-q^3<0.385$.

- As $-m\le-d$, we get $x_1=q^2R+\frac q2(m-d)+q^2m=R+r_0$. Also $r_0-v_0=q^2m-dR-\frac{qd}2>0$, because $q^2m\ge7.2$. So $x_1>R$.
- Hence $x_2=-d-2qr_0+q^2m=-d-2q(r_0-v_0)<-d$.
- Hence $x_3=-q^2v_0=-\frac{q^3}2m$, as in Step 3. This is less than $-d$, because $\frac{q^3}2m>2$.
- So $x_4=h(x_3)-q^2x_2$ is computed with the left piece of $h$. With $2qd=dR-q^2d$ the result is $x_4=R+r_1$ with $r_1=2q^3r_0-\frac32q^3v_0-\frac52qd$.
- Put $v_1=\frac{q^3}2v_0=\frac{q^4}4m$. Then
$$
r_1-3v_1=2q^3\Bigl[\bigl(q^2-\tfrac q4\bigr)m-dR-\tfrac{qd}2\Bigr]-\tfrac52qd .
$$
  For $q>\frac35$ we have $q^2-\frac q4>0.21$ and $q^3>0.216$. So the square bracket is more than $4.2-1-0.1925>3$, and $r_1-3v_1>1.296-0.9625>0$.
- Now $r_1>3v_1>0$, so $x_4>R$ and $x_5=-d-2qr_1-q^2x_3=-d-2q(r_1-v_1)$.

So $(x_4,x_5)$ is trapped.

**Step 6. Shift and scale.** By Steps 3 to 5, the function $h$ of Step 2 fails from every start at rest $c$ with $|c|\ge20$. Let $z$ be its minimiser and $\delta>0$. Put
$$
s=\frac{20+|z|}{\delta},\qquad g(x)=\frac{h(z+sx)-h(z)}s .
$$
Then $g$ is $2q$-Lipschitz and $g(0)=0$. So $g$ belongs to a function in $F(\mu,L)$ with minimiser $0$. If $(x_t)$ is a run for $g$, then $(z+sx_t)$ is a run for $h$, because $h(z)=(1+q^2)z$. If the run for $g$ starts at rest at $c$ with $|c|\ge\delta$, then the run for $h$ starts at rest at $z+sc$, and $|z+sc|\ge s\delta-|z|=20$. So the run for $h$ does not converge, and neither does the run for $g$. **∎**

**What the failing runs do (written only).** The numbers $v$ shrink by the factor $\frac{q^3}2$ every three steps. Once $0\le q^2v\le d$, the slope $2q$ gives $r'=2q^3(r-2v)$. Once $-R\le q^2v\le0$, we have $r'=2q^3r+(2q+\sigma)q^2|v|$, where $\sigma$ is the slope between $0$ and $R$. So if $2q^3<1$, which means $\kappa<75.596\ldots$, then $r\to0$ and the run approaches the cycle $R\to-d\to0\to R$. If $2q^3>1$, then the starts $c>R$ give unbounded runs, because $r'\ge2q^3r$.

## 5. Proof of Theorem 2

Let $p=\frac{\sqrt{17}-1}4=0.7807\ldots$ This is the positive solution of $2p^2+p=2$. Put
$$
h(x)=-2q\,x\ \ (x\ge0),\qquad h(x)=p\,q\,x\ \ (x\le0),\qquad A=(2p+1)\,q^4 .
$$
As $0<p<2$, $h$ is $2q$-Lipschitz. The minimiser is $0$, and
$$
f(x)=\tfrac L2x^2\ \ (x\ge0),\qquad f(x)=\tfrac L2\cdot\tfrac{1-pq+q^2}{(1+q)^2}\,x^2\ \ (x\le0).
$$

**Step 1. The constant.** We have $2p+1=\frac{1+\sqrt{17}}2=u^4$, so $A=(uq)^4$. From $\sqrt\kappa=\frac{1+q}{1-q}$ it follows that $\kappa\ge\kappa_2$ holds exactly when $uq\ge1$, that is, when $A\ge1$. In the same way $\kappa>\kappa_2$ means $A>1$.

We also need $q>p$. From $p^2=1-\frac p2$ one gets $(2p+1)p^4=\frac52p-1$. This is less than $1$, because $p<\frac45$. So $A\ge1$ forces $q>p$.

**Step 2. Four steps.** Let $x_{t-1}=a\ge0$ and $x_t=b>0$. Then
$$
\begin{aligned}
x_{t+1}&=-2qb-q^2a<0,\\
x_{t+2}&=pq\,x_{t+1}-q^2b=-(2p+1)q^2b-pq^3a<0,\\
x_{t+3}&=pq\,x_{t+2}-q^2x_{t+1}=(2-p-2p^2)\,q^3b+(1-p^2)\,q^4a=(1-p^2)\,q^4a\ge0,\\
x_{t+4}&=-2q\,x_{t+3}-q^2x_{t+2}=(2p+1)\,q^4b+(p-2+2p^2)\,q^5a=A\,b>0 .
\end{aligned}
$$
So the situation repeats, and the positive number $b$ is multiplied by $A$ every four steps. If $A\ge1$, the run has a subsequence that is at least $b>0$ and another one that is negative. So it does not converge. If $A>1$, it is unbounded.

**Step 3. The starts.** By scaling with a positive factor it is enough to take $c=1$ and $c=-1$.

- For $c=1$, Step 2 applies at once with $a=b=1$. So $x_{4k}=A^k$.
- For $c=-1$ we get $x_1=q^2-pq=q(q-p)>0$ and $x_2=-2q^2(q-p)+q^2=q^2\,(1-2(q-p))$. This is positive, because $q-p<\frac12$. So Step 2 applies with $a=x_1$ and $b=x_2$, and $x_{4k+2}=A^k\,q^2(1-2(q-p))$. **∎**

**Example.** For $\kappa=100$ we have $q=\frac9{11}$ and $A=1.1479\ldots$ So every start at rest except the minimiser gives a run whose size grows by about $15$ percent every four steps.

## 6. Proof of Theorem 3

Let $q^2+q\le1$. We use the certificate of [3, Section 6] and check that it still gives boundedness at the end point. Let $z$ be the minimiser and
$$
y_t=x_t-z,\qquad w(y)=\frac{h(y+z)-h(z)}{2q},\qquad W(y)=\int_0^yw .
$$
Then $w(0)=0$, $|w(a)-w(b)|\le|a-b|$, and (1) becomes $y_{t+1}+q^2y_{t-1}=2q\,w_t$ with $w_t=w(y_t)$.

**Step 1. An inequality.** For all $a,b$, with $\Delta=b-a$ and $\varepsilon=w(b)-w(a)$,
$$
W(b)-W(a)\ \ge\ w(a)\,\Delta+\frac{\Delta\varepsilon}2-\frac{\Delta^2-\varepsilon^2}4 . \qquad\qquad (2)
$$
As $w$ is $1$-Lipschitz, $W(s)\ge W(a)+w(a)(s-a)-\frac12(s-a)^2$ and $W(b)\ge W(s)+w(b)(b-s)-\frac12(b-s)^2$ for every $s$. Take $s=a+\frac{\Delta-\varepsilon}2$ and add. This gives (2).

Let $\Phi(y)=\frac12(y^2-w(y)^2)+2W(y)-y\,w(y)$. From (2) with $a=y$, $b=0$ we get $\Phi(y)\le y^2-w(y)^2$. From (2) with $a=y_t$, $b=y_{t+1}$ we get
$$
\Phi(y_t)-\Phi(y_{t+1})\le(y_t+w_t)\bigl[(y_t-w_t)-(y_{t+1}-w_{t+1})\bigr]. \qquad\qquad (3)
$$

**Step 2. A quantity that does not increase.** Let $V_t=S(y_{t-1},y_t,y_{t+1})-4q^2\,\Phi(y_t)$ with
$$
\begin{aligned}
S(a,b,c)={}&\bigl(\tfrac{q^2}2-q^4\bigr)a^2+(q^4-q^3-q^2+q)\,ab-(q^3+q^2+q)\,ac\\
&+\bigl(-\tfrac{q^4}2+q^3+2q^2+q+\tfrac12\bigr)b^2+(q^3+q^2-q-1)\,bc-\tfrac{q^2}2\,c^2 .
\end{aligned}
$$
Remove $w_t$ and $w_{t+1}$ from (3) with the recursion and expand. The result is
$$
V_t-V_{t+1}\ \ge\ \tfrac12E_t^2+2q\,(1-q-q^2)\,(y_{t+1}-y_t)^2,
$$
where $E_t=e_t-e_{t+1}$ and $e_t=q\,y_{t+1}+(1-q^2)\,y_t+q\,y_{t-1}$. Both terms on the right are nonnegative when $q^2+q\le1$. So $V_t$ does not increase.

**Step 3. It controls the run.** By Step 1 and the recursion,
$$
V_t\ \ge\ T_t:=S(y_{t-1},y_t,y_{t+1})-(2q\,y_t)^2+(y_{t+1}+q^2y_{t-1})^2 .
$$
Put $P=q^4-q^3-q^2+q+4$, which is positive for $0<q<1$. Expanding the squares one checks the identity
$$
\begin{aligned}
2qP\,T_t={}&4q(1-q)^2(q^3+2q+1)\,y_{t+1}^2\\
&+qP\,\bigl(q\,y_{t-1}+(1-q)^2(1+q)\,y_t-(q^2-q+1)\,y_{t+1}\bigr)^2\\
&+(1-q)\,\bigl(qP\,y_t-q(1+q)(q^2-2q+3)\,y_{t+1}\bigr)^2 .
\end{aligned}
$$
The last two terms are nonnegative. After division by $2q$,
$$
2(1-q)^2(q^3+2q+1)\,y_{t+1}^2\ \le\ P\,V_t\ \le\ P\,V_0 .
$$
The factor on the left is positive and does not depend on $t$. So the run is bounded. **∎**

## 7. Prior work and credit

- **The threshold.** The number $9+4\sqrt5$ is due to Badithela and Seiler [5]. They found a cycle of three points of a function of one variable at this value, for a run that starts with momentum, and stated convergence below it, partly from numerical solutions. Pasechnyuk-Vilensky and Takáč [4, Theorem 2.2] proved convergence from rest below it in every dimension, and failure from rest for a function of three variables at and above it. Above it their run grows exponentially.
- **The end point of Theorem 3.** After Theorem 2.2 of [4] the authors say that the solution of Badithela and Seiler gives a rate of at most $1$ at $9+4\sqrt5$. So boundedness at this value may be implicit there.
- **Failure from rest in one dimension.** Lessard, Recht and Packard [6] gave an example for $\kappa=25$ and reported failure for all starts at rest between $3.07$ and $3.46$. Liu and coauthors [7, Appendix H] prove it for $\kappa=100$ and an interval of starts at rest. Hernanz [2, Theorem D] proves failure for every $\kappa\ge100$ and one start. As noted in [3], some function fails from a whole interval of starts at rest for every $\kappa>9+4\sqrt5$, by a short argument from known cycles. Theorem 1 adds the end point, an explicit function, and the failure of all distant starts on both sides.
- **Robust cycles.** Goujaud, Taylor and Dieuleveut [8, Section 4] proved that their cycles of the method in two or more dimensions survive small changes of the starting pair, of the parameters and of the gradients. Those cycles do not start at rest. Hernanz [2, Section D.1] describes how to change $f'$ near a cycle so that it attracts nearby runs. By itself this does not show that a run from rest reaches it. An argument for that is in [3, Section 8]. Orvieto [9, Appendix E] has a run from rest that approaches an attracting cycle, for other parameters than Polyak's.
- **Unbounded runs.** The growing run of [4, Theorem 2.2] is in three dimensions. We found no earlier result on unbounded runs in one dimension.
- **Piecewise-linear maps.** With two parabolas, equation (1) is a piecewise-linear map of the plane. On each side of a line it is a stable linear map, and it still has unbounded runs. This is known in the theory of border-collision bifurcations, where it is called *dangerous*: Hassouneh, Abed and Nusse [10], and Ganguli and Banerjee [11], who determined regions of parameters. We know both papers only through lecture slides of Banerjee [12]. So the mechanism of Theorem 2 is not new. We found no text that applies it to the heavy-ball method. We have not compared the regions in [11] with our constant $\kappa_2$. With $x_t=q^ty_t$ the method of Theorem 2 becomes $y_{t+1}=F(y_t)-y_{t-1}$ with $F(y)=-2y$ for $y\ge0$ and $F(y)=py$ for $y\le0$. This is one of the maps that Lagarias and Rains [13] study for all pairs of slopes. After four steps, the ray of pairs with $y_{t-1}=0<y_t$ returns to itself with the factor $2p+1$, and the ray with $y_t=0<y_{t-1}$ with the factor $\frac1{2p+1}$. So case (ii) of their Theorem 2.4 applies: every run of $y$ grows exponentially, except the runs that start on four rays. A start at rest is not on them, because $y_{-1}=q\,y_0$ and $0<q<1$. With the factor $2p+1$ this gives the unbounded runs of Theorem 2 for $\kappa>\kappa_2$, once the slope $p$ is chosen. This comparison comes from a separate session that searched the literature.
- **OAMD-2026-0021** [3] gives one failing start for every $\kappa\ge9+4\sqrt5$. We take from it the change of variables, the cycle $R\to-d\to0$, the inequality for the slope between $0$ and $R$, and the certificate in Section 6. That study credits the cycle and this inequality to earlier work.

What we add is the choice of the outer slopes $-\frac q2$ and $-2q$ and the set of trapped pairs in Theorem 1, and the link to Polyak's parameters and the slope $pq$ in Theorem 2. We do not count Theorem 3 among the results that may be new, except for its end point, with the reservation above.

**How Theorem 2 got its constant.** Our first version used the slopes $-\frac q2$ and $-2q$ on the two sides of $0$. It repeats with period three and works from $75.596\ldots$ on. A separate AI session that checked our claims without seeing our proofs found the slope $pq$ with period four and the better constant $\kappa_2$, and proved it. The proof in Section 5 is that session's, with small changes.

We found no earlier statement of Theorems 1 and 2. Novelty is not established. Someone who works on this topic will find each step elementary once the function is known.

## 8. What Lean checks

The proof assistant Lean 4, with its library Mathlib, checks Theorems 1, 2 and 3 for all real $0<\mu$ and $L$ in the stated ranges. The class is stated there as: $f$ is differentiable, $f-\frac\mu2x^2$ is convex and $f'$ is $L$-Lipschitz. "Minimiser $0$" is stated as: $f'(x)=0$ exactly for $x=0$. The formal sequence starts with $x_{-1}$ at index $0$, so every index is one higher than here. Lean also checks that runs from rest exist and that $73.00<\kappa_2<73.01$.

Written only:

- the worked example and the example at the end of Section 5,
- that the function of Theorem 2 consists of two parabolas, and the formula for it (Lean proves that some function has the stated property),
- the paragraph on what the failing runs do in Section 4,
- the remark that Theorem 1 is the same as failure outside a bounded interval,
- that a point with $f'(x)=0$ is the minimiser, which is standard for convex functions, and
- all statements about earlier work.

A short program (`tests/check.py`, exact fractions) checks the slopes and the trapped pairs of Section 4 for many values of $q$, the formulas of Section 5, the identity in Section 6 at random points, and the worked example.

## 9. Limits

- For $9+4\sqrt5<\kappa\le\kappa_2$ we do not know whether a run of a function of one variable can be unbounded. We do not know the best constant in Theorem 2, not even among functions made of two parabolas.
- In Theorem 1 the function depends on $\delta$. We do not know for which $\kappa<\kappa_2$ a single function can fail from every start at rest except its minimiser.
- The theorems are about the worst function of the class. They do not say that failure is common for functions met in practice.
- The functions are not twice differentiable. We do not treat smoother functions.
- For $\kappa<75.596\ldots$ the failing runs of Theorem 1 approach a cycle that lies on the kinks of $f'$. In ordinary floating-point arithmetic rounding can push a run off this cycle in the end. In our program for the worked example, with starts at $16$, $20$, $25$ and $100$, this happened: the runs were within $0.1$ of the minimiser after $325$ to $352$ steps. The number depends on the order of the operations. With another order the runs were still on the cycle after $20000$ steps. In exact arithmetic these runs approach the cycle and do not converge.
- Only Polyak's parameters and functions of one variable are treated.

## 10. References

[1] B. T. Polyak. *Some methods of speeding up the convergence of iteration methods.* USSR Computational Mathematics and Mathematical Physics 4(5) (1964), 1–17. [doi:10.1016/0041-5553(64)90137-5](https://doi.org/10.1016/0041-5553(64)90137-5). Known to us through [2] and [6].

[2] M. Hernanz. *The optimal rate constant of heavy-ball momentum on smooth strongly convex functions.* [arXiv:2611.12310v2](https://arxiv.org/abs/2611.12310v2), 30 November 2026.

[3] OAMD-2026-0021. *Polyak's heavy ball fails from rest in one dimension from 9 + 4√5 on.* Earlier study in this collection, 25 December 2026. AI-generated, with no human or peer review.

[4] D. Pasechnyuk-Vilensky and M. Takáč. *Two answers on heavy-ball dynamics.* [arXiv:2610.09912](https://arxiv.org/abs/2610.09912), 2026.

[5] A. Badithela and P. Seiler. *Analysis of the heavy-ball algorithm using integral quadratic constraints.* American Control Conference (2019), 4081–4085. [PDF](https://abadithela.github.io/pdf/PS_AB_ACC_2019.pdf). Known to us through [3] and [4].

[6] L. Lessard, B. Recht and A. Packard. *Analysis and design of optimization algorithms via integral quadratic constraints.* SIAM Journal on Optimization 26(1) (2016), 57–95. [arXiv:1408.3595](https://arxiv.org/abs/1408.3595). Known to us through [2] and [3].

[7] K. Liu, Q. Wu, Z. Sun, M. Chen, S. Li and B. Qu. *Sharp initialization guarantees for the heavy-ball method.* [arXiv:2610.10369](https://arxiv.org/abs/2610.10369), 2026.

[8] B. Goujaud, A. Taylor and A. Dieuleveut. *Provable non-accelerations of the heavy-ball method.* [arXiv:2307.11291](https://arxiv.org/abs/2307.11291), 2023, version 2 of 2025.

[9] A. Orvieto. *Heavy-ball acceleration beyond quadratics via Verlet energies.* [arXiv:2612.10227](https://arxiv.org/abs/2612.10227), 2026.

[10] M. A. Hassouneh, E. H. Abed and H. E. Nusse. *Robust dangerous border-collision bifurcations in piecewise smooth systems.* Physical Review Letters 92 (2004), 070201. Known to us only through [12].

[11] A. Ganguli and S. Banerjee. *Dangerous bifurcation at border collision: when does it occur?* Physical Review E 71 (2005), 057202. [doi:10.1103/PhysRevE.71.057202](https://doi.org/10.1103/PhysRevE.71.057202). Known to us only through [12].

[12] S. Banerjee. Bifurcations in 2D piecewise smooth maps. Lecture slides, International Centre for Theoretical Sciences, 17 June 2018, slides 23 to 31. [PDF](https://www.icts.res.in/sites/default/files/dcs2018-2018-06-17-Soumitro-Banerjee-Talk5.pdf).

[13] J. C. Lagarias and E. Rains. *Dynamics of a family of piecewise-linear area-preserving plane maps I. Rational rotation numbers.* Journal of Difference Equations and Applications 11 (2005), 1089–1108. [arXiv:math/0301294](https://arxiv.org/abs/math/0301294). The literature session read the main results and the proof of Theorem 2.4 in the arXiv version.
