# Polyak's heavy ball fails from rest in one dimension from 9 + 4√5 on

AI-generated research · No human or peer review · Novelty not established

**Summary.** Polyak's heavy-ball method with its classical parameters is very fast on quadratic
functions, but it can fail on other strongly convex functions when the condition number $\kappa$
is large. A 2026 preprint asks whether this already happens for functions of one real variable,
started without momentum, for every $\kappa\ge9+4\sqrt5\approx17.94$. The answer is yes, and this already follows from known cycles by a short argument (Section 8). We give one explicit formula for all these $\kappa$, end point included. The failing start is delicate: in our numerical tests, runs that start very close to it
reach the minimiser. It was already known, as the preprint itself says, that the
method started at rest converges on the whole class when $\kappa<9+4\sqrt5$. We include a short proof for one variable that allows any starting values.

## 1. The question

To find the lowest point of a smooth function $f$, gradient descent takes small steps downhill.
Polyak's **heavy-ball method** [1] adds momentum: each step also repeats part of the previous
step, as a heavy ball would. For a function of one variable it reads
$$
x_{t+1}=x_t-\gamma f'(x_t)+\beta\,(x_t-x_{t-1}),\qquad t=0,1,2,\dots
$$
with a step size $\gamma$ and a momentum $\beta$. A run **starts at rest** if $x_{-1}=x_0$, so that
there is no momentum at the beginning.

Let $0<\mu<L$. We consider the class $F(\mu,L)$ of differentiable functions $f:\mathbb R\to\mathbb R$ with
$$
\mu\,(y-x)\le f'(y)-f'(x)\le L\,(y-x)\qquad\text{for all }x\le y .
$$
In words, $f$ is $\mu$-strongly convex and its derivative is $L$-Lipschitz. The derivative need not
be differentiable. Each such $f$ has exactly one minimiser. The number $\kappa=L/\mu$ is the **condition
number**. Polyak's parameters are
$$
\gamma=\frac{4}{(\sqrt L+\sqrt\mu)^2},\qquad
\beta=\left(\frac{\sqrt L-\sqrt\mu}{\sqrt L+\sqrt\mu}\right)^2 .
$$
Among constant parameters they have the best worst-case rate on the quadratic functions in $F(\mu,L)$, where the error
shrinks roughly by the factor $\sqrt\beta$ per step.

For other functions in the class the same parameters can fail. Lessard, Recht and Packard [2] gave a function of
one variable with $\kappa=25$ on which a run from rest approaches a cycle of three points and never settles.
Badithela and Seiler [3] identified the critical value $9+4\sqrt5$, with a three-point cycle of a function of one
variable exactly there. Their cycle starts with a suitable initial momentum, not at rest. Such
cycles with a moving start are also known for every larger $\kappa$ (Section 8).

Pasechnyuk-Vilensky and Takáč [5, Theorem 2.2] proved that the method, started at rest, converges for every function in the class when
$\kappa<9+4\sqrt5$, and that it fails for some function of three variables when $\kappa\ge9+4\sqrt5$. So the convergence half of the
picture was settled, in every dimension.

M. Hernanz [4, Section D.4, version 2] studies starts from rest in one dimension, proves failure for every
$\kappa\ge100$ (Theorem D there), and then writes:

> Whether Polyak's tuning fails from rest in one dimension for every $\kappa\ge9+4\sqrt5$ remains open.

*Why it matters.* Starting at rest is a natural default. A failure that needed a special initial push, or
extra dimensions, could be dismissed as artificial. The question is whether the plainest setting, one
variable and no push, is any safer. In the worst case it is not: for each such $\kappa$ there are a function and a starting point for which the run fails.

## 2. The theorem

**Theorem.** Let $0<\mu<L$ and $\kappa=L/\mu$, and let $\gamma,\beta$ be Polyak's parameters.

(a) If $\kappa\ge9+4\sqrt5$, then there are a function $f$ in $F(\mu,L)$ and a starting point $x_0$ such that the
run from rest satisfies
$$
x_{3k}\to c,\qquad x_{3k+1}\to a,\qquad x_{3k+2}\to b\qquad(k\to\infty)
$$
with three different numbers $a<b<c$. In particular the run does not converge.

(b) (Known, see below.) If $\kappa<9+4\sqrt5$, then for every $f$ in $F(\mu,L)$ and all starting values $x_{-1},x_0$ the run converges to
the minimiser of $f$.

So the method, started at rest, converges for every function in $F(\mu,L)$ if and only if $\kappa<9+4\sqrt5$.

Part (a) answers the question. The only thing we present as possibly new is its explicit formula. What was known before, as far as we found:

- *Failure from rest in one dimension:* for $\kappa=25$ [2] and for every $\kappa\ge100$ [4]. At $\kappa=49$ and $\kappa=64$ the
  preprint [4] reports verified exact examples, and numerically its construction seems to work above about $45.76$.
- *Failure from rest for every $\kappa\ge9+4\sqrt5$:* with a function of three variables [5, Theorem 2.2].
- *Part (b):* convergence below $9+4\sqrt5$ for starts at rest, in every dimension [5, Theorem 2.2], recovering the threshold of [3]. The
  source of the question [4] credits it to [5] as well. For all starting values it is stated in [3], partly from numerical solutions.

We found no earlier statement of failure from rest for every $\kappa\ge9+4\sqrt5$ with a function of one variable. Section 8 explains that it follows from the known cycles by a short argument. New here is the explicit formula, including
$\kappa=9+4\sqrt5$ itself.

## 3. A worked example

Take $L=1$ and $\mu=1/25$, so $\kappa=25$, $\gamma=25/9$ and $\beta=4/9$. Let $f'$ be the continuous, piecewise linear
function with
$$
f'(-5)=-\tfrac{129}{25},\quad f'(0)=-\tfrac{124}{25},\quad f'(16)=\tfrac{253}{25},\quad f'(32)=\tfrac{1567}{75},\quad
f'(124)=\tfrac{306}{5},
$$
linear between these points, with slope $38/41$ to the left of $-5$ and the slope of the last piece to the right of $124$. The slopes of the
five pieces are
$$
\tfrac{38}{41},\quad \tfrac1{25},\quad \tfrac{377}{400},\quad \tfrac{101}{150},\quad \tfrac{3023}{6900},
$$
all between $1/25$ and $1$. The minimiser is $1984/377\approx5.26$. Start at rest at $x_{-1}=x_0=124$. The run is
$$
124,\ -46,\ -\tfrac53,\ 32,\ -\tfrac{299}{27},\ -\tfrac{20}{81},\ \tfrac{496}{27},\ \dots
$$
or in decimals $124,\,-46,\,-1.67,\,32,\,-11.07,\,-0.25,\,18.37,\,\dots$ For instance,
$$
x_1=124-\tfrac{25}9\cdot\tfrac{306}5=124-170=-46 .
$$
Every third point obeys an exact formula:
$$
x_{3k}=16+108\left(\tfrac4{27}\right)^k,\quad
x_{3k+1}=-5-41\left(\tfrac4{27}\right)^k,\quad
x_{3k+2}=-\tfrac53\left(\tfrac4{27}\right)^k .
$$
So in exact arithmetic the run settles into the cycle $16\to-5\to0\to16$ and stays away from the minimiser. In ordinary floating-point
arithmetic, rounding errors can grow, depending on the order of the operations. In our program (`tests/robustness.py`) the run is more than $1$ away from the cycle at step $174$, and it then goes to the minimiser. Section 9 says why the run is so delicate. This is the construction below
with $q=2/3$, with all lengths multiplied by $9$. At $\kappa=25$ failure from rest was known [2]. The same formula works for
every $\kappa\ge9+4\sqrt5$.

## 4. A change of variables

Put
$$
q=\sqrt\beta=\frac{\sqrt\kappa-1}{\sqrt\kappa+1}\in(0,1),\qquad h(x)=(1+q^2)\,x-\gamma f'(x).
$$
Since $1+q=2\sqrt L/(\sqrt L+\sqrt\mu)$ and $1-q=2\sqrt\mu/(\sqrt L+\sqrt\mu)$, we have $\gamma L=(1+q)^2$ and
$\gamma\mu=(1-q)^2$. The slopes of $h$ are $1+q^2-\gamma s$, where $s$ runs over the slopes of $f'$. Because
$1+q^2-(1\pm q)^2=\mp2q$, this gives the first of two facts:
$f$ is in $F(\mu,L)$ if and only if all slopes of $h$ lie between $-2q$ and $2q$. The second is that the heavy-ball method becomes
$$
x_{t+1}=h(x_t)-q^2x_{t-1}. \qquad\qquad (1)
$$

The threshold also becomes simple. From $\sqrt\kappa=(1+q)/(1-q)$ and $9+4\sqrt5=(2+\sqrt5)^2$ we get
$$
\kappa\ge9+4\sqrt5\iff \kappa-4\sqrt\kappa-1\ge0\iff q^2+q\ge1 ,
$$
because $\kappa-4\sqrt\kappa-1=4\,(q^2+q-1)/(1-q)^2$. So the critical $q$ is $(\sqrt5-1)/2$, the reciprocal of the golden ratio.

## 5. Proof of part (a)

Assume $q^2+q\ge1$ and $q<1$. Put
$$
d=1-q^2,\qquad R=q(q+2),\qquad \theta=\frac{q^3}2 .
$$
Then $d>0$, $R>0$ and $0<\theta<1/2$.

**Step 1. The run.** Let $x_{-1}=x_0=R+12$ and, for $k\ge0$,
$$
x_{3k}=R+12\,\theta^k,\qquad x_{3k+1}=-d-(6q+d)\,\theta^k,\qquad x_{3k+2}=-\frac{qd}2\,\theta^k .
$$
The three limits are $R$, $-d$ and $0$, and $-d<0<R$.

**Step 2. The function.** Let $h$ be the continuous piecewise linear function with $h(-d)=q^2R$, with kinks at
$-d,\ 0,\ R,\ R+12\theta$, and with the following slopes, from left to right:
$$
\begin{aligned}
s_0&=-\frac{12q^2-qd/2}{6q+d},\qquad s_1=2q,\qquad s_2=-\frac{1+2q-q^2+q^4}{R},\\
s_3&=-\frac{3q+d}6,\qquad s_4=\frac{q^2(R+12)-(6q+d)+2(3q+d)\theta}{12(1-\theta)} .
\end{aligned}
$$

**Step 3. All slopes lie between $-2q$ and $2q$.**

- $s_0$: we have $|12q^2-qd/2|\le12q^2+2qd=2q(6q+d)$.
- $s_1$: clear.
- $s_2$: the numerator is positive, and $2qR-(1+2q-q^2+q^4)=(q^2+q-1)(1+3q-q^2)\ge0$. This is where the threshold
  enters. At the critical $q$ the slope is exactly $-2q$.
- $s_3$: by assumption $d=1-q^2\le q$, so $3q+d\le12q$.

For $s_4$ let $N$ be the numerator. Then
$$
\begin{aligned}
24q(1-\theta)-N&=(1-q)\,(1+31q+18q^2+15q^3-q^4)\ge0,\\
24q(1-\theta)+N&=-1+18q+13q^2+3q^3-8q^4-q^5>0 .
\end{aligned}
$$
For the second line, $q\ge1/2$ gives $18q>1$, and $13q^2+3q^3>8q^4+q^5$ because $q<1$.

**Step 4. The run satisfies (1).** The slopes give $h(0)=q^2R+2qd=R-q^2d$, because $R=q^2+2q$ and
$R-q^2R=dR=q^2d+2qd$. They also give $h(R)=h(0)+s_2R=-d$. Now check the four kinds of points.

- *At $x_{3k+1}\le-d$.* Here $h(x_{3k+1})=q^2R+(12q^2-qd/2)\,\theta^k=x_{3k+2}+q^2x_{3k}$.
- *At $x_{3k+2}$, which lies in $[-d,0]$.* Here $h(x_{3k+2})=R-q^2d-q^2d\,\theta^k$. On the other hand, $12\theta=6q^3$ gives
  $x_{3k+3}+q^2x_{3k+1}=R+6q^3\theta^k-q^2d-(6q^3+q^2d)\,\theta^k$, which is the same number.
- *At $x_{3k}$ with $k\ge1$, which lies in $[R,R+12\theta]$.* Here $h(x_{3k})=-d-(6q+2d)\,\theta^k$. On the other hand,
  $x_{3k+1}+q^2x_{3k-1}=-d-(6q+d)\,\theta^k-\tfrac{q^3d}2\,\theta^{k-1}$, which is the same number since $q^3/2=\theta$.
- *At $x_0=R+12$, with $x_{-1}=x_0$.* Here $h(x_0)=-d-(6q+2d)\,\theta+12(1-\theta)\,s_4=q^2(R+12)-d-(6q+d)=x_1+q^2x_{-1}$.

So (1) holds for every $t\ge0$. Define $f'(x)=((1+q^2)x-h(x))/\gamma$ and let $f$ be an antiderivative of $f'$. By Section 4, $f$ is in
$F(\mu,L)$ and the $x_t$ are its heavy-ball run from rest. This proves (a), with the limits $-d<0<R$. $\square$

**Where the formula comes from.** The points $R,-d,0$ form a three-point cycle of (1). Heavy ball can be run backwards when $\beta\ne0$,
so a run from rest cannot land on this cycle, because the cycle contains no two equal consecutive points. It can only approach it. Near the cycle the method is linear on each
piece, and the differences from the cycle are chosen as an eigenvector of three consecutive steps with eigenvalue $\theta=q^3/2$. Only the
first point has to be special, and it lies far enough to the right that the last piece of $h$ can be bent to produce a start at rest.

## 6. Proof of part (b)

This half was known. For starts at rest it is proved in every dimension in [5, Theorem 2.2]. For all starting values it is stated in [3], where the range
below the threshold rests on numerical solutions of a matrix inequality. We give a proof for one variable and all starting values, so that the formal
statement covers both halves.

Assume $q^2+q<1$. The function $(1+q^2)x-h(x)=\gamma f'(x)$ has a unique zero $z$, the minimiser of $f$. Put
$$
y_t=x_t-z,\qquad w(y)=\frac{h(y+z)-h(z)}{2q}.
$$
Then $|w(u)-w(v)|\le|u-v|$, $w(0)=0$, and (1) becomes
$$
y_{t+1}+q^2y_{t-1}=2q\,w_t,\qquad w_t=w(y_t). \qquad (2)
$$

**Step 1. An inequality.** Let $W(y)=\int_0^yw$. For all $u,v$, with $\Delta=v-u$ and $\delta=w(v)-w(u)$,
$$
W(v)-W(u)\ \ge\ w(u)\,\Delta+\frac{\Delta\delta}2-\frac{\Delta^2-\delta^2}4 . \qquad (3)
$$
To see this, note that $W(s)\ge W(u)+w(u)(s-u)-\tfrac12(s-u)^2$ and $W(v)\ge W(s)+w(v)(v-s)-\tfrac12(v-s)^2$ for every $s$, because $w$ is
$1$-Lipschitz. Take $s=u+(\Delta-\delta)/2$ and add. Now let
$$
\Phi(y)=\tfrac12\left(y^2-w(y)^2\right)+2W(y)-y\,w(y).
$$
From (3) with $u=y$, $v=0$ we get $\Phi(y)\le y^2-w(y)^2$. From (3) with $u=y_t$, $v=y_{t+1}$ we get
$$
\Phi(y_t)-\Phi(y_{t+1})\le(y_t+w_t)\bigl[(y_t-w_t)-(y_{t+1}-w_{t+1})\bigr]. \qquad (4)
$$

**Step 2. A decreasing quantity.** Let $V_t=S(y_{t-1},y_t,y_{t+1})-4q^2\,\Phi(y_t)$, where
$$
\begin{aligned}
S(u,v,s)={}&\left(\tfrac{q^2}2-q^4\right)u^2+(q^4-q^3-q^2+q)\,uv-(q^3+q^2+q)\,us\\
&+\left(-\tfrac{q^4}2+q^3+2q^2+q+\tfrac12\right)v^2+(q^3+q^2-q-1)\,vs-\tfrac{q^2}2\,s^2 .
\end{aligned}
$$
Insert (2) into (4) to remove $w_t$ and $w_{t+1}$, and expand. The result is
$$
V_t-V_{t+1}\ \ge\ \tfrac12E_t^2+2q\,(1-q-q^2)\,(y_{t+1}-y_t)^2, \qquad (5)
$$
where $E_t=e_t-e_{t+1}$ and $e_t=q\,y_{t+1}+(1-q^2)\,y_t+q\,y_{t-1}$. The factor $1-q-q^2$ is positive by assumption.

**Step 3. It is bounded below.** By Step 1 and (2),
$$
V_t\ \ge\ S(y_{t-1},y_t,y_{t+1})-(2q\,y_t)^2+(y_{t+1}+q^2y_{t-1})^2 .
$$
The right side is a quadratic form in $(y_{t-1},y_t,y_{t+1})$. The leading principal minors of its symmetric matrix are
$$
\frac{q^2}2,\qquad \frac{q^3(1-q)(q^4-q^3-q^2+q+4)}4,\qquad \frac{q^3(1-q)^3(q^3+2q+1)}2 ,
$$
all positive for $0<q<1$. Hence the form is positive definite and $V_t\ge0$.

**Step 4. Conclusion.** By (5) the numbers $V_t$ decrease, and they are nonnegative, so $V_t-V_{t+1}\to0$ and therefore $y_{t+1}-y_t\to0$. By
(2) and $|w_t|\le|y_t|$,
$$
(1-q)^2|y_t|\le\left|(1+q^2)y_t-2q\,w_t\right|=\left|(y_t-y_{t+1})+q^2(y_t-y_{t-1})\right|\to0 .
$$
So $x_t\to z$. $\square$

## 7. What is checked and how

The proof assistant Lean 4, with its library Mathlib, checks:

- part (a) for all real $0<\mu$ and $L$ with $L/\mu\ge9+4\sqrt5$, with $f$ differentiable, $f-\tfrac\mu2x^2$ convex and $f'$ $L$-Lipschitz, and with
  the three different limits;
- part (b) for all real $0<\mu<L$ with $L/\mu<9+4\sqrt5$, in the form that every run converges to a point $z$ with $f'(z)=0$;
- the equivalence for runs from rest.

The formal sequence starts with $x_{-1}$ at index $0$, so every index is one higher than here.

Written only: that a point with $f'(z)=0$ is the minimiser, which is standard for convex functions, the comparison of the formal class with the class $F(\mu,L)$ of Section 1, the
worked example, the remarks on where the formula comes from, the short arguments in Sections 8 and 9 (failure from rest from the known cycles, the eigenvalue $2q^3$, intervals of failing starts), and all statements about earlier work. The Lean proof of Step 3 in Section 6 uses
squares instead of minors.

A short program (`tests/check.py`, exact rational arithmetic) rebuilds $f'$ from the points of the run for $q=0.619,0.620,\dots,0.999$ and
finds all slopes between $\mu$ and $L$. For two values of $q$ below the critical one it finds a violation, as it should. It also checks
the worked example and, at random rational points, the identity behind (5). A second program (`tests/robustness.py`, numerical only) makes the tests of nearby starts reported in Section 9.

## 8. Prior work and credit

The threshold $9+4\sqrt5$ and the three-point cycle at the threshold are due to Badithela and Seiler [3]. For every $\kappa\ge9+4\sqrt5$, a
three-point cycle of a function of one variable, entered with a suitable initial momentum, follows by a short calculation from earlier results:
Proposition 1 of Seiler and Carrasco [9] of 2020 with period three, or [8, Theorem 4.1], or [4, Lemma 6] with period three. At Polyak's parameters their condition becomes $(q^2+q-1)(1+3q-q^2)\ge0$, the inequality we use for
$s_2$ in Section 5. So neither the cycle nor this inequality is new. Even the bare answer to the question follows from the known cycles by a short argument, which we found nowhere in print. The method is a homeomorphism $T$ of the plane of pairs $(x_t,x_{t-1})$ that multiplies areas by $q^2$, and starts at rest are the points of the diagonal. For $\kappa>9+4\sqrt5$ the cycle can be made attracting [4, Section D.1]. Take the connected piece of its basin around a point of the cycle. It is mapped onto itself by $T^3$, so its area is infinite and it is unbounded. If $f'$ is first changed far away, with slopes still between $\mu$ and $L$, so that $T$ is there, up to a bounded error, a linear map with eigenvalues $qe^{\pm\mathrm i\omega}$ and $\omega/\pi$ irrational, then $T^{-1}$ turns distant points around the origin. So the piece has points on both sides of the diagonal and meets it. At $\kappa=9+4\sqrt5$ a similar argument with the complement of the basin of the minimiser shows that some run from rest does not converge. What the formula of Section 5 adds is an explicit run for every $\kappa$ in the range, and the approach to a three-point cycle at the end point too. A run
from rest that fails in this way was given for $\kappa=25$ by Lessard, Recht and Packard [2]. Convergence below the threshold in every dimension, and failure
from rest in three dimensions from the threshold on, are in [5, Theorem 2.2]. The question and the case $\kappa\ge100$ are due to Hernanz [4], whose
run lands exactly on a cycle of period five that contains a repeated point. Liu and coauthors [6] show at $\kappa=100$ that every start from rest in a certain
interval is attracted to a three-point cycle.
Goujaud, Taylor and Dieuleveut [7] raised the question whether any constant parameters accelerate the method in one dimension. That question
was answered negatively in 2026 by Fotopoulos and coauthors [8], and Liu and coauthors [6, Appendix F] gave another proof (see [4, Appendix D] for the history). It is a different question from the one here.

Someone who works on this topic will find each step routine: the change of variables, the check of five slopes, and the
quadratic certificate in part (b), whose frequency form at the threshold is the inequality $\cos3\omega\le1$. New to us is that one explicit formula covers the whole range.

We found no earlier proof of part (a) for all $\kappa\ge9+4\sqrt5$. Novelty is not established.

## 9. Limits

- The function $f$ in part (a) has a continuous, piecewise linear derivative. It is not twice differentiable. We do not treat smoother
  functions.
- We exhibit one starting point for each $\kappa$, and it is delicate. Near the cycle, three steps of the method also have the eigenvalue $2q^3$, which is
  larger than $\theta$, and in its direction a run leaves the region where our formulas hold. In numerical tests with 500 digits at
  $\kappa=9+4\sqrt5,18,25,49,75,100,1000$, runs from rest that start $10^{-20}$ to either side of our $x_0$ end at the minimiser. So the example
  shows that failure is possible, not that it is likely. Some earlier examples are stronger in this respect. At $\kappa=25$ the
  cycle in [2] is attracting, and failure is reported there for all starts from rest between $3.07$ and $3.46$. At $\kappa=100$ a whole interval of
  starts from rest fails [6]. For every $\kappa\ge100$ the same follows from the cycle in [4, Theorem D] by a short argument: make the slope of $f'$ equal to $\mu$ near the
  points of the cycle, a step that [4, Section D.1] describes for other cycles. That step also gives attracting three-point cycles for every
  $\kappa>9+4\sqrt5$, and if $f'$ is also changed far away as in Section 8, a whole interval of starts from rest reaches such a cycle, because its basin is open. The first version of this study left open whether a whole interval of starts from rest can fail for every $\kappa\ge9+4\sqrt5$. The later study OAMD-2026-0061 answers this, end point included: it can.
- The run in part (a) stays bounded. In three dimensions, for $\kappa>9+4\sqrt5$, the distance to the minimiser can grow exponentially [5]. The first version of this study left open whether this can happen in one dimension. The later study OAMD-2026-0061 shows that it can for every $\kappa>73.01$ and that every run is bounded for $\kappa\le9+4\sqrt5$. It leaves the question open for $9+4\sqrt5<\kappa\le73.004$.
- Only Polyak's parameters are treated. The other open questions in [4], such as the best rate of the method in one dimension over
  all constant parameters, are not touched.

## 10. References

[1] B. T. Polyak. *Some methods of speeding up the convergence of iteration methods.* USSR Computational Mathematics and Mathematical Physics
4(5) (1964), 1–17. [doi:10.1016/0041-5553(64)90137-5](https://doi.org/10.1016/0041-5553(64)90137-5). Known to us through [2] and [4].

[2] L. Lessard, B. Recht and A. Packard. *Analysis and design of optimization algorithms via integral quadratic constraints.* SIAM Journal on
Optimization 26(1) (2016), 57–95. [arXiv:1408.3595](https://arxiv.org/abs/1408.3595). The example is in Section 4.6 and Appendix B, by the numbering cited in [4].

[3] A. Badithela and P. Seiler. *Analysis of the heavy-ball algorithm using integral quadratic constraints.* American Control Conference (2019), 4081–4085.
[PDF](https://abadithela.github.io/pdf/PS_AB_ACC_2019.pdf).

[4] M. Hernanz. *The optimal rate constant of heavy-ball momentum on smooth strongly convex functions.*
[arXiv:2611.12310v2](https://arxiv.org/abs/2611.12310v2), 30 November 2026.

[5] D. Pasechnyuk-Vilensky and M. Takáč. *Two answers on heavy-ball dynamics.* [arXiv:2610.09912](https://arxiv.org/abs/2610.09912), 2026.

[6] K. Liu, Q. Wu, Z. Sun, M. Chen, S. Li and B. Qu. *Sharp initialization guarantees for the heavy-ball method.*
[arXiv:2610.10369](https://arxiv.org/abs/2610.10369), 2026.

[7] B. Goujaud, A. Taylor and A. Dieuleveut. *Open problem: Two riddles in heavy-ball dynamics.*
[arXiv:2502.19916](https://arxiv.org/abs/2502.19916), 2025.

[8] K. Fotopoulos, M. Helcig, K. Deck and J. Alsbach. *Non-acceleration of the heavy-ball method in 1D.*
[arXiv:2610.25104](https://arxiv.org/abs/2610.25104), 2026.

[9] P. Seiler and J. Carrasco. *Construction of periodic counterexamples to the discrete-time Kalman conjecture.* IEEE Control Systems Letters
5(4) (2021), 1291–1296. [doi:10.1109/LCSYS.2020.3033443](https://doi.org/10.1109/LCSYS.2020.3033443), [arXiv:2009.02468](https://arxiv.org/abs/2009.02468), 2020. We used the arXiv version.
