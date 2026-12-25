# An exact gain curve for a switched linear system, and a gain jump in the plane

*A note on Problem 4.1 of J. P. Hespanha. The first answer to the question treated here that we know of is not ours: it is the preprint of Sen Cao of 3 December 2026, [doi:10.5281/zenodo.24816076](https://doi.org/10.5281/zenodo.24816076).*

AI-generated research · No human or peer review · No discovery is claimed

**Summary.** A switched linear system jumps between several linear modes. If every mode must stay active
for at least a time $\tau$, the *dwell time*, the system can amplify its input only up to some worst-case
factor $g(\tau)$. In 2004 João Hespanha asked whether $g$ is convex, and whether it is smooth or at least
continuous. In December 2026 Sen Cao showed that all three can fail, and that $g$ is continuous if every mode can be observed, in a uniform sense. This note adds simple
examples in the plane. For the first, $g(\tau)=\tau/\sinh\tau$ exactly for $\tau>0$, which is not convex. For the second, $g$ is
infinite below a prescribed dwell time $T$ and exactly $1$ from $T$ on. Lean checks both. A written argument shows that the failure of
convexity survives small changes of the matrices.

## 1. The question

Many machines are controlled by switching: a gearbox, a power converter, a thermostat, or an aircraft that
changes controllers during a flight. Between two switches the machine follows one of finitely many linear laws, its
**modes**. Each mode may be harmless by itself. Switching at bad moments can still pump energy into the system, a
little like pushing a swing in time with its motion. A standard safeguard is a **dwell time**: after each
switch the system must wait at least a time $\tau$ before it switches again. A longer dwell time leaves
fewer possibilities for bad switching. How does the worst case improve as $\tau$ grows?

In formulas, let $P$ be a finite set of modes, with real matrices $A_p,B_p,C_p$ for $p\in P$. A **switching signal** is a
piecewise constant function $\sigma:[0,\infty)\to P$, with finitely many switches in every bounded interval. The
switched system is
$$
x'(t)=A_{\sigma(t)}x(t)+B_{\sigma(t)}u(t),\qquad y(t)=C_{\sigma(t)}x(t),\qquad x(0)=0.
$$
Here $u$ is the input, $x$ the state and $y$ the output. The **energy** of a function $f$ is $\int_0^\infty|f(t)|^2\,dt$, and
inputs have finite energy. Let $S[\tau]$ be the set of signals for which any two switching times are at least $\tau$
apart. For $\tau=0$ this is no restriction. The time from $0$ to the first switch may be shorter than $\tau$. (Theorems 1 and 2 stay true if this is forbidden,
because all signals used in the lower bounds below have a first interval of length at least $\tau$.) The **gain** $g(\tau)$ is the smallest number
$\gamma\in[0,\infty]$ with
$$
\int_0^\infty|y|^2\,dt\ \le\ \gamma^2\int_0^\infty|u|^2\,dt
$$
for all inputs $u$ and all signals $\sigma\in S[\tau]$. If $\tau$ grows, $S[\tau]$ shrinks, so $g$ never increases.

This is Problem 4.1 of the collection *Unsolved Problems in Mathematical Systems and Control Theory* [1]. There all matrices $A_p$ are
**Hurwitz**: their eigenvalues have negative real part, so every mode is stable. (A term $D_\sigma u$ in the output is allowed there. It is
zero in our examples.) Hespanha lists three questions as open. The third reads:

> Is g a convex function? Is it smooth (or even continuous)?

A convex function lies below its chords. If $g$ were convex, then the gains at two dwell times would bound the gain at
every dwell time in between. Hespanha names indirect methods to bound $g$ as one reason for the question.

Chitour, Mason and Sigalotti [2] proved (first version on arXiv in 2015) that $g:[0,\infty)\to[0,\infty]$ is always continuous from the
right (Proposition 32 there). In their conclusion they write that "the continuity of the gain function [...] is still open".

**The answer by Cao.** The preprint [3] of Sen Cao, dated 3 December 2026 and public since 4 December, answers all three parts of the question.

- *Continuous?* Yes at all dwell times beyond the threshold above which the unforced system is uniformly exponentially stable, and everywhere for minimal, uniformly observable systems (Theorem 1 and Corollary 1 there). No in general: a system with three modes in
  dimension $3$ has $g=\infty$ on $[0,1)$ and $g(1)\le\sqrt{3/2}$ (Theorem 2).
- *Convex?* No. A system with two modes in the plane has $g(1.3)$ larger than the mean of $g(0)$ and $g(2.6)$ by more than $57$. The proof uses interval arithmetic on a computer (Theorem 3).
- *Smooth?* No, even if every mode is observable (Theorem 4).

**Why this is a note.** We found our examples without knowing [3], but [3] came first. What this note adds is smaller:

- a system for which the whole curve is known, $g(\tau)=\tau/\sinh\tau$, so that a pocket calculator is enough to check the failure of convexity,
- a jump that already occurs in the plane, at any prescribed dwell time $T$, with the exact values $\infty$ and $1$,
- the remark that the failure of convexity survives small changes of all matrices,
- a formal proof in Lean of the first two points.

The free choice of $T$ is not progress in itself: by the scaling identity in Section 7, a change of the time scale moves the jump of [3] to any dwell time as well.

## 2. The results

In both systems the state is a point $(x_1,x_2)$ of the plane, input and output are numbers, the only eigenvalue of every $A_p$ is $-1$, and
all off-diagonal entries of $A_p$ and all entries of $B_p$ and $C_p$ are nonnegative.

**Theorem 1 (a closed form that is not convex).** Take two modes with
$$
A_1=\begin{pmatrix}-1&0\\0&-1\end{pmatrix},\quad B_1=\begin{pmatrix}1\\0\end{pmatrix},\quad C_1=\begin{pmatrix}0&1\end{pmatrix},
\qquad
A_2=\begin{pmatrix}-1&0\\4&-1\end{pmatrix},\quad B_2=0,\quad C_2=0.
$$
Then
$$
g(\tau)=\frac{\tau}{\sinh\tau}\quad\text{for every }\tau>0,\qquad g(0)=1 .
$$
This function is finite but not convex on $[0,\infty)$: its value at $1$ is $0.8509\ldots$, while the mean of its values at $0$ and $2$ is $0.7757\ldots$

**Theorem 2 (a jump).** Let $T>0$ and $k=2\sinh(T)/T$. Take three modes with
$$
A_1=\begin{pmatrix}-1&0\\0&-1\end{pmatrix},\quad B_1=\begin{pmatrix}1\\0\end{pmatrix},\quad C_1=\begin{pmatrix}1&0\end{pmatrix},
\quad
A_2=\begin{pmatrix}-1&k\\0&-1\end{pmatrix},\quad
A_3=\begin{pmatrix}-1&0\\k&-1\end{pmatrix},
$$
and $B_2=B_3=0$, $C_2=C_3=0$. Then
$$
g(\tau)=\infty\quad\text{for }0\le\tau<T,\qquad g(\tau)=1\quad\text{for }\tau\ge T .
$$
So $g$ is not continuous at $T$.

Theorem 2 has the same mechanism as Theorem 2 of [3], with the same pair of growing coordinates and, for $T=1$, the same constant $k=2\sinh1$. The difference is that here
the state that is excited and observed is one of the two that grow. So two dimensions are enough, and $g$ can be computed.

The next statements are written, not checked by Lean. Proposition 3 is known.

**Proposition 3 (Cao [3], Theorem 1 and Corollary 1).** Let the set of modes be finite, let $\tau_0>0$, and suppose that $x'=A_\sigma x$ with signals in $S[\tau_0]$ is uniformly
exponentially stable. Then $g$ is Lipschitz near $\tau_0$. Consequently, by results of [2], if every pair
$(C_p,A_p)$ is observable, then $g:[0,\infty)\to[0,\infty]$ is continuous.

The pair $(C,A)$ is **observable** if the output $Ce^{At}x$ is identically zero only for $x=0$. The finiteness of $P$ can be replaced by a common bound for all matrices in the first statement, and Cao assumes only that. Without
a bound it fails: the modes $x'=-x+pu$, $y=x$ with $p=1,2,3,\ldots$ give a uniformly exponentially
stable system with $g=\infty$ everywhere.

**Proposition 4 (the failure of convexity is robust).** Every two-mode system whose matrices are close enough to those of Theorem 1 has a
finite gain function that is not convex. Among these systems there are some in which every mode is Hurwitz, controllable and observable.

**Example 5 (a corner at a known place).** Add to the system of Theorem 1 a third state $x_3$, a second input $u_2$ and a second output $y_2$. In mode 1 let $x_3'=-x_3+u_2$ and $y_2=\frac12x_3$. In mode 2 let
$x_3'=-x_3$ and $y_2=0$. Then
$$
g(\tau)=\max\left(\frac{\tau}{\sinh\tau},\ \frac12\right)\quad\text{for every }\tau>0,\qquad g(0)=1 .
$$
This function is finite and continuous, but it has a corner at the point $\tau^*=2.1773\ldots$ where $\sinh\tau^*=2\tau^*$. The idea of adding a separate channel is also that of Theorem 4 of [3]. That theorem goes further, because
all modes there are observable. Here the curve and the corner are explicit.

## 3. A worked example

Take the system of Theorem 1 with $\tau=1$. The formula gives $g(1)=1/\sinh1=0.8509\ldots$ Here is a signal that
reaches this gain. Start at $x=(1,\ 0.6261)$.

- *Mode 2 for one unit of time.* Nothing goes in and nothing comes out. The state moves to $(0.3679,\ 1.7018)$. The mode has carried part of the
  first coordinate over to the second.
- *Mode 1 for one unit of time, with input $u=2x_1$.* The first coordinate grows back from $0.3679$ to $1$, and the second one decays from $1.7018$ to
  $0.6261$ while it is read off as output.

The state is back where it started, so this can be repeated for ever. Each round uses the input energy $2(1-e^{-2})=1.7293$ and
delivers the output energy $1.2521$. The ratio is $1/\sinh^21=0.7241$, the square of the gain. The start needs some energy too, but only once, so
its share tends to zero.

The proof below shows that no other signal and no other input do better. The reason is a stored energy
that no step of this cycle wastes.

For Theorem 2 take $T=1$, so $k=2\sinh1=2.3504$. Now the harmful part is modes 2 and 3 in turn, with no input at all. If each lasts $0.9$, a state with positive coordinates grows in length
by a factor that tends to about $1.04$ per round of two modes, without limit. If each lasts exactly $1$, one starting direction comes back unchanged after every round, and
every other start loses length. If each lasts $1.1$, everything dies out.

## 4. Two lemmas

**Shears.** For a number $k$ we have
$$
\exp\left(t\begin{pmatrix}-1&0\\k&-1\end{pmatrix}\right)=e^{-t}\begin{pmatrix}1&0\\kt&1\end{pmatrix},
$$
and the transposed formula for the transposed matrix.

**Lemma A.** Let $t\ge0$, $E=e^t$ and $0\le w\le2\sinh t$. Then for all real $q,z$
$$
(z+wq)^2+q^2\le E^2(q^2+z^2).
$$
*Proof.* For $t=0$ both sides agree. Let $t>0$ and $v=2\sinh t=E-1/E$, so $E^2-1=vE$. The claim says that $(E^2-1)(q^2+z^2)-2wqz-w^2q^2$ is
nonnegative. Since $0\le w\le v$, this expression is at least
$$
vE(q^2+z^2)-2v|qz|-v^2q^2=v\left(\frac{q^2}{E}-2|qz|+Ez^2\right)=\frac vE\,\bigl(|q|-E|z|\bigr)^2\ge0.\qquad\square
$$

In words: the shear $(q,z)\mapsto e^{-t}(q,z+wq)$ does not increase the length of a vector as long as $w\le2\sinh t$.

**Lemma B.** The function $t\mapsto\sinh(t)/t$ is strictly increasing on $(0,\infty)$, and $\sinh t\ge t$ for $t\ge0$.

*Proof.* $\sinh$ is strictly convex on $[0,\infty)$ and $\sinh0=0$, so the slopes of its chords from the origin increase. They start from the derivative
$\cosh0=1$. $\square$

## 5. Proof of Theorem 1

**Step 1. The gain is at most $\tau/\sinh\tau$.** Let $\tau>0$ and $\Gamma=\tau/\sinh\tau$. As stored energy we use
$$
V(x)=2\Gamma^2x_1^2+\tfrac12x_2^2 .
$$
*Mode 1.* Here $x_1'=-x_1+u$, $x_2'=-x_2$ and $y=x_2$. For almost every $t$
$$
\frac{d}{dt}V=\Gamma^2(-4x_1^2+4x_1u)-x_2^2=\Gamma^2u^2-y^2-\Gamma^2(2x_1-u)^2\le\Gamma^2u^2-y^2 .
$$
*Mode 2.* There is no input and no output. If the mode lasts for a time $t$, it takes $(x_1,x_2)$ to $e^{-t}(x_1,x_2+4tx_1)$. By Lemma A with $q=2\Gamma x_1$, $z=x_2$ and
$w=2t/\Gamma$, the value of $V$ does not increase if $t\le\Gamma\sinh t$. By Lemma B this holds for every $t\ge\tau$.

*Together.* Write $U(t)=\int_0^tu^2$ and $Y(t)=\int_0^ty^2$. We claim that
$$
Y(t)+V(x(t))\le\Gamma^2U(t)
$$
at every switching time $t$ and at every time $t$ in mode 1. This holds at $t=0$. Intervals in mode 1 preserve it by the first
computation. A completed interval in mode 2 either starts at time $0$, and then $x$ stays $0$, or it lies between two switching
times and lasts at least $\tau$. In both cases the claim is preserved. During an unfinished interval in mode 2 the output is
zero, so $Y(t)\le\Gamma^2U(t)$ remains true although $V$ may be larger for a while. Hence $Y(t)\le\Gamma^2U(t)$ for all $t$, and $g(\tau)\le\Gamma$.

For $\tau=0$ the same argument works with $\Gamma=1$, because $t\le\sinh t$.

**Step 2. The gain is at least $\tau/\sinh\tau$.** Let $\tau>0$. The definition of $\Gamma$ can be written as
$$
4\tau e^{-\tau}=2\Gamma(1-e^{-2\tau}).
$$
Start a round at $x=(1,\,2\Gamma e^{-\tau})$. Mode 2 for the time $\tau$ leads to
$$
e^{-\tau}\,(1,\ 2\Gamma e^{-\tau}+4\tau)=(e^{-\tau},\,2\Gamma).
$$
Then mode 1 for the time $\tau$ with input $u=2x_1$ gives $x_1'=x_1$ and $x_2'=-x_2$, and leads back to $(1,2\Gamma e^{-\tau})$. The input and output energies
of the round are
$$
\int_0^\tau4e^{2(s-\tau)}ds=2(1-e^{-2\tau})=:c,\qquad\int_0^\tau4\Gamma^2e^{-2s}ds=\Gamma^2c .
$$
The starting point can be reached from $0$ with a finite input energy $c_0$, by mode 1, mode 2 and mode 1, each for the time $\tau$: the first one charges $x_1$, the second one
produces the right amount of $x_2$, and the third one corrects $x_1$. After $M$ rounds we switch the input off and stay in mode 1.
Therefore
$$
g(\tau)^2\ge\frac{M\Gamma^2c}{c_0+Mc}\longrightarrow\Gamma^2\qquad(M\to\infty).
$$
Finally $g(0)\ge g(\tau)=\tau/\sinh\tau$ for all $\tau>0$, and the right side tends to $1$ as $\tau\to0$. So $g(0)=1$.

**Step 3. The function is not convex.** Put $s=\sinh1$ and $c=\cosh1$. Since $\sinh2=2sc$, convexity would give
$$
\frac1s\le\frac12\left(1+\frac1{sc}\right),\qquad\text{that is}\qquad c\,(2-s)\le1 .
$$
But $c>1.5$ and $s<1.21$, so the left side is larger than $1.18$. $\square$

## 6. Proof of Theorem 2

**Step 1. The gain is at most $1$ for $\tau\ge T$.** Take $V(x)=x_1^2+x_2^2$. In mode 1
$$
\frac d{dt}V=-2x_1^2+2x_1u-2x_2^2\le u^2-x_1^2=u^2-y^2 .
$$
In modes 2 and 3 there is no input and no output, and Lemma A with $w=kt$ shows that $V$ does not increase over a time $t$ with $kt\le2\sinh t$. Since $k=2\sinh(T)/T$, Lemma B
says that this holds for every $t\ge T$. The bookkeeping of Section 5, Step 1, gives $g(\tau)\le1$.

**Step 2. The gain is at least $1$ for every $\tau$.** Stay in mode 1 for ever. Raise $x_1$ from $0$ to $1$ and then keep it there with $u=1$. For a long time the output energy
and the input energy both grow at rate $1$, so their ratio tends to $1$.

**Step 3. The gain is infinite for $\tau<T$.** As $g$ does not increase, we may assume $0<\tau<T$. Put $R=e^\tau$ and $w=k\tau$. By
Lemma B, $w>2\sinh\tau=R-1/R$. Mode 3 followed by mode 2, each for the time $\tau$, multiplies the state by $R^{-2}M$ with
$$
M=\begin{pmatrix}1&w\\0&1\end{pmatrix}\begin{pmatrix}1&0\\w&1\end{pmatrix}=\begin{pmatrix}1+w^2&w\\w&1\end{pmatrix}.
$$
Let $K=1+wR$, so $K>R^2$. We compare $M$ applied to the vector $(R,1)$ with $K(R,1)$. The second entries are both $K$. The first entry of the former
is $R+wK$, and
$$
R\,(R+wK-KR)=(K-1)(K-R^2)>0 .
$$
So $M(R,1)\ge K(R,1)$ in both coordinates. As $M$ has positive entries, $x\ge\lambda(R,1)$ implies $Mx\ge\lambda K(R,1)$. So the largest
$\lambda$ with $x\ge\lambda(R,1)$ grows in every double step by a factor of at least $K/R^2>1$. It is positive as soon as both coordinates are positive, and then the state grows without limit.

Now let mode 1 raise the state from $0$ to $(1,0)$, using some finite energy. Then apply $j$ double steps, without input. The first of them makes both coordinates positive. Finally stay in mode 1
for the time $\tau$, still without input. The output energy of this last part is $\tfrac12x_1^2(1-e^{-2\tau})$, which tends to infinity with $j$. The
input energy does not depend on $j$. Hence $g(\tau)=\infty$. $\square$

## 7. Proofs of the written statements

**Proof of Proposition 3.** We include a short proof, because Proposition 4 uses the same estimate. It is essentially the proof in [3].

*Scaling.* Let $\theta>0$. If $\sigma$ has dwell time $\theta\tau_0$, then $s\mapsto\sigma(\theta s)$ has dwell time
$\tau_0$, and $s\mapsto x(\theta s)$ solves the system with matrices $\theta A_p,\theta B_p,C_p$ and input $u(\theta s)$. Input and output energy are
both divided by $\theta$. Writing the system as an index, we get the exact identity
$$
g_{(A,B,C)}(\theta\tau_0)=g_{(\theta A,\theta B,C)}(\tau_0).
$$
So changing the dwell time is the same as changing the matrices a little at a fixed dwell time. Wirth [4] used the same exchange (Lemma 12 there) for the growth rate of systems without input.

*Perturbation.* Let $\Phi_\sigma(t,s)$ be the transition matrix of $x'=A_\sigma x$ from time $s$ to time $t$. By assumption $\|\Phi_\sigma(t,s)\|\le Le^{-a(t-s)}$ with constants $L,a>0$ that
do not depend on $\sigma\in S[\tau_0]$. If all matrices change by at most $\varepsilon$, then the variation of constants formula and Gronwall's inequality show, for small $\varepsilon$, that
the kernel $C_{\sigma(t)}\Phi_\sigma(t,s)B_{\sigma(s)}$ changes by at most a constant times $\varepsilon\,(1+t-s)\,e^{-a(t-s)/2}$. By Young's inequality the operator that takes $u$ to $y$ changes in norm by $O(\varepsilon)$,
uniformly in $\sigma$. So the gain at the dwell time $\tau_0$ changes by $O(\varepsilon)$. The same holds near every system close to the given one, with common constants. With the scaling identity this
says that $g$ is Lipschitz near $\tau_0$.

*Consequence.* Suppose that every pair $(C_p,A_p)$ is observable. This is inherited by a minimal realisation, which is obtained by restricting to an invariant subspace, and it
is the uniform observability condition of [2] (Remark 24 there). Theorem 27 of [2] then says that $g(\tau)<\infty$
holds only if the unforced minimal system with dwell time $\tau$ is uniformly exponentially stable. A system and its minimal realisation have the same gain. So $g$ is continuous at every $\tau_0>0$ with
$g(\tau_0)<\infty$. If $g(\tau_0)=\infty$, then $g=\infty$ on $[0,\tau_0]$ because $g$ does not increase, so $g$ is continuous from the left. Continuity from the right, also at $\tau_0=0$,
is Proposition 32 of [2]. $\square$

In Theorem 2 no mode is observable: modes 2 and 3 have no output, and the output of mode 1 does not show $x_2$. By Proposition 3, a jump is impossible without at least one mode that is not observable. At the dwell time $T$ the unforced system is only marginally stable, but the marginal motion
passes unseen through the two modes that have no output.

**Proof of Proposition 4.** In Theorem 1 every product of transition matrices satisfies $\|\Phi_\sigma(t,s)\|\le(1+4(t-s))e^{-(t-s)}$, for every signal, because $A_1$ and $A_2$ commute. The perturbation
argument above therefore works for $\tau_0=0$ and hence for all dwell times at once. If all six matrices
change by at most $\varepsilon$, then $g$ changes by $O(\varepsilon)$, uniformly in $\tau\ge0$. For small $\varepsilon$ the strict inequality
$g(1)>\frac12(g(0)+g(2))$ survives. Being Hurwitz survives small changes, and arbitrarily small changes make every mode
controllable and observable. $\square$

**Proof for Example 5.** The new state does not interact with the old ones. For each signal, the input energy and the output energy are sums of an old part and a new part. So the gain is the larger of the
gains of the two parts. The old part has the gain of Theorem 1. For the new part take $V=\frac14x_3^2$. In mode 1
$$
\frac d{dt}V=\tfrac14(-2x_3^2+2x_3u_2)\le\tfrac14u_2^2-\tfrac14x_3^2=\tfrac14u_2^2-y_2^2,
$$
and in mode 2, where $y_2=0$ and $u_2$ has no effect, $V$ decreases. So the gain of the new part is at most $\frac12$. Staying in mode 1 with the input $u_2=1$ for a long time shows that it is exactly $\frac12$, for every dwell time.

By Lemma B the function $\tau/\sinh\tau$ decreases strictly, from values near $1$ towards $0$, so it takes the value $\frac12$ exactly once, at $\tau^*$. Its derivative there is $(\sinh\tau^*-\tau^*\cosh\tau^*)/\sinh^2\tau^*=-0.2833\ldots$, while $g$ is constant to the right of $\tau^*$. The one-sided slopes differ. $\square$

## 8. What Lean checks and what is only written

The file `lean/Main.lean` proves Theorems 1 and 2 in full. The formal definitions follow Section 1, for systems with one input and one output and with any set of modes:

- a signal has dwell time $\tau$ if there is a set of switching times, finite in every bounded interval and with distances at least $\tau$,
  such that the signal is constant on every open interval that avoids the set,
- inputs are square-integrable functions, and solutions are solutions of the integral equation $x(t)=\int_0^t(A_\sigma x+B_\sigma u)$ with an integrable right side,
- the gain is the infimum of all $\gamma\in[0,\infty]$ for which the energy inequality holds for all signals, inputs and solutions.

Lean checks:

- $g(\tau)=\tau/\sinh\tau$ for all $\tau>0$ and $g(0)=1$ in Theorem 1, that $g$ is finite there, and that it is not convex on $[0,\infty)$,
- $g(\tau)=\infty$ for $0\le\tau<T$ and $g(\tau)=1$ for $\tau\ge T$ in Theorem 2, for every $T>0$, and that $g$ is not continuous at $T$ as a function on $[0,\infty)$ with values in $[0,\infty]$,
- that every eigenvalue of every matrix $A_p$ in both systems has negative real part,
- that $g$ never increases, for every system with one input and one output.

Written only: the remark in Section 1 on the first interval, Propositions 3 and 4, Example 5, the numbers in the worked example, the comparison with [1], [2] and [3], and all remarks in Sections 9 and 10. Proposition 3 uses
Theorem 27, Remark 24 and Proposition 32 of [2], which we read but did not prove again.

## 9. Prior work and credit

- **The question** is due to Hespanha [1]. That text also reports earlier work of the same author: the gain for very slow switching can exceed the gains of all single modes (compare [6]).
- **The answers** to its three parts are in the preprint of Cao [3], as described in Section 1. We have read it in full and saw no error, but we did not repeat its computer-assisted bounds. As far as we can see it is not peer reviewed.
- **Right-continuity**, and the link between finite gain and stability for uniformly observable systems, are due to Chitour, Mason and Sigalotti [2]. Their Example 31 is a three-dimensional system that has a finite gain although its unforced part
  is only marginally stable, because the marginal motion is not observed. It concerns arbitrary switching. This is the mechanism behind the jump, both in [3] and here.
- **The exchange of dwell time and matrices** by a change of the time scale appears in Wirth [4] for growth rates, and in [3] for gains.
- **The limit $\tau\to0$.** Hirata and Hespanha [5] show that several classes of switching signals, among them all signals and those with some positive dwell time, give the same gain if the system is uniformly stable for all signals (Corollary 1 there).

One detail of [2] deserves a remark. The **generalised spectral radius** measures the fastest possible growth rate of the unforced system. Theorem 27 of [2] says for uniformly observable systems that $g(\tau)$ is finite if and only if the
radius is below $1$, and it gives a formula for the smallest dwell time with finite gain. Remark 28 (arXiv version 3) says that the theorem remains true if observability is replaced by the condition that at most one dwell time has radius $1$. In
Theorem 2 the radius is above $1$ for $\tau<T$, equal to $1$ for $\tau=T$ and below $1$ for $\tau>T$, but $g(T)=1$ is finite. So the formula remains true there, and the equivalence fails at $\tau=T$. Cao made this observation for the example in [3] (Remark 2 there).

Example 5 was suggested by another AI session, which checked Theorems 1 and 2 and Propositions 3 and 4 independently.

The tools are standard: stored energy functions, shears, and comparison of positive matrices. An expert would find each step routine. We did not find the exact curve, the jump in the plane or Proposition 4 in the works listed here. We could not read Chapters 6 and 7 of the
2025 book [7] of Chitour, Mason and Sigalotti, which may treat the same question.

## 10. Limits

- The jump in Theorem 2 is from $\infty$ to $1$, at the edge of the range where $g$ is finite. We do not know whether $g$ can jump between two finite values. For finitely many modes, Proposition 3 shows that this would need a mode that is not observable. The continuity
  statement for observable modes rests on Theorem 27 of [2], which we did not prove again.
- The other two questions of [1], when $g$ is bounded and how to compute the smallest dwell time with finite gain, are not treated here.
- In Theorem 1 one mode, and in Theorem 2 two modes, have neither input nor output. The problem allows this. Proposition 4 removes it for convexity. For the jump, Proposition 3 shows that at least one mode must fail to be observable. Such a mode may still have an output: in the example of [3] all three modes have one.
- The examples of [3] for convexity and smoothness have observable modes from the start, and in this respect they are stronger than Theorem 1 and Example 5.

## 11. References

[1] J. P. Hespanha. *L2-induced gains of switched linear systems.* Problem 4.1 in V. D. Blondel and A. Megretski (eds.), Unsolved Problems in
Mathematical Systems and Control Theory, Princeton University Press, 2004, 131–133.
[doi:10.1515/9781400826155.131](https://doi.org/10.1515/9781400826155.131). [Author's copy](https://web.ece.ucsb.edu/~hespanha/published/OP28-A.pdf).

[2] Y. Chitour, P. Mason and M. Sigalotti. *A characterization of switched linear control systems with finite L2-gain.* IEEE Transactions on Automatic Control 62(4) (2017), 1825–1837.
[doi:10.1109/TAC.2016.2593678](https://doi.org/10.1109/TAC.2016.2593678). We cite [arXiv:1509.03818v3](https://arxiv.org/abs/1509.03818v3).

[3] S. Cao. *Continuity, Non-Convexity, and Non-Smoothness of the Dwell-Time L2-Induced Gain for Switched Linear Systems.* Preprint, version 4, 3 December 2026. Zenodo,
[doi:10.5281/zenodo.24816076](https://doi.org/10.5281/zenodo.24816076).

[4] F. Wirth. *On Lipschitz continuity of the top Lyapunov exponent of linear parameter varying and linear switching systems.* Stochastics and Dynamics 4(3) (2004), 461–481.
[doi:10.1142/S0219493704001164](https://doi.org/10.1142/S0219493704001164). We read the author's copy.

[5] K. Hirata and J. P. Hespanha. *L2-induced gains of switched systems and classes of switching signals.* 49th IEEE Conference on Decision and Control (2010), 438–442.
[doi:10.1109/CDC.2010.5717847](https://doi.org/10.1109/CDC.2010.5717847).

[6] J. P. Hespanha. *Root-mean-square gains of switched linear systems.* IEEE Transactions on Automatic Control 48(11) (2003), 2040–2045.
[doi:10.1109/TAC.2003.819300](https://doi.org/10.1109/TAC.2003.819300). We know it through [1] and [2].

[7] Y. Chitour, P. Mason and M. Sigalotti. *Dynamics and Stability of Continuous-Time Switched Linear Systems.* Birkhäuser, 2025. Not read.
