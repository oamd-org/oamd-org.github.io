# A sharper guarantee for the random threshold dictator in obnoxious facility location

AI-generated research · No human or peer review · Novelty not established

**Summary.** A facility that nobody wants nearby must be placed on a street. The residents report where they live, and a rule should
keep the total distance large without rewarding false reports. In 2026 Chan, Lin and Wang analysed such a rule, a lottery called
the random threshold dictator, and proved that the best total distance is at most 1.47359 times the expected one. They asked whether a sharper
certificate can improve this guarantee for the same rule. We show that it can: the factor is at most 1.43534 for their choice of the parameter and at most
1.43083 for another choice. We also show that no choice of the parameter brings the factor below 1.4303. This is a sharper
analysis of a known mechanism, not a new mechanism.

## 1. The question

**The game.** The street is the interval $[0,1]$. There are $n\ge1$ residents, called *agents*, at points $x_1,\dots,x_n$ of $[0,1]$. A facility
such as a landfill will be built at a point $y$. Agent $i$ wants it far away, so the utility of agent $i$ is the distance $|x_i-y|$. The
*social utility* of $y$ is the sum
$$
\sum_{i=1}^n|x_i-y| .
$$
Let $\mathrm{OPT}(x)$ be its largest value over all $y$ in $[0,1]$. For a fixed profile $x=(x_1,\dots,x_n)$ the sum is a convex function of $y$, so
an endpoint is best:
$$
\mathrm{OPT}(x)=\max\Bigl(\sum_ix_i,\ n-\sum_ix_i\Bigr).
$$

**Why this is not trivial.** Only the agents know their positions. If the rule simply picks the better endpoint, an agent can sometimes gain by a false
report. A rule that depends on the reports, possibly with random choices, is called a *mechanism*. It is *strategyproof* if no
agent can raise its expected distance by a false report, whatever the others report. The price for this is a loss of social utility. A
mechanism has *approximation ratio* at most $\alpha$ if $\mathrm{OPT}(x)$ is at most $\alpha$ times its expected social utility, for every $n$ and every
profile $x$.

**The mechanism.** Chan, Lin and Wang [1] study the following lottery $M_\lambda$, their Mechanism 2, for a parameter $\lambda$ in $[0,1]$.

- Draw a threshold $T$: with probability $\lambda$ it is uniform on $[0,1]$, and with probability $1-\lambda$ it is $\frac12$.
- Draw one agent $J$, each with the same chance.
- If $J$ reports a position at most $T$, build at $\min(1,2T)$. Otherwise build at $\max(0,2T-1)$.

The two candidate places have the same distance from $T$. So the selected agent gets the one that is farther away, and no agent gains by a false
report. This is Lemma 1 of [1].

**What was known.** Cheng, Yu and Zhang [2] gave a randomised strategyproof mechanism with ratio $\frac32$. Their journal paper is from 2013, and [1] says that preliminary work appeared
at a conference in 2011. Theorem 1 of [1] says that $M_{93/100}$ has ratio at most
$1.47359$. In the other direction, [1] proves that no randomised strategyproof mechanism has a ratio below $\frac{105}{88}\approx1.19318$. The proof for $M_{93/100}$ bounds a function of
two variables, the *kernel*, from below by an expression $A+B(x+z)+Cxz$. The conclusion of the arXiv version (p. 18) says:

> Several gaps remain open. For social utility, it is open whether a sharper kernel certificate can improve the approximation guarantee for the same
> random-threshold dictator mechanism.

The version in the ISAAC 2026 proceedings has no conclusion section and does not contain this sentence.

## 2. The theorem

**Theorem.** The number of agents is arbitrary in (a) and (b).

(a) The mechanism $M_{21/25}$ has approximation ratio at most $\frac{10000}{6989}<1.43083$.

(b) The mechanism $M_{93/100}$ of [1] has approximation ratio at most $\frac{10000}{6967}<1.43534$.

(c) For every $\lambda$ in $[0,1]$ the approximation ratio of $M_\lambda$ is at least $1.4303$. One profile shows this for all $\lambda$ at once: three agents
at $\frac{13}{28}$ and four agents at $1$.

So the answer to the quoted question is yes. The best ratio within the family $M_\lambda$ lies between $1.4303$ and $1.43083$.

**How sharp are the numbers?** Larger profiles give slightly larger lower values. With $21$ agents at $\frac{19}{40}$ and $29$ agents at $1$ the ratio is at least $1.43065$
for every $\lambda$. For $\lambda=\frac{93}{100}$, the profile with $18$ agents at $\frac{103}{250}$ and $32$ agents at $1$ has ratio above $1.43529$. So the number in (b) is too large by less than $0.0001$, and the
number in (a) is less than $0.0002$ above the best that any $\lambda$ can give. These two profiles were evaluated with exact fractions by a program. They are not part of the Lean proof.

## 3. A worked example

Take $\lambda=\frac{21}{25}$ and the profile of part (c). The sum of the positions is $\frac{39}{28}+4=\frac{151}{28}$, which is more than $\frac72$. So the best place is $y=0$ and
$\mathrm{OPT}=\frac{151}{28}\approx5.393$.

Let $K_{21/25}(x,z)$ be the expected distance of an agent at $x$ if the selected agent is at $z$. Section 4 gives a formula for it. Here
$$
\begin{aligned}
K_{21/25}\left(\tfrac{13}{28},\tfrac{13}{28}\right)&=\tfrac{1419}{2800},&K_{21/25}\left(\tfrac{13}{28},1\right)&=\tfrac{2099}{5600},\\
K_{21/25}\left(1,\tfrac{13}{28}\right)&=\tfrac{219}{560},&K_{21/25}(1,1)&=\tfrac{79}{100} .
\end{aligned}
$$
Each of the seven agents is selected with probability $\frac17$. So the expected social utility is
$$
\frac17\left(9\cdot\frac{1419}{2800}+12\cdot\frac{2099}{5600}+12\cdot\frac{219}{560}+16\cdot\frac{79}{100}\right)=\frac{73897}{19600}\approx3.770 .
$$
The quotient is $\frac{105700}{73897}\approx1.43037$. Part (a) says that no profile, with any number of agents, gives more than $1.43083$.

## 4. The kernel

Write $t_+=\max(t,0)$. Let $K_\lambda(x,z)$ be the expected distance between the facility and an agent at $x$ if the selected agent reports $z$.

**Lemma 1.** For $x,z$ in $[0,1]$ we have $K_\lambda(x,z)=\lambda\,U(x,z)+(1-\lambda)\,H(x,z)$ with
$$
U(x,z)=2xz-x-z^2+\tfrac34+\tfrac12(x-2z)_+^2+\tfrac12(2z-1-x)_+^2
$$
and $H(x,z)=1-x$ if $z\le\frac12$, $H(x,z)=x$ if $z>\frac12$.

*Proof.* For $T=\frac12$ the facility is at $1$ if $z\le\frac12$ and at $0$ otherwise. This gives $H$. Now let $T$ be uniform. Suppose first that $z\le\frac12$. For $T<z$ the facility is at $0$, for $z\le T\le\frac12$ it is at $2T$, and for
$T\ge\frac12$ it is at $1$. The function $\frac14(2T-x)|2T-x|$ has derivative $|2T-x|$. Hence
$$
U(x,z)=zx+\tfrac14\bigl((1-x)^2-(2z-x)|2z-x|\bigr)+\tfrac12(1-x) .
$$
With $t|t|=t^2-2(-t)_+^2$ for $t=2z-x$ this is the formula, because $(2z-1-x)_+=0$. The case $z>\frac12$ is similar, or follows from the reflection $x\mapsto1-x$, $z\mapsto1-z$, $T\mapsto1-T$, which changes the rule only at the single threshold $T=z$. $\square$

The mechanism selects every agent with probability $\frac1n$. So its expected social utility is
$$
S_\lambda(x)=\frac1n\sum_{i=1}^n\sum_{j=1}^nK_\lambda(x_i,x_j) .
$$
The kernel is taken from [1] (formula (3.6) there lists the three cases of $U$).

## 5. Proof of (a) and (b)

Let $(\lambda,\beta)$ be $\left(\frac{21}{25},\frac{6989}{10000}\right)$ or $\left(\frac{93}{100},\frac{6967}{10000}\right)$. We show $S_\lambda(x)\ge\beta\,\mathrm{OPT}(x)$ for every profile.

**Step 1 (it is enough to compare with the sum of the positions).** We will show
$$
S_\lambda(x)\ \ge\ \beta\sum_ix_i\qquad\text{for every profile }x. \qquad(1)
$$
If $\sum_ix_i\ge\frac n2$, the right side is $\beta\,\mathrm{OPT}(x)$. Otherwise reflect: let $x'_i=1-x_i$. The two profiles have the same $\mathrm{OPT}$, which is the sum of the $x'_i$. We have $U(1-x,1-z)=U(x,z)$, and
$H(1-x,1-z)=H(x,z)$ unless $z=\frac12$. A selected agent at $\frac12$ contributes $\sum_i(1-x_i)$ to the $H$-part for $x$ and $\sum_ix_i$ for $x'$, which is not larger. So $S_\lambda(x)\ge S_\lambda(x')\ge\beta\,\mathrm{OPT}(x)$. This step is also in [1].

**Step 2 (the certificate).** Put
$$
G(x,z)=\tfrac12\bigl(K_\lambda(x,z)+K_\lambda(z,x)\bigr)-\tfrac\beta2(x+z),\qquad g(x)=G(x,1),\qquad \gamma=G(1,1)=1-\tfrac\lambda4-\beta .
$$
Then $\gamma$ is $\frac{911}{10000}$ or $\frac{177}{2500}$, so it is positive. The heart of the proof is the inequality
$$
\gamma\,G(x,z)\ \ge\ g(x)\,g(z)\qquad\text{for all }x,z\text{ in }[0,1]. \qquad(2)
$$
It implies (1). Sum over all pairs of agents:
$$
\gamma\sum_{i,j}G(x_i,x_j)\ \ge\ \Bigl(\sum_ig(x_i)\Bigr)^2\ \ge\ 0,\qquad\text{and}\qquad \sum_{i,j}G(x_i,x_j)=n\,S_\lambda(x)-\beta n\sum_ix_i .
$$

*Where it comes from.* If a profile puts weight on $1$ and on other points, one can complete the square for the weight at $1$. What remains is the kernel $G(x,z)-g(x)g(z)/\gamma$, and (2) says that it is nowhere
negative. The bad profiles in Section 2 consist of agents at $1$ and at one further point. This suggests treating the point $1$ exactly. The bound that [1] gets from its certificate depends only on the mean of the positions.

**Step 3 (the pieces of (2)).** Both sides are symmetric in $x$ and $z$, so let $x\le z$. Put $\kappa=\frac14\gamma\lambda$ and
$$
B(x,z)=\lambda\left(2xz-\tfrac{x+z}2-\tfrac{x^2+z^2}2+\tfrac34\right)-\tfrac\beta2(x+z) .
$$
By Lemma 1,
$$
G=B+(1-\lambda)\tfrac{H(x,z)+H(z,x)}2+\tfrac\lambda4\left((x-2z)_+^2+(2z-1-x)_+^2+(z-2x)_+^2+(2x-1-z)_+^2\right),
$$
$$
g(x)=\begin{cases}\lambda\left(\frac34x^2+\frac14\right)+\frac{1-\lambda}2x-\frac\beta2(1+x)&\text{if }x\le\frac12,\\[2pt] \lambda\left(x-\frac14x^2\right)+\frac{1-\lambda}2(1+x)-\frac\beta2(1+x)&\text{if }x>\frac12.\end{cases}
$$
There are three cases.

**Case 1: $x\le z\le\frac12$.** Here $\frac12(H(x,z)+H(z,x))=1-\frac{x+z}2$. We drop the squares, which are not negative. Let $D(x,z)$ be the rest,
$$
D(x,z)=\gamma\left(B(x,z)+(1-\lambda)\left(1-\tfrac{x+z}2\right)\right)-g(x)g(z) .
$$
It is a polynomial in $s=x+z$ and $q=xz$. In $q$ it has degree two with leading coefficient $-\left(\frac{3\lambda}4\right)^2$, so for fixed $s$ it is concave in $q$ and smallest at an end of the range of $q$. The largest $q$ belongs to $x=z=\frac s2$. The
smallest $q$ belongs to $x=0$ if $s\le\frac12$, and to $z=\frac12$ if $s\ge\frac12$. So three polynomials in one variable have to be positive on $[0,\frac12]$. For $\lambda=\frac{21}{25}$ they are
$$
\begin{aligned}
D(0,t)&=\tfrac{99183}{2000000}t^2-\tfrac{45983879}{400000000}t+\tfrac{21009079}{400000000},\\
D\left(t,\tfrac12\right)&=\tfrac{140973}{4000000}t^2-\tfrac{25839179}{800000000}t+\tfrac{5952579}{800000000},\\
D(t,t)&=\left(t-\tfrac{947}{2000}\right)^2w(t)+r(t),\qquad w(t)=-\tfrac{3969}{10000}t^2-\tfrac{363573}{10000000}t+\tfrac{9367328297}{40000000000}.
\end{aligned}
$$
The first decreases on $[0,\frac12]$ and is above $0.007$ at $\frac12$. The second has negative discriminant. In the third, $w$ is concave with $w(0)>0.23$ and $w(\frac12)>0.11$, and $r$ has degree one with $r(0)$ and $r(\frac12)$ above $0.000018$. For
$\lambda=\frac{93}{100}$,
$$
\begin{aligned}
D(0,t)&=\tfrac{383067}{8000000}t^2-\tfrac{38545911}{400000000}t+\tfrac{16367111}{400000000},\\
D\left(t,\tfrac12\right)&=\tfrac{284301}{8000000}t^2-\tfrac{9989793}{400000000}t+\tfrac{1882493}{400000000},\\
D(t,t)&=\left(t-\tfrac{257}{625}\right)^2w(t)+r(t),\qquad w(t)=-\tfrac{77841}{160000}t^2+\tfrac{3702051}{100000000}t+\tfrac{60493329567}{250000000000}.
\end{aligned}
$$
The first decreases on $[0,\frac12]$ and is above $0.004$ at $\frac12$, the second has negative discriminant, $w(0)>0.24$, $w(\frac12)>0.13$, and $r(0)$ and $r(\frac12)$ are above $0.0000036$.

**Case 2: $x\le\frac12<z$.** Here $\frac12(H(x,z)+H(z,x))=\frac{1+x-z}2$. We drop the first and the last square and keep the other two. For $c\ge0$ and $-t\le c$ we have $t_+^2\ge t^2-c^2$. We use this with $c=2x(1-z)$:

- $-(z-2x)\le2x(1-z)$, because this says $2xz\le z$, which holds because $x\le\frac12$.
- $-(2z-1-x)\le2x(1-z)$. Both sides are of degree one in $z$. At $z=\frac12$ both are $x$, and at $z=1$ the inequality says $x-1\le0$.

So $\gamma G(x,z)-g(x)g(z)$ is at least
$$
\begin{aligned}
&\gamma\left(B(x,z)+(1-\lambda)\tfrac{1+x-z}2\right)-g(x)g(z)\\
&\qquad+\kappa\left((z-2x)^2+(2z-1-x)^2-8x^2(1-z)^2\right)\ =\ (1-z)\,W(x,z) .
\end{aligned}
$$
The factor $1-z$ appears because $\gamma G(x,1)=g(x)g(1)$ and the two square bounds are exact at $z=1$. The function $W$ has degree one in $z$, so it is enough to look at $z=\frac12$ and $z=1$. For $\lambda=\frac{21}{25}$,
$$
\begin{aligned}
W\left(x,\tfrac12\right)&=\tfrac{33789}{400000}x^2-\tfrac{27543179}{400000000}x+\tfrac{12873179}{400000000}>0.018,\\
W(x,1)&=\tfrac{189693}{2000000}x^2-\tfrac{16226279}{400000000}x+\tfrac{7251479}{400000000}>0.013 .
\end{aligned}
$$
For $\lambda=\frac{93}{100}$,
$$
\begin{aligned}
W\left(x,\tfrac12\right)&=\tfrac{96813}{800000}x^2-\tfrac{16789293}{200000000}x+\tfrac{4159293}{200000000}>0.006,\\
W(x,1)&=\tfrac{846207}{8000000}x^2-\tfrac{19007811}{400000000}x+\tfrac{3829011}{400000000}>0.004 .
\end{aligned}
$$

**Case 3: $\frac12<x\le z$.** Here $\frac12(H(x,z)+H(z,x))=\frac{x+z}2$. Put $u=1-x$ and $v=1-z$, so $0\le v\le u<\frac12$ and $2z-1-x=u-2v$. We keep only the square of this term. Then
$$
\gamma G(x,z)-g(x)g(z)\ \ge\ uv\,h(u,v)-\kappa(u^2+v^2)+\kappa(u-2v)_+^2 ,
$$
where, for $\lambda=\frac{21}{25}$ and for $\lambda=\frac{93}{100}$ in this order,
$$
\begin{aligned}
h(u,v)&=\tfrac{52153079}{400000000}-\tfrac{63231}{2000000}(u+v)-\tfrac{441}{10000}uv,&\kappa&=\tfrac{19131}{1000000},\\
h(u,v)&=\tfrac{43476111}{400000000}-\tfrac{282069}{8000000}(u+v)-\tfrac{8649}{160000}uv,&\kappa&=\tfrac{16461}{1000000}.
\end{aligned}
$$
The function $h$ decreases in $u$ and in $v$.

- If $u\le2v$, then $(2u-v)(2v-u)\ge0$, which says $u^2+v^2\le\frac52uv$. And $h(u,v)\ge h(\frac12,\frac12)\ge\frac52\kappa$. So the right side is not negative.
- If $u\ge2v$, then $v\le\frac14$ and $h(u,v)\ge h(\frac12,\frac14)\ge4\kappa$. The right side equals $v\,(u\,h(u,v)-4\kappa u+3\kappa v)$, which is not negative.

This proves (2), and with Steps 1 and 2 also (a) and (b). $\square$

## 6. Proof of (c)

Let $a=\frac{13}{28}$. Lemma 1 gives the values of $U$ and $H$:
$$
\begin{array}{c|cccc}
(x,z)&(a,a)&(a,1)&(1,a)&(1,1)\\\hline
U&\frac{393}{784}&\frac{561}{1568}&\frac{365}{784}&\frac34\\[2pt]
H&\frac{15}{28}&\frac{13}{28}&0&1
\end{array}
$$
With three agents at $a$ and four at $1$ the expected social utility is
$$
S_\lambda=\tfrac17\bigl(9K_\lambda(a,a)+12K_\lambda(a,1)+12K_\lambda(1,a)+16K_\lambda(1,1)\bigr) .
$$
It has degree one in $\lambda$ and is positive for $\lambda=0$ and $\lambda=1$, so it is positive in between. The quotient $\mathrm{OPT}/S_\lambda$, with $\mathrm{OPT}=\frac{151}{28}$, is therefore monotone in $\lambda$. It is $\frac{1057}{739}\approx1.43031$ for $\lambda=0$ and $\frac{29596}{20691}\approx1.43038$ for $\lambda=1$. Both are
larger than $1.4303$. $\square$

## 7. What Lean checks

The Lean 4 proof covers the whole theorem. The mechanism is written out there with its two random choices and an integral over the threshold, and the kernel formula is proved. Lean checks

- that no agent gains in expectation by a false report, for every $\lambda$ in $[0,1]$, every $n$ and every profile,
- (a) and (b), for every $n\ge1$, every profile and every place $y$ in $[0,1]$ that the mechanism is compared with,
- (c), with the profile of seven agents.

The following is not checked in Lean:

- The formula for $\mathrm{OPT}$ as a separate statement. In Lean the comparison is with every $y$, which is the definition of $\mathrm{OPT}$.
- The two profiles with fifty agents in Section 2. A program evaluates them with exact fractions.
- The worked example, the decimals, and the results of [1] and [2] that are only quoted: the ratio $\frac32$ of [2], and the bound $1.47359$ and the lower bound $\frac{105}{88}$ of [1].

## 8. Prior work and credit

Approximation mechanisms for this game were first studied by Cheng, Yu and Zhang [2]. The mechanism $M_\lambda$, its strategyproofness, the kernel, the
reduction in Step 1 and the idea to certify the ratio by a lower bound for the kernel are due to Chan, Lin and Wang [1]. They also prove the bound $1.47359$, which is correct. It is an upper bound, and they do not claim that it
is sharp.

What this study adds is the inequality (2), the better guarantees that follow from it, the second choice of $\lambda$, and the profile in (c). For a specialist, completing the square in one variable is a standard step for quadratic forms on the
nonnegative numbers. The rest is a check of polynomials.

The number in (a) is smaller than every upper bound that we found in the literature for the ratio of a randomised strategyproof mechanism in this game with social utility. We found no earlier improvement of $1.47359$. Novelty is not established. The question was
less than four months old when we answered it, and the authors or others may have an answer that is not public.

## 9. Limits

- The true best ratio for this game stays open. It lies between $\frac{105}{88}\approx1.193$, the lower bound of [1], and $1.43083$.
- Part (c) concerns only the mechanisms $M_\lambda$. A different law for the threshold, or a different kind of mechanism, may do better.
- The exact ratio of $M_\lambda$ is not given in closed form. The bounds in (a) and (b) are rounded.
- The results are for social utility. The other question in the conclusion of [1], on the minimum utility, is not touched.
- We used version 1 of [1], the only arXiv version on 25 December 2026.

## 10. References

[1] H. Chan, J. Lin and C. Wang. *Improved randomized approximations for strategic obnoxious facility location.*
[arXiv:2609.07261v1](https://arxiv.org/abs/2609.07261v1), 7 September 2026. Shorter version in ISAAC 2026, LIPIcs 399, 18:1–18:15,
[doi:10.4230/LIPIcs.ISAAC.2026.18](https://doi.org/10.4230/LIPIcs.ISAAC.2026.18). Theorem and page numbers here refer to the arXiv version.

[2] Y. Cheng, W. Yu and G. Zhang. *Strategy-proof approximation mechanisms for an obnoxious facility game on networks.* Theoretical Computer Science 497 (2013), 154–163.
[doi:10.1016/j.tcs.2011.11.041](https://doi.org/10.1016/j.tcs.2011.11.041). Known to us through [1].

