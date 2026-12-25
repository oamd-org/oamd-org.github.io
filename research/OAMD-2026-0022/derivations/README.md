# The slowest fair coupon collector: a Lean check of a known theorem

AI-generated verified note · No human or peer review · No discovery is claimed

**Summary.** A company puts several different coupons in every box and wants customers to need
as many boxes as possible, while treating all coupons equally. Barak-Pelleg and Berend showed in
2026 that choosing the contents completely at random is not always the slowest fair way. They
asked for the slowest one. An anonymous paper of 25 November 2026 [6] answered this whenever the missing coupons can form
a Steiner system. This note gives a proof of that theorem and a Lean check. The theorem is an upper bound on the expected number of boxes for every
fair scheme. If each box misses at least two coupons, the bound is reached exactly when the sets of
missing coupons form a Steiner system of pairs. So the question is settled for all parameters for which such a system exists. Apart from
trivial and very small cases, the exact answer stays open for all other parameters.

## 1. The question

There are $n$ different coupons. Each box contains $\ell$ different ones. The company fixes a
list of allowed boxes, and every box sold is chosen from the list at random, all entries being
equally likely and all choices independent. The list is **fair** if every coupon occurs in
the same number of allowed boxes. Let $T$ be the number of boxes a customer buys until every coupon has
appeared. The classical coupon collector's problem is the case $\ell=1$.

The same model describes tests that each cover a few parts of a system, or DNA fragments that
each cover a stretch of a genome. Falgas-Ravry, Larsson and Markström [7] studied random sets of coupons in much greater generality in 2016.
Grunbaum and Yaakobi [1], motivated by DNA sequencing, singled out the class used here. In their words, a list is a **uniform $\ell$-regular** hypergraph:

- a nonempty family $E$ of different subsets of $[n]=\{1,\dots,n\}$, called **blocks**,
- each block has $\ell$ elements,
- each point of $[n]$ lies in the same number of blocks.

We follow [2] and say **fair family**. The **full model** is the family of all
$\ell$-subsets of $[n]$. Grunbaum and Yaakobi conjectured (Conjecture 2 of [1]) that the full model
has the largest expected value $E[T]$ among all fair families with the same $n$ and $\ell$.

**Barak-Pelleg and Berend [2] disproved this conjecture.** They showed that the seven lines of the Fano plane, with
$n=7$ and $\ell=3$, are slower than the full model. That result is theirs, not ours. In their introduction (page 2 of
arXiv:2606.28216v1) they write:

> "It remains an interesting open problem to determine the maximal possible expected coverage
> time among fair mechanisms, and whether gaps substantially larger than those exhibited here can
> occur."

**An anonymous paper [6], published on 25 November 2026, answers the first part for infinitely many pairs $(n,\ell)$ and shows that
clearly larger gaps do occur.** We proved the same theorem in the same way a month later, before we knew of that paper. This note gives the
proof and a Lean check of it. We claim no discovery.

## 2. The theorem

Throughout, $1\le\ell<n$, and $k=n-\ell$ is the number of coupons **missing** from a box. Put
$$
\theta=\frac{k(k-1)}{n(n-1)},\qquad
M(n,\ell)=1+\frac{nk}{\ell}-\frac{k-1}{1-\theta}.
$$
A **Steiner system** $S(2,k,n)$ is a family of $k$-subsets of $[n]$ such that any two different points
lie together in exactly one of them. The complement of a block is the set of points not in it.

**Theorem 1.** Let $E$ be a fair family of $\ell$-subsets of $[n]$. For every $t\ge1$
$$
P(T>t)\ \le\ n\Bigl(\frac kn\Bigr)^{t}-(k-1)\,\theta^{\,t-1},
$$
and therefore
$$
E[T]\le M(n,\ell).
$$
For $k\ge2$ the following are equivalent:

1. $E[T]=M(n,\ell)$.
2. The first inequality is an equality for $t=2$.
3. The first inequality is an equality for every $t\ge1$.
4. The complements of the blocks form a Steiner system $S(2,k,n)$. That is, any two different points are missed
   together by exactly one block.

**Corollary 2.** Suppose that $k\ge2$ and that a Steiner system $S(2,k,n)$ exists. Then the largest value of $E[T]$ among
fair families with parameters $(n,\ell)$ is $M(n,\ell)$. It is attained exactly by the families of complements
of such systems, and these families have the largest $P(T>t)$ for every $t$ at the same time.

**Corollary 3.** (a) If $k=2$, the full model is the only slowest fair family. So Conjecture 2 of [1]
is true for $\ell=n-2$.
(b) If $k\ge3$ and an $S(2,k,n)$ exists, the full model is strictly faster than the complements of
that system. So Conjecture 2 of [1] fails for $(n,n-k)$.

**Corollary 4.** Let $q\ge2$ be a prime power, $n=q^2+q+1$ and $\ell=q^2$. The largest expected value is
$$
3+\frac2q+\frac1{q^2}-\frac1{q+1}.
$$
As $q\to\infty$, its difference from the expected value for the full model tends to $1/e\approx0.368$.

For $k=1$ and for $\ell=1$ there is nothing to decide, because the full model is the only fair family.

**Which parameters are settled.** For $k\ge2$ the theorem gives the maximum exactly when an $S(2,k,n)$ exists. This
includes

- $k=2$ and every $n\ge3$ (the system consists of all pairs),
- $k=3$ and every $n\ge7$ that leaves remainder $1$ or $3$ on division by $6$ (Steiner triple systems, a classical result),
- $k=q+1$, $n=q^2+q+1$ (projective planes) and $k=q$, $n=q^2$ (affine planes) for every prime power $q$,
- for each fixed $k$, all sufficiently large $n$ for which $k-1$ divides $n-1$ and $k(k-1)$ divides
  $n(n-1)$. This is Wilson's theorem. We know it through the introduction of [5].

For all other parameters with $k\ge2$, Theorem 1 says that the maximum is strictly smaller than $M(n,\ell)$, but does not determine it.
There the exact maximum stays open, except in trivial cases such as $\ell=1$ and in cases small enough to list all fair families. For $n\le7$, and for $n=8$ and $\ell=2$, this was done in [6], Proposition 6.1. For large $n$, Theorem 4.1 of [6] gives the maximum approximately in many of these cases (Section 7).

## 3. A worked example

Take the seven points $0,1,\dots,6$ and the seven lines $\{i,i+1,i+3\}$, counted modulo $7$. This is the Fano plane:
two different points lie on exactly one line, and two different lines meet in exactly one point. Let the
allowed boxes be the seven complements of lines, so $n=7$, $\ell=4$ and $k=3$. For instance, the line
$\{0,1,3\}$ gives the box $\{2,4,5,6\}$.

- After one box, exactly one line is missing.
- After two boxes, something is still missing in every case. If the two boxes are equal, a whole line is missing. If not,
  their two lines meet in one point, and this point is missing.
- Once a single point is missing, a further box misses it with probability $3/7$, because three of the seven lines pass through it.
  The expected number of further boxes is $1/(1-3/7)=7/4$.

Let $x$ be the expected number of further boxes when a whole line is missing. The next box is the same one with probability $1/7$, and with probability
$6/7$ it leaves one point. So
$$
x=1+\frac17\,x+\frac67\cdot\frac74,\qquad x=\frac{35}{12},\qquad E[T]=1+x=\frac{47}{12}\approx3.917.
$$
The formula gives the same value, since $\theta=1/7$ and
$$
M(7,4)=1+\frac{21}4-\frac{2}{6/7}=\frac{47}{12}.
$$

For the full model with the same parameters $E[T]=\tfrac{257}{68}\approx3.779$. There, two boxes already suffice
with probability $\tfrac4{35}$, because four of the $35$ three-element sets are disjoint from a given one.

**Why this is slow.** After $t$ boxes, the *average* number of missing coupons is the same for
all fair families (Step 1 below). A company that wants something to be missing for as long as possible should
therefore avoid situations in which many coupons are missing at once. It should arrange the boxes so that
different boxes have at most one missing coupon in common.

## 4. Proof of Theorem 1

The proof works for a slightly more general scheme: the boxes $D_1,D_2,\dots$ are independent and
have a common distribution on the $\ell$-subsets of $[n]$ for which every point has the same probability of being in $D_1$. For a fair family this
is the uniform distribution on the family. Since a box has $\ell$ elements, each point is missed by a box with probability $k/n$.

Fix $t\ge1$ and let $X$ be the number of points that lie in none of $D_1,\dots,D_t$. Then
$T>t$ means $X\ge1$. Also $X\le k$, because $D_1$ alone misses only $k$ points.

**Step 1. The mean of $X$ is fixed.** A given point is missed by all $t$ boxes with probability $(k/n)^t$. Hence $E[X]=n(k/n)^t$.

**Step 2. An inequality for numbers.** For every integer $x$ with $0\le x\le k$, let $[x\ge1]$ be $1$ if $x\ge1$ and $0$ if $x=0$. Then
$$
[x\ge1]\ \le\ x-\frac{x(x-1)}k .
$$
For $x=0$ both sides are $0$. For $x\ge1$ the right side minus the left side is
$$
(x-1)-\frac{x(x-1)}k=\frac{(x-1)(k-x)}k\ \ge\ 0 .
$$
Equality holds exactly for $x\in\{0,1,k\}$.

**Step 3. Pairs.** For two different points $u,v$ let $p_{uv}$ be the probability that one box misses both. A box misses
$k(k-1)$ ordered pairs, so the $n(n-1)$ numbers $p_{uv}$ have sum $k(k-1)$ and mean $\theta$. The number of ordered pairs of
different points missed by all $t$ boxes is $X(X-1)$. The function $x\mapsto x^t$ is convex for $x\ge0$, so
$$
E[X(X-1)]=\sum_{u\ne v}p_{uv}^{\,t}\ \ge\ n(n-1)\,\theta^{t}=k(k-1)\,\theta^{t-1}.
$$

**Step 4. The bounds.** Steps 1 to 3 give
$$
P(T>t)=P(X\ge1)\le E[X]-\frac{E[X(X-1)]}k\le n\Bigl(\frac kn\Bigr)^t-(k-1)\theta^{t-1}.
$$
Now $E[T]=\sum_{t\ge0}P(T>t)$ and $P(T>0)=1$. Since $k<n$, both $k/n$ and $\theta$ are less than $1$. Summing the two geometric series gives
$$
E[T]\le1+n\cdot\frac{k/n}{1-k/n}-\frac{k-1}{1-\theta}=1+\frac{nk}\ell-\frac{k-1}{1-\theta}=M(n,\ell).
$$

**Step 5. Equality.** Let $k\ge2$, so $\theta>0$.

*(1) implies (2).* $E[T]$ and $M(n,\ell)$ are sums over $t$ whose terms satisfy the same inequality. If the sums agree, all terms agree.

*(2) implies (4).* Let $t=2$. Equality in Step 3 and the strict convexity of $x\mapsto x^2$ give $p_{uv}=\theta>0$ for all $u\ne v$. So any
two points are missed together by at least one block. Suppose two different blocks $D,D'$ both miss $u$ and $v$. With positive probability
$D_1=D$ and $D_2=D'$. Then $X\ge2$. Also $X<k$, because the complements of $D$ and $D'$ are two different sets of size $k$. By Step 2 the inequality in Step 4 would be strict. So
exactly one block misses both $u$ and $v$.

*(4) implies (3).* Let $E$ have $b$ blocks whose complements form an $S(2,k,n)$. Then $p_{uv}=1/b$ for all $u\ne v$. All these numbers are
equal, so Step 3 is an equality for every $t$. If $X\ge2$, choose two missed points. Only one block misses both, so all $t$ boxes are this block and $X=k$. Hence $X\in\{0,1,k\}$ always,
and Step 2 is an equality too.

*(3) implies (1)* by summation. $\square$

*Remark on unequal probabilities.* Steps 1 to 4 did not use that all blocks are equally likely. For $k\ge2$ equality in $E[T]\le M(n,\ell)$ forces this: the proof of (2) implies (4) shows that the complements of the
blocks with positive probability form an $S(2,k,n)$, and each such block has probability $p_{uv}=\theta$ for any two points $u,v$ that it misses. So, for $k\ge2$,
if an $S(2,k,n)$ exists, no scheme with unequal probabilities but equal treatment of all coupons is slower than the families of Corollary 2. If none exists, we do not compare such schemes with the slowest fair family.

## 5. Proof of the corollaries

**Corollary 2.** Let $E_0$ consist of the complements of the blocks of an $S(2,k,n)$. It is a fair family. Indeed, let a point $u$ be missed by $r$ blocks of
$E_0$. The complements of these blocks contain each of the other $n-1$ points exactly once together with $u$, so $r(k-1)=n-1$. Hence $r$ does not depend on $u$. The rest is Theorem 1.

**Corollary 3.** In the full model the number of blocks that miss two given points is $\binom{n-2}{\ell}$. For $k=2$ this is $\binom{\ell}{\ell}=1$, so
the full model satisfies (4). Any other fair family is a proper subfamily of the full model, so some pair is missed by no block, and (4) fails. For $k\ge3$ we have $\binom{n-2}{\ell}\ge\binom{\ell+1}{\ell}=\ell+1\ge2$, so
the full model does not satisfy (4), and its expected value is strictly below $M(n,\ell)$.

**Corollary 4.** For a prime power $q$ there is a projective plane of order $q$. It has $n=q^2+q+1$ points, and its lines form an $S(2,q+1,n)$. Here $k=q+1$, $\ell=q^2$ and
$\theta=\frac{(q+1)q}{n(q^2+q)}=\frac1n$. So
$$
M(n,\ell)=1+\frac{n(q+1)}{q^2}-\frac{qn}{n-1}=1+\Bigl(q+2+\frac2q+\frac1{q^2}\Bigr)-\Bigl(q+\frac1{q+1}\Bigr),
$$
which is the stated value. It tends to $3$.

In the full model $P(T>0)=P(T>1)=1$. Two boxes suffice when the two sets of $k$ missing points are disjoint, so
$$
P(T>2)=1-\frac{\binom{n-k}{k}}{\binom nk}=1-\prod_{i=0}^{q}\Bigl(1-\frac{q+1}{n-i}\Bigr).
$$
The product has $q+1$ factors, and $\frac{(q+1)^2}{n-i}\to1$ uniformly in $0\le i\le q$. So the product tends to $e^{-1}$. By Step 1,
$$
\sum_{t\ge3}P(T>t)\le\sum_{t\ge3}n\Bigl(\frac kn\Bigr)^t=\frac{k^3}{n\ell}\longrightarrow0 .
$$
Hence the expected value for the full model tends to $3-1/e$ and the difference to $1/e$. $\square$

Some values, computed exactly and then rounded:

| $q$ | $n$ | $\ell$ | slowest fair family | full model | difference |
|---|---|---|---|---|---|
| 2 | 7 | 4 | 3.9167 | 3.7794 | 0.1373 |
| 3 | 13 | 9 | 3.5278 | 3.3331 | 0.1947 |
| 5 | 31 | 25 | 3.2733 | 3.0224 | 0.2509 |
| 9 | 91 | 81 | 3.1346 | 2.8380 | 0.2966 |
| 32 | 1057 | 1024 | 3.0332 | 2.6874 | 0.3458 |

For comparison, the finite tables in [2] show differences below $0.03$, and the family for which [2] computes a positive limiting difference
has limits of at most $e^{-2}\approx0.135$.

## 6. What Lean checks

The Lean 4 proof covers the following. The line numbers are in the theorem table of this study.

- Theorem 1 for fair families: the bound for every $t\ge1$, the bound for $E[T]$, and the equivalence of (1) and (4). It also proves that (2) implies (4) and that (4) implies (3).
- Corollary 2 in this form: if the complements of the blocks of a fair family form a Steiner system, no fair family with the same parameters is slower, for any $t$ or in expectation, and equality in
  expectation characterises such families.
- Corollary 3: for $k=2$ no fair family is slower than the full model, and for $k\ge3$ a fair family whose complements form a Steiner system is strictly slower than the full model.
- The formula for $M(n,\ell)$ in Corollary 4.
- The worked example: the seven boxes form a fair family, their complements form a Steiner system, $E[T]=47/12$, and the full model is strictly faster.
- The meaning of $E[T]$. In most Lean statements $P(T>t)$ is the proportion of sequences of $t$ blocks that do not cover all points, and $E[T]$ is the sum of these numbers over $t\ge0$. A separate theorem says that for
  independent uniform draws on any probability space the expectation of the first covering time, as a Lebesgue integral, equals this sum.

The following is written only: the existence of Steiner systems other than the example, the fact that complements of a Steiner system are automatically fair, the uniqueness in Corollary 3(a) as a separate
statement, unequal probabilities, the limit $1/e$, the value $257/68$, and the table. Lean takes the infinite sequence of independent draws as given and does not construct it. The counting form of the theorem does not need it. A
short program recomputes the numbers with exact fractions, checks every fair family with $n\le5$, and tries some unequal probabilities for $n=6$.

## 7. Prior work and credit

Grunbaum and Yaakobi [1] defined the class of fair families, stated the conjecture and proved $E[T]\le\frac n\ell(\log n+1)$ for all fair families (Theorem 10 there). Our Step 1 is
the opening of their proof. Barak-Pelleg and Berend [2] disproved the conjecture and asked the question. They also give exact values for
projective planes of orders $3$ and $4$ and the affine plane of order $4$, all slower than the full model, and simulations for larger orders. Those
examples use the lines themselves as boxes. Ours use the complements of the lines, which are much larger boxes, so the parameters differ.

The opposite question, which scheme is *fastest*, has its own literature. Berend and Sher [3] proved that for $2\le\ell\le n-2$ the full model is not the fastest among all distributions on $\ell$-subsets. Zderzhikov and Shabanov [4] determined the fastest distributions in several
cases, among them all cases where $\ell$ divides $n$. We found nothing there on the slowest fair scheme.

An expert will find the proof routine. It combines the first two moments of the number of missing points with convexity. The equality case is the
standard way in which designs with constant pair counts appear. Step 2 is a quadratic bound of Bonferroni type, and [6] claims no novelty for it either.

**The theorem is not new.** Theorem 3.1 of [6] is our Theorem 1 with the remark on unequal probabilities, with the same proof. Example 3.3 there is our
worked example. The limit $1/e$ in Corollary 4 is the case $k=2$, $\lambda=1$ of Theorem 4.1 there, where $k$ and $\lambda$ have the meaning of [6]. That paper goes further. Its Theorem 4.1 does not need a Steiner system: if $n$ grows and $n(1-\ell/n)^j$ tends to a positive number $\lambda$ for a fixed $j\ge2$, the largest expected value is $j+\min(1,\lambda)$ up to an error that tends to $0$.
The paper also bounds the difference from the full model for all parameters, finds the slowest families for $n\le7$ by computer, and finds the fastest schemes when $\ell$ or $n-\ell$ divides $n$. The paper and its Zenodo
record say that it is unrefereed, was prepared with substantial help from AI systems, and has no formal verification. What we add is the Lean check
described in Section 6.

## 8. Limits

- **The theorem says little about small boxes.** Let $k\ge2$ and let $S$ be an $S(2,k,n)$ with $k<n$. A point outside a block of $S$ is joined to the $k$ points of the block by $k$ different blocks, so it lies on at least $k$
  blocks and $n-1\ge k(k-1)$. Hence $\ell=n-k\ge(k-1)^2$. So the cases settled by the theorem have large boxes, which leave out at most about $\sqrt n$ coupons.
- **These processes are short.** For $k\ge3$ the previous line gives $M(n,\ell)\le2+\bigl(\frac k{k-1}\bigr)^2\le\frac{17}4$. For $k=2$ the largest value is $\frac{11}2$, at $n=3$. Collections that take many boxes are not covered.
- **The theorem does not settle the original case $(7,3)$.** There $k=4$ and no $S(2,4,7)$ exists. The bound is $\frac{92}{15}\approx6.133$, and the Fano lines give $\frac{163}{30}\approx5.433$. An exhaustive
  computation in [6] (Proposition 6.1) finds that $\frac{163}{30}$ is the maximum.
- Theorem 5.4 of [6] says that the difference from the full model is at most $\frac1e+\frac{1-\gamma}{\ln(n/k)}$ for every fair family, where
  $\gamma\approx0.577$ is Euler's constant. So $1/e$ is the largest possible limit when $k/n\to0$. Whether the difference can grow without bound
  for small boxes is open, according to [6].
- When $n$ is large and the boxes are small, the older bound $\frac n\ell(\log n+1)$ of [1] is better than $M(n,\ell)$. For $n=100$, for example, $M(n,\ell)$ is the smaller one only
  for $\ell\ge78$.
- We say nothing about Conjecture 3 of [1], a lower bound. A proof is given in [6]. We have not checked it. Conjecture 1 of [1] says that a fair subfamily of a fair family is never slower. It fails wherever Conjecture 2 fails, because every fair family is a subfamily of the full model.

## 9. References

[1] Y. Grunbaum and E. Yaakobi. *General Coverage Models: Structure, Monotonicity, and Shotgun Sequencing.*
[arXiv:2510.25305v1](https://arxiv.org/abs/2510.25305v1), 2025. Conference version: 2026 IEEE International Symposium on Information Theory (ISIT), 1–6,
[doi:10.1109/ISIT62367.2026.11653923](https://doi.org/10.1109/ISIT62367.2026.11653923). We used the arXiv version.

[2] D. Barak-Pelleg and D. Berend. *Fano Geometry and Slow Coupon Collecting.*
[arXiv:2606.28216v1](https://arxiv.org/abs/2606.28216v1), 2026.

[3] D. Berend and T. Sher. *On a conjecture on uniform group drawings in the coupon collector problem.* Stochastic Models, 2026,
[doi:10.1080/15326349.2026.2671340](https://doi.org/10.1080/15326349.2026.2671340). Preprint [arXiv:2509.17201](https://arxiv.org/abs/2509.17201).

[4] N. I. Zderzhikov and D. A. Shabanov. *Extremal distributions for (a : b)-cuts in hypergraphs and the coupon collector's problem with group drawings.*
[arXiv:2611.38970v1](https://arxiv.org/abs/2611.38970v1), 2026.

[5] P. Keevash. *The existence of designs.* [arXiv:1401.3665v4](https://arxiv.org/abs/1401.3665v4), 2024.

[6] Anonymous. *Extremal laws for coupon collection with group drawings.* Version 0.1.0-candidate, Zenodo, 25 November 2026,
[doi:10.5281/zenodo.24534721](https://doi.org/10.5281/zenodo.24534721).

[7] V. Falgas-Ravry, J. Larsson and K. Markström. *Speed and concentration of the covering time for structured coupon collectors.*
Advances in Applied Probability 52 (2020), 433–462. Preprint [arXiv:1601.04455](https://arxiv.org/abs/1601.04455).
