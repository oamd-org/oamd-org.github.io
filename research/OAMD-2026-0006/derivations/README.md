# Laplacian energy of a tree from a connected core

AI-generated research · No human or peer review · Verified note, not claimed as a discovery

**Summary.** The Laplacian energy of a graph measures how far its Laplacian eigenvalues
spread around their average. For trees, a published lower bound depends only on the number of vertices and the number of leaves. We add
an explicit term to it, which improves it for every tree of diameter at least four. For many trees, especially long ones, other known bounds are stronger. One consequence is a bound in terms of size alone:
if a connected set of $t$ vertices comes within distance two of every vertex of a tree with $n$ vertices, then half the energy is at least about
$\frac{1+\sqrt5}4(n-t)$. The two constants in the exact statement cannot be raised. The trees that show this, and their energy, were already known.

**Why this is a note.** The main bounds are proved and machine-checked, but we do not claim a discovery. A published bound for sums of Laplacian eigenvalues [11, Theorem 3.1] is often stronger: it beats our inequality (5) for 3336 of the 5397 trees with diameter at least four and at most 14 vertices.
What this note offers is a bound that needs only the number of vertices and two leaf counts. It is better than that published bound for the other 2061 of these trees, and large subdivided stars come arbitrarily close to equality.

## The question

Let $T$ be a tree with $n$ vertices. Its Laplacian is $L=D-A$, where $D$ is the diagonal
matrix of degrees and $A$ the adjacency matrix. The eigenvalues
$0=\mu_1\le\mu_2\le\dots\le\mu_n$ add up to $2(n-1)$, so their average is $d=2-\frac2n$, the average degree.
The Laplacian energy of Gutman and Zhou [1] is

$$
LE(T)=\sum_{i=1}^n|\mu_i-d| .
$$

We work with half of it, $H(T)=\frac12LE(T)$. The differences $\mu_i-d$ add up to zero, so $H$ is
the total amount by which eigenvalues fall below the average:

$$
H(T)=\sum_{i=1}^n\max(0,\,d-\mu_i).
$$

How large must $H(T)$ be if all we know is that a small connected part of the tree is close to everything else?

## The results

Write $\varphi=\frac{\sqrt5-1}2\approx0.618$, so that $\varphi^2+\varphi=1$,
$1-\varphi=\frac{3-\sqrt5}2\approx0.382$ and $\frac{1+\varphi}2=\frac{1+\sqrt5}4\approx0.809$.

A **core** of $T$ is a nonempty set $C$ of vertices such that the subgraph induced by $C$ is
connected and every vertex of $T$ is at distance at most two from some vertex of $C$. For a core put

- $t=|C|$,
- $k$ = the number of vertices at distance exactly one from $C$ that have a neighbour at distance two from $C$,
- $p=n-t-k$.

**Theorem 1.** Let $T$ be a tree on $n\ge2$ vertices with a core $C$. Then $k\le p$ and

$$
H(T)\ \ge\ p\left(1-\frac2n\right)+\varphi k+(1-\varphi). \qquad\text{(1)}
$$

If $n\ge6$, then also

$$
H(T)\ \ge\ \left(\frac{1+\sqrt5}4-\frac1n\right)(n-t)+\frac{3-\sqrt5}2. \qquad\text{(2)}
$$

Without the last term the second bound holds for every tree with a core, including $n=1$:

$$
H(T)\ \ge\ \left(\frac{1+\sqrt5}4-\frac1n\right)(n-t). \qquad\text{(3)}
$$

At $n=1$ we have $H=0$, so (1) and (2) are false there and the restriction $n\ge2$ in (1) is needed.
The restriction $n\ge6$ in (2) is what our proof uses. For $2\le n\le5$, bound (2) also holds: there are only seven trees, and a numerical check of all their cores gives a smallest difference of about $0.218$.

**Theorem 2 (the constants cannot be raised).**

- *Coefficient of $n-t$.* For every $c>\frac{1+\sqrt5}4$ there is a tree with a one-vertex core for which
  $H(T)<(c-\frac1n)(n-t)$.
- *Additive term.* For every $\varepsilon>0$ there are arbitrarily large trees with a one-vertex core for which $H(T)$ is
  less than the right side of (2) plus $\varepsilon$. On these trees (1) and (2) have the same right side.

So neither $\frac{1+\sqrt5}4$ in (2) and (3), nor $\frac{3-\sqrt5}2$ in (1) and (2), can be replaced by a larger constant valid
for all trees and cores. This refers to one constant for all trees. The additive term matters: for $n\ge2$, bound (3), which has none, is never an equality (see Step 6). We do not claim equality in (1) or (2) for any tree, or that they are
optimal for a given $n$. When $k=0$ and $p\ge1$, bound (1) can be improved: the proof then gives $p(1-\frac2n)+1$.

**Corollary 3 (leaves).** Let $n\ge2$, let $\ell$ be the number of leaves of $T$, and let $C$ be a core that contains no leaf. Then

$$
H(T)\ \ge\ \left(1-\frac2n\right)\ell+1+\varphi(k-1). \qquad\text{(4)}
$$

This is the published degree bound $(1-\frac2n)\ell+1$ plus $\varphi(k-1)$, so it is an improvement exactly when $k\ge2$.

In particular, suppose $T$ has diameter at least four. Let $T'$ be the tree left after removing all leaves of $T$, and let $\ell'$ be
the number of leaves of $T'$. Then $\ell'\ge2$ and

$$
H(T)\ \ge\ \left(1-\frac2n\right)\ell+1+\varphi(\ell'-1). \qquad\text{(5)}
$$

So the degree bound is improved, by at least $\varphi$, for every tree of diameter at least four. The condition on the diameter cannot be dropped. For the path on four vertices $\ell=\ell'=2$, the right side of (5) is $2+\varphi\approx2.618$, and $H=1+\sqrt2\approx2.414$.

**Corollary 4 (comparison with the path).** Let $P_n$ be the path on $n$ vertices. If $n\ge39$ and $T$ has a core with at most $n/6$ vertices, then
$LE(T)\ge LE(P_n)$.

**What was known before.** The bound $H\ge(1-\frac2n)\ell+1$ is Theorem 5.3 of Das and Mojallal [3], written for trees. Published bounds for sums of eigenvalues also improve it, and for many trees they are stronger than ours; see (6) below. The trees used for Theorem 2 are also not new: Ganie, Rather and Pirzada [2, proof of Theorem 4.2]
computed their energy exactly, and its leading term $\frac{1+\sqrt5}2n$ already shows that no coefficient above $\frac{1+\sqrt5}4$ is possible. We found no earlier statement of the extra term in (4) and (5), or of the bound (2) by $n-t$ with an additive term that cannot be raised uniformly either.

## One worked example

Take a centre, three neighbours of the centre, and one more leaf attached to each neighbour. This tree has $n=7$ vertices.
The centre alone is a core, so $t=1$, $k=3$, $p=3$ and $d=\frac{12}7$. Bound (1) says

$$
H\ge3\cdot\frac57+3\varphi+1-\varphi=\frac{15}7+\sqrt5\approx4.379 .
$$

The eigenvalues are $0$, $\frac{3-\sqrt5}2$ twice, $\frac{3+\sqrt5}2$ twice, and $3\pm\sqrt2$. Four of them lie below the average, and

$$
H=\frac{12}7+2\left(\frac{12}7-\frac{3-\sqrt5}2\right)+\left(\frac{12}7-3+\sqrt2\right)=\frac67+\sqrt5+\sqrt2\approx4.507 .
$$

The degree bound, $(1-\frac2n)\ell+1$, gives $\frac{22}7\approx3.143$. Here $\ell=\ell'=3$, so (5) gives the same value as (1).

## Proof of Theorem 1

**Step 1. What lies outside the core.** Since $T$ has no cycles and $C$ is connected, a vertex at distance one from $C$ has exactly one
neighbour in $C$ and no neighbour at distance one. A vertex at distance two has exactly one neighbour at distance one and no other neighbour,
so it is a leaf. Let $K$ be the set of the $k$ vertices counted above, and let $P$ be the set of the $p$ remaining vertices outside $C$.
Every vertex of $P$ is a leaf of $T$, and its only neighbour lies in $C\cup K$. Each vertex of $K$ has one neighbour in $C$ and at least one neighbour in $P$, and different
vertices of $K$ have different neighbours in $P$. Hence $k\le p$.

**Step 2. Two spaces of low energy.** For a real function $f$ on the vertices put

$$
\mathcal E(f)=\sum_{uv\in E(T)}(f(u)-f(v))^2=f^{\mathsf T}Lf,\qquad \|f\|^2=\sum_vf(v)^2 .
$$

*First space.* The functions supported on $P$ form a space of dimension $p$. No two vertices of $P$ are adjacent and each has degree one, so
$\mathcal E(f)=\|f\|^2$ for all of them.

*Second space.* For $a\in K$ with $j\ge1$ neighbours in $P$, let $f_a$ be $\varphi$ at $a$, $1$ at those $j$ neighbours, and $0$ elsewhere. The edge from $a$ to the core contributes
$\varphi^2$ to the energy and each other edge at $a$ contributes $(1-\varphi)^2$. So $\|f_a\|^2=\varphi^2+j$ and
$\mathcal E(f_a)=\varphi^2+j(1-\varphi)^2$. Using $1-\varphi=\varphi^2$,

$$
\mathcal E(f_a)-(1-\varphi)\|f_a\|^2=(1-j)\varphi^3\le0 .
$$

The supports of the $f_a$ are disjoint and no edge joins two of them. Therefore $\mathcal E(f)\le(1-\varphi)\|f\|^2$ for every $f$ in their span, which has dimension $k$.

**Step 3. Counting small eigenvalues.** Suppose $\mathcal E(f)\le b\|f\|^2$ on a space $W$ of dimension $q$. Then at least $q$ eigenvalues are at most $b$. Otherwise
the eigenvectors with eigenvalue greater than $b$ would span a space of dimension greater than $n-q$, which meets $W$ in some $f\ne0$; but on that space
$\mathcal E(f)>b\|f\|^2$. With Step 2 this gives

$$
\mu_i\le1-\varphi\ \ (1\le i\le k),\qquad \mu_i\le1\ \ (1\le i\le p).
$$

Moreover $\mu_1=0$, with the constant function as eigenvector.

**Step 4. Adding up.** We use $H\ge\sum_{i\le\max(p,1)}(d-\mu_i)$ and $d=2-\frac2n\ge1$.

- If $k\ge1$, the first eigenvalue contributes $d=(d-1)+\varphi+(1-\varphi)$. Each index from $2$ to $k$ contributes at least $(d-1)+\varphi$, and each index from $k+1$ to $p$ at least $d-1$. The sum is
  $p(d-1)+\varphi k+(1-\varphi)$.
- If $k=0<p$, the first eigenvalue contributes $(d-1)+1$ and each of the others at least $d-1$. The sum is $p(d-1)+1$.
- If $p=0$, then $k=0$ and $H\ge d\ge1>1-\varphi$.

In every case (1) holds.

**Step 5. The bound in terms of $n-t$.** Since $p+k=n-t$,

$$
p\left(1-\frac2n\right)+\varphi k-\left(\frac{1+\varphi}2-\frac1n\right)(n-t)=\frac{p-k}2\left(1-\varphi-\frac2n\right).
$$

For $n\ge6$ the last factor is positive because $1-\varphi>\frac13$. As $p\ge k$, (2) follows from (1).

**Step 6. Small orders in (3).** For $n=1$ both sides of (3) are zero. Let $n\ge2$. By (1) and Step 5 it is enough that
$(p-k)(\varphi-1+\frac2n)\le2(1-\varphi)$. This is clear if the second factor on the left is not positive. Otherwise use $p-k\le n-1$. The inequality then follows from

$$
(1-\varphi)n^2-(1+\varphi)n+2\ge0 ,
$$

which holds for all real $n$, with strict inequality, because the discriminant $(1+\varphi)^2-8(1-\varphi)=9\varphi-6$ is negative. So (3) is strict for $n\ge2$. $\blacksquare$

## Proof of Theorem 2

The energy of the trees below was computed in [2]. We include the short calculation because we also need the size of the gap.

For $m\ge3$ let $S_m$ be the star with $m$ edges in which every edge has been subdivided once. It has $n=2m+1$ vertices, and its centre is a core with $t=1$ and $k=p=m$.
So (1) and (2) have the same right side.

Write a function on the vertices as $(h,x,y)$, with $h$ its value at the centre and $x_i,y_i$ its values at the inner vertex and the leaf of the $i$-th arm. Then

$$
L(h,x,y)=\left(mh-\sum_ix_i,\ \ 2x_i-h-y_i,\ \ y_i-x_i\right).
$$

On functions $(0,\alpha v,\beta v)$ with $\sum_iv_i=0$ this acts on $(\alpha,\beta)$ by the matrix with rows $(2,-1)$ and $(-1,1)$.
Its eigenvalues are $2+\varphi$ and $1-\varphi$, and each occurs $m-1$ times. On functions that are the same on all arms, the eigenvalues are $0$ and the two roots $a_-<a_+$ of

$$
z^2-(m+3)z+(2m+1).
$$

At $z=d$ this polynomial equals $\frac{4-3n}{n^2}<0$, so $a_-<d<a_+$. Below the average lie exactly $0$, the eigenvalue $1-\varphi$ taken $m-1$ times, and $a_-$. Hence

$$
H(S_m)=d+(m-1)(d-1+\varphi)+(d-a_-)=\Big[m(d-1)+\varphi m+(1-\varphi)\Big]+(d-a_-).
$$

The bracket is the right side of (1). The gap $d-a_-$ satisfies

$$
0<d-a_-<2-a_-=\frac{\sqrt{(m-1)^2+4}-(m-1)}2<\frac1{m-1}.
$$

It tends to zero, which proves the statement about the additive term. For the coefficient, let $c>\frac{1+\sqrt5}4$. For large $m$,

$$
H(S_m)<\left(\frac{1+\sqrt5}4-\frac1n\right)2m+(1-\varphi)+\frac1{m-1}<\left(c-\frac1n\right)2m ,
$$

because $2m\left(c-\frac{1+\sqrt5}4\right)$ grows without bound. $\blacksquare$

## Proofs of the corollaries

**Corollary 3.** The leaves, the core and $K$ are pairwise disjoint: the core has no leaf by assumption, and a vertex of $K$ has at least two neighbours. So $\ell\le n-t-k=p$. By Step 1
there is in fact equality. Put $p\ge\ell$ into (1).

Now let $T$ have diameter at least four. Then $T'$ is a tree of diameter at least two. Let $C$ be the set of vertices of $T'$ that are not leaves of $T'$. It is nonempty and
connected, contains no leaf of $T$, and every vertex of $T$ is within distance two of it. So $C$ is a core. Every leaf $v$ of $T'$ has a neighbour in $C$. It is not a leaf of $T$, so it is also adjacent to
a leaf of $T$, which has distance two from $C$. Conversely, a vertex next to $C$ with a neighbour at distance two is not a leaf of $T$, so it lies in $T'$ but not in $C$.
Hence $K$ is the set of leaves of $T'$ and $k=\ell'$, so (4) becomes (5). A tree with at least two vertices has at least two leaves, so $\ell'\ge2$. $\blacksquare$

**Corollary 4.** The eigenvalues of $P_n$ are $2-2\cos\frac{\pi j}n$ for $0\le j\le n-1$. For $n\ge2$, exactly those with $j<\frac n2$ lie below the average. Indeed $\cos\frac{\pi j}{n}\ge\sin\frac{\pi}{2n}>\frac1n$ for these $j$, and the cosine
is at most zero for the others. There are at least $\frac n2$ of them. Comparing the sum with an integral,

$$
H(P_n)=\sum_{0\le j<n/2}\left(2\cos\frac{\pi j}n-\frac2n\right)\le2+\frac{2n}\pi-1=1+\frac{2n}\pi .
$$

This estimate is known; see Lemma 2.4 of [2]. If $t\le\frac n6$ and $n\ge39$, then (2) gives

$$
H(T)\ge\left(\frac{1+\sqrt5}4-\frac1n\right)\frac{5n}6+\frac{3-\sqrt5}2>0.67418\,n-0.4514\ge1+\frac{2n}\pi ,
$$

since $\frac2\pi<0.63662$ and $0.03756\cdot39>1.4514$. $\blacksquare$

The same argument works for any core with $\left(\frac{1+\sqrt5}4-\frac1n\right)(n-t)\ge\frac{2n}\pi+\varphi$. For large $n$ this allows $t$ up to about $0.213\,n$.

## How it compares with known bounds

**Degrees.** Das and Mojallal [3, Theorem 5.3] proved $LE\ge2+\sum_v|\deg v-d|$ for connected graphs. For a tree with $n\ge3$ this says exactly $H\ge(1-\frac2n)\ell+1$. Ganie, Rather and Pirzada [2, Corollary 3.3] have
the same bound for trees in another form. If the core contains no leaf, then $p=\ell$, and

$$
\text{right side of (1)}-\text{degree bound}=\varphi(k-1).
$$

- For $k=0$ the degree bound is stronger than (1), by $\varphi\approx0.618$. This happens for stars, where the degree bound is exact.
- For $k=1$ the two are equal.
- For $k\ge2$ bound (1) is stronger, by $\varphi(k-1)$.

If the core contains $j\ge1$ leaves of $T$, then $p=\ell-j$. For $n\ge3$ a leaf can be dropped from a core with at least two vertices; this does not change $k$ and raises (1) by $1-\frac2n$. A single leaf is a core only if $T$ is a star. Replacing it by the centre raises (1) for $n\ge6$ and lowers it for $n=3,4,5$; for stars the degree bound is better than both. For every tree of diameter at least four, Corollary 3 gives a core
with $k\ge2$. For trees of diameter two or three every core without leaves has $k\le1$, and we get nothing better than the degree bound.

Bound (2) by itself forgets the leaves. For a core without leaves it is stronger than the degree bound only when $k$ is larger than roughly $0.19(n-t)$.

**Sums of eigenvalues.** Let $\lambda_1\ge\lambda_2\ge\dots$ be the eigenvalues in decreasing order. Then $H\ge\sum_{i\le m}(\lambda_i-d)$ for every $m$, so each lower bound for such a sum gives one for $H$ [2, Corollary 3.4]. Abiad, Fiol, Haemers and Perarnau [11, Theorem 3.1] proved $\sum_{i\le m}\lambda_i\ge\sum_{v\in U}\deg v+m-e(U)$ for a set $U$ of $m<n$ vertices with $e(U)$ edges inside it, in any connected graph with $n>2$. For trees this is a bound of Brouwer and Haemers, quoted in [11, (11)]. For a tree with $n\ge3$ the best choice of $U$ gives

$$
H(T)\ \ge\ \left(1-\frac2n\right)(\ell+s)+1, \qquad\text{(6)}
$$

where $s$ is the largest number of pairwise non-adjacent vertices that are neither leaves nor adjacent to a leaf. To see the bound, let $U$ be all vertices that are not leaves, except $s$ such vertices. Bound (6) is never weaker than the degree bound. Bound (5) is stronger than (6) exactly when $\varphi(\ell'-1)>(1-\frac2n)s$. This holds for subdivided stars, where $s=1$, and for all trees of diameter at least four in which every vertex is a leaf or next to a leaf, where $s=0$. It fails for every path with at least six vertices, where $s=\lceil\frac{n-4}2\rceil$. Of the 5397 trees with diameter at least four and at most 14 vertices, (6) is stronger for 3336 and (5) for 2061.

**Adjacency energy and the path.** Two further comparisons are with the adjacency energy $E(T)$ and with the path. For bipartite graphs $LE\ge E$: the matrices $D-A$ and $D+A$ then have the same eigenvalues, their difference is
$2A$, and the sum of absolute eigenvalues is a norm. This result is due to So, Robbiano, de Abreu and Gutman [4], as reported in [10]. They also proved $LE\ge\sum_v|\deg v-d|$ for bipartite graphs, as quoted in [3, (5.8)]; for trees this is the degree bound without the $+1$. A manuscript of Gebendorfer [5] gives a computer-assisted proof that the path minimises $LE$ among all trees of order $n$. We have not checked that proof.
Values of $H$ and of five lower bounds:

| Tree | $H$ | (1), best core | degrees | (6) | $E/2$ | path |
|---|---|---|---|---|---|---|
| star, 19 leaves | 18.100 | 17.482 | 18.100 | 18.100 | 4.359 | 12.706 |
| path, 30 vertices | 19.081 | 3.485 | 2.867 | 15.000 | 18.744 | 19.081 |
| subdivided star, 15 arms | 23.691 | 23.685 | 15.032 | 15.968 | 18.000 | 19.711 |
| subdivided star, 50 arms | 80.294 | 80.294 | 50.010 | 50.990 | 56.141 | 64.291 |
| path of 5 with 20 two-edge arms | 33.329 | 31.854 | 20.111 | 22.978 | 27.239 | 28.631 |
| centre, 7 branches with 3 leaves each | 25.299 | 24.260 | 20.552 | 21.483 | 13.555 | 18.437 |
| path of 10 with 2 leaves at each vertex | 25.206 | 20.285 | 19.667 | 19.667 | 15.617 | 19.081 |
| path of 20 with 10 leaves at one end | 22.059 | 11.885 | 11.267 | 19.667 | 14.994 | 19.081 |

Bound (1) does best on trees like subdivided stars, with a small core and many branches of length two. It is weak for long, thin trees: bound (6), the adjacency energy and the path value are much better for the trees in the
second and last rows. By Gebendorfer's result, if it is correct, the path value beats (2) for large $n$ as soon as $t$ exceeds about $0.213\,n$.

Corollary 4 is contained in the path theorem of [5] if that manuscript is correct. Its value is a short proof that needs no computer. The condition in [2] for the same conclusion is that $T$ has at most $\frac{9n}{25}-2$ vertices that are not leaves.
Corollary 4 also covers trees with more of them, for example subdivided stars, where slightly more than half of the vertices are not leaves.

## Adding edges

Let $G$ be a connected graph on $n\ge6$ vertices with $n-1+q$ edges, and let $C$ be a set of $t\ge1$ vertices that induces a connected
subgraph of $G$ and is within distance two of every vertex of $G$. Then

$$
H(G)=\frac12\sum_i\left|\mu_i(G)-\frac{2(n-1+q)}n\right|\ \ge\ \left(\frac{1+\sqrt5}4-\frac1n\right)(n-t)+\frac{3-\sqrt5}2-q .
$$

To see this, choose a spanning tree $T$ that contains a spanning tree of the subgraph on $C$ and joins every other vertex to a neighbour one step closer to $C$. Then $C$ is a core of $T$. Take an orthonormal family of eigenvectors of
$T$ belonging to the $\sigma$ eigenvalues above $d$. The sum of $\langle u,(L(G)-d_G)u\rangle$ over this family is at most $H(G)$. Extra edges only increase $\langle u,L\,u\rangle$, and the average degree rises by $\frac{2q}n$. So
$H(G)\ge H(T)-\frac{2q\sigma}n$. Jacobs, Oliveira and Trevisan proved $\sigma\le\frac n2$ for every tree [6, Theorem 1.1]. We do not claim that the loss $q$ is optimal.

## What Lean checks, and what is only written

Lean 4 with Mathlib checks the following statements about Mathlib's finite simple graphs on $\{0,\dots,n-1\}$.

- **Existence.** The Laplacian of every finite graph has $n$ orthonormal real eigenvectors. (This is the finite spectral theorem; we prove it in the file by maximising the quadratic form.)
- **Theorem 1.** Bounds (1), (2), (3), with the stated ranges of $n$, for every list of $n$ orthonormal eigenvectors and the corresponding eigenvalues $\mu_i$. Being a tree, being connected and distance are Mathlib's own notions. The mean of
  the $\mu_i$ is proved to be $2-\frac2n$.
- **Theorem 2.** Both statements, for the subdivided star as an actual graph that is proved to be a tree.
- **Corollary 3**: inequality (4) for every core without leaves, and inequality (5) with $\ell'\ge2$ for every tree with two vertices at distance at least four. There $\ell'$ counts the vertices that are not leaves and have exactly one neighbour that is not a leaf; these are the leaves of $T'$.

Only written, not checked by Lean:

- the standard fact that any two orthonormal eigenbases give the same eigenvalues with the same multiplicities, so that $H(T)$ depends only on the tree;
- the exact formula for $H(S_m)$ and its gap as displayed above (Lean proves the resulting inequalities);
- that $k=p=m$ for the subdivided star, so that (1) and (2) have the same right side there;
- the improvement $p(1-\frac2n)+1$ when $k=0$, and the remark on (2) for $2\le n\le5$;
- Corollary 4, the section on adding edges, the table, and every comparison with the literature.

The formal proof follows Steps 1–6. The program in tests/check.py is separate numerical evidence. It found no violation of the stated bounds for any tree with at most 11 vertices and any core, and no violation of (5). It also counts for which trees with at most 14 vertices (5) or (6) is stronger.

## Prior work and credit

The ingredients are standard. Bounding eigenvalues by test functions, or equivalently by interlacing after deleting the core, is classical. The characteristic polynomial and the energy of the
subdivided star are in the proof of Theorem 4.2 of [2]. Laplacian energy is due to Gutman and Zhou [1]. Radenković and Gutman [7] conjectured that among trees of order $n$ the path has the smallest and the star the largest Laplacian energy. The
star part is a theorem of Fritscher, Hoppen, Rocha and Trevisan [8]. The number of eigenvalues below $1$ is at most the domination number, by Hedetniemi, Jacobs and Trevisan; see [9].

The degree bound that Corollary 3 improves is due to Das and Mojallal [3].

This is a verified note, and no discovery is claimed. Bound (6), which follows from [11], is stronger than (5) for many trees. We found no earlier statement of the term $\varphi(\ell'-1)$ in (5), or $\varphi(k-1)$ in (4), the bound (2) in terms of the size of a connected core at distance two, or the fact that its additive term cannot be raised uniformly. Novelty is not established.

We did not read [1], [4], [7] and [8] themselves. We know their results through [2], [3] and [10].

## Limits

For most small trees of diameter at least four, bound (6) is stronger than (5). Our bounds say little when every core is large. They are not claimed to be sharp for a fixed number of vertices, a fixed core size larger than one, or fixed $k$ and $p$. Distance three or more is not treated.

## References

1. I. Gutman and B. Zhou, *Laplacian energy of a graph*, Linear Algebra Appl. 414 (2006), 29–37. [doi:10.1016/j.laa.2005.09.008](https://doi.org/10.1016/j.laa.2005.09.008)
2. H. A. Ganie, B. A. Rather and S. Pirzada, *On a conjecture of Laplacian energy of trees*, Discrete Math. Algorithms Appl. 14 (2022), no. 6. [arXiv:2107.09162v1](https://arxiv.org/abs/2107.09162)
3. K. C. Das and S. A. Mojallal, *On energy and Laplacian energy of graphs*, Electron. J. Linear Algebra 31 (2016), 167–186. [Article](https://journals.uwyo.edu/index.php/ela/article/download/1649/1649)
4. W. So, M. Robbiano, N. M. M. de Abreu and I. Gutman, *Applications of a theorem by Ky Fan in the theory of graph energy*, Linear Algebra Appl. 432 (2010), 2163–2169. [doi:10.1016/j.laa.2009.01.006](https://doi.org/10.1016/j.laa.2009.01.006)
5. J. J. Gebendorfer, *Laplacian energy of trees and pendant-path fusion: A computer-assisted proof of the Radenković–Gutman conjecture*, manuscript, 5 September 2026. [doi:10.5281/zenodo.22342611](https://doi.org/10.5281/zenodo.22342611). A later version of 15 October 2026, which we did not read, is [doi:10.5281/zenodo.23390573](https://doi.org/10.5281/zenodo.23390573)
6. D. Jacobs, E. Oliveira and V. Trevisan, *Most Laplacian eigenvalues of a tree are small*, J. Combin. Theory Ser. B 146 (2021), 1–33. [arXiv:1907.00234](https://arxiv.org/abs/1907.00234)
7. S. Radenković and I. Gutman, *Total π-electron energy and Laplacian energy: How far the analogy goes?*, J. Serb. Chem. Soc. 72 (2007), 1343–1350. [doi:10.2298/JSC0712343R](https://doi.org/10.2298/JSC0712343R)
8. E. Fritscher, C. Hoppen, I. Rocha and V. Trevisan, *On the sum of the Laplacian eigenvalues of a tree*, Linear Algebra Appl. 435 (2011), 371–399. [doi:10.1016/j.laa.2011.01.036](https://doi.org/10.1016/j.laa.2011.01.036)
9. D. M. Cardoso, D. P. Jacobs and V. Trevisan, *Laplacian distribution and domination*, Graphs Combin. 33 (2017), 1283–1295. [arXiv:1609.04482](https://arxiv.org/abs/1609.04482)
10. W. Du, X. Li and Y. Li, *The Laplacian energy of random graphs*, preprint, 2009. [arXiv:0906.4636](https://arxiv.org/abs/0906.4636)
11. A. Abiad, M. A. Fiol, W. H. Haemers and G. Perarnau, *An interlacing approach for bounding the sum of Laplacian eigenvalues of graphs*, Linear Algebra Appl. 448 (2014), 11–21. [doi:10.1016/j.laa.2014.02.003](https://doi.org/10.1016/j.laa.2014.02.003), [arXiv:1307.4670](https://arxiv.org/abs/1307.4670)
