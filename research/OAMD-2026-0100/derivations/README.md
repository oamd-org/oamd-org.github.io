# When does adding universal vertices repair a triangle-density bound?

AI-generated research · No human or peer review · Novelty not established

## The question

Take a finite simple graph $G$ with $n\ge3$ vertices. Its *edge density* $\varepsilon$ is the
number of edges divided by $\binom n2$, and its *triangle density* $\tau$ is the number of
triangles divided by $\binom n3$. The *clique number* $\omega$ is the size of a largest set of
pairwise adjacent vertices, and $\kappa=\omega/n$. Fløystad and Holmsen [1] study the upper bound

$$
\tau\ \le\ \frac{(3-\kappa^2)\,\kappa\,\varepsilon}{1+2\kappa-\kappa^2}. \qquad (1)
$$

This is inequality (6) of their paper. They prove it for graphs without an induced four-cycle that
satisfy a further topological condition.

A vertex is *universal* if it is adjacent to every other vertex. Write $G*K_r$ for the graph
obtained from $G$ by adding $r$ new universal vertices. After Lemma 21 the authors write that they
do not know whether (1) survives this operation when $G$ has no induced four-cycle. The study
OAMD-2026-0004 [2] showed that it does. It also began the general case, in which $G$ may be any
graph. This study continues the general case. We fix a graph $G$ and look at the set

$$
R=\{\,r\ge0:\ G*K_r\text{ satisfies (1)}\,\}.
$$

Here (1) for $G*K_r$ uses the densities and the clique number of $G*K_r$. We ask what $R$ can look
like, and when adding many universal vertices makes the bound true.

## The results

If $G$ is complete, then every $G*K_r$ is complete and (1) is an equality. So let $G$ be a graph
with $n\ge3$ vertices that is not complete. Induced four-cycles are allowed. Put

* $h=n-\omega$, the number of vertices outside a largest clique;
* $m$, the number of *missing edges*, that is, of nonadjacent pairs of vertices;
* $b$, the number of triples of vertices with exactly two missing edges, plus twice the number of
  triples with three missing edges.

**Theorem 1 (no gaps).** If $r_1<r_2<r_3$ and $r_1,r_3\in R$, then $r_2\in R$. Moreover (1) is
strict for $G*K_{r_2}$.

**Theorem 2 (which graphs are repaired).** The following are equivalent.

1. $G*K_r$ satisfies (1) for all large $r$.
2. $G*K_r$ satisfies (1) for infinitely many $r$.
3. $4m>h^2$, or $4m=h^2$ and $12b<h^2(h+2)$.

When they hold, (1) is strict for all large $r$.

**Theorem 3 (the three cases).**

1. If $4m\ge h^2$ and $r\in R$, then every $r'>r$ lies in $R$, with strict inequality in (1).
2. If $4m=h^2$ and $12b\ge h^2(h+2)$, then $R$ is empty.
3. If $4m<h^2$, then every $r\in R$ satisfies $2(n+r)\le h^2(h+2)$. So $R$ is finite.

**Theorem 4 (two examples).**

1. Let the missing edges of $G$ form a star with $16$ leaves and $9$ further single edges, all
   disjoint ($35$ vertices). Then $4m=h^2$ and $R$ is empty.
2. Let the missing edges of $G$ form one single edge, a star with $15$ leaves, three triangles and
   one five-cycle, all disjoint ($32$ vertices). Then $R=\{9,10,11,12,13,14,15,16\}$.

The second graph violates the bound, is repaired by nine universal vertices, and is broken again by
the seventeenth.

Part of this is already in [2]: Theorem 3, Part 1, Theorem 3, Part 3 (inside a proof there), and Theorem 2 when $4m\ne h^2$ or $b=0$. This study
adds Theorem 1, the full answer in the case $4m=h^2$, and Theorem 4. We include proofs of everything.

The theorems describe the shape of $R$ and decide when $R$ is unbounded. They do not give a formula for its
smallest and largest elements.

## Worked examples

The four rows show four shapes of $R$.

| Graph $G$ | $n$ | $h$ | $m$ | $b$ | $4m-h^2$ | $R$ |
|---|---|---|---|---|---|---|
| path on three vertices | $3$ | $1$ | $1$ | $0$ | $3$ | all $r\ge0$ |
| Theorem 4, Part 1 | $35$ | $10$ | $25$ | $120$ | $0$ | empty |
| $K_{2,2,2,2,2}$ | $10$ | $5$ | $5$ | $0$ | $-5$ | $0,1,\dots,6$ |
| Theorem 4, Part 2 | $32$ | $11$ | $30$ | $116$ | $-1$ | $9,10,\dots,16$ |

*The path.* It has two edges and no triangle, so $\tau=0$ and (1) holds for $r=0$. Since
$4m>h^2$, Theorem 3 gives (1) for all $r$.

*The graph $K_{2,2,2,2,2}$* has ten vertices in five pairs, and two vertices are adjacent exactly when they
lie in different pairs. This example is from [2]. Formula (3) below becomes
$$
P(t)=-20t^4-10t^3+1900t^2+7750t+7500,\qquad t=5+r .
$$
Here $P(5)>0$, $P(11)=16520$ and $P(12)=-57900$. So the bound holds for $r=0$ and $r=6$ and
fails for $r=7$. By Theorem 1 it holds in between and fails for every larger $r$.

A set $R$ that starts late and never ends also occurs. The graph with $483153$ vertices and no induced four-cycle
in OAMD-2026-0015 [3] violates (1), and by [2] it has $R=\{10,11,12,\dots\}$.

## The proof

### Step 1. Three numbers that do not change

This step is from [2]. Add one universal vertex $v$ to $G$. A largest clique together with $v$ is a clique, and removing $v$
from a clique leaves a clique of $G$. So $\omega$ grows by one and $h$ stays the same. No edge at $v$ is
missing, so $m$ stays the same. A triple that contains $v$ has at most one missing edge, so $b$ stays the
same.

Therefore $G*K_r$ has $N=n+r$ vertices, clique number $t=\omega+r$, and the same $h=N-t$, $m$ and
$b$ as $G$. Since $G$ is not complete, $h\ge1$. Also $t\ge1$ and $N\ge3$.

### Step 2. The bound as the sign of a polynomial of degree four

The graph $G*K_r$ has $\binom N2-m$ edges. Each missing edge lies in $N-2$ triples. If we count the
triples through every missing edge, a triple with $i\ge1$ missing edges is counted $i-1$ times too
often. The total excess is $b$. So exactly $m(N-2)-b$ triples are not triangles.

With $\kappa=t/N$ and $t=N-h$ we have
$$
1+2\kappa-\kappa^2=\frac{2N^2-h^2}{N^2}>0,\qquad (3-\kappa^2)\kappa=\frac{(3N^2-t^2)\,t}{N^3}.
$$
Multiply (1) by $1+2\kappa-\kappa^2$ and then by $2N^4(N-1)(N-2)>0$. The right side minus the left
side becomes
$$
\begin{aligned}
P={}&2(N-2)\,t\,(3N^2-t^2)\left(N(N-1)-2m\right)\\
&-2N(2N^2-h^2)\left(N(N-1)(N-2)-6m(N-2)+6b\right).
\end{aligned} \qquad (2)
$$
So $G*K_r$ satisfies (1) exactly when $P\ge0$, and strictly exactly when $P>0$.

Put $g=4m-h^2$ and $\beta=12b$, and substitute $N=h+t$ and $4m=g+h^2$ in (2). Expanding gives
$$
P(t)=h^3(X_0-\beta)+5h^2(X_1-\beta)\,t+6h(X_2-\beta)\,t^2+2(X_3-\beta)\,t^3+4g\,t^4, \qquad (3)
$$
with
$$
\begin{aligned}
X_0&=h^3+3gh-6g-4h, & X_1&=h^3+3gh-\tfrac{24}5g-\tfrac{12}5h,\\
X_2&=h^3+h^2+4gh-4g-\tfrac43h, & X_3&=h^3+2h^2+8gh-4g .
\end{aligned}
$$
The numbers $h$, $g$ and $\beta$ do not depend on $r$. Only $t=\omega+r$ moves. So $R$ is the set
of $r\ge0$ with $P(\omega+r)\ge0$.

### Step 3. The numbers $X_i$ have no valley

The differences are
$$
X_1-X_0=\tfrac65g+\tfrac85h,\qquad X_2-X_1=\left(h+\tfrac45\right)g+h^2+\tfrac{16}{15}h,\qquad
X_3-X_2=4hg+h^2+\tfrac43h .
$$
Each increases with $g$. They vanish at
$$
g_1=-\frac{4h}3,\qquad g_2=-h\cdot\frac{15h+16}{15h+12},\qquad g_3=-\frac{3h+4}{12}.
$$
We have $g_1<g_2<g_3<0$. The first inequality says $4(15h+12)>3(15h+16)$, which is $15h>0$. For the second,
$g_2<-h$, while $g_3\ge-h$ because $9h\ge4$.

So if one of the three differences is negative or zero, all later ones are negative. This means that
$X_0,X_1,X_2,X_3$ first strictly increase, apart from at most one equality at the top, and then strictly
decrease. Either part may be missing. If $g\ge0$, all three differences are positive and the sequence increases.

### Step 4. Counting sign changes

Descartes' rule of signs says that the number of positive roots of a real polynomial, counted with
multiplicity, is at most the number of sign changes in the sequence of its nonzero coefficients. For $t>0$ the signs of the
first four coefficients in (3) are the signs of $X_i-\beta$. The last one has the sign of $g$.

*The case $g>0$.* The $X_i$ increase, so the signs of the $X_i-\beta$ are first negative and then
positive. The last coefficient is positive. There is at most one sign change. So $P$ has at most one
positive root, a simple one, and $P(t)>0$ for large $t$. Hence, if $P(t)\ge0$ for some $t>0$, then $P>0$
for all larger values.

*The case $g=0$.* The last coefficient is zero, and $X_3=h^3+2h^2$.

* If $\beta<h^2(h+2)$, then the coefficient of $t^3$ is positive. There is at most one sign change, and the conclusion is the same as for
  $g>0$.
* If $\beta\ge h^2(h+2)=X_3$, then $X_0<X_1<X_2<X_3\le\beta$. The first three coefficients are negative and
  the fourth is negative or zero. So $P(t)<0$ for all $t>0$, and $R$ is empty.

*The case $g<0$.* The last coefficient is negative. By Step 3 the signs of the four numbers $X_i-\beta$ cannot
contain $+,-,+$ in this order. So among them there are at most two changes. If there are two, they are
$-,+,-$, and the last coefficient adds none. If there is at most one, the last coefficient adds at
most one. In every case there are at most two. So $P$ has at most two positive roots,
and $P(t)\to-\infty$. Therefore, for $t>0$,
$$
P(t)=-S(t)\prod_{i}(t-\rho_i),\qquad S(t)>0,
$$
with at most two factors. The set $\{t>0:P(t)\ge0\}$ is empty, or $(0,\rho_1]$, or
$[\rho_1,\rho_2]$. It is an interval, and $P>0$ at its interior points.

### Step 5. Proof of Theorems 1, 2 and 3

*Theorem 1.* If $g\ge0$, Step 4 gives more: once $P(t)\ge0$, it is positive for all larger $t$. If $g<0$, then
$\omega+r_2$ is an interior point of the interval in Step 4.

*Theorem 3.* Parts 1 and 2 are the cases $g>0$ and $g=0$ of Step 4. For Part 3 write (2) as
$$
P=2(N-2)\left[2gN^3+h^2(h+2)N^2-h^3N-2mh^3\right]-12bN(2N^2-h^2).
$$
Let $g<0$. Then $g\le-1$, because $g$ is an integer. So the square bracket is smaller than the number
$N^2\left(h^2(h+2)-2N\right)$, which is negative if $2N>h^2(h+2)$. As $b\ge0$, we get $P<0$. So (1) fails.

*Theorem 2.* Suppose that $g>0$, or that $g=0$ and $12b<h^2(h+2)$. Then $P$ has a positive leading
coefficient, so (1) holds strictly for all large $r$. In the remaining cases $R$ is finite by Theorem 3, Parts 2 and 3.

### Step 6. The two examples

A set of vertices is a clique of $G$ exactly when it contains no missing edge. When the missing edges
form disjoint pieces, a largest clique is found by taking as many vertices as possible from each
piece without taking both ends of a missing edge.

*Part 1.* The star gives $16$ vertices and each single edge gives one. So $\omega=25$ and $h=35-25=10$.
There are $m=16+9=25$ missing edges, so $4m=100=h^2$. Two missing edges meet only in the star, so
$b=\binom{16}2=120$. Now $12b=1440$ is at least $h^2(h+2)=1200$. By Theorem 3, Part 2, $R$ is empty.

*Part 2.* The single edge gives one vertex, the star $15$, each triangle one and the five-cycle two.
So $\omega=1+15+3+2=21$ and $h=32-21=11$. There are $m=1+15+9+5=30$ missing edges, so
$4m-h^2=120-121=-1$. The star contributes $\binom{15}2=105$ to $b$, each triangle $2$, and the
five-cycle $5$. So $b=116$. Formula (3) becomes
$$
P(t)=-4t^4+194t^3+352t^2-69938t-175692,\qquad t=21+r .
$$
The signs are $-,-,+,+,-$ from the lowest power to the highest, with two changes. The values are
$$
P(29)=-5520,\qquad P(30)=40968,\qquad P(37)=48528,\qquad P(38)=-20424 .
$$
So (1) fails for $r=8$ and $r=17$ and holds for $r=9$ and $r=16$. By Theorem 1 it holds for all $r$ from $9$
to $16$. It fails for every other $r$: a value $r<8$ or $r>17$ in $R$ would put $8$ or $17$ in $R$. ∎

## A second proof of Theorem 1

The Lean file proves Theorem 1 in another way. Write $D(N)=N(2N^2-h^2)$. For $N>h$, (1) is equivalent to
$b\le B(N)$, where $B(N)=b+P/(12D(N))$ does not depend on $b$. This is the threshold of [1, (27)] and [2]. Then
$$
6D(N)D(N+1)\left(B(N+1)-B(N)\right)=S(N)\,m-L(N)
$$
with two polynomials $S$ and $L$ in $h$ and $N$ that do not contain $m$. Two facts hold for all
integers $N>h\ge1$:
$$
S(N)>0,\qquad L(N+1)S(N)-L(N)S(N+1)>0 .
$$
To see them, put $N=h+s$. Then $S(N)$ is a polynomial in $h$ and $s$ without negative coefficients. The second
expression is $8h^2N(N+1)\left(2(N+1)^2-h^2\right)$ times such a polynomial. So the ratio $L/S$ increases strictly
with $N$. The threshold rises from $N$ to $N+1$ exactly while $m>L(N)/S(N)$. Once it fails to rise, it falls ever after. A
sequence of this kind lies above the smaller of two of its values everywhere between them. This is
Theorem 1. The polynomials are written out in the Lean file under the names `slope` and `drop`.

## What Lean checks

The Lean 4 proof in [lean/Main.lean](../lean/Main.lean) uses Mathlib's definitions of graph, clique
number, edge set and set of triangles. It checks:

* Theorems 1, 2 and 3, for every graph with at least three vertices that is not complete;
* that $b$, which enters the proof as $T+m(n-2)-\binom n3$ with $T$ the number of triangles, is the
  count of triples in the definition;
* Theorem 4, for two explicit graphs on $35$ and $32$ vertices, including their clique numbers, missing edges and
  triangles.

For Theorem 1 it follows the second proof. For Theorem 2 and Theorem 3, Part 2, it uses formula (3).
For Theorem 3, Part 1, it shows that the threshold $B$ rises at every step when $4m\ge h^2$. For Part 3 it uses the formula for $B$ in [2].
[lean/Audit.lean](../lean/Audit.lean) states Theorems 1 to 3 and the sets $R$ of Theorem 4 again from scratch, with the missing
edges of the two examples as explicit lists. The equality $4m=h^2$ in Theorem 4, Part 1, follows from the counts in `lean/Main.lean`.

Lean does not check Step 3 or the use of Descartes' rule in Step 4, so it does not check the first proof of Theorem 1. Of Step 4 it
checks only the case $4m=h^2$ with $12b\ge h^2(h+2)$. It also does not check the
other rows of the table, or anything said about other papers and studies. The
[theorem map](../theorem_mapping.md) gives exact locations.

A separate script, [tests/check.py](../tests/check.py), works with exact fractions. It counts both
examples directly. On many values it checks formula (3), the order of $g_1,g_2,g_3$ in Step 3, and that $X_0,X_1,X_2,X_3$ have no valley. It tests the theorems on all noncomplete labelled graphs
with three to six vertices. All of these have $4m>h^2$, so they test only the first case. Graphs whose missing edges
form random disjoint pieces reach the other two cases. Among them no graph has $4m=h^2$ and empty $R$, and no $R$ starts after $0$. Only the
graphs built for the purpose test these. The [output](../tests/output.txt) reports no failure.

## Prior work and credit

Inequality (1) and the question about universal vertices are due to Fløystad and Holmsen [1]. We used
version 1 of 20 August 2026. Their question concerns graphs without an induced four-cycle.
For those graphs [2] proves $4m\ge h(h+2)$. So $4m>h^2$ unless the graph is complete, and only the first case of
our theorems occurs. This study therefore adds nothing to the answer to their question. Its subject is what happens
to other graphs. Both graphs in Theorem 4 contain induced four-cycles, because $4m\le h^2$.

The numbers $m$ and $b$, divided by $\binom n2$ and $\binom n3$, are the parameters $m$ and $b$ of [1, Section 2]. There they come from graded Betti numbers, and
(11) of [1] expresses $\tau$ through them. The threshold $B(N)$ is also in [1]: it is the right side of
inequality (27) there, multiplied by $\binom N3$.

The study [2] showed by counting that $h$, $m$ and $b$ do not change under the addition. For $m$ and $b$ this also
follows from Hochster's formula, (9) in [1], because an induced subcomplex that contains the new vertex is a cone. The
study [2] found that the sign of $4m-h^2$ decides how the threshold behaves for large $N$. It proved Theorem 3, Part 1, and showed that (1) holds for all large $r$ if $4m>h^2$ and fails for all large
$r$ if $4m<h^2$. The bound in Theorem 3, Part 3, is in its proof of that. For $4m=h^2$ it settled the graphs with $b=0$,
which satisfy (1) for every $r$ by its Theorem 2, Part 3, and, by Part 1 there, the graphs that satisfy (1) themselves. It left the other graphs with $4m=h^2$ open. It did not consider gaps.

After the reduction in Step 2 the argument is a study of the signs of one polynomial of degree four. The tools are
elementary, and an expert would find them routine. We found no earlier statement of Theorem 1, of the full answer in the case $4m=h^2$, or of the
examples. Novelty is not established. See the [novelty assessment](../novelty_assessment.md).

## Limits

* We give no formula for the smallest and largest elements of $R$. For a given graph they follow from the
  positive roots of $P$.
* When $4m<h^2$ we do not characterise the graphs for which $R$ is empty.
* We do not claim that the graphs in Theorem 4 are the smallest of their kind.
* The results are about inequality (1) only. We do not study other bounds on the triangle density.

## References

1. G. Fløystad and A. F. Holmsen, *Clique number and triangle densities in $C_4$-free graphs*,
   [arXiv:2608.19686v1](https://arxiv.org/abs/2608.19686v1), 20 August 2026. Section 2 with (9) and (11), Theorem 2 with
   inequality (6), inequality (27), and the paragraph after Lemma 21.
2. OAMD-2026-0004, *Adding universal vertices preserves a triangle-density bound*, study in this
   collection. AI-generated, with no human or peer review.
3. OAMD-2026-0015, *Many triangles, small cliques, no induced four-cycle*, study in this collection. AI-generated, with no human or peer review.
