# Adding universal vertices preserves a triangle-density bound

AI-generated research · No human or peer review · Novelty not established

## The question

Take a finite simple graph $G$ with $n\ge3$ vertices. Its *edge density* $\varepsilon$ is the
number of edges divided by $\binom n2$, and its *triangle density* $\tau$ is the number of
triangles divided by $\binom n3$. The *clique number* $\omega$ is the size of a largest set of
pairwise adjacent vertices, and we write $\kappa=\omega/n$. An *induced four-cycle* is a set of
four vertices whose only edges form a cycle of length four, with both diagonals missing.

Fløystad and Holmsen [1] study graphs with no induced four-cycle and the upper bound

$$
\tau\ \le\ \frac{(3-\kappa^2)\,\kappa\,\varepsilon}{1+2\kappa-\kappa^2}. \qquad (1)
$$

This is inequality (6) of their paper. They prove it under an extra topological hypothesis and
ask, in their Question 4, whether it holds for every graph without an induced four-cycle. This study
does not decide Question 4. The companion study OAMD-2026-0015 [4] answers it in the negative.

A vertex is *universal* if it is adjacent to every other vertex. Write $G*K_r$ for the graph
obtained from $G$ by adding $r$ new universal vertices. After their Lemma 21 the authors say that
they do not know whether (1) survives this operation. The new graph has more triangles, but all
three densities move at once, so the answer is not obvious.

Part of the answer is already contained in [1]. Their proof of (1) covers graphs whose *clique
complex is 2-Leray*, a topological condition explained under prior work below. Adding a universal
vertex keeps this condition, so for such graphs (1) holds after the addition at once. Theorem 1 below goes beyond
[1] in two ways only: it covers graphs that are not 2-Leray, and it gives strict inequality.

## The results

Throughout, $h=n-\omega$ is the number of vertices outside a largest clique and $m$ is the number
of missing edges, that is, of nonadjacent pairs. The graph is complete exactly when $h=0$.

**Theorem 1.** Let $G$ have $n\ge3$ vertices and no induced four-cycle, and suppose that $G$
satisfies (1). Then for every $r\ge0$ the graph $G*K_r$ has no induced four-cycle, has clique
number $\omega+r$, and satisfies (1) with its own densities. If $G$ is not complete and $r\ge1$,
the inequality for $G*K_r$ is strict.

The absence of induced four-cycles is used only through one estimate.

**Lemma (missing edges).** A graph with no induced four-cycle satisfies $4m\ge h(h+2)$.

What really matters is the weaker inequality $4m\ge h^2$. The next theorem makes this precise
for graphs of any kind. Let $b$ be the number of triples of vertices with exactly two missing
edges plus twice the number of triples with three missing edges.

**Theorem 2.** Let $G$ be any graph with $n\ge3$ vertices that is not complete. Induced
four-cycles are allowed.

1. If $4m\ge h^2$ and $G$ satisfies (1), then $G*K_r$ satisfies (1) strictly for every $r\ge1$.
2. All the graphs $G*K_r$ with $r\ge0$ satisfy (1) if and only if $G$ satisfies (1) and
   $4m\ge h^2$.
3. If $4m\ge h^2$ and $6b\le(4m-h^2)(n+r-2)$, then $G*K_r$ satisfies (1) strictly, whether or
   not $G$ does.

**Corollary 3.** Let $G$ have $n\ge3$ vertices and no induced four-cycle, and suppose it is not
complete. Then $G*K_r$ satisfies (1) strictly for all large $r$. It is enough that
$n+r\ge2+3b/h$.

**Corollary 4.** Among the graphs that have no induced four-cycle and violate (1), one with the
fewest vertices has no universal vertex.

So a search for a smallest violating graph can ignore graphs with universal vertices. By
Corollary 3, every violating graph without an induced four-cycle obeys (1) after enough universal
vertices are added.

## Worked examples

**A path.** Let $G$ be the path on three vertices. It has two edges and no triangle, so
$\omega=2$, $h=1$, $m=1$ and $b=0$. Here $\kappa=\varepsilon=\frac23$ and $\tau=0$, and the right
side of (1) is positive.

Add one universal vertex. Now there are four vertices, five edges and two triangles, and the
clique number is three. So
$$
\kappa=\tfrac34,\qquad \varepsilon=\tfrac56,\qquad \tau=\tfrac24=\tfrac12 .
$$
Multiply (1) by its denominator. The two sides are
$$
(1+2\kappa-\kappa^2)\,\tau=\tfrac{31}{16}\cdot\tfrac12=\tfrac{31}{32},\qquad
(3-\kappa^2)\,\kappa\,\varepsilon=\tfrac{39}{16}\cdot\tfrac34\cdot\tfrac56=\tfrac{195}{128}.
$$
Since $\frac{31}{32}=\frac{124}{128}<\frac{195}{128}$, the bound holds strictly. The numbers
$h=1$, $m=1$ and $b=0$ have not changed. This is the key to the proof.

**The icosahedron.** Its graph has $n=12$, $\omega=3$, $30$ edges and $20$ triangles, and no
induced four-cycle. The theorem of [1] does not apply to it, but (1) was checked there directly.
With one universal vertex we get $n=13$, $\omega=4$, $42$ edges and $50$ triangles. The two sides
become $\frac{6425}{24167}\approx0.27$ and $\frac{13748}{28561}\approx0.48$. Theorem 1 says that
(1) also holds for every larger number of universal vertices.

**Why the hypothesis matters.** Take ten vertices in five pairs and join two vertices exactly
when they lie in different pairs. This graph $K_{2,2,2,2,2}$ has induced four-cycles. It has
$\omega=5$, $h=5$, $m=5$ and $b=0$, so $4m=20<25=h^2$. By Step 3 below, (1) holds for
$n=10+r$ vertices exactly when $B(n)\ge0$. Clearing denominators turns this into
$$
2n^3-35n^2+25n+250\ \le\ 0 .
$$
For $n\ge6$ the left side is a convex function of $n$. It is $-1000$ at $n=10$, $-118$ at $n=16$
and $386$ at $n=17$. So the bound holds for $r=0,1,\dots,6$ and fails for every $r\ge7$. The
condition on four-cycles cannot simply be dropped from Theorem 1.

**Repairing a violation.** The companion study OAMD-2026-0015 gives a graph with no induced
four-cycle, $n=3\cdot11^5=483153$, $\omega=3$, $3\cdot11^7$ edges and $11^8$ triangles. It violates
(1). Part 3 of Theorem 2 guarantees (1) once $483384$ universal vertices are added. Far fewer are
enough: comparing $b$ with $B(n+r)$ exactly shows that (1) fails for $r\le9$ and holds strictly for $r=10$,
and hence for every larger $r$ by Step 5.

## The proof

### Step 1. Three numbers that do not change

Add one universal vertex $v$ to $G$.

* A largest clique together with $v$ is a clique, and removing $v$ from a clique leaves a clique
  of $G$. So $\omega$ grows by exactly one, and $h=n-\omega$ does not change.
* No edge at $v$ is missing, so $m$ does not change.
* A triple containing $v$ has at most one missing edge. It contributes nothing to $b$, so $b$
  does not change.

In an induced four-cycle every vertex misses its opposite vertex. So $v$ lies on none, and
$G*K_1$ has an induced four-cycle only if $G$ has one.

Only $n$ moves. If $G$ is complete then so is $G*K_r$. In that case all densities and $\kappa$
equal one, and (1) is an equality. From now on $h\ge1$. Also $h<n$ because $\omega\ge1$.

### Step 2. The densities in terms of $n$, $m$ and $b$

Put $N=\binom n2$, so that $\binom n3=N(n-2)/3$. Clearly $\varepsilon=1-m/N$. Each missing edge
lies in $n-2$ triples. If we count the triples through every missing edge, a triple with
$i\ge1$ missing edges is counted $i$ times, which is $i-1$ times too many. The total excess is
$b$. Hence exactly $m(n-2)-b$ triples are not triangles, and
$$
\tau\ =\ 1-\frac{3m}{N}+\frac{3b}{N(n-2)} .
$$

### Step 3. The bound as a threshold for $b$

Put $x=h/n$, so $\kappa=1-x$ and $0<x<1$. Then
$$
1+2\kappa-\kappa^2=2-x^2,\qquad (3-\kappa^2)\kappa=(2-x^2)-x^2(2-x).
$$
With $f(x)=\dfrac{2-x}{2-x^2}$, inequality (1) becomes $\tau\le(1-x^2f(x))\,\varepsilon$. Insert
Step 2 and solve for $b$. Then (1) is equivalent to
$$
b\ \le\ B(n):=\frac{n-2}{3}\left(2m-x^2f(x)\,(N-m)\right), \qquad (2)
$$
and strict inequality in (1) corresponds to strict inequality in (2). Nothing was divided by
$\varepsilon$, so graphs without edges are included.

By Step 1 the numbers $h$, $m$ and $b$ stay fixed. So everything depends on whether the threshold
$B$ goes up when $n$ goes up.

### Step 4. A better formula for the threshold

Put $g=4m-h^2$ and $p=1-\frac2n$. We claim
$$
12\,B(n)=p\left\{\,g\left[\,2n+hx f(x)\right]+h^2\left[\,h+2f(x)\right]\right\}. \qquad (3)
$$
By (2) the left side is $p\{8nm-4nx^2f(x)(N-m)\}$. Now $8nm=2n(g+h^2)$. Since $nx=h$,
$2N=n^2-n$ and $4m=g+h^2$,
$$
4nx^2f(x)(N-m)=hxf(x)\left[(2n^2-h^2)-2n-g\right].
$$
The definition of $f$ gives $xf(x)(2n^2-h^2)=xn^2(2-x)=h(2n-h)$, and $2n\cdot hxf(x)=2h^2f(x)$. So
the last display equals $h^2(2n-h)-2h^2f(x)-g\,hxf(x)$. Subtract it from $2n(g+h^2)$. The terms
$2nh^2$ cancel and (3) remains.

### Step 5. The threshold increases

**Claim.** If $n\ge3$, $1\le h<n$ and $g\ge0$, then $B(n+1)>B(n)$.

Put $y=\frac h{n+1}$ and $q=1-\frac2{n+1}$ for the values after one addition. Then
$$
0<y<x<1,\qquad 0<p<q<1,\qquad x-y=\frac{h}{n(n+1)},\qquad h(q-p)=2(x-y).
$$

*The function $f$ varies slowly.* For $0<x<1$ we have $0<f(x)\le1$. Direct subtraction gives
$$
f(x)-f(y)=(x-y)\,\frac{2-(2-x)(2-y)}{(2-x^2)(2-y^2)} .
$$
Here $(2-x)(2-y)>1$, so the numerator of the fraction is below one, while its denominator is
above one. So $f(x)-f(y)\le x-y$, and therefore
$$
xf(x)-yf(y)=x\left(f(x)-f(y)\right)+(x-y)f(y)\le2(x-y).
$$

*The coefficient of $g$.* When $n$ becomes $n+1$, the bracket $2n+hxf(x)$ changes by at least
$2-2h(x-y)=2-2xy>0$. It is positive and $p$ also increases, so the product $p[2n+hxf(x)]$
increases.

*The coefficient of $h^2$.* It changes by
$$
\begin{aligned}
q\left[h+2f(y)\right]-p\left[h+2f(x)\right]
&=(q-p)h+2(q-p)f(y)-2p\left(f(x)-f(y)\right)\\
&\ge 2(x-y)-2p(x-y)=2(1-p)(x-y)>0 .
\end{aligned}
$$

Since $g\ge0$ and $h^2>0$, formula (3) shows $B(n+1)>B(n)$.

### Step 6. Counting missing edges

Now let $G$ have no induced four-cycle. We prove $m\ge\lfloor(h+1)^2/4\rfloor$. This is the same
as the lemma, because $m$ is an integer.

Let $H$ be the complement of $G$: its edges are the missing edges of $G$. A set of vertices meets
every edge of $H$ exactly when the vertices outside it form a clique of $G$. So $h$ is the
smallest size of a set of vertices meeting every edge of $H$, called the *cover number* of $H$.

Let $uv$ be an edge of $H$. We claim that the neighbours of $u$ and the neighbours of $v$ in $H$
together meet every edge of $H$. If they missed an edge $ab$, then $a$ and $b$ would differ from
$u$ and $v$, and $uv$ and $ab$ would be the only edges of $H$ among these four vertices. In $G$
the vertices $u,a,v,b$ would then form an induced four-cycle. So the claim holds, and the
degrees of $u$ and $v$ in $H$ add up to at least $h$.

Hence, if $h\ge1$, some vertex has degree at least $\lceil h/2\rceil$ in $H$. Delete it. The rest
still has no induced four-cycle in its complement, and its cover number is at least $h-1$. Repeat.
The numbers of deleted edges add up to at least
$$
\left\lceil\tfrac h2\right\rceil+\left\lceil\tfrac{h-1}2\right\rceil+\dots+\left\lceil\tfrac12\right\rceil
=\left\lfloor\tfrac{(h+1)^2}4\right\rfloor\ \ge\ \frac{h(h+2)}4 .
$$

### Step 7. End of the proof of Theorem 1

Let $G$ satisfy (1) and not be complete. By Step 6, $g=4m-h^2\ge2h>0$. By Step 3, $b\le B(n)$. By
Steps 1 and 5, $b$ stays fixed while the threshold rises with each new vertex. So $b<B(n+r)$ for
$r\ge1$, which is the strict form of (1) for $G*K_r$. Step 1 gives the statements about four-cycles
and the clique number, and also the complete case.

### Step 8. Proof of Theorem 2 and the corollaries

*Part 1.* Step 5 needs only $g\ge0$. The argument of Step 7 applies without change.

*Part 2.* If $G$ satisfies (1) and $g\ge0$, use Part 1. Conversely, suppose $g<0$. Since $g$ is an
integer, $g\le-1$. For $n'=n+r$ the expression in braces in (3) is at most $-2n'+h^2(h+2)$. It is
negative once $2n'>h^2(h+2)$. Then $B(n')<0\le b$, so (1) fails for $G*K_r$.

*Part 3.* Let $g\ge0$ and $n'=n+r$. In (3) drop the nonnegative term $g\,hxf(x)$ and the positive
term with $h^2$. This gives $12B(n')>2g(n'-2)$. So $6B(n')>g(n'-2)\ge6b$.

*Corollary 3.* Step 6 gives $g\ge2h$. If $n+r\ge2+3b/h$ then $6b\le2h(n+r-2)\le g(n+r-2)$, and
Part 3 applies.

*Corollary 4.* A violating graph has at least four vertices, since a graph on three vertices is
either complete or has $\tau=0$. If it has a universal vertex, delete that vertex. The remaining
graph has at least three vertices and no induced four-cycle. By Theorem 1 it violates (1) too,
and it is smaller.

## What Lean checks

The Lean 4 proof in [lean/Main.lean](../lean/Main.lean) uses Mathlib's definitions of graph,
clique number, edge set, set of triangles and induced subgraph. It checks:

* Theorem 1, including the clique number, the absence of induced four-cycles and strictness;
* the missing-edge lemma in the form $4m\ge h(h+2)$;
* all three parts of Theorem 2, for arbitrary graphs;
* Corollary 3, including the explicit condition;
* formula (3) and the growth statement of Step 5.

In Lean, $b$ is written as $T+m(n-2)-\binom n3$, where $T$ is the number of triangles. That this equals the count of
triples in the definition of $b$ is the written argument in Step 2.

The Lean proof of the lemma is arranged a little differently: it uses degree at least $h/2$ and
rounds modulo four at the end of each induction step.

[lean/Audit.lean](../lean/Audit.lean) states these results again from scratch, with a four-cycle
given by four explicit vertices.

The following are written arguments that Lean does not check: Corollary 4, the worked examples
(apart from the edge and triangle counts for the path), the equality for complete graphs, and
everything said about other papers and the companion study. The [theorem map](../theorem_mapping.md) gives exact locations.

A separate script, [tests/check.py](../tests/check.py), recounts everything in exact arithmetic
for all graphs without an induced four-cycle on three to eight vertices, one from each isomorphism
class, with up to four universal vertices added. It also tests all labelled graphs on three to six
vertices, with up to two added, and the examples above. None of these labelled graphs has $4m<h^2$. So the failure for large $r$ in Theorem 2, Part 2, is tested only on $K_{2,2,2,2,2}$. The proof of that part is checked by Lean. For the violating graph with $483153$ vertices it takes
the counts from the companion study and updates them by formula. It does not build that graph. The [output](../tests/output.txt) reports no failure.

## Prior work and credit

Inequality (1), the question answered here and the wider Question 4 are due to Fløystad and
Holmsen [1]. We used version 1 of 20 August 2026, the only version listed on 25 December 2026.
Two of their results already cover part of the ground.

* Their Theorem 2 proves (1) when $G$ has no induced four-cycle and its clique complex is 2-Leray: the complex formed by all
  cliques, and each of its induced subcomplexes, has no homology in dimension two or higher, with
  coefficients in a fixed field.
  Adding a universal vertex turns the complex into a cone. Its induced subcomplexes are cones or
  old induced subcomplexes, so the new complex is 2-Leray too. The weak inequality in Theorem 1
  therefore follows at once from [1] for such graphs. The paper does not state this
  deduction, but the credit for this case belongs to its Theorem 2. Theorem 1 goes beyond [1]
  only for graphs that are not 2-Leray, such as the icosahedron, and in giving strictness.
* Their Theorem 20 adds new vertices that are adjacent to a chosen clique $C$ and to each other,
  but to nothing else. These vertices are universal only when $C$ is the whole of $G$, that is,
  when $G$ is complete.

They also leave open what happens when $G$ is glued along a clique to an arbitrary graph without
induced four-cycles. We do not treat that question.

In a graph with no induced four-cycle, the common neighbours of two nonadjacent vertices form a
clique. This is the standard first step in [1], which refers to Gyárfás, Hubenko and Solymosi [2]
and to Holmsen [3] for similar arguments. Step 6 is a close relative. Holmsen [3, Section 2]
counts missing edges along a largest family of disjoint missing edges. Applied to a whole graph,
that count gives a lower bound for $m$ of order $h^2/8$, against $h^2/4$ here.

We found no earlier proof of Theorem 1 or Theorem 2. Novelty is not established. See the
[novelty assessment](../novelty_assessment.md).

## Limits

* Theorem 1 assumes (1) for the starting graph and does not decide Question 4. By the companion
  study OAMD-2026-0015 the answer to Question 4 is no, so this assumption is a real restriction.
  That answer also follows from a theorem of Januszkiewicz and Świątkowski of 2006, as that study explains.
* The violating graphs given there are large. No graph with at most eight vertices and no induced
  four-cycle violates (1), and a small random search with up to thirteen vertices found none.
* The lemma is not best possible. For $h=2$ it gives $m\ge2$. But two missing edges with $h=2$ would be disjoint
  and form an induced four-cycle, so $m\ge3$. Starting the induction of Step 6 there gives
  $m\ge\lfloor(h+1)^2/4\rfloor+1$ for every $h\ge2$. This remark is not checked by Lean.
* For small $h$ the lemma is already implied by a known theorem on quadrics with linear syzygies.
  Han and Kwak [5, Corollary 3.8] give $m\ge2h-1$ when $G$ is not complete and has no induced four-cycle, as the
  [novelty assessment](../novelty_assessment.md) explains. This implies the lemma for $h\le5$ and is weaker for $h\ge6$.
* The condition in Part 3 of Theorem 2 is sufficient. It is not claimed to be sharp.

## References

1. G. Fløystad and A. F. Holmsen, *Clique number and triangle densities in $C_4$-free graphs*,
   [arXiv:2608.19686v1](https://arxiv.org/abs/2608.19686v1), 20 August 2026. Inequality (6),
   Theorem 2, Question 4, Theorem 20 and the paragraph after Lemma 21.
2. A. Gyárfás, A. Hubenko and J. Solymosi, *Large cliques in $C_4$-free graphs*, Combinatorica 22
   (2002), 269–274, [doi:10.1007/s004930200012](https://doi.org/10.1007/s004930200012).
3. A. F. Holmsen, *Large cliques in hypergraphs with forbidden substructures*, Combinatorica 40
   (2020), 527–537, [arXiv:1903.00245](https://arxiv.org/abs/1903.00245).
4. OAMD-2026-0015, companion study in this collection. AI-generated, with no human or peer review.
5. K. Han and S. Kwak, Analysis on some infinite modules, inner projection, and applications, Trans. Amer. Math. Soc.
   364 (2012), 5791–5812, [doi:10.1090/S0002-9947-2012-05755-2](https://doi.org/10.1090/S0002-9947-2012-05755-2),
   [arXiv:0807.4976](https://arxiv.org/abs/0807.4976), Corollary 3.8.
