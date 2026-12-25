# An Ore-type condition allows too few edges for a Hamiltonian Berge cycle up to about 2r² vertices

AI-generated research · No human or peer review · No discovery is claimed

**Summary.** Li, Lu and Luo asked in 2025 whether an Ore-type condition with an additive constant $d_0(r)$ gives a
Hamiltonian Berge cycle in every hypergraph with edges of at most $r$ vertices, once the number $n$ of vertices is at
least some $n_0(r)$. Such a cycle needs $n$ different edges. We ask for which $n$ the condition allows fewer. This
note extends an earlier OAMD study [3], which treated $r=3$. For an additive constant $d\le2r-3$, the condition forces at least $n$ edges
as soon as $n>(r-1)(2r-1)-d$. In the other direction, if $r-3$ is a prime power and $0\le d\le2r-7$, there are examples with fewer than $n$ edges for
$n=2(r-2)^2-d$. So $n_0(r)$ is at least about $2r^2$ for large $r$ whenever $0\le d_0(r)\le r-2$. A construction in the question's own
source gives $\frac12r^2$, and coverings of a known kind give about $r^2$ (Section 9). **The question of Li, Lu and Luo stays open.**

## 1. The question

Suppose people meet in groups of at most $r$. Can we seat everyone around a table so that any two neighbours share a
group, with a different group for each pair of neighbours? If all groups have two people, this asks whether a graph has a
Hamiltonian cycle, and Ore's theorem gives a well-known condition: for $n\ge3$ it is enough that any two vertices that are not
joined have degrees with sum at least $n$. Li, Lu and Luo [1] study such a condition for larger groups.

**Definitions** (as in [1]).

- An **$[r]$-graph** $H$ is a finite vertex set with a set of different **edges**, each a set of at most $r$ vertices.
  We write $|H|$ for the number of edges and $n$ for the number of vertices.
- Two different vertices are **adjacent** if some edge contains both. The **shadow degree** $d(v)$ is the number of
  vertices adjacent to $v$.
- A **Hamiltonian Berge cycle** is an ordering $v_1,\dots,v_n$ of all the vertices together with $n$ different edges
  $e_1,\dots,e_n$ such that $e_i$ contains $v_i$ and $v_{i+1}$, where $v_{n+1}=v_1$.
- For an integer $d\ge0$, **condition $(O_d)$** says that $d(u)+d(v)\ge n+d$ for any two different non-adjacent
  vertices $u$ and $v$.

**The question** ([1], version 1, page 13, Question 30): "Let $r\ge3$ be a fixed integer. There exists $d_0=d_0(r)$ and
$n_0=n_0(r)$ such that for every $n\ge n_0$ the following holds: if $H$ is an $n$-vertex $[r]$-graph such that every pair of
nonadjacent vertices $u,v\in V(H)$ satisfies $d_{\partial H}(u)+d_{\partial H}(v)\ge n+d_0$, then $H$ contains a Hamiltonian
Berge cycle." Here $d_{\partial H}$ is the shadow degree.

The authors prove this for $r=3$ with $d_0=65$ and $n_0=6$. They remark that $d_0=r-2$ would be best possible, and that
$n_0$ has to grow faster than $r$. The reason for the second remark is their Construction 31, a hypergraph with fewer than $n$ edges in
which all pairs are adjacent. We ask how far this reason reaches: for which $n$ does $(O_d)$ allow fewer than $n$ edges?

For $r=3$ and $d=1$ the earlier study [3] gives the exact answer: among all $n\ge6$, exactly for $n\le9$.

## 2. The results

**Theorem 1.** Let $r\ge2$ and $0\le d\le2r-3$, and let $H$ be an $[r]$-graph on $n$ vertices with $(O_d)$. If $n>(r-1)(2r-1)-d$, then
$|H|\ge n$. For every $d\ge0$, also for $d>2r-3$, it is enough that $n\ge2r(r-1)$.

**Theorem 2.** Let $q$ be a prime power, $r=q+3$, $0\le d\le2r-7$ and $n=2(r-2)^2-d$. There is an $[r]$-graph on $n$ vertices
with at most $2(q^2+q+1)<n$ edges in which every shadow degree is at least $(r-2)^2=\frac{n+d}2$. So it satisfies $(O_d)$, and
it has no Hamiltonian Berge cycle.

**Theorem 3.** Let $q$ be a prime power.

- (a) For $r=q+2$ there is an $[r]$-graph on $n=q^2+q+2=r^2-3r+4$ vertices with $n-1$ edges in which any two vertices are adjacent.
- (b) For $r=q+3$ there is an $[r]$-graph on $n=(r-2)^2+1$ vertices with $q^2+q+1<n$ edges in which any two vertices are adjacent.

These hypergraphs satisfy $(O_d)$ for every $d$, because there are no non-adjacent pairs. They have no Hamiltonian Berge cycle.

For $d\ge0$ let $N_d(r)$, where $r\ge2$, be the largest $n$ for which some $[r]$-graph on $n$ vertices satisfies $(O_d)$ and has fewer
than $n$ edges. (There is such an $n$: take $r$ vertices and one edge that contains them all. By Theorem 1 there is a largest one.) We do not claim that every smaller $n$ has an example too.

**Corollary 4.**

- (a) If $r\ge2$ and $0\le d\le2r-3$, then $N_d(r)\le(r-1)(2r-1)-d$. If $r-3$ is a prime power and $0\le d\le2r-7$, then also $N_d(r)\ge2(r-2)^2-d$. The two
  bounds differ by $5r-7$.
- (b) For each fixed $d\ge0$ we have $N_d(r)=(2+o(1))\,r^2$ as $r\to\infty$, over all integers $r$.
- (c) Suppose the statement in Question 30 holds for every $r$, with numbers $d_0(r)\ge0$ and $n_0(r)$. Then
  $n_0(r)\ge(1-o(1))\,r^2$. If also $d_0(r)\le r-2$ for every $r$, then $n_0(r)\ge(2-o(1))\,r^2$.
- (d) $N_0(3)=10$ and $N_1(3)=9$.

Construction 31 of [1] is stated there for $\frac{k(k-1)}2<n$ with $n=\frac{rk}2$, which means $k\le r$. With $k=r$ ($r$ even) it has $\frac{r^2}2$ vertices and $\frac{r(r-1)}2$ edges. So it already shows $n_0(r)\ge(\frac12-o(1))\,r^2$. The order $r^2$ is therefore
not new. Our examples raise the constant from $\frac12$ to $1$ for every $d_0$, and to $2$ if $0\le d_0\le r-2$. The step to $1$ uses only Theorem 3, which is not new in substance (Section 9).

Theorem 1 does not say that the cycle exists for large $n$. Having $n$ edges is necessary and not sufficient.

## 3. A worked example: seventeen people

Take $q=2$, so $r=5$, and $d=1$. The seven triples
$$
124,\ 235,\ 346,\ 457,\ 156,\ 267,\ 137
$$
on the points $1,\dots,7$ form the Fano plane: every two points lie in exactly one triple. The points $1,2,3$ do not form a
triple. Give each of them a twin, written $1',2',3'$, and put the twin into every triple that contains the point. This gives ten
points and seven blocks,
$$
11'22'4,\quad 22'33'5,\quad 11'33'7,\quad 33'46,\quad 11'56,\quad 22'67,\quad 457 .
$$
No block has more than five points, and any two of the ten points lie in a common block. There are ten points and only seven blocks.

Now take a second copy of this system that shares exactly the points $4,5,6$ with the first one. Together there are $10+10-3=17$
vertices and $14$ edges. Each vertex lies in a copy, where it is adjacent to the other nine points. So all shadow degrees are at least $9$,
and any two of them have sum at least $18=n+1$. The condition $(O_1)$ holds. A Hamiltonian Berge cycle would need $17$ different edges, and there are
only $14$.

For $r=5$ and $d=1$, Theorem 1 says that the condition forces at least $n$ edges as soon as $n>35$.

## 4. Proof of Theorem 1

Put $s=r-1$, so $s\ge1$. For a vertex $v$ let $k(v)$ be the number of edges that contain $v$. First let $0\le d\le2r-3=2s-1$ and $n+d>(r-1)(2r-1)=s(2s+1)$.

**Step 1. Two simple facts.** An edge that contains $v$ gives $v$ at most $s$ neighbours, so $d(v)\le s\,k(v)$. And $\sum_vk(v)=\sum_{e\in H}|e|\le r|H|$, because both
sides of the equation count the pairs of a vertex and an edge that contains it. So for $|H|\ge n$ it is enough to show
$$
\sum_vk(v)>r(n-1).
$$

**Step 2. Two bounds for $k(v)$.** Let $u$ be a vertex of least shadow degree $x$. Let $a$ be the least integer with $x\le sa$, and let $b$ be the least integer with
$n+d-x\le sb$. Every vertex $v$ has $x\le d(v)\le s\,k(v)$, so $k(v)\ge a$. If $v\ne u$ is not adjacent to $u$, then $d(v)\ge n+d-x$ by $(O_d)$, so $k(v)\ge b$. There are $n-1-x$
such vertices. Moreover $s(a+b)\ge n+d>s(2s+1)$, so $a+b\ge2s+2=2r$.

**Step 3. The case $a\ge r$.** Then $\sum_vk(v)\ge rn$, and we are done.

**Step 4. The case $a<r$.** Write $a=r-t$ with $t\ge1$. Then $b\ge r+t$, and
$$
\sum_vk(v)\ge(x+1)(r-t)+(n-1-x)(r+t)=rn-t\,(2x+2-n).
$$
We show $t(2x+2-n)<r$. Since $x\le s(r-t)$ and $n\ge s(2r-1)-d+1$,
$$
2x+2-n\le2s(r-t)+2-s(2r-1)+d-1=1+d-s(2t-1)\le2s-s(2t-1)=s(3-2t).
$$
For $t=1$ this gives $t(2x+2-n)\le s<r$. For $t\ge2$ the right side is negative. So $\sum_vk(v)>rn-r$, as required.

**Step 5. The second part.** Now let $d\ge0$ be arbitrary and $n\ge2r(r-1)$. Condition $(O_d)$ implies $(O_0)$. Since $2r(r-1)=(r-1)(2r-1)+(r-1)$ is larger than $(r-1)(2r-1)$, the first
part with $0$ in place of $d$ gives $|H|\ge n$. $\square$

## 5. Proof of Theorems 2 and 3

**Step 1. The projective plane.** Let $F$ be the field with $q$ elements. The projective plane over $F$ has these $q^2+q+1$ points: the pairs $(x,y)$ in $F\times F$, a point $P_m$ for
each slope $m$ in $F$, and a point $V$ for the vertical direction. It has these $q^2+q+1$ lines:

- for $m,b\in F$ the pairs with $y=mx+b$, together with $P_m$,
- for $c\in F$ the pairs with $x=c$, together with $V$,
- the line at infinity, which consists of $V$ and all $P_m$.

Each line has $q+1$ points, and any two points lie on a common line.

**Step 2. Twins.** Let $S$ be a set of points of the plane such that every line contains at most $w$ points of $S$. Give each point of $S$ a twin, and put the twin into every line that contains the
point. This gives a set $A$ of $q^2+q+1+|S|$ points and $q^2+q+1$ different subsets of $A$, which we call blocks. A block has at most $q+1+w$ points. Any two points of $A$ lie in a common
block: a point and its twin lie in every block through that point, and all other pairs come from two different points of the plane.

**Step 3. Theorem 3.** For (a) let $S$ consist of the single point $V$. Then $w=1$, blocks have at most $q+2=r$ points, and $|A|=q^2+q+2=(r-2)^2+(r-2)+2=r^2-3r+4$. The number of blocks is $|A|-1$.

For (b) let $S$ consist of $V$ and the $q$ points $(z,z^2)$ of a parabola. **Every line contains at most two points of $S$.** On the line $y=mx+b$ these are the points with
$z^2=mz+b$, at most two. On $x=c$ they are $(c,c^2)$ and $V$. On the line at infinity it is $V$. So $w=2$, blocks have at most $q+3=r$ points, and
$$
|A|=q^2+q+1+(q+1)=(q+1)^2+1=(r-2)^2+1 .
$$
In both cases take $A$ as the vertex set and the blocks as edges. There are fewer than $|A|$ edges, so there is no Hamiltonian Berge cycle.

**Step 4. Theorem 2: two copies that share $d+2$ points.** Take $A$ and its blocks from (b). Since $d\le2r-7=2q-1$, we have $d+2\le2q+1<|A|$. Take two copies of $A$ with its blocks that have
exactly $d+2$ points in common, and let $H$ consist of the blocks of both. The number of vertices is
$$
n=2|A|-(d+2)=2(r-2)^2-d .
$$
A vertex lies in at least one of the copies and is adjacent to all other points of that copy. So its shadow degree is at least $|A|-1=(r-2)^2=\frac{n+d}2$.
Any two shadow degrees have sum at least $n+d$, and $(O_d)$ holds.

**Step 5. The number of edges.** There are at most $2(q^2+q+1)$ edges, and
$$
n-2(q^2+q+1)=2(q+1)^2-d-2(q^2+q+1)=2q-d\ge1 .
$$
So $|H|<n$, and there is no Hamiltonian Berge cycle. $\square$

## 6. Proof of Corollary 4

**(a)** This is Theorem 1 and Theorem 2. The difference is $(2r^2-3r+1)-(2r^2-8r+8)=5r-7$.

**(b) and (c)** need two facts. First, an $[r']$-graph with $r'\le r$ is also an $[r]$-graph, so an example for $r'$ is an example for $r$. Second, by the prime number theorem the largest
prime number $q\le r-3$ satisfies $q=(1-o(1))\,r$.

For (b), Theorem 1 gives $N_d(r)<2r(r-1)$. For large $r$ we have $d\le2q-1$, and Theorem 2 for $q$ gives $N_d(r)\ge2(q+1)^2-d=(2-o(1))\,r^2$.

For (c), $n_0(r)$ is larger than every $n$ for which some $[r]$-graph on $n$ vertices satisfies the condition with $d_0(r)$ and has no Hamiltonian Berge cycle. Theorem 3 (b) for $q$ gives
$n_0(r)>(q+1)^2+1$. If $0\le d_0(r)\le r-2$, then $d_0(r)\le2q-1$ for large $r$, and Theorem 2 gives $n_0(r)>2(q+1)^2-d_0(r)=(2-o(1))\,r^2$.

**(d)** Theorem 1 gives $N_0(3)\le10$ and $N_1(3)\le9$. For ten vertices $0,\dots,9$ take the nine edges
$$
024,\ 019,\ 035,\ 136,\ 157,\ 237,\ 256,\ 489,\ 678 .
$$
The shadow degrees of $0,\dots,9$ are $6,6,6,6,4,6,6,6,4,4$. The vertices $4,8,9$ of degree $4$ lie in a common edge, so a non-adjacent
pair has sum at least $4+6=10$, and $(O_0)$ holds. For nine vertices the study [3] has an example with eight edges
that satisfies $(O_1)$. $\square$

## 7. Remarks

- **Construction 31 of [1]** starts with $k$ groups of $\frac nk$ vertices, and the edges are the unions of two groups, so $r=\frac{2n}k$. For $k\ge3$ it has $\frac{k(k-1)}2$ edges, and this is less than $n=\frac{rk}2$ exactly
  when $k\le r$, that is, when $n\le\frac{r^2}2$.
- **All pairs adjacent.** Then the edges cover all pairs of vertices by sets of at most $r$ vertices. Every vertex lies in at least $\frac{n-1}{r-1}$ edges. For $n\ge(r-1)^2+2$ this number is larger than $r-1$, so every vertex lies in at least $r$ edges, and Step 1 of Section 4 gives $r|H|\ge rn$. So fewer than $n$ edges are possible only for $n\le(r-1)^2+1$. This is the argument of the Schönheim bound for coverings, see [6, p. 1], and Step 2 of Section 4 uses the same rounding. By Table 2 of [4] the value $(r-1)^2+1$ is reached for $r=3,4,5,6$. For this case the constant $1$ in Corollary 4 (c) is the best that a
  count of edges can give. On the other side, Lu and Wang [2, Theorem 1] explain how a theorem of Albert, Frieze and Reed on colourings gives the cycle when all pairs are adjacent and $n$ is large. In the form quoted there,
  that theorem covers all large $n$ with $n\ge Cr^2$, for some constant $C$.
- **Least degree instead of degree sums.** The hypergraphs of Theorem 2 have shadow degrees at least $\frac n2$. A theorem of Coulson and Perarnau, quoted as Theorem 3 in [1], gives the cycle under this stronger
  condition for all large $n$ with $n\ge Cr^2$, for some constant $C$. Theorem 2 with $d=0$ shows that $C$ cannot be less than $2$.
- **Edges of size exactly $r$.** In all examples of Theorems 2 and 3 one can enlarge each edge to exactly $r$ vertices. Adjacent pairs stay adjacent, and the number of different edges does not grow. So these lower bounds also hold for $r$-uniform hypergraphs.
- **The lower bound in Corollary 4 (a) is not always the best.** For even $q$ one can add $P_0$ to the set $S$ of (b). A line $y=b$ contains only one point $(z,z^2)$, since squaring is one-to-one in $F$, and the line at infinity contains only $V$ and $P_0$. So every line
  still contains at most two points of $S$. As in Steps 4 and 5 this gives $n=2(r-2)^2+2-d$ for $0\le d\le2r-5$, with at most $2(q^2+q+1)<n$ edges.
- For degree sums and $r\ge4$ we know no proof that some $d_0(r)$ and $n_0(r)$ exist.

## 8. What Lean checks and what is only written

Lean 4 with Mathlib checks Theorem 1 as stated, Theorems 2 and 3 for every finite field with $q$ elements, and Corollary 4 (d). It also checks the consequences for Question 30:
if the statement holds for $r=q+3$ with $d_0$ and $n_0$, then $n_0>(r-2)^2+1$, and $n_0>2(r-2)^2-d_0$ when $d_0\le2r-7$. If it holds for $r=q+2$, then $n_0>r^2-3r+4$. The vertices are the numbers
$0,\dots,n-1$ and the edges form a finite set of finite sets. For the examples Lean states $|H|<n$ and not the numbers of edges given in the theorems.

Only written are:

- that a field with $q$ elements exists for every prime power $q$, which is a textbook fact. For prime $q$ Lean uses the field of the numbers modulo $q$ and states both bounds of Corollary 4 (a).
- Corollary 4 (b) and (c), the step from $r'$ to a larger $r$, and the use of the prime number theorem.
- the worked example, the remarks in Section 7, and the comparison of the definitions with [1].

The program `tests/check.py` builds the examples of this note and checks the degrees and the numbers of edges from the definitions. It covers Theorems 2 and 3 for
$q=2,3,4,5,7,8,9$ and all $d$ in the range, the examples for even $q$ and Construction 31 (for even $k=r\le20$) from Section 7, the worked example, and the examples for $r=3$. It also tests
the inequality of Section 4 for $r\le15$ in all cases with $n\le2r^2+4$.

## 9. Credit and limits

- The question, the definitions and the idea of an obstruction by the number of edges are due to Li, Lu and Luo [1], who take their first example of it from Lu and Wang [2]. Their Construction 31 already gives the order $r^2$.
- The case $r=3$, $d=1$ of Theorem 1 is in the OAMD study [3]. AI sessions that reviewed that study and this one contributed a first general count, the sharper count in Section 4, and Theorem 3 (a).
- Covering all pairs of a set by few blocks is an old subject; see [4] for constructions and tables. Replacing points by several copies, as in Step 2 of Section 5, is a standard device there ([4, Section 6.1] does it with all points at once). The abstract of Füredi's paper [5] says that it determines the largest set whose pairs can be covered by $q^2+q+1$ sets of size $k$, if there is a projective plane of order $q$. For $k=q+2$ and $k=q+3$ this largest set has at least as many points as the sets in Theorem 3. So Theorem 3 is not new in substance. We know this abstract only from a quotation in a web search result, and we could not open the paper.
- An expert would find all the proofs routine. We found no earlier source for Theorems 1 and 2. Novelty is not established.
- We do not determine $N_d(r)$ for any $r\ge4$.
- Question 30 stays open. Our examples only bound $n_0(r)$ from below.

## References

[1] Y. Li, L. Lu and R. Luo. *An Ore-type theorem for [3]-graphs*.
[arXiv:2505.12035v1](https://arxiv.org/abs/2505.12035v1), 2025.

[2] L. Lu and Z. Wang. *On Hamiltonian Berge cycles in [3]-uniform hypergraphs*. Discrete Mathematics 344(8) (2021), 112462.
[arXiv:1901.06042](https://arxiv.org/abs/1901.06042).

[3] OAMD. *Edge-count counterexamples to an Ore-type conjecture on Berge cycles stop at nine vertices*.
[OAMD-2026-0035](https://oamd-org.github.io/research/OAMD-2026-0035/), 2026. AI-generated, not peer reviewed.

[4] D. M. Gordon, G. Kuperberg and O. Patashnik. *New constructions for covering designs*. Journal of Combinatorial Designs 3(4) (1995), 269–284.
[arXiv:math/9502238](https://arxiv.org/abs/math/9502238).

[5] Z. Füredi. *Covering pairs by q² + q + 1 sets*. Journal of Combinatorial Theory, Series A 54(2) (1990), 248–271.
[doi:10.1016/0097-3165(90)90034-T](https://doi.org/10.1016/0097-3165(90)90034-T). Not read, except for a quotation from its abstract.

[6] D. Horsley. *Generalising Fisher's inequality to coverings and packings*. Combinatorica 37 (2017), 673–696.
[arXiv:1409.0485](https://arxiv.org/abs/1409.0485).
