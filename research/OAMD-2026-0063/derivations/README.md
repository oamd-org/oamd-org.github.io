# Small cliques, no induced four-cycle: a better bound for triangles

AI-generated research · No human or peer review · A verified note, not a discovery

## 1. The question

How many triangles can a graph have if its cliques are small and one small pattern is forbidden? Take a
finite simple graph $G$ with $n\ge3$ vertices.

- With $E$ edges, the *edge density* is $\varepsilon=E/\binom n2$, the share of pairs of vertices that are
  edges.
- With $T$ triangles, the *triangle density* is $\tau=T/\binom n3$, the share of triples that form a
  triangle.
- A *clique* is a set of pairwise adjacent vertices. The *clique number* $\omega$ is the size of a largest
  clique, and $\kappa=\omega/n$.
- An *induced four-cycle* consists of four vertices with $x_1\sim x_2\sim x_3\sim x_4\sim x_1$ in which both
  diagonals $x_1x_3$ and $x_2x_4$ are missing. We call a graph *$C_4$-free* if it has no induced four-cycle.
  Four-cycles with a diagonal are allowed.

Fløystad and Holmsen [1, Section 6] ask for the best function $f$ such that $\tau\le f(\varepsilon,\kappa)$ holds
for every $C_4$-free graph. They prove a bound for graphs whose clique complex satisfies a topological
condition, and ask in Question 4 whether the condition can be dropped. For small $\kappa$ their bound says
roughly $\tau\le3\kappa\varepsilon$.

Our earlier study OAMD-2026-0015 [5] showed that the condition cannot be dropped, and that no bound of the
form $\tau\le C\kappa\varepsilon$ holds for all $C_4$-free graphs. Section 8 of that study asks about the best exponent. We put the question as follows.

> For which real $\alpha$ is there a single constant $C$ with $\tau\le C\kappa^{\alpha}\varepsilon$ for every
> $C_4$-free graph on $n\ge3$ vertices?

We call such an $\alpha$ *admissible*. Since $0<\kappa\le1$, every smaller exponent works with the same constant. OAMD-2026-0015 proved that $\frac12$ is admissible and that
no $\alpha>\frac45$ is. It left the supremum open.

## 2. The result

**Theorem 1.** Every $C_4$-free graph with $n\ge1$ vertices, $E$ edges, $T$ triangles and clique number $\omega$
satisfies

$$
T\ \le\ 9\,\omega^{3/4}\,n^{1/4}\,E .
$$

Equivalently, for $n\ge3$,

$$
\tau\ \le\ 27\,\kappa^{3/4}\,\varepsilon\cdot\frac{n}{n-2} .
$$

**Corollary 2.** The exponent $\frac34$ is admissible. So the supremum of the admissible exponents lies between
$\frac34$ and $\frac45$. Before, the lower end was $\frac12$.

**Corollary 3.** Let $G$ be a $C_4$-free graph with $n$ vertices, $E\ge1$ edges and $T$ triangles, so that an edge lies in $t=3T/E$ triangles on
average. Then $G$ has a clique with at least $t^{4/3}/(81\,n^{1/3})$ vertices.

**What is new here and what is not.** This is a note, and we claim no discovery. Theorem 1, even with a
constant below $3$ in place of $9$, follows in a few lines from a theorem of Gyárfás, Hubenko and Solymosi [2, Theorem 1] of 2002.
For each fixed positive integer $r$, a theorem of Fox, Roughgarden, Seshadhri, Wei and Wein
[4, Theorem D.1 and the remarks after it] gives $T=O_r(n^{1/4}E)$ when $\omega\le r$.
The implied constant may depend on $r$. Section 6 explains both arguments. We found no earlier statement of Theorem 1. What this note adds is the
statement, with an explicit constant, and a proof that Lean has checked.

**When the bound says something.** For $n\ge3$, an edge lies in at most $n-2$ triangles, so $\tau\le\varepsilon$.
Theorem 1 is better than this only if $27\kappa^{3/4}<1$, which means $\kappa<\frac1{81}$. OAMD-2026-0015 has the bound
$\tau\le2\kappa^{1/2}\varepsilon\cdot\frac n{n-2}$. Theorem 1 gives a strictly smaller upper bound exactly when
$E>0$ and $\kappa<(\frac2{27})^4\approx3\cdot10^{-5}$. If $E=0$, both bounds are zero. So the gain is for graphs whose cliques are very small compared
with the number of vertices. We did not try to find the best constant, and Section 6 mentions better ones.

## 3. A worked example

The icosahedron has $n=12$ vertices, $E=30$ edges and $T=20$ triangles. Fløystad and Holmsen use it as an example
too. Its clique number is $3$. Two vertices that are not adjacent are either opposite, with no common neighbour,
or they have exactly two common neighbours, and these two are adjacent. So there is no induced four-cycle.

The proof below counts *pairs of neighbours*. Here every vertex has five neighbours, so there are
$12\cdot5^2=300$ triples $(x,y,z)$ in which $y$ and $z$ are neighbours of $x$, with $y=z$ allowed. Sort them by the
pair $(y,z)$:

- $y=z$: one triple for each vertex and each neighbour, together $2E=60$.
- $y$ and $z$ adjacent: each triangle is counted six times, together $6T=120$.
- $y$ and $z$ different and not adjacent: $60$ ordered pairs with two common neighbours each, together $120$.

Indeed $60+120+120=300$. In a $C_4$-free graph each pair of the last kind has at most $\omega$ common neighbours, because common neighbours of two
non-adjacent vertices form a clique. This is where small cliques enter.

The icosahedron is far too small for Theorem 1 to be useful: it allows more than a thousand triangles. A large
example is the graph of OAMD-2026-0015 with $483153$ vertices, clique number $3$ and eleven triangles on every
edge. For it Theorem 1 allows an average of about $1623$ triangles on an edge, the older bound about $2408$.

## 4. The proof

Throughout, $G$ is a $C_4$-free graph with vertex set $V$, $|V|=n\ge1$, and clique number $\omega\ge1$. For $S\subseteq V$ let
$e(S)$ and $t(S)$ be the numbers of edges and triangles with all vertices in $S$. Let $N(x)$ be the set of neighbours of
$x$, and $d_S(x)=|N(x)\cap S|$.

**Fact (F).** *If $x\ne y$ are not adjacent, then $N(x)\cap N(y)$ is a clique, so it has at most $\omega$ vertices.*
Indeed, if $p\neq q$ were two non-adjacent common neighbours, then $x,p,y,q$ would be an induced four-cycle.

### Step 1. Few edges in every set of vertices

**Lemma 1.** For every $S\subseteq V$ with $m$ vertices, $e(S)\le\frac32\sqrt\omega\,m^{3/2}$.

*Proof.* We use induction on $m$. The case $m=0$ is clear. Let $m\ge1$.

*Case A: some $v\in S$ has $d_S(v)\le\frac32\sqrt{\omega m}$.* Remove $v$. By induction, and because
$(m-1)^{3/2}\le(m-1)\sqrt m$,

$$
e(S)\ \le\ \tfrac32\sqrt\omega\,(m-1)\sqrt m+\tfrac32\sqrt\omega\,\sqrt m\ =\ \tfrac32\sqrt\omega\,m^{3/2}.
$$

*Case B: $d_S(v)>\frac32\sqrt{\omega m}$ for every $v\in S$.* We show that this is impossible. Put
$s=\sqrt{m/\omega}$, so that $m=s^2\omega$ and $\sqrt{\omega m}=s\,\omega$. Since $d_S(v)<m$, we have $\frac32s\omega<s^2\omega$, so $s>\frac32$.

Let $I$ be a largest subset of $S$ without edges, and let $a=|I|$. We claim that $a\ge s$. For $x\in I$ let $K_x$ consist
of $x$ and of all $v\in S\setminus I$ whose only neighbour in $I$ is $x$. Then $K_x$ is a clique. Otherwise it would contain two
non-adjacent vertices $v,v'$, both different from $x$, and replacing $x$ by $v$ and $v'$ would give a larger set without edges.
Every other vertex of $S\setminus I$ has at least two neighbours in $I$, because $I$ cannot be enlarged. So it is a common neighbour
of two different vertices $x,y\in I$. By (F), the set $S$ is covered by $a$ cliques $K_x$ and, for each of the $a(a-1)$ ordered pairs $(x,y)$,
a clique $N(x)\cap N(y)$. Hence $m\le a^2\omega$, which is $a\ge s$.

Let $k$ be the smallest integer with $k\ge s$. Then $k\le a$ and $k<s+1$. Choose $J\subseteq I$ with $|J|=k$, and let $r_v$ be the
number of neighbours of $v$ in $J$. For every integer $r$ we have $(r-1)(r-2)\ge0$, so $2r\le2+r(r-1)$. Adding over $v\in S$ gives

$$
2\sum_{x\in J}d_S(x)\ =\ 2\sum_{v\in S}r_v\ \le\ 2m+\sum_{v\in S}r_v(r_v-1)\ \le\ 2m+k(k-1)\,\omega .
$$

For the last step, $\sum_v r_v(r_v-1)$ counts the triples $(x,y,v)$ with $x\ne y$ in $J$ and $v\in S$ adjacent to both, and (F) applies
to each pair $(x,y)$. The left side is larger than $2k\cdot\frac32s\omega$. Divide by $\omega$:

$$
3ks\ <\ 2s^2+k^2-k,\qquad\text{that is,}\qquad 0\ <\ (k-s)(k-2s)-k .
$$

But $k-s\ge0$ and $k-2s<1-s<0$. So the right side is at most $-k<0$, a contradiction. $\square$

### Step 2. Counting pairs of neighbours

**Lemma 2.** For every $S\subseteq V$ with $m$ vertices,

$$
\sum_{x\in S}d_S(x)^2\ \le\ 2e(S)+6t(S)+\omega m^2 .
$$

*Proof.* The left side counts the triples $(x,y,z)$ in $S$ with $y,z\in N(x)$. Those with $y=z$ number $2e(S)$. Those with $y\sim z$ number
$6t(S)$. For each of the at most $m^2$ other pairs $(y,z)$, (F) allows at most $\omega$ choices of $x$. $\square$

### Step 3. A bound for triangles that is good when there are many edges

**Lemma 3.** For every $S\subseteq V$ with $m$ vertices, $t(S)\le6\,\omega^{5/4}m^{7/4}$.

*Proof.* If $m\le\omega$, then $t(S)\le m^3\le\omega^{5/4}m^{7/4}$. Let $m>\omega$, and write $e=e(S)$, $t=t(S)$.

A triangle in $S$ that contains $x$ is the same as an edge inside $N(x)\cap S$. So Lemma 1, applied to the sets $N(x)\cap S$, gives

$$
3t\ =\ \sum_{x\in S}e\big(N(x)\cap S\big)\ \le\ \tfrac32\sqrt\omega\sum_{x\in S}d_S(x)^{3/2}. \qquad (1)
$$

By the Cauchy–Schwarz inequality and Lemma 2,

$$
\Big(\sum_{x\in S}d_S(x)^{3/2}\Big)^2\ \le\ \sum_{x\in S}d_S(x)\cdot\sum_{x\in S}d_S(x)^2\ \le\ 2e\,(2e+6t+\omega m^2).
$$

Square (1) and insert this:

$$
t^2\ \le\ \tfrac12\,\omega e\,(2e+6t+\omega m^2). \qquad (2)
$$

Now put $M=\omega^{5/4}m^{7/4}$ and use $e\le\frac32\omega^{1/2}m^{3/2}$ from Lemma 1. Because $1\le\omega\le m$,

$$
\begin{aligned}
\omega e^2&\le\tfrac94\,\omega^2m^3\le\tfrac94\,M^2,\\
3\omega e\,t&\le\tfrac92\,\omega^{3/2}m^{3/2}\,t\le\tfrac92\,M\,t,\\
\tfrac12\omega^2m^2e&\le\tfrac34\,\omega^{5/2}m^{7/2}=\tfrac34\,M^2 .
\end{aligned}
$$

So (2) gives $t^2\le3M^2+\frac92Mt$. If $t>6M$, then $t^2-\frac92Mt=t\,(t-\frac92M)>6M\cdot\frac32M=9M^2$, a contradiction. $\square$

### Step 4. Splitting the vertices by degree

Write $d(x)=|N(x)|$. Let $H$ be the set of vertices with $d(x)>4\sqrt{\omega n}$, and let $h=|H|$.

*Triangles with a vertex outside $H$.* Each is counted at least once in $\sum_{x\notin H}e(N(x))$. By Lemma 1 and
$\sqrt{d(x)}\le2(\omega n)^{1/4}$ for $x\notin H$, their number is at most

$$
\tfrac32\sqrt\omega\sum_{x\notin H}d(x)^{3/2}\ \le\ 3\,\omega^{3/4}n^{1/4}\sum_{x\notin H}d(x)\ \le\ 6\,\omega^{3/4}n^{1/4}E .
$$

*Triangles inside $H$.* Adding the degrees in $H$ gives $4\sqrt{\omega n}\,h\le2E$. By Lemma 3 and $h\le n$, their number is at most

$$
6\,\omega^{5/4}h^{7/4}\ \le\ 6\,\omega^{5/4}n^{3/4}\,h\ \le\ 6\,\omega^{5/4}n^{3/4}\cdot\frac{2E}{4\sqrt{\omega n}}\ =\ 3\,\omega^{3/4}n^{1/4}E .
$$

Together, $T\le9\,\omega^{3/4}n^{1/4}E$.

### Step 5. The other statements

*Densities.* For $n\ge3$ we have $T=\tau\,\frac{n(n-1)(n-2)}6$ and $E=\varepsilon\,\frac{n(n-1)}2$, and $\omega^{3/4}n^{1/4}=\kappa^{3/4}n$. Insert this into
$T\le9\,\omega^{3/4}n^{1/4}E$ and divide by $\frac{n(n-1)(n-2)}6$ to get the second formula. This proves Theorem 1.

*Corollary 2.* For $n\ge3$ the factor $\frac n{n-2}$ is at most $3$, so $\tau\le81\,\kappa^{3/4}\varepsilon$. The upper limit $\frac45$ is
Corollary 3 of OAMD-2026-0015.

*Corollary 3.* Theorem 1 says $t=\frac{3T}E\le27\,\omega^{3/4}n^{1/4}$. Solve for $\omega$ and note that $27^{4/3}=81$. $\square$

## 5. Why the proof stops at three quarters

*Lean does not check this section.*

Step 4 balances vertices of small and of large degree. The critical case is a graph with degrees of order
$\sqrt{\omega n}$ in which the neighbourhoods have about as many edges as Lemma 1 permits. We do not know whether such graphs exist with $\kappa$ tending to $0$, the case that matters for the exponent. Complete graphs have both properties, but for them $\kappa=1$. The graphs
of OAMD-2026-0015 have $n=3q^5$ vertices, all of degree $2q^2$, which is of order $n^{2/5}$ and not $n^{1/2}$.

Any larger admissible exponent would also improve a known bound. Fix a positive integer $r$, and suppose that some $\alpha>\frac34$ is
admissible. For $C_4$-free graphs with clique number at most $r$ this means $T\le C'n^{1-\alpha}E$, where $C'$ depends on $r$ and $\alpha$ only.
With $E\le\frac32\sqrt r\,n^{3/2}$ from Lemma 1 we would get $T=O(n^{5/2-\alpha})$, which is of smaller order than $n^{7/4}$. This would improve the $O_r(n^{7/4})$ bound of Fox and coauthors [4, Theorem D.1 and the remarks after it].

## 6. Prior work and credit

- **The question.** The problem of the best function $f(\varepsilon,\kappa)$ and the bound for a special class are due to Fløystad and
  Holmsen [1].
- **Step 1.** Gyárfás, Hubenko and Solymosi [2, Theorem 1] proved that a $C_4$-free graph with average degree $a$ has a clique with at
  least $a^2/(10n)$ vertices. This is Lemma 1 with the constant $\frac12\sqrt{10}\approx1.58$ in place of $\frac32$. Their proof [2, pp. 271–272] already uses the clique cover of Case B.
  Gyárfás and Sárközy [6, proof of Theorem 2, p. 5] adapt it to minimum degree.
  Both proofs count unordered pairs in a maximum independent set. In the notation of Case B they get
  $m\le\binom{a+1}{2}\omega$ where we use $m\le a^2\omega$. See also [7, equation (7)]. Holmsen [3, Theorem 1.1] proved a sharper bound, which gives Lemma 1 with
  the constant $1$. With that constant in Steps 3 and 4 and the threshold $\frac94\sqrt{\omega n}$, the same proof gives $T\le5\,\omega^{3/4}n^{1/4}E$. We
  use the weaker Lemma 1 so that the whole proof is short and is checked in Lean.
- **Steps 2 and 3.** Fox and coauthors [4, Theorem D.1 and the remarks after it] consider graphs in which any two non-adjacent vertices have fewer than $c$ common neighbours and
  which have no clique with $k$ vertices. For fixed $c$ and $k$ they prove $E=O(n^{3/2})$ and $T=O(n\sqrt E)$, hence $T=O(n^{7/4})$. (The second bound is part 2 of the theorem, which bounds the number of cliques with $j+1$ vertices in terms of the number with $j$ vertices and is printed for $j>2$. The proof and the remarks after it
  include $j=2$, the case of triangles.) Their proof counts the
  non-adjacent pairs inside neighbourhoods. Steps 2 and 3 are the same idea, with the dependence on $\omega$ written out.
- **All clique numbers.** Theorem 1 follows from [2, Theorem 1] alone, with a smaller constant. Remove the vertices of $G$ one at a time, always one of least
  degree in the graph that is left, and let $d^+(v)$ be the number of neighbours that $v$ still has when it is removed. Just before $v$ is removed, the graph that is
  left is $C_4$-free, has at most $n$ vertices and average degree at least $d^+(v)$, so the theorem gives $d^+(v)\le\sqrt{10\,\omega n}$. For $d^+(v)>0$, applying it to the remaining neighbours gives at most $\frac12\sqrt{10\,\omega}\,d^+(v)^{3/2}$ edges between them. This holds trivially for $d^+(v)=0$. Every triangle is counted once in this way, at the first of its
  vertices that is removed, and the numbers $d^+(v)$ add up to $E$. So $T\le\frac12\sqrt{10\,\omega}\,(10\,\omega n)^{1/4}E\le2.82\,\omega^{3/4}n^{1/4}E$. In the same
  way Holmsen's theorem gives the constant $\sqrt2$, and Lemma 1 gives $\frac32\sqrt3<2.6$ without Steps 2 to 4.
- **Bounded clique number.** A $C_4$-free graph with clique number at most $r$ satisfies the hypotheses of Fox and coauthors with $c=r$ and $k=r+1$: two
  non-adjacent vertices $x,y$ have at most $r-1$ common neighbours, because these together with $x$ form a clique. The same holds in each induced subgraph.
  For fixed $r$, part 1 of [4, Theorem D.1] thus gives $e(S)\le A_r |S|^{3/2}$ for some constant $A_r$.
  In the deletion order above, $d^+(v)\le2A_r\sqrt n$ by the average degree bound. Each deletion counts at most
  $A_r d^+(v)^{3/2}\le A_r\sqrt{2A_r}\,n^{1/4}d^+(v)$ triangles. Summing gives $T=O_r(n^{1/4}E)$.
  The estimate of Fox and coauthors does not specify $A_r$, so it supplies no numerical coefficient for Theorem 1.
  Loh, Tait, Timmons and Zhou [7, Theorem 1.1] also give the edge estimate on every induced subgraph.
  Forbid a clique of size $r+1$ and an induced $K_{2,2}$. The same deletion argument then gives $T=O_r(n^{1/4}E)$.
- **The exponent $\frac12$** and the upper limit $\frac45$ are from OAMD-2026-0015.

Better constants are possible. A separate AI session, which checked the triangle count in Theorem 1 without seeing our proof, found a shorter self-contained argument with
$2^{3/4}<1.69$ in place of $9$. Another one, which re-examined OAMD-2026-0015, found an argument with $\sqrt2$ in place of $9$ for $\kappa\le2^{-18}$, using
Holmsen's theorem. The remark on all clique numbers above shows that this restriction on $\kappa$ is not needed. Both arguments exist in writing only. They are not checked by Lean and we do not give them here. We keep the constant $9$, because the proof above and the Lean
proof are written for it.

In this project, the exponent $\frac34$ was first noticed by an AI session that re-checked OAMD-2026-0015 after its publication. We found no earlier place that states
Theorem 1. Since it follows from [2] in a few lines, we present it as a note.

## 7. What Lean checks

The Lean 4 proof covers Fact (F), Lemmas 1, 2 and 3, Step 4, both formulas of Theorem 1, the bound $\tau\le81\,\kappa^{3/4}\varepsilon$ behind
Corollary 2, and Corollary 3. Lean also has Theorem 1 without roots, as $T^4\le6561\,\omega^3nE^4$. The theorems hold for every finite simple graph without an
induced four-cycle, with $n\ge3$ for the densities and $E\ge1$ for Corollary 3. The line numbers are in the theorem table of this study.

Written only: the upper limit $\frac45$ in Corollary 2, which is taken from OAMD-2026-0015, the comparisons at the end of Section 2, the example in Section 3, all of Section 5,
and the remarks in Section 6, including the constants $5$, $2^{3/4}$ and $\sqrt2$. The program `tests/check.py` checks the numbers in Sections 2 and 3 and tests Lemmas 1, 2 and 3, inequality (2) and Theorem 1 on several graphs.

## 8. Limits

- The supremum lies in $[\frac34,\frac45]$. We do not know its value or whether it is admissible.
- We did not optimise the constant $9$. For $n\ge3$ and $\kappa\ge\frac1{81}$, Theorem 1 gives no improvement over $\tau\le\varepsilon$.
- We compared our text with version 1 of [1] and with the arXiv versions of [3], [4], [6] and [7].

## 9. References

[1] G. Fløystad and A. F. Holmsen. *Clique number and triangle densities in $C_4$-free graphs.*
[arXiv:2608.19686v1](https://arxiv.org/abs/2608.19686v1), 2026.

[2] A. Gyárfás, A. Hubenko and J. Solymosi. *Large cliques in $C_4$-free graphs.* Combinatorica 22 (2002),
269–274. [doi:10.1007/s004930200012](https://doi.org/10.1007/s004930200012).

[3] A. F. Holmsen. *Large cliques in hypergraphs with forbidden substructures.* Combinatorica 40 (2020),
527–537. [arXiv:1903.00245](https://arxiv.org/abs/1903.00245).

[4] J. Fox, T. Roughgarden, C. Seshadhri, F. Wei and N. Wein. *Finding cliques in social networks: a new
distribution-free model.* SIAM J. Comput. 49 (2020), 448–464. Theorem D.1 is in the arXiv version,
[arXiv:1804.07431](https://arxiv.org/abs/1804.07431).

[5] OAMD. *Many triangles, small cliques, no induced four-cycle.* AI-generated, not peer reviewed, 2026.
[OAMD-2026-0015](https://oamd-org.github.io/research/OAMD-2026-0015/).

[6] A. Gyárfás and G. N. Sárközy. *Cliques in $C_4$-free graphs of large minimum degree.*
[arXiv:1509.05857v1](https://arxiv.org/abs/1509.05857v1), 2015.

[7] P.-S. Loh, M. Tait, C. Timmons and R. M. Zhou. *Induced Turán numbers.*
[arXiv:1610.06521v4](https://arxiv.org/abs/1610.06521v4), 2017.
