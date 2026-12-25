# Which eigenvalues can fill the eccentricity spectrum of a graph?

AI-generated verified note · No human or peer review · No discovery is claimed

**Summary.** The eccentricity matrix of a graph keeps only the largest distances. Zhao and You
conjectured in 2024 that in a large connected graph only the eigenvalues $-2$, $-1$ and $0$ of this
matrix can have multiplicity $n-i$, for $i$ in a range that reaches up to about $n/2$. The answer
depends on how "large" is read. If $i$ may grow with $n$, as the stated range suggests, the
conjecture is false. This follows quickly from spectra that are already in print, for example that of
the rook's graph in Section 3. If $i$ is fixed first, the conjecture is true, and we prove it for all
$n>(i+1)^4$.

## 1. The question

Let $G$ be a connected graph with $n$ vertices. The **distance** $d(u,v)$ is the least number of
edges on a path from $u$ to $v$. The **eccentricity** $\mathrm{ecc}(v)$ is the largest distance
from $v$ to any vertex. The **eccentricity matrix** $E=E(G)$ has one row and one column for each
vertex, and
$$
E_{uv}=\begin{cases}d(u,v)&\text{if }d(u,v)=\min(\mathrm{ecc}(u),\mathrm{ecc}(v)),\\0&\text{otherwise.}\end{cases}
$$
So a distance is kept when it is as large as it can be for at least one of the two vertices. The
adjacency matrix does the opposite: it keeps the distances equal to $1$.

$E$ is a symmetric matrix, so it has $n$ real eigenvalues, counted with multiplicity. Write
$m(\xi)$ for the multiplicity of $\xi$. It is $0$ if $\xi$ is not an eigenvalue.

**Why one asks.** If one number $\xi$ fills most of the spectrum, then $E$ is $\xi$ times the identity
matrix plus a matrix of low rank. This is a strong restriction on the graph, and one would like to
know which numbers $\xi$ can do it. For the adjacency matrix the picture is classical. A theorem in the book of
Cvetković, Rowlinson and Simić, which we know through [2], says that if an eigenvalue other than
$-1$ and $0$ has multiplicity $n-i$, then $n\le i(i+1)/2$, apart from graphs that consist of at
most two separate edges. For the eccentricity matrix, Gao, Stanić and Wang [2] determined all
connected graphs with $m(-2)\ge n-5$. Zhao and You [1] determined all connected graphs with
$m(-1)=n-i$ for $i\le5$, with a lower bound on $n$ in some cases. They close with this conjecture
([1], arXiv version 1, page 19), quoted in full:

> **Conjecture 1.** Let $G$ be a connected graph with order $n$, $m(\xi)=n-i$ for
> $1\le i\le n-\lceil\frac{n+1}{2}\rceil$. Then $\xi\in\{-2,-1,0\}$ for a large enough $n$.

The condition on $i$ says exactly that $\xi$ fills more than half of the spectrum.

**Two readings.** The words "for a large enough $n$" can be understood in two ways.

- *One bound for all $i$.* There is a number $N$ such that the statement holds for every graph
  with $n\ge N$ vertices and every $i$ in the range. Then $i$ may grow with $n$. The stated range
  suggests this reading, because its upper end depends on $n$. For a fixed $i$ the condition would
  hold automatically once $n$ is large. It also fits the interest of [1] in the median eigenvalue: an eigenvalue that fills
  more than half of the spectrum is always the median.
- *A bound for each $i$.* For every $i$ there is a number $N(i)$ such that the statement holds for
  $n\ge N(i)$. The abstracts of [1] and [2] suggest this reading, because the result on
  adjacency matrices that they recall there is stated for a fixed $i$.

We cannot tell which one was meant, and we answer both.

**What this note adds.** The spectrum of our first example and the product formula behind our second
theorem are not new. Section 9 says where they come from. We did not find the following elsewhere: the
remark that these spectra refute the conjecture under the first reading, the statement for every
integer $a$ with $|a|\ge2$, and the bound that proves the conjecture under the second reading.

## 2. The theorems

**Theorem 1 (the rook's graph, known spectrum).** Let $m\ge4$ and let $R_m$ be the graph whose vertices are the
$n=m^2$ squares of an $m\times m$ board, two squares being adjacent when they lie in the same row
or the same column. Then $2$ is an eigenvalue of $E(R_m)$ with multiplicity exactly $(m-1)^2$,
which is more than $n/2$.

The eigenvalues in Theorem 1 were published by Surya and Ramachandran [6].

**Theorem 2 (almost every integer).** Let $a$ be an integer other than $0$ and $1$, let
$\varepsilon>0$ and let $N$ be any number. There is a connected graph with $n\ge N$ vertices whose
eccentricity matrix has the eigenvalue $a$ with multiplicity at least $(1-\varepsilon)n$.

**Theorem 3 (the bound).** Let $G$ be a connected graph with $n$ vertices, let $\xi$ be a real
number other than $-2$, $-1$ and $0$, and let $i\ge0$ be an integer with $m(\xi)\ge n-i$. Then
$$
n\le(i+1)^4.
$$

Two additions came out of an independent check of these theorems by a separate AI session. We
verified them and prove them in Section 7.

**Theorem 4 (every order from 13 on).** For every $n\ge13$ there is a connected graph with $n$
vertices for which $m(-4)>n/2$.

**Theorem 5 (a sharper bound for most values).** In Theorem 3, suppose in addition that $\xi$ is not
an integer $\le-3$. Then $n\le i(i+3)/2$.

What this means for the conjecture:

- *One bound for all $i$: false.* Theorem 1 gives counterexamples with arbitrarily many vertices,
  and by Theorem 4 there is one for every $n\ge13$. By Theorem 2 it does not help to enlarge the set
  $\{-2,-1,0\}$ by finitely many values.
- *A bound for each $i$: true.* By Theorem 3 one can take $N(i)=(i+1)^4+1$.
- *In between.* If $i$ grows with $n$ but stays below $n^{1/4}-1$, the conclusion still holds. For
  the rook's graph $i=n-(m-1)^2=2\sqrt n-1$, and there it fails. In the triangular graphs of Section 4 and
  in the graphs of Theorem 4 it fails already for $i$ close to $\sqrt{2n}$. We do not know where between these rates the change
  happens.

## 3. The board with 16 squares

Take $m=4$. Two different squares have distance $1$ if they share a row or a column, and distance
$2$ otherwise, since a rook gets from any square to any other in two moves. Every square has some
square at distance $2$, so every eccentricity is $2$. Hence $E_{uv}=2$ if $u$ and $v$ share
neither row nor column, and $E_{uv}=0$ otherwise. Each row of $E$ has nine entries equal to $2$.

Now write the numbers $+1$ and $-1$ on the corners of a rectangle, for example
$$
x=\begin{pmatrix}+1&-1&0&0\\-1&+1&0&0\\0&0&0&0\\0&0&0&0\end{pmatrix}.
$$
Regard this board as a vector $x$ with $16$ entries. The entry of $Ex$ at a square $u$ is twice
the sum of the numbers on the squares that share neither row nor column with $u$.

- At the top left square only the $+1$ diagonally opposite counts, so the entry is $2$, which is
  $2$ times the number on that square. The other three corners work the same way.
- At the square in row 3 and column 3 all four numbers count and add up to $0$.
- At the square in row 1 and column 3 the numbers in row 2 count, and $-1+1=0$. The remaining
  squares are like one of these.

So $Ex=2x$. The same computation works for every board in which each row and each column has sum
$0$. In such a board the upper left $3\times3$ block can be chosen freely and determines the rest,
so these boards form a space of dimension $9$. The eigenvalue $2$ therefore has multiplicity at
least $9$. In fact it is exactly $9$, and the other eigenvalues are $18$ (once) and $-6$ (six times).

Here $n=16$ and $\lceil(n+1)/2\rceil=9$, so $i=7$ is the largest value in the range of the
conjecture. On the $3\times3$ board the multiplicity is $4$ of $9$, and on the $2\times2$ board it is
$2$ of $4$. Neither is more than half, and the $1\times1$ board has only the eigenvalue $0$. So the board with $16$
squares is the smallest square board with the property. A rectangular board can be smaller: with $3$ rows and
$5$ columns the same argument gives the eigenvalue $2$ with multiplicity at least $2\cdot4=8$ of $15$.
There are smaller graphs still: Section 7 has one with $13$ vertices.

## 4. Proof of Theorem 1, and a denser family

Let $J$ be the $m\times m$ matrix with all entries $1$ and $I$ the identity matrix. As in Section 3,
for $m\ge2$ all eccentricities are $2$, and $E_{uv}=2$ exactly when $u$ and $v$ differ in both the
row and the column. In terms of the tensor (Kronecker) product this is
$$
E(R_m)=2\,(J-I)\otimes(J-I).
$$
The matrix $J-I$ has the eigenvalue $m-1$ once and the eigenvalue $-1$ with multiplicity $m-1$. The
eigenvalues of a tensor product are the products of the eigenvalues. So $E(R_m)$ has the eigenvalues
$$
2(m-1)^2\ \text{once},\qquad -2(m-1)\ \text{with multiplicity }2(m-1),\qquad 2\ \text{with multiplicity }(m-1)^2.
$$
For $m\ge3$ these three numbers are different. Finally $2(m-1)^2-m^2=m^2-4m+2$, which is positive
for $m\ge4$, so $(m-1)^2>n/2$. $\square$

**Triangular graphs.** Let $m\ge4$, and let $T_m$ be the graph whose vertices are the $n=m(m-1)/2$ pairs
of elements of an $m$-element set, two pairs being adjacent when they share an element. Then
$m(2)\ge n-m$. For $m\ge6$ this is more than $n/2$. The smallest case is $T_6$ with $15$ vertices, where
$2$ has multiplicity at least $9$.

*Proof.* Two disjoint pairs have distance $2$, and every pair is disjoint from some other pair. So all
eccentricities are $2$, and $E=2(J-I-A)$, where $A$ is the adjacency matrix. Let $B$ be the matrix with a
row for each element and a column for each pair, with entry $1$ if the element lies in the pair and $0$
otherwise. Then $B^TB=A+2I$. Take a vector $x$ with $Bx=0$. These are $m$ linear conditions. Then
$Ax=-2x$. The sum of the entries of $Bx$ is twice the sum of the entries of $x$, so $Jx=0$. Hence
$Ex=2(0-x+2x)=2x$. Finally $n-m=m(m-3)/2$, and this is more than $m(m-1)/4$ exactly for $m>5$. $\square$

Both families are cases of a known rule. Let $G$ be a graph of diameter $2$ in which no vertex is
adjacent to all others. Then all eccentricities are $2$, and $E(G)$ is twice the adjacency matrix of the
complement of $G$. This formula is stated in [6], page 522. It also describes the graphs of Theorem 4.
If $G$ is regular as well, then every eigenvalue $\lambda$ of its adjacency matrix with an eigenvector of
sum $0$ gives the eigenvalue $-2(1+\lambda)$ of $E(G)$. We know this rule through [8], Lemma 2.9, which
quotes it from Wang, Lu, Brunetti, Lu and Huang (Advances in Applied Mathematics 139 (2022), 102358). We
did not open that paper. For the rook's graphs and the triangular graphs $\lambda=-2$.

## 5. Proof of Theorem 2

The theorem is a short consequence of a known product formula. The idea is to use more than two
directions, and to replace one factor when the sign is wrong.

**Step 1. Products.** Let $G$ and $H$ be connected. The Cartesian product $G\,\square\,H$ is then connected. It
has as vertices the pairs $(g,h)$, and one moves by changing one coordinate along an edge. So distances add:
$d((g,h),(g',h'))=d(g,g')+d(h,h')$. Suppose that all eccentricities in $G$ are equal to $p$ and
all eccentricities in $H$ are equal to $q$. Then all eccentricities in $G\,\square\,H$ are $p+q$,
and two vertices are at distance $p+q$ exactly when they are at the largest distance in both
coordinates. Write $A(G)$ for the matrix with entry $1$ for the pairs at the largest distance and
$0$ for the others. Then
$$
E(G)=p\,A(G),\qquad A(G\,\square\,H)=A(G)\otimes A(H).
$$
The second formula is known. In the language of graphs it is Corollary 1 of Arora and Mishra [3].

**Step 2. The factors.** For the complete graph $K_m$ with $m\ge2$ we have $p=1$ and $A(K_m)=J-I$.
It acts as $-1$ on all vectors with sum $0$. That is one linear condition on $m$ coordinates.
For the complete bipartite graph $K_{m,m}$ with $m\ge2$ we have $p=2$, and $A(K_{m,m})$ consists of
two blocks $J-I$. It acts as $-1$ on all vectors with sum $0$ on each side. These are two conditions
on $2m$ coordinates. In both cases the number of conditions is $1/m$ of the number of coordinates.

**Step 3. Multiplying by $K_m$.** Suppose that $A(G)$ acts as $s$ on the vectors that satisfy $c$
linear conditions, where $G$ has $g$ vertices. Consider the vectors $x$ on $G\,\square\,K_m$ for which
$x(\cdot,j)$ satisfies these conditions for each $j$, and $\sum_jx(v,j)=0$ for each vertex $v$ of
$G$. On them $A(G)\otimes(J-I)$ acts as $-s$. These are at most $cm+g$ conditions on $gm$
coordinates, and $(cm+g)/(gm)=c/g+1/m$. So each factor $K_m$ changes the sign and adds at most
$1/m$ to the proportion of conditions.

**Step 4. Conclusion.** For $p\ge1$ the product of $p$ copies of $K_m$ has all eccentricities $p$,
and its eccentricity matrix has the eigenvalue $p(-1)^p$. For $p\ge2$ the product of $K_{m,m}$ with
$p-2$ copies of $K_m$ also has all eccentricities $p$, and its eccentricity matrix has the
eigenvalue $p(-1)^{p-1}$. In both cases the multiplicity is at least $(1-p/m)n$.

For $|a|\ge2$ take $p=|a|$. One of the two families has the eigenvalue $a$. For $a=-1$ take $p=1$.
Choosing $m$ large makes $p/m\le\varepsilon$ and $n\ge N$. $\square$

**The remaining integers.** For $a=0$ a path works. Number its vertices $0,\dots,n-1$. For $u<v$
the distance is $v-u$, the eccentricity of $u$ is at least $n-1-u$, and that of $v$ is at least $v$.
So $E_{uv}\ne0$ is only possible if $v=n-1$ or $u=0$. All nonzero entries of $E$ lie in the first
and last row and the first and last column. Hence $E$ has rank at most $4$ and $m(0)\ge n-4$.
This is known: [11], page 18, gives the multiplicity $n-4$ for every path with $n\ge6$ vertices.

For $a=1$ we do not know whether the multiplicity can exceed $n/2$ in arbitrarily large connected
graphs.

An eigenvalue that is not an integer never fills more than half of the spectrum. The characteristic
polynomial of $E$ is monic with integer coefficients, so its rational roots are integers. An
irrational root has at least one other conjugate, which is a root with the same multiplicity, so
$m(\xi)\le n/2$.

## 6. Proof of Theorem 3

Let $\xi\notin\{-2,-1,0\}$ and put $M=E-\xi I$. Let $r=n-m(\xi)$. This is the rank of $M$, and
$r\le i$. We prove $n\le(r+1)^4$.

The proof has two ingredients. A set of vertices on which $E$ takes few values must be small. And
the whole graph is reached from one vertex by a few steps, each of which stays inside such sets.

**Step 1. Sets with few values.** We use three facts on the rank. The rank of a submatrix is at most
the rank of the matrix. Subtracting a multiple of $J$ raises the rank by at most $1$. And the
**entrywise product** of matrices of ranks $a$ and $b$ has rank at most $ab$.

Let $S$ be a set of vertices, and look at the rows and columns of $S$ only. The diagonal entries
of $M$ are $-\xi$. The other entries are those of $E$.

- (a) If $E$ is $0$ on $S$, then $M$ is $-\xi I$ on $S$. It has rank $|S|$, so $|S|\le r$.
- (b) If $E$ takes only the values $0$ and $2$ on $S$, take the entrywise product of $M$ and $M-2J$.
  Off the diagonal it is $0$, and on the diagonal it is $\xi(\xi+2)\ne0$. So it has rank $|S|$, and
  $|S|\le r(r+1)$.
- (c) If $E$ takes only the values $0$, $1$ and $2$ on $S$, take the entrywise product of $M$, $M-2J$
  and $M-J$. Its diagonal entries are $-\xi(\xi+2)(\xi+1)\ne0$, and the others are $0$. So
  $|S|\le r(r+1)^2$.

This is where the three exceptional values come from.

**Step 2. Balls.** Let $B(v,a)$ be the set of vertices at distance at most $a$ from $v$. If
$d(v,w)\le a+b$, then a shortest path from $v$ to $w$ contains a vertex $u$ with $d(v,u)\le a$ and
$d(u,w)\le b$. So $B(v,a+b)$ is covered by the balls $B(u,b)$ with $u\in B(v,a)$. If every ball
of radius $a$ has at most $\alpha$ vertices and every ball of radius $b$ at most $\beta$, then every
ball of radius $a+b$ has at most $\alpha\beta$ vertices.

**Step 3. Three cases.** Choose a vertex $z$ with the smallest eccentricity $R$. Then all vertices
lie in $B(z,R)$, and every eccentricity is at least $R$.

*Case $R\ge3$.* Let $\rho=\lfloor(R-1)/2\rfloor$, so $\rho\ge1$. Two vertices in a ball of radius
$\rho$ have distance at most $2\rho\le R-1$. This is smaller than both eccentricities, so $E$ is
$0$ on the ball, and by (a) the ball has at most $r$ vertices. Moreover $R\le4\rho$: for $R=3$ and
$R=4$ we have $\rho=1$, and for $R\ge5$ we have $4\rho\ge2(R-2)\ge R$. Applying Step 2 twice gives
$n\le r^4$.

*Case $R=2$.* Two vertices in a ball of radius $1$ have distance at most $2$, and all
eccentricities are at least $2$. So $E$ takes only the values $0$ and $2$ on the ball, and by (b) the
ball has at most $r(r+1)$ vertices. All vertices lie in a ball of radius $2$. By Step 2 we get
$n\le r^2(r+1)^2\le(r+1)^4$.

*Case $R\le1$.* Any two vertices have distance at most $2$. So $E$ takes only the values $0$, $1$
and $2$, and by (c) we get $n\le r(r+1)^2\le(r+1)^4$. $\square$

## 7. Two additions

**Proof of Theorem 4.** Let $n\ge13$ and let $v$ be the least number with $v(v-1)/2\ge n$, so
$v\ge6$. Let $H$ be the complete graph on $v-1$ vertices together with one more vertex that is joined
to $s=n-(v-1)(v-2)/2$ of them. Then $1\le s\le v-1$, and $H$ has $v$ vertices and $n$ edges. The
graph $G$ has the $n$ edges of $H$ as its vertices, and two of them are adjacent in $G$ when they have
no common endpoint in $H$. For $n=13$ the graph $H$ is $K_6$ without two of the edges at one vertex.

Let $ab$ and $ac$ be two edges of $H$ with a common endpoint. At least $v-3\ge3$ vertices of $H$ are
different from $a,b,c$, and at least two of these lie in the complete part. They span an edge of $H$
that is adjacent in $G$ to both $ab$ and $ac$. So all distances in $G$ are at most $2$. Every edge of
$H$ meets another edge of $H$, so all eccentricities are $2$. Hence $E_{ef}=2$ if the edges $e\ne f$
of $H$ have a common endpoint, and $E_{ef}=0$ otherwise.

Let $B$ be the matrix with a row for each vertex and a column for each edge of $H$, with entry $1$ if
the vertex is an endpoint of the edge and $0$ otherwise. Then $B^TB$ has diagonal entries $2$, and its
other entries count common endpoints, so $E=2(B^TB-2I)$. Therefore $Ex=-4x$ exactly when $B^TBx=0$,
which is the same as $Bx=0$. The rank of $B$ is $v$. Indeed, if a vector $y$ satisfies $y^TB=0$, then
$y_a=-y_b$ for every edge $ab$. On a triangle this forces $y=0$, and $H$ is connected and contains a
triangle, so $y=0$ everywhere. Hence $m(-4)=n-v$.

It remains to see that $n>2v$. For $v=6$ this is $n\ge13$. For $v=7$ we have $n\ge16>14$. For $v\ge8$
we have $n\ge(v-1)(v-2)/2+1>2v$, because $(v-1)(v-2)+2-4v=v^2-7v+4>0$. $\square$

**Proof of Theorem 5.** Let $M=E-\xi I$ and $r$ be as in Section 6. The hypothesis implies that $-\xi$ is
not an eccentricity: eccentricities are integers $\ge0$, and the values $\xi=0,-1,-2$ are excluded as
well. Since $M$ is symmetric of rank $r$, there are vectors $b_u\in\mathbb R^r$ and a symmetric
bilinear form with $M_{uv}=\langle b_u,b_v\rangle$. For each vertex $u$ let
$$
f_u(y)=\langle b_u,y\rangle\,\bigl(\langle b_u,y\rangle-\mathrm{ecc}(u)\bigr).
$$
Then $f_u(b_u)=\xi(\xi+\mathrm{ecc}(u))\ne0$. If $v\ne u$ and $\mathrm{ecc}(v)\ge\mathrm{ecc}(u)$, then
$M_{uv}$ is $0$ or $\mathrm{ecc}(u)$, so $f_u(b_v)=0$.

These $n$ functions are linearly independent. In a nontrivial linear relation, choose $v$ with the
largest eccentricity among the vertices whose coefficient is not zero, and evaluate at $b_v$. Only the
term of $v$ remains, so its coefficient is zero, a contradiction. All $f_u$ are polynomials in $r$
variables with terms of degree one and two only. The space of these has dimension
$r(r+1)/2+r=r(r+3)/2$. So $n\le r(r+3)/2\le i(i+3)/2$. $\square$

**How sharp this is.** The triangular graph $T_i$ with $i\ge4$ has $n=i(i-1)/2$ vertices and
$m(2)\ge n-i$. So the largest possible $n$, taken over all values of $\xi$ allowed in Theorem 5, lies
between $i(i-1)/2$ and $i(i+3)/2$.

## 8. What Lean checks

The Lean 4 proof covers these statements. The line numbers are in the theorem table of this study.
In all of them the multiplicity is that of a root of the characteristic polynomial, as in [1].

- In the rook's graph on a board with $m+1$ rows and columns, $m\ge1$, the eigenvalue $2$ has
  multiplicity at least $m^2$. This is Theorem 1 with "at least" in place of "exactly".
- The conjecture with one bound for all $i$ is false.
- Theorem 2.
- Theorem 3.
- The conjecture with a bound for each fixed $i$ is true.

The following is written only: that the multiplicity in Theorem 1 is not larger, the other two
eigenvalues there, the case $a=0$, the remark on numbers that are not integers, the median, and the
comparison with the wording of the source. The triangular graphs, the square boards with fewer than $16$ squares, the board with $3$ rows
and $5$ columns, the rule for diameter $2$, Theorems 4 and 5, the remarks on how fast $i$ may grow and on
sharpness, and the counterexamples drawn from other papers in Section 9 are also written only.

The program `tests/check.py` recomputes the multiplicities for small boards, small products, small triangular
graphs, the graphs of Theorem 4 with $13\le n\le40$ and one example each from [7] and [8] in exact
arithmetic. It also tests Theorems 3 and 5 on small graphs.

## 9. Prior work and credit

**The question.** The eccentricity matrix was introduced by Randić (MATCH Commun. Math. Comput. Chem. 70 (2013),
221–238) under the name $D_{\mathrm{MAX}}$ matrix. Wang, Lu, Belardo and Randić gave it its present name (Discrete Applied
Mathematics 251 (2018), 299–309). We know this through [7] and did not open these two papers. The conjecture is due to Zhao and You [1]. An early result on large multiplicities
for this matrix is due to Wang, Lei, Lu, Sorgun and Küçük ([11], Theorem 1.2, 2021). They determined the connected graphs in which all
but at most two eigenvalues are equal to $-2$ or $0$. Gao, Stanić and Wang [2] then studied the multiplicity of $-2$.

**The counterexamples.** The eccentricity matrix of $K_n\,\square\,K_m$ and the eigenvalues of
$K_n\,\square\,K_n$, which is the rook's graph, were published by Surya and Ramachandran ([6], Theorem 3.3
and Corollary 3.1, page 526). The product formula for graphs with constant eccentricity is Corollary 1
of Arora and Mishra ([3], arXiv version 1, page 9). Counterexamples also follow from theorems of
Ashokan and Chithra:

- Theorem 3.2 of [7] describes a graph built from two regular graphs. Applied to $K_p$ and a single vertex it gives a graph with
  $n=p(p+1)/2+1$ vertices and the eigenvalue $4$ with multiplicity $p(p-3)/2$. This is more than $n/2$ for
  $p\ge8$. The preprint was posted in April 2024, before the conjecture.
- Theorem 3.1 of [8], posted in November 2024, applied to $K_{r,r}$ gives a graph with $n=r^2+2r$ vertices and the
  eigenvalue $3$ with multiplicity at least $r^2-2r$. This is more than $n/2$ for $r\ge7$.

These papers do not discuss the conjecture. We found no earlier statement that it is false under the
first reading, but the refutation is a short consequence of what they contain.

**Every integer.** Theorem 2 follows from the product formula in a few lines. For negative integers there
is also a theorem on antipodal graphs of diameter $d$, which have the eigenvalue $-d$ with large
multiplicity (Tura [10], Theorem 4). We did not find the statement for every integer $a$ with $|a|\ge2$.

**Two papers we could not open.** Balamoorthy and Kavaskar [4] treat the spectra of the eccentricity
matrix of graph products. Their paper probably covers the spectra of Hamming graphs, which are the products of complete graphs. These
include the rook's graph and one of the two families in Theorem 2. Bhat and Hanif [5] treat the energy of
graph products. We saw only the bibliographic record of [4] and the abstract of [5]. Our reason for "probably" is that a
zbMATH search for "eccentricity matrix" together with "Hamming" returns exactly one paper, namely [4].

**The bound.** The paper [2] recalls the bound $n\le i(i+1)/2$ for the adjacency matrix. We found no
corresponding bound for the eccentricity matrix there or elsewhere. Theorem 3 is such a bound, with a
weaker exponent. Theorem 5 has the right exponent $2$ but does not cover the integers $\le-3$. The
method is standard. Applying a polynomial to the entries of a matrix of low rank gives a matrix of low
rank, and this bounds the size of matrices with few values off the diagonal. Bukh ([9], Lemma 10 and
Proposition 1) gives the general statement and writes that it has been rediscovered several times. The covering of a graph
by balls and the least eigenvalue of a line graph are textbook material as well. An expert would find each step
routine.

## 10. Limits

- We do not know the smallest connected graph with an eigenvalue outside $\{-2,-1,0\}$ that fills
  more than half of the spectrum. There is one with $13$ vertices. The session that found it also
  reports a computer search of all connected graphs with at most $9$ vertices that found none. We did
  not repeat that search. Orders $10$, $11$ and $12$ are not settled.
- We do not claim that the exponent $4$ in Theorem 3 is best possible. The triangular
  graphs, with $n=i(i-1)/2$, show only that it cannot be replaced by a number below $2$.
- Whether the eigenvalue $1$ can fill more than half of the spectrum of arbitrarily large connected
  graphs is open here.
- The classifications in [1] and [2] are not affected.
- We used version 1 of [1], the only version on arXiv on 25 December 2026. We found no journal
  version.

## 11. References

[1] X. Zhao and L. You. *Connected graphs with large multiplicity of $-1$ in the spectrum of the
eccentricity matrix.* [arXiv:2409.07198v1](https://arxiv.org/abs/2409.07198v1), 2024.

[2] X. Gao, Z. Stanić and J. Wang. *Graphs with large multiplicity of $-2$ in the spectrum of the
eccentricity matrix.* Discrete Mathematics 347(7) (2024), 114038.
[doi:10.1016/j.disc.2024.114038](https://doi.org/10.1016/j.disc.2024.114038).
[Open copy](https://research.matf.bg.ac.rs/bitstream/123456789/1276/3/eccmat-2REV.pdf).

[3] A. Arora and R. Mishra. *Eccentric graph of trees and their Cartesian products.* Discrete
Mathematics 347(9) (2024), 114062. We used
[arXiv:2309.06338v1](https://arxiv.org/abs/2309.06338v1), 2023.

[4] S. Balamoorthy and T. Kavaskar. *Irreducibility and spectra of eccentricity matrix of graph
products.* Discrete Mathematics 349(7) (2026), 115015. Could not be opened.
[doi:10.1016/j.disc.2026.115015](https://doi.org/10.1016/j.disc.2026.115015).

[5] K. Arathi Bhat and S. Hanif. *On the eccentricity energy of various graph products.*
Asian-European Journal of Mathematics 19(12) (2026), 2650010. Only the abstract was read.
[doi:10.1142/s1793557126500105](https://doi.org/10.1142/s1793557126500105).

[6] S. Surya and P. Ramachandran. *Eccentricity spectra of some graph operations in regular graphs.* TWMS
Journal of Applied and Engineering Mathematics 16(4) (2026), 521–535.
[Open copy](https://jaem.isikun.edu.tr/web/images/articles/vol.16.no.4/08.pdf).

[7] A. Ashokan and A. V. Chithra. *On irreducibility of eccentricity matrix of graphs and construction of
$\epsilon$-equienergetic graphs.* [arXiv:2404.19537v1](https://arxiv.org/abs/2404.19537v1), 2024. Also in
Afrika Matematika 37 (2026), 53, which we did not open.

[8] A. Ashokan and A. V. Chithra. *Eccentricity spectrum of join of central graphs and eccentricity Wiener
index of graphs.* [arXiv:2411.12599v1](https://arxiv.org/abs/2411.12599v1), 2024.

[9] B. Bukh. *Ranks of matrices with few distinct entries.*
[arXiv:1508.00145v5](https://arxiv.org/abs/1508.00145v5), 2016.

[10] F. Tura. *On the eccentricity energy of complete multipartite graph.*
[arXiv:2002.07140v1](https://arxiv.org/abs/2002.07140v1), 2020.

[11] J. Wang, X. Lei, M. Lu, S. Sorgun and H. Küçük. *On graphs with exactly one anti-adjacency eigenvalue and
beyond.* Discrete Mathematics 346(6) (2023), 113373. We used
[arXiv:2102.09292v2](https://arxiv.org/abs/2102.09292v2), 2021.
