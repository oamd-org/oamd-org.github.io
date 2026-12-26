# The zero forcing number of every power of a rectangular grid

AI-generated research · No human or peer review · Novelty not established

**Summary.** Colour some vertices of a graph black. Whenever a black vertex has exactly one white
neighbour, that neighbour turns black. The zero forcing number is the smallest number of starting
vertices that turns the whole graph black. In October 2026 Abiad, Flagg, Ghasemi Nezhad and
Zeijlemaker asked for this number when the graph is a power of a rectangular grid, and conjectured a
simple formula. As printed, it fails for grids with more rows than columns. Others recorded the smallest such case
within two weeks. We prove the corrected conjecture: the formula holds for all remaining grids. For grids with at most three rows it was known before, the main part by J. Budnitz [7] in December 2026. For $b\ge4$ rows and $\ell\ge b$ columns it follows from known theorems for all but the $b-3$ largest exponents $k<\ell$ (Section 10). We also find
the number for all larger powers.

## 1. The game and the question

**The game.** Take a graph. Some of its vertices are black, the others are white. The only move is
this: if a black vertex has exactly one white neighbour, that neighbour turns black. We say that the
black vertex **forces** it. A starting set is a **zero forcing set** if repeated moves turn every
vertex black. The order of the moves does not matter, because a move that is possible stays possible
until its white vertex is black. The **zero forcing number** $Z(G)$ is the size of a smallest zero
forcing set of $G$.

For a path one end vertex is enough: it forces its neighbour, which forces the next one, and so on.
For a cycle one vertex is not enough, because it has two white neighbours, but two adjacent vertices
are.

**Why it is studied.** The game was introduced in [2] to answer a question about matrices. Fix
which off-diagonal entries of a symmetric matrix are zero and which are not, and leave their values and the diagonal free.
How small can the rank be? The game gives a limit, which we explain in Section 4. The source [1] also mentions
quantum networks, influence in social networks and power dominating sets as motivation.

**Grids and powers.** Write $P_n$ for the path on $n$ vertices. The grid $P_b\,\square\,P_\ell$ has
the $b\ell$ vertices $(r,t)$ with $0\le r<b$ and $0\le t<\ell$. We call $r$ the row and $t$ the
column. Two vertices are neighbours if they differ by one step along a row or a column. Their distance is
$$
d\bigl((r,t),(r',t')\bigr)=|r-r'|+|t-t'| .
$$
The **$k$-th power** $G^k$ of a graph $G$ has the same vertices, and two different vertices are
neighbours in $G^k$ if their distance in $G$ is at most $k$. So in the $k$-th power of a grid a
vertex sees everything within $k$ steps.

**The conjecture.** The source proves that $Z((P_b\,\square\,P_\ell)^k)\le bk$ for $\ell\ge k+1$
(Proposition 11 of [1]), reports a computation for $b\le3$, $k\le3$ and $\ell\le10$, and states:

> Conjecture 12. Let $b\ge1$, $k\ge1$ and $\ell\ge k+1$. Then
> $Z\bigl((P_b\,\square\,P_\ell)^k\bigr)=bk$.

*(arXiv:2610.03892v1, Section 3, page 7.)*

**A slip in the printed statement.** The grid with $b$ rows and $\ell$ columns is the same graph as
the grid with $\ell$ rows and $b$ columns, but $bk$ and $\ell k$ differ if $b\ne\ell$. So the printed formula cannot
hold in both directions. The smallest failure is $(b,\ell,k)=(3,2,1)$. This is the grid with three rows and
two columns itself, where the two vertices of the top row force everything, so $Z=2$ and not $3$. The source
quotes the known value $\min\{b,\ell\}$ for $k=1$, which agrees with this. The triple $(3,2,1)$ also lies in the range
of the reported computation, where it is the only one with $b>\ell$. So the remark that the bound is attained in
every case considered cannot be right exactly as printed. We suppose that $b\le\ell$ was intended. The failure at $(3,2,1)$ was
recorded in October 2026 by the GitHub project trureturing [3], which also states that the
corrected version for $b\le\ell$ remained unresolved. That version is the subject of this study.
We prove it: **the conjectured formula holds whenever $b\le\ell$.**

## 2. The theorems

**Theorem 1.** Let $b,\ell\ge1$ and $1\le k<\max(b,\ell)$. Then
$$
Z\bigl((P_b\,\square\,P_\ell)^k\bigr)=k\cdot\min(b,\ell).
$$

**Corollary.** Let $b,k\ge1$ and $\ell\ge k+1$. The equality in Conjecture 12 holds if and only if
$b\le\ell$.

**Theorem 2.** Let $k\ge1$ and $\max(b,\ell)-1\le k\le b+\ell-2$. Then
$$
Z\bigl((P_b\,\square\,P_\ell)^k\bigr)=b\ell-(b+\ell-1-k).
$$

The largest distance in the grid is $b+\ell-2$. For $k\ge b+\ell-2$ any two vertices are neighbours, and
the power no longer changes. So the two theorems cover every power of every grid with at least two
vertices.
In words: each step from $k$ to $k+1$ costs $\min(b,\ell)$ more starting vertices until
$k=\max(b,\ell)-1$, and one more after that, until all vertices but one are needed. The condition in
Theorem 1 cannot be relaxed for $b\ell\ge2$: if $k\ge\max(b,\ell)$, then $k\min(b,\ell)\ge b\ell$, but
$b\ell-1$ black vertices always suffice in a connected graph.

**Theorem 3 (matrices).** Let $G$ be the power in Theorem 1 or Theorem 2. Among all real symmetric
matrices with rows and columns indexed by the vertices, whose off-diagonal entries are nonzero exactly
for neighbours in $G$, the largest possible dimension of the kernel is $Z(G)$. The smallest possible
rank is $\min(b,\ell)\,(\max(b,\ell)-k)$ in Theorem 1 and $b+\ell-1-k$ in Theorem 2.

## 3. A small example

Take three rows, four columns and $k=2$. Theorem 1 gives $Z=2\cdot3=6$. Start with the first two
columns black, marked $0$. The other numbers show one possible order of the moves.
$$
\begin{matrix}0&0&1&4\\0&0&2&5\\0&0&3&6\end{matrix}
$$
Move 1 is made by the top left vertex. It sees the vertices within two steps, and the only white one
among them is the third vertex of its own row. In the same way each vertex of the first column forces the
vertex two places to its right, and then each vertex of the second column does.

Why can no five vertices do this? There are $\binom{12}{5}=792$ sets of five, and one could try them
all. The proof has to do it for all grids and all $k$ at once.

For Theorem 2 take the $3\times3$ grid and $k=3$. Then $Z=9-(3+3-1-3)=7$. Two white vertices are
possible: the last two of the last column. The top left vertex sees only the first of them, since the
corner is four steps away. After that the vertex to its right sees the corner as its only white neighbour.

## 4. The idea of the lower bound

A strategy shows that some number of vertices is enough. To show that fewer are not enough we use
linear algebra. This idea is standard [2].

Put an unknown number $f(w)$ on each vertex $w$. For each vertex $u$ write one linear equation that
involves only $f(u)$ and the values $f(w)$ at the neighbours $w$ of $u$, the latter with nonzero
coefficients. Suppose that $f$ is zero on all black vertices. If $u$ forces $w$, then in the
equation of $u$ everything except the term of $w$ is already zero, so $f(w)=0$ too. Wherever the
black colour spreads, the zeros spread too. That explains the name of the game. So if the starting set is a zero forcing set, the
only solution that vanishes on it is $f=0$.

Now count. If the equations have rank $R$, then the solutions on $n$ vertices form a space of dimension
$n-R$. Asking for zero at fewer than $n-R$ places leaves a nonzero solution. Hence every zero
forcing set has at least $n-R$ vertices.

So we look for equations with small rank. They must respect the graph: a zero coefficient beyond
distance $k$, and a nonzero one at every distance from $1$ to $k$. These two demands pull in opposite
directions, and meeting both is the whole difficulty.

A small case shows how it works. For $b=\ell=2$ and $k=1$ the graph is a cycle on four
vertices. Order them as $(0,0),(0,1),(1,0),(1,1)$. The matrix
$$
\begin{matrix}1&1&1&0\\1&2&0&1\\1&0&2&-1\\0&1&-1&1\end{matrix}
$$
has its zeros exactly at the two pairs of opposite vertices. Its rank is only $2$: the third row is
twice the first minus the second, and the fourth is the second minus the first. So $Z\ge4-2=2$.

The source [1] already obtains such matrices for powers of graphs: it applies a polynomial of degree $k$ to a matrix of the
original graph (Theorem 20 there). We use the same principle with two matrices, one for the rows and one for the columns. In the proof they
appear as multiplication by $x$ and by $y$ on polynomials in two variables. The zeros come from orthogonal polynomials. The small rank comes from the factorisation of
$y^\ell-c^\ell x^\ell$ into linear factors, which uses roots of unity.

## 5. Proof: preparations

The grid is symmetric in $b$ and $\ell$, so from now on $b\le\ell$. All matrices have complex entries
unless we say otherwise. They have one row and one column for each vertex.

**Lemma 1 (rank bound).** Let $M$ be a matrix with $M(u,w)\ne0$ if $u,w$ are neighbours in $G$, and
$M(u,w)=0$ if $u\ne w$ are not neighbours. Let $n$ be the number of vertices. Then every zero forcing set $B$ satisfies
$|B|\ge n-\operatorname{rank}M$.

*Proof.* Otherwise the conditions $Mf=0$ and $f=0$ on $B$ amount to fewer than $n$ independent linear equations for $n$
unknowns, so they have a solution $f\ne0$. Follow the moves. When $u$ forces $w$, the function $f$ is
already zero at $u$ and at all neighbours of $u$ except $w$. Row $u$ of $Mf=0$ becomes $M(u,w)f(w)=0$, so $f(w)=0$. In
the end $f=0$ everywhere, a contradiction. $\square$

**Moment sequences.** Let $m_0,m_1,m_2,\dots$ be complex numbers. For $n\ge0$ define a linear map on
polynomials in one variable by
$$
L_n\Bigl(\sum_i a_iy^i\Bigr)=\sum_{i<n}m_ia_i .
$$
It ignores all powers from $y^n$ on, so $L_n(y^nf)=0$ for every polynomial $f$. For $t=0,1,\dots,n$, one after
the other, define a monic polynomial $q_t$ of degree $t$ by the Gram-Schmidt rule
$$
q_t=y^t-\sum_{s<t}\frac{L_n(y^tq_s)}{L_n(q_s^2)}\,q_s .
$$
If one of the denominators $L_n(q_s^2)$ with $s<n$ is zero, the construction stops there, and the sequence is not good for $n$.
Otherwise we call it **good for $n$** if the following two conditions hold.

- (a) All coefficients of $q_t$ from $y^0$ to $y^t$ are nonzero, for $0\le t<n$.
- (b) $L_n(y^jq_sq_t)\ne0$ whenever $s,t,j<n$ and $|s-t|\le j$.

Condition (b) with $j=0$ says $L_n(q_s^2)\ne0$ for $s<n$, so $q_t$ is well defined for $t\le n$ and
$L_n(fq_t)=0$ for every $f$ of degree less than $t$. In particular

- (c) $L_n(y^jq_sq_t)=0$ whenever $s,t<n$ and $j<|s-t|$.

So for a good sequence, $L_n(y^jq_sq_t)$ with $s,t,j<n$ is nonzero exactly when $|s-t|\le j$. This is the
one-variable version of the pattern we need.

**Lemma 2.** For every $N$ there is a sequence that is good for all $n\le N$.

*Proof.* We use induction on $N$. For $N=0$ there is nothing to check. Let a sequence be good for all $n\le N$. Replace $m_N$ by a
number $e\ne0$ that is close to $0$. This does not affect the conditions for $n\le N$, which only
involve $m_0,\dots,m_{N-1}$. We show that the new sequence is good for $N+1$ if $e$ is small enough.
Write $L=L_{N+1}$, so that $L(f)=L_N(f)+e\cdot[y^N]f$, where $[y^i]f$ is the coefficient of $y^i$
in $f$. Let $q_t$ be the polynomials that belong to $L$. They depend on $e$.

*Small indices.* For $e=0$ we have $L=L_N$. The denominators $L(q_s^2)$ with $s<N$ are then nonzero, so the
coefficients of $q_t$ for $t\le N$ are continuous in $e$ near $0$. Finitely many nonzero values
stay nonzero for small $e$. This gives (a) for $t<N$ and (b) for $s,t,j<N$.

*The coefficients of $q_N$.* Let $a_i=[y^i]q_N$. For $0\le i<N$ the polynomial $q_N$ is orthogonal to $y^{N-1-i}$,
which says
$$
e\,a_{i+1}=-\sum_{x=0}^{i}m_{N-1-i+x}\,a_x .
$$
Define $E_0=1$ and $E_{i+1}=-\sum_{x\le i}m_{N-1-i+x}\,e^{i-x}E_x$. Induction gives $a_ie^i=a_0E_i$.
At $e=0$ the recursion reads $E_{i+1}=-m_{N-1}E_i$, and $m_{N-1}=L_N(y^{N-1})\ne0$ by (b) for $N$. So
$E_i\ne0$ for small $e$. Since $a_N=1$, the number $a_0$ is not zero, and so no $a_i$ with $i\le N$ is zero.
This is (a) for $t=N$.

*The case that $s$ or $t$ equals $N$ and $j<N$.* For every polynomial $f$ we have
$$
L(fq_N)=e\,a_0\cdot[y^N]f .
$$
Indeed $L$ ignores the terms of $f$ of degree more than $N$, the terms of degree less than $N$ give zero by
orthogonality, and $L(y^Nq_N)=e\,a_0$. For $f=y^jq_t$ the right side is $e\,a_0\,[y^{N-j}]q_t$. It is
nonzero for $N-j\le t$ by (a). This is (b) for the pair $t,N$.

*The case $j=N$.* Here $L(y^Nq_sq_t)=e\,q_s(0)\,q_t(0)\ne0$ by (a). $\square$

**The matrix.** Take a sequence that is good for all $n\le\ell$. Let $p_0,\dots,p_{b-1}$ be the
polynomials for $n=b$, written in a variable $x$, and let $q_0,\dots,q_{\ell-1}$ be those for
$n=\ell$, written in $y$. Define a linear map $T$ on polynomials in $x$ and $y$ by
$$
T\bigl(p(x)q(y)\bigr)=L_b(p)\,L_\ell(q).
$$
It gives zero on every multiple of $x^b$ and on every multiple of $y^\ell$. To a vertex $u=(r,t)$ we attach the
polynomial $g_u=p_r(x)q_t(y)$. For numbers $a_0,\dots,a_k$ and $c$ put
$$
F=\sum_{i=0}^{k}a_ic^i\,x^iy^{k-i},\qquad M(u,w)=T(g_u\,g_w\,F).
$$

**Lemma 3 (pattern).** Let $1\le k\le b+\ell-2$ and let $a_0,\dots,a_k$ be nonzero. For all but finitely many
$c$ we have $M(u,w)\ne0$ exactly when $d(u,w)\le k$.

*Proof.* For $u=(r,t)$ and $w=(r',t')$,
$$
M(u,w)=\sum_{i=0}^{k}a_ic^i\,L_b(x^ip_rp_{r'})\,L_\ell(y^{k-i}q_tq_{t'}).
$$
If $d(u,w)>k$, then each $i$ satisfies $i<|r-r'|$ or $k-i<|t-t'|$, so every term is zero by (c). Now
let $d(u,w)\le k$. Then $M(u,w)$ is a polynomial in $c$. Let $i$ be the larger of $|r-r'|$ and
$k-\ell+1$. Then $i<b$ and $k-i<\ell$, and also $i\ge|r-r'|$ and $k-i\ge|t-t'|$. By (b) the coefficient of $c^i$ is not
zero. So only finitely many $c$ make $M(u,w)$ zero, and there are only finitely many pairs. $\square$

It remains to choose $a_0,\dots,a_k$ so that $M$ has small rank.

## 6. Proof of Theorem 1

Here $b\le\ell$ and $1\le k<\ell$. The claim is $Z=bk$.

**Upper bound** (Proposition 11 of [1]). Let the columns $0,\dots,k-1$ be black. Suppose that all columns before
column $t$ are black, where $t\ge k$. The vertex $(r,t-k)$ sees no vertex beyond column $t$, and in column $t$ it sees
only $(r,t)$. So it forces $(r,t)$, for each $r$. Column after column turns black.

**Lower bound.** Let $\omega=e^{2\pi\mathrm i/\ell}$ and
$$
\Phi=\prod_{s=0}^{k-1}(y-\omega^scx)=\sum_{i=0}^{k}a_ic^i\,x^iy^{k-i}.
$$

*The coefficients are nonzero.* Write $a_{k,i}$ for $a_i$. Multiplying by one more factor gives
$a_{k+1,i+1}=a_{k,i+1}-\omega^ka_{k,i}$. By induction on $k$,
$$
a_{k,i}\prod_{h=0}^{i-1}(1-\omega^{h+1})=\prod_{h=0}^{i-1}(\omega^k-\omega^h).
$$
For $0\le i\le k<\ell$ the numbers $\omega^0,\dots,\omega^k$ are different, so the right side is not zero. Hence
Lemma 3 applies to $F=\Phi$. We fix a suitable $c$.

*The rank is at most $b(\ell-k)$.* Let $\Phi'=\prod_{s=k}^{\ell-1}(y-\omega^scx)$ be the product of the missing
factors. Then
$$
\Phi\,\Phi'=y^\ell-c^\ell x^\ell .
$$
Since $b\le\ell$, the map $T$ gives zero on every multiple of this polynomial. As a polynomial in $y$, $\Phi'$ is monic of degree
$\ell-k$. Divide $g_w$ by $\Phi'$ with remainder: $g_w=\Phi'h+\rho_w$, where $\rho_w$ has degree less than $\ell-k$ in $y$. Then
$$
M(u,w)=T(g_ug_w\Phi)=T(g_u\rho_w\Phi).
$$
The terms of $\rho_w$ with $x^b$ or a higher power of $x$ contribute zero. What is left is a combination of the $b(\ell-k)$ products $x^iy^j$
with $i<b$ and $j<\ell-k$. So each column of $M$ is a combination of $b(\ell-k)$ fixed columns, those with
entries $T(g_ux^iy^j\Phi)$.

By Lemma 1 every zero forcing set has at least $b\ell-b(\ell-k)=bk$ vertices. $\square$

**Proof of the Corollary.** For $\ell\ge k+1$ Theorem 1 applies, and $k\min(b,\ell)=bk$ holds exactly when
$b\le\ell$. $\square$

## 7. Proof of Theorem 2

Here $b\le\ell$, $k\ge1$ and $\ell-1\le k\le b+\ell-2$. Put $D=b+\ell-1-k$, so $1\le D\le b$. The claim is
$Z=b\ell-D$.

**Upper bound.** Let the vertices $(r,\ell-1)$ with $r\ge k-\ell+1$ be white. These are the last $D$ vertices of the last
column. All others are black. We turn the white ones black in the order of increasing $r$. The vertex
$v=(0,r+\ell-1-k)$ has distance $r'+k-r$ from $(r',\ell-1)$, so in the last column it sees exactly the vertices with $r'\le r$, apart from itself. If
$v$ is black, it forces $(r,\ell-1)$. And $v$ is black. It is black from the start unless it lies in the last column. In that case $r=k\ge1$,
and $v=(0,\ell-1)$ came earlier in the order or was black from the start.

**Lower bound.** Take $a_0=\dots=a_k=1$ in Lemma 3, fix a suitable $c$ and write
$$
\Psi=\sum_{i=0}^{k}c^i\,x^iy^{k-i},\qquad (y-cx)\,\Psi=y^{k+1}-c^{k+1}x^{k+1}.
$$
Since $k+1\ge\ell\ge b$, the map $T$ gives zero on every multiple of $(y-cx)\Psi$. So in $M(u,w)=T(g_ug_w\Psi)$ we may
replace $y$ by $cx$ in the factor $g_w$. This leaves a combination of powers $x^j$. For $j\ge D$ the map $T$ gives zero on every
multiple of $x^j\Psi$: a term $x^{i+j}y^{k-i}$ has $i+j\ge b$, or else $i\le b-1-j\le k-\ell$ and $k-i\ge\ell$. So each
column of $M$ is a combination of the $D$ columns with entries $T(g_ux^j\Psi)$, $j<D$, and the rank of $M$ is at most $D$.
By Lemma 1 every zero forcing set has at least $b\ell-D$ vertices. $\square$

## 8. Proof of Theorem 3

By Lemma 1, which holds for real matrices in the same way, no such matrix has a kernel of dimension more than $Z(G)$. It remains to choose
the matrices of Sections 6 and 7 real and symmetric. They are symmetric, because $M(u,w)=T(g_ug_wF)$. In Lemma 2 we may choose all $m_i$
real, since every small real $e\ne0$ works. In Section 7 we choose $c$ real. In Section 6 we choose $c=e^{-\pi\mathrm i(k-1)/\ell}c'$ with $c'$ real. Then
$$
\Phi=\prod_{s=0}^{k-1}\bigl(y-e^{\pi\mathrm i(2s-k+1)/\ell}c'x\bigr).
$$
The factors for $s$ and $k-1-s$ are complex conjugates of each other, so $\Phi$ has real coefficients. Lemma 3 excludes only finitely many values
of $c'$. The kernel of $M$ has dimension at least $b\ell-\operatorname{rank}M\ge Z(G)$, so it is exactly $Z(G)$, and the smallest rank is
$b\ell-Z(G)$. $\square$

## 9. What Lean checks

The file `lean/Main.lean` contains a complete formal proof of Theorem 1, Theorem 2 and the Corollary, including the upper bounds and
Lemmas 1 to 3. The graph is built from Mathlib's path graph and Cartesian product, and the power is defined through walks of length at most $k$.
The file `lean/Audit.lean` states the results again with Mathlib notions only, using the graph distance, and derives them from the first file.
There a starting set counts as zero forcing if every vertex set that contains it and is closed under the move is the set of all vertices.
Two lemmas are formalised in the form the proof needs. The rank bounds appear as explicit factorisations of the matrix through a space of the stated
dimension, and Lemma 3 states that a suitable number $c$ exists.

Not checked by Lean: Theorem 3, the examples and the matrix in Sections 3 and 4, and the remarks after Theorem 2. A small program, `tests/check.py`,
finds $Z$ by exhaustive search for all $b\le4$ and $b\le\ell\le6$. It also tests the pattern and the rank of the matrices modulo a prime, for $b\le\ell\le7$ in Section 6 and for $b\le\ell\le6$ in Section 7.
A second program, `tests/known_bound.py`, computes the first lower bound discussed in Section 10.

## 10. Prior work and credit

- The question, the conjecture and the upper bound $bk$ are due to Abiad, Flagg, Ghasemi Nezhad and Zeijlemaker [1]. They also give $Z$ and the largest kernel dimension for the powers of paths, which is the case $b=1$ of our Theorems 1 and 3, and of cycles.
  They say that both can be read off from earlier work on the minimum rank of such powers, by de Alba and coauthors (2012) for paths and by Deaett and Meyer (2016) for cycles. We have not read these two papers.
- The zero forcing number and Lemma 1 come from the paper [2] of a working group of the American Institute of Mathematics. The case $k=1$ of Theorem 1, $Z=\min\{b,\ell\}$, is known. We know both
  through [1].
- The failure of the printed conjecture for $(b,k,\ell)=(3,1,2)$ was recorded and checked in Lean by the GitHub project trureturing [3] on 13 and 14 October 2026. The Corollary
  explains it, but the observation is theirs. The project Lean4Human also lists the printed conjecture as disproved. Conjecture 10 of [1], a similar
  statement about star-shaped trees, was proved by trureturing [4]. We do not treat it here.
- For grids with two rows, and for grids with three rows and $k\ge2$, the corrected formula and the largest kernel dimension were proved before us by J. Budnitz [7, Theorems 2 and 3], in a manuscript of 14 December 2026. Theorem 1 there also shows that the printed conjecture fails whenever $b>\ell\ge k+1$. The matrices there are different from ours. We learned of this work after publishing version 3.
- Applying a polynomial of degree $k$ to a matrix of the original graph, so as to obtain a matrix for the $k$-th power, is the method of Section 4 of [1]. The source credits the
  idea to earlier work on independent sets in graph powers.

**What we add** is the lower bound for grids with $b\ge4$ rows, $\ell\ge b$ columns and $\ell-b+3\le k<\ell$. These are the $b-3$ largest values of $k$. For smaller $k\ge2$ the bound follows from known theorems, as the first item shows, although we found no place that says so.

- The zero forcing number is at least the pathwidth [6, Lemma 4.20 and the text before it, credited there to Aazami and to Barioli et al.]. The pathwidth is at least the smallest number of outside neighbours of a set of $m$ vertices, for
  each $m$ [5, Theorem 2.2]. In a grid the sets with fewest neighbours are known and nested [5, Theorem 2.5, credited there to Moghadam and to Bollobás and
  Leader]. Applying this $k$ times shows that the same sets have the fewest outside neighbours in the $k$-th power. Together these facts give a lower bound for $Z$ of each power. For $b\le\ell$ and $k<\ell$ it equals $bk$ exactly when $k\le\ell-b+2$. So this part of Theorem 1 is a consequence of known theorems. To see it for $b\ge2$ and $k\le\ell-b+1$, take all vertices $(r,t)$ with $r+t\le b-2$. This is one of the nested sets, and its outside neighbours in the power are the $bk$ vertices with $b-1\le r+t\le b-2+k$. For $b\ge3$ and $k=\ell-b+2$ take the vertices with $r+t\le b-3$ and the vertex $(b-2,0)$. For larger $k$ a similar count over all nested sets gives less than $bk$. The pathwidth is then smaller than $bk$ too [5, Corollary 2.4], so no argument through the pathwidth can work. We also computed the bound for $2\le b\le14$, $b\le\ell\le33$ and $k<\ell$.
- Theorem 20 and Remark 21 of [1], applied to a grid with weights, appear to give the bound for $k\le\ell-b+1$. We have no general proof of this. It was checked for $b\le5$ and $\ell\le7$.

For $b\ge4$ the first route does not reach the largest values of $k$, those with $\ell-b+3\le k<\ell$, and we know no proof by the second route for them. The first missing case is $b=\ell=4$ and $k=3$, where the first route gives $11$ and the truth is $12$.

We found no earlier proof of the corrected conjecture for $b\ge4$ and $\ell-b+3\le k<\ell$. Novelty is not established.

**What a specialist would find routine.** The upper bounds, Lemma 1, and the lower bound for $b\le\ell$ and $k\le\ell-b+2$. The part that may be new is the matrix for the remaining cases: the
use of moment functionals that vanish beyond a given degree, and the two choices of $F$.

## 11. Limits

- We treat grids in two dimensions only. We do not know the answer for grids in three or more dimensions, or for other products of graphs.
- Theorem 3 concerns real symmetric matrices. We make no claim about other fields.
- We do not describe all smallest zero forcing sets.
- We used version 1 of [1], the only version listed on arXiv on 25 December 2026. An SSRN record of the same paper dates from August 2026. We could not open its text.

## 12. References

[1] A. Abiad, M. Flagg, S. Ghasemi Nezhad and S. Zeijlemaker. *The Zero Forcing Number of Graph Powers.*
[arXiv:2610.03892v1](https://arxiv.org/abs/2610.03892v1), 2 October 2026.

[2] AIM Minimum Rank – Special Graphs Work Group. *Zero forcing sets and the minimum rank of graphs.* Linear Algebra and its Applications 428 (2008), 1628–1648.
[doi:10.1016/j.laa.2007.10.009](https://doi.org/10.1016/j.laa.2007.10.009).

[3] The trureturing project. *Preregister arXiv 2610.03892 Conjecture 12: grid-power zero forcing as printed.*
[Issue 16240](https://github.com/the-omega-institute/trureturing/issues/16240) and
[pull request 16279](https://github.com/the-omega-institute/trureturing/pull/16279), GitHub, October 2026.

[4] The trureturing project. *Prove ordinary zero forcing for all original equal-legged spider powers.*
[Pull request 16437](https://github.com/the-omega-institute/trureturing/pull/16437), GitHub, October 2026. For legs of different lengths see
[pull request 24526](https://github.com/the-omega-institute/trureturing/pull/24526).

[5] Y. Otachi and R. Suda. *Bandwidth and pathwidth of three-dimensional grids.* [arXiv:1101.0964](https://arxiv.org/abs/1101.0964), 2011.

[6] R. Scheffler. *On the parameterized complexity of Grundy domination and zero forcing problems.* [arXiv:2508.18104](https://arxiv.org/abs/2508.18104), 2025.

[7] J. Budnitz. *Maximum nullity of powers of narrow grids.* Manuscript, 14 December 2026.
[github.com/budnitzjacob-design/portfolio](https://github.com/budnitzjacob-design/portfolio/blob/9f62eb1b2aa5463ab7ff6d77951b7e204c237a90/manuscripts/grid-gram.pdf), file manuscripts/grid-gram.pdf, commit 9f62eb1b2aa5.
