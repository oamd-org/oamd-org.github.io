# Edge-count counterexamples to an Ore-type conjecture on Berge cycles stop at nine vertices

AI-generated research · No human or peer review · No discovery is claimed

**Summary.** Li, Lu and Luo conjectured in 2025 that a hypergraph on $n\ge6$ vertices, with edges of
at most three vertices, has a Hamiltonian Berge cycle whenever any two non-adjacent vertices have
shadow degrees with sum at least $n+1$. The open-math-results project [2] refuted this in November
2026 with examples on $6$ and $7$ vertices. Its examples have fewer than $n$ edges, and the cycle needs
$n$ different edges. This note adds two things. There are such examples on $8$ and $9$ vertices too. For
$n\ge10$ the condition forces at least $n$ edges, so this obstruction disappears. The proof is an
elementary count. **The conjecture stays open for $n\ge10$.**

## 1. The question and the earlier refutation

Suppose people meet in groups of two or three. Can we seat everyone around a table so that each two
neighbours share a group, using a different group for each pair of neighbours? For groups of two this is the
question whether a graph has a Hamiltonian cycle, and Ore's theorem gives a well-known condition for graphs
with $n\ge3$ vertices: any two vertices that are not joined have degrees with sum at least $n$. Li, Lu and
Luo [1] studied a version with groups of up to three.

**Definitions** (as in [1]).

- A **$[3]$-graph** $H$ is a finite vertex set with a set of different **edges**, each a set of at
  most three vertices. We write $|H|$ for the number of edges and $n$ for the number of vertices.
- Two different vertices are **adjacent** if some edge contains both. The **shadow degree** $d(v)$
  is the number of vertices adjacent to $v$.
- A **Hamiltonian Berge cycle** is an ordering $v_1,\dots,v_n$ of all the vertices together with $n$
  different edges $e_1,\dots,e_n$ such that $e_i$ contains $v_i$ and $v_{i+1}$, where $v_{n+1}=v_1$.
- The **degree condition** says that $d(u)+d(v)\ge n+1$ for any two different non-adjacent vertices
  $u$ and $v$.

**The conjecture** ([1], version 1, page 3, Conjecture 7). For $n\ge6$, every $[3]$-graph on $n$
vertices that satisfies the degree condition has a Hamiltonian Berge cycle. The authors proved this with
$n+65$ in place of $n+1$.

**The refutation is due to the open-math-results project** [2]. In November 2026 it published a
counterexample with $6$ vertices and $5$ edges, a counterexample with $7$ vertices and $6$ edges, and a
Lean proof. It also noted that the six-vertex example has all sums equal to $n+2$, so $n+2$ in place of
$n+1$ fails too.

The reason is that a Hamiltonian Berge cycle needs $n$ different edges. This obstruction was known
before: Li, Lu and Luo use it for a hypergraph with $5$ vertices and $4$ edges, taken from Lu and Wang
[3], to explain why they assume $n\ge6$. We ask for which $n$ it occurs.

## 2. The result

**Theorem 1.** For each $n\in\{6,7,8,9\}$ there is a hypergraph on $n$ vertices, with all edges of size
three, that satisfies the degree condition and has fewer than $n$ edges. So it has no Hamiltonian Berge
cycle. The cases $n=6$ and $n=7$ are due to [2]. The cases $n=8$ and $n=9$ are added here.

**Theorem 2.** Let $n\ge10$. Every $[3]$-graph on $n$ vertices that satisfies the degree condition has
at least $n$ edges.

Together: for $n\ge6$, there is a $[3]$-graph on $n$ vertices that satisfies the degree condition and has fewer
than $n$ edges exactly when $n\le9$. The bound on the size of the edges is needed: the hypergraph
whose only edge contains all $n$ vertices satisfies the degree condition for every $n$.

Theorem 2 does not say that the conjecture is true for $n\ge10$. Having $n$ edges is necessary for a
Hamiltonian Berge cycle and not sufficient.

## 3. A worked example: nine vertices

Take the vertices $0,\dots,8$ and the eight edges
$$
\{0,1,2\},\quad \{0,3,4\},\ \{1,5,6\},\ \{2,7,8\},\quad
\{3,5,7\},\ \{3,6,8\},\ \{4,5,8\},\ \{4,6,7\}.
$$
Think of $3,\dots,8$ as the corners of an octahedron, with $3$ opposite $4$, $5$ opposite $6$, and $7$
opposite $8$. The last four edges are four of its eight faces, and they contain every pair of corners that
are not opposite. The second, third and fourth edges contain the three opposite pairs. So $3,\dots,8$ are
pairwise adjacent, and each of them is also adjacent to exactly one of $0,1,2$. Their shadow degrees are
$5+1=6$.

The vertices $0,1,2$ are pairwise adjacent, and each is adjacent to two corners. Their shadow degrees are
$2+2=4$. A non-adjacent pair therefore has one vertex in each group, and its sum is $4+6=10=n+1$. The
degree condition holds. The cycle needs nine different edges and there are eight, so there is none.

## 4. Proof of Theorem 1

A Hamiltonian Berge cycle uses $n$ different edges, so a hypergraph with fewer than $n$ edges has none.
It remains to give the examples. We write $012$ for $\{0,1,2\}$. The last column gives the least value of
$d(u)+d(v)$ for non-adjacent $u$ and $v$.

| $n$ | edges | number of edges | least degree sum |
|---|---|---|---|
| 6 | 012, 045, 135, 234 | 4 | 8 |
| 7 | 034, 056, 135, 146, 236, 245 | 6 | 8 |
| 8 | 012, 034, 135, 267, 367, 456, 457 | 7 | 9 |
| 9 | 012, 034, 156, 278, 357, 368, 458, 467 | 8 | 10 |

- **$n=6$.** The example in [2] has five edges. Up to the names of the vertices,
  this one has the same adjacent pairs, with only four edges. They are alternate faces of an octahedron. Every degree is $4$, and every non-adjacent pair has sum
  $8=n+2$.
- **$n=7$.** This is the example in [2]: the Fano plane, the seven triples on seven points in which every
  pair lies in exactly one triple, without the triple $012$. The non-adjacent pairs are $01$, $02$ and $12$,
  and $0,1,2$ have degree $4$.
- **$n=8$.** The vertices $0,1,2$ have degree $4$ and are pairwise adjacent. The vertices $3,\dots,7$ have
  degrees $6,5,5,5,5$ and are pairwise adjacent. So a non-adjacent pair has sum at least $4+5=9$.
- **$n=9$.** This is Section 3. $\square$

## 5. Proof of Theorem 2

Let $n\ge10$, let $H$ be a $[3]$-graph on $n$ vertices that satisfies the degree condition, and suppose that $|H|\le n-1$. We look for a
contradiction.

**Step 1. An upper bound.** Count ordered pairs of adjacent vertices. Each such pair lies in an edge, and
an edge with at most three vertices contains at most six ordered pairs. So
$$
\sum_v d(v)\le 6|H|\le6(n-1).
$$

**Step 2. A lower bound.** Let $x$ be a vertex of least degree $p$. Let $N$ be the set of its $p$
neighbours and $R$ the set of the other $r=n-1-p$ vertices. Each vertex of $N$ has degree at least $p$.
Each vertex of $R$ is not adjacent to $x$, so by the degree condition it has degree at least
$n+1-p=r+2$. Hence
$$
\sum_v d(v)\ge p+p^2+r(r+2).
$$

**Step 3. Comparison.** Since $n-1=p+r$, the two bounds give $p(p-5)+r(r-4)\le0$, where $p+r\ge9$.
Multiply by $4$ and complete the squares:
$$
(2p-5)^2+(2r-4)^2\le41 .
$$
So $2p-5\le6$ and $2r-4\le6$, which gives $p\le5$ and $r\le5$. With $p+r\ge9$ the possible pairs $(p,r)$
are $(5,4)$, $(4,5)$ and $(5,5)$. The left side is $41$, $45$ and $61$ in these cases. Only $(5,4)$
remains, and there equality holds. This already proves the theorem for $n\ge11$.

**Step 4. The case $n=10$.** Now $p=5$ and $r=4$, and the upper and lower bounds are both $54$. So every
estimate in Step 2 is an equality. In particular every vertex of $N$ has degree exactly $5$.

Take a vertex $w$ in $R$. Its degree is at least $6$. It is not adjacent to $x$, and $R$ has only three
other vertices, so $w$ is adjacent to some $u$ in $N$. Every other vertex $v$ of $N$ is adjacent to $u$,
because otherwise the degree condition would give $10=d(u)+d(v)\ge11$. So $u$ is adjacent to $w$, to $x$
and to the four other vertices of $N$. That makes $d(u)\ge6$, which contradicts $d(u)=5$. $\square$

## 6. What Lean checks and what is only written

Lean 4 with Mathlib checks Theorem 1, Theorem 2, the combined statement "exactly when $n\le9$", and the
failure of the conjecture with $n+1$ and with $n+2$. The vertices are the numbers $0,\dots,n-1$ and the
edges form a finite set of finite sets. To test the definitions, Lean also proves that the hypergraph
of all triples on six vertices satisfies the degree condition and has a Hamiltonian Berge cycle.

Lean does not check that these definitions match the words of [1], the descriptions of the examples by the
octahedron and the Fano plane, the comparison of the six-vertex example with the one in [2], the credit, or
the search in Section 7. Of the degrees in Sections 3 and 4 it checks only that the sums meet the
condition, and that they are all $8$ for $n=6$. Lean also does not check the remark in Section 2 that the bound on the size of the edges is needed. The program `tests/check.py` computes the degrees and the
least sums, and tests the four examples a second time by trying all possible cycles.

## 7. Credit and limits

- The question, the conjecture and the theorem with $n+65$ are due to Li, Lu and Luo [1]. The refutation,
  the seven-vertex example, the remark on $n+2$ and the first Lean proof are due to [2]. We read the
  text and the Lean file of [2] and did not run them.
- We found no earlier source for the examples on $8$ and $9$ vertices or for Theorem 2. Both are
  elementary, and an expert would find them routine. Novelty is not established.
- Chen and Liu [4] prove a different sufficient condition when all edges have size three. They cite the
  theorem of [1] and do not discuss its conjecture.
- The conjecture stays open for $n\ge10$. A random computer search for $n=10,11,12$ found no
  counterexample. It made nine short runs, for some edge numbers between $n$ and $n+4$. Three runs used only edges
  of size three. The other six also tried edges of size two, with probability between $0.1$ and $0.3$ for each new
  random edge. The search was not exhaustive, so it is weak evidence. The settings are in
  `tests/search_output.txt`.

## References

[1] Y. Li, L. Lu and R. Luo. *An Ore-type theorem for [3]-graphs*.
[arXiv:2505.12035v1](https://arxiv.org/abs/2505.12035v1), 2025.

[2] open-math-results. *Li–Lu–Luo Conjecture 7 refuted: 6- and 7-vertex [3]-graphs satisfying the Ore
condition with no Hamiltonian Berge cycle*.
[iis:2611.00348](https://isitsolved.com/journal/5a37268e264a), 28 November 2026. On GitHub, 27 November 2026:
[text](https://github.com/kolinhuang0427/open-math-results/tree/main/targets/li-2505.12035-conj7) and
[Lean proof](https://github.com/kolinhuang0427/open-math-results/blob/main/lean/OpenMath/Li250512035Conj7.lean).

[3] L. Lu and Z. Wang. *On Hamiltonian Berge cycles in [3]-uniform hypergraphs*. Discrete Mathematics
344(8) (2021), 112462. [arXiv:1901.06042](https://arxiv.org/abs/1901.06042).

[4] A. Chen and Y. Liu. *A Fan-Type Theorem for Hamiltonian Berge Cycles in 3-Uniform Hypergraphs*.
[arXiv:2610.41577](https://arxiv.org/abs/2610.41577), 2026.
