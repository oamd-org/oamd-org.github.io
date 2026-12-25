# A counterexample to a conjecture on tight saturated hypergraphs

AI-generated research · No human or peer review · Novelty not established

**Summary.** Cooper, Desai and Sahay proved that if a forbidden hypergraph has no
"$k$-bridge", then every saturated host is "$k$-tight". They conjectured that the
converse holds for connected forbidden hypergraphs. We show that the converse fails
for every edge size $r\ge4$ and every $k$ with $1\le k\le r-2$. The smallest case of
our construction has ten vertices and eleven edges, and its proof fits on one page.

## 1. The question

Fix $r\ge2$. An **$r$-graph** $G$ is a finite vertex set $V(G)$ with a set $E(G)$ of
$r$-element subsets, called **edges**. The following definitions are those of the source
[1], with the preprint number first and the journal number second. Throughout,
$1\le k\le r-1$.

- **Connected.** For every division of the vertices into two nonempty parts, some edge
  meets both parts. We say that such an edge **crosses** the division. The source uses the
  word without a definition. This is the usual meaning, and it agrees with Remark 1.17
  (Remark 1.27) there, which says that $1$-tight and connected are the same for graphs with
  an edge.
- **$k$-tight** (Definition 1.4, Definition 1.26, due to Nikiforov [2]). $G$ has an
  edge, and for every proper subset $U$ of $V(G)$ that contains an edge of $G$ there is
  an edge $e$ with $k\le|e\cap U|\le r-1$.
- **$k$-bridge** (Definition 1.5, Definition 1.31). An edge $e$ for which the vertices
  can be divided into parts $A$ and $B$ so that $e$ is the only edge with $|e\cap A|\ge k$
  and $e\cap B\ne\varnothing$. An $r$-graph without a $k$-bridge is **$k$-bridgeless**.
- **$F(H)$.** The family of all $r$-graphs that contain no copy of $H$. A copy is given by
  an injective map of vertices that sends edges to edges. It need not be induced.
- **$k$-tight family** (Definition 1.6, Definition 1.33). A family in which every
  edge-maximal member is $k$-tight.

For $k=1$ and a graph with at least one edge, being $1$-tight is the same as being
connected. If no edge crosses a division, then every edge lies in one of the two parts,
so one part contains an edge and shows that $G$ is not $1$-tight. The other direction is
immediate.

**The conjecture** (Conjecture 1.11 of the preprint, Conjecture 1.36 of the journal
version). Let $H$ be a connected $r$-graph and let $1\le k\le r-1$. Then
$$
H\text{ is }k\text{-bridgeless}\quad\Longleftrightarrow\quad F(H)\text{ is a }k\text{-tight family}.
$$

The direction from left to right is a theorem of the same authors (Theorem 1.10,
Theorem 1.34), and it stands. We refute the direction from right to left.

**What "edge-maximal" means.** We call $G$ **$H$-saturated** if it contains no copy of
$H$, but adding any missing edge on the same vertices creates one. This is how the
source's proofs use the word edge-maximal. The sentence that introduces the word says
more, namely that $G$ contains every $H$-free $r$-graph on the same vertex set.

*Why the counterexample works under both readings.* If $G$ is $H$-free and contains every
$H$-free $r$-graph on its vertex set, then adding a missing edge gives an $r$-graph not
contained in $G$, which must therefore contain $H$, so $G$ is $H$-saturated. Hence a
statement about all $H$-saturated hosts, such as the theorems below, covers the
edge-maximal hosts in either sense.

## 2. The theorems

**Theorem 1 (ten vertices).** Let $L=\{0,1,2,3,4\}$ and $R=\{5,6,7,8,9\}$. Let $H$ be
the $4$-graph on these ten vertices whose edges are the five $4$-subsets of $L$, the five
$4$-subsets of $R$, and the joining edge $j=\{0,1,5,6\}$. Then $H$ is connected and $j$
is a $1$-bridge of $H$, but every $H$-saturated $4$-graph with at least one edge is
$1$-tight, that is, connected.

**Theorem 2 (general case).** Let $r\ge4$ and $1\le k\le r-2$. There is a connected
$r$-graph $H$ on $2r+2$ vertices that has a $k$-bridge, although every $H$-saturated
$r$-graph with at least one edge is $k$-tight.

So $F(H)$ is a $k$-tight family and $H$ is not $k$-bridgeless. The conjecture is false for
every pair $(r,k)$ with $r\ge4$ and $1\le k\le r-2$.

The condition "with at least one edge" needs a word. The definition of $k$-tight requires an
edge, and an $r$-graph on fewer than $r$ vertices has none, although it is edge-maximal. Read
literally, no family $F(H)$ would be $k$-tight, and the source's own theorem would fail. We
therefore leave out hosts with fewer than $r$ vertices, as the source evidently intends. No
other host is excluded. On $r$ or more vertices a single edge does not contain $H$, because
$H$ has several edges, so a saturated host is never empty.

## 3. A worked example

To see what goes wrong with the converse, try to build a disconnected saturated host for
the $H$ of Theorem 1. The natural attempt is to take two separate complete blocks, for
example all $4$-subsets of $L$ and all $4$-subsets of $R$, ten edges in total. This host
is $H$-free, since $H$ has eleven edges.

There are $210$ four-element subsets of the ten vertices, so $200$ are missing. Of these,
$\binom52\binom52=100$ take two vertices from each block, and adding any one of them
gives a copy of $H$. The other $100$ take three vertices from one block and one from the
other. Adding one of those gives no copy of $H$: the new graph again has eleven edges,
so a copy would use all of them, but $H$ has no division crossed by a single edge that is
split three against one. The host is therefore not saturated.

Now extend it to a saturated host on the same ten vertices. No edge taking two vertices
from each block may be added, since that would complete a copy of $H$. So the extension must
contain an edge of the second type, and that edge connects the two blocks.

The proof shows that this happens for every host, not only for complete blocks.

## 4. Proof of Theorem 1

**Step 1. Divisions of $H$ crossed by at most one edge.** Suppose a division separates two
vertices $x,y$ of the block $L$. The edges inside $L$ are obtained by leaving out one
vertex of $L$. Leaving out any of the three vertices other than $x$ and $y$ gives an edge
that contains both $x$ and $y$, so at least three edges cross the division. The same holds
for $R$. Hence a division crossed by at most one edge keeps $L$ together and $R$ together,
and it can only be the division into $L$ and $R$. The edges inside a block do not cross
it. The edge $j=\{0,1,5,6\}$ does, with two vertices on each side.

This proves three facts. Every division is crossed by some edge, so $H$ is connected. The
edge $j$ is a $1$-bridge. And whenever a division is crossed by exactly one edge, that edge
is split **two against two**.

**Step 2. What a disconnected saturated host would force.** Suppose an $H$-saturated
$4$-graph $G$ has an edge but is not connected. Divide its vertices into nonempty parts
$U$ and $W$ that no edge crosses, named so that $U$ contains an edge $a$. Choose three
vertices of $a$ and one vertex $w$ of $W$, and let $f$ be the set of these four vertices.
It crosses the division, so it is not an edge of $G$.

Since $G$ is saturated, adding $f$ creates a copy of $H$, given by an injective map
$\varphi$ from the vertices of $H$ to those of $G$. The copy must use $f$, because $G$
alone contains no copy. So $f=\varphi(e)$ for some edge $e$ of $H$.

Divide the vertices of $H$ according to whether $\varphi$ sends them to $U$ or to $W$.
Every edge of $H$ other than $e$ is sent to an edge of $G$, so it does not cross this
division. The edge $e$ is sent to $f$, so it does cross, and it is split
**three against one**.

**Step 3. Conclusion.** Step 2 gives a division of $H$ crossed by exactly one edge, which
is split three against one. Step 1 says that such an edge is split two against two. This
is a contradiction, so $G$ is connected. $\square$

## 5. The division that a saturated host forces

The second step works for all $r$ and $k$. For an $r$-graph $H$ and a set $A$ of its
vertices write
$$
C(A)=\{e\in E(H):k\le|e\cap A|\le r-1\}.
$$
An edge has at most $r-1$ vertices in $A$ exactly when it has a vertex outside $A$. So $e$
is a $k$-bridge exactly when $C(A)=\{e\}$ for some $A$.

**Lemma 3.** Let $1\le k\le r-1$, let $H$ be an $r$-graph, and let $G$ be an $H$-saturated
$r$-graph that has an edge but is not $k$-tight. Then there are a set $A$ of vertices of $H$
and an edge $e$ of $H$ with
$$
C(A)=\{e\}\qquad\text{and}\qquad|e\cap A|=r-1.
$$

*Proof.* Since $G$ is not $k$-tight, there is a proper subset $U$ of $V(G)$ that contains an
edge $a$ of $G$, while no edge of $G$ has between $k$ and $r-1$ vertices in $U$. Take $r-1$
vertices of $a$ and one vertex outside $U$, and let $f$ be the resulting set. It has $r-1$
vertices in $U$, so it is not an edge of $G$. Adding it creates a copy of $H$ by an
injective map $\varphi$, and $f=\varphi(e)$ for some edge $e$ of $H$. Let $A$ be the set of
vertices that $\varphi$ sends into $U$. Then $|g\cap A|=|\varphi(g)\cap U|$ for every edge
$g$ of $H$. For $g=e$ this number is $r-1$. For $g\ne e$ the set $\varphi(g)$ is an edge of
$G$, so $g$ is not in $C(A)$. $\square$

This is the argument by which the source proves its own direction of the equivalence. There
the conclusion is only that $e$ is a $k$-bridge. We keep the additional information that $e$
has exactly $r-1$ vertices in $A$. So if no $k$-bridge of $H$ has such a split, every $H$-saturated host with an edge is $k$-tight.

The condition of Lemma 3 is necessary for a saturated host that has an edge and is not $k$-tight, but it is not sufficient. Suppose the two
blocks of Theorem 1 are joined by an edge that is split three against one instead. Then the condition holds for $k=1$,
but every saturated host with an edge is still connected. This follows from the companion study OAMD-2026-0003, which
gives the exact condition for $k=1$, $r\ge4$ and connected forbidden hypergraphs without vertices of degree one: a
disconnected saturated host with an edge exists exactly when, for every $j$ from $1$ to $r-1$, some division is crossed by a
single edge that has $j$ vertices on one side and $r-j$ on the other. Here $j=2$ is missing.

## 6. The construction for all $r\ge4$ and $1\le k\le r-2$

Let $P$ and $Q$ be disjoint sets of $r+1$ vertices each, and put $m=\max(k,2)$. Then
$2\le m\le r-2$. The $r$-graph $H$ on $P\cup Q$ has these edges:

- every $r$-subset of $P$,
- every $r$-subset of $P\cup Q$ with fewer than $k$ vertices in $P$,
- one joining edge $j$ with $m$ vertices in $P$ and $r-m$ vertices in $Q$.

The second item includes all $r$-subsets of $Q$, so both blocks $P$ and $Q$ are complete.
For $k=1$ it contains nothing else, and $r=4$, $k=1$ is the example of Theorem 1.

**Step 1. $H$ is connected and $j$ is a $k$-bridge.** Two vertices of the same block lie in
a common edge inside that block. So a division crossed by no edge keeps both blocks
together, and $j$ crosses the division into $P$ and $Q$. Hence $H$ is connected. Next,
$C(P)=\{j\}$: the edges inside $P$ have $r$ vertices in $P$, those of the second kind have
fewer than $k$, and $j$ has $m$, where $k\le m\le r-1$.

**Step 2. No set $A$ is as in Lemma 3.** Suppose that $C(A)=\{f\}$ and $|f\cap A|=r-1$. We
derive a contradiction in every case.

*(a) Each block is contained in $A$ or has fewer than $k$ vertices in $A$.* Let $X$ be a
block with $t$ vertices in $A$, and suppose $k\le t\le r$. If $t\le r-1$, there are at least
two vertices of $X$ outside $A$. Leaving out either one gives an edge inside $X$ with $t$
vertices in $A$. These are two different edges in $C(A)$. If $t=r$, leaving out either of two
vertices of $X\cap A$ gives two different edges with $r-1$ vertices in $A$. Both
contradict $C(A)=\{f\}$.

*(b) Both blocks have fewer than $k$ vertices in $A$.* Let $T=f\cap A$, a set of $r-1$
vertices. It has fewer than $k$ vertices in $P$. At least two vertices of $Q$ lie outside
$A$. Adding either of them to $T$ gives an edge of the second kind with $r-1$ vertices in
$A$. Again $C(A)$ has two different elements.

*(c) $Q$ is contained in $A$ and $P$ has fewer than $k$ vertices in $A$.* If $k=1$, then
$A=Q$, so $f$ has $r-1$ vertices in $Q$ and exactly one in $P$. But the edges of $H$ have
$r$, $0$ or $m=2$ vertices in $P$. If $k\ge2$, choose a vertex $x$ of $P$ outside $A$.
For every $(r-1)$-subset $T$ of $Q$ the set $T\cup\{x\}$ has one vertex in $P$, so it is an
edge, and it has $r-1$ vertices in $A$. There is more than one choice of $T$, a
contradiction.

*(d) $P$ is contained in $A$ and $Q$ has fewer than $k$ vertices in $A$.* If $A=P$, then
$f=j$ by Step 1, and $|j\cap A|=m\le r-2$, a contradiction. Otherwise $Q$ has a vertex $c$ in
$A$, which forces $k\ge2$. Take $k-1$ vertices of $P$, the vertex $c$, and $r-k$ vertices of
$Q$ outside $A$. There are enough of the latter, because more than $r+1-k$ vertices of $Q$ lie
outside $A$. The resulting set has $k-1$ vertices in $P$, so it is an edge. It has exactly
$k$ vertices in $A$, so it is in $C(A)$ and equals $f$. But $f$ has $r-1>k$ vertices in $A$.

*(e) Both blocks are contained in $A$.* Then every edge has $r$ vertices in $A$, and $C(A)$
is empty.

By (a) these cases are exhaustive. By Lemma 3 every $H$-saturated $r$-graph with an edge is
$k$-tight. This proves Theorem 2. $\square$

## 7. A related remark in the source

Remark 7.2 of the preprint, Remark 7.3 of the journal version, concerns the case $k=1$. Let
$\lambda$ be a way to write $r$ as a sum of at least two positive integers
$\lambda_1\ge\dots\ge\lambda_\ell$. The source calls an edge $e$ of $H$ a
**$\lambda$-plateau** if deleting $e$ leaves a disjoint union of hypergraphs
$H_1,\dots,H_\ell$ with $|e\cap V(H_i)|=\lambda_i$ for each $i$. The remark says that a
$1$-bridge is a $\lambda$-plateau for some $\lambda$ with $\lambda_\ell=1$.

In the example of Theorem 1 the edge $j$ is a $1$-bridge. Deleting it leaves exactly two
connected pieces, on $L$ and on $R$, and $j$ has two vertices in each. So the only possible
partition is $\lambda=(2,2)$, and its smallest part is $2$. The remark therefore does not
hold for this example. Deleting a $1$-bridge separates the two parts of a
division that only it crosses, so it is always a $\lambda$-plateau for some $\lambda$. But the
smallest part need not be $1$. The proofs of the source's theorems that we read do not cite
the remark. In particular its partial converse (Theorem 7.1, Theorem 7.6) assumes plateaus
for all relevant partitions, including $(3,1)$ here, and is consistent with our example.

## 8. Which cases remain

| Pair $(r,k)$ | Converse direction | Source |
|---|---|---|
| $r=2$, $k=1$ | true | Corollary 1.12, Corollary 1.37 of [1] |
| $r=3$, $k=1$ | true | short argument below |
| $r\ge4$, $1\le k\le r-2$ | false | Theorem 2 |
| $r\ge3$, $k=r-1$ | not settled here | |

*The case $r=3$, $k=1$.* Let $H$ be a connected $3$-graph on $h$ vertices with at least two
edges and a $1$-bridge $e$. Some division into parts $A$ and $B$ is crossed by $e$ alone, and
we may assume that $e$ has two vertices in $A$ and one in $B$. Let $q$ be the larger of
$|A|$ and $|B|$, so $q<h$. If $q\le2$, then neither part contains an edge and $e$ is the only
edge, which we excluded. So $q\ge3$. Let $G$ consist of two disjoint complete $3$-graphs on
$q$ vertices each. It has edges, it is disconnected, and it is $H$-free because $H$ is
connected and has more than $q$ vertices. A missing edge has two vertices in one block and
one in the other. Map $e$ onto it, with $A$ going into the first of these blocks and $B$ into
the second. All other edges of $H$ lie inside $A$ or inside $B$ and are sent to edges of $G$.
So $G$ is $H$-saturated and not $1$-tight. If $H$ has only one edge, it has only the three
vertices of that edge, because it is connected. Then a host on three or more vertices is $H$-saturated
exactly when it has no edge, and so it is not $1$-tight by definition. $\square$

The source uses disjoint complete blocks too. For Corollary 1.12 (Corollary 1.37) they are the host, as here. For
Theorem 7.1 (Theorem 7.6) it takes a saturated host that contains them. Its blocks have $h-1$ vertices. Here two blocks of $q$
vertices are enough. The authors of [1] write that they hope to return to the case $r=3$ in a later paper. We found none.

For $r=3$ the two possible splits, two against one and one against two, are the same up to
swapping sides. For $r\ge4$ the splits three against one and two against two are really
different, and this is what the counterexample uses.

For $k=r-1$ the method gives nothing, because an edge in $C(A)$ then always has exactly
$r-1$ vertices in $A$.

## 9. What Lean checks

The Lean 4 proof covers the following statements. The line numbers are in the theorem table
of this study.

- The ten-vertex example: eleven edges of size four, connected, the joining edge is a
  $1$-bridge and is the only one, and $\{L,R\}$ is the only division crossed by at most one edge.
- Theorem 1 for hosts on any vertex set.
- Lemma 3 for all $r$ and $k$ with $1\le k\le r-1$ and every forbidden hypergraph.
- Theorem 2 for all $r\ge4$ and $1\le k\le r-2$, and the failure of the conjectured
  equivalence for each such pair, under both readings of edge-maximal. The formal equivalence
  ranges over hosts with at least $r$ vertices, as in Section 2, and being $k$-tight includes
  having an edge. The version for the literal reading says little, because that version already
  fails for simpler hypergraphs, such as two edges that share one vertex (compare Section 11).
- As a check of the formal definition: a hypergraph consisting of a single edge does not refute
  the formal equivalence with ordinary saturation.
- The fact that a saturated host on at least $r$ vertices has an edge, if the forbidden
  hypergraph has at least two edges.
- For Section 7: if every edge of the ten-vertex example except $j$ lies inside or outside a
  vertex set, then that set contains $0$, $2$ or $4$ vertices of $j$, never exactly one.

The following is written only: the comparison with the wording of the source, the equivalence
of $1$-tight and connected for hosts, the counts in the worked
example, the remark after Lemma 3 that its condition is not sufficient, the smaller counterexamples in Section 11, the case $r=3$, $k=1$, and the
consequence of the literal reading noted in Section 11.

## 10. Prior work and credit

The definitions of $k$-bridge and $k$-tight family, the conjecture and the proof of its
forward direction are due to Cooper, Desai and Sahay [1]. For ordinary graphs ($r=2$, $k=1$) and connected $H$ the forward
direction is older. Tuza [5, Proposition 2(b)] proved in 1989, by the same kind of argument, that a connected graph
without a bridge has only connected saturated hosts. The notion of $k$-tightness is due
to Nikiforov [2]. Lemma 3 is a refinement of the argument in [1]. The hypergraph of Theorem 1 is not
new. It is the member $H_{(2,2)}$, with $r=4$ and blocks of five vertices, of a family that Behague
[4, proof of Theorem 3] uses for a different question about saturation numbers. Our examples for
$k=1$ all belong to that family. What we add is the property of their saturated hosts. The survey [3] is an
entry point to the literature on saturated graphs and hypergraphs. The companion study OAMD-2026-0003 determines, for $k=1$, $r\ge4$ and
connected forbidden hypergraphs without vertices of degree one, when a disconnected saturated host exists and how many
vertices it needs.

We found no earlier disproof of the conjecture. Novelty is not established.

## 11. Limits

- We refute only one direction, and only for $r\ge4$ and $1\le k\le r-2$. For $r\ge3$ the case $k=r-1$
  is not settled here.
- The spectral theorems of [1] are not affected.
- Counterexamples with fewer edges exist, and for $k\ge2$ also with fewer vertices. They are given at the end of this section. We do not determine the smallest possible numbers.
- The statement about edge-maximal hosts is meaningful mainly for ordinary saturation. Taken
  literally, the sentence in [1] leaves very few hosts. If $H$ has at least two edges, then every
  single edge is an $H$-free graph, so a host with at least $r$ vertices that contains all
  $H$-free graphs is complete, and complete graphs are $k$-tight. Then $F(H)$ would be
  $k$-tight for every such $H$, which would contradict Corollary 1.12 of [1] for the path with
  two edges. This supports ordinary saturation as the intended meaning.
- We compared the first arXiv version, the only one listed on 25 December 2026, with the
  published article.

**Smaller counterexamples.** An AI session that reviewed this study found them, for all $r\ge4$. For $2\le k\le r-2$, fix
three of $r+1$ vertices and take the three edges that each leave out one of them. For $k=1$, take disjoint sets $P$ and
$Q$ of $r+1$ vertices, the edges $P\setminus\{p_1\}$, $P\setminus\{p_2\}$, $Q\setminus\{q_1\}$ and
$Q\setminus\{q_2\}$, and the joining edge $\{p_1,p_2,q_1,\dots,q_{r-2}\}$. These hypergraphs are connected and have
$k$-bridges, but none is split as in Lemma 3. So every saturated host with an edge is $k$-tight. This is not part of the
theorems of this study, and Lean has not checked it.

*Proof for the three edges.* Let $V$ be the set of the $r+1$ vertices and $E_i=V\setminus\{v_i\}$ for $i=1,2,3$. Any two
of these edges share vertices and together cover $V$, so the hypergraph is connected. Let $A$ be a set of $a$ vertices.
Then $|E_i\cap A|$ is $a-1$ if $v_i$ is in $A$, and $a$ if not. Suppose that $C(A)=\{E_1\}$. Then $|E_1\cap A|$ differs
from $|E_2\cap A|$ and from $|E_3\cap A|$. If $v_1$ is in $A$, then $v_2$ and $v_3$ are not, so $a\le r-1$ and
$|E_2\cap A|=a>|E_1\cap A|\ge k$. Then $E_2$ is in $C(A)$ too, a contradiction. So $v_1$ is not in $A$, but $v_2$ and
$v_3$ are. Now $|E_1\cap A|=a$ lies between $k$ and $r-1$, and $|E_2\cap A|=a-1$ does not, so $a=k$. Hence $E_1$ has
$k\le r-2$ vertices in $A$, not $r-1$. Such a set $A$ exists: take $v_2$, $v_3$ and $k-2$ further vertices other than
$v_1$. By symmetry the same holds for $E_2$ and $E_3$. $\square$

*Proof for the five edges.* Take a division of the vertices that at most one edge crosses. If one of the edges
$P\setminus\{p_1\}$ and $P\setminus\{p_2\}$ crosses it, then the other one and the joining edge do not. These two share
$p_1$ or $p_2$ and together cover $P$, so $P$ lies on one side, a contradiction. So neither of the two edges in $P$ crosses
the division. They share vertices and together cover $P$, so $P$ lies on one side. The same holds for $Q$, because
$r-2\ge2$ puts $q_1$ and $q_2$ into the joining edge. So the division is the one into $P$ and $Q$. Only the joining edge
crosses it, with $2$ vertices on one side and $r-2$ on the other. Neither number is $r-1$. This also shows that the
hypergraph is connected and that the joining edge is a $1$-bridge. $\square$

## 12. References

[1] J. Cooper, D. N. Desai and A. Sahay. *Principal eigenvectors and principal ratios in
hypergraph Turán problems.* [arXiv:2401.10344v1](https://arxiv.org/abs/2401.10344v1), 2024.
Published as *Principal eigenvectors in hypergraph Turán problems*, Electronic Journal of
Linear Algebra 40 (2024), 697–713,
[doi:10.13001/ela.2024.8497](https://doi.org/10.13001/ela.2024.8497).

[2] V. Nikiforov. *Analytic methods for uniform hypergraphs.* Linear Algebra and its
Applications 457 (2014), 455–535. [arXiv:1308.1654](https://arxiv.org/abs/1308.1654).

[3] B. L. Currie, J. R. Faudree, R. J. Faudree and J. R. Schmitt. *A survey of minimum
saturated graphs.* Electronic Journal of Combinatorics, Dynamic Survey DS19, second edition,
2021. [PDF](https://www.combinatorics.org/files/Surveys/ds19/ds19v2-2021.pdf).

[4] N. C. Behague. *Hypergraph saturation irregularities.* Electronic Journal of Combinatorics
25(2) (2018), P2.11. [arXiv:1803.05799](https://arxiv.org/abs/1803.05799).

[5] Z. Tuza. *C4-saturated graphs of minimum size.* Acta Universitatis Carolinae. Mathematica et
Physica 30(2) (1989), 161–167. [dml.cz/dmlcz/701810](http://dml.cz/dmlcz/701810).
