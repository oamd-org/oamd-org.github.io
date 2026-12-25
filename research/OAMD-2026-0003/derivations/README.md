# Sharp orders for disconnected saturated hypergraphs

AI-generated mathematics. No human or peer review. Priority remains uncertain.

## How small can the forbidden hypergraph be?

Fix $r\ge4$. A simple $r$-uniform hypergraph has distinct edges of size
$r$. A copy is an injective map on vertices taking edges to edges.
A host is $H$-saturated if it contains no copy of $H$, but adding any
missing edge creates one. The host must have an edge. Disconnected
means that some nontrivial cut has no crossing edge.

We ask when a connected forbidden hypergraph $H$ without degree-one
vertices can have a disconnected saturated host. Write $m(H)$ for
the least order of such a host, taking infinity if none exists.
Call an edge separating if deleting it disconnects the hypergraph.
The key is how many vertices of a separating edge can lie on each
side of a cut.

For example, take two complete four-uniform blocks of five vertices
and add one edge using two points from each. Removing it disconnects
the hypergraph, yet no split of this edge puts just one point on a
side. No internal edge separates a block. As the argument below
shows, every saturated host with an edge must then be connected.
This example has a separating edge, so it also contradicts one direction
of a published conjecture on tight saturated hypergraphs. The companion
study OAMD-2026-0010 treats that conjecture.

**Theorem.** Fix the order $h>r$ of $H$, where $r\ge4$ and $H$ is a connected simple
$r$-uniform hypergraph without degree-one vertices. Put $s=r+1$, choose the
unique $d$ with $2^{d-1}\le r<2^d$, and write $p=2^{d-2}$. Such a $d$ exists uniquely since powers of two increase strictly without bound. Define
$$
T=ds-\delta,\qquad
\delta=1\ \text{if }r=2p\ \text{or }2p+1,\quad
\delta=0\ \text{otherwise}.
$$
Some such $H$ has finite $m(H)$ exactly when $h\ge T$. At each
feasible order the largest finite $m(H)$ equals $2h-2s$.

For $r=16,17,18$ the first orders are $84,89,95$ respectively.
The corresponding largest minima are $134,142,152$. In particular,
uniformities at or just above a power of two can save a vertex. We will
see that this saving requires a second separating edge.

## The split test

Call a nonempty proper set of vertices a split if exactly one edge
crosses it. Its oriented type is the number of vertices of that edge
in the set. Let $S_j$ collect the sizes of splits of type $j$.

Both sides of a split have at least $s$ vertices. A smaller side of
size below $r$ has no internal edge, forcing a vertex of degree one.
A side of size $r$ has a vertex outside the crossing edge. Connectivity
forces an edge there, and only one internal edge is possible. That
vertex again has degree one. This proves the size restriction.

## The exact minimum from the split sizes

A disconnected saturated host exists exactly when every $S_j$ for
$1\le j<r$ is nonempty. In that case
$$
m(H)=h+\min_{a_j\in S_j}\left(\max_j a_j-\min_j a_j\right).
$$
Indeed, cut a disconnected host into parts of sizes $P,Q$ with no
crossing edge, the first part containing an edge. Thus $P\ge r$ and
$Q\ge1$. Add an edge with $r-1$ vertices in the first part and one
in the second. A new copy uses it. Pulling back the cut gives a
split, so $Q\ge s$. We can now add a crossing edge of each type
separately. The splits obtained satisfy $h-Q\le a_j\le P$.
Their range is at most $P+Q-h$. This half applies the crossing argument
in Cooper, Desai and Sahay's proof of Theorem 1.34 (Theorem 1.10 in the
arXiv version) to every type.

Conversely, take one size for every type. Build disjoint complete
blocks on $\max_j a_j$ and $h-\min_j a_j$ vertices. Each block is
too small for $H$, which is connected. For a missing edge of type $j$,
map the crossing edge of the chosen split onto it and extend the
injections on each side. Every other edge is internal. This proves
the formula. Since all sizes lie in $[s,h-s]$ we obtain
$m(H)\le 2h-2s$ whenever finite.

The idea behind this converse is due to Cooper, Desai and Sahay. Their
Lemma 7.7 and Theorem 7.6 (Lemma 7.2 and Theorem 7.1 in the arXiv version)
place the pieces left by deleting an edge into disjoint complete blocks,
each one vertex smaller than $H$. They use this to show that suitable
$H$ have saturated hosts that are not tight. We choose the block sizes
from the splits, and this gives the exact least order.

## A tree from single-edge deletions

Consider an edge $e$ whose deletion disconnects $H$. Each resulting
component meets $e$, by connectivity. Give each component weight equal
to its number of vertices on $e$. Splits crossed by $e$ are precisely
nontrivial unions of these components. Disregarding orientation, the
available types are the smaller of each nontrivial subset sum and its
complement to $r$.

Assume $m(H)$ finite. Choose an inclusion-minimal family of $k$ edges
covering the $\lfloor r/2\rfloor$ types. Each selected edge owns
at least one type offered by no other selected edge. Group vertices
into bags when they stay together under every separate deletion
of a selected edge. Draw the bipartite incidence graph between the
bags and selected edges. Unselected edges stay inside bags.

## Why the incidence graph is a tree

Start with one bag and introduce the selected deletions successively.
A new edge $e$ lies within one old bag $D$ since it survived every earlier
deletion. For another bag an earlier edge $f$ separates it from $D$ when
$f$ is deleted. Its component in that deletion avoids $e$, so its vertices
stay connected when $e$ is deleted instead. Thus only $D$ splits.

Every component after deleting $e$ meets $e$ in $D$. Replace $D$ by a star
centred on $e$ with one new bag per component. Every earlier edge
incident to $D$ retains all its points there in a single new bag since
it survives deleting $e$. Reattach it once to that bag. The operation
preserves a tree and all earlier edge degrees. In particular the
degree $a_e$ of each selected edge equals the number of its deletion
components, and the incident bags retain their weights.

## Counting types

Every leaf is a bag. Write $L$ for the number of leaves. Each is a
split, hence has size at least $s$. Among degree-two bags let $t$ count
those of size at least $r$ and $q$ the rest. A smaller one contains no
internal edge. Each vertex belongs to both incident edges, since
its degree is at least two. The two edges therefore offer the same
type from this bag. Neither can have degree two since its only type
would then be shared.

Let $b$ count selected edges of degree at least three. Contracting the
$q$ two-edge paths through the smaller bags gives a forest on these $b$
edge nodes, so $q\le\max(0,b-1)$. Let $u$ be the sum of bag degrees
minus two over bags of degree at least three. Put $E=\sum_e(a_e-2)$.
Counting the links of the tree on both sides gives
$$
E+u=L-2,\qquad k=1+\sum_D(\deg D-1)\le1+t+q+2u.
$$
An edge offers at most $2^{a_e-1}-1$ types, by pairing complementary
unions. Write $F(x)=2^{x+1}-2$. For positive integers $x$ and $y$,
$$
F(x+y)-F(x)-F(y)=2(2^x-1)(2^y-1)\ge2.
$$

## The lower bound

Combining the $b$ positive edge excesses saves at least $2q$, and
$F(E+u)\ge F(E)+2u$. Since $F(0)=0$ we conclude
$$
\lfloor r/2\rfloor\le k+\sum_e F(a_e-2)
 \le 1+t+q+2u+F(E)-2q\le2^{L-1}-1+t.
$$
Suppose $h<ds$. As $Ls+tr\le h$ we have $L\le d-1$ and $L+t\le d$,
using $r>d$. The tree has a selected edge, so $L\ge2$.
If $L\le d-2$, then $d\ge4$ and the last bound is at most
$2^{d-3}+1<p$, since $2^{L-1}-1+d-L$ increases for $L\ge2$.
For $d=3$ this case is empty. But at least $p$ types are needed. Thus $L=d-1$ and $t=1$.
Now $h=ds-1$ and at most $p$ types fit, forcing $r=2p$ or $2p+1$.
With a single separating edge, its components are splits of size at
least $s$ and it needs at least $d$ components to offer all oriented types.

## Construction at every order at least ds

Take $d$ disjoint complete blocks of size $s$ and give them weights
$$
1,2,4,\ldots,2^{d-2},\qquad r+1-2^{d-1}.
$$
Put all surplus vertices on the block of weight two in the list of
powers. Add one edge meeting each block in its weight. Each pair in a
block belongs to at least two internal edges, so deleting an internal
edge preserves connectivity. All vertices have degree at least two.

The powers have subset sums from zero through $2^{d-1}-1$. Translating
this interval by the final weight covers the rest through $r$ without
a gap. Every oriented type occurs. The only separating edge is the
added one, so a split of type one must consist of a single block of
weight one. Every such block has size $s$, even when the last weight
is one. Complementation forces size $h-s$ for type $r-1$.
The split test gives $m(H)=2h-2s$.

## Saving one vertex

For $r=2p$ or $2p+1$ take $d-1$ complete satellite blocks of size $s$
and a complete centre of size $r$. This gives $ds-1$ vertices. Add two
edges $e$ and $f$ as follows.

The first edge $e$ meets the first $d-2$ satellites in respectively
$1,2,4,\ldots,p/2$ points and takes the first $r-p+1$ points of
the centre. The second edge $f$ takes $p$ points of the remaining
satellite and the last $r-p$ points of the centre. The two central
sets cover the centre and overlap in $r-2p+1>0$ vertices.

The hypergraph is connected. The centre has just one internal edge
but all its vertices also belong to a connector. Deleting that
internal edge preserves connectivity by the overlap and coverage.
Deleting an internal satellite edge also preserves connectivity by
the pair count above. Thus only $e$ and $f$ can separate the hypergraph.

Deleting $e$ leaves the first satellites separate and the rest
connected. Those satellites supply all types from one to $p-1$.
Deleting $f$ supplies type $p$ by isolating the last satellite.
Complementation covers all oriented types. The only split of type
one is the first satellite, because $p\ge2$ and both central
contributions are at least two. The split test again gives
$m(H)=2h-2s$. This finishes the proof.

## Scope and verification

The motivating question concerns tightness in Cooper, Desai and Sahay,
Electronic Journal of Linear Algebra 40 (2024), Conjecture 1.36.
The split test refines the crossing count and the embedding in that work, as noted above. For ordinary graphs the crossing argument is older: Tuza (1989, Proposition 2(b)) used it to show that a connected graph without a bridge has only connected saturated hosts. For cut edges see Bahmanian and Šajna, Theorem 3.24. For compatible
partitions see Herrmann and Moulton, Section 3, and Huber et al.,
Theorem 4.2. The tree is also a case of a more general theorem of Cunningham, Cheng, and Fleiner and Jordán.
It describes all minimum cuts of a hypergraph by a tree-like hypergraph, and our splits are minimum cuts.
We know it through Chekuri and Xu (Section 4.6). It counts neither types nor sizes, so it gives neither
the threshold nor the maximum. Park (Proposition 2.8) gives the minimum length
of a complete partition of $r$. For $h\ge ds$ the weights on our single
joining edge are exactly the parts produced by O'Shea (Algorithm 2.8,
arXiv version), up to order.
The result here concerns ordinary saturation with fixed vertex set,
noninduced copies and hosts containing an edge.

The accompanying Lean module verifies the threshold, attainment and
universal bound. A host budget means an order at most that budget.
No assertion is made that every larger exact order is possible.
The tree argument is in prose. Lean uses the counting identities.
Priority remains uncertain. Lean checks the formal statements only.

## Prior constructions and the extremal question

Natalie C. Behague's constructions inform both our choice of
forbidden hypergraph and our bound on the host order.

## A forbidden family at equal block sizes

In Hypergraph Saturation Irregularities (2018), proof of Theorem 3,
part (b), Behague takes a complete block of order $k>r$ for each
part of a nontrivial partition of $r$. One edge meets each block
in the prescribed number of points. Set $k=s$ and sort our weights.
The powers of two sum to $2^{d-1}-1$, leaving a part between $1$
and $2^{d-1}$. Repeated parts are allowed. Thus the construction
at $h=ds$ belongs to that family, as does the opening example
with parts $(2,2)$.

At every block count from d through r, complete partitions give
extremal examples in the Theorem 3 family. The accompanying
assessment applies the split test above. Family saturation allows the
forbidden member to depend on the added edge.
Here a single fixed $H$ must work for every missing edge. At exceptional
uniformities $ds$ is one vertex above the threshold.

Behague also joins unequal bases by one edge in the proof of
Theorem 5 (2018, p. 9). Both base orders there exceed the
uniformity by at least two. Here, when one block takes the surplus,
the others exceed the uniformity by just one.

## Packing blocks for one forbidden hypergraph

Behague's thesis, Topics in Extremal and Probabilistic Combinatorics
(2020), Proposition 1.9, treats $r$ complete blocks, of possibly
different orders, joined by an edge that meets each once. Its proof gives
disconnected saturated hosts for this single forbidden hypergraph.
With $r-1$ blocks of order $s$ and one larger block, it already
yields finite $m(H)$ at every $h>rs$. We adapt the packing argument
to equal sizes $s$, which covers $h=rs$.
Take two disjoint complete components of order $(r-1)s$ each. Neither
can contain the connected $H$ of order $h=rs$. Every missing edge
has $j$ points on one side and $r-j$ on the other, both counts
between $1$ and $r-1$. Give each point its own disjoint block of
size $s$ on its side. This creates the required copy.

This proves $m(H)\le 2h-2s$ for that example. The packing alone
does not establish minimality. The equal-block example using the
powers of two has order $ds$, and the example with one joining
vertex per block has order $rs$.
These constructions do not give the general lower bound on
$h$, the saving at $ds-1$, or the maximum finite minimum at every
feasible order. Priority remains uncertain.

## References

- J. Cooper, D. N. Desai and A. Sahay, Principal eigenvectors in hypergraph Turán problems, Electronic Journal of Linear Algebra 40 (2024), 697–713, doi:10.13001/ela.2024.8497. Earlier version: arXiv:2401.10344.
- N. C. Behague, Hypergraph saturation irregularities, Electronic Journal of Combinatorics 25(2) (2018), P2.11.
- N. C. Behague, Topics in Extremal and Probabilistic Combinatorics, PhD thesis, Queen Mary University of London, 2020.
- M. A. Bahmanian and M. Šajna, Connection and separation in hypergraphs, Theory and Applications of Graphs 2(2) (2015), Article 5. We cite Theorem 3.24 of the arXiv version, arXiv:1504.04274.
- S. Herrmann and V. Moulton, Computing the blocks of a quasi-median graph, Discrete Applied Mathematics 179 (2014), 129–138, arXiv:1206.6135.
- K. T. Huber, V. Moulton, C. Semple and T. Wu, Representing partitions on trees, SIAM Journal on Discrete Mathematics 28(3) (2014), 1152–1172. We cite Theorem 4.2 of the arXiv version, arXiv:1405.2225v1.
- C. Chekuri and C. Xu, Computing minimum cuts in hypergraphs, preprint, 2016, [arXiv:1607.08682](https://arxiv.org/abs/1607.08682). We cite Section 4.6 of version 3 (2017). It builds on three papers that we did not open: W. H. Cunningham, Decomposition of submodular functions, Combinatorica 3 (1983), 53–68; E. Cheng, Edge-augmentation of hypergraphs, Mathematical Programming 84 (1999), 443–465; T. Fleiner and T. Jordán, Coverings and structure of crossing families, Mathematical Programming 84 (1999), 505–518.
- S. Park, Complete partitions, The Fibonacci Quarterly 36 (1998), 354–360.
- E. O'Shea, M-partitions: optimal partitions of weight for one scale pan, Discrete Mathematics 289 (2004), 81–93. We cite Algorithm 2.8 of the arXiv version, arXiv:math/0311230.
- Z. Tuza, C4-saturated graphs of minimum size, Acta Universitatis Carolinae. Mathematica et Physica 30(2) (1989), 161–167, [dml.cz/dmlcz/701810](http://dml.cz/dmlcz/701810).
