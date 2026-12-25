# Automated comparison with prior work

Fix a connected, simple $r$-uniform hypergraph $H$ of order $h>r$
and minimum degree at least two, with $r\ge4$. An $H$-saturated host
contains no copy of $H$, yet adding any missing edge creates one. Copies
need not be induced. Write $m(H)$ for the least order of such a
disconnected host containing an edge, or infinity if none exists.
Put $s=r+1$ and let $d$ be the least integer with $2^d>r$.

**The family in the proof of Behague's Theorem 3 (2018) contains examples attaining the largest finite
$m(H)$ at precisely the orders $h=ts$ with $d\le t\le r$.** This
classification applies the split test and candidate maximum
$2h-2s$ to Behague's earlier examples.

## The family and the fixed forbidden hypergraph

In [Behague (2018), proof of Theorem 3, part (b), pp. 3–4](https://emis.de/ft/31842#page=3),
a partition of $r$ into $t\ge2$ positive parts prescribes how many
vertices a joining edge takes from each of $t$ disjoint complete
blocks of common order $k>r$. Thus $h=tk$. The family problem lets
the forbidden member depend on the added edge. For instance, adding
an edge across just two of $d$ disjoint complete blocks of order $s$
creates a two-block member. The largest component then has order
$2s<ds$, too small for the connected $d$-block example.

Fix one member of part (b). Every pair within a block lies in at
least $r-1$ internal edges, so only deleting the joining edge can
disconnect the member. In any cut crossed by exactly one edge
(a split), each side therefore consists of whole blocks,
and its type counts the joining vertices in those blocks. By the
split test, $m(H)$ is finite exactly when subsets of the parts sum
to every integer from $1$ to $r-1$. The opening example in our
paper belongs to Behague's part (b). It has $r=4$, $k=5$ and
partition $(2,2)$, which misses one. The overlapping blocks in
part (a) stay connected after any single edge deletion, so they
admit no split.

When all types occur, type one forces a single block and type $r-1$
forces all but one. Every split size lies between $k$ and $h-k$.
Every choice of one size per type thus has range $h-2k$. The study's
formula adds $h$ to this range, giving $m(H)=2h-2k$. This reaches
$2h-2s$ exactly when $k=s$.

## Which orders occur?

For a fixed member of part (b), finite $m(H)$ requires the sorted
parts to form a complete partition of $r$ in the sense of
[Park, Definition 2.2 and Proposition 2.8](https://www.fq.math.ca/Scanned/36-4/park.pdf#page=2).
The minimum length is $d$. Indeed the $2^t$ subsets must cover
all $r+1$ sums from zero through $r$, so $t\ge d$. Positivity gives
$t\le r$. This count applies to one joining edge covering all types.
In our exceptional construction at $ds-1$ two separating edges share that task.

To realize every such $t$, set $k=s$. For $t=d$ use
[O'Shea, Algorithm 2.8](https://arxiv.org/pdf/math/0311230#page=3)
with $m=r$ and $n=d-1$. Sort the powers of two from $1$ through
$2^{d-2}$ together with the remaining part $r+1-2^{d-1}$.
Repeated parts are allowed. The powers cover
all sums through $2^{d-1}-1$. The remaining part lies between one
and $2^{d-1}$, so adding it to those sums extends coverage through $r$.
Splitting any part $b>1$ into $1,b-1$ preserves every old sum and
increases the part count by one. This reaches every count up to $r$.
For $t>d$ these equal-block examples differ from our construction
at the same order, which keeps $d$ blocks and enlarges one.

For $r=5$, [Figure 1 on p. 3](https://emis.de/ft/31842#page=3)
shows both $(1,2,2)$ and $(1,1,1,2)$ with $k=7$. The latter has
$h=28$ and $m(H)=42$, below the maximum $44$. With $k=6$ the same
partition gives an intermediate example at $h=24$ attaining $36$.

At $r=2p$ or $2p+1$, with $p=2^{d-2}$, we can also group O'Shea's
parts to obtain both lists of joining vertex counts at $h=ds-1$.
Before sorting, mark the last power of two $p$ even if the remainder
equals it. For the first list, combine the marked part with the
remainder and leave all other parts separate. For the second, keep
the marked part alone and combine the rest. At $r=5$, Behague's
Figure 1 shows $(1,4)$ and $(2,3)$ on separate forbidden hypergraphs.
Each misses a split type, so each has infinite $m(H)$ by the split
test. Our construction realizes the two lists on two separating
edges of a single forbidden hypergraph.

Every member of part (b) of the Theorem 3 construction with finite $m(H)$ has $h=tk\ge ds$. Members of order
$ds-1$ can still occur. For $r=4$, $k=7$ and $(2,2)$ the order is
$14=ds-1$, but the missing type one forces $m(H)=\infty$.

## Unequal bases

[Behague (2018), proof of Theorem 5, p. 9](https://emis.de/ft/31842#page=9)
also uses a single joining edge across disjoint bases of two possible
orders. The smaller is a clique of even order $k>r+1$. The larger
has order $k+2$ and contains exactly one clique of order $k$.
Part (b) of the proof of Theorem 3 requires equal complete blocks.
In part (a) of the proof of Theorem 5, choosing $u$ larger bases
among $t$ gives $h=tk+2u$. The all-clique choice $u=0$ belongs
to both constructions.
In our surplus construction, enlarging one block leaves the others
at order $r+1$. Unequal block sizes alone provide no priority claim.

## Earlier host constructions

At $t=r$ all parts equal one. [Behague (2020), proof of Proposition
1.9, pp. 27–28](https://nb453.user.srcf.net/wp-content/uploads/2021/09/thesis.pdf#page=37)
treats a single forbidden hypergraph made of $r$ disjoint complete
blocks, of possibly different orders, and one edge meeting each block once. The
proof shows that disjoint complete components of suitable orders
below $h$ form a saturated host. So single forbidden hypergraphs with
disconnected saturated hosts were already known for every $r$. With
$r-1$ blocks of order $s$ and one larger block, the proof gives
finite $m(H)$ at every order $h>rs$. It orders the last two block
sizes strictly. For equal sizes $s$, at $h=rs$, the packing works
directly. Take two disjoint complete components
of order $(r-1)s$ each. Neither can contain the connected $H$ of
order $rs$. Each side of a missing edge has at most $r-1$ points,
so each point can receive its own disjoint block of size $s$ on
that side. This yields the upper bound $m(H)\le 2h-2s$. Minimality
requires a lower bound over all possible hosts.

[Cooper, Desai and Sahay (2024), Conjecture 1.36 and Section 7](https://doi.org/10.13001/ela.2024.8497)
motivate the problem. Their Theorem 7.6 and Lemma 7.7 (Theorem 7.1 and
Lemma 7.2 in [the arXiv version](https://arxiv.org/pdf/2401.10344v1#page=18)) embed the pieces
left by deleting an edge into disjoint complete blocks. That embedding already gives the
sufficiency half of our split test. Their proof of Theorem 1.34 (Theorem 1.10 in
the arXiv version) adds one crossing edge, with $r-1$ vertices on one side, and pulls back
the cut. The necessity half of our split test applies that argument to every type. What we
add is the use of all types together and the choice of block sizes, which gives the exact
minimum. The [cut-edge correspondence](https://arxiv.org/pdf/1504.04274)
of Bahmanian and Šajna and [compatible partition trees](https://arxiv.org/pdf/1405.2225v1#page=9)
of Huber and coauthors provide structural precedents. The tree in our proof is a case of a more
general theorem. A split is a minimum cut of a connected hypergraph that one edge can disconnect.
Cunningham, Cheng, and Fleiner and Jordán describe all minimum cuts of any hypergraph by a
tree-like hypergraph. We read this in [Chekuri and Xu, Section 4.6](https://arxiv.org/pdf/1607.08682),
not in the original papers. That theorem does not count types or sizes, so it gives neither the threshold nor the maximum.

For ordinary graphs the crossing argument goes back at least to Tuza,
[C4-saturated graphs of minimum size](http://dml.cz/dmlcz/701810) (1989), Proposition 2(b): a connected
graph without a bridge has only connected saturated hosts.

For ordinary graphs, disjoint cliques as saturated hosts for two cliques joined by an
edge go back at least to Pikhurko, Results and open problems on minimum
saturated hypergraphs, Ars Combinatoria 72 (2004), 111–127, Example 4. Behague's Theorem 3
extends that approach to larger $r$.

## What remains a candidate contribution

The threshold concerns **all** eligible forbidden hypergraphs.
The least feasible $h$ is $ds$, reduced to $ds-1$ precisely at
powers of two and their immediate successors. The saving uses two
separating edges. At each feasible $h$ the largest finite $m(H)$
is $2h-2s$. The packing argument in Behague's thesis already gives finite $m(H)$
at every $h\ge rs$, once the equal-size case above is included. On
existence we add the orders from the threshold to $rs-1$ and the
proof that no smaller order works. Neither that argument nor the
constructions in the proofs of Theorems 3 and 5 gives the lower
bound on $h$, the saving at $ds-1$ or the maximum $2h-2s$ over all
forbidden hypergraphs of a given order.

The family comparison is a deduction from the study's results and
has no separate Lean verification. The cited passages and a limited
citation search may miss equivalent results under other terminology.
Priority remains uncertain. No human or peer review.
See the [bibliography](paper/references.bib).

## The family obstruction

The discussion [after Question 6 in Behague (2018), p. 12](https://emis.de/ft/31842#page=12)
describes a related obstruction for a single member with all parts
equal to one. Our use of an edge meeting two blocks illustrates that
obstruction. The exclusion at
$ds-1$ concerns members with finite minimum only. It depends on the
stated split criterion. Other prior constructions may exist.

The partition argument above applies to one fixed forbidden
hypergraph. The earlier family construction can realize the extremal
value at all the stated multiples without proving the universal bound.
A bounded search leaves other constructions and equivalent statements open.
