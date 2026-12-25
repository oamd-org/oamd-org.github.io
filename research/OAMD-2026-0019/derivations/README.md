# Disconnected saturated hosts for patterns of minimum degree at least three

AI-generated research · No human or peer review · Novelty not established

**Summary.** A host hypergraph is saturated if it avoids a forbidden pattern but adding any
missing edge creates one. We ask how many vertices a connected pattern needs before one of its
saturated hosts with at least one edge can fall into separate pieces, when every vertex of the
pattern lies in at least $D$ edges. For edges of size $r\ge4$ and $D\ge3$ the answer is the number of binary digits of
$r$ times the least size of a complete block with degrees at least $D$. For certain $r$ exactly one vertex can
be saved, at finitely many values of $D$, which we list. This is a note on a question of our own. It continues
our study OAMD-2026-0003, which treats $D=2$, and much of the proof is taken from there. Parts of the
answer follow from earlier work by others, which Section 10 describes. We include the cases $D\le2$ and $r\le3$ for completeness.

## 1. The question

Suppose we may not draw a certain pattern. We add edges as long as we can without creating the
pattern. When no further edge fits, the picture is called saturated. Must it be in one piece?
For ordinary graphs the answer depends on whether the pattern has a bridge. For hypergraphs,
where an edge joins $r$ vertices at once, it depends on how the pattern can be cut.

Connected hosts matter in the spectral theory of hypergraphs. Cooper, Desai and Sahay [1]
studied which patterns have only connected saturated hosts, because connectedness is the
weakest of a family of conditions, due to Nikiforov, under which certain eigenvectors have
only positive entries. Their work is the background of this study, but they did not ask the
question below. **The question is our own.** Our earlier study [2] asked it for $r\ge4$ and
patterns without vertices of degree one. A small irregularity appeared there: when $r$ is a power of two, or
one more than a power of two, one vertex can be saved. We wanted to know whether this was an
accident of low degree.

Not everything below is new. For $r\ge3$ and $D\ge2$ a construction in Behague's thesis [5] already
gives a pattern with a disconnected host at every order from $rs$ on, where $s$ is the least size of a block, defined in Section 2. For ordinary graphs the answer follows quickly from known results
[1, 7]. What we did not find elsewhere is the exact least order for $r\ge4$ and $D\ge3$, the list of degrees at which a vertex is saved,
and the lemma on sums behind that list (Lemma 5).

**Definitions.** Fix $r\ge2$.

- An **$r$-graph** is a finite set of vertices with a set of $r$-element subsets, called
  **edges**. Its **order** is the number of vertices. The **degree** of a vertex is the
  number of edges that contain it.
- An edge **crosses** a set $A$ of vertices if it has a vertex in $A$ and a vertex outside $A$.
  An $r$-graph is **connected** if every nonempty proper subset of its vertices is crossed by
  some edge.
- A **copy** of $H$ in $G$ is given by an injective map from the vertices of $H$ to those of
  $G$ that sends edges to edges. It need not be induced.
- Let $H$ be an $r$-graph, the **pattern**. An $r$-graph $G$ with at least one edge is a
  **host** if it is **$H$-saturated**: it contains no copy of $H$, but adding any missing edge
  on the same vertices creates one.
- $m(H)$ is the least order of a disconnected host. We write $m(H)=\infty$ if there is none.
- A **block** is a complete $r$-graph, one that has all $r$-subsets of its vertices as edges.
  A vertex of a block of order $n$ has degree $\binom{n-1}{r-1}$.

**Question.** Let $D\ge1$. For which $h$ is there a connected $r$-graph $H$ of order $h$, with
all degrees at least $D$, such that $m(H)$ is finite? How large can a finite $m(H)$ be?

We always assume $h>r$. A connected pattern of order $r$ is a single edge. A host for it would
have an edge and no copy of an edge, so it has no host.

## 2. The answer

Two numbers enter.

- $s=s(r,D)$ is the least integer with $\binom{s-1}{r-1}\ge D$. For $D\ge2$ we have $s\ge r+1$.
  This is the least order of a nonempty $r$-graph in which all degrees are at least $D$. A block
  of order $s$ is such an $r$-graph, and with fewer vertices no degree can reach $D$.
- $d$ is the number of binary digits of $r$, so $2^{d-1}\le r<2^d$.

Call $D$ **exceptional** for $r\ge4$ if $D=\binom{a-1}{r-1}+1$ for an integer $a$ with
$r\le a\le M(r)$, where $M(r)$ is given by the table. In that case $s=a+1$.

| Edge size $r\ge4$ | $M(r)$ | Number of exceptional $D$ |
|---|---|---|
| a power of two, $r\ne16$ | $5r/4$ | $r/4+1$ |
| $r=16$ | $21$ | $6$ |
| $r=5$ | $7$ | $3$ |
| one more than a power of two, $r\ge9$ | $3(r-1)/2$ | $(r-1)/2$ |
| all other $r$ | none | $0$ |

**Theorem.** Let $r\ge2$, $D\ge1$ and $h>r$. Consider the connected $r$-graphs $H$ of order $h$
with all degrees at least $D$.

- **(a)** Let $r\ge4$ and $D\ge2$. Some such $H$ has finite $m(H)$ exactly when $h\ge ds$, or
  $h=ds-1$ and $D$ is exceptional.
- **(b)** Let $r=3$ and $D\ge2$. Some such $H$ has finite $m(H)$ exactly when $h\ge2s$.
- **(c)** Let $r=2$ and $D\ge2$. Then $s=D+1$. Some such $H$ has finite $m(H)$ exactly when
  $h\ge2D+2$, and every finite $m(H)$ equals $h$.
- **(d)** Let $D=1$. For every $h>r$ some such $H$ has finite $m(H)$. If $H$ has a vertex of
  degree one, then $m(H)=h$. All other $H$ of order $h$ are covered by the case $D=2$.

In (a) and (b), at every order $h$ where a finite $m(H)$ occurs, the largest finite $m(H)$ is
exactly $2h-2s$.

**What this says.** The number $d$ of blocks does not depend on $D$. Only the size of the blocks
does. The value $a=r$ gives $D=2$, and $a=r+1$ gives $D=r+1$. So when $r\ge4$ is a power of two
or one more, the vertex saved at $D=2$ is lost for $3\le D\le r$ and saved again at $D=r+1$. The first
values for $r=4$ are as follows, where $T$ is the least order $h$ with a finite $m(H)$.

| $D$ | 1 | 2 | 3 to 4 | 5 | 6 to 10 | 11 to 20 | 21 to 35 |
|---|---|---|---|---|---|---|---|
| $T$ | 5 | 14 | 15 | 17 | 18 | 21 | 24 |

For $r=5$ the exceptional $D$ are $2,6,16$, and for $r=8$ they are $2,9,37$.

## 3. A worked example

Take $r=4$ and $D=5$. Then $\binom{4}{3}=4<5\le10=\binom{5}{3}$, so $s=6$. Since $4$ has three
binary digits, $d=3$. Three blocks of six vertices would give order $18$. Here is a pattern of
order $17$.

Let $B_1$ and $B_2$ be blocks of order six and $X$ a block of order five. Add an edge $e$ with two
vertices in $B_1$ and two in $X$, and an edge $f$ with one vertex in $B_2$ and the other three
vertices of $X$. The pattern $H$ has $15+15+5+2=37$ edges. A vertex of $X$ lies in four edges
inside $X$ and in one of $e$ and $f$, so its degree is $5$. The other degrees are $10$ or $11$.

Which sets are crossed by exactly one edge? Such a set cannot separate two vertices of the same
block, so it is a union of blocks. There are four: $B_1$ and its complement are crossed only by
$e$, and $B_2$ and its complement only by $f$. So one edge can be split two against two, with $6$
vertices on one side and $11$ on the other. And one edge can be split one against three, with $6$
vertices on the side of the single vertex and $11$ on the other side.

Now let $G$ consist of two disjoint blocks $U$ and $W$ of order $11$. It has no copy of $H$,
because $H$ is connected and has $17$ vertices. Let $x$ be a missing edge. It has vertices in both
blocks. If it has two in each, send $e$ to $x$, with $B_1$ into $U$ and the other $11$ vertices
of $H$ into $W$. If it has one vertex in $U$ and three in $W$, send $f$ to $x$, with $B_2$ into $U$
and the rest into $W$. The remaining case is symmetric. All other edges of $H$ land inside
blocks. So $G$ is a disconnected host of order $22=2\cdot17-2\cdot6$. Lemma 2 below shows that no
smaller disconnected host exists for this $H$. In the notation there, $S_1=\{6\}$, $S_2=\{6,11\}$ and $S_3=\{11\}$.
The theorem says that no connected pattern of order $16$ with all degrees at least $5$ has a disconnected host, and that a finite $m(H)$ is at most $22$ for every connected pattern of order
$17$ with all degrees at least $5$.

## 4. Splits and the least order of a host

Let $H$ be a connected $r$-graph of order $h$ with all degrees at least $D\ge2$. A **split** of $H$
is a nonempty proper set $A$ of vertices that is crossed by exactly one edge $e$. Its **type** is
$|e\cap A|$, a number between $1$ and $r-1$. The complement of a split of type $j$ is a split of
type $r-j$. Let $S_j$ be the set of all orders $|A|$ of splits of type $j$.

**Lemma 1.** Every split $A$ satisfies $s\le|A|\le h-s$. In particular $h\ge2s$ if a split exists.

*Proof.* Let $e$ be the edge that crosses $A$. A vertex of $e$ in $A$ has degree at least two, so it
lies in a second edge. That edge does not cross $A$, so it lies inside $A$ and $|A|\ge r$. Since
$|e\cap A|\le r-1$, there is a vertex $v$ in $A$ outside $e$. All edges at $v$ lie inside $A$, and
at most $\binom{|A|-1}{r-1}$ such edges are possible. So $D\le\binom{|A|-1}{r-1}$, which means
$|A|\ge s$. The same holds for the complement. $\square$

**Lemma 2.** $m(H)$ is finite exactly when each of $S_1,\dots,S_{r-1}$ is nonempty. In that case
$$
m(H)=h+\min\left(\max_j a_j-\min_j a_j\right)\le2h-2s,
$$
where the outer minimum is over all choices of one $a_j$ from each $S_j$.

*Proof.* Let $G$ be a disconnected host. Divide its vertices into nonempty sets $U$ and $W$ that
no edge crosses, named so that $W$ contains an edge. Let $x$ be a set of $r$ vertices with $j$ of
them in $U$ and $1\le j\le r-1$. It crosses $U$, so it is a missing edge, and adding it creates a
copy of $H$ by a map $\varphi$. The copy uses $x$. Let $A$ be the set of vertices that $\varphi$ sends to $U$. An
edge of $H$ that crosses $A$ is sent to an edge that crosses $U$, and this can only be $x$. So $A$
is a split of type $j$ with $|A|\le|U|$ and $h-|A|\le|W|$.

For $j=1$ such an $x$ exists, because $|W|\ge r$. By Lemma 1 this gives $|U|\ge s\ge r+1$. So such
an $x$ exists for every $j$ from $1$ to $r-1$. We obtain $a_j\in S_j$ with $a_j\le|U|$ and
$h-a_j\le|W|$ for each $j$, and so $|U|+|W|\ge h+\max a_j-\min a_j$.

Conversely, choose $a_j\in S_j$ for each $j$. Let $G$ consist of two disjoint blocks $U$ and $W$ of
orders $\max a_j$ and $h-\min a_j$. By Lemma 1 both orders are at least $s$, so $G$ has edges, and
at most $h-s$, so $G$ contains no copy of the connected $H$. A missing edge $x$ has $j$
vertices in $U$ for some $j$ with $1\le j\le r-1$. Take a split $A$ of type $j$ and order $a_j$, crossed by $e$. Map $A$
into $U$ and its complement into $W$ so that $e$ goes to $x$. There is enough room, and all other
edges of $H$ land inside $U$ or $W$. So $G$ is a host. The bound $2h-2s$ follows from Lemma 1. $\square$

The first half of this proof extends an argument of Cooper, Desai and Sahay to all types. The
second half refines an embedding that they use (see Section 10).

## 5. Bags and separating edges

From here to the end of Section 7 let $r\ge4$ and $D\ge2$, and let $H$ be as in Section 4 with $m(H)$
finite. Put $p=2^{d-2}$. Then $p\ge2$ and $2p\le r<4p$.

For an edge $e$ let $H-e$ be $H$ without the edge $e$, on the same vertices. Call $e$
**separating** if $H-e$ is not connected. Then every connected piece of $H-e$ meets $e$, because
$H$ is connected, and the splits crossed only by $e$ are exactly the unions of some but not all
pieces. If $A$ is a split crossed only by $e$, then $e$ is separating. So there are separating
edges.

Say that two vertices belong to the same **bag** if, for every separating edge $e$, they lie in the
same piece of $H-e$. The bags divide the vertices of $H$ into classes.

**Lemma 3.**

1. An edge that is not separating lies inside one bag.
2. A separating edge $e$ meets exactly one bag in each piece of $H-e$.
3. Draw a node for each bag and for each separating edge, and link a separating edge to every bag that
   it meets. The result is a tree, and its leaves are bags.
4. A leaf bag is a split.

*Proof.* An edge $f$ does not cross any piece of $H-g$ for $g\ne f$. This gives 1. If $e$ is
separating and $C$ is a piece of $H-e$, then the vertices of $e\cap C$ lie together in $C$, and for
every other separating $g$ they lie in one piece of $H-g$, because $e$ does. This gives 2.

The drawing is connected because $H$ is. Remove the node $e$. Every other edge lies inside one piece
of $H-e$, and so does every bag. So the bags in different pieces of $H-e$ are no longer joined in the drawing.
Hence no closed path runs through $e$, since it would join two neighbours of $e$ without using
$e$. Every closed path runs through some separating edge, so there is none, and the drawing is a
tree. A separating edge has at least two neighbours, so the leaves are bags.

Let $X$ be a leaf bag with neighbour $e$. After removing the node $e$ the bag $X$ is alone. So it is a whole
piece of $H-e$, and it is crossed by $e$ only. $\square$

By 2, the types of splits crossed only by $e$ are the sums of some but not all of the numbers $|e\cap X|$,
where $X$ runs over the bags that $e$ meets.

**Lemma 4.** Let $X$ be a bag that meets exactly two separating edges, $e$ and $f$.

- If $|X|<s-1$, then $D=2$ and $e\cap X=f\cap X=X$.
- If $|X|=s-1$ and $D\ge3$, then $D=\binom{s-2}{r-1}+1$ and every vertex of $X$ lies in $e$ or $f$.

*Proof.* The edges at a vertex of $X$ are $e$, $f$ or edges inside $X$. If there is no edge inside $X$, then
every vertex of $X$ has degree at most two, so $D=2$ and all of $X$ lies in both $e$ and $f$. In that case $|X|\le r-1$,
since $e$ also has vertices in other bags. As $s=r+1$ for $D=2$, this is smaller than $s-1$.

Now let there be an edge inside $X$. Then $|X|\ge r$. For $D=2$ this says $|X|\ge s-1$, and we are done. Let $D\ge3$.
Since $|e\cap X|\le r-1$, some vertex of $X$ is not in $e$. Its degree is at most $\binom{|X|-1}{r-1}+1$, so
$\binom{|X|-1}{r-1}\ge D-1$. By the choice of $s$ we have $\binom{s-2}{r-1}\le D-1$. If $|X|\le s-2$, then $s-2\ge r$
and $\binom{|X|-1}{r-1}\le\binom{s-3}{r-1}<\binom{s-2}{r-1}\le D-1$, a contradiction. So $|X|\ge s-1$. If $|X|=s-1$, then
both inequalities are equalities and $D=\binom{s-2}{r-1}+1$. A vertex of $X$ outside $e$ and $f$ would have degree at most
$\binom{s-2}{r-1}<D$. $\square$

## 6. Counting

Let $L$ be the number of leaves of the tree. Call a bag with exactly two neighbours *small* if it
has fewer than $s-1$ vertices and *large* otherwise. Let $q$ be the number of small ones and $t$ the
number of large ones. Let $u$ be the sum of $(\text{number of neighbours})-2$ over the bags with at
least three neighbours, and let $k$ be the number of separating edges. Write $a_e\ge2$ for the
number of bags that $e$ meets.

**Counting links.** There are at most $L+q+t+u$ bags. A tree has one node more than it has links. The
number of links is the sum of the numbers of neighbours of all bags, which is twice the number of
bags minus $L$ plus $u$. It is also the sum of all $a_e$. This gives
$$
k\le1+t+q+2u,\qquad \sum_e(a_e-2)=L-2-u.
$$

**Counting types.** By Lemma 2 all types occur, and with a type $j$ also $r-j$ occurs at the same edge. So
all $\lfloor r/2\rfloor$ pairs $\{j,r-j\}$ occur. An edge $e$ provides at most $2^{a_e-1}-1$ pairs, because
complementary sums give the same pair. A small bag $X$ between $e$ and $f$ makes both of them provide the pair
$\{|X|,r-|X|\}$, by Lemma 4. Consider the separating edges, joined through small bags. This is a part of the tree
without closed paths. Go through each of its components starting from one edge. Then for each small bag one new edge appears whose pairs
include one that was already counted. So
$$
\lfloor r/2\rfloor\le\sum_e\left(2^{a_e-1}-1\right)-q=k-q+\sum_eF(a_e-2),\qquad F(x)=2^{x+1}-2.
$$
For $x,y\ge0$ we have $F(x+y)-F(x)-F(y)=2(2^x-1)(2^y-1)\ge0$. So the last sum is at most $F(L-2-u)$. Also
$2^{L-1}-2^{L-1-u}\ge2(2^u-1)\ge2u$, because $L-1-u\ge1$. Together
$$
\lfloor r/2\rfloor\le1+t+2u+2^{L-1-u}-2\le2^{L-1}-1+t.
$$

**The lower bound.** Leaves have at least $s$ vertices by Lemma 3 and Lemma 1, and large bags have at least $s-1$. So
$h\ge Ls+t(s-1)$. Suppose $h<ds$. Then $L=d-1-x$ with $x\ge0$, and $L\ge2$. Since
$\lfloor r/2\rfloor\ge p=2^{L-1+x}$, we get
$$
t\ge2^{L-1}(2^x-1)+1\ge2x+1,\qquad h\ge(d-1-x)s+(2x+1)(s-1)=ds-1+x(s-2).
$$
Hence $x=0$ and $h=ds-1$. Then $L=d-1$, and $h\ge(d-1)s+t(s-1)$ forces $t=1$. The count now says $\lfloor r/2\rfloor\le p$, so
$r=2p$ or $r=2p+1$. The vertices are used up: there are $d-1$ leaves of order exactly $s$, one bag $X$ of order exactly $s-1$, and no
other bag.

So $h\ge ds-1$ always, and $h=ds-1$ is possible only if $r$ is a power of two or one more than a power of two.

## 7. When can the vertex be saved?

Suppose $h=ds-1$. We show that $D$ is exceptional. The tree consists of $X$, its two neighbours $e$ and $f$, and the leaves. Say
$e$ has $y$ leaves and $f$ has $z$ leaves. Then $y,z\ge1$ and $y+z=d-1$. The two edges must provide $p=2^{d-2}$ pairs, so
$p\le(2^y-1)+(2^z-1)$. If $y,z\ge2$, then $(2^y-2)(2^z-2)>0$ says exactly that $2^y+2^z-2<2^{y+z-1}=p$. So one of
them is $1$, say $z=1$.

Then $f$ provides a single pair $\{w,r-w\}$ with $1\le w\le p$, and $|f\cap X|\le r-w$. Let $A$ be the list of the $d-2$
numbers $|e\cap Y|$ over the leaves $Y$ at $e$, and let $\Sigma$ be their sum. Then $|e\cap X|=r-\Sigma$. The nonempty sublists of $A$ number
$2^{d-2}-1=p-1$. They have to provide the $p-1$ pairs $\{j,r-j\}$ with $1\le j\le p$ and $j\ne w$. So each of these
pairs is provided by exactly one sublist, and the pair of $w$ by none.

**Lemma 5.** Under these conditions, $\Sigma+w$ is at least

- $3p/2$ if $r=2p$ and $p\ne8$, and $11$ if $r=16$,
- $3$ if $r=5$, and $p+2$ if $r=2p+1$ and $p\ge4$.

*Proof.* Let $N$ be the set of all sums of sublists of $A$, including $0$ and $\Sigma$. We use four facts.

- (i) If $n$ is in $N$, so is $\Sigma-n$.
- (ii) If $1\le j\le p$ and $j\ne w$, then $j$ or $r-j$ is in $N$. Both are in $N$ only if $2j=r$.
- (iii) $w$ is not in $N$.
- (iv) Different sublists have different sums.

*Case $\Sigma\le p$.* If $w=p$, then (ii) for $j=p-1$ gives $\Sigma\ge p-1$, so $\Sigma+w\ge2p-1\ge3p/2$. If $w<p$, then (ii) for $j=p$
gives $\Sigma=p$. If moreover $w\ne p/2$, use (ii) for $j=p-w$. Since $r-j>\Sigma$, it says that $p-w$ is in $N$, and by
(i) $w$ is in $N$, against (iii). So $w=p/2$ and $\Sigma+w=3p/2$.

*Case $\Sigma>p$ and $r=2p+1$.* Then $\Sigma+w\ge p+2$. For $p=2$ this is more than $3$, and for $p\ge4$ we have $3p/2\ge p+2$, so both cases
together give the claim for $r=2p+1$.

*Case $\Sigma>p$ and $r=2p$.* Write $\Sigma=p+c$ with $c\ge1$ and suppose that $\Sigma+w<3p/2$, that is $2c+2w<p$. We first show:

> If $2c<n\le\Sigma$ and $n$ is not in $N$, then $n=\Sigma-w$.

Put $i=\Sigma-n$. If $i=0$, then $n=\Sigma$ is in $N$. Otherwise $1\le i<p$. If $i\ne w$, then $i$ or $2p-i$ is in $N$ by (ii). But
$2p-i=p-c+n>\Sigma$, so $i$ is in $N$, and by (i) $n$ is in $N$. This proves the statement.

By (ii) for $j=p-1$, one of $p-1$ and $p+1$ is not in $N$. Both lie between $2c+1$ and $\Sigma$, so $\Sigma-w$ is $p-1$ or $p+1$. If
$c\ge2$, the same argument for $j=p-2$ shows that $\Sigma-w$ is $p-2$ or $p+2$, a contradiction. So $c=1$ and $\Sigma=p+1$. Then
$w=2$, and $2c+2w<p$ gives $p\ge8$. If $p=8$, then $r=16$ and $\Sigma+w=11$.

Suppose $p\ge16$. By (ii) the numbers $1,3,5,7$ are in $N$, because $2p-7>\Sigma$. By (iii) $2$ is not. Let $P_1,P_3,P_5,P_7$
be the sublists with these sums. So $P_1$ consists of a single entry $1$.

- $P_3$ does not contain that entry, since the rest would have sum $2$.
- $P_5$ does not contain it. Otherwise the rest has sum $4$, like $P_3\cup P_1$, although it does not contain $P_1$. This
  contradicts (iv).
- $P_7$ does not contain it, by the same argument with $P_5\cup P_1$ and the sum $6$.
- $P_3$ and $P_5$ have no common entry. A common part has sum $1$, $2$ or $3$. Sum $1$ would make it $P_1$. Sum $2$
  is impossible. Sum $3$ would leave a rest of sum $2$ in $P_5$.

So $P_3\cup P_5$ and $P_7\cup P_1$ both have sum $8$, but only the second contains $P_1$. This contradicts (iv). $\square$

**Conclusion.** Let $D\ge3$. By Lemma 4, $D=\binom{s-2}{r-1}+1$ and $X$ is covered by $e$ and $f$. So
$$
s-1=|X|\le|e\cap X|+|f\cap X|\le(r-\Sigma)+(r-w)=2r-(\Sigma+w),
$$
and by Lemma 5 the right side is at most $5p/2$ for $r=2p\ne16$, $21$ for $r=16$, $7$ for $r=5$ and $3p$ for the other
$r=2p+1$. This is $M(r)$, and $D$ is exceptional with $a=s-1$. Let $D=2$. Then $s-1=r\le M(r)$ and $D=\binom{r-1}{r-1}+1$, so $D$
is exceptional as well. This proves one direction of (a).

## 8. Constructions

**Order at least $ds$.** Let $r\ge3$ and $D\ge2$. Take $d$ disjoint blocks of order $s$, and add one joining edge that meets them in
$$
1,2,4,\dots,2^{d-2},\qquad r+1-2^{d-1}
$$
vertices. These numbers are positive and add up to $r$. If $h>ds$, make a block larger in which the joining edge has not exactly
one vertex. There is one: the block with two vertices if $d\ge3$, and the last block if $r=3$. All
degrees are at least $\binom{s-1}{r-1}\ge D$.

Two vertices of a block of order at least $r+1\ge4$ lie together in at least two edges of the block. So a set crossed by at most one
edge is a union of blocks. The joining edge meets every block, so it is the only edge that crosses such a union, and $H$ is connected. The powers of two have all sums from
$0$ to $2^{d-1}-1$. Adding the last number, which is at most $2^{d-1}$, gives all sums up to $r$. So all types occur. A split
of type one is a single block that has one vertex in the joining edge, and such a block has order $s$. So $S_1=\{s\}$ and
$S_{r-1}=\{h-s\}$. By Lemma 2, $m(H)$ is finite and equal to $2h-2s$.

**Order $ds-1$.** Let $r\ge4$ be a power of two or one more, and let $D$ be exceptional, so $s-1\le M(r)$ and
$D=\binom{s-2}{r-1}+1$. Choose a list $A$ of $d-2$ numbers and a number $w$ as follows.

| Edge size | List $A$ | $w$ | Sum $\Sigma$ |
|---|---|---|---|
| $r=4$ or $r=5$ | $2$ | $1$ | $2$ |
| $r=2p\ge8$, $r\ne16$ | $1,2,4,\dots,p/4$ and $p/2+1$ | $p/2$ | $p$ |
| $r=16$ | $1,3,5$ | $2$ | $9$ |
| $r=2p+1\ge9$ | $2,3$ and $4,8,\dots,p/2$ | $1$ | $p+1$ |

The nonempty sublists provide all pairs $\{j,r-j\}$ with $1\le j\le p$ except the pair of $w$. In the second row the sums are
all numbers from $1$ to $p$ except $p/2$. In the third row they are $1,3,4,5,6,8,9$, and $9=16-7$. In the last row they are
$2,\dots,p-1$ and $p+1$, and $p+1=r-p$. For $p=4$ the list in the last row is $2,3$.

Take $d-1$ disjoint blocks of order $s$ and a block $X$ of order $s-1\ge r$. Add an edge $e$ that meets $d-2$ of
the blocks in the numbers of $A$ and $X$ in $r-\Sigma$ vertices, and an edge $f$ that meets the last block in $w$ vertices and $X$ in
$r-w$ vertices. In each row $2r-(\Sigma+w)=M(r)\ge s-1$, so we can choose $e$ and $f$ so that together they cover $X$. The order is $ds-1$. A
vertex of $X$ has degree at least $\binom{s-2}{r-1}+1=D$, and a vertex of another block at least $\binom{s-1}{r-1}\ge D$.

We claim that a set crossed by at most one edge is a union of blocks. For blocks of order at least $r+1$ this was shown above. The
block $X$ can have order $r$. Then it has a single edge inside. If that edge crosses the set, then $e$ and $f$ do not. But $e$ and $f$ cover $X$,
and they have a common vertex in $X$ because $M(r)>r$. So $X$ is not separated, a contradiction. This proves the claim. Every
union of some but not all blocks is crossed by $e$ or $f$, because both meet $X$ and each other block meets one of them. So $H$ is connected.

Each of the $d-2$ blocks at $e$, and every union of them, is crossed only by $e$. The last block is crossed only by $f$. So all types
occur. Consider a split of type one, crossed by $e$ or by $f$. Both edges have at least two vertices in $X$, so the split does not contain
$X$. Then it is a union of other blocks that all meet the crossing edge, so it is a single block of order $s$. Again $S_1=\{s\}$,
$S_{r-1}=\{h-s\}$ and $m(H)=2h-2s$.

This proves (a), and also the statement on the largest finite $m(H)$ for $r\ge4$, with the upper bound from Lemma 2.

## 9. Small edge sizes and vertices of degree one

**(b)** Let $r=3$ and $D\ge2$. If $m(H)$ is finite, then $H$ has a split, and $h\ge2s$ by Lemma 1. For $h\ge2s$ use the first construction of
Section 8 with $d=2$. The joining edge has one vertex in one block and two in the other.

**(c)** Let $r=2$ and $D\ge2$. The only type is $1$. So, by Lemma 2, $m(H)$ is finite exactly when $H$ has a bridge, and then $m(H)=h$, because only one
number $a_1$ has to be chosen. Lemma 1 gives $h\ge2s=2D+2$. For $h\ge2D+2$ join two complete graphs of orders $D+1$ and
$h-D-1$ by one edge.

**(d)** Let $v$ be a vertex of degree one in $H$, in the edge $e$. Let $G$ be a block of order $h-1$ together with one isolated vertex. As $h>r$, it has an
edge. It has no copy of the connected $H$. A missing edge $x$ contains the isolated vertex. Send $v$ to that vertex, the rest of $e$ to the
rest of $x$, and the other vertices of $H$ anywhere into the block. This is a copy of $H$ in $G$ with $x$ added. So $m(H)\le h$. A host with fewer than $h$ vertices
cannot have a missing edge, since adding it would not create a copy of $H$. So it is complete, and it has an edge, so it is connected. Hence $m(H)=h$. For
every $h>r$ there is such an $H$: number the vertices from $1$ to $h$ and take all sets of $r$ consecutive numbers as edges. $\square$

## 10. Prior work and credit

- **Cooper, Desai and Sahay [1].** They prove that a pattern without a certain kind of bridge has only
  connected saturated hosts, and conjecture a converse (Theorem 1.10 and Conjecture 1.11 of the preprint). The first half of
  Lemma 2 extends their proof of Theorem 1.10, which adds one crossing edge and pulls the division back to the pattern. The second half refines the embedding
  in their Section 7. This study does not address the conjecture. Our study OAMD-2026-0010 treats it.
- **OAMD-2026-0003 [2].** For $D=2$ and $r\ge4$ part (a) and the value $2h-2s$, with $s=r+1$, are the theorem of that study. Lemma 2, the
  tree of bags, the counting argument and the first construction are taken from there, with $r+1$ replaced by $s$.
- **Behague [3]** joins equal blocks by one edge with prescribed numbers of vertices, for a different question (proof of Theorem 3, part (b)). Our first construction
  with $h=ds$ belongs to that family.
- **Behague's thesis [5]** treats a single pattern made of $r\ge3$ blocks, of possibly different orders, and one edge that meets each block once
  (Proposition 1.9). The proof shows that disjoint blocks of suitable orders below $h$ form a host. If every block has order at least $s$, all degrees are
  at least $D$. So for $r\ge3$ and $D\ge2$ finite $m(H)$ was in substance known at every order $h\ge rs$, and for $h=rs$ the same packing gives $m(H)\le2h-2s$. These are our
  deductions. We found no statement there about the minimum degree of the pattern or the least order of a host. On existence we add the orders below $rs$ and the
  proof that no smaller order is possible.
- **Minimum degree and edge-connectivity.** Liu, Meng and Tian (Journal of Supercomputing 79, 2023, which we did not open) give conditions on the degrees, quoted as Theorem 2.2 by Guo, Wang, Cai and Li [6] and equivalent to Corollary 2.5 there, under which an $r$-graph
  stays connected when any one edge is removed. These conditions hold if all degrees are at least $D\ge2$ and $h<2s$. So the bound $h\ge2s$ of Lemma 1, and
  with it the lower bounds in (b) and (c), follows from their result. The proof of Lemma 1 uses the same degree count.
- **Graphs.** Let $r=2$. Tuza [7, Proposition 2(b)] shows that a graph pattern that is $k$-edge-connected has only $(k-1)$-edge-connected saturated hosts. For $k=2$ this says that a
  connected pattern without a bridge has only connected hosts. Corollary 1.12 of the preprint [1] adds the converse. So part (c) is a short consequence of known results.
- **Partitions with gaps.** Bruno and O'Shea [8, Theorem 2.1] characterise the partitions of a number whose partial sums omit no run of consecutive numbers
  longer than a given length. In Lemma 5 the list $A$ together with $r-\Sigma$ is a partition of $r$ into $d-1$ parts whose partial sums omit only $w$ and $r-w$, so it is of
  the kind they describe. We did not find the bound of Lemma 5 there.
- **O'Shea [4]** gives the numbers $1,2,4,\dots,2^{d-2},r+1-2^{d-1}$ as an example of a shortest partition of $r$ whose partial sums reach every
  number up to $r$ (Algorithm 2.8 of the preprint).

**What this note adds to [2].** The answer for $r\ge4$ and all $D\ge3$. The list of exceptional degrees, with Lemma 5 and the lists $A$ in Section 8. In
[2] the middle block always had $r$ vertices, and simpler lists were enough. The cases $r=3$ and $D=1$, which are short, and
$r=2$, which follows from known results.

We found no earlier statement of part (a) for $D\ge3$, of part (b) or of Lemma 5. Part (c) follows quickly from known results, as said above, and (d) is
elementary. Novelty is not established.

## 11. What Lean checks

The Lean 4 proof covers the following statements. Exact names and lines are in the theorem table of this study.

- Part (a) in full, for all $r\ge4$, $D\ge2$ and $h>r$: which orders occur, a pattern at each such order whose disconnected hosts have least order exactly
  $2h-2s$, and the bound $m(H)\le2h-2s$ for all connected patterns $H$ of order $h$ with all degrees at least $D$ that have a disconnected host.
- The case $r\ge4$ and $3\le D\le r$ of part (a), with the simple answer $h\ge d(r+1)$.
- Part (b), with the same three statements.
- The formula $m(H)=h$ for a connected pattern with a vertex of degree one and $h>r\ge2$.
- Lemma 1 and Lemma 5, and the values $T=17$ for $(r,D)=(4,5)$, $21$ for $(4,11)$, $109$ for $(16,15505)$ and $115$ for $(16,54265)$.

The file `lean/Audit.lean` restates parts (a) and (b) and the formula in (d) from basic notions and derives them. The largest finite $m(H)$ is restated there for $r\ge4$ only.
For $r=3$ it is proved in `lean/Main.lean`.

The formal proof of the lower bound uses the same counts, but it works with a smallest set of separating edges that provides all types instead of all
separating edges, and it does not speak of trees. For $D=2$ it reuses the proof of [2].

The following is written only: part (c); in part (d), that every order $h>r$ occurs; that $s$ is the least order of an $r$-graph with
all degrees at least $D$; the number of exceptional $D$ in the table; the worked example.

A program (`tests/check.py`) goes through all vertex sets of the worked example, builds the patterns of order $ds-1$ from their edges for $r=4,5,8,9$ and
all exceptional $D$, lists all possible lists $A$ for $p\le32$, and computes the least order over all bag trees for $r\le9$ and
between $9$ and $24$ values of $D$ each, without the counting argument of Section 6. All results agree with the theorem.

## 12. Limits

- The question is ours, and we know of nobody else who asked it. A specialist who knows [2] would find most of the extension routine. The part that needed a new
  idea is Section 7, which decides exactly when a vertex is saved.
- We determine the largest finite $m(H)$ at each order, not all values that $m(H)$ takes.
- We say nothing about induced copies, about the number of edges of a host, or about which orders above $m(H)$ occur.
- For $r\ge4$ the programs did not search through all hosts or all patterns, which is out of reach.

## 13. References

[1] J. Cooper, D. N. Desai and A. Sahay. *Principal eigenvectors and principal ratios in hypergraph Turán problems.*
[arXiv:2401.10344v1](https://arxiv.org/abs/2401.10344v1), 2024. Published as *Principal eigenvectors in hypergraph Turán problems*, Electronic Journal of
Linear Algebra 40 (2024), 697–713, [doi:10.13001/ela.2024.8497](https://doi.org/10.13001/ela.2024.8497). We quote the preprint.

[2] OAMD-2026-0003. *Sharp orders for disconnected saturated hypergraphs.* AI-generated, not peer reviewed.

[3] N. C. Behague. *Hypergraph saturation irregularities.* Electronic Journal of Combinatorics 25(2) (2018), P2.11.
[arXiv:1803.05799](https://arxiv.org/abs/1803.05799).

[4] E. O'Shea. *M-partitions: optimal partitions of weight for one scale pan.* Discrete Mathematics 289 (2004), 81–93.
[arXiv:math/0311230](https://arxiv.org/abs/math/0311230).

[5] N. C. Behague. *Topics in Extremal and Probabilistic Combinatorics.* PhD thesis, Queen Mary University of London, 2020.
[Author's copy](https://nb453.user.srcf.net/wp-content/uploads/2021/09/thesis.pdf).

[6] J. Guo, J. Wang, Z. Cai and H. Li. *New sufficient degree conditions for an r-uniform hypergraph to be k-edge-connected.*
[arXiv:2212.09014v1](https://arxiv.org/abs/2212.09014v1), 2022.

[7] Z. Tuza. *C4-saturated graphs of minimum size.* Acta Universitatis Carolinae. Mathematica et Physica 30(2) (1989), 161–167.
[dml.cz/dmlcz/701810](http://dml.cz/dmlcz/701810).

[8] J. Bruno and E. O'Shea. *Relaxed complete partitions: an error-correcting Bachet's problem.* Integers 18 (2018), Paper A41.
We quote [arXiv:1010.5485v2](https://arxiv.org/abs/1010.5485v2).
