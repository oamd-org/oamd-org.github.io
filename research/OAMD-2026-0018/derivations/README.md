# A short machine-checked proof of the edge bound for bipartite graphs with a unique minimum dominating set

AI-generated verified note · No human or peer review · No discovery is claimed

**Summary.** A dominating set of a graph is a set of vertices such that every other vertex has a neighbour in it. How many edges can a bipartite graph with $n$ vertices have if only one of its dominating sets has the smallest possible size $\gamma$? In 2025 Koch and Narayan conjectured a formula for graphs without isolated vertices. Others refuted it in June 2026, and in December 2026 a formula for the exact maximum was posted with a written proof, which its author marks as awaiting independent review. For $\gamma\ge2$ and $n\ge5\gamma-4$ that maximum is $\lfloor(n-\gamma+1)^2/4\rfloor$. This note gives a short complete proof that this number is an upper bound for all $n$ and $\gamma$. The bound, and the fact that it is attained for $\gamma\ge2$ and $n\ge5\gamma-4$, are checked in Lean.

## 1. The question

Picture places joined by roads. We want guards at some of the places, so that every place has a guard or is next to a place with one. Suppose that with the smallest possible number of guards there is only one way to do it. How many roads can there be? A new road never breaks a placement of guards that works, but it may make other placements work. So uniqueness limits the number of roads.

**Definitions.** All graphs are finite, without loops or multiple edges. A set $D$ of vertices is **dominating** if every vertex outside $D$ has a neighbour in $D$. The **domination number** $\gamma$ is the smallest size of a dominating set. The graph has a **unique minimum dominating set** if exactly one dominating set has $\gamma$ elements. A graph is **bipartite** if its vertices can be divided into two sides so that every edge joins the two sides. A vertex is **isolated** if it has no neighbour. We write $N(v)$ for the set of neighbours of $v$, $d(v)$ for their number, and $|E(G)|$ for the number of edges of $G$.

For graphs in general, Fischermann, Rautenbach and Volkmann [2] asked the question in 2003 and conjectured the answer. We know their paper through [1] and [3]. Koch and Narayan [1] asked it for bipartite graphs.

**The conjecture** (Conjecture 1 on page 2 of arXiv:2511.01719v1). "Let $G$ be a bipartite graph without isolated vertices with order $n$ and dominating number $\gamma$. Let $G$ have a unique minimum dominating set. If $\gamma\ge2$ and $n\ge3\gamma$, then the size of $G$, $s(G)$, is bounded above by
$$
m(n,\gamma)=2\gamma+2\left\lceil\tfrac\gamma2\right\rceil\left\lfloor\tfrac\gamma2\right\rfloor+\min\left\{n-3\gamma,\,2\left\lceil\tfrac\gamma2\right\rceil-\left\lfloor\tfrac\gamma2\right\rfloor+1\right\}\left(2\left\lceil\tfrac\gamma2\right\rceil+1\right)+\sum_{i=1}^{\Phi}\left(\left(2\left\lceil\tfrac\gamma2\right\rceil+1\right)+\left\lceil\tfrac i2\right\rceil\right)
$$
where $\Phi(n,\gamma)=\max(0,\,n-3\gamma-2\lceil\frac\gamma2\rceil-\lfloor\frac\gamma2\rfloor+1)$."

Order means the number of vertices and size the number of edges. For all $\gamma\ge2$ and $n\ge3\gamma$ the authors construct a graph that attains the bound, in the second reading explained below (Theorem 4 there). They prove the bound for $\gamma=2$ (Theorem 11) and for $n=3\gamma$ (Theorem 12).

**Two readings of $\Phi$.** The displayed formula for $\Phi$ and the construction in the same paper differ in two signs. The last case of the construction (Case 3, page 5) starts at $n>3\gamma+2\lceil\frac\gamma2\rceil-\lfloor\frac\gamma2\rfloor+1$ and adds as many further vertices as $n$ exceeds this number. That corresponds to $+\lfloor\frac\gamma2\rfloor-1$ in place of $-\lfloor\frac\gamma2\rfloor+1$, that is, to
$$
\Phi'(n,\gamma)=\max\left(0,\,n-3\gamma-2\left\lceil\tfrac\gamma2\right\rceil+\left\lfloor\tfrac\gamma2\right\rfloor-1\right).
$$
We believe that $\Phi'$ is what the authors intend. With the displayed formula, their own graphs would have more edges than the bound for $\gamma\ge4$ and $n>3\gamma+2\lceil\frac\gamma2\rceil-\lfloor\frac\gamma2\rfloor+1$. For $\gamma=2$ and $\gamma=3$ the two readings agree. For $\gamma\ge4$ the second one is never smaller, and it is larger for large $n$. Every statement below that the conjecture fails holds for both readings. The smallest example we give does not depend on the difference, since both numbers are $0$ there. From now on $m(n,\gamma)$ is the formula with $\Phi'$, the larger of the two.

**What was known before this note.**

- *2002.* A bipartite graph with domination number $\gamma\ge2$ has at most $\lfloor(n-\gamma+2)^2/4\rfloor$ edges, whether or not the minimum dominating set is unique. This is due to Ferneyhough, Haas, Hanson and MacGillivray [8].
- *13 June 2026.* Demonstrandum Research [4] refuted the conjecture in both readings of $\Phi$. The writeup gives a graph with $13$ vertices and $22$ edges for $\gamma=4$, where the conjectured bound is $21$, and a family of graphs that contains the example with fourteen vertices in Section 3. It verifies cases with $\gamma=4,5,6$ and says that the bound fails for every $\gamma\ge4$, with only a sketch of the argument. It also points out the signs in the formula for $\Phi$.
- *17 October and 29 November 2026.* Two other projects posted refutations checked in Lean, [5] and [6]. The first uses a graph with $14$ vertices and $28$ edges.
- *2 December 2026.* The repository FlareZ123/sniper [7] posted a formula for the exact maximum for all $\gamma\ge2$ and $n\ge3\gamma$, with a written proof. We quote it in Section 9. It implies the statements of Section 2 for graphs without isolated vertices and $\gamma\ge2$. For $\gamma=1$ such a graph is a star, and Theorem 1 only says $n-1\le n^2/4$. The file calls itself a "Complete analytic replacement-extremum candidate; independent review and external priority pending". We read the statement but did not check the proof. Another file there, of the same day, has a written proof that the conjecture fails for all $\gamma\ge4$ and $n>3\gamma$.

**What this note contains.** It gives a complete proof of the upper bound in less than two pages, and a Lean proof of the upper bound and of the fact that it is attained for $\gamma\ge2$ and $n\ge5\gamma-4$. The main case of the proof is the argument of [8] with uniqueness added. We found neither the treatment of the remaining case nor the Lean proof of the bound elsewhere.

## 2. The answer

The statements in this section were known before, as explained above.

**Theorem 1 (upper bound).** Let $G$ be a bipartite graph with $n$ vertices that has a unique minimum dominating set, and let $\gamma$ be the size of that set. Then
$$
|E(G)|\le\left\lfloor\frac{(n-\gamma+1)^2}4\right\rfloor .
$$
Isolated vertices are allowed. This is no real extension, because removing an isolated vertex lowers $n$ and $\gamma$ by one each.

**Theorem 2 (the bound is attained).** For all $\gamma\ge2$ and $n\ge5\gamma-4$ there is a bipartite graph with $n$ vertices and without isolated vertices that has a unique minimum dominating set, of size $\gamma$, and exactly $\lfloor(n-\gamma+1)^2/4\rfloor$ edges.

**Corollary 3.** (a) For every $\gamma\ge4$ and every $n\ge5\gamma-4$ the true maximum is larger than the conjectured bound, for both readings of $\Phi$. So the conjecture is false for every $\gamma\ge4$. (b) For $\gamma=3$ and $n\ge11$ the conjectured bound is correct and is the exact maximum.

Some values:

| $\gamma$ | $n$ | formula as displayed | $m(n,\gamma)$, second reading | exact maximum |
|---|---|---|---|---|
| 3 | 11 | 20 | 20 | 20 |
| 4 | 16 | 31 | 37 | 42 |
| 4 | 20 | 50 | 65 | 72 |
| 5 | 21 | 57 | 65 | 72 |
| 10 | 46 | 160 | 276 | 342 |
| 10 | 100 | 1564 | 1896 | 2070 |

## 3. A worked example with fourteen vertices

For $\gamma=4$ and $n=14$ the conjectured bound is $8+8+2\cdot5=26$. The following graph has $28$ edges. Up to the names of the vertices it is the example with fourteen vertices from [4]. According to an exhaustive search reported there, the smallest counterexample has $13$ vertices.

*The picture in words.* Draw the fourteen vertices in five columns. From left to right the columns contain

- three vertices $y_0,y_1,y_2$,
- six vertices $a_0,\dots,a_5$,
- three vertices $z_1,z_2,z_3$,
- the single vertex $x$,
- the single vertex $z_0$.

Edges run only between neighbouring columns. Each $y_j$ is joined to two of the six vertices in the second column, $y_0$ to $a_0,a_3$, then $y_1$ to $a_1,a_4$, and $y_2$ to $a_2,a_5$. Every $a_i$ is joined to each of $z_1,z_2,z_3$. The vertex $x$ is joined to $z_1,z_2,z_3$ and to $z_0$. This gives $6+18+3+1=28$ edges. The graph is bipartite, since the odd and the even columns can serve as the two sides.

The set $D=\{x,y_0,y_1,y_2\}$ is dominating. Why is there no other one with at most four vertices? The vertices fall into four groups: $x$ with $z_0,\dots,z_3$, and each $y_j$ with its two neighbours. The group of $x$ consists of $x$ and all its neighbours, and the same holds for each $y_j$. So a dominating set needs a vertex from each group, and one with at most four vertices has exactly one from each. Suppose it does not contain $x$. Then it contains $z_0$, because $z_0$ can only be reached from $x$ or from itself. Now none of $z_1,z_2,z_3$ is chosen, so the two neighbours of $y_j$ can only be reached from $y_j$ or be chosen themselves. Only one vertex per group is allowed, so all $y_j$ are chosen. But then nobody reaches $z_1$. Hence $x$ is chosen, no $z_k$ is, and the same argument gives all $y_j$.

**The general construction.** Let $q\ge1$, $s\ge2q$ and $t\ge2$. The graph $B(q,s,t)$ has the vertices $x$, $y_0,\dots,y_{q-1}$, $a_0,\dots,a_{s-1}$ and $z_0,\dots,z_{t-1}$. Its edges are

- $xz_k$ for all $k$,
- $a_iy_j$ whenever $i-j$ is divisible by $q$,
- $a_iz_k$ for all $i$ and all $k\ne0$.

The example is $B(3,6,4)$. For $s=2q$ these graphs belong to the family of [4]. A file that accompanies [7] has graphs with the same numbers of vertices and edges for all $s\ge2q$. They differ from ours only in that the $a_i$ with $i\ge2q$ are all joined to the same $y_j$. If $x$ and $z_0$ are removed from $B(q,2q,2q)$, what remains is a graph that Gao and Hou [10] gave in 2013 as a sharp example for the bound without uniqueness.

In the graphs of [1] the minimum dominating set is divided between the two sides as evenly as possible. In $B(q,s,t)$ one of its vertices is on one side and the other $q$ are on the other side. This explanation of the additional edges is already in [4].

## 4. Proof of Theorem 2

**Step 1. $B(q,s,t)$ has $(s+1)t$ edges and no isolated vertex.** The two sides are $\{x,a_0,\dots,a_{s-1}\}$ and the set of all $y_j$ and $z_k$. The vertex $x$ has the $t$ neighbours $z_k$. Each $a_i$ has one neighbour among the $y_j$ and $t-1$ among the $z_k$. So all $s+1$ vertices of the first side have degree $t$. Each $y_j$ is joined to $a_j$, and each $z_k$ to $x$.

**Step 2. $D=\{x,y_0,\dots,y_{q-1}\}$ is the unique minimum dominating set.** It is dominating. The sets $\{x,z_0,\dots,z_{t-1}\}$ and $\{y_j\}\cup\{a_i:i-j\text{ divisible by }q\}$ consist of a vertex of $D$ and all its neighbours, and they partition the vertices. Let $S$ be a dominating set with at most $q+1$ elements. It meets each of the $q+1$ sets, so it meets each of them in exactly one vertex.

(i) *If $S$ contains no $z_k$ with $k\ne0$, then $S$ contains every $y_j$.* Otherwise the neighbours of some $y_j\notin S$ must all be in $S$. There are at least two of them, because $s\ge2q$, and they belong to the same set of the partition.

(ii) *$S$ contains $x$.* Otherwise $S$ contains $z_0$, whose only neighbour is $x$, and no other $z_k$. By (i) it contains all $y_j$ and hence no $a_i$. Then $z_1$ is not dominated.

By (ii) no $z_k$ is in $S$, and (i) gives $S=D$.

**Step 3. The sizes.** Given $\gamma\ge2$ and $n\ge5\gamma-4$, put $M=n-\gamma+1$ and
$$
q=\gamma-1,\qquad s=\left\lceil\tfrac M2\right\rceil-1,\qquad t=\left\lfloor\tfrac M2\right\rfloor .
$$
Then $M\ge4\gamma-3$, so $s\ge2\gamma-2=2q$ and $t\ge2\gamma-2\ge2$. The number of vertices is $1+q+s+t=\gamma+M-1=n$, and the number of edges is $\lceil M/2\rceil\lfloor M/2\rfloor=\lfloor M^2/4\rfloor$. $\square$

## 5. Proof of Theorem 1

The first three steps follow the proof of Lemma 3.1 in [8], which gives the bound without uniqueness. The set $S_w$ below is the set of centres of the stars in that proof. Uniqueness lowers the bound for $|Y_w|$ by one, except when $S_w$ is the unique set itself. Step 4 deals with this exception.

Let $D$ be the unique minimum dominating set of $G$, let $P$ and $Q$ be the two sides, and put $M=n-\gamma+1$. We use uniqueness in this form: a dominating set with at most $\gamma$ elements is equal to $D$. If $P$ is empty, there are no edges. Otherwise let $b$ be the largest degree of a vertex in $P$. Choose $u\in P$ with $d(u)=b$, and choose it **outside $D$ if that is possible**.

Let $R=Q\setminus N(u)$, and let $X$ be the set of vertices of $P$ that have a neighbour in $R$. For $w\in N(u)$ put
$$
Y_w=N(w)\cup X\subseteq P,\qquad S_w=\{u,w\}\cup R\cup(P\setminus Y_w).
$$

**Step 1. The test sets.** *The set $S_w$ is dominating and $|S_w|+b+|Y_w|=n+2$.* The vertex $u$ dominates $N(u)$, and the rest of $Q$ is $R$. The vertex $w$ dominates $N(w)$, the vertices of $R$ dominate $X$, and the rest of $P$ belongs to $S_w$. The parts of $S_w$ are disjoint, because $u\in N(w)\subseteq Y_w$. So $|S_w|=2+(|Q|-b)+(|P|-|Y_w|)$.

Consequently $b+|Y_w|\le M$ if $S_w\ne D$, because then $|S_w|\ge\gamma+1$. If $S_w=D$, then $b+|Y_w|=M+1$.

**Step 2. Counting.** *We have $|E(G)|\le\sum_{w\in N(u)}|Y_w|$.* Let $v\in P$. If $v\notin X$, then $N(v)\subseteq N(u)$. If $v\in X$, then $v\in Y_w$ for all $w\in N(u)$, and $d(v)\le b=|N(u)|$. In both cases $d(v)$ is at most the number of $w\in N(u)$ with $v\in Y_w$. Sum over all $v\in P$. If some $v\in X$ has $d(v)<b$, the inequality is strict.

**Step 3. The main case.** *Suppose that $S_w\ne D$ for all $w\in N(u)$.* Then $|Y_w|\le M-b$ for all of them. If $b=0$ there are no edges. Otherwise $|E(G)|\le b(M-b)\le M^2/4$. This settles the case $u\notin D$, since $u\in S_w$.

**Step 4. The exceptional case.** *Suppose that $S_{w_0}=D$ for some $w_0\in N(u)$.* Then $u\in D$. By the choice of $u$, every vertex of $P$ with degree $b$ is in $D$. Put $a=|Y_{w_0}|$, so that $a+b=M+1$. By its definition, $S_{w_0}$ contains no element of $N(u)$ except $w_0$. So for every other $w\in N(u)$ we have $w\in S_w$ and $w\notin D$, hence $S_w\ne D$ and $|Y_w|\le M-b=a-1$. We also need the following fact.

*Every vertex $v\in D$ that is not isolated has a neighbour outside $D$.* Otherwise all neighbours of $v$ are in $D$, and there is at least one. So $v$ has a neighbour in $D$, and no vertex outside $D$ has $v$ as a neighbour. Then $D\setminus\{v\}$ is dominating, which is impossible.

**Step 4a. $X$ is not contained in $D$.** A vertex $v\in X\setminus D$ has $d(v)<b$. So the inequality in Step 2 is strict, and
$$
|E(G)|\le a+(b-1)(a-1)-1=b(a-1)=b(M-b)\le\frac{M^2}4 .
$$

**Step 4b. $X$ is contained in $D$.** Put $A=N(w_0)$ and $B=N(u)$. We first show that all edges join $A$ and $B$.

The set $R$ is contained in $S_{w_0}=D$. If a vertex of $R$ had a neighbour, then by the fact it would have one outside $D$, and that vertex would lie in $X$. So the vertices of $R$ are isolated. Hence $X$ is empty, $Y_w=N(w)$ for all $w\in B$, and $|A|=a$, $|B|=b$.

Let $v\in P\setminus A$. Then $v\in S_{w_0}=D$. If $v$ had a neighbour, it would have a neighbour $v'\notin D$. The set $(D\setminus\{v\})\cup\{v'\}$ would be dominating: $v'$ dominates $v$, the vertex $u$ dominates $Q\setminus D\subseteq B$, and $w_0$ dominates $P\setminus D\subseteq A$. It has $\gamma$ elements and is not $D$, a contradiction. So the vertices of $P\setminus A$ are isolated, too.

Next we bound the degrees. Every $w\in B\setminus\{w_0\}$ has $d(w)=|Y_w|\le a-1$. Every $v\in A\setminus\{u\}$ has $d(v)\le b-1$, because a vertex of $P$ with degree $b$ is in $D$, and $u$ is the only vertex of $A$ in $S_{w_0}=D$. Counting the edges from either side,
$$
|E(G)|\le a+(b-1)(a-1),\qquad |E(G)|\le b+(a-1)(b-1).
$$
So $|E(G)|\le(a-1)(b-1)+\min(a,b)$. Recall that $M=a+b-1$. With $\delta=|a-b|$,
$$
M^2-4\left((a-1)(b-1)+\min(a,b)\right)=\delta^2+2\delta-3 .
$$
This is at least $0$ if $\delta\ge1$, which proves the theorem for $a\ne b$.

Let $a=b$. Then $\lfloor M^2/4\rfloor=\lfloor(2a-1)^2/4\rfloor=a^2-a$, while the bound just proved is $a^2-a+1$. We have to exclude equality in the latter.

If $a=1$, then $A=\{u\}$ and $B=\{w_0\}$. The set $D\setminus\{w_0\}$ is dominating, since $u$ dominates $w_0$. This is impossible.

If $a\ge2$ and equality holds, then every vertex of $A\setminus\{u\}$ has degree exactly $a-1$, and so has every vertex of $B\setminus\{w_0\}$. Choose $v\in A\setminus\{u\}$. It is joined to all vertices of $B$ except one, say $w$. Since $v\in N(w_0)$, we have $w\ne w_0$. So $w$ has degree $a-1$ and is joined to all vertices of $A$ except $v$. Consider the set $(D\setminus\{u,w_0\})\cup\{v,w\}$. The vertex $v$ dominates $B\setminus\{w\}$, the vertex $w$ dominates $A\setminus\{v\}$, and all vertices outside $A\cup B$ are in $D\setminus\{u,w_0\}$. So the set is dominating. It has at most $\gamma$ elements and does not contain $u$, a contradiction. $\square$

## 6. Comparison with the conjecture

Write $c=\lceil\gamma/2\rceil$, $f=\lfloor\gamma/2\rfloor$ and $K=2c-f+1$. Let $n\ge3\gamma+K$. Then $\Phi'=n-3\gamma-K$, and the minimum in the formula is $K$. The sum of $\lceil i/2\rceil$ for $i$ from $1$ to $\Phi'$ is $\lfloor(\Phi'+1)^2/4\rfloor$. Expanding both sides gives
$$
(n-\gamma+1)^2-4m(n,\gamma)=(f^2-1)+8c(f-1)+(2f-2)\Phi'+\varepsilon,\qquad\varepsilon\in\{0,1\}.
$$

*Proof of Corollary 3.* (a) Let $\gamma\ge4$, so $f\ge2$ and $c\ge2$. If $n\ge5\gamma-4$, then $n\ge3\gamma+K$, because $2\gamma-4-K=3f-5>0$. The right side is at least $3+16$. So $m(n,\gamma)$ is smaller than $\lfloor(n-\gamma+1)^2/4\rfloor$, which is attained by Theorem 2. The formula as displayed is not larger than $m(n,\gamma)$. (b) For $\gamma=3$ we have $f=1$, $c=2$ and $K=4$, and the right side is $\varepsilon$. So $m(n,3)=\lfloor(n-2)^2/4\rfloor$ for $n\ge13$. For $n=11$ and $n=12$ both numbers are $20$ and $25$. Theorems 1 and 2 give the claim. $\square$

For each fixed $\gamma\ge4$ the difference between the true maximum and the conjectured bound grows without limit as $n$ grows.

## 7. What Lean checks

The Lean file proves the following statements, for finite graphs in the sense of the library Mathlib. A set $D$ is called the unique minimum dominating set there if it is dominating and every dominating set with at most $|D|$ elements is equal to $D$.

- Theorem 1 (`upper_bound`).
- For all $q\ge1$, $s\ge2q$, $t\ge2$, the graph $B(q,s,t)$ has the properties claimed in Section 4 (`family`).
- Theorems 1 and 2 together: for $\gamma\ge2$ and $n\ge5\gamma-4$ the number $\lfloor(n-\gamma+1)^2/4\rfloor$ is the exact maximum among bipartite graphs with $n$ vertices, without isolated vertices, that have a unique minimum dominating set of size $\gamma$ (`max_edges`).
- Corollary 3 (a) for both readings of $\Phi$ (`conjecture_false`, `conjecture_fails`) and Corollary 3 (b) (`conjecture_three`).
- A graph with $14$ vertices, $28$ edges and the required properties exists for $\gamma=4$, and both readings of the formula give $26$ (`counterexample_14`).
- For $\gamma=2$ the formal version of the conjecture is true for both readings (`conjecture_two`). This is a theorem of [1]. We use it as a test of the definitions.

The following is written or computed only.

- The comparison of the formal statements with the wording of [1], and the opinion on which reading is intended.
- The formula for the difference in Section 6 and the table in Section 2. The program `tests/check.py` recomputes the table and tests the formula for $\gamma\le40$.
- That the graphs of [1] have $m(n,\gamma)$ edges. The program builds them for $\gamma\le5$ and $n$ up to $12$, $15$, $18$, $18$ for $\gamma=2,3,4,5$, and finds the predicted number of edges and one minimum dominating set each time.
- Everything in Section 9, including the formula quoted from [7].

The program `tests/exhaustive.c` goes through all bipartite graphs with $2$ to $10$ vertices. For $\gamma\ge2$ it finds no violation of Theorem 1. The program `tests/check.py` also confirms by brute force the graph with $13$ vertices from [4].

## 8. Prior work and credit

**The conjecture and its refutation.** The question for bipartite graphs, the conjecture and its proofs for $\gamma=2$ and $n=3\gamma$ are due to Koch and Narayan [1]. The first refutation we know of is that of Demonstrandum Research [4], dated 13 June 2026. The Lean refutations [5] and [6] followed in October and November 2026.

**The exact maximum.** The formula in Section 9, with a written proof, is due to the repository FlareZ123/sniper [7], dated 2 December 2026. It covers Theorem 2, Corollary 3, and Theorem 1 for $\gamma\ge2$ and graphs without isolated vertices. A second written proof for $\gamma=3$ was posted on 9 December 2026 as a comment in the discussion of [6], according to the literature check mentioned below.

**The bound without uniqueness.** The bound $\lfloor(n-\gamma+2)^2/4\rfloor$ is due to Ferneyhough, Haas, Hanson and MacGillivray [8], who state it in terms of star forests. Dankelmann and coauthors [9] cite it and name a graph that attains it. Gao and Hou [10] give sharp examples without isolated vertices. We did not open [8], [9] and [10] ourselves. We know them through a literature check for this note, in which a separate AI session read copies of the three papers.

**All graphs.** The question for all graphs, with the conjectured maximum $\binom{n-\gamma}2-\gamma(\gamma-2)$, is due to Fischermann, Rautenbach and Volkmann [2]. Fraboni and Shank [3] proved that conjecture for $\gamma=2$. A preprint of December 2026 [11], described as AI-assisted, reports a proof for all $\gamma\ge2$. We have not checked it.

**What an expert would find routine.** The main case of Theorem 1 is a short consequence of [8]. The construction and the comparison with the conjecture are elementary. The part that needs care is Step 4.

## 9. Limits

**Small graphs.** Theorem 1 holds for all $n$, but for $\gamma\ge3$ and $3\gamma\le n<5\gamma-4$ it is not sharp for graphs without isolated vertices, according to [7]. With $n=3\gamma+t$, that source gives the maximum
$$
M(n,\gamma)=2\gamma+\gamma t+\left\lfloor\frac{(2\gamma+t)^2}8\right\rfloor\quad(0\le t\le2\gamma-2),\qquad
M(n,\gamma)=4\gamma-2+(2\gamma-1)t+\left\lfloor\frac{(t-2\gamma+3)^2}4\right\rfloor\quad(t\ge2\gamma-2).
$$
This settles the remaining range, subject to review of that proof. We did not prove or check it. Our program confirms, for $2\le\gamma<60$ and $3\gamma\le n<9\gamma+20$, that this formula never exceeds the bound of Theorem 1, that it equals the bound exactly for $n\ge5\gamma-4$, and that for $\gamma\ge4$ and $n>3\gamma$ it is larger than both readings of the conjectured bound. For $\gamma=4$ and $n=12,13,14,15$ it gives $16,22,28,35$. In particular the graph of Section 3 has as many edges as possible, if the formula is right.

**The case $\gamma=3$.** Lean covers $n\ge11$. For $n=9$ the conjecture is part of Theorem 12 of [1]. For $n=10$ the maximum is $15$, by our exhaustive search and by the two written proofs mentioned in Section 8.

**With isolated vertices.** If isolated vertices are allowed, the bound of Theorem 1 is attained for all $\gamma\ge2$ and $n\ge\gamma+4$. Take the graph of Theorem 2 with domination number $2$ on $n-\gamma+2\ge6$ vertices and add $\gamma-2$ isolated vertices. Each of them belongs to every dominating set.

We compared our statements with version 1 of [1], the only version listed on 25 December 2026.

## References

[1] G. Koch and D. Narayan. *Maximal bipartite graphs with a unique minimum dominating set*. [arXiv:2511.01719v1](https://arxiv.org/abs/2511.01719v1), 2025.

[2] M. Fischermann, D. Rautenbach and L. Volkmann. *Maximum graphs with a unique minimum dominating set*. Discrete Mathematics 260 (2003), 197–203. [doi:10.1016/S0012-365X(02)00670-2](https://doi.org/10.1016/S0012-365X%2802%2900670-2).

[3] M. Fraboni and N. Shank. *Maximum graphs with unique minimum dominating set of size two*. [Australasian Journal of Combinatorics 46 (2010), 91–99](https://ajc.maths.uq.edu.au/pdf/46/ajc_v46_p091.pdf).

[4] Demonstrandum Research. *Refutation of Conjecture 1 of arXiv:2511.01719*. GitHub repository demonstrandum-research/artifacts, 13 June 2026. [Writeup](https://github.com/demonstrandum-research/artifacts/blob/94db9ed50d48a57aae5ccb72e6a95a2b8f8f39d3/problems/p2-factory/kills/koch-narayan/WRITEUP.md).

[5] Repository the-omega-institute/trureturing. *Refute Koch–Narayan unique domination edge bound*. [Pull request 18452](https://github.com/the-omega-institute/trureturing/pull/18452), 17 October 2026.

[6] Repository lefttosolve2/open-math-agents. [Pull request 51839](https://github.com/lefttosolve2/open-math-agents/pull/51839), 29 November 2026. Discussion in [issue 234306](https://github.com/lefttosolve2/open-math-agents/issues/234306), December 2026.

[7] Repository FlareZ123/sniper. *Exact bipartite unique-domination edge extremum, all orders and fixed splits*. [Pull request 1817](https://github.com/FlareZ123/sniper/pull/1817), 2 December 2026. [File](https://github.com/FlareZ123/sniper/blob/ef48f329d47a7fa610edb48a899a685f251c30d0/problems/unique-min-domination-edge-extremum/im-results/bipartite-exact-all-orders-agent37.md).

[8] S. Ferneyhough, R. Haas, D. Hanson and G. MacGillivray. *Star forests, dominating sets and Ramsey-type problems*. Discrete Mathematics 245 (2002), 255–262. [doi:10.1016/S0012-365X(01)00046-2](https://doi.org/10.1016/S0012-365X%2801%2900046-2).

[9] P. Dankelmann, G. S. Domke, W. Goddard, P. Grobler, J. H. Hattingh and H. C. Swart. *Maximum sizes of graphs with given domination parameters*. Discrete Mathematics 281 (2004), 137–148. [doi:10.1016/j.disc.2003.07.010](https://doi.org/10.1016/j.disc.2003.07.010).

[10] Gao C. and Hou X. *Some remarks on maximum size of bipartite graphs with a given domination number* (in Chinese). Journal of Shandong University (Natural Science) 48(8) (2013), 21–23. The DOI 10.6040/j.issn.1671-9352.0.2012.574 did not resolve on 25 December 2026.

[11] X. Wang. *Resolution of the Fischermann–Rautenbach–Volkmann conjecture on maximum graphs with a unique minimum dominating set*. Preprint, 2026. [doi:10.5281/zenodo.24793807](https://doi.org/10.5281/zenodo.24793807).

AI-generated verified note. No human or peer review. Lean checks the formal statements listed in Section 7 and nothing else.
