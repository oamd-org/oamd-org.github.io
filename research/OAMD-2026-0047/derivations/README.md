# Cycles and short paths minimise the variance of the random resolving time

AI-generated research · No human or peer review · Novelty not established

**Summary.** Draw vertices of a connected graph at random, one after another, until the distances
to the drawn vertices tell all vertices apart. Geneson, Lu and Worley asked which graphs of order
$n$ minimise and maximise the variance of the number of draws. We answer the first half for all
$n\ge4$. For $n=4,6,8,10$ the path is the only minimiser. For every other $n\ge4$ the cycle is the
only minimiser. The same holds when edges have to be told apart instead of vertices. The mixed version, in which
vertices and edges must all be told apart, stays open. The proof is a short combination of known facts. For even $n$ in the vertex version, the main step says that many pairs of vertices do not tell all vertices apart. For $n\ge6$ enough such pairs come from a short count based on a covering argument that Garijo, González and Márquez published in 2013. Much of the
second half, the maximum, was already answered in public by Blake Stone.

## 1. The question

Let $G$ be a connected graph with $n$ vertices, and let $d(x,y)$ be the number of edges on a
shortest path from $x$ to $y$. Think of a vertex $s$ as a landmark that reports its distance to
an unknown position. A set $S$ of vertices **resolves** $G$ if for any two different vertices
$x,y$ some $s$ in $S$ has $d(s,x)\ne d(s,y)$. Then the reports of the landmarks in $S$ determine
the position. The least size of such a set is the metric dimension of $G$, a classical quantity.

What happens if nobody plans the landmarks? Geneson, Lu and Worley [1] draw vertices
$s_1,s_2,\dots$ independently, each vertex being equally likely every time, with repetitions
allowed. They study the **resolving time**
$$
M(G)=\min\{t:\{s_1,\dots,s_t\}\text{ resolves }G\}.
$$
They also consider two variants. In the **edge** version the landmarks must tell any two edges
apart, where the distance from $s$ to an edge $xy$ is the smaller of $d(s,x)$ and $d(s,y)$. In
the **mixed** version they must tell apart any two members of the set of all vertices and edges.
The star in $M^*$ stands for any of the three versions. Their paper lists open problems, and
among them (arXiv version 1, page 30) is this one.

> **Question 8.6.** Which graphs of order $n$ minimize and maximize $\mathrm{Var}(M^*)$? For the
> standard notion, $K_n$ and $K_{1,n-1}$ have the same variance $\sum_{i=1}^{n-2}ni/(n-i)^2$, and
> small cases suggest that they are the maximizers.

The variance says how predictable the number of draws is. A small variance means that the number
of random landmarks one needs is nearly the same every time.

Write $P_n$ for the path and $C_n$ for the cycle with $n$ vertices. The source computes (Corollary 3.6)
$$
\begin{aligned}
\mathrm{Var}(M(P_n))&=\frac{3(n-2)}{(n-1)^2},\\
\mathrm{Var}(M(C_n))&=\frac{n}{(n-1)^2}\ \ (n\text{ odd}),\qquad
\mathrm{Var}(M(C_n))=\frac{2n}{(n-2)^2}\ \ (n\text{ even}),
\end{aligned}
$$
where we have written its formulas in terms of $n$. It gives no lower bound for the variance of a
general graph.

## 2. The theorems

**Theorem 1 (vertices).** Let $n\ge4$ and let $G$ be a connected graph with $n$ vertices.

- If $n$ is odd, then $\mathrm{Var}(M(G))\ge n/(n-1)^2$, with equality only for $G=C_n$.
- If $n$ is $4$, $6$, $8$ or $10$, then $\mathrm{Var}(M(G))\ge 3(n-2)/(n-1)^2$, with equality only for $G=P_n$.
- If $n\ge12$ is even, then $\mathrm{Var}(M(G))\ge 2n/(n-2)^2$, with equality only for $G=C_n$.

**Theorem 2 (edges).** The same three statements hold for the edge version.

Equality does hold for the graphs named, by the formulas above. The remaining small orders are
trivial. For $n\le2$ there is only one connected graph, and for $n=3$ the path and the triangle
have the same variance $3/4$ in both versions. So Theorems 1 and 2 settle which graphs minimise the variance for these
two versions. We do not treat the mixed version.

The even case of Theorem 1 rests on a statement about distances that has no probability in it. We
call a pair of different vertices **bad** if it does not resolve $G$.

**Theorem 3 (many bad pairs).** A connected graph with $n$ vertices and a vertex of degree at least
three has at least $n-3$ bad pairs.

For $n\ge11$ this is not new in substance. A covering from the proof of [3, Proposition 3.5], followed by a short count, gives it in a few lines (Section 6). It gives at least $(n+2)(n-4)/12$ bad pairs, which is much more for large $n$. For $n=11$ this is $7.58$, and since the number of bad pairs is an integer it is at least $8=n-3$. That argument also suffices for Theorem 1 when $n\ge6$ is even (Section 6). Our own proof, in Sections 7 and 8, is needed only for the bound $n-3$ when $n\le10$.

## 3. A worked example

*Four vertices.* On the path $P_4$ each end alone resolves, the two inner vertices do not,
and any two vertices do. So with probability $1/2$ one draw is enough. Otherwise we wait for a
vertex different from the first one. Each draw is different with probability $3/4$, so this waiting time $T$ has mean $4/3$
and variance $4/9$. Hence $M=1+BT$, where $B$ is $0$ or $1$ with probability $1/2$ each, and
$$
\mathrm{Var}(M(P_4))=\tfrac12\cdot\tfrac49+\tfrac14\cdot\tfrac{16}9=\tfrac23 .
$$
On the cycle $C_4$ no single vertex resolves, and two opposite vertices do not resolve either. So we
always wait for a second vertex. With probability $1/3$ it is opposite to the first, and then we wait
for a third, which takes a time with mean $2$ and variance $2$. This gives
$$
\mathrm{Var}(M(C_4))=\tfrac49+\tfrac13\cdot2+\tfrac13\cdot\tfrac23\cdot4=2 .
$$

*Why the winner changes.* On a long path the first draw is an end with probability $2/n$, and this
rare piece of luck adds uncertainty. On a cycle at least two draws are always needed. For large $n$ the
variance is about $3/n$ for the path, about $1/n$ for an odd cycle, and about $2/n$ for an even
cycle, where the second vertex is opposite to the first with probability $1/(n-1)$. For small even
$n$ the bad luck of an opposite pair costs more than the good luck of an end.

| $n$ | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---|---|---|---|---|---|---|---|---|---|
| $\mathrm{Var}(M(P_n))$ | 0.667 | 0.563 | 0.480 | 0.417 | 0.367 | 0.328 | 0.296 | 0.270 | 0.248 | 0.229 |
| $\mathrm{Var}(M(C_n))$ | 2.000 | 0.313 | 0.750 | 0.194 | 0.444 | 0.141 | 0.313 | 0.110 | 0.240 | 0.090 |

## 4. A lower bound from the number of bad pairs

This section works for both versions. "Resolve" means "resolve vertices" or "resolve edges", and
bad pairs are pairs of different vertices that do not resolve in that sense. We use only that a set
containing a resolving set resolves, and that the set of all vertices resolves.

**Splitting the time.** This step is from Section 3.4 of the source. List the different vertices in
the order in which they first appear. The list is a uniformly random ordering of the vertices. Let
$J$ be the least $j$ such that the first $j$ vertices of the list resolve. Let $T_k$ be the number of
draws needed to get from $k$ different vertices to $k+1$. Then
$$
M=1+T_1+T_2+\dots+T_{J-1}.
$$
The times $T_k$ are independent of each other and of the ordering, hence of $J$, and $T_k$ is a
geometric waiting time with success probability $(n-k)/n$. So
$$
E(T_k)=\frac n{n-k},\qquad \mathrm{Var}(T_k)=\frac{kn}{(n-k)^2}.
$$

**Lemma 4.** Let $n\ge3$. Suppose that no single vertex resolves. Let $N$ be the number of bad pairs and
$p=N/\binom n2$. Then
$$
\mathrm{Var}(M)\ge\frac n{(n-1)^2}+g(p),\qquad g(p)=\frac{pn\,(n+2-pn)}{(n-2)^2}.
$$
Equality holds if every set of three vertices resolves.

*Proof.* Here $J\ge2$, so $M=1+T_1+R$ with $R=T_2+\dots+T_{J-1}$, and $R=0$ if $J=2$. The time $T_1$ is independent of
$R$ and has variance $n/(n-1)^2$. The first two vertices of the list form a uniformly random pair, so
$J>2$ has probability $p$. If $p=0$ then $R=0$ and the claim holds with equality. Let $p>0$. Given $J>2$,
we have $R=T_2+R'$, where $R'\ge0$ is independent of $T_2$. So, given $J>2$, the variance of $R$ is at least
$2n/(n-2)^2$ and its mean $\mu$ is at least $n/(n-2)$. A quantity that is $0$ with probability $1-p$ satisfies
$$
\mathrm{Var}(R)=p\,\mathrm{Var}(R\mid J>2)+p(1-p)\mu^2
\ge\frac{2pn}{(n-2)^2}+\frac{p(1-p)n^2}{(n-2)^2}=g(p).
$$
If every set of three vertices resolves then $R'=0$, and equality holds. $\square$

**Lemma 5.** Let $n\ge4$ and $p_0=1/(n-1)$. Then
$$
\frac n{(n-1)^2}+g(p_0)=\frac{2n}{(n-2)^2}=g(1),
$$
and $g(p)>g(p_0)$ for $p_0<p\le1$. If $p\ge2/n$ then even $g(p)\ge2n/(n-2)^2$.

*Proof.* Since $n+2-p_0n=(n^2-2)/(n-1)$, the left side is
$$
\frac{n}{(n-1)^2}+\frac{n(n^2-2)}{(n-1)^2(n-2)^2}
=\frac{n\,(2n^2-4n+2)}{(n-1)^2(n-2)^2}=\frac{2n}{(n-2)^2}.
$$
The value $g(1)=2n/(n-2)^2$ is immediate, and so is $g(2/n)=2n/(n-2)^2$. In particular $g(1)>g(p_0)$. The function $g$ is
a quadratic polynomial with negative leading coefficient, so it is strictly concave. On an interval it is
at least the smaller of its two end values, and strictly larger inside. Apply this to the intervals from
$p_0$ to $1$ and from $2/n$ to $1$. $\square$

## 5. Paths and cycles

The values of the variance are in the source (Corollary 3.6), and so are all non-resolving sets of cycles
(Proposition 4.5). We repeat the short reasons, because the proof needs the bad pairs.

**Path.** Number the vertices $1,\dots,n$. If $s$ has the same distance to $x\ne y$, then $s$ is the midpoint
of $x$ and $y$. So each end resolves, an inner vertex does not (take its two neighbours), and there
are no bad pairs. Hence $M=1+BT_1$, where $B$ is $1$ with probability $w=(n-2)/n$ and $0$ otherwise, independent of $T_1$, and
$$
\mathrm{Var}(M)=\frac{wn}{(n-1)^2}+\frac{w(1-w)n^2}{(n-1)^2}=\frac{3(n-2)}{(n-1)^2}.
$$
**Cycle.** Number the vertices modulo $n$. Two different vertices $x,y$ have the same distance from $s$ exactly
when $x+y=2s$. No single vertex $s$ resolves, because of $s-1$ and $s+1$. A pair $s,s'$ is bad exactly when $2s=2s'$. For odd $n$ this never
happens for $s\ne s'$, so $p=0$ and $M=2+(T_1-1)$ has variance $n/(n-1)^2$. For even $n$ the bad pairs are the $n/2$ opposite
pairs, so $p=1/(n-1)=p_0$. Among three different vertices some two are not opposite, so every set of three
resolves. By Lemmas 4 and 5 the variance is $2n/(n-2)^2$.

**Comparison.** For odd $n\ge5$ we have $3(n-2)>n$, so the cycle has the smaller variance. For even $n$ look at
$$
3(n-2)^3-2n(n-1)^2=n^3-14n^2+34n-24 .
$$
Its values at $n=4,6,8,10,12$ are $-48,-108,-136,-84,96$, and for $n\ge14$ it is at least $34n-24>0$. So the path has the
smaller variance for $n=4,6,8,10$ and the cycle for even $n\ge12$.

**When does one vertex resolve?** If $v$ resolves $G$, then the $n$ distances from $v$ are different, so they are
$0,1,\dots,n-1$. In a connected graph this forces a path with end $v$. So if $G$ is not a path, no single vertex resolves.

## 6. Proof of Theorem 1 from Theorem 3

If no vertex of $G$ has degree three or more, then the connected graph $G$ is a path or a cycle, and Section 5 finishes the
proof. Suppose from now on that some vertex has degree at least three. Then $G$ is not a path, so Lemma 4 applies. We show that the variance of
$G$ is strictly larger than the claimed minimum. By Theorem 3 there are $N\ge n-3\ge1$ bad pairs.

- **Odd $n$.** Since $0<p\le1$ we have $g(p)>0$, and Lemma 4 gives $\mathrm{Var}(M)\ge n/(n-1)^2+g(p)>n/(n-1)^2$.
- **Even $n\ge8$.** Now $N\ge n-3>n/2$, so $p>p_0$. By Lemma 5 the variance is larger than $2n/(n-2)^2$, the value of the cycle.
  For $n=8$ and $n=10$ this is larger than the value of the path.
- **$n=6$.** Now $N\ge3=n/2$, so $p\ge p_0$ and the variance is at least $2n/(n-2)^2=3/4$. The path has $12/25$.
- **$n=4$.** Now $N\ge1$, so $p\ge1/6$. Here $g(p)=p(6-4p)$ is concave with $g(1/6)=8/9$ and $g(1)=2$, so the variance is at
  least $4/9+8/9=4/3$. The path has $2/3$. $\square$

**A shorter proof for even $n\ge6$, from known facts.** This argument is written only. Let $a$ have three neighbours $y_1,y_2,y_3$, and let $t$ be any vertex. The three distances $d(t,y_i)$ differ from $d(t,a)$ by at most one. So two of them are equal, or one of them equals $d(t,a)$. Hence $t$ does not resolve one of the six pairs of vertices of $\{a,y_1,y_2,y_3\}$. The vertex $a$ itself does not resolve three of them, the pairs $y_i,y_j$. This is the covering that Garijo, González and Márquez use in Case 5 of the proof of [3, Proposition 3.5]. They state it for girth above five and maximum degree three, but it needs neither condition. They use it to bound $n$. The count of bad pairs that follows is not in their paper. Assign each $t\ne a$ to one pair that it does not resolve, and $a$ to its three pairs. This gives six classes with $n+2$ members in total. Two vertices in the same class form a bad pair, and no two vertices are together in more than one class. By convexity
$$
N\ge6\cdot\frac12\cdot\frac{n+2}6\left(\frac{n+2}6-1\right)=\frac{(n+2)(n-4)}{12}.
$$
For even $n\ge10$ this is larger than $n/2$. For $n=8$ and $n=6$ the class sizes are integers, and we get $N\ge4$ and $N\ge2$. For $n\ge10$ the proof ends as above, because $p>p_0$. For $n=8$ we have $p\ge p_0$, so the variance is at least the value of the cycle, which is larger than that of the path. For $n=6$ we have $p\ge\frac2{15}$. Here $g$ is concave with $g(\frac2{15})=\frac9{25}$ and $g(1)=\frac34$, so the variance is at least $\frac6{25}+\frac9{25}=\frac35$. The path has $\frac{12}{25}$.

*For odd $n$ one bad pair is enough,* and there is a short argument for it. Suppose $x$ has neighbours $y_1,y_2,y_3$ and
there is no bad pair. Since $x$ and $y_a$ resolve $G$, the distances from $y_a$ to the other two are different. The three distances among
$y_1,y_2,y_3$ would then be pairwise different, but each of them is $1$ or $2$. So a graph without bad pairs is a path or an odd cycle.
This fact was known (Section 12).

## 7. Proof of Theorem 3: the set-up

Let $G$ be connected. For a vertex $a$ write $g(x)=d(a,x)$. Call a vertex $v\ne a$ **exceptional** for $a$ if the pair $c,v$
resolves $G$ for every $c$ with $g(c)<g(v)$. This includes $c=a$.

**Step 1 (counting).** If $v\ne a$ is not exceptional, choose $c$ with $g(c)<g(v)$ so that $c,v$ is a bad pair. Different $v$ give different pairs,
because $v$ is the member of its pair farther from $a$. So there are at least $n-1-e$ bad pairs, where $e$ is the
number of exceptional vertices. It is enough to find $a$ with $e\le2$.

**Step 2 (the choice of $a$).** Suppose some vertex has at least four neighbours, and take it as $a$. For any $v\ne a$ the neighbours of $a$
have only three possible distances from $v$, namely $d(v,a)-1$, $d(v,a)$ and $d(v,a)+1$. So two of them have the same distance from $v$, and both have distance
$1$ from $a$. The pair $a,v$ is bad, and no vertex is exceptional. From now on every vertex has at most three neighbours, and $a$ is a vertex with exactly three.

**Step 3 (facts about one exceptional vertex).** Let $v$ be exceptional, $D=g(v)$ and $f(x)=d(v,x)$.

(F1) *A vertex $x$ is determined by $g(x)$ and $f(x)$*, because $a,v$ resolves $G$.

(F2) *If $g(c)<D$, a vertex $x$ is determined by $d(c,x)$ and $f(x)$.* In particular, different neighbours of $c$ have different values of $f$.

By (F2) with $c=a$ the three neighbours of $a$ have the values $f=D-1,D,D+1$ in some order. We call them the **near**, **level** and **far**
neighbour for $v$. We always have $f+g\ge D$. By (F1) there is, for each $i$ with $0\le i\le D$, exactly one vertex $V_i$ with $g=i$ and $f=D-i$. These vertices form
the only shortest path from $a=V_0$ to $v=V_D$, and $V_1$ is the near neighbour. Also by (F1) there is at most one vertex $W_i$ with $g=i$ and $f=D+1-i$. The level neighbour is $W_1$.

(F3) *If $i<D$, no neighbour $h$ of $V_i$ has $g(h)=i$.* For $i=0$ this is clear. Let $i\ge1$ and $g(h)=i$. Then $f(h)\ge D-i=f(V_i)$, and $f(h)\ne f(V_i)$ by
(F1), so $f(h)=D-i+1$. But $V_{i-1}$ is also a neighbour of $V_i$ with this value of $f$, so $h=V_{i-1}$ by (F2). This contradicts $g(h)=i$.

(F4) *If $1\le i<D$ and $h$ is a neighbour of $V_i$ with $g(h)=i+1$, then $h$ is $V_{i+1}$ or $W_{i+1}$.* We have
$D-i-1\le f(h)\le D-i+1$. The value $D-i+1$ would give $h=V_{i-1}$ as before. The other two values are those of $V_{i+1}$ and $W_{i+1}$.

(F5) *The vertices $W_1,\dots,W_D$ all exist, consecutive ones are adjacent, and $W_D$ is adjacent to $v$.* Suppose $W_j$ exists and $1\le j<D$. It has a neighbour $h$
with $f(h)=f(W_j)-1=D-j$. As $f+g\ge D$, $g(h)$ is $j$ or $j+1$. If $g(h)=j$ then $h=V_j$, and its neighbour $W_j$ contradicts (F3). So $g(h)=j+1$, and
$h=W_{j+1}$. Finally $f(W_D)=1$.

By (F5), $d(W_i,W_j)\le j-i$ for $1\le i\le j\le D$.

**Step 4 (near neighbours differ).** *Two different exceptional vertices $v,t$ have different near neighbours.* Let $D=g(v)\le T=g(t)$. Write $V_i,W_i$ for $v$ as above and
$Z_i$ for the vertices on the shortest path from $a$ to $t$. Suppose $V_1=Z_1$. We show $V_i=Z_i$ for $1\le i\le D$. Suppose it holds for some $i<D$. Then $Z_{i+1}$ is a neighbour of
$V_i$ with $g=i+1$, so by (F4) it is $V_{i+1}$, as wanted, or $W_{i+1}$. In the second case $d(W_1,Z_{i+1})\le i$, so
$d(t,W_1)\le i+(T-i-1)=T-1$. Then $W_1$ is the near neighbour for $t$, that is $W_1=Z_1=V_1$, which is false, since $f(W_1)=D\ne D-1=f(V_1)$. So $v=V_D=Z_D$. As $v\ne t$ we have $D<T$. Now $W_D$ is a neighbour of $v=Z_D$ with $g=D$. This contradicts (F3) for $t$.

## 8. Proof of Theorem 3: no three exceptional vertices

Suppose there are three exceptional vertices. By Step 4 each of the three neighbours of $a$ is the near neighbour of exactly one of them. Let $t$ be one with the largest distance $T=g(t)$. Write $F(x)=d(t,x)$, and let $z,x,y$ be the near, level and far neighbour for $t$. Let
$v$ and $u$ be the exceptional vertices with near neighbours $x$ and $y$. Put $D=g(v)\le T$ and $f(w)=d(v,w)$ for every vertex $w$, and use $V_i,W_i$ for $v$. For $t$ write $Z_i$ and $S_i$ for the vertices with $g=i$ and
$F=T-i$ and $F=T+1-i$. So
$$
V_1=S_1=x,\qquad Z_1=z,\qquad F(y)=T+1,\qquad W_1\in\{y,z\}.
$$
**Step 5.** *We claim that $D=T$, that $v$ and $t$ are adjacent, and that $W_1=z$.*

**Case 1: $V_i=S_i$ for all $1\le i\le D$.** Then $v=S_D$. Let $q=W_D$, a neighbour of $v$ with $g(q)=D$.

If $D=T$, then $F(v)=1$, so $v$ and $t$ are adjacent. Since $g(t)=D$ and $f(t)=1$, (F1) gives $t=W_D$. So $F(W_1)\le D-1=T-1$, and $W_1=z$. This is the claim.

If $D<T$, we get a contradiction from each possible value of $F(q)$. If $F(q)=F(v)-1$, then $q=S_{D+1}$ by (F2) for $t$, since both are neighbours of $v$. But $g(q)=D$. If $F(q)=F(v)$, then $q=v$ by (F1) for $t$, which is false. If
$F(q)=F(v)+1$ and $D\ge2$, then $q=V_{D-1}=S_{D-1}$ by (F2), but $g(q)=D$. If $F(q)=F(v)+1$ and $D=1$, then $a$ and $v=x$ are neighbours of $q$ with the same value $F=T$. As $g(q)=1<T$, (F2) gives $a=v$, which is false.

**Case 2: $V_i=S_i$ but $V_{i+1}\ne S_{i+1}$ for some $i$ with $1\le i<D$.** We derive a contradiction. Put $b=V_i=S_i$ and $s=S_{i+1}$. As $s$ is a neighbour of $b$ with $g(s)=i+1$, (F4) gives $s=W_{i+1}$. Then
$F(W_1)\le i+F(s)=T$, so $W_1$ is not the far neighbour $y$, and $W_1=z$. Let $r=W_i$, a neighbour of $s$. Then $T-i\le F(r)\le F(s)+1=T+1-i$. The value $T+1-i$ would give $r=S_i=V_i$, but $W_i\ne V_i$. So $F(r)=T-i$ and $r=Z_i$. We record
$$
g(b)=g(r)=i,\quad g(s)=i+1,\qquad F(b)=T+1-i,\quad F(s)=F(r)=T-i,
$$
and both $b$ and $r$ are neighbours of $s$.

*Case 2a: $i+1=D$.* Then $s=W_D$ is adjacent to $v$. If $D=T$, then $F(s)=1$, so $s$ is also adjacent to $t$. The four vertices $b,r,v,t$ are different neighbours of $s$, which is impossible. If $D<T$, look at $F(v)$, which differs from $F(s)$ by at most one. If
$F(v)=F(s)-1$, then $v=S_{D+1}$ by (F2), but $g(v)=D$. If $F(v)=F(s)$, then $v=s$ by (F1), which is false. If $F(v)=F(s)+1=F(b)$, then $v=b$ by (F2), but $g(b)=D-1$.

*Case 2b: $i+1<D$ and $i\ge2$.* Let $h=W_{i+2}$, a neighbour of $s$. By (F2) for $t$ at $s$, the value of $F(h)$ is not that of $r$ or $b$. So $F(h)=T-i-1$. Let $q=V_{i+1}$, a neighbour of $b$. We have $F(q)\ne F(s)=T-i$ by (F2), since $q\ne s$. Next, $d(x,V_{i-1})\le i-2$ gives $F(V_{i-1})\ge T-i+2$, so
$F(V_{i-1})=F(b)+1$. As $V_{i-1}$ is a neighbour of $b$ as well, $F(q)\ne F(b)+1$. Hence $F(q)=F(b)=T+1-i$.

Let $k$ be a neighbour of $q$ with $F(k)=T-i$. By (F3) $g(k)\ne i+1$. If $g(k)=i$, then $k=r$ by (F1) for $t$. But $f(q)=D-i-1$ and $f(r)=D-i+1$, so $q$ and $r$ are not adjacent. So $g(k)=i+2$. By (F4) $k$ is $V_{i+2}$ or $W_{i+2}=h$, and
$F(h)\ne F(k)$ excludes $h$. So $k=V_{i+2}$ and $d(b,k)=2$. Also $d(b,r)=2$: both are neighbours of $s$, and they are not adjacent by (F3), since $g(r)=g(b)$. Now $k$ and $r$ have the same distance from $b$ and from $t$. As $g(b)=i<T$, (F2) gives
$k=r$. But $g(k)\ne g(r)$.

*Case 2c: $i+1<D$ and $i=1$.* Now $b=x$, $r=z$, $s=S_2=W_2$, and $z$ is a neighbour of $s$. Let $q=V_2$, a neighbour of $x$. Here $F(x)=T$ and $F(s)=T-1$. We have $F(q)\ne T-1$ by (F2), since $q\ne s$. Also $F(q)\ne T$, since $a$ is a neighbour of $x$ with $F(a)=T$ and $q\ne a$. So $F(q)=T+1$. We show below that
$$
W_j=S_j\qquad(2\le j\le D).
$$
Then $W_D=S_D$ is a neighbour of $v$, so $F(v)\le T+2-D$. With $d(q,v)=D-2$ this gives $F(q)\le T$, a contradiction.

It remains to show $W_j=S_j$, by induction on $j$. It holds for $j=2$. Suppose it holds up to some $j$ with $2\le j<D$, and let $m=W_{j+1}$, a neighbour of $S_j$. If $F(m)=F(S_j)+1$, then (F2) at $S_j$ gives $m=x$ (if $j=2$) or $m=S_{j-1}$ (if $j\ge3$), which have the wrong distance from $a$. Suppose $F(m)=F(S_j)=T+1-j$. Let $o=Z_{j-1}$. It has the same value $F(o)=T+1-j$. We compare the distances from $s$. By (F5) and $g(m)-g(s)=j-1$ we have $d(s,m)=j-1$. Going through
$z=Z_1$ we get $d(s,o)\le1+(j-2)=j-1$. And $d(s,o)\ge F(s)-F(o)=j-2$. If $d(s,o)=j-2$, then $o$ would lie on a shortest path from $s$ to $t$. By (F2) that path starts $S_2,S_3,\dots$ without a choice, as long as $g<T$. So $o=S_j$, but $g(o)=j-1$. Hence $d(s,o)=j-1=d(s,m)$. As $g(s)=2<T$, (F2) gives $m=o$, but $g(m)=j+1$. So the only possible value is $F(m)=F(S_j)-1$, and $m=S_{j+1}$. This proves the claim of Step 5.

**Step 6 (the third vertex).** By Step 5, the near, level and far neighbours are $x,z,y$ for $v$ and $z,x,y$ for $t$. Further $g(v)=g(t)=T$, and $v$ and $t$ are adjacent. So $v$ and $t$ play symmetric roles. The vertex $u$ has the near neighbour $y$. Its level neighbour is $x$ or $z$, and by symmetry we may assume that it is $x$. Then $z$ is the far neighbour for $u$. Let
$E=g(u)\le T$, so $d(u,z)=E+1$, and let $U_1=x,U_2,\dots,U_E$ be the path of (F5) for $u$. It has $g(U_j)=j$ and $d(u,U_j)=E+1-j$.

We show $U_j=V_j$ for $1\le j\le E$. This holds for $j=1$. Suppose it holds for some $j<E$. Then $U_{j+1}$ is a neighbour of $V_j$ with $g=j+1$, so by (F4) it is $V_{j+1}$, as wanted, or $W_{j+1}$. In the second case $d(z,U_{j+1})\le j$, because $z=W_1$. So $d(u,z)\le j+(E-j)=E$, a contradiction.

So $V_E=U_E$ is a neighbour of $u$, and $g(u)=E$. If $E<T$, this contradicts (F3) for $v$. If $E=T$, then $V_E=v$, so $u$ and $t$ are both neighbours of $v$ with $g=T$. By (F1) $u=t$, a contradiction. So there are at most two exceptional vertices, and Theorem 3 is proved. $\square$

*How sharp is it?* An exhaustive computation over all connected graphs with a vertex of degree at least three gives the least number of bad pairs as $1,2,3,5,7,9$ for
$n=4,\dots,9$. So $n-3$ is the exact minimum for $n=4,5,6$ and not for $n=7,8,9$. For large $n$ the bound $n-3$ is weak. By Section 6 the least number is at least $(n+2)(n-4)/12$, so it grows at least like a constant times $n^2$. We do not know the exact minimum in general.

## 9. Proof of Theorem 2, the edge version

Here "resolve" means that any two different edges are told apart. We use Lemmas 4 and 5 in this sense.

**Paths and cycles.** *They have the same single vertices, pairs and triples that resolve as before, and so the same variances.* The source
states this too (Section 3.4 and Proposition 4.5). On the path let $e_i$ be the edge from $i$ to $i+1$. An end tells all edges apart. An inner vertex has distance
$0$ from two edges. If $s$ has the same distance from $e_i$ and $e_j$ with $i<j$, then $i<s\le j$ and $s-i-1=j-s$, so $i+j=2s-1$. Two different $s$ cannot satisfy this for the same $i,j$, so there are no bad pairs. On the cycle, two different edges $e_i,e_j$ have the same distance from $s$ exactly
when $i+j=2s-1$ modulo $n$. As $e_{s-1}$ and $e_s$ are such edges, no single vertex resolves, and $s,s'$ is a bad pair exactly when $2s=2s'$. This is the condition of Section 5.

**Other graphs.** Let $a$ have three neighbours $y_1,y_2,y_3$, and let $v$ be any vertex. The distance from $v$ to the edge $ay_i$ is $d(v,a)$ or $d(v,a)-1$. So two of the three edges have the same distance from $v$, and $v$ alone does not
resolve. Let $v\ne a$. All three edges have distance $0$ from $a$, so the pair $a,v$ is bad. This step is known ([6], Proposition 24, with $k=2$). This gives $N\ge n-1$ bad pairs, so $p\ge2/n$. By Lemmas 4 and 5
$$
\mathrm{Var}(M)\ge\frac n{(n-1)^2}+\frac{2n}{(n-2)^2}.
$$
This is larger than $n/(n-1)^2$ and larger than $2n/(n-2)^2$. For $n=4,6,8,10$ the second number is larger than the value of the path. So the minimisers are the same as in Theorem 1. $\square$

In the edge version every pair that contains a vertex of degree three or more is bad, and this is why the proof is so much shorter.

## 10. The maximum: known results and a formal check

The other half of the question asks for the maximum. **Its asymptotic answer was published before this study.** On 24 December 2026 Blake Stone posted a manuscript [2], labelled there as an AI-assisted research candidate, with a proof that, for all three versions,
$$
\mathrm{Var}(M^*(G))+E(M^*(G))\le n^2\sum_{j=1}^n\frac1{j^2},
$$
and that the maximum over connected graphs of order $n$ is $(\pi^2/6+o(1))n^2$. In the standard version $K_n$ and the star $K_{1,n-1}$ reach only $(\pi^2/6-1+o(1))n^2$, so they are not the maximisers for large $n$. That manuscript leaves the minimum open. It names no explicit order, and its author states that it has no Lean verification.

We reached the same conclusions independently, but later, and claim no credit for them. We add one thing that may serve as a check, an explicit family with a Lean proof.

**Proposition 6.** Let $r\ge22$, $k=2^r$ and $n=2k+1$. There is a connected graph $G_r$ of order $n$ with $\mathrm{Var}(M(G_r))\ge\frac45n^2$, while $\mathrm{Var}(M(K_n))\le\frac34n^2$.

*The graph.* Let $i,j$ run through the vectors of length $r$ over the field with two elements, with $i\cdot j$ the usual scalar product. The vertices are $c$ and all $(i,b)$ with $b\in\{0,1\}$. Two different vertices $(i,b)$ and $(j,b')$ are adjacent when $i\cdot j=0$. The vertex $c$ is adjacent to all $(i,0)$.

*Outline of the proof.* The vertices $(i,0)$ and $(i,1)$ are told apart only by themselves and by $c$. Every other pair of vertices is told apart by at least $k$ vertices. So the resolving time is close to the first time at which either $c$ has been drawn, or one of the two vertices has been drawn from each of the $k$ pairs. For a long while the second event is very unlikely, so $M$ behaves almost
like the waiting time for the single vertex $c$, whose variance is $n^2-n$. For $q=1-1/n$ the exact bounds are
$$
P(M>t)\le q^t+n^2\left(\tfrac35\right)^t\ \ (t\ge0),\qquad
P(M>t)\ge\tfrac{32}{33}\,q^t\ \ (t<4n),
$$
and they give $\frac45n^2$ through $\mathrm{Var}(M)=\sum_{s,t\ge0}\mathrm{Cov}(1_{\{M>s\}},1_{\{M>t\}})\ge2\sum_{0\le s<t<4n}P(M>t)\,P(M\le s)$. Inserted into $E(M^2)-E(M)^2$ directly, the same bounds give only about $0.76n^2$. For $K_n$ the variance is $\sum_{j=2}^n(n^2/j^2-n/j)\le\frac34n^2$. The full calculation is in the Lean file.

For small orders the remark in the source is right. Exhaustive computation over all connected graphs shows that for $4\le n\le9$ the maximisers in the standard version are exactly $K_n$ and $K_{1,n-1}$. (In the edge version this fails already for $n=4$, where the triangle with a pendant edge and $K_4$ minus an edge also have the largest variance $22/9$. For $n=5$ another graph has a larger variance than $K_5$ and $K_{1,4}$.) We have not located the order at which this stops. The bound $r\ge22$ is chosen for a simple proof and is far from the true crossover. For $n=1025$, that is $r=9$, simulation and a numerical computation give a variance of about $0.75n^2$ for $G_9$, against $0.64n^2$ for $K_n$.

## 11. What Lean checks

The Lean file proves the following for all finite connected graphs of the orders named.

- **Theorem 1 and Theorem 2, in full**, including the statement that equality holds exactly for the cycle or the path named. In
  particular it proves the values of the variance for these graphs.
- **Theorem 3.** The formal statement counts ordered pairs, so the bound there is $2(n-3)$.
- **Proposition 6**, and the exact formula for $\mathrm{Var}(M(K_n))$.

In Lean, $M$ is not a random variable on a probability space. $P(M>t)$ is defined by counting, as the proportion of the $n^t$ sequences of
$t$ vertices whose entries do not resolve $G$. The variance is defined by the two series
$$
E(M)=\sum_{t\ge0}P(M>t),\qquad E(M^2)=\sum_{t\ge0}(2t+1)\,P(M>t),
$$
and Lean also proves that they converge. That this agrees with the usual definition of the variance is a standard fact, and it is not part of the formal proof.
Lemma 4 appears in Lean as a computation with these series, not with the random times $T_k$. The second Lean file, the audit, states Theorems 1, 2 and 3 and a consequence of Proposition 6 again
without the definitions of the first file.

**Not checked by Lean:** the orders $n\le3$, the shorter proof for even $n\ge6$ in Section 6 and its bound $(n+2)(n-4)/12$, the bound $n/(n-1)^2+2n/(n-2)^2$ in Section 9 (Lean proves the weaker bound that Theorem 2 needs), the intermediate steps of the worked example and the table in Section 3, the statements about large $n$ and about the star in Section 10, all results of
exhaustive computation and simulation, and the credit to others. A small program that comes with this study confirms the table and tests the bounds on small and random graphs. A second program did the exhaustive
computations for $4\le n\le9$.

## 12. Prior work and credit

- The random resolving time, the splitting into the times $T_k$, the variances of paths and cycles in both versions, and the question are due to Geneson, Lu and Worley [1]. The inequality $\mathrm{Var}(M)\ge n/(n-1)^2$ for graphs other than paths is one line from their formulas.
- The graphs without bad pairs were known. Garijo, González and Márquez [3], Theorem 2.5, state that every two vertices resolve $G$ if and only if $G$ is a path or an odd cycle. Jannesari and Omoomi [4] attribute the case of graphs other than paths to Chartrand and Zhang [5], which we have not read. So for odd $n$ and the standard version, Theorem 1 is a short combination of known facts. An expert would find it routine.
- Theorem 4.4 of [3] lists the graphs for which three is the least $k$ such that every $k$ vertices resolve. They are the even cycles, the star $K_{1,3}$ and two finite families. This is related to the even case, but it does not count bad pairs.
- More important for the even case is Proposition 3.5 of [3]. It bounds the number of vertices of a graph that is neither a path nor a cycle by a linear function of the least $k$ such that every $k$ vertices resolve. The covering in its proof gives the short proof of Theorem 1 for even $n\ge6$ in Section 6, and Theorem 3 for $n\ge11$. So the even case, too, is a short combination of known facts with Lemmas 4 and 5.
- Two facts about the edge version are due to Kelenc, Tratnik and Yero [6]. One vertex tells all edges apart only on a path (Remark 1, stated there without proof). A smallest set that tells all edges apart, with $k$ vertices, contains no vertex of degree greater than $2^{k-1}$ (Proposition 24). For $k=2$ the second fact gives the bad pairs of Section 9. So Theorem 2 is a short combination of known facts with Lemmas 4 and 5.
- Waiting times of this kind for arbitrary families of sets are studied by Wild, Janson, Wagner and Laurie [7], who give a formula for the variance.
- The asymptotic maximum is due to Stone [2].
- The variances of paths, cycles and complete graphs, in both versions, had already been proved in Lean in the repository that accompanies the source [8]. Its status page lists the extrema of the variance among the open questions.

We found no earlier statement of the minimisers for even $n$, of the minimisers in the edge version, or of the bound $n-3$ for $n\le10$. An expert who knows [3] would find Theorems 1 and 2 routine. This is a verified note, and we claim no discovery. Novelty is not established.

## 13. Limits

- The mixed version of the minimum is open here.
- The exact maximisers for each order $n\ge10$ are not determined here, and neither is the order at which $K_n$ and the star stop being maximisers.
- The exact least number of bad pairs in Theorem 3 is not known to us for $n\ge10$.
- The question asks for graphs that minimise the variance. We say nothing about how close other graphs come, beyond the bound of Lemma 4.

## References

1. J. Geneson, H. Lu and K. Worley, *Probabilistic metric dimension of graphs*, [arXiv:2612.35538v1](https://arxiv.org/abs/2612.35538v1), 2026.
2. B. Stone, *Sharp asymptotic maximal variance for probabilistic metric dimension*, manuscript, 24 December 2026, [GitHub](https://github.com/blakestone-x/math/tree/0502a6a4242b2a6d9bfda9443e1b007bc8535beb/Graph-Theory/Geneson-Lu-Worley-Q86-Maximal-Variance-Asymptotic-20261224).
3. D. Garijo, A. González and A. Márquez, *The resolving number of a graph*, Discrete Mathematics and Theoretical Computer Science 15:3 (2013), 155–166, [doi:10.46298/dmtcs.615](https://doi.org/10.46298/dmtcs.615). We used the preprint [arXiv:1309.0252v1](https://arxiv.org/abs/1309.0252v1).
4. M. Jannesari and B. Omoomi, *On randomly k-dimensional graphs*, [arXiv:1103.3169v1](https://arxiv.org/abs/1103.3169v1), 2011.
5. G. Chartrand and P. Zhang, *On the chromatic dimension of a graph*, Congressus Numerantium 145 (2000), 97–108. Known to us through [4].
6. A. Kelenc, N. Tratnik and I. G. Yero, *Uniquely identifying the edges of a graph: the edge metric dimension*, Discrete Applied Mathematics 251 (2018), 204–220, [doi:10.1016/j.dam.2018.05.052](https://doi.org/10.1016/j.dam.2018.05.052). We used the preprint [arXiv:1602.00291v1](https://arxiv.org/abs/1602.00291v1), and the numbers in the text are those of the preprint.
7. M. Wild, S. Janson, S. Wagner and D. Laurie, *Coupon collecting and transversals of hypergraphs*, Discrete Mathematics and Theoretical Computer Science 15:2 (2013), 259–270, [doi:10.46298/dmtcs.608](https://doi.org/10.46298/dmtcs.608).
8. H. Lu, *Probabilistic metric dimension: Lean formalization*, repository, 2026, [GitHub](https://github.com/Lst0621/prob_metric_dim_proof), read on 25 December 2026.
