# Convex sets of state overlaps and graphs without a $K_4$ minor

AI-generated research · No human or peer review · Novelty not established

**Summary.** Put a quantum state on every vertex of a graph and write on every edge the overlap of its two states. Which lists of numbers can appear, and is the average of two possible lists again possible? A thesis from 2025 states that for quantum states the set of possible lists is convex for every graph, and it leaves three related conjectures and an open question. We show that this set is convex exactly when the graph has no $K_4$ minor. If all states share one eigenbasis, the set is convex exactly when every component of the graph is a star or a single vertex. So the conjectures fail in general, and we say for which graphs they hold. The first result follows in a few lines from published results (Section 10), but we have not seen it stated. What we add is an inequality for four mixed states, and, for states with one common eigenbasis, the failure on the triangle. Our inequality for four states also answers a question of Galvão and Brod from 2020. That part is known: a public repository gave the answer in October 2026 [7].

## 1. The question

The state of a finite quantum system is described by a **density matrix**: a complex $d\times d$ matrix $\rho$ that is positive semidefinite and has trace $1$. It is **pure** if $\rho=\psi\psi^*$ for a unit vector $\psi$. The **overlap** of two states is the number $\operatorname{Tr}(\rho\sigma)$, which lies between $0$ and $1$. For pure states it equals $|\langle\psi,\varphi\rangle|^2$ and says how alike the two states are. For mixed states it does not say this, because a mixed state has an overlap smaller than $1$ with itself. The overlap can be measured directly, without first finding out what the states are.

Suppose we have several states and know the overlaps of some of the pairs. We draw a graph $G$ with one vertex for each state and one edge for each known pair. All graphs here are finite, without loops or double edges. A list of overlaps is then a function $r$ that gives each edge $uv$ a number $r_{uv}$ in $[0,1]$. The following sets are defined in Chapter 7 of the thesis [1] (Definition 7.8 and equations (7.2) to (7.4)).

- $Q(G)$ is the set of all $r$ that come from density matrices $\rho_v$ of some common size $d$. This means that $r_{uv}=\operatorname{Tr}(\rho_u\rho_v)$ on every edge. We say that the states **realise** $r$.
- $Q(G)|_{\rm pure}$ is the set of all $r$ that can be realised by pure states.
- $Q(G)|_{\rm inc}$ is the set of all $r$ that can be realised by states which are all diagonal in one common orthonormal basis. Such families are called **incoherent**. They behave like ordinary probability distributions.

A fourth set comes from classical probability. Give every vertex a label. The labelling defines a list $r$ with $r_{uv}=1$ if $u$ and $v$ have the same label, and $r_{uv}=0$ otherwise. The **event graph polytope** $C(G)$ is the convex hull of these lists, that is, the set of all their weighted averages. The thesis describes the same $0/1$ lists by a condition on paths (Definition 6.3): two adjacent vertices that are joined by a path of edges with value $1$ must have value $1$ themselves.

A set is **convex** if it contains, with any two points, all weighted averages of the two. Convexity matters here because a closed convex set is described completely by linear inequalities, and linear inequalities are easy to test in an experiment.

**What the source says.** We quote version 1 of the thesis, the only version on the arXiv on 25 December 2026.

- Corollary 7.15 (p. 160): "Let $G$ be any event graph. Then, the set $Q(G)$ is a convex subset of $[0,1]^{|E(G)|}$."
- Conjecture 7.22 (p. 164): "Let $G$ be any event graph. Then, $Q(G)|_{\rm pure}$ is a convex set."
- Conjecture 7.23 (p. 165): "Let $G$ be any event graph. Then, $Q(G) = \mathrm{ConvHull}(Q(G)|_{\rm pure})$, in other words, all quantum realizable edge-weightings are given by the convex hull of pure state realizable edge weightings."
- Conjecture 7.39 (p. 176): "Let $G$ be any event graph. Then, the set $Q(G)|_{\rm inc}$ is a convex set."
- First open problem on p. 200: "Does the set equality $C(G)=Q(G)|_{\rm inc}$ holds for every event graph $G$? This can be considered the most relevant open problem in our formalism."

An event graph is any finite simple graph. The thesis invites readers to prove its conjectures or to give counterexamples (p. 200). It proves that $Q(G)|_{\rm inc}$ is always contained in $C(G)$ (Lemma 7.38), and that Conjecture 7.39 would imply equality (Theorem 7.40). It also remarks that the consequences drawn from Conjecture 7.39 would fail if the conjecture did (p. 177).

**What was already known.** Galvão and Brod [3] had asked whether bounds for three states at a time, used repeatedly, give the best possible bounds for an unknown overlap. The answer is no. It was published on 29 October 2026 in the repository the-omega-institute/trureturing [7], with four states whose missing overlap must be $\tfrac14$ although the three-state bounds allow everything from $0$ to $\tfrac12$. Our Theorem 3 leads to the same answer, and we claim no credit for it (Section 8). We found no earlier text that answers the questions of the thesis listed above. But Theorem 2 follows from published results in a few lines. Section 10 gives the derivation. We did not derive Theorem 3 or the triangle in Theorem 1 from earlier results. For pure states, the test in Corollary 4 was announced on 30 November 2026 in the abstract of a record on Zenodo [16].

## 2. The results

A graph $G$ has a **$K_4$ minor** if there are four disjoint sets of vertices, each connected inside $G$, with an edge of $G$ between any two of the sets. For example, the complete graph $K_4$ has one. Trees and cycles have none, and neither has a polygon cut into triangles by diagonals that do not cross.

**Theorem 1.** For every finite graph $G$ the following are equivalent.

- (a) $Q(G)|_{\rm inc}$ is convex.
- (b) $Q(G)|_{\rm inc}=C(G)$.
- (c) Every edge of $G$ has an endpoint of degree one. In other words, every component of $G$ is a star or a single vertex.

**Theorem 2.** For every finite graph $G$ the following are equivalent.

- (a) $Q(G)$ is convex.
- (b) $Q(G)|_{\rm pure}$ is convex.
- (c) $Q(G)$ is the convex hull of $Q(G)|_{\rm pure}$.
- (d) $C(G)$ is contained in $Q(G)$.
- (e) $G$ has no $K_4$ minor.

If they hold, then $Q(G)=Q(G)|_{\rm pure}$.

**Theorem 3.** Let $a,b,c,d$ be density matrices of the same size with $\operatorname{Tr}(ac)=\operatorname{Tr}(ad)=\operatorname{Tr}(bd)=0$. Then
$$
\operatorname{Tr}(bc)\le\bigl(1-\operatorname{Tr}(ab)\bigr)\bigl(1-\operatorname{Tr}(cd)\bigr).
$$

For graphs without a $K_4$ minor there is also an explicit test. Write $\theta_{uv}=\arccos\sqrt{r_{uv}}$, an angle between $0$ and $\pi/2$.

**Corollary 4.** Let $G$ be a finite graph without a $K_4$ minor and let $r$ give each edge a number in $[0,1]$. Then $r$ is in $Q(G)$ if and only if, on every cycle of $G$, each angle $\theta_e$ is at most the sum of the other angles of that cycle. In that case $r$ can be realised by unit vectors in $\mathbb R^3$.

**What this means for the source.** Conjectures 7.22, 7.23 and 7.39 are false as stated, and the answer to the open problem is no. Theorems 1 and 2 say for which graphs the statements are true. The smallest graphs for which they fail are the triangle and the path with four vertices for the incoherent set, and $K_4$ for the other two. Corollary 7.15 is also false for $K_4$. Section 8 explains where its proof breaks. The inclusion of $Q(G)|_{\rm inc}$ in $C(G)$ is not affected, so a list outside $C(G)$ still proves that the states are not incoherent.

## 3. Two worked examples

**Four quantum states.** Let $e_0,e_1,e_2$ be orthogonal unit vectors, and take all six pairs of four states $a,b,c,d$.

- First list: $a=b=e_0$ and $c=d=e_1$. Then $ab=cd=1$, and the other four overlaps are $0$.
- Second list: $b=c=e_0$, $a=e_1$, $d=e_2$. Then $bc=1$, and the other five overlaps are $0$.

Here $ab$ is short for the overlap of $a$ and $b$. The average of the two lists is
$$
ab=bc=cd=\tfrac12,\qquad ac=bd=ad=0.
$$
Can four pure states have these overlaps? The unit vectors $a$ and $d$ are orthogonal. The vector $b$ is orthogonal to $d$, and half of its squared length lies in the direction of $a$. So $b=\beta a+b'$, where $b'$ is orthogonal to $a$ and $d$ and has squared length $\tfrac12$. In the same way $c=\gamma d+c'$, where $c'$ is orthogonal to $a$ and $d$ and has squared length $\tfrac12$. Hence $\langle b,c\rangle=\langle b',c'\rangle$, and
$$
|\langle b,c\rangle|^2\le\tfrac12\cdot\tfrac12=\tfrac14<\tfrac12 .
$$
So the average is impossible for pure states. Theorem 3 gives the same bound for all density matrices. Any three of the four states cause no problem: each triple of numbers in the average can be realised by three states. The obstruction needs all four.

**Four probability distributions.** Take the path $a-u-v-b$. The labellings $\{a,u\},\{v,b\}$ and $\{a,u,v,b\}$ give the lists $(1,0,1)$ and $(1,1,1)$, with average $(1,\tfrac12,1)$. For diagonal states an overlap is $\sum_ip_i q_i$, where $p$ and $q$ are probability distributions. It equals $1$ only if both are concentrated on the same single point. So the values $1$ on $au$ and on $vb$ force $u$ and $v$ to be concentrated on single points. Then their overlap is $0$ or $1$, and never $\tfrac12$. For quantum states the list $(1,\tfrac12,1)$ is easy: take $a=u=e_0$ and $v=b=(e_0+e_1)/\sqrt2$.

## 4. Proof of Theorem 3

We use three facts about positive semidefinite matrices $X,Y$. First, $\operatorname{Tr}(XY)=0$ implies $XY=0$. Second, $\operatorname{Tr}(XY)\le\operatorname{Tr}(X)\operatorname{Tr}(Y)$. Third, a density matrix $\rho$ satisfies $\rho\le1$, so $\rho-\rho^2$ is positive semidefinite.

By the first fact, $ac=ca=0$, $bd=db=0$ and $ad=da=0$. Put $N=1-a$ and $M=1-d$. These matrices are positive semidefinite and commute, and
$$
MbM=b,\qquad NcN=c.
$$
The trace of a product does not change when the factors are rotated. Hence
$$
\operatorname{Tr}(bc)=\operatorname{Tr}(MbM\,NcN)=\operatorname{Tr}(NM\,b\,MN\,c)=\operatorname{Tr}(MN\,b\,NM\,c)=\operatorname{Tr}(NbN\,McM).
$$
By the second fact this is at most $\operatorname{Tr}(NbN)\operatorname{Tr}(McM)$. Since $N-N^2=a-a^2$ is positive semidefinite,
$$
\operatorname{Tr}(NbN)=\operatorname{Tr}(N^2b)\le\operatorname{Tr}(Nb)=1-\operatorname{Tr}(ab).
$$
In the same way $\operatorname{Tr}(McM)\le1-\operatorname{Tr}(cd)$. $\square$

## 5. Proof of Theorem 2: graphs with a $K_4$ minor

**Step 1. Two inclusions that hold for every graph.** Each overlap $\operatorname{Tr}(\rho_u\rho_v)$ with $u\ne v$ is linear in $\rho_u$ and in $\rho_v$. Every density matrix is a weighted average of pure states. If we replace the states one vertex at a time by such averages, we see that every list in $Q(G)$ is a weighted average of lists in $Q(G)|_{\rm pure}$. A diagonal density matrix is a weighted average of the projectors on the basis vectors. A family of basis vectors gives the list of a labelling. Therefore
$$
Q(G)\subseteq\mathrm{ConvHull}\bigl(Q(G)|_{\rm pure}\bigr),\qquad Q(G)|_{\rm inc}\subseteq C(G).\qquad(1)
$$
Conversely, the list of any labelling is realised by basis vectors, one for each label. So it lies in $Q(G)|_{\rm pure}$ and in $Q(G)|_{\rm inc}$.

**Step 2. The impossible average.** Let $G$ have a $K_4$ minor with the four sets $A,B,C,D$. Consider two labellings. In the first, $A\cup B$ has one label, $C\cup D$ has a second label, and every other vertex has a label of its own. In the second, $B\cup C$ has one label, $A$ has a second, $D$ has a third, and every other vertex has a label of its own. Let $r$ be the average of the two lists. Then

- $r=1$ on every edge inside one of the four sets,
- $r=\tfrac12$ on every edge between $A$ and $B$, between $B$ and $C$, and between $C$ and $D$,
- $r=0$ on every edge between $A$ and $C$, between $A$ and $D$, and between $B$ and $D$.

**Step 3. It is not in $Q(G)$.** Suppose density matrices realise $r$. If $\operatorname{Tr}(\rho\sigma)=1$, then
$$
\operatorname{Tr}\bigl((\rho-\sigma)^2\bigr)=\operatorname{Tr}(\rho^2)+\operatorname{Tr}(\sigma^2)-2\le0,
$$
so $\rho=\sigma$. Each of the four sets is connected, so all its vertices carry the same state. Call the four states $a,b,c,d$. There is an edge between any two of the sets, so $ab=bc=cd=\tfrac12$ and $ac=ad=bd=0$. Theorem 3 gives $\tfrac12\le\tfrac14$, a contradiction.

**Step 4. Conclusion.** The list $r$ is in $C(G)$ but not in $Q(G)$, so (d) fails. It is the average of two lists that lie in $Q(G)|_{\rm pure}$ and in $Q(G)$, so (a) and (b) fail. It lies in the convex hull of $Q(G)|_{\rm pure}$, so (c) fails. Hence each of (a), (b), (c), (d) implies (e).

## 6. Proof of Theorem 2: graphs without a $K_4$ minor

**Step 1. Three pure states.** For $x,y,z$ in $[0,1]$ put
$$
D(x,y,z)=1-x-y-z+2\sqrt{xyz}=(1-x)(1-y)-\bigl(\sqrt z-\sqrt{xy}\bigr)^2 .
$$
Let $u,v,w$ be unit vectors with $|\langle u,v\rangle|^2=x$, $|\langle u,w\rangle|^2=y$ and $|\langle v,w\rangle|^2=z$. The Cauchy–Schwarz inequality for the parts of $v$ and $w$ orthogonal to $u$ gives
$$
\bigl|\langle v,w\rangle-\langle v,u\rangle\langle u,w\rangle\bigr|^2\le(1-x)(1-y).
$$
The left side is at least $(\sqrt z-\sqrt{xy})^2$, so $D(x,y,z)\ge0$.

**Step 2. The three-state region is convex.** Let $T$ be the set of all $(x,y,z)$ in $[0,1]^3$ with $D(x,y,z)\ge0$, and let
$$
F(x,y)=\bigl(\sqrt{xy}+\sqrt{(1-x)(1-y)}\bigr)^2 .
$$
We claim that $T$ is the set of points in the cube with $z\le F(x,y)$ and $x\le F(y,z)$. If $D\ge0$, then $\sqrt z\le\sqrt{xy}+\sqrt{(1-x)(1-y)}$, which is the first inequality. The second follows in the same way, because $D$ is symmetric. For the converse, suppose that both inequalities hold and $D<0$. The first inequality excludes $\sqrt z-\sqrt{xy}>\sqrt{(1-x)(1-y)}$, so
$$
\sqrt z<\sqrt{xy}-\sqrt{(1-x)(1-y)}\le\sqrt x .
$$
In the same way the second inequality gives $\sqrt x<\sqrt{yz}\le\sqrt z$. This is a contradiction.

It remains to show that $F$ is concave. Expanding the square,
$$
F(x,y)=xy+(1-x)(1-y)+2\sqrt{x(1-x)}\sqrt{y(1-y)} .
$$
Take two points $(x_i,y_i)$ with weights $s,t\ge0$, $s+t=1$, and let $(\bar x,\bar y)$ be their average. Put $A_i=\sqrt{x_i(1-x_i)}$ and $B_i=\sqrt{y_i(1-y_i)}$. Then
$$
\begin{aligned}
\bar x(1-\bar x)&=sA_1^2+tA_2^2+st(x_1-x_2)^2,\\
\bar y(1-\bar y)&=sB_1^2+tB_2^2+st(y_1-y_2)^2,\\
\bar x\bar y&=sx_1y_1+tx_2y_2-st(x_1-x_2)(y_1-y_2),
\end{aligned}
$$
and the last line also holds with $1-x$ and $1-y$ in place of $x$ and $y$. So $sF(x_1,y_1)+tF(x_2,y_2)\le F(\bar x,\bar y)$ is the same as
$$
sA_1B_1+tA_2B_2+st(x_1-x_2)(y_1-y_2)\le\sqrt{\bar x(1-\bar x)}\,\sqrt{\bar y(1-\bar y)} .
$$
This is the Cauchy–Schwarz inequality with the weights $s$, $t$ and $st$. So $F$ is concave, and $T$ is convex.

**Step 3. Adding one vector.** Let $u,v$ be unit vectors with $|\langle u,v\rangle|^2=z$, and let $D(x,y,z)\ge0$. We construct a unit vector $w$ with $|\langle u,w\rangle|^2=x$ and $|\langle v,w\rangle|^2=y$. Multiply $v$ by a number of absolute value $1$, so that $\langle u,v\rangle=Z$ with $Z=\sqrt z\ge0$. This changes no overlap. Put $X=\sqrt x$, $Y=\sqrt y$, and let $e$ be a unit vector orthogonal to $u$ and $v$.

If $Z<1$, take $w=su+tv+ge$ with
$$
s=\frac{X-YZ}{1-Z^2},\qquad t=\frac{Y-XZ}{1-Z^2}.
$$
Then $\langle u,w\rangle=s+tZ=X$ and $\langle v,w\rangle=sZ+t=Y$. Moreover
$$
\|su+tv\|^2=sX+tY=\frac{X^2+Y^2-2XYZ}{1-Z^2}\le1,
$$
where the last inequality is $D(x,y,z)\ge0$. So we can choose $g\ge0$ with $\|w\|=1$. If $Z=1$, then $v=u$, and $D\ge0$ forces $X=Y$. Take $w=Xu+ge$ with $g=\sqrt{1-X^2}$.

**Step 4. The order of the vertices.** If $G$ has no $K_4$ minor, then there are a graph $H$ on the same vertices that contains all edges of $G$, and an order of the vertices, such that every vertex has at most two earlier neighbours in $H$, and if there are two, then they are adjacent in $H$. Graphs with this property are called partial 2-trees, and the statement is classical [5, 6]. Here is a proof.

It is enough to find in every graph without a $K_4$ minor a vertex $v$ with at most two neighbours. We delete $v$, and if it had two neighbours, we join them. This creates no $K_4$ minor, because it amounts to contracting an edge at $v$. We continue with the smaller graph, and put $v$ last in the order.

Suppose that there is no such vertex. Then every vertex has at least three neighbours. Among all longest paths $x_0x_1\dots x_k$ and all $i\ge2$ for which $x_0x_i$ is an edge, choose a path and an $i$ with $i$ as small as possible. All neighbours of $x_0$ lie on the path, because the path is longest. There are at least three of them, so $x_0x_j$ is an edge for some $j>i$. The path
$$
x_{i-1}\,x_{i-2}\dots x_0\,x_i\,x_{i+1}\dots x_k
$$
is also longest, so all neighbours of $x_{i-1}$ lie on it. Two of them are $x_{i-2}$ and $x_i$. By the choice of $i$, no other neighbour of $x_{i-1}$ is among $x_0,\dots,x_{i-3}$. So $x_{i-1}x_l$ is an edge for some $l>i$. Now the four sets
$$
\{x_0,\dots,x_{i-2}\},\quad\{x_{i-1}\},\quad\{x_i\},\quad\{x_{i+1},\dots,x_k\}
$$
are connected, and there is an edge between any two of them. This is a $K_4$ minor, a contradiction.

**Step 5. Conclusion.** Let $G$ have no $K_4$ minor and let $H$ be as in Step 4. Let $T(H)$ be the set of all lists on the edges of $H$ with values in $[0,1]$ and with $D\ge0$ on every triangle of $H$. By Step 1, $Q(H)|_{\rm pure}\subseteq T(H)$. Conversely, let $r$ be in $T(H)$. Choose the unit vectors one after another in the given order. If a vertex has two earlier neighbours, they are adjacent in $H$, and Step 3 gives the new vector. If it has one earlier neighbour $u$, take $w=\sqrt{r_{uw}}\,u+\sqrt{1-r_{uw}}\,e$ with $e$ orthogonal to $u$. If it has none, take any unit vector. So $Q(H)|_{\rm pure}=T(H)$.

By Step 2 the set $T(H)$ is convex. We get $Q(G)|_{\rm pure}$ from $Q(H)|_{\rm pure}$ by forgetting the values on the edges that are not in $G$. This is a linear map, so $Q(G)|_{\rm pure}$ is convex, which is (b). Now (1) shows that $Q(G)$ is contained in $Q(G)|_{\rm pure}$, so the two sets are equal, and (a) and (c) hold. Finally $Q(G)$ is convex and contains the list of every labelling, so it contains $C(G)$, which is (d). $\square$

**Three real dimensions are enough.** In Steps 3 and 5 the new vector needs only one direction $e$ orthogonal to at most two earlier vectors, and all coefficients can be real. So all vectors can be chosen in $\mathbb R^3$, and real states realise the same lists as complex ones. A triangle with three overlaps $0$ shows that two dimensions are not enough.

**Proof of Corollary 4.** With $x=\cos^2\alpha$ and $y=\cos^2\beta$ we have $F(x,y)=\cos^2(\alpha-\beta)$. By Step 2, $D(x,y,z)\ge0$ holds exactly when each of the three angles $\arccos\sqrt x$, $\arccos\sqrt y$, $\arccos\sqrt z$ is at most the sum of the other two.

Let $r$ be in $Q(G)$. By Theorem 2 it is realised by unit vectors $\psi_v$. By Step 1 the angles $\arccos|\langle\psi_u,\psi_v\rangle|$ satisfy the triangle inequality for any three vertices, adjacent or not. Going along a cycle, we see that each angle is at most the sum of the others.

Conversely, let the angles satisfy the condition on all cycles. For vertices $u\ne v$ let $\delta(u,v)$ be the smallest sum of angles along a path from $u$ to $v$, or $\pi/2$ if this is smaller or if there is no path. Then $\delta$ satisfies the triangle inequality. If $uv$ is an edge, then $\delta(u,v)=\theta_{uv}$: any other path from $u$ to $v$ without repeated vertices forms a cycle with the edge $uv$, so its sum is at least $\theta_{uv}$. Hence the list $\cos^2\delta$ on the edges of $H$ lies in $T(H)=Q(H)|_{\rm pure}$, and it agrees with $r$ on $G$. So $r$ is in $Q(G)$, and the vectors can be taken in $\mathbb R^3$. $\square$

## 7. Proof of Theorem 1

A family of states that are diagonal in one basis is a family of probability distributions $p_v$, and the overlap of $u$ and $v$ is $\sum_ip_u(i)p_v(i)$. By Section 5, Step 1, the set $Q(G)|_{\rm inc}$ is contained in $C(G)$ and contains the list of every labelling. So it is convex if and only if it equals $C(G)$. This shows that (a) and (b) are equivalent.

**If (c) fails, then (b) fails.** Let $uv$ be an edge, let $a\ne v$ be another neighbour of $u$, and let $b\ne u$ be another neighbour of $v$.

*Case $a\ne b$.* Average the labelling in which $\{a,u\}$ and $\{v,b\}$ are the two classes with more than one vertex and the labelling in which $\{a,u,v,b\}$ is the only such class. The result has $r_{au}=r_{vb}=1$ and $r_{uv}=\tfrac12$. As in Section 3, this is impossible for probability distributions.

*Case $a=b$.* Take the labellings in which $\{a,u\}$, or $\{a,v\}$, or $\{a,u,v\}$ is the only class with more than one vertex, each with weight $\tfrac13$. The result has $r_{au}=r_{av}=\tfrac23$ and $r_{uv}=\tfrac13$. Suppose that distributions $p,q,s$ at $a,u,v$ realise it. Then
$$
\sum_ip(i)\Bigl(\tfrac43-q(i)-s(i)\Bigr)=\tfrac43-\tfrac23-\tfrac23=0 .
$$
Since $q(i)s(i)\le\sum_jq(j)s(j)=\tfrac13$, each bracket is at least $1+q(i)s(i)-q(i)-s(i)=(1-q(i))(1-s(i))\ge0$. So whenever $p(i)>0$, the bracket is $0$, and therefore $q(i)=1$ or $s(i)=1$. Say $q(i)=1$. Then $q$ is concentrated on $i$. Every $j\ne i$ has $q(j)=0$, so its bracket is $\tfrac43-s(j)>0$, and hence $p(j)=0$. So $p$ is concentrated on $i$ as well and $r_{au}=1$, a contradiction. The case $s(i)=1$ is the same.

**If (c) holds, then (b) holds.** We realise every list $r$ with values in $[0,1]$. Every edge has an endpoint of degree one. Call one such endpoint the leaf of the edge, and the other endpoint its centre. Use the vertices as the points on which the distributions live. Let every vertex that is not a leaf have the distribution concentrated on itself. Let a leaf $u$ with centre $v$ have the value $r_{uv}$ at the point $v$ and the value $1-r_{uv}$ at the point $u$. Then the overlap of $u$ and $v$ is $r_{uv}$. So $Q(G)|_{\rm inc}$ contains all lists with values in $[0,1]$, and in particular $C(G)$. $\square$

## 8. The gap in the source, and some remarks

**Where the proof of Corollary 7.15 breaks.** The corollary is deduced from Theorem 7.13 of the thesis (p. 158), which concerns traces of products of $m$ states. For overlaps $m=2$. To average two families $\rho_i$ and $\sigma_i$ with weights $p$ and $1-p$, the proof uses the block matrices
$$
a\rho_i\oplus b\sigma_i\oplus c\,|i\rangle\langle i|,\qquad a=p^{1/m},\quad b=(1-p)^{1/m},\quad c=1-a-b .
$$
For $m\ge2$ and $0<p<1$ we have $a>p$ and $b>1-p$, so $c<0$. The third block is then negative, and the matrices are not density matrices. The rest of the computation is correct. The gap cannot be closed for overlaps, because by Theorem 2 the statement itself fails for $K_4$. So Theorem 7.13 and Corollary 7.15 are false as stated. The same holds for Corollary 7.16, the version for real states, because the two lists averaged in Section 3 come from real vectors. The thesis itself notes before the theorem that one would first expect such sets not to be convex (p. 158).

If the condition $\operatorname{Tr}\rho=1$ is dropped, then the first two blocks alone give a correct proof of convexity. This is the form in which a later preprint by the same author [2] states and proves the result (version 3, Supplemental Material A). That preprint says that the sets for normalised states are "significantly more challenging to analyze".

**What we do not decide.** Corollary 7.14 of the thesis concerns the values of a single trace $\operatorname{Tr}(\rho_1\cdots\rho_n)$. Its proof has the same gap, but our examples say nothing against the statement, and it has been proved in another way [4]. Conjecture 7.21 says that every boundary point of $Q(G)$ is realised by pure states. It is true if $G$ has no $K_4$ minor, because then $Q(G)=Q(G)|_{\rm pure}$, and this set is closed. For graphs with a $K_4$ minor we do not decide it.

**No linear test sees the gap.** The point of Section 3 is an average of two points of $Q(K_4)$, so it satisfies every linear inequality that holds on all of $Q(K_4)$. No linear inequality for quantum states can exclude it, although no four states realise it.

**Mixing.** If the preparation may use shared randomness, that is, if one averages the lists of several incoherent families, then exactly the points of $C(G)$ appear. The preprint [2] makes the same observation. Theorem 1 says that without shared randomness some points of $C(G)$ are missing, unless every component of $G$ is a star or a single vertex.

**Closure.** Taking limits does not help. Let $a,b,c,d$ be any density matrices and let $\varepsilon$ be the largest of $\operatorname{Tr}(ac)$, $\operatorname{Tr}(ad)$, $\operatorname{Tr}(bd)$. Then
$$
\operatorname{Tr}(bc)\le\bigl(1-\operatorname{Tr}(ab)\bigr)\bigl(1-\operatorname{Tr}(cd)\bigr)+10\sqrt\varepsilon .
$$
To see this, let $\|X\|_1$ be the sum of the singular values of $X$. We have $\|db\|_1\le\|\sqrt d\|_2\,\|\sqrt d\sqrt b\|_2\,\|\sqrt b\|_2=\sqrt{\operatorname{Tr}(bd)}\le\sqrt\varepsilon$, where $\|X\|_2^2=\operatorname{Tr}(X^*X)$, and the same bound holds for $ac$ and $ad$. So in the proof of Theorem 3 we get $\|b-MbM\|_1\le3\sqrt\varepsilon$, $\|c-NcN\|_1\le3\sqrt\varepsilon$ and $\|NM-MN\|_1\le2\sqrt\varepsilon$. The first two are used once and the third is used twice, and all other factors have norm at most $1$. In particular the point of Section 3 is not a limit of points of $Q(K_4)$.

**Infinite dimension.** The thesis works in finite dimension. The proof of Theorem 3 is also valid for density operators on an infinite-dimensional Hilbert space, and so are the proofs that convexity fails.

**Fixed dimension.** The thesis expects that for some $G$ and $d$ the set of lists realised by $d\times d$ states is not convex (p. 201). This is so for every $d\ge2$. For $d\ge3$ take $K_4$, since the two lists of Section 3 need only three dimensions. For $d=2$ take $K_4$ and attach one new vertex by an edge to each of its four vertices. States of size $2$ correspond to vectors $s_v$ of length at most $1$ in $\mathbb R^3$, with overlap $(1+s_u\cdot s_v)/2$. If the overlap is $0$, the two vectors are opposite unit vectors. Consider the $16$ lists in which each $s_v$ on $K_4$ is $+e$ or $-e$ for a fixed unit vector $e$, and each new vertex has the opposite vector. Their average has the value $0$ on the four new edges and $\tfrac12$ on the six edges of $K_4$. It would need four unit vectors in $\mathbb R^3$ that are orthogonal to each other, and these do not exist.

**An older question about inferring overlaps.** Galvão and Brod [3] asked in 2020 whether repeated use of the three-state conditions gives the best possible bounds for an unknown overlap (Section II.B). Theorem 3 shows that it does not. If $ab=cd=\tfrac12$ and $ac=ad=bd=0$ are known, then the three-state conditions allow $0\le bc\le\tfrac12$, but the exact range is $0\le bc\le\tfrac14$. The value $\tfrac14\cos^2t$ is attained by $a=e_0$, $d=e_3$, $b=(e_0+e_1)/\sqrt2$ and $c=(e_3+\cos t\,e_1+\sin t\,e_2)/\sqrt2$. **This answer is known.** The repository [7] published it before us, with four states for which the missing overlap must be $\tfrac14$ while the three-state conditions allow $0$ to $\tfrac12$, and reports a Lean proof. We found it only after our own example and claim no credit for the answer. For pure states the published example also excludes the average in Section 3. After renaming the states, it says that $ab=bc=cd=\tfrac12$ and $ad=bd=0$ force $ac=\tfrac14$, while the average has $ac=0$. The issue and the pull request do not mention convexity or the thesis. Theorem 3 excludes the average for all density matrices.

## 9. What Lean checks and what is only written

Lean 4 with Mathlib checks the following statements, for matrices of any finite size.

- Theorems 1, 2 and 3 as stated above, including the last sentence of Theorem 2.
- The classical fact in Section 6, Step 4, that a graph without a $K_4$ minor is a partial 2-tree.
- That the lists of labellings are exactly the lists in Definition 6.3 of the thesis.
- That $Q(K_4)$ and $Q(K_4)|_{\rm pure}$ are not convex, and that $Q(P)|_{\rm inc}$ is not convex for the path $P$ with four vertices.
- The exact range $0\le bc\le\tfrac14$ in the last remark of Section 8.

The file `Audit.lean` states these results again from basic notions. Only written, and not checked by Lean, are Corollary 4, the statement on three real dimensions, the reformulation of Theorem 1 (c) with stars, all other remarks in Section 8, and the comparison with the sources. A small program tests several of the formulas with random matrices. It proves nothing.

## 10. Prior work and credit

**Overlaps.** The three-state condition $D\ge0$ for pure states, and the picture of $Q$ for the triangle as a convex body, are due to Galvão and Brod [3]. Event graphs and their polytopes are due to Wagner, Barbosa and Galvão [8], and the sets studied here and the conjectures are from the thesis [1]. Wagner, Peres, Cruzeiro and Galvão [9] (Lemma 6 and Theorem 7) wrote mixed states as averages of pure ones to show that pure states are optimal for linear functions on $Q(G)$. Their argument contains the first inclusion in (1). For the triangle, Theorem 2 gives the condition $D\ge0$ also for three mixed states of any size, as conjectured in [3] (Section II.A). This also follows from Theorem 7 of [9], because the region for three pure states is convex and closed.

**Descriptions of $C(G)$.** Three papers describe the values realised by incoherent states as the whole polytope. In [3] (caption of Figure 3), the polytope for the triangle "describes the region attainable by three states which are diagonal in a single basis". In [9] (p. 2), for any event graph, the edge weights "realizable by some set-incoherent ensemble" form "a full-dimensional convex polytope, denoted by $C(G)$", where an ensemble is a finite set of states. In [15] (p. 2), the polytope "corresponds to the points realized by sets of jointly diagonalizable normalized states in some Hilbert space", and the triangle is one of the examples. As worded, for one fixed state at each vertex, this does not agree with Theorem 1: for the triangle, the point $r_{12}=r_{13}=\tfrac23$, $r_{23}=\tfrac13$ is in the polytope and is not realised by incoherent states (Section 7). With shared randomness the description is correct for every event graph (Section 8). The definition of $C(G)$ in [8], by jointly distributed random variables, allows this, and [2] says it explicitly. We found no mention of shared randomness in [9] or [15]. In [3] (Section IV.A) there is a remark on classically correlated states, but it only says that they obey the same inequalities.

**The closest earlier example.** The preprint [2] (version 3, Supplemental Material) gives a set of incoherent values that is not convex, for the three numbers $\operatorname{Tr}(\rho_1^2)$, $\operatorname{Tr}(\rho_1\rho_2)$, $\operatorname{Tr}(\rho_2^2)$. The point is again $(1,\tfrac12,1)$, and our path example in Section 3 follows from it in one line: the value $1$ on $au$ forces $\rho_a=\rho_u$ and $\operatorname{Tr}(\rho_u^2)=1$, the value $1$ on $vb$ forces $\operatorname{Tr}(\rho_v^2)=1$, and then $\operatorname{Tr}(\rho_u\rho_v)=\tfrac12$ is excluded by [2]. So the case $a\ne b$ in Section 7, and with it the failure of Conjecture 7.39, follows from [2]. We found no earlier source for the other case, the triangle. The preprint connects the effect with repeated states in the list. Event graphs have no repetitions, and Theorem 1 shows that the effect occurs without them.

**Matrix completion.** A specialist will recognise Theorem 2 as a relative of the completion problem for positive semidefinite matrices. There, the entries on the edges of $G$ are given, and one asks for the missing ones. For chordal graphs the answer is due to Grone, Johnson, Sá and Wolkowicz [10], and for cycles to Barrett, Johnson and Tarazaga [11]. For graphs without a $K_4$ minor Laurent [12] showed that angle conditions on the cycles are sufficient, and that they are not sufficient for any other graph. We know these results through [13] (Proposition 2.1) and [14]. Laurent and Varvitsiotis [14] (Theorem 1) also showed that three dimensions are enough exactly for the graphs without a $K_4$ minor. Corollary 4 can be derived from Laurent's theorem, applied to the matrix entries $\sqrt{r_{uv}}$, once Theorem 2 is known. In our setting only the absolute values of the entries are given, mixed states are allowed, and the question is whether the set of squared absolute values is convex.

**How Theorem 2 follows from published results.** Let $G$ have no $K_4$ minor, and let $H$ be as in Section 6, Step 4. By equation (4) of [3], the lists of three pure states on a triangle are exactly the points of $[0,1]^3$ with $D\ge0$. By the bounds (2) and (3) of [3], these are the points with $z\le f_+(x,y)$ and, if $x+y>1$, also $z\ge f_-(x,y)$, where $f_\pm=(\sqrt{xy}\pm\sqrt{(1-x)(1-y)})^2$. Appendix B of [3] states that $f_+$ is concave and that $f_-$ is convex. Since $f_-\ge0$, with $f_-=0$ on the line $x+y=1$, the lower bound is a convex function on the whole square, and so the set of these points is convex. The condition $D\ge0$ also says that the $3\times3$ matrix with diagonal entries $1$ and the other entries $\sqrt x,\sqrt y,\sqrt z$ is positive semidefinite. The graph $H$ is built from triangles, edges and single vertices by clique sums. So Lemma 4.1 of [13] shows: if $D\ge0$ on every triangle of $H$, then the numbers $\sqrt{r_{uv}}$ on the edges of $H$ are entries of a positive semidefinite matrix with diagonal entries $1$. The vectors of which it is the Gram matrix realise $r$. So $Q(H)|_{\rm pure}$ is given by one convex condition for each triangle, and $Q(G)|_{\rm pure}$ is a projection of it. By Lemma 6 of [9] and compactness, $Q(G)$ is contained in the convex hull of $Q(G)|_{\rm pure}$. The lists of labellings lie in $Q(G)$, so $C(G)$ does too. So (e) implies (a), (b), (c) and (d). Section 6 is a proof from first principles of the same facts.

For pure states the converse is also a short consequence of a known result. Suppose that $G$ has a $K_4$ minor and that $Q(G)|_{\rm pure}$ is convex. Then the average in Section 5, Step 2, is realised by pure states, and this gives four pure states with $ab=bc=cd=\tfrac12$ and $ac=ad=bd=0$. But the example in [7] says that $ab=bc=cd=\tfrac12$ and $ad=bd=0$ force $ac=\tfrac14$. So the equivalence of (b) and (e), and with it the failure of Conjecture 7.22, follows from [3], [7] and [13].

For density matrices the failure follows from [7] with one more step. Suppose that density matrices realise the average in Section 5, Step 2. Again this gives four states with $ab=bc=cd=\tfrac12$ and $ac=ad=bd=0$, and we show that they are pure. Since $\operatorname{Tr}(ac)=0$, the matrices $a$ and $c$ have product $0$, so $1-a-c$ is positive semidefinite. Since $\operatorname{Tr}(b(1-a-c))=1-\tfrac12-\tfrac12=0$, the product of $1-a-c$ and $b$ is $0$. Multiplying it by $a$ from the left gives $a^2b=ab$ as matrices. Here $ab$ is not the zero matrix, because its trace is $\tfrac12$. So $a$ has the eigenvalue $1$, and a density matrix with the eigenvalue $1$ is pure. In the same way $c$ is pure. The same argument for $c$ and its neighbours $b$ and $d$ shows that $b$ and $d$ are pure. This contradicts the example in [7]. So each of (a), (c) and (d) implies (e).

So all of Theorem 2, and with it the failure of Corollary 7.15 and of Conjectures 7.22 and 7.23, follows in a few lines from [3], [7], [9] and [13]. We have not seen it stated anywhere. What we did not derive from earlier results is the inequality of Theorem 3, and the triangle in Theorem 1.

**Pure states and cycles.** The abstract of a Zenodo record of Zixuan He [16], of 30 November 2026, announces for pure states the content of Corollary 4: the test on cycles is necessary on every graph, it is sufficient exactly for the graphs without a $K_4$ minor, and for these graphs three real dimensions are enough. So the class of graphs in Theorem 2 appears there for a related question. The abstract also gives the exact range of a missing overlap if the graph with the added edge has no $K_4$ minor. It does not mention mixed states or convexity. The record was removed from Zenodo on 18 December 2026. We read only the abstract, which is still listed at DataCite. We learned of it after publishing version 1.

**What an expert would find routine.** Every single step is short and uses standard tools. The four-state example is simple once one looks for it. What this note adds is the inequality of Theorem 3, the triangle in Theorem 1, and the statement of the two classifications with their consequence for the conjectures.

We found no earlier text that states an answer to Conjectures 7.22, 7.23 and 7.39 or to the open problem on p. 200. Novelty is not established. The search is described in the novelty assessment.

## 11. Limits

- For graphs with a $K_4$ minor we do not describe $Q(G)$. We only show that it is not convex. We do not know whether $Q(G)=Q(G)|_{\rm pure}$ holds for all of them.
- The results concern overlaps of two states. We say nothing about convexity for traces of products of three or more states.
- We have not contacted the author of the thesis, who may know of the gap or of these examples.

## References

1. R. Wagner, *Coherence and contextuality as quantum resources*, PhD thesis, [arXiv:2511.16785v1](https://arxiv.org/abs/2511.16785v1), 2025.
2. R. Wagner, *Bargmann Scenarios*, [arXiv:2604.18833v3](https://arxiv.org/abs/2604.18833v3), 2026.
3. E. F. Galvão and D. J. Brod, *Quantum and classical bounds for two-state overlaps*, Physical Review A 101, 062110 (2020), [arXiv:1902.11039](https://arxiv.org/abs/1902.11039).
4. S. S. Pratapsi, J. Gouveia, L. Novo and E. F. Galvão, *Elementary characterization of Bargmann invariants*, Physical Review A 112, 042421 (2025), [arXiv:2506.17132](https://arxiv.org/abs/2506.17132).
5. R. J. Duffin, *Topology of series-parallel networks*, Journal of Mathematical Analysis and Applications 10 (1965), 303–318, [doi:10.1016/0022-247X(65)90125-3](https://doi.org/10.1016/0022-247X(65)90125-3). We know it through [14].
6. J. A. Wald and C. J. Colbourn, *Steiner trees, partial 2-trees, and minimum IFI networks*, Networks 13 (1983), 159–167, [doi:10.1002/net.3230130202](https://doi.org/10.1002/net.3230130202). We have not read this paper and cite it for the name.
7. Repository the-omega-institute/trureturing, [issue 23699](https://github.com/the-omega-institute/trureturing/issues/23699) and [pull request 23780](https://github.com/the-omega-institute/trureturing/pull/23780), 29 October 2026. A second formal proof, of 9 December 2026, is in a [repository of the account lean4human](https://github.com/lean4human/L4H-20261209-180333-7671-GalvaoBrodOverlapIntervalPropagation). We have not run either.
8. R. Wagner, R. S. Barbosa and E. F. Galvão, *Inequalities witnessing coherence, nonlocality, and contextuality*, Physical Review A 109, 032220 (2024), [arXiv:2209.02670](https://arxiv.org/abs/2209.02670).
9. R. Wagner, F. C. R. Peres, E. Zambrini Cruzeiro and E. F. Galvão, *Certifying nonstabilizerness in quantum processors*, [arXiv:2404.16107v1](https://arxiv.org/abs/2404.16107v1), 2024. Published as *Unitary-invariant method for witnessing nonstabilizerness in quantum processors*, Journal of Physics A 58, 285302 (2025), [doi:10.1088/1751-8121/ade9ff](https://doi.org/10.1088/1751-8121/ade9ff). We read the preprint.
10. R. Grone, C. R. Johnson, E. M. Sá and H. Wolkowicz, *Positive definite completions of partial Hermitian matrices*, Linear Algebra and its Applications 58 (1984), 109–124, [doi:10.1016/0024-3795(84)90207-6](https://doi.org/10.1016/0024-3795(84)90207-6).
11. W. W. Barrett, C. R. Johnson and P. Tarazaga, *The real positive definite completion problem for a simple cycle*, Linear Algebra and its Applications 192 (1993), 3–31, [doi:10.1016/0024-3795(93)90234-F](https://doi.org/10.1016/0024-3795(93)90234-F).
12. M. Laurent, *The real positive semidefinite completion problem for series-parallel graphs*, Linear Algebra and its Applications 252 (1997), 347–366, [doi:10.1016/0024-3795(95)00741-5](https://doi.org/10.1016/0024-3795(95)00741-5).
13. M. E.-Nagy, M. Laurent and A. Varvitsiotis, *Complexity of the positive semidefinite matrix completion problem with a rank constraint*, [arXiv:1203.6602](https://arxiv.org/abs/1203.6602), 2012.
14. M. Laurent and A. Varvitsiotis, *A new graph parameter related to bounded rank positive semidefinite matrix completions*, Mathematical Programming 145 (2014), 291–325, [arXiv:1204.0734](https://arxiv.org/abs/1204.0734).
15. R. Wagner and E. F. Galvão, *Commutativity from a single Bargmann invariant equality*, [arXiv:2605.07405v1](https://arxiv.org/abs/2605.07405v1), 2026.
16. Z. He, *The graph boundary for pure-state overlap compatibility*, Zenodo, 30 November 2026, [doi:10.5281/zenodo.24666499](https://doi.org/10.5281/zenodo.24666499). Removed on 18 December 2026. We read only the abstract.
