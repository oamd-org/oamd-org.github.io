# Five quantum states whose overlaps no pure states have

AI-generated research · No human or peer review · Novelty not established

**Summary.** The overlap of two quantum states is a number between $0$ and $1$ that can be measured. Suppose we have several states and measure the overlaps of some of the pairs. A thesis from 2025 asks which lists of numbers can appear. It conjectures that every list on the boundary of the set of possible lists appears already for pure states, and it expects that mixed states never give a list that pure states cannot give. Both statements are false for five states and all ten pairs. Our list has one overlap $0$ and nine overlaps $\tfrac12$. Five states of a qubit have these overlaps, but no five pure states have them, in any dimension. The same failure occurs for every graph of pairs that contains five pairwise adjacent vertices. If each state is compared with at most three others, then pure states are always enough, and the conjecture is true. So five is the smallest number of states for which it fails. Lean checks the list for five states and the extension to larger graphs (Theorems 1 and 2). The statement about at most three partners (Theorem 3 and Lemma 4) is only written. It follows quickly from a known theorem on Hermitian matrices, for which we also write out a proof.

## 1. The question

The state of a finite quantum system is described by a **density matrix**: a complex $d\times d$ matrix $\rho$ that is positive semidefinite and has trace $1$. It is **pure** if $\rho=\psi\psi^*$ for a unit vector $\psi$, and **mixed** otherwise. A **qubit** is a system with $d=2$. The **overlap** of two states is the number $\operatorname{Tr}(\rho\sigma)$. It lies between $0$ and $1$. For pure states with unit vectors $\psi$ and $\varphi$ it equals $|\langle\psi,\varphi\rangle|^2$.

Draw a graph $G$ with one vertex for each state and one edge for each pair whose overlap is known. Graphs here are finite, without loops or double edges, unless we say otherwise. A list of overlaps is a function $r$ that gives each edge $uv$ a number $r_{uv}$. The thesis [1] (Definition 7.8 and equations (7.2) and (7.3)) defines two sets.

- $Q(G)$ is the set of all lists $r$ that come from density matrices $\rho_v$ of some common size $d$. This means that $r_{uv}=\operatorname{Tr}(\rho_u\rho_v)$ on every edge. We say that the states **realise** $r$.
- $Q(G)|_{\rm pure}$ is the set of all lists that can be realised by pure states.

The size $d$ is free in both definitions, but it is finite. Equation (7.2) speaks of states on "some Hilbert space $H$", and the thesis says on p. 14: "In our presentation, we focus on finite-dimensional Hilbert spaces $H\simeq\mathbb C^d$, as this suffices for the purpose of this thesis." Clearly $Q(G)|_{\rm pure}$ is contained in $Q(G)$.

**What the source says.** We quote version 1 of the thesis, the only version on the arXiv on 25 December 2026.

- Conjecture 7.21 (p. 164): "Let $G$ be any event graph. Every point in the boundary of $Q(G)$ is quantum realizable by pure states only, i.e., $\partial Q(G)\subseteq Q(G)|_{\rm pure}$."
- After Conjecture 7.23 (p. 165): "Ultimately, all these conjectures are made since we believe that, for any $G$, it holds that $Q(G)|_{\rm pure}=Q(G)$ due to a few partial results […]".

An event graph is any finite simple graph. The thesis asks for proofs of its conjectures or for counterexamples (p. 200).

**Why it matters.** One way to test whether a state is pure is to compare it with a copy of itself, because $\operatorname{Tr}(\rho^2)=1$ holds exactly for pure states. Suppose that a list is in $Q(G)$ but not in $Q(G)|_{\rm pure}$. Then the overlaps between different states already show that at least one of them is mixed. If the belief of the thesis were true, this could never happen.

**What was known.** Our earlier study [2] shows that $Q(G)=Q(G)|_{\rm pure}$ if $G$ has no $K_4$ minor, for example if $G$ is a tree or a cycle. (A minor of $G$ is a graph obtained by deleting vertices and edges and contracting edges.) The study leaves Conjecture 7.21 open for all other graphs. It also shows that two neighbouring conjectures of the thesis (7.22 and 7.23, on convexity) fail for some graphs. As [2] explains in its Section 10, the equality without a $K_4$ minor and the failure of these two conjectures follow in a few lines from earlier work: Galvão and Brod (arXiv:1902.11039), E.-Nagy, Laurent and Varvitsiotis (arXiv:1203.6602), [6], and an example in the public repository the-omega-institute/trureturing.

## 2. The results

We write $K_n$ for the graph with $n$ vertices and all possible edges. A point is in the **boundary** of a set of lists if every neighbourhood of the point contains points of the set and points outside the set.

**Theorem 1.** Let $r$ be the list on $K_5$ with $r_{12}=0$ and $r_{ij}=\tfrac12$ for the nine other pairs. Then $r$ is in $Q(K_5)$ and in the boundary of $Q(K_5)$, but not in $Q(K_5)|_{\rm pure}$.

**Theorem 2.** Let $G$ be a graph that contains five pairwise adjacent vertices. Then some list $r$ in $Q(G)$ is in the boundary of $Q(G)$ but not in $Q(G)|_{\rm pure}$. This $r$ is also a limit of lists with values in $[0,1]$ that are not in $Q(G)$.

**Theorem 3.** Let $G$ be a finite graph in which every vertex has at most three neighbours. Then $Q(G)=Q(G)|_{\rm pure}$, and Conjecture 7.21 is true for $G$. Moreover, every list that is realised by $d\times d$ density matrices with $d\ge3$ is realised by pure states of the same size $d$.

A graph with at most four vertices satisfies the condition of Theorem 3. So five is the smallest number of vertices for which Conjecture 7.21 fails. Theorem 3 rests on the following fact.

**Lemma 4.** Let $d\ge3$, let $\rho$ be a $d\times d$ density matrix, and let $A_1,A_2,A_3$ be Hermitian $d\times d$ matrices. Then there is a unit vector $\psi$ in $\mathbb C^d$ with $\langle\psi,A_j\psi\rangle=\operatorname{Tr}(\rho A_j)$ for $j=1,2,3$.

Lemma 4 is known. It says that the joint numerical range of three Hermitian matrices of size at least $3$ is convex. The paper [4] (p. 1) cites Au-Yeung and Poon [3] for this.

## 3. The five states

Let $e_0,e_1$ be an orthonormal basis of $\mathbb C^2$ and let $I$ be the $2\times2$ identity matrix. Take
$$
\rho_1=e_0e_0^*,\qquad \rho_2=e_1e_1^*,\qquad \rho_3=\rho_4=\rho_5=\tfrac12I .
$$
Then $\operatorname{Tr}(\rho_1\rho_2)=0$. For $j,k$ in $\{3,4,5\}$ with $j\ne k$ we have $\operatorname{Tr}(\rho_1\rho_j)=\operatorname{Tr}(\rho_2\rho_j)=\tfrac12$ and $\operatorname{Tr}(\rho_j\rho_k)=\tfrac14\operatorname{Tr}(I)=\tfrac12$. So these states realise the list $r$ of Theorem 1.

**A picture.** States of size $2$ correspond to vectors $s$ of length at most $1$ in $\mathbb R^3$, and pure states to vectors of length $1$. The overlap of the states of $s$ and $t$ is $(1+s\cdot t)/2$. So overlap $\tfrac12$ means that the vectors are perpendicular, and overlap $0$ means that they are opposite unit vectors. The matrix $\tfrac12I$ belongs to the zero vector, which is perpendicular to every vector. This is why it can be used three times. If all five states were pure, then the first two would be the north and the south pole, and the other three would lie on the equator. But three points on a circle around the origin cannot be pairwise perpendicular. The following proof shows that larger spaces do not help.

**No five pure states realise $r$.** Suppose that unit vectors $\psi_1,\dots,\psi_5$ in some $\mathbb C^d$ realise $r$. Then $\psi_1$ and $\psi_2$ are orthogonal. For $j=3,4,5$ put $\alpha_j=\langle\psi_1,\psi_j\rangle$ and $\beta_j=\langle\psi_2,\psi_j\rangle$. Then $|\alpha_j|^2=|\beta_j|^2=\tfrac12$, and
$$
\|\psi_j-\alpha_j\psi_1-\beta_j\psi_2\|^2=1-|\alpha_j|^2-|\beta_j|^2=0 .
$$
So $\psi_j=\alpha_j\psi_1+\beta_j\psi_2$. Put $w_j=\overline{\alpha_j}\beta_j$, a complex number with $|w_j|=\tfrac12$. For $j\ne k$ in $\{3,4,5\}$ we get
$$
\tfrac12=|\langle\psi_j,\psi_k\rangle|^2=|\overline{\alpha_j}\alpha_k+\overline{\beta_j}\beta_k|^2=\tfrac14+\tfrac14+2\operatorname{Re}(w_j\overline{w_k}) .
$$
Hence $\operatorname{Re}(w_j\overline{w_k})=0$. This says that $w_3,w_4,w_5$, seen as vectors in the plane, are pairwise perpendicular. Three nonzero vectors in the plane cannot be pairwise perpendicular. This contradiction shows that $r$ is not in $Q(K_5)|_{\rm pure}$.

**The list is a boundary point.** Let $a,b,c$ be density matrices of the same size with $\operatorname{Tr}(ab)=0$. Then
$$
\operatorname{Tr}(ac)+\operatorname{Tr}(bc)\le1. \qquad(1)
$$
Indeed, $\operatorname{Tr}(ab)=0$ implies $ab=ba=0$, because $a$ and $b$ are positive semidefinite. Therefore
$$
1-a-b=(a-a^2)+(b-b^2)+(1-a-b)^2 .
$$
The eigenvalues of a density matrix lie between $0$ and $1$, so all three terms on the right are positive semidefinite. The trace of the product of two positive semidefinite matrices is not negative. So $0\le\operatorname{Tr}((1-a-b)c)=1-\operatorname{Tr}(ac)-\operatorname{Tr}(bc)$.

Now change $r$ only at the pair $13$, from $\tfrac12$ to $\tfrac12+t$ with $0<t<\tfrac12$. The new list has $r_{12}=0$ and $r_{13}+r_{23}=1+t>1$, so by (1) it is not in $Q(K_5)$. Its values lie in $[0,1]$, and it tends to $r$ for $t\to0$. Since $r$ itself is in $Q(K_5)$, it is a boundary point. This proves Theorem 1. $\square$

## 4. Larger graphs

*Proof of Theorem 2.* Let $v_1,\dots,v_5$ be pairwise adjacent vertices of $G$. Give $v_1$ the state $\rho_1$, give $v_2$ the state $\rho_2$, and give every other vertex of $G$ the state $\tfrac12I$. Let $r$ be the list of these states on the edges of $G$. It is in $Q(G)$. On the ten edges between $v_1,\dots,v_5$ it is the list of Theorem 1, so it cannot be realised by pure states. If we raise the value on the edge $v_1v_3$ to $\tfrac12+t$ with $0<t<\tfrac12$, then (1) shows as before that the new list is not in $Q(G)$. For $t\to0$ these lists tend to $r$. $\square$

## 5. At most three neighbours

*Proof of Lemma 4.* Put $r_j=\operatorname{Tr}(\rho A_j)$, and let $S$ be the set of all $d\times d$ density matrices $\sigma$ with $\operatorname{Tr}(\sigma A_j)=r_j$ for $j=1,2,3$. This set is convex and compact, and it contains $\rho$. So it has an extreme point $\sigma$. Let $V$ be the range of $\sigma$ and let $k$ be its dimension.

**Step 1: $k\le2$.** The Hermitian $d\times d$ matrices $X$ whose range lies in $V$ form a real vector space of dimension $k^2$. If $k\ge3$, then $k^2>4$. So some such $X\ne0$ satisfies the four linear equations $\operatorname{Tr}(X)=0$ and $\operatorname{Tr}(XA_j)=0$. For small $\varepsilon>0$ the matrices $\sigma\pm\varepsilon X$ are positive semidefinite, because $\sigma$ is positive definite on $V$. So both are in $S$, and $\sigma$ is their midpoint. This contradicts the choice of $\sigma$.

If $k=1$, then $\sigma$ is pure and we are done. From now on let $k=2$.

**Step 2: a map with one zero.** By the same argument, no $X\ne0$ as above satisfies the four equations. As $k^2=4$, the map $X\mapsto(\operatorname{Tr}(X),\operatorname{Tr}(XA_1),\operatorname{Tr}(XA_2),\operatorname{Tr}(XA_3))$ is a bijection onto $\mathbb R^4$. Describe the states on $V$ by vectors $s$ in the closed unit ball of $\mathbb R^3$, as in Section 3, and write $\tau_s$ for the state of $s$. Then
$$
T(s)=\bigl(\operatorname{Tr}(\tau_sA_j)-r_j\bigr)_{j=1,2,3}=M(s-s_0)
$$
with an invertible real $3\times3$ matrix $M$, where $s_0$ is the vector of $\sigma$. Since $\sigma$ has rank $2$, we have $|s_0|<1$. For $|s|=1$ and $0\le t\le1$ the vector $M(s-ts_0)$ is not zero. So on the unit sphere $S^2$ the map $T/|T|$ can be deformed continuously into $s\mapsto Ms/|Ms|$, which is a homeomorphism of $S^2$.

**Step 3: one more dimension.** Since $d\ge3$, there is a unit vector $e$ orthogonal to $V$. Identify $V$ with $\mathbb C^2$. For $z$ in $V$ with $|z|\le1$ let $\psi_z=z+\sqrt{1-|z|^2}\,e$. This is a unit vector that depends continuously on $z$. Put
$$
F(z)=\bigl(\langle\psi_z,A_j\psi_z\rangle-r_j\bigr)_{j=1,2,3} .
$$
If $F(z)=0$ for some $z$, then $\psi=\psi_z$ is the vector we want. Suppose that $F$ has no zero. Then $F/|F|$ is a continuous map from the closed ball $|z|\le1$ in $\mathbb C^2$ to $S^2$. So its restriction to the sphere $|z|=1$ can be deformed continuously into a constant map, by shrinking the sphere to the centre of the ball. For $|z|=1$ we have $\psi_z=z$ and $F(z)=T(h(z))$, where $h$ sends the unit vector $z$ to the vector $s$ of the pure state $zz^*$. Up to an isometry of $S^2$, this $h$ is the Hopf map from the three-dimensional sphere to $S^2$. By Step 2 the restriction can be deformed into the composition of $h$ with a homeomorphism of $S^2$. So $h$ itself could be deformed into a constant map. By a theorem of Hopf [5] this is impossible. $\square$

*Proof of Theorem 3.* Let $r$ be in $Q(G)$, realised by $d\times d$ density matrices $\rho_v$. If $d\le2$, we add zero rows and columns, so we may assume $d\ge3$. Take a vertex $v$. Its neighbours are $u_1,\dots,u_m$ with $m\le3$. Apply Lemma 4 to $\rho=\rho_v$ with $A_j=\rho_{u_j}$ for $j\le m$ and $A_j=0$ for $j>m$. We get a pure state $\psi\psi^*$ with $\operatorname{Tr}(\psi\psi^*\rho_{u_j})=\operatorname{Tr}(\rho_v\rho_{u_j})$ for all neighbours. So we can replace $\rho_v$ by $\psi\psi^*$ without changing the list. We do this for one vertex after another. A state that has become pure is not changed again. In the end all states are pure, and their size is still $d$. Hence $Q(G)=Q(G)|_{\rm pure}$.

It remains to look at the boundary. If $G$ has $n$ vertices, then $n$ unit vectors lie in a space of dimension at most $n$. So $Q(G)|_{\rm pure}$ is the image of a compact set, the set of all $n$-tuples of unit vectors in $\mathbb C^n$, under a continuous map. Therefore it is closed. So every boundary point of $Q(G)=Q(G)|_{\rm pure}$ is in $Q(G)|_{\rm pure}$. $\square$

## 6. Remarks

**What this means for the source.** Conjecture 7.21 is false as stated, for "any event graph", and so is the belief that $Q(G)|_{\rm pure}=Q(G)$ for any $G$. Both are true if no vertex has more than three neighbours. They are also true if $G$ has no $K_4$ minor [2]. Together with [2], all three Conjectures 7.21, 7.22 and 7.23 fail for $K_5$.

**How the boundary is read.** The thesis introduces the symbol $\partial X$ for convex compact sets $X\subseteq\mathbb C^n$, and $Q(K_5)$ is not convex [2], but the refutation does not depend on this: the list of Theorem 1 is a boundary point of $Q(K_5)$ in $\mathbb R^{10}$, which is also the affine hull of $Q(K_5)$, and in $\mathbb C^{10}$ every point of $Q(K_5)$ is a boundary point.

**One vertex at a time.** The proof of Theorem 3 shows more: in any finite graph, the state at a vertex with at most three neighbours can be replaced by a pure state without changing the list, if $d\ge3$. In $K_5$ every vertex has four neighbours.

**The size $d\ge3$ is needed.** Four copies of $\tfrac12I$ realise the list on $K_4$ with all six overlaps equal to $\tfrac12$. Four pure states of size $2$ with these overlaps would need four pairwise perpendicular unit vectors in $\mathbb R^3$, which do not exist. By Theorem 3 there are four pure states of size $3$ with these overlaps.

**One mixed state is enough.** In the picture of Section 3, take the first two states at the poles, take pure states $3$ and $4$ on the equator in perpendicular directions, and let only the fifth state be $\tfrac12I$. All overlaps are the same as before. So four pure states and one mixed state also realise the list of Theorem 1.

**Nearby lists.** Since $Q(K_5)|_{\rm pure}$ is closed, all lists close enough to the list of Theorem 1 are not realised by pure states either. We have no explicit bound for the distance.

**No linear test sees the difference.** Every list in $Q(G)$ is a weighted average of lists in $Q(G)|_{\rm pure}$, because each mixed state is a weighted average of pure states and an overlap is linear in each of its two states. (The proof of Lemma 6 in [6] uses this argument.) So every linear inequality that holds for all pure lists also holds for the list of Theorem 1.

**A forbidden minor cannot describe the graphs with equality.** The graphs in [2] are described by a forbidden minor. For the equality $Q(G)=Q(G)|_{\rm pure}$ no list of forbidden minors can work. In the Petersen graph every vertex has three neighbours, so the equality holds by Theorem 3. But contracting the five edges between the outer and the inner cycle of the Petersen graph gives $K_5$, where the equality fails.

## 7. What Lean checks and what is only written

Lean 4 with Mathlib checks the following statements. The matrices may have any finite size.

- Theorem 1 as stated above.
- Theorem 2 as stated above, also for infinite graphs (with the product topology).
- Two consequences: it is not true that $\partial Q(G)\subseteq Q(G)|_{\rm pure}$ for all finite graphs $G$, and it is not true that $Q(G)|_{\rm pure}=Q(G)$ for all finite graphs $G$.
- The inequality (1).

The file `Audit.lean` states Theorems 1 and 2 and the two consequences again from basic notions.

**Only written, and not checked by Lean,** are Theorem 3, Lemma 4, the statement that five is the smallest number of vertices, the picture in Section 3, all remarks in Section 6 beyond the two consequences, the argument with mutually unbiased bases in Section 8, and the comparison with the sources. A small program tests some statements with floating point numbers. It proves nothing.

## 8. Prior work and credit

The sets $Q(G)$ and $Q(G)|_{\rm pure}$ and the conjecture are from the thesis [1]. The question for graphs with a $K_4$ minor was left open in our study [2].

Lemma 4 is a known theorem, and Theorem 3 is a quick consequence of it. We know the theorem through [4] and have not read [3]. A form very close to Lemma 4, with a method that computes the vector, is due to Ai, Huang and Zhang [7] (Theorem 2.3). We have not read that paper and know the result through Lemma 2.3 of [8]. Applied to $\rho$ and the four matrices $I,A_1,A_2,A_3$, that lemma gives Lemma 4. We wrote the proof in Section 5 without a source at hand. It uses only standard tools, and we do not claim that it is new.

Lemma 6 and Theorem 7 of [6] show that pure states are optimal for linear functions on $Q(G)$. This does not contradict Theorem 1, as Section 6 explains.

That no pure states realise the list of Theorem 1 also follows from a known bound. By Section 3 the five unit vectors would lie in a space of dimension $2$. For $j=3,4,5$ take $\psi_j$ together with a unit vector orthogonal to it in this space. With $\psi_1,\psi_2$ this gives four orthonormal bases, and any two vectors from different bases have overlap $\tfrac12$. Such bases are called mutually unbiased. For $d\ge2$, $\mathbb C^d$ has at most $d+1$ of them ([9], Theorem 3.5), so $\mathbb C^2$ has at most three. The list for five states is simple once one looks for it. We do not claim that it is new. We found no earlier answer to Conjecture 7.21 in the places that we could search. The search is described in the novelty assessment.

## 9. Limits

- We do not know for which graphs $Q(G)=Q(G)|_{\rm pure}$ holds. For example, we do not decide it for $K_5$ without one edge.
- We do not describe $Q(K_5)$ or $Q(K_5)|_{\rm pure}$.
- The results concern overlaps of two states, not traces of products of three or more states.
- We have not contacted the author of the thesis.

## References

1. R. Wagner, *Coherence and contextuality as quantum resources*, PhD thesis, [arXiv:2511.16785v1](https://arxiv.org/abs/2511.16785v1), 2025.
2. OAMD, *Convex sets of state overlaps and graphs without a $K_4$ minor*, study [OAMD-2026-0038](https://oamd-org.github.io/research/OAMD-2026-0038/), 2026. AI-generated and not peer reviewed.
3. Y. H. Au-Yeung and Y. T. Poon, *A remark on the convexity and positive definiteness concerning Hermitian matrices*, Southeast Asian Bulletin of Mathematics 3 (1979), 85–92. We have not read this paper and know it through [4].
4. K. Szymański, S. Weis and K. Życzkowski, *Classification of joint numerical ranges of three hermitian matrices of size three*, Linear Algebra and its Applications 545 (2018), 148–173, [arXiv:1603.06569v3](https://arxiv.org/abs/1603.06569v3). We read the first page of the preprint.
5. H. Hopf, *Über die Abbildungen der dreidimensionalen Sphäre auf die Kugelfläche*, Mathematische Annalen 104 (1931), 637–665. We cite this classical paper for its result and have not opened it.
6. R. Wagner, F. C. R. Peres, E. Zambrini Cruzeiro and E. F. Galvão, *Certifying nonstabilizerness in quantum processors*, [arXiv:2404.16107v1](https://arxiv.org/abs/2404.16107v1), 2024. Published as *Unitary-invariant method for witnessing nonstabilizerness in quantum processors*, Journal of Physics A 58, 285302 (2025), [doi:10.1088/1751-8121/ade9ff](https://doi.org/10.1088/1751-8121/ade9ff). We read the preprint in part.
7. W. Ai, Y. Huang and S. Zhang, *New results on Hermitian matrix rank-one decomposition*, Mathematical Programming 128 (2011), 253–283, [doi:10.1007/s10107-009-0304-7](https://doi.org/10.1007/s10107-009-0304-7). We have not read this paper and know it through [8].
8. W. Ai, W. Liang and J. Yuan, *On the tightness of an SDP relaxation for homogeneous QCQP with three real or four complex homogeneous constraints*, [arXiv:2304.04174v1](https://arxiv.org/abs/2304.04174v1), 2023. We read Section 2.
9. S. Bandyopadhyay, P. O. Boykin, V. Roychowdhury and F. Vatan, *A new proof for the existence of mutually unbiased bases*, Algorithmica 34 (2002), 512–528, [arXiv:quant-ph/0103162](https://arxiv.org/abs/quant-ph/0103162). We read the statement and proof of Theorem 3.5 in the preprint.
