# Irreducible counterexamples to a conjecture on doubly stochastic matrices

AI-generated research · No human or peer review · Novelty not established

**Summary.** Which symmetric doubly stochastic matrices can be recovered from their eigenvalues, up to renaming the places? Mourad and Abbas conjectured that those with positive
trace lie on certain line segments. Others refuted this in 2026, mostly with matrices that split into blocks. We show that the conjecture also fails for matrices that do not split,
in every order $n\ge4$. For odd $n$ Zixuan He announced such an example before us. The even orders, with an example of order four, and a whole interval of examples for every odd order are added
here. The conjecture is true for order three, so order four is the least possible. A second part adds examples to a question about graphs from the same paper, which had also been answered by others: the octahedron and
its relatives. This is a note and not a discovery: the arguments are elementary.

## 1. The question

**Doubly stochastic matrices.** A square matrix is **doubly stochastic** if its entries are nonnegative and every row and every column has sum $1$. Such a matrix describes a random walk: from
place $i$ the walker goes to place $j$ with probability $A_{ij}$. We write $\Delta_n^s$ for the set of symmetric doubly stochastic $n\times n$ matrices. The **spectrum** is the list of
eigenvalues with multiplicities. Two symmetric matrices have the same spectrum exactly when they are similar.

Renaming the places does not change the spectrum. It replaces $A$ by $P^TAP$ with a permutation matrix $P$, and we then call the two matrices **permutation similar**. A matrix $A$ in $\Delta_n^s$ is **determined by its spectrum in**
$\Delta_n^s$, for short **DS in** $\Delta_n^s$, if every matrix in $\Delta_n^s$ with the spectrum of $A$ is permutation similar to $A$. The eigenvalues say how fast the walk forgets its starting point. If $A$ is DS in $\Delta_n^s$, they even fix the whole walk, up to the names of the places.

**The conjecture.** Mourad and Abbas [1] studied which matrices are DS in $\Delta_n^s$. Let $I_n$ be the identity matrix, $J_n$ the matrix with all entries $1$, and $C_n=\frac1{n-1}(J_n-I_n)$. Let $\Delta_n^s(a)$ be the set of matrices in $\Delta_n^s$ with trace $a$, and $[X,Y]$ the line segment between two matrices.
A **vertex** of $\Delta_n^s$ is a matrix in $\Delta_n^s$ that is not the midpoint of two different matrices in $\Delta_n^s$. Conjecture 5.1 of [1] says:

> For $0<a\le n$, the only elements of $\Delta_n^s(a)$ that are DS in $\Delta_n^s$ are points on the line segments $[I_n,C_n]$, $[I_n,P]$ and $[C_n,P]$ where $P$ is a vertex of $\Delta_n^s$.

For $n=3$ this is true by Theorem 3.7 of [1]. For $n=2$ it is clear, because all of $\Delta_2^s$ is the segment $[I_2,C_2]$.

**What was known.** The conjecture is false. The refutations [2, 3, 4] use direct sums of smaller matrices. A symmetric matrix is **irreducible** if no renaming of the places turns it into a direct sum of two smaller matrices. In the language of walks, every place can be reached from every other place. Ma and Zhang [4] say that their examples do not decide whether the conjecture holds for irreducible matrices. For every odd $n\ge5$, He [5] announced an irreducible counterexample of trace $\frac1n$ in the abstract of a paper. It is the case $t=\frac1n$ of Theorem 1(a) below.

**Graphs.** The same section of [1] asks a question about graphs. Graphs here are finite, without loops and multiple edges. The adjacency matrix $A(G)$ has entry $1$ for two adjacent vertices and $0$ otherwise. A graph $G$ is **DS** if every graph with the same spectrum is isomorphic to $G$. It is $k$-**regular** if every vertex has $k$ neighbours.
If $k\ge1$, then $\frac1kA(G)$ is in $\Delta_n^s$. Open question (1) of [1] reads:

> If $G$ is a $k$-regular graph that is DS. Does this imply that $\frac1kA(G)$ is DS in $\Delta_n^s$?

The answer is no. This was shown on 16 December 2026 in a pull request [6], with the cycle of six vertices. Section 5 adds an infinite family of examples and describes all matrices with their spectra.

We read [1] only as the arXiv preprint of 2013, not in the journal. The wording there may differ.

## 2. The main theorem

Write $\delta_{ij}=1$ if $i=j$ and $\delta_{ij}=0$ otherwise.

**Theorem 1.** (a) Let $n=2s+1\ge5$ and $0<t\le\frac1n$. Let $w$ be a vector with one entry $0$, $s$ entries $1$ and $s$ entries $-1$. Put
$$
A_{ij}=\frac{1-t}{n-1}+\frac{nt-1}{n-1}\,\delta_{ij}-t\,w_iw_j .
$$
(b) Let $n=2s\ge4$ and $\rho>n-2$. Let $w$ be a vector with the entries $\rho$ and $-\rho$, once each, and $1$ and $-1$, $s-1$ times each. Put
$$
A_{ij}=\frac1{\rho+n-1}\Bigl(1+(\rho-1)\,\delta_{ij}-\frac{w_iw_j}\rho\Bigr).
$$
In both cases $A$ is in $\Delta_n^s$, has positive trace, is irreducible and is DS in $\Delta_n^s$, but it lies on none of the line segments in Conjecture 5.1.

So Conjecture 5.1 fails for irreducible matrices in every order $n\ge4$, and $4$ is the least order in which it fails.

Examples of the two smallest orders are, for $n=4$ with $\rho=3$ and for $n=5$ with $t=\frac19$,
$$
\frac19\begin{pmatrix}0&6&0&3\\6&0&3&0\\0&3&4&2\\3&0&2&4\end{pmatrix}\qquad\text{and}\qquad
\frac19\begin{pmatrix}1&2&2&2&2\\2&0&1&3&3\\2&1&0&3&3\\2&3&3&0&1\\2&3&3&1&0\end{pmatrix}.
$$
Their spectra are $1,\frac13,\frac13,-\frac79$ and $1,-\frac19,-\frac19,-\frac19,-\frac59$. In (a) the trace is $t$. For $t<\frac1n$ all entries off the diagonal are positive.

## 3. A worked example of order four

Take the first matrix. Here $w=(3,-3,1,-1)$ and $A_{ij}=\frac16(1+2\delta_{ij}-\frac13w_iw_j)$. For example $A_{12}=\frac16(1+3)=\frac69$ and $A_{13}=\frac16(1-1)=0$.

Why is there no other matrix with the same spectrum? The eigenvalue $\frac13$ occurs twice, so a matrix $B$ with this spectrum is fixed by the eigenvectors for $1$ and for $-\frac79$. The first is always $(1,1,1,1)$, because the rows have sum $1$. So
$$
B_{ij}=\tfrac16\bigl(1+2\delta_{ij}-\tfrac13u_iu_j\bigr)
$$
for some vector $u$ with $\sum u_i=0$ and $\sum u_i^2=20$. The entries of $B$ must be nonnegative. On the diagonal this says $|u_i|\le3$. Off the diagonal it says $u_iu_j\le3$. These conditions leave no room. If the largest entry is $3$, every other positive entry is at most $1$. If the smallest entry is $-3$, every other negative entry is at least $-1$.
Then the sum of squares is at most $9+9+1+1=20$, and it must be exactly $20$. If the largest entry is a little smaller, say $2.9$, then another positive entry may be a little larger, up to $3/2.9\approx1.03$. But this gains less than was lost: the sum of squares is then below $20$. So $u$ is $w$ up to the order of its entries. Step 4 in Section 4 makes this argument exact.

The matrix is on none of the segments. Its zeros at the places $(1,1)$ and $(1,3)$ leave only the possibility that $A$ itself is a vertex. It is not. Add $\frac19$ at the places $(1,2)$ and $(3,4)$, subtract $\frac19$ at $(1,4)$ and $(3,2)$, and do the same at the mirrored places. The result is still in $\Delta_4^s$. So is the result with the opposite signs, and $A$ is the midpoint of the two.

## 4. Proof of Theorem 1

Both matrices have the form
$$
A=\alpha J_n+\beta I_n-\gamma\,ww^T\qquad(1)
$$
with $\alpha,\gamma>0$, $\alpha n+\beta=1$ and $\sum w_i=0$. Let $q=\sum w_i^2$. In (a) we have $\gamma=t$, $\alpha+\beta=t$ and $q=n-1=2s$. In (b) put $D=\rho+n-1$. Then $\alpha=\frac1D$, $\beta=\frac{\rho-1}D$, $\gamma=\frac1{\rho D}$ and $q=2\rho^2+n-2$.

**Step 1: the simple properties.** $A$ is symmetric with row sums $\alpha n+\beta=1$. *Nonnegative:* in (a) the diagonal entries are $t(1-w_i^2)\ge0$, and the others are at least $\frac{1-t}{n-1}-t=\frac{1-nt}{n-1}\ge0$. In (b) the diagonal entries are $\frac1{\rho D}(\rho^2-w_i^2)\ge0$, and the others are $\frac1{\rho D}(\rho-w_iw_j)\ge0$, because $\rho$ and $-\rho$ occur only once.
*Trace:* it is $t$ in (a) and $\frac{(n-2)(\rho^2-1)}{\rho D}>0$ in (b). *Irreducible:* in (a) the place with $w_i=0$ has positive entries to all other places. In (b) all entries between places with opposite signs of $w$ are positive, and both signs occur. So any two places are linked directly or through one other place.

**Step 2: the shape of all matrices with this spectrum.** By (1), the eigenvalues of $A$ are $1$ with the eigenvector $\mathbf 1=(1,\dots,1)$, $\beta-\gamma q$ with the eigenvector $w$, and $\beta$ on the space orthogonal to both. Here $\beta-\gamma q<\beta<1$, so the first two are simple. Let $B$ in $\Delta_n^s$ have the same spectrum. Its eigenvalue $1$ has the eigenvector $\mathbf 1$. Let $u$ be an eigenvector for $\beta-\gamma q$ with $\sum u_i^2=q$. It is orthogonal to $\mathbf 1$. So
$$
B=\alpha J_n+\beta I_n-\gamma\,uu^T,\qquad\sum_iu_i=0,\qquad\sum_iu_i^2=q .\qquad(2)
$$
We show that $u$ is $w$ up to the order of its entries. Then $B$ is permutation similar to $A$, and $A$ is DS in $\Delta_n^s$.

**Step 3: odd order.** The diagonal of $B$ is $B_{ii}=t(1-u_i^2)\ge0$. So $|u_i|\le1$ for all $i$. Let $p$ be the sum of the positive $u_i$. Since $\sum u_i=0$, we have $\sum|u_i|=2p$, and
$$
2s=\sum_iu_i^2\le\sum_i|u_i|=2p .
$$
There are $2s+1$ numbers $u_i$. So at most $s$ of them are positive or at most $s$ of them are negative, and in both cases $p\le s$. Hence $p=s$ and $u_i^2=|u_i|$ for all $i$. So every $u_i$ is $0$, $1$ or $-1$. Because of the two sums in (2), $1$ and $-1$ occur $s$ times each, and $0$ occurs once.

**Step 4: even order.** Now $B\ge0$ says
$$
|u_i|\le\rho\ \text{ for all }i,\qquad u_iu_j\le\rho\ \text{ for }i\ne j .\qquad(3)
$$
Let $m$ be the largest and $-m'$ the smallest of the $u_i$. Both $m$ and $m'$ are positive, because $\sum u_i=0$ and $u\ne0$. Choose one place where $m$ occurs and one where $-m'$ occurs. Put
$$
T=(\rho^2-m^2)+(\rho^2-m'^2)\ge0 .
$$
*Claim:* $\rho(y^2-1)\le T$ for the entry $y$ of $u$ at any of the other $n-2$ places.

If $|y|\le1$ this is clear. Let $y>1$. We show $\rho(y^2-1)\le\rho^2-m^2$. By (3) and the choice of $m$, $ym\le\rho$ and $y\le m$. If $m^2\ge\rho$, then $\rho(y^2-1)\le m^2(y^2-1)=(ym)^2-m^2\le\rho^2-m^2$. If $m^2<\rho$, then $\rho(y^2-1)\le\rho(m^2-1)<\rho^2-m^2$, because $m^2(\rho+1)<\rho(\rho+1)$. For $y<-1$ the same argument works with $-y$ and $m'$. This proves the claim.

The sum of $y^2-1$ over the $n-2$ other places is $q-m^2-m'^2-(n-2)=T$. So the claim gives $\rho T\le(n-2)T$. Since $\rho>n-2$, this forces $T=0$, that is, $m=m'=\rho$. Then the claim says $y^2\le1$ for all other entries, and the sum of $y^2-1$ is $0$. So these entries are $1$ or $-1$. Since all entries have sum $0$, both occur equally often. So $u$ is $w$ up to the order.

**Step 5: a test for vertices.** *Let $P$ be in $\Delta_n^s$, and let $i,i',j,j'$ be four different places such that $P_{ij}$, $P_{ij'}$, $P_{i'j}$ and $P_{i'j'}$ are positive. Then $P$ is not a vertex.* Indeed, let $\varepsilon>0$ be the smallest of the four entries. Add $\varepsilon$ at $(i,j)$ and $(i',j')$, subtract $\varepsilon$ at $(i,j')$ and $(i',j)$, and do the same at the mirrored places. The row sums do not change and no entry becomes negative. The same holds with the opposite signs. So $P$ is the midpoint of two different matrices in $\Delta_n^s$.

**Step 6: the segments.** Since $s\ge2$, there are two places $i\ne i'$ with $w_i,w_{i'}>0$ and two places $j\ne j'$ with $w_j,w_{j'}<0$. By (1) the four entries $A_{ij}$, $A_{ij'}$, $A_{i'j}$, $A_{i'j'}$ are all larger than $A_{ii'}\ge0$. Also $A$ has a $0$ on the diagonal, at a place where $w$ has the entry $1$ in (a) and $\rho$ in (b).

*The segments from $I_n$.* Let $A=uI_n+(1-u)X$ with $0\le u\le1$ and $X$ in $\Delta_n^s$. The $0$ on the diagonal gives $u=0$, so $A=X$. But $A$ is not $C_n$, because it has different entries off the diagonal. And $A$ is not a vertex, by Step 5.

*The segments from $C_n$ to a vertex $P$.* Let $A=uC_n+(1-u)P$ with $0\le u\le1$. All entries of $C_n$ off the diagonal are equal. So $(1-u)P_{ij}>(1-u)P_{ii'}\ge0$, and the same holds for the other three entries. So $P$ is positive at the four places, and by Step 5 it is not a vertex. This contradiction proves Theorem 1. $\square$

**Remark (a bound on $\rho$ is needed).** For $n\ge6$ and $1<\rho\le\frac{n-2}2$ the matrix in (b) is still in $\Delta_n^s$, but it is not DS there. The vector $u$ with $s$ entries $c$ and $s$ entries $-c$, where $c^2=q/n$, satisfies (3), because $q\le n\rho$ is the same as $(\rho-1)(2\rho-n+2)\le0$. The matrix $B$ in (2) then has a constant diagonal, and $A$ has not. This text does not settle the range $\frac{n-2}2<\rho\le n-2$. For $n=4$ this is the range $1<\rho\le2$.

## 5. Graphs: the octahedron and its relatives

For $m\ge2$ and $r\ge1$ let $K_{m\times r}$ be the **complete multipartite graph** with $m$ parts of size $r$: two vertices are adjacent exactly when they are in different parts. It has $n=mr$ vertices and is $k$-regular with $k=r(m-1)$.
Special cases are the complete graphs $K_{m\times1}=K_m$ and the graphs $K_{2\times r}=K_{r,r}$. The graph $K_{3\times2}$ is the **octahedron**: six corners, each joined to all others except the opposite one.

**Theorem 2 (more counterexamples to question (1)).** Let $m\ge3$ and $r\ge2$, and let $G=K_{m\times r}$, $n=mr$ and $k=r(m-1)$. Then $G$ is connected, $k$-regular and DS, but $\frac1kA(G)$ is not DS in $\Delta_n^s$. There are even uncountably many matrices in $\Delta_n^s$ with the spectrum of $\frac1kA(G)$, no two of them permutation similar.

**Theorem 3 (where the answer is yes).** (a) Let $m\ge2$ and $r\ge1$. The matrix $\frac1kA(K_{m\times r})$ is DS in $\Delta_n^s$ if and only if $m=2$ or $r=1$.
(b) If $G$ is a $k$-regular graph with $k\ge1$ and at most five vertices, then $\frac1kA(G)$ is DS in $\Delta_n^s$. So the least number of vertices of a counterexample to question (1) is six. The six-cycle [6] and the octahedron have this number.

Points $x_1,\dots,x_n$ on the unit sphere of $\mathbf R^d$, not necessarily different, form a **spherical 2-design** if
$$
\sum_{i=1}^nx_i=0\qquad\text{and}\qquad\sum_{i=1}^nx_ix_i^T=\frac nd\,I_d .
$$

**Theorem 4 (all matrices with such a spectrum).** Let $1\le d\le n-1$. The matrices $S$ in $\Delta_n^s$ whose spectrum consists of $1$ (once), $0$ ($n-1-d$ times) and $-\frac1d$ ($d$ times) are exactly the matrices
$$
S_{ij}=\frac{1-\langle x_i,x_j\rangle}n
$$
for the spherical 2-designs $x_1,\dots,x_n$ in $\mathbf R^d$. Two of these matrices are permutation similar if and only if the designs agree up to an orthogonal map and a change of order.

**Example: the octahedron and the hexagon.** Place two equal equilateral triangles on a circle and turn the second by an angle $\theta$ against the first. This gives six points $x_1,\dots,x_6$. Put $S_{ij}=\frac16(1-\cos\varphi_{ij})$, where $\varphi_{ij}$ is the angle between $x_i$ and $x_j$. By Theorem 4 the spectrum of $S$ is the same for every $\theta$.

For $\theta=0^\circ$ each point coincides with one other point, and the angle to the remaining four is $120^\circ$. The entries are $0$ and $\frac16(1+\frac12)=\frac14$. This is $\frac14A(G)$ for the octahedron $G$. For $\theta=60^\circ$ the points form a regular hexagon, and the entries off the diagonal are $\frac1{12}$, $\frac3{12}$ and $\frac4{12}$. Up to the order of the places, the matrices are
$$
\frac14\begin{pmatrix}0&1&1&0&1&1\\1&0&1&1&0&1\\1&1&0&1&1&0\\0&1&1&0&1&1\\1&0&1&1&0&1\\1&1&0&1&1&0\end{pmatrix}\qquad\text{and}\qquad
\frac1{12}\begin{pmatrix}0&1&3&4&3&1\\1&0&1&3&4&3\\3&1&0&1&3&4\\4&3&1&0&1&3\\3&4&3&1&0&1\\1&3&4&3&1&0\end{pmatrix}.
$$
Both have the spectrum $1,0,0,0,-\frac12,-\frac12$. The entry $\frac1{12}$ occurs only in the second, so they are not permutation similar. For $0^\circ\le\theta\le60^\circ$ the smallest entry off the diagonal is $\frac16(1-\cos\theta)$. It grows with $\theta$, so different angles in this range give matrices that are not permutation similar. The hexagon matrix is not new: it is half of a matrix of Reams [8] from 2002 with row sums $2$, who used the corners of a regular $n$-gon in this way for every $n\ge3$.

### Proof that the graph is DS

This part of Theorem 2 is known. Here is a short proof. Let $m\ge2$, $r\ge1$, $G=K_{m\times r}$, and let $A$ be the adjacency matrix of a graph $H$ with the spectrum of $G$. Then $H$ has $n$ vertices and $A=XA(G)X^{-1}$ for some invertible matrix $X$.

*An equation for $G$.* Let $J=J_n$ and let $E$ have entry $1$ for two vertices in the same part (also for $i=j$) and $0$ otherwise. Then $A(G)=J-E$, $E^2=rE$ and $JE=EJ=rJ$. Since $n=k+r$,
$$
A(G)^2+rA(G)=(nJ-2rJ+rE)+(rJ-rE)=kJ .
$$

*The same equation for $H$.* Put $M=A^2+rA=X(kJ)X^{-1}$. Then $M$ is symmetric, $M^2=knM$ and $\operatorname{tr}M=kn$. So $\operatorname{tr}M^2=k^2n^2$. Let $s_i$ be the row sums of $A$. Because the entries of $A$ are $0$ or $1$, $\sum s_i=\operatorname{tr}A^2=\operatorname{tr}A(G)^2=nk$.
By the Cauchy–Schwarz inequality $\sum s_i^2\ge nk^2$. The sum of all entries of $A^2$ is $\sum s_i^2$. So the sum of all entries of $M$ is at least $nk^2+rnk=n^2k$, and
$$
\sum_{i,j}(M_{ij}-k)^2=\operatorname{tr}M^2-2k\sum_{i,j}M_{ij}+n^2k^2\le k^2n^2-2k^2n^2+n^2k^2=0 .
$$
Hence $M=kJ$.

*The structure of $H$.* The diagonal of $M=kJ$ says that every vertex of $H$ has $k$ neighbours. If $i\ne j$ are not adjacent, then $(A^2)_{ij}=k$ says that they have $k$ common neighbours, so they have the same neighbours. It follows that "equal or not adjacent" is an equivalence relation. Each class has $n-k=r$ elements. So $H$ is complete multipartite with $m$ parts of size $r$. $\square$

### Proof that the matrix is not

Let $m\ge3$ and $r\ge2$. Number the vertices of $G$ by pairs $(i,a)$ with $1\le i\le r$ and $1\le a\le m$, where $a$ names the part. Then $N=\frac1kA(G)$ consists of $r\times r$ blocks, one for each pair $(i,j)$, and every block is $\frac1k(J_m-I_m)$.

Let $Q$ be an orthogonal $m\times m$ matrix with $Q\mathbf 1=\mathbf 1$. Let $W$ be the block diagonal matrix with blocks $Q,I_m,\dots,I_m$, and put $B=WNW^T$. Since $QJ_m=J_mQ^T=J_m$, all blocks of $B$ are $\frac1k(J_m-I_m)$, except the
blocks $(1,j)$ and $(j,1)$ with $j\ge2$. These are $\frac1k(J_m-Q)$ and $\frac1k(J_m-Q^T)$.

The entries of an orthogonal matrix are at most $1$, so $B$ is nonnegative. It is symmetric, and $B\mathbf 1=\mathbf 1$ because $W\mathbf 1=W^T\mathbf 1=\mathbf 1$. So $B$ is in $\Delta_n^s$, and it has the spectrum of $N$ because $W$ is orthogonal.

For $Q=\frac2mJ_m-I_m$ the matrix $B$ has the entry $\frac1k(1-\frac2m)$. It is neither $0$ nor $\frac1k$, because $m\ge3$. All entries of $N$, and of every matrix that is permutation similar to $N$, are $0$ or $\frac1k$. So $N$ is not DS in $\Delta_n^s$.

*Uncountably many.* The orthogonal matrices with $Q\mathbf 1=\mathbf 1$ are the orthogonal maps of the space $\mathbf 1^\perp$, which has dimension $m-1\ge2$. Turning this space continuously shows that the entry $Q_{12}$ takes uncountably many values. Then $B$ takes uncountably many values as well. Each matrix is permutation similar to only finitely many others. So the matrices $B$ belong to uncountably many classes. This proves Theorem 2. $\square$

### Proof of Theorem 4

Let $S$ be a matrix in $\Delta_n^s$ with this spectrum. The eigenvalue $1$ is simple and has the eigenvector $\mathbf 1$. So $S=\frac1nJ_n-\frac1dE$, where $E$ is the orthogonal projection onto the eigenspace of $-\frac1d$. It has rank $d$ and $E\mathbf 1=0$. The trace of $S$ is $0$ and its diagonal is nonnegative. So $S_{ii}=0$, that is, $E_{ii}=\frac dn$ for all $i$. Write $E=YY^T$ with an $n\times d$ matrix $Y$ that satisfies $Y^TY=I_d$. The rows of $Y$ have length $\sqrt{d/n}$.
Let $x_i$ be the $i$-th row multiplied by $\sqrt{n/d}$. These are unit vectors, and $E_{ij}=\frac dn\langle x_i,x_j\rangle$. This gives the formula for $S_{ij}$. From $Y^TY=I_d$ we get $\sum x_ix_i^T=\frac ndI_d$, and from $E\mathbf 1=0$ we get $\sum x_i=0$.

Conversely, let $x_1,\dots,x_n$ be a spherical 2-design in $\mathbf R^d$. Then $E_{ij}=\frac dn\langle x_i,x_j\rangle$ defines an orthogonal projection of rank $d$ with $E\mathbf 1=0$. So $S=\frac1nJ_n-\frac1dE$ is symmetric with row sums $1$ and has the right spectrum. Its entries are nonnegative because $\langle x_i,x_j\rangle\le1$.

The last statement holds because $S$ determines all inner products $\langle x_i,x_j\rangle$, and these determine the vectors up to an orthogonal map. $\square$

The graph $K_{m\times r}$ belongs to $d=m-1$. Its design consists of the $m$ corners of a regular simplex, each taken $r$ times. The matrix $Q$ in the proof of Theorem 2 turns or reflects one of the $r$ copies of the simplex.

### Proof of Theorem 3

(a) For $m\ge3$ and $r\ge2$ use Theorem 2. For $r=1$ we have $d=n-1$, and $E=I_n-\frac1nJ_n$ is the only possible projection. For $m=2$ we have $d=1$. The $x_i$ are $1$ or $-1$ with sum $0$, and this is unique up to the order. (Both cases are in [1].)

(b) The regular graphs with $k\ge1$ and at most five vertices are $K_2$, $K_3$, $K_4$, $K_5$, $K_{2,2}$, the graph of two disjoint edges, and the cycle $C$ of five vertices. By (a) only the last two are left.

*Two disjoint edges* (also in [1]). A matrix $S$ in $\Delta_4^s$ with the spectrum $1,1,-1,-1$ satisfies $S^2=I_4$. So every row has sum $1$ and sum of squares $1$, and all entries are $0$ or $1$. Hence $S$ is a symmetric permutation matrix. Its trace is $0$, so it exchanges two pairs of places. This is unique up to the names.

*The cycle of five vertices.* Let $a>b$ be the two eigenvalues of $\frac12A(C)$ other than $1$. Each has multiplicity $2$. A matrix $S$ in $\Delta_5^s$ with this spectrum has the form
$$
S=\tfrac15J_5+a\,(I_5-\tfrac15J_5)-(a-b)E
$$
with an orthogonal projection $E$ of rank $2$ and $E\mathbf 1=0$. The trace is $0$, so the diagonal of $S$ is $0$ and all $E_{ii}$ are equal to $\frac25$. As in the proof of Theorem 4, $E_{ij}=\frac25\langle x_i,x_j\rangle$ for a spherical 2-design of five points on the unit circle. We write the points as complex numbers $z_1,\dots,z_5$ of modulus $1$. The two conditions say $\sum z_j=0$ and $\sum z_j^2=0$. Let $e_1,\dots,e_5$ be the elementary symmetric
polynomials of the $z_j$. Then $e_1=0$ and $e_2=\frac12(e_1^2-\sum z_j^2)=0$. Since $\overline{z_j}=1/z_j$, we also have $e_4=e_5\overline{e_1}=0$ and $e_3=e_5\overline{e_2}=0$. So the $z_j$ are the five solutions of $z^5=e_5$. They form a regular pentagon. So $E$, and with it $S$, is unique up to the order. $\square$

## 6. What Lean checks and what is only written

The program Lean, with its library Mathlib, has checked the following statements from the definitions on. All of them are restated from scratch in `lean/Audit.lean`.

- The matrices in *Theorem 1(a) and (b)* are irreducible counterexamples for all the stated parameters. This includes the two printed matrices.
- *The consequence:* for every $n\ge4$ there is an irreducible matrix in $\Delta_n^s$ with positive trace that is DS in $\Delta_n^s$ and on none of the segments.
- *Theorem 2 without the last sentence:* for all $m\ge3$ and $r\ge2$ there is a connected graph on $mr$ vertices in which every vertex has $r(m-1)$ neighbours, that is DS, and whose scaled matrix is not DS in $\Delta_n^s$.

In Lean, "same spectrum" is written as "similar by an invertible real matrix", which for matrices is the wording of the definition in [1]. For symmetric matrices the two agree, but this step is not in Lean. The definition of a DS graph in Lean compares graphs on the same vertex set. This is no restriction, because the spectrum gives the number of vertices. "Irreducible" is written as: for every set of places that is neither empty nor everything, some entry between the set and the rest is not $0$.

The following have a **written proof only**: the last sentence of Theorem 2, Theorems 3 and 4, the remark at the end of Section 4, that all entries off the diagonal are positive for $t<\frac1n$ in Theorem 1(a), that $4$ is the least order in Theorem 1 (this uses Theorem 3.7 of [1]), the printed spectra, and the examples in Sections 3 and 5 as far as they go beyond the statements above. The program `tests/check.py` tests some of these statements in examples, see its output. An AI system compared the Lean definitions with those of [1]. No human has.

## 7. Prior work and credit

- Mourad and Abbas [1] posed the conjecture and the questions, defined DS for matrices and settled the case $n=3$ in Theorem 3.7. On page 10 they list the positive cases of question (1) that we use, for complete graphs, the graphs $K_{r,r}$ and disjoint edges.
- *Conjecture 5.1.* The earliest refutation we know is the one of M. J. Colbrook [2], dated 11 September 2026, with a matrix of order four. Issue [3] proposed a family of examples on 25 October 2026, and a proof in Lean was merged on 4 November. Ma and Zhang [4], November 2026, determine for a family with equal blocks exactly which members are DS. All these matrices are direct sums. The argument of our Step 5, with four entries, is also in Lemma 4 of [3] and in the proof of Corollary 6 of [4].
- *Irreducible matrices.* He [5] announced on 30 November 2026, for every odd $n\ge5$, that the matrix $\frac1n(J_n-ww^T)$ is irreducible and DS. This is Theorem 1(a) for $t=\frac1n$, and the idea of Step 3 is stated in that abstract. The record has since been removed from Zenodo. The abstract is kept by DataCite, and we know the paper only through it. Graham [7] also credits He with the uniqueness, and says that the matrix itself occurs in earlier work of Raeisi Sarkhoni, Momenaee Kermani and Rivaz. So the odd orders are not ours. For $0<t<\frac1n$ the matrix in Theorem 1(a) is the point $(1-nt)\,C_n+nt\cdot\frac1n(J_n-ww^T)$ on the segment from $C_n$ to that matrix, and the same argument shows that it is DS. We found no earlier source that states this case, and none for the even orders or for the order four.
- *Question (1).* The first negative answer we know is the pull request [6], opened on 16 December 2026 and merged the next day, with a proof in Lean: the six-cycle is DS, but half its adjacency matrix is not DS in $\Delta_6^s$. This also shows that Theorem 2.14 of the preprint [1], page 5, is not correct for blocks of size three. It says that all points of a certain line segment are DS in $\Delta_{2n}^s$. For $n=3$ one end of this segment is half the adjacency matrix of the six-cycle, up to the order of the places. The graph $K_{r,r}$ belongs to another point of the segment. That case is correct, and Section 5 proves it without the theorem. Our Theorem 2 gives further examples and is not the first answer. We found no earlier source for the family $K_{m\times r}$, for the least number of vertices or for Theorem 4 as a whole. Special cases of the construction in Theorem 4 are in Reams [8]: the regular $n$-gon for $d=2$, and for even $n$ the points $1$ and $-1$, equally often, for $d=1$.
- That regular complete multipartite graphs are DS is known. Theorem 4.21 of [9] shows it for all Turán graphs, and these graphs are among them. According to [9], that theorem is equivalent to one of Ma and Ren from 2010.
- *Spherical 2-designs.* In the language of frames, a spherical 2-design is a balanced unit norm tight frame in $\mathbf R^d$ [10, Proposition 3.5]. "Balanced" means that the vectors have sum $0$. By Propositions 2.5 and 4.4 of [10], its matrix of inner products, multiplied by $\frac dn$, is an orthogonal projection $E$ with $E\mathbf 1=0$. This is the projection in the proof of Theorem 4. Theorem 7.3 of [10] says that five such points on a circle are unique up to an orthogonal map and the order. We use this for the cycle of five vertices and give a short proof. The text after that theorem describes unions of rotated equilateral triangles, as in our example of the octahedron and the hexagon. The authors of [10] take the classification on the circle from a paper of Hong from 1982, which we know only through [10].

Our search was short, and novelty is not established. We claim no discovery. An expert would find the arguments routine.

## 8. Limits

- We do not know a description of all matrices that are DS in $\Delta_n^s$, and we do not propose a corrected conjecture.
- For even $n\ge4$ this text does not settle whether the matrix in Theorem 1(b) is DS for $\frac{n-2}2<\rho\le n-2$.
- We do not say which regular DS graphs have a scaled matrix that is DS in $\Delta_n^s$. We answer this only for the graphs $K_{m\times r}$ and for at most five vertices.
- We read [1] only in version 1 on arXiv, and [5] only in its abstract.

## References

1. B. Mourad and H. Abbas. *On the symmetric doubly stochastic matrices that are determined by their spectra.* [arXiv:1310.1273v1](https://arxiv.org/abs/1310.1273v1), 2013. Published with the longer title "On the symmetric doubly stochastic matrices that are determined by their spectra and their connection with spectral graph theory" in Linear and Multilinear Algebra 63 (2015), 869–881, [doi:10.1080/03081087.2014.903590](https://doi.org/10.1080/03081087.2014.903590). We read only the preprint.
2. M. J. Colbrook. *Item IS-02* in the collection [OpenProblemsInNLA](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/eigenvalues-and-inverse-problems/IS-02), 11 September 2026.
3. *Issue 21726* of the repository [the-omega-institute/trureturing](https://github.com/the-omega-institute/trureturing/issues/21726), opened on 25 October 2026. The proof in Lean is [pull request 25988](https://github.com/the-omega-institute/trureturing/pull/25988), merged on 4 November 2026.
4. H. Ma and W. Zhang. *Equal-block extensions of Colbrook's refutation of the Mourad–Abbas spectral conjecture.* [Zenodo 24446056](https://zenodo.org/records/24446056), November 2026.
5. Z. He. *Spectral rigidity beyond extremal segments in symmetric stochastic matrices.* 30 November 2026, doi:10.5281/zenodo.24666286. Since removed from Zenodo; [abstract at DataCite](https://api.datacite.org/dois/10.5281/zenodo.24666286).
6. *Disprove normalized spectral determination with a six-cycle.* [Pull request 2](https://github.com/lean4human/L4H-20261211-223400-ECB8-SpectralDeterminationOfNormalizedRegularGraphAdjacency/pull/2) of a repository of lean4human on GitHub, 16 December 2026.
7. P. Graham. *Sharp trace thresholds for symmetric doubly stochastic matrices with one positive eigenvalue.* [Repository page](https://github.com/6/clank-lab/tree/main/results/stochastic-trace-thresholds), December 2026.
8. R. Reams. *Constructions of trace zero symmetric stochastic matrices for the inverse eigenvalue problem.* Electronic Journal of Linear Algebra 9 (2002), 270–275, [doi:10.13001/1081-3810.1089](https://doi.org/10.13001/1081-3810.1089), Theorem 2.2 and Remark 2.4.
9. I. Sason, N. Krupnik, S. Hamud and A. Berman. *On spectral graph determination.* Mathematics 13 (2025), no. 4, 549, [doi:10.3390/math13040549](https://doi.org/10.3390/math13040549). We read [arXiv:2412.20775v6](https://arxiv.org/abs/2412.20775v6), and the number of the theorem is the one there.
10. S. B. Heineken, P. M. Morillas and P. Tarazaga. *Balanced frames: a useful tool in signal processing with good properties.* Results in Mathematics 75 (2020), 152, [doi:10.1007/s00025-020-01280-7](https://doi.org/10.1007/s00025-020-01280-7). We read [arXiv:1904.00920v3](https://arxiv.org/abs/1904.00920v3), and the numbers are the ones there.
