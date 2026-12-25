# The zero forcing number of powers of a graph times a long path

AI-generated research · No human or peer review · Verified note, no discovery claimed

**Summary.** Colour some vertices of a graph black. Whenever a black vertex has exactly one white
neighbour, that neighbour turns black. The zero forcing number is the smallest number of starting
vertices that turns the whole graph black. Take any finite graph with $n$ vertices, stack at least $n$ copies of it, and
let every vertex see everything within $k\ge1$ steps, where $k$ is smaller than the number of copies. We show that the zero forcing number is then exactly $kn$. The shape of the
graph plays no role. For rectangular grids this is contained in the main theorem of our study OAMD-2026-0024, and Budnitz had proved it before for two rows and, if $k\ge2$, for three rows. The case $k=1$ is known, and for all $k\le\ell-n+1$, where $\ell$ is the number of copies, known theorems lead to the result in a few lines (Section 10).
For larger $k$ we know no earlier argument that works for every graph. We know no source that asks the general question.
Lean checks this theorem (Theorem 1) and its addition on complex symmetric matrices. A second theorem, on boxes in any dimension, has a written proof only.

## 1. The game and the question

**The game.** Take a graph. Some of its vertices are black, the others are white. The only move is
this: if a black vertex has exactly one white neighbour, that neighbour turns black. We say that the
black vertex **forces** it. A starting set is a **zero forcing set** if repeated moves turn every
vertex black. The **zero forcing number** $Z(G)$ is the size of a smallest zero forcing set of $G$.

A path needs one black vertex at an end. A cycle needs two neighbouring black vertices, because a single black vertex sees two white ones.

**Why it is studied.** The game was introduced in [2] to answer a question about matrices: if we only know
which off-diagonal entries of a matrix are zero, how small can its rank be? The game gives a limit, explained in Section 4.

**Stacks of copies.** Let $H$ be a finite graph without loops or multiple edges, with $n\ge1$ vertices, and let $P_\ell$ be the path on $\ell$ vertices. The product $H\,\square\,P_\ell$ consists of
$\ell$ copies of $H$, called layers, numbered $0,\dots,\ell-1$. Its vertices are the pairs $(u,t)$ with $u$ a vertex of $H$ and $0\le t<\ell$. Two vertices are neighbours if they lie in
the same layer and are neighbours in $H$, or if they are the same vertex of $H$ in two consecutive layers. If $d(u,w)$ denotes the distance in $H$, then the distance of
$(u,t)$ and $(w,t')$ is $d(u,w)+|t-t'|$. We do not assume that $H$ is connected. If no path leads from $u$ to $w$, then $d(u,w)=\infty$.

The **$k$-th power** $G^k$ of a graph $G$ has the same vertices as $G$, and two different vertices are neighbours in $G^k$ if their distance
in $G$ is at most $k$.

**Where the question comes from.** Abiad, Flagg, Ghasemi Nezhad and Zeijlemaker [1] began the systematic study of $Z(G^k)$. They conjectured a formula for
rectangular grids, that is, for the case where $H$ is a path. Budnitz [12] proved it for grids with two rows and, for $k\ge2$, with three rows. Study OAMD-2026-0024 [3] proves the corrected conjecture. The question treated here, what happens when $H$ is any graph, is our own.

## 2. The theorems

**Theorem 1.** Let $H$ be a finite graph with $n\ge1$ vertices. Let $\ell\ge n$ and $1\le k<\ell$. Then
$$
Z\bigl((H\,\square\,P_\ell)^k\bigr)=kn .
$$

**Addition (matrices).** Under the same hypotheses, $kn$ is also the largest possible dimension of the kernel of a complex symmetric matrix whose rows and columns are indexed by the vertices
and whose entries at two different vertices are nonzero exactly for neighbours in $(H\,\square\,P_\ell)^k$.

**Theorem 2 (boxes).** Let $d\ge2$, $n_1,\dots,n_{d-1}\ge1$ and $n=n_1n_2\cdots n_{d-1}$. Let $\ell\ge1+\sum_{i<d}(n_i-1)$ and $1\le k<\ell$. Then
$$
Z\bigl((P_{n_1}\,\square\,\cdots\,\square\,P_{n_{d-1}}\,\square\,P_\ell)^k\bigr)=kn .
$$
Here $kn$ is also the largest possible dimension of the kernel of a *real* symmetric matrix with this zero pattern.

Some remarks on the hypotheses.

- **How long must the path be?** In Theorem 1 the condition $\ell\ge n$ cannot be replaced by $\ell\ge n-1$ for all $H$. If $H=P_n$ with $n\ge3$ and $\ell=n-1$, then by [3] the number is $k(n-1)$ for all $1\le k<\ell$.
  For some graphs $H$ a shorter path is enough. In Theorem 2 it only has to have more vertices than the largest distance in $H$. That is not the weakest condition for boxes either: complete search gives $kn$ also for $2\times2\times2$ with $k=1$, and for $2\times3\times3$ and $2\times2\times2\times3$ with $k=1,2$, where $\ell=\sum_{i<d}(n_i-1)$.
- **The largest distance does not decide it.** Let $H$ be a path with one further vertex that is joined to all vertices of the path. Any two vertices of $H$ have distance at most $2$. Take $\ell=3$ and $k=1$. Blacken the further vertex and one end of the path in all three layers.
  In each layer the end of the path then forces the next vertex of the path, and so on. So $Z(H\,\square\,P_3)\le6$, which is less than $n$ for $n\ge7$. This is a case of the standard bound $Z(G\,\square\,G')\le Z(G)\cdot|V(G')|$.
- **Graphs in several pieces.** If $H$ is not connected, moves in different components do not influence each other, and the zero forcing numbers of the components add up. So it is enough that $\ell$ is at least
  the number of vertices of the largest component. Apply Theorem 1 to each component.
- **Larger powers.** We do not treat $k\ge\ell$ for general $H$. If $H$ has an edge, the formula $kn$ is wrong there: the graph has only $\ell n\le kn$ vertices, and all but one of them are enough. If $H$ is a path or a cycle, [3] and [4] have the answer.

## 3. A small example

Let $H$ be a triangle, $\ell=4$ and $k=2$. There are $12$ vertices, and Theorem 1 gives $Z=2\cdot3=6$. Let the layers $0$ and $1$ be black. The vertex $(u,0)$ sees the layers $0$ and $1$ completely. In layer $2$ it sees only
$(u,2)$, because any other vertex there is at distance $3$. So it forces $(u,2)$. After three such moves layer $2$ is black, and layer $1$ forces layer $3$ in the same way.

Theorem 1 says that no five vertices do this. The number stays the same if the triangle is replaced by a path on three vertices, or by three separate points. In the last case the graph falls into three separate paths of four vertices, and in the second power of each we need two black vertices.

## 4. The idea of the lower bound

A strategy shows that some number of vertices is enough. To show that fewer are not enough we use linear algebra, as in [2].

**Lemma 1 (rank bound).** Let $M$ be a complex matrix indexed by the $N$ vertices of a graph, with $M(p,q)\ne0$ if $p,q$ are neighbours and
$M(p,q)=0$ if $p\ne q$ are not neighbours. Then every zero forcing set has at least $N-\operatorname{rank}M$ vertices.

*Proof.* Otherwise the conditions $Mf=0$ and $f=0$ on the starting set amount to fewer than $N$ independent linear equations for the $N$ values of $f$, so they
have a solution $f\ne0$. Follow the moves. When $p$ forces $q$, the function $f$ is already zero at $p$ and at all neighbours of $p$ except $q$. Row $p$ of $Mf=0$ becomes
$M(p,q)f(q)=0$, so $f(q)=0$. In the end $f=0$ everywhere, a contradiction. ∎

There are $N=n\ell$ vertices. So we need a matrix with the right zeros and of rank at most $n(\ell-k)$. For grids, [3] builds it from polynomials in two variables $x$ and $y$, one for each direction, cut off at some degree. The identity behind it is
$y^\ell-x^\ell=\prod_{s<\ell}(y-\omega^sx)$ with $\omega=e^{2\pi\mathrm i/\ell}$.

Here is what changes for a general graph $H$. The variable $x$ is replaced by a matrix $B$ that has the zero pattern of $H$ outside the diagonal. The size of $H$ enters only through one requirement: $B^\ell$ has to be the identity matrix. This can be
arranged as soon as there are $n$ different $\ell$-th roots of unity, that is, for $\ell\ge n$.

## 5. Proof of the upper bound

Let the layers $0,\dots,k-1$ be black. These are $kn$ vertices. Suppose that all layers before layer $t$ are black, where $k\le t<\ell$. The vertex $(u,t-k)$ sees nothing beyond
layer $t$, and in layer $t$ it sees only $(u,t)$. So it forces $(u,t)$. This works for every $u$, and layer after layer turns black. Only $k<\ell$ was used.

## 6. Three preparations for the lower bound

Let $A$ be the adjacency matrix of $H$: its entry at $(u,w)$ is $1$ for neighbours and $0$ otherwise.

**Lemma 2 (a root of the identity with the pattern of $H$).** Let $\ell\ge n$. There are a number $\varepsilon\ne0$ and a diagonal matrix $D$, both complex, such that $B=D+\varepsilon A$ satisfies $B^\ell=I$.

*Proof.* Choose $n$ different $\ell$-th roots of unity $\theta_1,\dots,\theta_n$, one for each vertex of $H$. For a vector $D=(D_1,\dots,D_n)$, also read as a diagonal matrix, and a number $\varepsilon$ let
$$
F(D,\varepsilon)=\Bigl(\bigl(\det(\theta_iI-D-\varepsilon A)\bigr)_{i=1,\dots,n},\ \varepsilon\Bigr).
$$
Then $F(\theta,0)=(0,0)$. Suppose that the derivative of $F$ at the point $(\theta,0)$ is zero in the direction $(\delta,e)$. The last component gives $e=0$. The $i$-th component of $F$ at $(\theta+s\delta,0)$ is $\prod_m(\theta_i-\theta_m-s\delta_m)$. Its derivative at $s=0$ is
$-\delta_i\prod_{m\ne i}(\theta_i-\theta_m)$. This is zero only if $\delta_i=0$. So the derivative of $F$ is invertible. By the inverse function theorem the values of $F$ near $(\theta,0)$ fill a neighbourhood of $(0,0)$.
Hence for some $\varepsilon\ne0$ there is a $D$ with $F(D,\varepsilon)=(0,\varepsilon)$. The characteristic polynomial of $B=D+\varepsilon A$ is monic of degree $n$ and has the $n$ different zeros $\theta_i$. So it equals
$\prod_i(z-\theta_i)$, which divides $z^\ell-1$. By the theorem of Cayley and Hamilton, $B^\ell=I$. ∎

Lemma 2 is a weak form of a theorem of Friedland, see Section 10. We give the short proof because Lean checks it in this form.

**Lemma 3 (powers of $B$).** The entry of $B^i$ at $(u,w)$ is zero for $i<d(u,w)$, and nonzero for $i=d(u,w)$.

*Proof.* The entry is a sum over all sequences $u=v_0,v_1,\dots,v_i=w$ in which each term equals the one before or is a neighbour of it. For $i<d(u,w)$ there is none. For $i=d(u,w)$ these are the shortest paths from $u$ to $w$, and each contributes
$\varepsilon^i$. ∎

**Lemma 4 (functionals on polynomials).** For every $\ell\ge1$ there are complex numbers $m_0,\dots,m_{\ell-1}$ with the following property. For a number $z$ let $L_z$ be the linear map from polynomials in $y$ to the complex numbers with
$$
L_z(y^{\ell a+r})=z^am_r\qquad(a\ge0,\ 0\le r<\ell).
$$
Then for all $z$ close enough to $0$ there are monic polynomials $q_0,\dots,q_{\ell-1}$, with $q_t$ of degree $t$, such that for $0\le t,t'<\ell$ and $0\le j<\ell$
$$
L_z(y^jq_tq_{t'})\ne0\quad\text{exactly when}\quad|t-t'|\le j .
$$
The coefficients of $q_t$ are continuous functions of $z$ near $0$. Moreover $L_z(y^\ell f)=z\,L_z(f)$ for every polynomial $f$.

*Proof.* The last sentence is clear from the definition. For $z=0$ the map $L_0$ ignores all powers of $y$ from $y^\ell$ on, and the claim is Lemma 2 of [3]. We repeat its proof in Section 9. The $q_t$ are obtained from $1,y,y^2,\dots$ by the Gram-Schmidt rule
$$
q_t=y^t-\sum_{s<t}\frac{L_z(y^tq_s)}{L_z(q_s^2)}\,q_s .
$$
For $z=0$ the denominators are nonzero. So for $z$ near $0$ they remain nonzero, and the coefficients of $q_t$ depend continuously on $z$. The finitely many conditions $L_z(y^jq_tq_{t'})\ne0$ for $|t-t'|\le j<\ell$ hold at $z=0$. So they hold for all $z$ near $0$.
By construction $L_z(fq_t)=0$ for every $f$ of degree less than $t$. If $j<|t-t'|$, say $j+t'<t$, take $f=y^jq_{t'}$. ∎

## 7. Proof of the lower bound: the matrix

Let $1\le k<\ell$ and $\omega=e^{2\pi\mathrm i/\ell}$. Expand
$$
\prod_{s=0}^{k-1}(y-\omega^sx)=\sum_{i=0}^{k}a_i\,x^iy^{k-i}.
$$

**All $a_i$ are nonzero.** Write $a_{k,i}$ for $a_i$. Multiplying by $y-\omega^kx$ gives $a_{k+1,i+1}=a_{k,i+1}-\omega^ka_{k,i}$. By induction on $k$,
$$
a_{k,i}\prod_{h=0}^{i-1}(1-\omega^{h+1})=\prod_{h=0}^{i-1}(\omega^k-\omega^h).
$$
For $0\le i\le k<\ell$ the numbers $\omega^0,\dots,\omega^k$ are different, so the right side is not zero.

**The matrix.** Take $B$ from Lemma 2 and the numbers $m_r$ from Lemma 4. Let $c\ne0$ be a small complex number, $z=c^\ell$, $L=L_z$, and let $q_0,\dots,q_{\ell-1}$ be the polynomials that belong to this $z$. Define
$$
M\bigl((u,t),(w,t')\bigr)=\sum_{i=0}^{k}a_ic^i\,(B^i)_{uw}\,L(y^{k-i}q_tq_{t'}).
$$

**The pattern.** Let $\delta=d(u,w)$ and $\tau=|t-t'|$.

- If $\delta+\tau>k$, then each $i$ has $i<\delta$ or $k-i<\tau$. By Lemmas 3 and 4 every term is zero.
- If $\delta+\tau\le k$, then the terms with $i<\delta$ are zero. Divide by $c^\delta$ and let $c$ tend to $0$. All terms with $i>\delta$ disappear, and the limit is $a_\delta\,(B^\delta)_{uw}\,L_0(y^{k-\delta}q_tq_{t'})$, with the polynomials that belong to $z=0$. This is not zero,
  because $\tau\le k-\delta<\ell$. So the entry of $M$ is not zero if $c\ne0$ is small enough.

There are finitely many pairs of vertices, so one small $c\ne0$ serves for all. For this $c$, the entry of $M$ at two different vertices is nonzero exactly if they are neighbours in $(H\,\square\,P_\ell)^k$.

**The rank is at most $n(\ell-k)$.** Let
$$
\Phi=\prod_{s=0}^{k-1}(y-\omega^scx),\qquad\Phi'=\prod_{s=k}^{\ell-1}(y-\omega^scx),\qquad\Phi\,\Phi'=y^\ell-c^\ell x^\ell .
$$
For a polynomial $G=\sum_jg_j(x)y^j$ in $x$ and $y$ let $E(G)$ be the $n\times n$ matrix $\sum_jL(y^j)\,g_j(B)$. In words: apply $L$ to the powers of $y$ and put $B$ in place of $x$. Then:

- $M\bigl((u,t),(w,t')\bigr)$ is the entry of $E(q_tq_{t'}\Phi)$ at $(u,w)$. This is the definition of $M$.
- $E(G\,g(x))=E(G)\,g(B)$ for every polynomial $g$ in $x$ alone.
- $E(G\,\Phi\Phi')=0$ for every $G$. Indeed $E(Gy^\ell)=c^\ell E(G)$ by Lemma 4, and $E(Gc^\ell x^\ell)=c^\ell E(G)B^\ell=c^\ell E(G)$ by Lemma 2.

As a polynomial in $y$, the product $\Phi'$ is monic of degree $\ell-k$. Division with remainder gives
$$
q_{t'}=\Phi'h_{t'}+\sum_{j<\ell-k}r_{t',j}(x)\,y^j .
$$
Multiply by $q_t\Phi$ and apply $E$. The first part gives zero, and so
$$
M\bigl((u,t),(w,t')\bigr)=\sum_{j<\ell-k}\ \sum_{v}E(q_t\,\Phi\,y^j)_{uv}\;r_{t',j}(B)_{vw},
$$
where $v$ runs over the vertices of $H$. This writes $M$ as a product of a matrix with $n(\ell-k)$ columns and a matrix with $n(\ell-k)$ rows. So its rank is at most $n(\ell-k)$.

**End of the proof.** Lemma 1 gives $Z\ge n\ell-n(\ell-k)=kn$. Together with Section 5 this proves Theorem 1.

**The Addition.** $B$ is symmetric, so $M$ is symmetric. Its kernel has dimension at least $kn$. By Lemma 1 no matrix with this zero pattern has a kernel of larger dimension than $Z=kn$. ∎

## 8. Proof of Theorem 2

This section is a written proof. Lean does not check it. The vertices are $p=(p_1,\dots,p_d)$ with $0\le p_i<n_i$ for $i<d$ and $0\le p_d<\ell$. The distance of $p$ and $q$ is $\sum_i|p_i-q_i|$. The upper bound is Section 5 with $H=P_{n_1}\,\square\,\cdots\,\square\,P_{n_{d-1}}$.

*The functional.* By Section 9 there is one sequence $m_0,m_1,\dots$ that is good for all lengths up to the largest of $\ell,n_1,\dots,n_{d-1}$, and it can be chosen real. For a length $m$ let $L_m(\sum_ia_iy^i)=\sum_{i<m}m_ia_i$. On polynomials in
$x_1,\dots,x_{d-1},y$ let $T$ be the linear map with
$$
T(x_1^{\alpha_1}\cdots x_{d-1}^{\alpha_{d-1}}y^j)=L_{n_1}(x_1^{\alpha_1})\cdots L_{n_{d-1}}(x_{d-1}^{\alpha_{d-1}})\,L_\ell(y^j).
$$
It is zero on all multiples of $x_i^{n_i}$ and of $y^\ell$. For a vertex $p$ let $g_p$ be the product of the $d$ Gram-Schmidt polynomials with indices $p_1,\dots,p_d$, in the variables $x_1,\dots,x_{d-1},y$ and for the lengths $n_1,\dots,n_{d-1},\ell$.

*The matrix.* Let $\sigma=c_1x_1+\dots+c_{d-1}x_{d-1}$ and
$$
\Phi=\prod_{s<k}(y-\omega^s\sigma)=\sum_ia_i\sigma^iy^{k-i},\qquad M(p,q)=T(g_pg_q\Phi).
$$
Expand $\Phi$. For $\alpha=(\alpha_1,\dots,\alpha_{d-1})$ with $|\alpha|=\sum_i\alpha_i\le k$, the coefficient of $x^\alpha y^{k-|\alpha|}$ is $a_{|\alpha|}$ times a multinomial coefficient times $c^\alpha=\prod_ic_i^{\alpha_i}$. So $M(p,q)$ is a polynomial in the numbers $c_i$. Different $\alpha$ give different monomials $c^\alpha$, so nothing cancels.
The coefficient of $c^\alpha$ is a nonzero number times $T(g_pg_qx^\alpha y^{k-|\alpha|})$. This value is a product over the $d$ directions. By Section 9 it is

- zero if $\alpha_i\ge n_i$ for some $i<d$,
- zero if $\alpha_i<|p_i-q_i|$ for some $i<d$, or if $k-|\alpha|<|p_d-q_d|$,
- nonzero in all other cases. Note that $k-|\alpha|\le k<\ell$.

*The pattern.* If the distance of $p$ and $q$ is more than $k$, then for every $\alpha$ one of the inequalities in the second item holds. So $M(p,q)=0$. If the distance is at most $k$, take $\alpha_i=|p_i-q_i|$ for $i<d$. Then $\alpha_i<n_i$ and $k-|\alpha|\ge|p_d-q_d|$, so the coefficient of $c^\alpha$ is not zero, and $M(p,q)$ is not the zero polynomial in the $c_i$.
There are finitely many pairs. Hence one choice of the $c_i$ makes $M(p,q)\ne0$ for all pairs at distance at most $k$.

*The rank.* Let $\Phi'=\prod_{k\le s<\ell}(y-\omega^s\sigma)$. Then $\Phi\Phi'=y^\ell-\sigma^\ell$. Since $\ell>\sum_{i<d}(n_i-1)$, each monomial of $\sigma^\ell$ contains some $x_i$ at least $n_i$ times. So $T$ is zero on all multiples of $\Phi\Phi'$. Divide $g_q$ by $\Phi'$, as polynomials in $y$. Multiples of $x_i^{n_i}$ in the remainder do not matter. So the remainder counts only through its
coefficients at $x^\beta y^j$ with $\beta_i<n_i$ and $j<\ell-k$. These are $n(\ell-k)$ numbers. As in Section 7 this gives $\operatorname{rank}M\le n(\ell-k)$, and Lemma 1 gives $Z\ge kn$.

*Real matrices.* The $m_i$ are real. Let $c_i=e^{-\pi\mathrm i(k-1)/\ell}c_i'$ with $c_i'$ real. The factors of $\Phi$ are then $y-e^{\pi\mathrm i(2s-k+1)/\ell}\sigma'$ with $\sigma'=\sum_ic_i'x_i$ and $0\le s<k$. They are real or come in conjugate pairs. So $\Phi$ and $M$ are real, and $M$ is symmetric. A nonzero polynomial in the $c_i'$ is
not zero for all real $c_i'$, so the choice above can be made with real $c_i'$. The kernel of $M$ has dimension at least $kn$, and by Lemma 1 never more than $Z=kn$. ∎

## 9. Proof of Lemma 4 for $z=0$

This section repeats the argument of [3]. Let $m_0,m_1,\dots$ be complex numbers and let $L_n\bigl(\sum_ia_iy^i\bigr)=\sum_{i<n}m_ia_i$. In this section $n$ is any length. The map gives zero on all multiples of $y^n$. Define monic polynomials by the Gram-Schmidt rule
$q_t=y^t-\sum_{s<t}\frac{L_n(y^tq_s)}{L_n(q_s^2)}q_s$. Call the sequence *good for $n$* if

- (i) all coefficients of $q_t$ from $y^0$ to $y^t$ are nonzero, for $0\le t<n$,
- (ii) $L_n(y^jq_sq_t)\ne0$ whenever $s,t,j<n$ and $|s-t|\le j$.

With $j=0$, (ii) says $L_n(q_s^2)\ne0$, so $q_t$ is well defined for $t\le n$ and $L_n(fq_t)=0$ for $f$ of degree less than $t$. In particular $L_n(y^jq_sq_t)=0$ for $j<|s-t|$. So a sequence that is good for $n=\ell$ proves Lemma 4 for $z=0$.

*There is a sequence that is good for all $n\le N$.* We use induction on $N$. For $N=0$ there is nothing to check. Let a sequence be good for all $n\le N$. Replace $m_N$ by a small number $\varepsilon\ne0$, which may be real. This does not affect the conditions for $n\le N$. Write $L=L_{N+1}$, so
$L(f)=L_N(f)+\varepsilon\,[y^N]f$, where $[y^i]f$ is the coefficient of $y^i$. Let $q_t$ be the polynomials that belong to $L$.

*Small indices.* For $\varepsilon=0$ we have $L=L_N$, and all denominators for $t\le N$ are nonzero. So the coefficients of $q_t$, $t\le N$, are continuous in $\varepsilon$ near $0$. Hence (i) for $t<N$ and (ii) for $s,t,j<N$ remain true for small $\varepsilon$.

*The coefficients of $q_N$.* If $N=0$, then $q_0=1$. Let $N\ge1$ and $a_i=[y^i]q_N$. For $0\le i<N$ the polynomial $q_N$ is orthogonal to $y^{N-1-i}$, which says $\varepsilon a_{i+1}=-\sum_{h=0}^{i}m_{N-1-i+h}a_h$. Define $E_0=1$ and $E_{i+1}=-\sum_{h\le i}m_{N-1-i+h}\varepsilon^{i-h}E_h$. By induction
$a_i\varepsilon^i=a_0E_i$. At $\varepsilon=0$ the recursion reads $E_{i+1}=-m_{N-1}E_i$, and $m_{N-1}=L_N(y^{N-1})\ne0$ by (ii) for $N$. So $E_i\ne0$ for small $\varepsilon$. Since $a_N=1$, the number $a_0$ is not zero, and so no $a_i$ is zero. This is (i) for $t=N$.

*The case that $s$ or $t$ is $N$ and $j<N$.* For every polynomial $f$ we have $L(fq_N)=\varepsilon a_0[y^N]f$: terms of $f$ of degree more than $N$ are ignored, those of degree less than $N$ give zero, and $L(y^Nq_N)=\varepsilon a_0$. For $f=y^jq_t$ the right side is
$\varepsilon a_0[y^{N-j}]q_t$, which is nonzero for $N-j\le t$ by (i).

*The case $j=N$.* Here $L(y^Nq_sq_t)=\varepsilon q_s(0)q_t(0)\ne0$ by (i). ∎

## 10. Prior work, and how far simpler arguments reach

**Known cases and ingredients.**

- Zero forcing and Lemma 1 come from [2]. We did not open that paper. We know it through [1] and [5].
- **The case $k=1$** of Theorem 1 is known for $n\ge2$. Brešar and others ([6], Corollary 2.4(iii) and Theorem 2.2) state it in another language: they study a domination number that adds up with $Z$ to the number of vertices, and find $n(\ell-1)$ for $H\,\square\,P_\ell$ with $2\le n\le\ell$. They derive this from the value $Z=n$, which they credit to [2].
- **Paths and cycles.** For $H=P_n$ with $\ell\ge n$ Theorem 1 is contained in the main theorem of our study [3], which answers a corrected form of Conjecture 12 of [1]. The plan of the proof, Lemma 4 for $z=0$, the product $\Phi$ and about 580 lines of the Lean file come from there. If $H$ is a cycle, the graph is a cylinder. That case is contained in our study [4].
- **The paths $P_2$ and $P_3$.** For $H=P_2$, and for $H=P_3$ with $k\ge2$, Theorem 1 and the statement on matrices were proved before us by Budnitz ([12], Theorems 2 and 3, 14 December 2026), for all $\ell>k$. The matrices there are real symmetric, which is more than our Addition says, and their construction is different: two or three blocks, each a sum of $\ell-k$ explicit matrices of rank one. So these cases of our Theorem 2 are there too. A remark there covers a single row. Its Theorem 1 shows that the formula fails whenever $H$ is a path with more than $\ell$ vertices and $\ell>k$. It treats no other $H$.
- **Lemma 2.** Friedland [7] proved that for every complex $n\times n$ matrix $A$ and any $n$ numbers there is a diagonal matrix $D$ such that $A+D$ has these numbers as eigenvalues. We did not open [7]. We know the theorem through Cobb, Faust and Kretschmer ([8], page 1). With $n$ different $\ell$-th roots of unity it gives Lemma 2 at once, even with $\varepsilon=1$.
  For real symmetric matrices with the pattern of a given graph and prescribed different real eigenvalues, see Barrett and others ([9], Remark 2.15), who credit the existence of such matrices to Monfared and Shader.
- Kim, Kim and Lee ([5], Theorem 6.4) prove $Z(H\,\square\,C_\ell)=2n$ for the cycle $C_\ell$, connected $H$ and $\ell\ge\max(2n,3)$. This is a close relative of the case $k=1$ here.

**Counting outside neighbours.** For each $m$, the zero forcing number of a graph is at least the smallest number of outside neighbours of a set of $m$ vertices. To see this, let $S$ be the set of the first $m$ vertices that force. When they have done so, $Z+m$ vertices are black, among them $S$ and all neighbours of $S$. So $S$ has at most $Z$ outside neighbours. If there are fewer than $m$ forces in all, then fewer than $Z$ vertices lie outside any set of $m$ vertices.

*For connected $H$ with $n\ge2$ and for $k\le\ell-n+1$ this proves $Z\ge kn$, with the help of a known theorem.* The first step compares $H$ with a path. Let $S$ be a set of vertices of $H\,\square\,P_\ell$, and let $S_t$ be the part in layer $t$. Let $S'$ be the set in the grid $P_n\,\square\,P_\ell$ whose part in layer $t$ consists of the first $|S_t|$ vertices of $P_n$.
Since $H$ is connected, at least $\min(n,|X|+j)$ vertices of $H$ have distance at most $j$ from a given nonempty set $X$. If $X$ consists of the first vertices of a path, there is equality. The vertices within $k$ steps of $S$ in layer $t$ are those within $k-|s-t|$ steps of $S_s$ in $H$, for some $s$ with $|s-t|\le k$. Their number is at least the largest of the numbers
$\min(n,|S_s|+k-|s-t|)$ with $S_s$ not empty. For $S'$ it is equal to it, because the sets in question are nested. Hence $S'$ has at most as many outside neighbours in the $k$-th power of the grid as $S$ has in $(H\,\square\,P_\ell)^k$. For $k=1$, Otachi and Suda quote a related statement from Bollobás and Leader. It compares the largest of these bounds over all sizes of $S$ ([11], Lemma 2.10).

The second step is the theorem of Moghadam and of Bollobás and Leader (see [11], Theorem 2.5) on grids. It implies that among all sets of $n(n-1)/2$ vertices, the set of all $(r,t)$ with $r+t\le n-2$ has the fewest vertices within one step, and, applied again and again, within $k$ steps. Its outside neighbours in the $k$-th power are the vertices with $n-1\le r+t\le n-2+k$. If $n-2+k\le\ell-1$, there are $n$ of them for each value of $r+t$, together $kn$. If $H$ is not connected, add up the components. A component with one vertex gives a power of a path, for which the number $k$ is known ([1], Proposition 7; for $\ell=k+1$ the power is a complete graph).
For $H=P_n$ this bound was computed in [3] for $2\le n\le14$, $n\le\ell\le33$ and $1\le k<\ell$. There it gives $kn$ exactly if $n\le3$ or $k\le\ell-n+2$. By the first step it then gives $kn$ for every connected $H$ and these $n,\ell,k$.

For boxes the same theorem and the set of all $p$ with $\sum_ip_i<\sum_{i<d}(n_i-1)$ give Theorem 2 for $k\le\ell-\sum_{i<d}(n_i-1)$, if not all $n_i$ are $1$. Apart from the case $k=1$ and the grids in [3] and [12], we have not seen these consequences stated.

**Small cases.** The pathwidth of a graph is a lower bound for $Z$ (see [10], Lemma 4.20 and the text before it) that is at least as good as counting. We computed both bounds for all connected $H$ with at most four vertices and $\max(n,2)\le\ell\le5$, and for all $21$ connected graphs with five vertices and $\ell=5$. These are $164$ cases. Counting gives $kn$ in $145$ of them, and pathwidth in $155$. All cases that counting misses have $n\ge4$ and $k\ge\ell-n+3$.
One case that both bounds miss is the bull, a triangle with two further vertices attached to two different corners. For $\ell=5$ and $k=4$ both bounds are $19$, and a complete search confirms $Z=20$.

**What this note adds.** The new proof is needed only for the larger values of $k$: in Theorem 1 only for $k\ge\ell-n+2$, and in the computed cases only for $n\ge4$ and $k\ge\ell-n+3$. If $n$ is large and $\ell$ is close to $n$, this is almost every $k$. If $\ell$ is much larger than $n$, it is only the $k$ near $\ell$. In Theorem 2 it is needed only for $k>\ell-\sum_{i<d}(n_i-1)$. The proof treats all $k<\ell$ and all graphs $H$ in the same way, and it gives the matrices of the Addition for every $H$.

**Boxes with $k=1$.** Here Theorem 2 also follows from the known pathwidth of such boxes ([11], Theorem 3.1), because $Z$ is at least the pathwidth. If $\ell$ is the longest side, that theorem allows $\ell=\sum_{i<d}(n_i-1)$ too, one less than Theorem 2.

## 11. What Lean checks

Lean checks Theorem 1 and the Addition on complex symmetric matrices, for every finite graph $H$, connected or not. In the Lean proof the rank of $M$ does not appear as such. Lean checks that $M$ factors through a space with $n(\ell-k)$ coordinates, and derives the bound from that. The file `theorem_mapping.md` names each statement. `lean/Audit.lean` states both results again with notions from
Mathlib only. There the $k$-th power is defined through the distance in $H\,\square\,P_\ell$, which is infinite between different components.

Lean does **not** check Theorem 2 with its real matrices, the remarks in Section 2, the moves described in Section 3, the comparison in Section 10, the computations, the credit given to others, or whether the result is new.

The programs in `tests/` find $Z$ by complete search for all $18$ graphs $H$ with at most four vertices and $\max(n,2)\le\ell\le5$, and for four graphs with five vertices and $\ell=5$. All $159$ cases agree with Theorem 1. For Theorem 2 the same search was done for the boxes $2\times2\times3$ and $2\times3\times4$, for all $k<\ell$, and for the three shorter boxes named in Section 2. The programs also compute the two bounds of Section 10.

## 12. Limits

- For general $H$ the matrices in the Addition are complex. We do not know whether real symmetric matrices reach the same kernel dimension for every $H$ and every $k<\ell$.
- For a given graph $H$ we do not know the smallest $\ell$ from which on the formula $kn$ holds. Section 2 shows that the largest distance in $H$ alone does not decide it.
- We do not treat the case $k\ge\ell$. If $H$ is a path or a cycle, the studies [3] and [4] have the answer.
- We do not describe all smallest zero forcing sets.
- The literature search was short, see `novelty_assessment.md`. Work in other terminology may have been missed.

## 13. References

[1] A. Abiad, M. Flagg, S. Ghasemi Nezhad and S. Zeijlemaker. *The Zero Forcing Number of Graph Powers.* arXiv:2610.03892v1, 2 October 2026. <https://arxiv.org/abs/2610.03892v1>

[2] AIM Minimum Rank – Special Graphs Work Group. *Zero forcing sets and the minimum rank of graphs.* Linear Algebra and its Applications 428 (2008), 1628–1648. <https://doi.org/10.1016/j.laa.2007.10.009>

[3] OAMD-2026-0024. *The zero forcing number of every power of a rectangular grid.* AI-generated study of the same project, 2026.

[4] OAMD-2026-0052. *The zero forcing number of every power of a cylinder.* AI-generated study of the same project, 2026.

[5] Y. H. Kim, Y. Kim and B. Lee. *Stabilization of zero forcing numbers of finite quotients of periodic graphs.* arXiv:2611.13244, November 2026. <https://arxiv.org/abs/2611.13244>

[6] B. Brešar, Cs. Bujtás, T. Gologranc, S. Klavžar, G. Košmrlj, B. Patkós, Zs. Tuza and M. Vizer. *Grundy dominating sequences and zero forcing sets.* arXiv:1702.00828v1, 2017. <https://arxiv.org/abs/1702.00828v1>

[7] S. Friedland. *Matrices with prescribed off-diagonal elements.* Israel Journal of Mathematics 11 (1972), 184–189. Not opened, known through [8].

[8] J. Cobb, M. Faust and A. Kretschmer. *Inverse eigenvalue problems, Floquet isospectrality and the Hilbert–Chow morphism.* arXiv:2601.09604v1, 2026. <https://arxiv.org/abs/2601.09604v1>

[9] W. Barrett, S. Fallat, H. T. Hall, L. Hogben, J. C.-H. Lin and B. L. Shader. *Generalizations of the Strong Arnold Property and the minimum number of distinct eigenvalues of a graph.* arXiv:1511.06705v2, 2016. <https://arxiv.org/abs/1511.06705v2>

[10] R. Scheffler. *On the parameterized complexity of Grundy domination and zero forcing problems.* arXiv:2508.18104, 2025. <https://arxiv.org/abs/2508.18104>

[11] Y. Otachi and R. Suda. *Bandwidth and pathwidth of three-dimensional grids.* arXiv:1101.0964, 2011. <https://arxiv.org/abs/1101.0964>

[12] J. Budnitz. *Maximum nullity of powers of narrow grids.* Manuscript, 14 December 2026, on GitHub, commit 9f62eb1. <https://github.com/budnitzjacob-design/portfolio/blob/9f62eb1/manuscripts/grid-gram.pdf>
