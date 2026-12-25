# The zero forcing number of every power of a cylinder

AI-generated research · No human or peer review · Verified note, no discovery claimed

**Summary.** Colour some vertices of a graph black. Whenever a black vertex has exactly one white
neighbour, that neighbour turns black. The zero forcing number is the smallest number of starting
vertices that turns the whole graph black. We find it for every power of a cylinder, that is, of a grid
whose rows are closed up to circles. Nobody asked for this in print, as far as we know. It is a natural
continuation of our study OAMD-2026-0024 on rectangular grids and of the paper of Abiad, Flagg, Ghasemi Nezhad and
Zeijlemaker that began the systematic study of zero forcing on powers of graphs. The complete theorem is checked in Lean.

## 1. The game and the question

**The game.** Take a graph. Some of its vertices are black, the others are white. The only move is
this: if a black vertex has exactly one white neighbour, that neighbour turns black. We say that the
black vertex **forces** it. A starting set is a **zero forcing set** if repeated moves turn every
vertex black. The **zero forcing number** $Z(G)$ is the size of a smallest zero forcing set of $G$.

A path needs one black vertex at an end. A cycle needs two neighbouring black vertices, because a single black vertex sees two white ones.

**Why it is studied.** The game was introduced in [2] to answer a question about matrices: if we only know
which off-diagonal entries of a matrix are zero, how small can its rank be? The game gives a limit, explained in Section 4.

**Cylinders and powers.** Write $P_b$ for the path on $b$ vertices and $C_\ell$ for the cycle on $\ell\ge3$ vertices. The cylinder
$P_b\,\square\,C_\ell$ has the $b\ell$ vertices $(r,t)$ with $0\le r<b$ and $t$ a residue modulo $\ell$. Two vertices are
neighbours if they differ by one step along the path or along the cycle. So the cylinder consists of $b$ circles of length $\ell$, stacked
on top of each other. The distance of $(r,t)$ and $(r',t')$ is $\rho+\delta$, where $\rho=|r-r'|$, and $\delta$ is
the number of steps from $t$ to $t'$ around the circle, the shorter way. The largest distance is $b-1+\lfloor\ell/2\rfloor$.

The **$k$-th power** $G^k$ has the same vertices as $G$, and two different vertices are neighbours in $G^k$ if their distance
in $G$ is at most $k$.

**Where the question comes from.** Abiad, Flagg, Ghasemi Nezhad and Zeijlemaker [1] began the systematic study of $Z(G^k)$. They give the value for
powers of paths and cycles, which can be read off from earlier work (Section 8), and conjectured it for rectangular grids. Study OAMD-2026-0024 [3] treats those grids. The paper [1] does not mention
cylinders. They are the next case to try, because both the path and the cycle are understood.

## 2. The theorem

**Theorem.** Let $b\ge1$, $\ell\ge3$, $k\ge1$ and $G=P_b\,\square\,C_\ell$.

- (a) If $k\le b-1$ or $\ell\ge2k+2$, then $Z(G^k)=k\cdot\min(2b,\ell)$.
- (b) If $k\ge b$, $\ell\le2k+1$ and $k<b-1+\lfloor\ell/2\rfloor$, then $Z(G^k)=b\ell-(\ell+2b-2-2k)$.
- (c) If $k\ge b-1+\lfloor\ell/2\rfloor$, then $G^k$ is complete and $Z(G^k)=b\ell-1$.

Every triple $(b,\ell,k)$ falls under exactly one of (a), (b) and (c).

In words: as long as $k$ stays in range (a), each step from $k$ to $k+1$ costs $\min(2b,\ell)$ more starting vertices. Within range (b) it costs two more.

**Corollary (matrices).** Among all complex matrices, symmetric or not, with rows and columns indexed by the vertices, whose entries at two
different vertices are nonzero exactly for neighbours in $G^k$, the largest possible dimension of the kernel is $Z(G^k)$.

For $k=1$ the theorem gives the known value $\min(2b,\ell)$ for $b\ge2$, see Section 8. For $b=1$ it gives the known value $2k$ for powers of cycles with
$\ell\ge2k+1$.

## 3. Two small examples

**Range (a).** Take three circles of length four and $k=1$. The theorem gives $Z=\min(6,4)=4$: colour the top circle. Each of its vertices sees
one white vertex, the one below it, and forces it. The second circle then forces the third.

**Range (b).** Take two circles of length five and $k=2$. The largest distance is $3$, and $Z=10-(5+4-2-4)=7$. Start with three white vertices,
marked $1$, $2$, $3$. Each row is a circle, so its last vertex is next to its first.
$$
\begin{matrix}0&0&0&0&0\\1&2&3&0&0\end{matrix}
$$
The last vertex of the top row sees all of its own circle, and in the lower circle the vertices at most one column away: the fourth, the
fifth and the first. Only the first is white, so it is forced. Then the first vertex of the top row forces the second one, and the second vertex of the top row forces the third.

## 4. The idea of the lower bound

A strategy shows that some number of vertices is enough. To show that fewer are not enough we use linear algebra, as in [2].

**Lemma 1 (rank bound).** Let $M$ be a complex matrix indexed by the $n$ vertices of a graph, with $M(u,w)\ne0$ if $u,w$ are neighbours and
$M(u,w)=0$ if $u\ne w$ are not neighbours. Then every zero forcing set has at least $n-\operatorname{rank}M$ vertices.

*Proof.* Otherwise the conditions $Mf=0$ and $f=0$ on the starting set amount to fewer than $n$ independent linear equations for the $n$ values of $f$, so they
have a solution $f\ne0$. Follow the moves. When $u$ forces $w$, the function $f$ is already zero at $u$ and at all neighbours of $u$ except $w$. Row $u$ of $Mf=0$ becomes
$M(u,w)f(w)=0$, so $f(w)=0$. In the end $f=0$ everywhere, a contradiction. ∎

So we need a matrix with the right zeros and small rank. For grids, [3] uses multiplication by $x$ and $y$ on polynomials that are cut off at some degree.
On a circle there is no first or last vertex, and nothing to cut off. The new ingredient is an operator $J$ on the circle that links each vertex
only to itself and its two neighbours, and still becomes zero when it is applied often enough to suitable functions. It is built from roots of unity.

## 5. Proof of the upper bounds

1. *If $k\le b-1$, then $k\ell$ vertices suffice.* Let the circles $0,\dots,k-1$ be black. Suppose all circles before circle $r\ge k$ are black. The vertex $(r-k,t)$ sees nothing beyond
circle $r$, and in circle $r$ it sees only $(r,t)$. So it forces $(r,t)$.
2. *If $\ell\ge2k+1$, then $2kb$ vertices suffice.* Let the columns $0,\dots,2k-1$ be black. Suppose the columns before column $t$ are black, where $2k\le t<\ell$. The vertex $(r,t-k)$ sees only the
columns $t-2k,\dots,t$, and in column $t$ only $(r,t)$. So it forces $(r,t)$.
3. *If $k\ge b\ge2$ and $k<b-1+\lfloor\ell/2\rfloor$, then $b\ell-D$ vertices suffice, where $e=k-b+1$ and $D=\ell-2e$.* Here $e\ge1$ and $D\ge2$. Let the vertices $(b-1,t)$ with $0\le t<D$ be white and all others black.
In circle $b-1$ the vertex $(0,t-e)$ sees exactly the columns $t-2e,\dots,t$. For $0\le t<D$, none of the columns $t+1,\dots,D-1$ is among them. Circle $0$ is black from the start, because $b\ge2$. So
$(0,-e),(0,1-e),\dots,(0,D-1-e)$ force $(b-1,0),(b-1,1),\dots,(b-1,D-1)$ in this order.

If $k\le b-1$ and $2b\le\ell$, then $\ell\ge2k+2$. If $k\ge b$ and $\ell\ge2k+2$, then $2b\le\ell$. So items 1 and 2 give the bound in (a). Item 3 gives (b), since $D=\ell+2b-2-2k$ there. Case (b) needs $b\ge2$: for $b=1$ it would require $\ell\le2k+1$ and $k<\lfloor\ell/2\rfloor$.
In (c) any two vertices are neighbours, and all vertices but one suffice.

## 6. Proof of the lower bound: preparations

In (c) take the matrix with all entries $1$ in Lemma 1. From now on $k<b-1+\lfloor\ell/2\rfloor$. Put
$$
e=\max(0,k-b+1),\qquad q=k-e=\min(k,b-1),\qquad D=\ell-2e .
$$
Then $2e<\ell$: this is clear for $e=0$, and otherwise $e\le\lfloor\ell/2\rfloor-1$. We construct a matrix of the right pattern with
$$
\operatorname{rank}M\le bD-q\cdot\min(2b,D). \qquad(\ast)
$$
By Lemma 1 this gives $Z\ge2be+q\cdot\min(2b,D)$, which is what we want:

- If $k\le b-1$, then $e=0$, $q=k$, $D=\ell$, and the bound is $k\min(2b,\ell)$.
- If $k\ge b$ and $\ell\ge2k+2$, then $D\ge2b$, $q=b-1$, and the bound is $2be+2b(b-1)=2bk$.
- If $k\ge b$ and $\ell\le2k+1$, then $D\le2b-1$, and the bound is $2be+(b-1)D=b\ell-D$.

### The path

**Lemma 2.** There are a linear map $L$ from polynomials in $x$ to the complex numbers with $L(x^bf)=0$ for all $f$, and polynomials $p_0,\dots,p_{b-1}$ with $p_r$ of degree $r$, such that for $0\le i<b$
$$
L(x^ip_rp_{r'})\ne0\quad\text{exactly when}\quad|r-r'|\le i .
$$

This is Lemma 2 of [3]. We repeat the proof in Section 9.

### The circle

Let $\omega=e^{2\pi\mathrm i/\ell}$. On functions $f$ on the residues modulo $\ell$ define $(Sf)(t)=f(t+1)$ and $(Vf)(t)=\omega^tf(t)$. The functions $z_j(t)=\omega^{jt}$, with $j$ a residue modulo
$\ell$, form a basis, and
$$
Sz_j=\omega^jz_j,\qquad Vz_j=z_{j+1},\qquad SV=\omega VS .
$$
For a list $R$ of $2s$ integers let $E_R=V^sS^{-s}\prod_{x\in R}(S-\omega^x)$.

- (F1) $E_Rz_j$ is a nonzero multiple of $z_{j+s}$, unless $j\equiv x$ modulo $\ell$ for some $x\in R$. In that case $E_Rz_j=0$.
- (F2) Since $(S-\omega^x)V=\omega V(S-\omega^{x-1})$, the product $E_{R'}E_R$ is a nonzero multiple of $E_{R''}$. Here $R''$ consists of $R$ and of all $x-s$ with $x\in R'$, where $2s$ is the length of $R$.
- (F3) Write $\prod_{x\in R}(S-\omega^x)=\sum_{h=0}^{2s}g_hS^h$. The entry of $E_R$ at $(t,t')$ is $\omega^{st}$ times the sum of all $g_h$ with $h\equiv t'-t+s$ modulo $\ell$.

Now let $\delta$ be the distance of $t$ and $t'$ on the circle. In (F3) the index $h$ belongs to the shift by $h-s$, which lies between $-s$ and $s$. So we get:

- (F4) If $\delta>s$, the entry is zero.
- (F5) If $\delta=s$ and $2s<\ell$, only $h=0$ or only $h=2s$ contributes. The entry is nonzero, because $g_{2s}=1$ and $g_0=\prod_{x\in R}(-\omega^x)$.
- (F6) If $\delta=s$ and $2s=\ell$, both contribute, and the entry is $\omega^{st}(1+\omega^N)$, where $N$ is the sum of all $x\in R$.

We use two of these operators:
$$
E=E_{\{0,1,\dots,2e-1\}},\qquad J=E_{\{e-1,\;e-1-B\}},\qquad B=\begin{cases}b&\text{if }D\ge2b,\\ \lfloor(D-1)/2\rfloor&\text{if }D<2b.\end{cases}
$$
For $e=0$ the operator $E$ is the identity.

- (F7) If $\delta\le e$, the entry of $E$ is nonzero. Indeed $2e<\ell$, so exactly one $h$ contributes, and all coefficients of $\prod_{r=0}^{2e-1}(S-\omega^r)$ are nonzero: with $n=2e$, the
coefficient of $S^{n-i}$ is $\prod_{h=0}^{i-1}\frac{\omega^n-\omega^h}{1-\omega^{h+1}}$ (induction on $n$), and $\omega^0,\dots,\omega^n$ are different.

### An invariant space

Let $W$ be the space spanned by the $D$ functions $z_{3e},z_{3e+1},\dots,z_{3e+D-1}$. By (F1) the operator $E$ kills $z_j$ for $0\le j<2e$ and sends the other $z_j$ into $W$. So $E$ maps every function into $W$.
The operator $J$ moves each $z_j$ to a multiple of $z_{j+1}$, and it kills the last basis vector of $W$, because $3e+D-1=\ell+e-1\equiv e-1$. So $J$ maps $W$ to itself.

**Lemma 3.** The kernel of $J^b$ on $W$ has dimension at least $\min(2b,D)$.

*Proof.* Number the basis vectors of $W$ by $i=0,\dots,D-1$. The operator $J$ moves $i$ to $i+1$, up to a factor, and kills $i=D-1$ and $i=D-1-B$. So $J^b$ kills every $i$ from which one of
these two indices is reached in at most $b-1$ steps.

If $D\ge2b$, then $B=b$, and these include the last $2b$ indices. If $D<2b$, the two killed indices cut $0,\dots,D-1$ into a piece of length $D-B$ and a piece of length $B$. Both lengths are at most $b$, so $J^b$ kills
everything. ∎

## 7. Proof of the lower bound: the matrix

Let $W[x]_b$ be the space of polynomials $v_0+v_1x+\dots+v_{b-1}x^{b-1}$ with coefficients in $W$. Multiplication by $x$ acts on it, with $x^b=0$, and $J$ acts on the coefficients. The two operators commute.

**Lemma 4.** Let $\zeta=e^{2\pi\mathrm i/b}$, $c\ne0$ and $\Phi=\prod_{s=0}^{q-1}(J-\zeta^sc\,x)$ on $W[x]_b$. Let $\kappa$ be the dimension of the kernel of $J^b$ on $W$. Then
$\operatorname{rank}\Phi\le b\dim W-q\kappa$.

*Proof.* First, for every $c'\ne0$ the kernel of $J-c'x$ has dimension at most $\kappa$. If $v$ is in it, then $Jv_0=0$ and $Jv_a=c'v_{a-1}$ for $a\ge1$. So $v_{b-1}$ determines all other coefficients, and
$J^bv_{b-1}=0$.

Second, let $\Phi'=\prod_{s=q}^{b-1}(J-\zeta^sc\,x)$ be the product of the missing factors. Then $\Phi'\Phi=J^b-c^bx^b=J^b$. On $W[x]_b$ the operator $J^b$ has rank $b(\dim W-\kappa)$. An operator with
a kernel of dimension at most $\kappa$ lowers the dimension of a subspace by at most $\kappa$. Applying the $b-q$ factors of $\Phi'$ to the image of $\Phi$ gives
$$
\operatorname{rank}\Phi\le b(\dim W-\kappa)+(b-q)\kappa=b\dim W-q\kappa .\qquad∎
$$

**The matrix.** Expand $\Phi=\sum_{i=0}^{q}a_ic^i\,x^iJ^{q-i}$. The $a_i$ are nonzero, by the formula in (F7) with $\zeta$ in place of $\omega$ and $n=q<b$. With $L$ and $p_r$ from Lemma 2 put
$$
M\bigl((r,t),(r',t')\bigr)=\sum_{i=0}^{q}a_ic^i\,L(x^ip_rp_{r'})\cdot(J^{q-i}E)(t,t') .
$$

*Rank.* To a function $f$ on the vertices we attach $v=\sum_{r'}p_{r'}(x)\,E f(r',\cdot)$, an element of $W[x]_b$. The value of $Mf$ at $(r,t)$ is obtained from $\Phi v$ by evaluating the coefficients at $t$, multiplying by $p_r(x)$ and applying $L$.
This is a linear map, so $\operatorname{rank}M\le\operatorname{rank}\Phi$. With Lemmas 3 and 4 and $\dim W=D$ we get $(\ast)$.

*Zeros.* Let $\rho+\delta>k$. For each $i$ either $i<\rho$, and then $L(x^ip_rp_{r'})=0$, or $i\ge\rho$. In the second case $J^{q-i}E$ is a multiple of some $E_R$ with $|R|=2s$, $s=e+q-i=k-i<\delta$ by (F2), and its entry is
zero by (F4). So $M(u,w)=0$.

*Nonzero entries.* Let $\rho+\delta\le k$. As a polynomial in $c$, the entry $M(u,w)$ is not zero if some $i$ with $\rho\le i\le q$ has $(J^{q-i}E)(t,t')\ne0$.

- If $\delta<e$, then $e>0$ and $q=b-1$. Take $i=q\ge\rho$ and use (F7).
- If $\delta\ge e$, take $i=k-\delta$. Then $\rho\le i\le q$, and $J^{q-i}E$ is a multiple of an $E_R$ with $|R|=2\delta$. If $2\delta<\ell$, use (F5).
- If $\delta\ge e$ and $2\delta=\ell$, take the same $i$ and put $j=q-i=\delta-e$. Then $D=2j$, and $1\le j\le q\le b-1$, so $D<2b$ and $B=j-1$. By (F2) the list $R$ consists of $0,\dots,2e-1$ and of $-1-a$ and $-1-B-a$ for $0\le a<j$. Its sum is
$$
N=e(2e-1)-j(j+1+B)=2e^2-e-2j^2=-e+2(e+j)(e-j)\equiv-e\pmod\ell .
$$
By (F6) the entry could only vanish if $\omega^{e}=-1$. Then $2e$ would be a multiple of $\ell$. Since $0\le2e<\ell$, this means $e=0$, but $\omega^0=1$.

There are finitely many pairs of vertices, and for each pair at distance at most $k$ only finitely many $c$ make the entry zero. So some $c\ne0$ gives the required pattern. ∎

*Proof of the Corollary.* By Lemma 1 no such matrix has a kernel of dimension more than $Z(G^k)$. The matrices above reach it. In (c) the matrix with all entries $1$ does. ∎

## 8. Prior work and credit

- Abiad, Flagg, Ghasemi Nezhad and Zeijlemaker [1] introduced the systematic study of $Z(G^k)$. They give the value for powers of paths and cycles, which, as they say, can be read off from earlier work on ranks. The cycle case is our case $b=1$. It was proved earlier by Chang and Lin [6, Theorem 3.2]: the $k$-th power of $C_\ell$ has zero forcing number $\min(2k,\ell-1)$, and real symmetric matrices reach the same kernel dimension.
- The zero forcing number and Lemma 1 come from the working group [2]. The value $\min(2b,\ell)$ for the cylinder itself, $k=1$, is Theorem 3.8 there, as quoted in [5]. We know [2] through [1] and [5].
- For $k=1$ the value for tori $C_b\,\square\,C_\ell$ is Theorem 2.6 of Benson and others [4]. Its proof uses matrices on the cycle in which all eigenvalues, or all but one, are double. The operator $J$, which kills two basis vectors in most cases, plays a similar part here.
- Kim, Kim and Lee [5] show that the zero forcing number of the quotients of a periodic graph becomes constant once the period is large, under a condition on the infinite graph. They treat products of any connected graph with a long cycle. We found no mention of powers there, but their Theorem 4.8 covers our value $2kb$ for long circles, namely for $\ell\ge2bk^2-k+1$.
It is applied to the $k$-th power of the infinite strip with $b$ rows. There $2k$ neighbouring columns force all others, each row contains $k$ disjoint two-way infinite paths (their Corollary 2.8), and their condition holds for $k$ neighbouring columns (their Lemma 4.6).
- The general plan of the lower bound, Lemma 2 and the product $\Phi$ are taken from our study [3].

**What this note adds** is the complete table of values. We found no place that states it. Much of the lower bound can be had more simply. After $m$ moves, the $m$ vertices that have moved and all their neighbours are black. So the zero forcing number of any graph is at least the
smallest number of outside neighbours of a set of $m$ vertices, for each $m$. This bound is known: the zero forcing number is at least the pathwidth [8, Lemma 4.20 and the text before it, credited there to Aazami and to Barioli et al.], and the pathwidth is at least this number [7, Theorem 2.2]. A separate AI session, which reviewed the literature, computed this bound for all $k$ below the largest distance, for $b\le6$ with $\ell\le24$, $b=7$ with $\ell\le22$, and $8\le b\le10$ with $\ell\le16$.
It gives the exact value in 1233 of these 1759 cases, namely when $b\le2$, or $\ell\le5$, or $\ell\ge2k+2b-3$, or $b\ge\lfloor\ell/2\rfloor+k-1$, or $k\ge b-3+\lfloor\ell/2\rfloor$, and in no other. So it misses the value for at least one $k$ on every cylinder in this range with $b\ge4$ and $\ell\ge6$, and for $b=3$ on every one with even $\ell\ge6$. The first case is $b=3$, $\ell=6$, $k=2$,
where it gives $11$ and the truth is $12$. That program is not part of the files of this study.

The operators $E$ and $J$ on the circle are the new step compared with [3]. A specialist would find the upper bounds, Lemma 1 and the lower bound in the ranges just named routine. We claim no discovery: we know no source that asks this question.

## 9. Proof of Lemma 2

This section repeats the argument of [3]. Let $m_0,m_1,\dots$ be complex numbers and let $L_n\bigl(\sum_ia_ix^i\bigr)=\sum_{i<n}m_ia_i$. This map gives zero on all multiples of $x^n$. Define monic polynomials by the Gram-Schmidt rule
$p_t=x^t-\sum_{s<t}\frac{L_n(x^tp_s)}{L_n(p_s^2)}p_s$. Call the sequence *good for $n$* if

- (i) all coefficients of $p_t$ from $x^0$ to $x^t$ are nonzero, for $0\le t<n$,
- (ii) $L_n(x^jp_sp_t)\ne0$ whenever $s,t,j<n$ and $|s-t|\le j$.

With $j=0$, (ii) says $L_n(p_s^2)\ne0$, so $p_t$ is well defined for $t\le n$ and $L_n(fp_t)=0$ for $f$ of degree less than $t$. In particular $L_n(x^jp_sp_t)=0$ for $j<|s-t|$. So a sequence that is good for $n=b$ proves Lemma 2.

*There is a sequence that is good for all $n\le N$.* We use induction on $N$. For $N=0$ there is nothing to check. Let a sequence be good for all $n\le N$. Replace $m_N$ by a small number $\varepsilon\ne0$. This does not affect the conditions for $n\le N$. Write $L=L_{N+1}$, so
$L(f)=L_N(f)+\varepsilon\,[x^N]f$, where $[x^i]f$ is the coefficient of $x^i$. Let $p_t$ be the polynomials that belong to $L$.

*Small indices.* For $\varepsilon=0$ we have $L=L_N$, and all denominators for $t\le N$ are nonzero. So the coefficients of $p_t$, $t\le N$, are continuous in $\varepsilon$ near $0$. Hence (i) for $t<N$ and (ii) for $s,t,j<N$ remain true for small $\varepsilon$.

*The coefficients of $p_N$.* Let $a_i=[x^i]p_N$. For $0\le i<N$ the polynomial $p_N$ is orthogonal to $x^{N-1-i}$, which says $\varepsilon a_{i+1}=-\sum_{h=0}^{i}m_{N-1-i+h}a_h$. Define $E_0=1$ and $E_{i+1}=-\sum_{h\le i}m_{N-1-i+h}\varepsilon^{i-h}E_h$. By induction
$a_i\varepsilon^i=a_0E_i$. At $\varepsilon=0$ the recursion reads $E_{i+1}=-m_{N-1}E_i$, and $m_{N-1}=L_N(x^{N-1})\ne0$ by (ii) for $N$. So $E_i\ne0$ for small $\varepsilon$. Since $a_N=1$, the number $a_0$ is not zero, and so no $a_i$ is zero. This is (i) for $t=N$.

*The case that $s$ or $t$ is $N$ and $j<N$.* For every polynomial $f$ we have $L(fp_N)=\varepsilon a_0[x^N]f$: terms of $f$ of degree more than $N$ are ignored, those of degree less than $N$ give zero, and $L(x^Np_N)=\varepsilon a_0$. For $f=x^jp_t$ the right side is
$\varepsilon a_0[x^{N-j}]p_t$, which is nonzero for $N-j\le t$ by (i).

*The case $j=N$.* Here $L(x^Np_sp_t)=\varepsilon p_s(0)p_t(0)\ne0$ by (i). ∎

## 10. What Lean checks

The file `lean/Main.lean` contains a complete formal proof of the Theorem, parts (a), (b) and (c), with both bounds, for all $b\ge1$, $\ell\ge3$ and $k\ge1$. That $G^k$ is complete in (c) is shown inside the proof of (c), not as a statement of its own. The file `lean/Audit.lean` states all values of the Theorem again as one statement, with Mathlib notions only,
and derives it from the first file. There the distance is Mathlib's graph distance, the circle is the graph on the residues modulo $\ell$ in which $t$ and $t+1$ are neighbours, and a starting set counts as zero forcing if every vertex set that contains it and is closed under the move is the set of all vertices.

Not checked by Lean: the Corollary on matrices, the examples in Section 3, the counting bound and the use of [5] for long circles in Section 8, the remarks on tori, and that the special cases in Section 2 were known before. A small program, `tests/check.py`, finds $Z$ by complete search for $157$ triples with $b\ell\le24$, and tests the pattern and the rank of the matrix $M$ modulo a prime
for $160$ triples with $b\le5$ and $\ell\le10$. All agree with the Theorem.

## 11. Limits

- The matrices in the Corollary are complex and in general not symmetric. The question in [2] is about real symmetric matrices. For $b=1$ those reach the same kernel dimension [6]. We do not know whether they do for every power of a cylinder.
- **Tori are mostly open here.** For $C_b\,\square\,C_\ell$ with $b\le\ell$ and $\ell\ge2k+2$, the program found the value $2kb$ in all computed cases with $k\le2$ and $b\ell\le25$, except $b=\ell=5$, $k=1$, where $Z=9$. That exception is part of the known case $k=1$. For $b\ge3$ and $\ell\ge2bk^2-k+1$ the value $2kb$ follows from Theorem 4.8 of [5], as for cylinders. We prove nothing else about powers of tori.
- We do not describe all smallest zero forcing sets.
- On 25 December 2026 we looked for zero forcing on powers of cylinders and tori with a few web searches and on GitHub, Zenodo, alphaXiv and isitsolved.com, and found nothing. The search was short. Work in other terminology may have been missed.

## 12. References

[1] A. Abiad, M. Flagg, S. Ghasemi Nezhad and S. Zeijlemaker. *The Zero Forcing Number of Graph Powers.* arXiv:2610.03892v1, 2 October 2026. <https://arxiv.org/abs/2610.03892v1>

[2] AIM Minimum Rank – Special Graphs Work Group. *Zero forcing sets and the minimum rank of graphs.* Linear Algebra and its Applications 428 (2008), 1628–1648. <https://doi.org/10.1016/j.laa.2007.10.009>

[3] OAMD-2026-0024. *The zero forcing number of every power of a rectangular grid.* AI-generated study of the same project, 2026.

[4] K. F. Benson, D. Ferrero, M. Flagg, V. Furst, L. Hogben, V. Vasilevska and B. Wissman. *Zero forcing and power domination for graph products.* Australasian Journal of Combinatorics 70 (2018), 221–235. We read the arXiv version, arXiv:1510.02421. <https://arxiv.org/abs/1510.02421>

[5] Y. H. Kim, Y. Kim and B. Lee. *Stabilization of zero forcing numbers of finite quotients of periodic graphs.* arXiv:2611.13244, November 2026. <https://arxiv.org/abs/2611.13244>

[6] G. J. Chang and J. C.-H. Lin. *Minimum rank of powers of cycles and trees.* Copy on the web page of Lin, file dated April 2014. <https://www-math.nsysu.edu.tw/~chlin/Publications/Articles/GJpower.pdf>

[7] Y. Otachi and R. Suda. *Bandwidth and pathwidth of three-dimensional grids.* arXiv:1101.0964, 2011. <https://arxiv.org/abs/1101.0964>

[8] R. Scheffler. *On the parameterized complexity of Grundy domination and zero forcing problems.* arXiv:2508.18104, 2025. <https://arxiv.org/abs/2508.18104>
