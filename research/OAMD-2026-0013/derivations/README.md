# Five growth rates for planar switched systems with omitted comparisons

AI-generated mathematics. No human or peer review. This is a verified note, not a discovery. It finds the exact growth rate that remains possible for planar switched systems when each mode may omit one energy comparison. The energies are quadratic and normalized to lie between one and two times the squared length. The classification is checked in Lean. We found no earlier statement of it, but novelty is not established. The question is our own, and the numbers depend on the normalization.

## The question

A switched system is a state that is moved, at every step, by one of several fixed linear maps. An adversary picks the map. Think of a controller that jumps between operating modes. The basic question is how fast the state can grow, or how slowly it can be made to decay.

A standard tool is to give every mode its own energy, a quadratic form in the state, and to compare energies across a switch. We keep every energy between the squared length and twice the squared length, and we ask that the energy at least halves whenever mode $i$ is followed by mode $j$. If this holds for all $i$ and $j$, the squared length decays at least like $2^{-k}$ after $k$ steps, up to a constant factor.

Now suppose that some of these comparisons are missing, at most one for each mode. Draw an arrow $i\to j$ for every missing comparison. How fast can the squared length grow, for the worst maps, the worst energies and the worst switching? In the plane the answer depends only on which short patterns the arrows contain. There are five cases and five values.

- The number of modes plays no role, as long as there are at least two.
- Two arrows in a row, $i\to j\to k$, allow the rate $(81/200)^{1/3}\approx0.740$ for the squared length per step. A cycle of four, five or a hundred arrows allows exactly the same rate and no more.
- Closing the two arrows to a triangle raises the rate to $4/5$.

This note continues the study OAMD-2026-0001, *A growth bound for switched systems, attained by equiangular lines*. There the arrows form one cycle through all $n$ modes and the dimension is arbitrary. In the plane that study gives the exact value for at most three modes, among them $4/5$ for three. Here the dimension is two, and the arrows may form any pattern with at most one arrow out of each mode.

## The theorem

Let $n\ge2$. The modes are $0,1,\dots,n-1$. Let $D$ be a directed graph on the modes in which at most one arc leaves each mode. Loops $i\to i$ are allowed. An arc $i\to j$ means that the comparison from mode $i$ to mode $j$ is omitted. If $i\to j$ is not an arc of $D$, we say that $i$ **is compared with** $j$. Since $n\ge2$, every mode is compared with at least one mode.

An admissible family for $D$ consists of real $2\times2$ matrices $F_i$ (the maps) and real symmetric $2\times2$ matrices $P_i$ (the energies) such that for every $x$ in $\mathbf R^2$
$$
\begin{aligned}
|x|^2\le x^TP_ix&\le2|x|^2&&\text{for every }i,\\
2\,(F_ix)^TP_j(F_ix)&\le x^TP_ix&&\text{whenever }i\text{ is compared with }j.
\end{aligned}
$$

A trajectory starts at a unit vector $x_0$ and follows $x_{t+1}=F_{a_t}x_t$ for some sequence of modes $a_0,a_1,\dots$, chosen freely. The family supports a number $r\ge0$ if for every $k\ge0$ some trajectory has $|x_k|^2\ge r^k$. The trajectory may depend on $k$.

**Theorem 1.** Among all numbers supported by admissible families for $D$ there is a largest one, $S(D)$. It is given by the first row that applies.

| $D$ contains | $S(D)$ | decimal |
|---|---|---|
| a loop $i\to i$ or two opposite arcs $i\to j\to i$ | $1$ | $1$ |
| a directed triangle $i\to j\to k\to i$ | $4/5$ | $0.8$ |
| two successive arcs $i\to j\to k$ | $(81/200)^{1/3}$ | $0.7399$ |
| an arc | $1/\sqrt2$ | $0.7071$ |
| no arc | $1/2$ | $0.5$ |

Moreover, for every admissible family, every trajectory and every $k\ge0$,
$$
|x_k|^2\le S(D)^{\,k-4}.
$$

In the second and third rows the modes $i,j,k$ are distinct, because the first row does not apply.

**Corollary 2 (one cycle).** Let $D$ consist of the arcs $0\to1\to\dots\to n-1\to0$. Then $S(D)=1$ for $n=2$, $S(D)=4/5$ for $n=3$, and $S(D)=(81/200)^{1/3}$ for every $n\ge4$.

*The link to the joint spectral radius.* For one family let $N_k$ be the largest value of $|x_k|^2$ over all trajectories. A number $r$ is supported exactly when $r^k\le N_k$ for all $k$. Since $N_{k+l}\le N_kN_l$, the largest supported number is $\inf_{k\ge1}N_k^{1/k}=\lim N_k^{1/k}$. This is the square of the joint spectral radius of the maps $F_i$. So $S(D)$ is the square of the largest joint spectral radius that an admissible family for $D$ can have.

## A worked example: three modes, two omitted comparisons

Take $n=3$ and let $D$ have the arcs $0\to1$ and $1\to2$. Mode $2$ is compared with all three modes. Put
$$
v_0=(1,0),\qquad v_1=\tfrac1{\sqrt3}(1,\sqrt2),\qquad v_2=\tfrac1{\sqrt3}(1,-\sqrt2).
$$
These are unit vectors with $(v_0\cdot v_1)^2=(v_0\cdot v_2)^2=\frac13$ and $(v_1\cdot v_2)^2=\frac19$. Let
$$
P_0=I+\tfrac13v_0v_0^T,\qquad P_1=I+v_1v_1^T,\qquad P_2=I+v_2v_2^T,
$$
$$
F_0=\sqrt{\tfrac35}\;v_1v_0^T,\qquad F_1=\sqrt{\tfrac9{10}}\;v_2v_1^T,\qquad F_2=\sqrt{\tfrac34}\;v_0v_2^T .
$$
Start at $v_1$ and repeat the modes $1,2,0$. The state moves from $v_1$ to a multiple of $v_2$, then of $v_0$, then of $v_1$. The squared length is multiplied by $\frac9{10}$, $\frac34$ and $\frac35$, so one round multiplies it by $\frac{81}{200}$.

Here is one round in terms of energies. Each row describes one step that starts at a unit vector.

| step | energy before | new state | its energy in modes $0$, $1$, $2$ |
|---|---|---|---|
| mode $1$ at $v_1$ | $2$ | $\sqrt{9/10}\;v_2$ | $1$, $1$, $9/5$ |
| mode $2$ at $v_2$ | $2$ | $\sqrt{3/4}\;v_0$ | $1$, $1$, $1$ |
| mode $0$ at $v_0$ | $4/3$ | $\sqrt{3/5}\;v_1$ | $2/3$, $6/5$, $2/3$ |

Every required comparison holds with equality: the new energy is exactly half of the old one. The two omitted comparisons are the entries $9/5$ in the first row and $6/5$ in the third. There the energy keeps nine tenths of its value. On the way back from mode $2$ to mode $0$ it is halved. The result is $\frac9{10}\cdot\frac12\cdot\frac9{10}=\frac{81}{200}$ per round, or $0.7399$ per step.

Using only the arc $0\to1$ and returning at once gives at best the factor $\frac12$ for two steps, which is $0.7071$ per step. So it pays to use both arcs before returning. The proof shows that nothing does better, for any maps, any energies in the allowed range, and any number of further modes, as long as $D$ has no loop, no opposite arcs and no triangle.

## The proof

Write $B_i=P_i-I$ and $B_i(v)=v^TB_iv$. The condition on the energies says $0\le B_i(v)\le|v|^2$. So $B_i$ and $I-B_i$ are positive semidefinite. For both we use the Cauchy–Schwarz inequality, for example $(v^TB_iw)^2\le B_i(v)B_i(w)$. It implies the triangle inequality for $\sqrt{B_i(v)}$.

### Step 1. The energy never increases

Fix an admissible family and a trajectory, and put $f_t=\frac12x_t^TP_{a_t}x_t$. Mode $a_t$ is compared with some mode $\ell$. Hence $2|x_{t+1}|^2\le2x_{t+1}^TP_\ell x_{t+1}\le2f_t$. Also $f_{t+1}\le|x_{t+1}|^2$, because $P_{a_{t+1}}\le2I$. So
$$
f_{t+1}\le|x_{t+1}|^2\le f_t .
$$
In particular $|x_{t+1}|^2\le f_t\le|x_t|^2$. The squared length never increases, so no supported number exceeds $1$, and $|x_k|^2\le1$ for all $k$.

### Step 2. Edges and walks

Suppose $f_{t+1}>0$. Let $i=a_t$, $j=a_{t+1}$, $z=f_{t+1}/f_t$ and $v=x_{t+1}/|x_{t+1}|$. If $i$ is compared with $\ell$, then $|x_{t+1}|^2(1+B_\ell(v))\le f_t$, while $2f_{t+1}=|x_{t+1}|^2(1+B_j(v))$. Therefore
$$
2z\,(1+B_\ell(v))\le1+B_j(v)\qquad\text{for every }\ell\text{ with which }i\text{ is compared.}\qquad(1)
$$
We now forget the trajectory and keep only (1). For fixed energies, an **edge** from $i$ to $j$ is a number $z\ge0$, its **weight**, together with a unit vector $v$ such that (1) holds. A **walk** is a sequence of edges, each of which starts at the mode where the previous one ends. Its **product** is the product of the weights. The vectors of different edges need not be related.

Call an edge **good** if $z>\frac12$ and **bad** otherwise. Three facts follow from (1).

- Every weight is at most $1$, because $i$ is compared with some $\ell$ and $2z\le2z(1+B_\ell(v))\le1+B_j(v)\le2$.
- If $i$ is compared with $j$, then $\ell=j$ in (1) gives $z\le\frac12$. So a good edge from $i$ to $j$ follows an arc $i\to j$ of $D$. As only one arc leaves $i$, mode $i$ is compared with every mode except $j$.
- If a walk visits a mode twice, the closed part between the two visits can be removed. What is left is a walk, because (1) concerns one edge at a time.

*Remark.* For given energies nothing is lost here. Let $T_{ij}$ be the largest weight of an edge from $i$ to $j$. The best rate that maps can reach with these energies is the largest geometric mean of the $T_{ij}$ along a cycle without repeated modes. It is not larger, because every walk splits into such cycles and at most $n-1$ further edges. It is reached as follows. Take the edges of a best cycle, let $v_i$ be the vector of the edge that arrives at $i$, and for the edge from $i$ to $j$ put $F_ix=\sqrt{g_i}\,v_j\,(v_i^TP_ix)/(v_i^TP_iv_i)$, where $g_i$ is the largest number with $2g_i\,v_j^TP_\ell v_j\le v_i^TP_iv_i$ for all $\ell$ with which $i$ is compared. All other maps are zero. Our numeric check uses this formula. The proof does not.

### Step 3. The loss at one good edge

Consider a good edge to $j$ with weight $z$ and vector $v$. Put $b=B_j(v)$ and $q=\frac{1+b}{2z}-1$. By (1), $B_\ell(v)\le q$ for every $\ell\ne j$. Such an $\ell$ exists, so $q\ge0$. Since $z>\frac12$, we have $q<b$. Moreover
$$
z=\frac{1+b}{2(1+q)}\le\frac b{b+q}\le1,\qquad(2)
$$
because the first inequality is equivalent to $(1-b)(b-q)\ge0$. So $b$ is what the vector shows to its own mode, and $q$ limits what it shows to any other mode.

### Step 4. Three good edges to different modes

**Lemma 3.** The product of the weights of three good edges that end at three different modes is at most $(4/5)^3$.

*Proof.* Name the three modes $1,2,3$, and let $z_j,v_j,b_j,q_j$ belong to the edge that ends at $j$. Define a linear map $H$ from $\mathbf R^2$ to $\mathbf R^3$ by $H(v)_i=v^TB_iv_i/\sqrt{b_i}$. Then $H(v_j)_j^2=b_j$, and for $i\ne j$ the Cauchy–Schwarz inequality gives $H(v_j)_i^2\le B_i(v_j)\le q_j$.

Let $\Pi$ be the orthogonal projection of $\mathbf R^3$ onto the image of $H$, and let $p_1,p_2,p_3$ be its diagonal entries. Their sum is the dimension of the image, so it is at most $2$. For $w$ in the image, $w_j$ is the inner product of $w$ with $\Pi e_j$, and $|\Pi e_j|^2=p_j$. Hence $w_j^2\le p_j|w|^2$. For $w=H(v_j)$ this gives $b_j\le p_j(b_j+2q_j)$. So $p_j>0$ and $q_j/b_j\ge(1-p_j)/(2p_j)$. By (2),
$$
z_j\le\frac1{1+q_j/b_j}\le\frac{2p_j}{1+p_j}.
$$
The function $p\mapsto2p/(1+p)=2-2/(1+p)$ is increasing and concave for $p\ge0$. As $p_1+p_2+p_3\le2$, the mean of the three weights is at most its value at $p=\frac23$, which is $\frac45$. The inequality between arithmetic and geometric mean finishes the proof. $\square$

### Step 5. Four good edges to different modes

**Lemma 4.** The product of the weights of four good edges that end at four different modes is at most $1/4$.

*Proof.* Name the modes $1,2,3,4$ and use the same notation. Consider the $4\times4$ matrix with entries $M_{ij}=B_i(v_j)/b_j$. Its $j$-th column is the image of the symmetric matrix $v_jv_j^T/b_j$ under a linear map that does not depend on $j$. Symmetric $2\times2$ matrices form a space of dimension three. So the four columns are linearly dependent, and there is a vector $c\ne0$ with $Mc=0$. The entries of $M$ satisfy
$$
M_{jj}=1,\qquad0\le M_{ij}\le u_j\quad(i\ne j),\qquad u_j=q_j/b_j .
$$
Let $J_+$ be the set of $j$ with $c_j>0$ and $J_-$ the set of $j$ with $c_j<0$. Replacing $c$ by $-c$ if necessary, we may assume that $J_+$ is not empty. Put $U_\pm=\sum_{J_\pm}u_j$ and $Z_\pm=\sum_{J_\pm}u_j|c_j|$. For $i$ in $J_+$ the $i$-th row of $Mc=0$ gives
$$
0<c_i=-\sum_{j\ne i}M_{ij}c_j\le\sum_{j\in J_-}M_{ij}|c_j|\le Z_- .
$$
So $Z_->0$, and $J_-$ is not empty. In the same way $|c_i|\le Z_+$ for $i$ in $J_-$. Multiplying by $u_i$ and adding gives $Z_+\le U_+Z_-$ and $Z_-\le U_-Z_+$. Hence $U_+U_-\ge1$, and
$$
\prod_{j=1}^4(1+u_j)\ge(1+U_+)(1+U_-)=1+U_++U_-+U_+U_-\ge1+2\sqrt{U_+U_-}+U_+U_-\ge4 .
$$
By (2) the product of the weights is at most $\prod_j1/(1+u_j)\le\frac14$. $\square$

### Step 6. Two good edges and the way back

**Lemma 5.** Let $0,1,2$ be three different modes. Suppose a walk consists of a good edge from $0$ to $1$, a good edge from $1$ to $2$, and an edge from $2$ to $0$, and that mode $2$ is compared with all of $0,1,2$. Then its product is at most $81/200$.

*Proof.* Let $v_1,v_2,y$ be the vectors of the three edges, in this order, and $z_1,z_2,z_3$ their weights. All square roots below are nonnegative.

*(a) Notation.* For $i=1,2$ put $b_i=B_i(v_i)$, let $e_i\ge0$ be defined by $e_i^2=\max B_\ell(v_i)$, where $\ell$ runs over the two modes in $\{0,1,2\}$ other than $i$, and put
$$
G_i=\frac{1+b_i}{2(1+e_i^2)} .
$$
By (1), $z_i\le G_i$. Let $m,m_0\ge0$ with $m^2=\max(B_1(y),B_2(y))$ and $m_0^2=B_0(y)$. Since mode $2$ is compared with $0$, $1$ and $2$, (1) gives $z_3\le L$ with
$$
L=\frac{1+m_0^2}{2\,(1+\max(m_0^2,m^2))}\le\frac12 .
$$
Put $G=G_1G_2$. We show $2GL\le\frac{81}{100}$. This is clear if $G\le\frac{81}{100}$, so assume $G>\frac{81}{100}$ from now on.

*(b) First consequences.* Both $G_i\le\frac12(1+b_i)\le1$, so both $G_i>\frac{81}{100}$. This gives $b_i>\frac{31}{50}$ and $1+e_i^2<\frac{100}{81}$, that is, $e_i^2<\frac{19}{81}$. In particular $B_1(v_2)\le e_2^2<b_1=B_1(v_1)$, so $v_2\ne\pm v_1$, and $v_1,v_2$ form a basis of the plane.

Put $e=\frac12(e_1+e_2)$, $\delta=\frac12|e_1-e_2|$, $A=\sqrt{b_1b_2}$ and $\tau=\sqrt{1-A^2}$. Then
$$
(1+e_1^2)(1+e_2^2)=(1+e^2)^2+2(1-e^2)\delta^2+\delta^4\ge(1+e^2)^2 .
$$
Also $(1+b_1)(1+b_2)\le2(1+b_1b_2)$, because $(1-b_1)(1-b_2)\ge0$. Hence
$$
\frac{81}{100}<G\le\frac{2(1+A^2)}{4(1+e^2)^2}=\frac{1-\tau^2/2}{(1+e^2)^2}.\qquad(3)
$$
So $e<\frac13$ and $\tau^2<\frac{19}{50}$, which gives $\tau<\frac58$ and $A>\frac34$. From $1-A=\tau^2/(1+A)$ we get $1-A\le\frac47\tau^2$. Put
$$
K=1-e^2-\tfrac47\tau^2,\qquad\Delta=A-e_1e_2 .
$$
Then $K>0$. Since $e_1e_2=e^2-\delta^2\le e^2$, we have $\Delta\ge K$.

*(c) The angle between $v_1$ and $v_2$.* Let $\rho=|v_1\cdot v_2|$. Split the inner product as $v_1^TB_1v_2+v_1^T(I-B_1)v_2$ and use the Cauchy–Schwarz inequality twice:
$$
\rho\le\sqrt{b_1B_1(v_2)}+\sqrt{(1-b_1)(1-B_1(v_2))}\le e_2+\sqrt{1-b_1}\le e_2+\tau .
$$
The last step uses $b_1b_2\le b_1$. With $B_2$ in place of $B_1$ we get $\rho\le e_1+\tau$. Together, $\rho\le e-\delta+\tau$.

*(d) The vector $y$ in the basis $v_1,v_2$.* Write $y=c_1v_1+c_2v_2$. The triangle inequality for $\sqrt{B_1}$ and for $\sqrt{B_2}$ gives
$$
\sqrt{b_1}\,|c_1|\le m+e_2|c_2|,\qquad\sqrt{b_2}\,|c_2|\le m+e_1|c_1| .
$$
Multiply the first inequality by $\sqrt{b_2}\le1$ and insert the second. This gives $A|c_1|\le m+e_2(m+e_1|c_1|)$, so $\Delta|c_1|\le m(1+e_2)$. In the same way $\Delta|c_2|\le m(1+e_1)$. Since $y$ is a unit vector,
$$
\begin{aligned}
\Delta^2&\le\Delta^2\left(c_1^2+c_2^2+2\rho|c_1c_2|\right)\\
&\le m^2\left((1+e_2)^2+(1+e_1)^2+2\rho(1+e_1)(1+e_2)\right)\\
&=2m^2\left((1+\rho)(1+e)^2+(1-\rho)\delta^2\right).
\end{aligned}
$$
Here $\rho\le1$ and $\delta\le e<1$, so $(1-\rho)\delta^2\le\delta\le\delta(1+e)^2$. With (c) this gives
$$
\Delta^2\le M\,m^2(1+e)^2,\qquad M=2(1+e+\tau).\qquad(4)
$$
The triangle inequality for $\sqrt{B_0}$ gives $m_0\le e_1|c_1|+e_2|c_2|$. Therefore
$$
\Delta m_0\le m\left(e_1(1+e_2)+e_2(1+e_1)\right)=m(2e+2e_1e_2)\le2m\,e(1+e).\qquad(5)
$$

*(e) The way back.* Put $h=K/(1+e)$. As $\Delta\ge K>0$, (4) and (5) give $m^2\ge h^2/M$ and $m_0\le2em/h$. We claim
$$
2L\le\frac{M+4e^2}{M+h^2}.\qquad(6)
$$
If $h\le2e$, the right side is at least $1$, and $2L\le1$. If $h>2e$, put $\kappa=4e^2/h^2<1$. Then $2L\le(1+m_0^2)/(1+m^2)\le(1+\kappa m^2)/(1+m^2)$. The function $(1+\kappa s)/(1+s)$ decreases in $s\ge0$, so its value at $s=m^2$ is at most its value at $s=h^2/M$. That value is the right side of (6).

By (3) and (6), $2GL\le\frac{81}{100}$ follows from
$$
100\left(1-\tfrac12\tau^2\right)(M+4e^2)(1+e)^2\le81(1+e^2)^2\left(M(1+e)^2+K^2\right).\qquad(7)
$$
Step 7 proves (7) for $0\le e\le\frac13$ and $0\le\tau\le\frac58$. $\square$

### Step 7. The polynomial inequality

Insert $M=2(1+e+\tau)$ and $K=1-e^2-\frac47\tau^2$ in (7). The right side minus the left side is a polynomial in $e$ and $\tau$. Sorted by powers of $\tau$ it equals
$$
(1+e)^2(1-3e)\left(g(e)-l(e)\,\tau\right)+C(e)\,\tau^2+100(1+e)^2\tau^3+\tfrac{1296}{49}(1+e^2)^2\tau^4,
$$
$$
\begin{aligned}
g(e)&=43-71e-46e^2-138e^3-9e^4-27e^5,\\
l(e)&=2(1+3e)(19+9e^2),\\
C(e)&=100(1+e+2e^2)(1+e)^2-\tfrac{648}7(1+e^2)^2(1-e^2).
\end{aligned}
$$
To check the first two terms, note that $2(1+e)+(1-e)^2=3+e^2$. So the term without $\tau$ is $(1+e)^2$ times $81(1+e^2)^2(3+e^2)-200(1+e+2e^2)$, and this is $(1-3e)g(e)$. The coefficient of $\tau$ is $2(1+e)^2$ times $81(1+e^2)^2-100=(9e^2-1)(19+9e^2)$.

Expanding shows
$$
C(e)-(7+192e)(1+e)^2=\tfrac37+94e+\tfrac{115}7e^2+308e^3+\tfrac{2048}7e^4+\tfrac{648}7e^6\ge0 .
$$
The terms with $\tau^3$ and $\tau^4$ are nonnegative. After dividing by $(1+e)^2$ it is enough to show that
$$
\Phi=(1-3e)\left(g(e)-l(e)\,\tau\right)+(7+192e)\,\tau^2\ge0 .
$$

*Case $e\le\frac1{10}$.* The function $g$ decreases, so $g(e)\ge g(\frac1{10})>35$. The function $l$ increases, so $l(e)\,\tau\le2\cdot1.3\cdot19.09\cdot\frac58<32$. Hence $\Phi\ge0$.

*Case $e\ge\frac1{10}$.* We have
$$
g(e)-\left(43-\tfrac{307}3e\right)=e(1-3e)\left(\tfrac{94}3+48e+6e^2+9e^3\right)\ge0 .
$$
So $4g(e)(7+192e)\ge4\left(43-\frac{307}3e\right)(7+192e)$. The right side is concave in $e$. Its values at $e=\frac1{10}$ and $e=\frac13$ are larger than $3400$ and $2524$, so it is larger than $2524$ in between.

On the other hand $l(e)\le40(1+3e)$, and $(1-3e)(1+3e)^2\le\frac{32}{27}$ by the inequality between arithmetic and geometric mean for the numbers $2-6e$, $1+3e$ and $1+3e$. So $(1-3e)\,l(e)^2\le1600\cdot\frac{32}{27}<1897$. Therefore
$$
(1-3e)^2\,l(e)^2\le4\,(1-3e)\,g(e)\,(7+192e),
$$
and the quadratic polynomial $\Phi$ in $\tau$ has no sign change. Its leading coefficient is positive, so $\Phi\ge0$. $\square$

In (7) equality holds at $e=\frac13$, $\tau=0$. This is the worked example, where $b_1=b_2=1$ and $e_1=e_2=\frac13$.

### Step 8. Every walk

Let $R$ be the value in the table of Theorem 1. We show that in the last four rows every walk with $K$ edges has product at most $R^{K-3}$. In these rows $D$ has no loops and no opposite arcs.

**No arcs.** Every edge is bad, so the product is at most $2^{-K}$.

**An arc, but no two successive arcs.** Two good edges in a row would follow two successive arcs. So among any two consecutive edges one is bad, and their product is at most $\frac12=R^2$. Cut the walk into pairs. At most one edge is left over, and its weight is at most $1$.

**A triangle.** Consider three consecutive edges. If one is bad, their product is at most $\frac12<(4/5)^3$. If all are good, they follow arcs $i\to j\to k\to l$. Here $j\ne k$ and $k\ne l$, since there are no loops, and $j\ne l$, since there are no opposite arcs. By Lemma 3 their product is at most $(4/5)^3$. Cut the walk into blocks of three. At most two edges are left over.

**Two successive arcs, but no triangle.** Let $w=(81/200)^{1/3}$. Then $w>0.73$, so $w^2>0.53$ and $w^4>0.28$. We show that a walk with at least four edges can be shortened by some number $s\in\{1,2,3,4\}$ of edges whose product is at most $w^s$. Look at the first four edges.

- *They end at four different modes.* Remove all four. If all are good, their product is at most $\frac14$ by Lemma 4. Otherwise at least one is bad. If the other three are good, their product is at most $(4/5)^3$ by Lemma 3, which does not require consecutive edges. If not, a second edge is bad. In all cases the product is at most $\frac12\left(\frac45\right)^3=\frac{32}{125}<w^4$.
- *Two of them end at the same mode.* Remove the closed walk between these two visits. It has $s\le3$ edges.
  - For $s=1$ it is an edge from a mode to itself. It is bad, since there are no loops. So the product is at most $\frac12<w$.
  - For $s=2$ the two edges cannot both be good, since there are neither loops nor opposite arcs. So the product is at most $\frac12<w^2$.
  - For $s=3$ the three edges cannot all be good, since $D$ has no triangle, no opposite arcs and no loops. If two or more are bad, the product is at most $\frac14<w^3$. If exactly one is bad, start the closed walk after the bad edge. It then has good edges $i\to j$ and $j\to k$ and a bad edge from $k$ to $i$. The modes $i,j,k$ are different, since there are no loops and no opposite arcs. Mode $k$ is compared with $i$, $j$ and $k$, because an arc from $k$ to one of them would close a triangle, a pair of opposite arcs or a loop. By Lemma 5 the product is at most $\frac{81}{200}=w^3$.

Repeat this until at most three edges are left. Their product is at most $1$. So the product of the whole walk is at most $w^{K-3}$.

### Step 9. Every trajectory

In the first row of the table the bound $|x_k|^2\le1$ was shown in Step 1. In the other rows let $k\ge1$ and consider a trajectory. If $f_{k-1}=0$, then $x_k=0$ by Step 1. Otherwise $f_0,\dots,f_{k-1}$ are positive, and by Step 2 the ratios $f_{t+1}/f_t$ for $0\le t<k-1$ are the weights of a walk with $k-1$ edges. Since $f_0\le1$, Step 8 gives
$$
|x_k|^2\le f_{k-1}\le R^{(k-1)-3}=R^{\,k-4}.
$$
For $k=0$ this is clear. This proves the last statement of Theorem 1 with $R$ in place of $S(D)$. If $r$ is supported, then $r^k\le R^{k-4}$ for every $k$. Taking $k$-th roots and letting $k$ grow gives $r\le R$.

### Step 10. Families that attain the values

Choose a cycle of different modes, a unit vector $v_i$, a number $0\le c_i\le1$ and a number $g_i\ge0$ for each mode $i$ on it. For $i$ on the cycle, with next mode $j$, put
$$
P_i=I+c_iv_iv_i^T,\qquad F_i=\sqrt{g_i}\;v_jv_i^T .
$$
For all other modes put $P_i=I$, $F_i=0$ and $c_i=0$. Then $x^TP_ix=|x|^2+c_i(v_i\cdot x)^2\ge(1+c_i)(v_i\cdot x)^2$. So the comparison of $i$ with $\ell$ holds if
$$
2g_i\left(1+c_\ell(v_\ell\cdot v_j)^2\right)\le1+c_i .\qquad(8)
$$
Starting at $v_i$ and following the cycle, the squared length is multiplied by $g_i$, then by the next number, and so on. The following choices satisfy (8) whenever $i$ is compared with $\ell$. Further arcs of $D$ only remove conditions.

| pattern | cycle, starting mode first | vectors | $c_i$ | $g_i$ in this order |
|---|---|---|---|---|
| loop $i\to i$ | $i$ | any | $1$ | $1$ |
| $i\to j\to i$ | $i,j$ | orthogonal | $1,1$ | $1,1$ |
| $i\to j\to k\to i$ | $i,j,k$ | at angles of $120^\circ$ | $1,1,1$ | $\frac45,\frac45,\frac45$ |
| $i\to j\to k$ | $j,k,i$ | $v_1,v_2,v_0$ of the example | $1,1,\frac13$ | $\frac9{10},\frac34,\frac35$ |
| $i\to j$ | $i,j$ | orthogonal | $1,1$ | $1,\frac12$ |
| no arc | any $i$ | any | $1$ | $\frac12$ |

*Check of (8).* In the first two rows and for $i\to j$ in the fifth row, every mode with which $i$ is compared has $c_\ell(v_\ell\cdot v_j)^2=0$, and (8) reads $2\le2$. In the first row $j=i$. For the triangle the squared inner products are $\frac14$, and (8) is at worst $2\cdot\frac45\cdot\frac54=2$. In the fourth row the vectors $v_1,v_2,v_0$ belong to the modes $j,k,i$. The three steps give at worst $2\cdot\frac9{10}\cdot\frac{10}9=2$, then $2\cdot\frac34\cdot\frac43=2$, then $2\cdot\frac35\cdot\frac{10}9=\frac43$, and the right sides are $2$, $2$ and $1+\frac13$. The return in the fifth row and the last row give at worst $2\cdot\frac12\cdot2=2$.

In each row the numbers $g_i$ multiply to $R^s$ over one round of $s$ steps, and the partial products are at least the corresponding powers of $R$. For the fourth row this says $\frac9{10}\ge w$, $\frac9{10}\cdot\frac34=\frac{27}{40}\ge w^2$ and $\frac{27}{40}\cdot\frac35=w^3$, which holds because $w<\frac34$. So $|x_k|^2\ge R^k$ for every $k$, along one trajectory that does not depend on $k$. Hence $R$ is supported, and with Step 9 it is the largest supported number. This proves Theorem 1.

Corollary 2 follows at once. For $n=2$ the cycle consists of two opposite arcs, for $n=3$ it is a triangle, and for $n\ge4$ it has two successive arcs but no loop, no opposite arcs and no triangle. $\square$

## What Lean checks

Lean checks these statements for the definitions above.

- Theorem 1 for every $n\ge2$ and every $D$ with at most one arc out of each mode: the value in the table is supported by an admissible family and is the largest supported number. The third and fourth values enter as the nonnegative numbers with cube $81/200$ and square $1/2$.
- The bound $|x_{k+1}|^2\,S(D)^3\le S(D)^k$ for every admissible family, every trajectory and every $k\ge0$.
- Corollary 2.
- Lemmas 3, 4 and 5 in the form in which Step 8 uses them, that is, for graphs $D$ without loops and opposite arcs, and in Lemma 5 also without triangles.
- Inequality (7) and the families of Step 10.

The Lean proof follows the steps above with three differences. It treats the second and third rows of the table by the same shortening of walks. It builds the numbers $p_j$ of Lemma 3 by adding one direction at a time instead of using a projection. In the proof of Lemma 5 it uses another proof of (7), a longer certificate valid for all $\tau\ge0$. The argument of Step 7 is checked as a separate theorem.

The following are written arguments only: the link to the joint spectral radius, the remark at the end of Step 2, the energies listed in the worked example, the case of equality in (7), the remarks under Limits, and everything in the section on prior work. A separate [numeric check](../tests/check.py) confirms the families of Step 10 and searches over energies for larger rates with the formula of the remark. It found none. Such a search is not a proof.

## Prior work and credit

**Why this is a note.** The question is our own, and we know of no paper that asks it. The five numbers belong to one normalization, the factor $2$ and energies between $|x|^2$ and $2|x|^2$. The proof combines standard tools with one longer estimate, Lemma 5.

**Comparing energies between modes.** Ahmadi, Jungers, Parrilo and Roozbehani [1] describe such comparisons by a graph with one node per energy. If every sequence of modes can be read along the graph, the graph is called path-complete, and the comparisons bound the growth (Definition 2.2 and Theorem 2.4, pages 6 and 7). This contains the upper bound in the last row of our table. If $i\to j$ is omitted, the sequence $i,j$ cannot be read. Jungers, Ahmadi, Parrilo and Roozbehani [2, Theorem 3, page 9] prove that quadratic comparisons guarantee stability only if the graph is path-complete. For each graph that is not, they construct an unstable system from a sequence that cannot be read. Their theorem does not limit the energies and gives no rate. It puts all patterns with an arc on the same side. With bounded energies in the plane, these patterns split into four classes with different rates.

**One cycle of omitted comparisons.** The companion study OAMD-2026-0001 [3] treats the graph of Corollary 2 in all dimensions. Steps 1 and 3 and Lemma 3 are taken from its proof. Lemma 3 is a weighted form of the Welch bound, and the history of that inequality is given there. For $n=3$ our value $4/5$ and the example with angles of $120^\circ$ are already in that study.

**Maps of rank one.** The growth rate of a set of rank-one matrices is the best average gain over cycles, by Ahmadi and Parrilo [4, Theorem 2.2, pages 731 and 732]. They note on page 733 that Gurvits and Samorodnitsky [5] stated this earlier and independently. This gives the rates of the families in Step 10 at once.

**Singular matrices with a large diagonal.** Lemma 4 rests on a condition under which a nonnegative matrix cannot be singular. Conditions of this kind go back at least to Hadamard's criterion of diagonal dominance, which Ostrowski [6] refined by comparing pairs of rows [7, page 2]. Lavi proves sharp bounds for diagonal products of stochastic matrices of bounded rank, including the bound $\frac14$ for singular ones [7, Theorem 1.1 and Corollary 1.2], and a general rank bound in terms of column maxima and row sums [8, Corollary 3.2 and Theorem 3.3]. Conditions that use only the largest entry off the diagonal in each row or column are also known. Song [11, pages 40 and 41] states a family of conditions with a free exponent and credits it to Ostrowski (1951), with a reference to Fan (1958). We have not read those two papers. The limiting case of this family, applied to columns, concerns a matrix with ones on the diagonal whose other entries in column $j$ are at most $u_j$ in absolute value. It cannot be singular if $\sum_ju_j/(1+u_j)<1$. For four modes this gives only $\prod_j1/(1+u_j)\le(3/4)^4\approx0.316$, which is too weak for Step 8. Lemma 4 also uses that the entries are nonnegative, and this gives $\frac14$. We did not find that version stated, and it may well be known.

**Rates from cycles in a weighted graph.** Step 2 turns the question into one about the best geometric mean of weights along a cycle. Methods of this kind are well known from the study of dwell times, that is, of systems that must not switch too often. Kundu and Chatterjee [9] weight each admissible switch from $i$ to $j$ by the best constant $\mu_{ij}$ with $x^TP_jx\le\mu_{ij}\,x^TP_ix$, which is the largest eigenvalue of $P_jP_i^{-1}$ (Proposition 2.4, page 4). Their stability condition combines these constants with the frequency of each switch and the share of time spent in each system (Theorem 3.1, page 5). Karabacak [10] bounds dwell times by the maximum cycle ratio and the maximum cycle mean of the graph of switches, and in the plane by its cycles of length two. We know that paper only through its abstract. Both works start from given systems. Here the maps and the energies are free, and we ask how large the best cycle mean can become.

**What is routine.** The upper bounds $1$, $1/\sqrt2$ and $1/2$ need only the range of the energies. By Step 2 an edge has weight at most $1$, and at most $\frac12$ if its comparison is kept. In the fourth row of the table no two arcs follow each other, so at least one of any two successive edges has weight at most $\frac12$. If $D$ has no directed cycle and its longest chain has $m$ arcs, the same count gives $2^{-1/(m+1)}$, which is about $0.794$ for $m=2$. If $D$ has a directed cycle, it gives only $1$. Geometry is needed for $4/5$, for $(81/200)^{1/3}$, and for the fact that longer chains, and cycles of four or more arcs, allow no more than two successive arcs do.

**What the note adds.** The value $4/5$ for three modes is in [3]. We found no earlier proof of the classification, and we did not find the value $(81/200)^{1/3}$ in the literature. Lemma 5, which gives the exact cost of returning after two omitted comparisons and produces this value, may be new. Novelty is not established, and we do not claim a discovery.

## Limits

- The setting is our own. Multiplying both bounds on the energies by the same positive number changes nothing, and a factor $c>0$ in place of $2$ multiplies all five numbers by $2/c$. Another ratio between the two bounds changes at least some of the numbers, and we have not computed the new ones. We know of no application that asks for these five.
- The theorem is about the plane. In $\mathbf R^d$, orthonormal vectors along a directed cycle with at most $d$ arcs support the rate $1$, so the table changes with the dimension.
- Each mode may omit at most one comparison. The proof uses this in Step 2. Graphs with more arcs out of a mode are not covered.
- We do not describe all families that attain the values.
- The literature search was limited. The theorem may exist in another language, for example as a statement about products of matrices that map one ellipse into another.

## References

[1] A. A. Ahmadi, R. M. Jungers, P. A. Parrilo and M. Roozbehani, *Joint spectral radius and path-complete graph Lyapunov functions*, SIAM J. Control Optim. 52 (2014), no. 1, 687–717, [doi:10.1137/110855272](https://doi.org/10.1137/110855272). Page numbers refer to version 2 of [arXiv:1111.3427](https://arxiv.org/abs/1111.3427v2).

[2] R. M. Jungers, A. A. Ahmadi, P. A. Parrilo and M. Roozbehani, *A characterization of Lyapunov inequalities for stability of switched systems*, IEEE Trans. Automat. Control 62 (2017), no. 6, 3062–3067, [doi:10.1109/TAC.2017.2671345](https://doi.org/10.1109/TAC.2017.2671345). Page numbers refer to version 1 of [arXiv:1608.08311](https://arxiv.org/abs/1608.08311).

[3] OAMD, *A growth bound for switched systems, attained by equiangular lines*, study OAMD-2026-0001, December 2026. AI-generated, without human or peer review.

[4] A. A. Ahmadi and P. A. Parrilo, *Joint spectral radius of rank one matrices and the maximum cycle mean problem*, Proc. 51st IEEE Conference on Decision and Control (2012), 731–733, [doi:10.1109/CDC.2012.6425992](https://doi.org/10.1109/CDC.2012.6425992). We used the [PDF on the web page of one author](https://www.mit.edu/~parrilo/pubs/files/AhmadiParrilo-Joint%20spectral%20radius%20of%20rank%20one%20matrices%20and%20the%20maximum%20cycle%20mean%20problem.pdf).

[5] L. Gurvits and A. Samorodnitsky, *A note on common quadratic Lyapunov functions for linear inclusions: exact results and open problems*, Proc. 44th IEEE Conference on Decision and Control (2005), 2350–2355, [doi:10.1109/CDC.2005.1582513](https://doi.org/10.1109/CDC.2005.1582513). We have not read this paper and know it through [4].

[6] A. Ostrowski, *Über die Determinanten mit überwiegender Hauptdiagonale*, Comment. Math. Helv. 10 (1937), 69–96, [doi:10.1007/BF01214284](https://doi.org/10.1007/BF01214284). We have not read this paper and know its criterion through [7, Section 6.1] and [8, Section 3.3].

[7] Y. Lavi, *The maximum diagonal product of a stochastic matrix of bounded rank*, version 1, November 2026. [arXiv:2611.01763](https://arxiv.org/abs/2611.01763v1).

[8] Y. Lavi, *Vector packing and sharp bounds for matrices of bounded rank*, version 1, December 2026. [arXiv:2612.02539](https://arxiv.org/abs/2612.02539v1).

[9] A. Kundu and D. Chatterjee, *Stabilizing switching signals for switched systems*, IEEE Trans. Automat. Control 60 (2015), no. 3, 882–888, [doi:10.1109/TAC.2014.2335291](https://doi.org/10.1109/TAC.2014.2335291). Page numbers refer to version 2 of [arXiv:1303.1292](https://arxiv.org/abs/1303.1292v2), which has the title *Stabilizing switching signals for switched linear systems*.

[10] Ö. Karabacak, *Dwell time and average dwell time methods based on the cycle ratio of the switching graph*, Systems Control Lett. 62 (2013), no. 11, 1032–1037, [doi:10.1016/j.sysconle.2013.08.002](https://doi.org/10.1016/j.sysconle.2013.08.002). We have read only the abstract.

[11] Y. Song, *Some new results on generalized diagonally dominant matrices and matrix eigenvalue inclusion regions*, version 1, April 2021. [arXiv:2104.13204](https://arxiv.org/abs/2104.13204v1).
