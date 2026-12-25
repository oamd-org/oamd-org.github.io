# When is the Maclaurin inequality on the faces of a simplex an equality?

AI-generated research · No human or peer review · Novelty not established

**Summary.** Put a nonnegative number on every face of one fixed dimension of a simplex. In
December 2026 J. Snellman proved a sharp upper bound for a sum of products of these numbers.
Equal numbers reach the bound. The paper shows that no other numbers do when the faces are single corners,
and leaves the other cases open. We show that no other numbers do in any dimension, and we add a term to the bound that measures part of the loss. Both statements are
checked in Lean. Two consequences have written proofs only. They describe all extremal weights in a
1982 theorem of Sós and Straus, and all extremal families in a bound for coloured set
systems. The proof of the main result is short and follows the induction of Snellman's paper.

## 1. The question

**A small case.** A tetrahedron has four corners, six edges and four triangles. Write a number
$\ge0$ on each edge, so that the squares of the six numbers add up to $6$. For each triangle
multiply the three numbers on its edges, and add the four products. How large can the total be?
Six ones give $4$, and no choice gives more. Can a different choice also give $4$?

**The general case.** Let $r\ge k\ge2$ be integers and $[r]=\{1,\dots,r\}$. In this text a **face** is
a subset of $[r]$ with $k-1$ elements. These are the faces of dimension $k-2$ of a simplex with
$r$ corners. A **weight** $u$ gives every face $B$ a number $u(B)\ge0$. Put
$$
K(u)=\sum_{\substack{A\subset[r]\\ |A|=k}}\ \prod_{\substack{B\subset A\\ |B|=k-1}}u(B),
\qquad
S(u)=\sum_{\substack{B\subset[r]\\ |B|=k-1}}u(B)^{k-1}.
$$
The tetrahedron is the case $r=4$, $k=3$. Snellman's Theorem 1 ([1], p. 2) says that
$$
\Bigl(\frac{K(u)}{\binom rk}\Bigr)^{1/k}\le\Bigl(\frac{S(u)}{\binom r{k-1}}\Bigr)^{1/(k-1)},
\qquad(1)
$$
"with equality when $u$ is constant". If the weights are products, $u(B)=\prod_{i\in B}x_i$ with $x_i\ge0$, this is
Maclaurin's classical inequality between two consecutive elementary symmetric functions of the numbers $x_i^{k-1}$. In general
they are not products.

On the equality cases in general the paper says this (Remark 7, p. 8, at the end of Section 2.3):

> Every inequality in the proof is an equality when u is constant, as it must be. We have not
> determined the equality cases in general.

The paper states this as a remark, not as a problem, a question or a conjecture.
For $k=2$ the paper does settle the point. Its Example 2 says that equality holds exactly for constant $u$. We determine the
equality cases for all $k$, and this adds something only for $k\ge3$.

**Why it matters.** The theorem of Motzkin and Straus [2] links the largest clique of a graph to the
maximum of a quadratic form, and it gives a short proof of Turán's theorem. In 1982 Sós and Straus [3]
extended it from weights on vertices to weights on cliques. Their proof moves all the weight onto one
clique and then says that it is "now easy to see" that equal weights are best there (p. 249).
Snellman's paper points out that this step is the main difficulty, and (1) supplies it. The equality
cases of (1) are what one needs to describe all best weights in the theorem of Sós and Straus.

## 2. The results

Throughout, $r\ge k\ge2$ and $u\ge0$.

**Theorem A (equality cases).** *Equality holds in (1) if and only if $u(B)$ is the same number for
all faces $B$.*

The case $k=2$ is Example 2 of [1]. Only the case $k\ge3$ is added here.

**Theorem A′ (loss term).** *Let $S=S(u)>0$, and for $i\in[r]$ let $d_i$ be the sum of $u(B)^{k-1}$ over
the faces $B$ that contain $i$. Then*
$$
\frac{K(u)}{\binom rk}\le\Bigl(\frac{S}{\binom r{k-1}}\Bigr)^{k/(k-1)}(1-\lambda),
\qquad
\lambda=\frac{r}{(k-1)^2(r-k+1)S^2}\sum_{i=1}^r\Bigl(d_i-\frac{(k-1)S}r\Bigr)^2.
\qquad(2)
$$

Every face has $k-1$ elements, so $(k-1)S/r$ is the average of the numbers $d_i$. Since $\lambda\ge0$,
(2) contains (1). For $k=2$ the two sides of (2) are equal for every $u$, so (2) is then only an identity.

Theorems B and C are consequences of Theorem A. They are stated in Sections 5 and 6.

| Result | Content | Status |
|---|---|---|
| Theorem A | equality cases of (1), added for $k\ge3$ | written proof, checked in Lean |
| Theorem A′ | loss term | written proof, checked in Lean |
| Theorem B | all extremal weights of Sós and Straus | **written proof only** |
| Theorem C | all extremal coloured families | **written proof only** |

## 3. A worked example

Take the tetrahedron, $r=4$ and $k=3$. Then (1) says $K\le4\,(S/6)^{3/2}$, and
$\lambda=\frac1{2S^2}\sum_i(d_i-S/2)^2$, where $d_i$ is the sum of the squares on the three edges at corner $i$.

| Weights on the six edges | $K$ | $S$ | $d_1,\dots,d_4$ | bound (1) | $\lambda$ | bound (2) |
|---|---|---|---|---|---|---|
| all six equal to 1 | 4 | 6 | 3, 3, 3, 3 | 4 | 0 | 4 |
| five equal to 1, one equal to 0 | 2 | 5 | 3, 3, 2, 2 | 3.043 | 1/50 | 2.982 |
| 1 on the edges of one triangle, else 0 | 1 | 3 | 2, 2, 2, 0 | 1.414 | 1/6 | 1.179 |
| 1 on two opposite edges, else 0 | 0 | 2 | 1, 1, 1, 1 | 0.770 | 0 | 0.770 |

The last row shows that $\lambda$ can vanish for a weight that is not constant. So Theorem A′ does not
imply Theorem A by itself. The proof of Theorem A needs one more use of the induction.

## 4. Proof of Theorems A and A′

The proof is short. It follows the induction in Section 2 of [1], which goes through the faces that
contain a given vertex. There are two differences. We keep track of where equality can be lost, and in the last step we
use Bernoulli's inequality instead of Hölder's inequality, which produces the term $\lambda$. Hölder's inequality, together with the exact value of $\sum_id_i^2$ in place of the Cauchy–Schwarz inequality, gives a slightly stronger term (Section 10).

**Notation.** Put $m=k-1\ge1$ and $v(B)=u(B)^m$. Then $S=\sum_Bv(B)$, and $K$ is the sum over the
$(m+1)$-sets $A$ of $\prod_{B\subset A}v(B)^{1/m}$. Let
$$
c=\binom rm,\qquad a=\binom{r-1}m,\qquad b=\binom{r-1}{m-1},\qquad s=\frac Sc .
$$
Since $r\ge m+1$, these binomial coefficients are positive, and
$$
a=\frac{c\,(r-m)}r,\qquad \frac ab=\frac{r-m}m,\qquad (m+1)\binom r{m+1}=c\,(r-m).
\qquad(3)
$$
In this notation (1) reads $K\le\binom r{m+1}s^{(m+1)/m}$.

If $S=0$, then $u=0$ is constant and both sides of (1) are $0$. From now on $S>0$. We use
induction on $m$. For $m\ge2$ we assume that (1) and Theorem A hold for $m-1$ in place of $m$ and for
every number of vertices that is at least $m$.

**Step 1. Counting at a vertex.** In terms of $v$, the number $d_i$ is the sum of $v(B)$ over the faces that
contain $i$. The faces that avoid $i$ have total $S-d_i$. So $0\le d_i\le S$, and $\sum_id_i=mS$, because
every face has $m$ elements. Let $T_i$ be the part of $K$ that comes from the sets $A$ containing
$i$. Every $A$ has $m+1$ elements, so $\sum_iT_i=(m+1)K$.

**Step 2. The estimate at one vertex.** We claim that
$$
T_i\le a\Bigl(\frac{S-d_i}a\Bigr)^{1/m}\frac{d_i}b .
\qquad(4)
$$
For $m=1$ we have $a=r-1$, $b=1$ and $T_i=d_i(S-d_i)$, so (4) is an equality.

Let $m\ge2$. A set $A$ containing $i$ has the form $A'\cup\{i\}$, where $A'$ has $m$ elements and avoids $i$. Its
faces are $A'$ and the sets $C\cup\{i\}$, where $C$ runs over the $(m-1)$-subsets of $A'$. So
$$
T_i=\sum_{A'}v(A')^{1/m}\prod_{C\subset A'}v(C\cup\{i\})^{1/m}.
$$
Hölder's inequality with the exponents $m$ and $m/(m-1)$ gives
$$
T_i\le(S-d_i)^{1/m}K_i^{(m-1)/m},\qquad K_i=\sum_{A'}\prod_{C\subset A'}v(C\cup\{i\})^{1/(m-1)}.
\qquad(5)
$$
The function $C\mapsto v(C\cup\{i\})$ lives on the $(m-1)$-subsets of $[r]\setminus\{i\}$, a set of $r-1\ge m$ elements. Its
total is $d_i$, and $K_i$ is the sum $K$ that belongs to it. The induction hypothesis gives
$$
K_i\le a\Bigl(\frac{d_i}b\Bigr)^{m/(m-1)}.
\qquad(6)
$$
Inserting (6) in (5) gives (4).

**Step 3. Summation.** Put $e_i=d_i-mS/r$ and $\rho=S-mS/r=S(r-m)/r>0$. Then $\sum_ie_i=0$, and
$S-d_i=\rho-e_i\ge0$. By (3), $\rho/a=s$. Bernoulli's inequality $(1+x)^{1/m}\le1+x/m$ for $x\ge-1$ gives
$$
\Bigl(\frac{S-d_i}a\Bigr)^{1/m}=s^{1/m}\Bigl(1-\frac{e_i}\rho\Bigr)^{1/m}\le s^{1/m}\Bigl(1-\frac{e_i}{m\rho}\Bigr).
$$
Since $\sum_id_ie_i=\sum_ie_i^2$, summing (4) over $i$ gives
$$
(m+1)K\le\frac ab\,s^{1/m}\Bigl(mS-\frac{\sum_ie_i^2}{m\rho}\Bigr)
=(r-m)\,S\,s^{1/m}\Bigl(1-\frac{\sum_ie_i^2}{m^2\rho S}\Bigr).
\qquad(7)
$$
By (3), $(r-m)S=(r-m)c\,s=(m+1)\binom r{m+1}s$. And $m^2\rho S=(k-1)^2(r-k+1)S^2/r$, so the fraction in the last bracket is
$\lambda$. This proves (2), and with it (1).

**Step 4. Equality.** Suppose that equality holds in (1). By (7), all $e_i$ are $0$, so
$d_i=mS/r$ for every $i$. Also (4) must be an equality for every $i$.

If $m=1$, then $v(\{i\})=d_i=S/r$ for every $i$, and $v$ is constant.

If $m\ge2$, then $S-d_i=\rho>0$. So equality in (4) forces equality in (6) for every $i$. By the
induction hypothesis (Theorem A for $m-1$), $v(C\cup\{i\})$ does not depend on $C$. In other words, all faces that contain $i$ have
the same value of $v$. Now take any two faces $B$ and $B'$, and choose $x\in B$ and $y\in B'$. Since $m\ge2$, there is a face
$D$ that contains both $x$ and $y$. Then $v(B)=v(D)=v(B')$. So $v$ is constant, and so is $u=v^{1/m}$.

**Step 5. The converse.** If $u$ has the constant value $t$, then $K=\binom rkt^k$ and $S=\binom r{k-1}t^{k-1}$, and both sides
of (1) are $t$. $\square$

**A shorter route to Theorem A alone.** The loss term is not needed for Theorem A. In place of Step 3 the paper uses its Lemma 5,
which for $m\ge2$ rests on Hölder's inequality and on the Cauchy–Schwarz inequality $(\sum d_i)^2\le r\sum d_i^2$. When
$S>0$, equality there also forces all $d_i$ to be equal, and Step 4 then applies without change. So a reader of [1]
who looks for the equality cases can find them with little extra work.

## 5. All extremal weights of Sós and Straus (written proof only)

**This section is not checked in Lean.**

Let $G$ be a finite graph. A **clique** is a set of vertices that are pairwise adjacent, and an
$l$-clique is a clique with $l$ vertices. Let $\omega$ be the size of the largest clique, and let $1\le l<\omega$. Give every $l$-clique $H$ a
number $x(H)\ge0$ so that $\sum_Hx(H)^l=1$, and put
$$
f_G(x)=\sum_{\substack{H'\text{ clique}\\ |H'|=l+1}}\ \prod_{\substack{H\subset H'\\ |H|=l}}x(H).
$$
Sós and Straus ([3], Theorem 1.2) state that the largest value of $f_G$ is
$\binom\omega{l+1}\binom\omega l^{-(l+1)/l}$, and [1] completes the proof (Theorem 10 there). For a complete graph this is (1) with $r=\omega$ and $k=l+1$. The case $l=1$ is the
theorem of Motzkin and Straus.

The condition $l<\omega$ is needed. For $l=\omega$ there are no cliques with $l+1$ vertices, so $f_G(x)=0$ for every $x$. Then every weight is
extremal, and the description in Theorem B fails in general. For $\omega\ge2$, two cliques of size $\omega$ with no edges between them are an example.

For a set $W$ of vertices, $G[W]$ is the graph that $G$ induces on $W$. It is **complete $\omega$-partite** if $W$ can be divided into
$\omega$ nonempty classes so that two vertices are adjacent exactly when they lie in different classes.

**Theorem B.** *Let $1\le l<\omega$. The value $f_G(x)$ is the largest possible if and only if there are a set $W$ of vertices and numbers $t_v>0$ for
$v\in W$ such that $G[W]$ is complete $\omega$-partite, the numbers $t_v$ add up to $1$ in every class, and*
$$
x(H)^l=\binom\omega l^{-1}\prod_{v\in H}t_v\quad\text{for the }l\text{-cliques }H\subset W,\qquad x(H)=0\quad\text{for all others}.
\qquad(8)
$$

**What is known.** Theorem 3.2 of Sós and Straus [3] describes the set where an extremal weight is positive. We read it as saying that $G[W]$ is complete
$\omega$-partite. Page 250 announces a characterization of the "weight distributions which give maximal values", but the theorem says nothing about the values of the weights. For weights of product form, $x(H)=\prod_{v\in H}y_v$ with $y_v>0$, Nikiforov ([4], Theorem 3) determined all cases of
equality, and they agree with (8). What Theorem B adds is that every extremal weight has product form.

**Example.** Let $G$ have the vertices $a,b,p,q$ and all edges except $ab$. Then $\omega=3$. For $l=2$ the
largest value is $3^{-3/2}$. The classes are $\{a,b\}$, $\{p\}$ and $\{q\}$. With $t_p=t_q=1$ and $t_a=t$, $t_b=1-t$ we get the weights
$x(pq)^2=\frac13$, $x(ap)^2=x(aq)^2=\frac t3$ and $x(bp)^2=x(bq)^2=\frac{1-t}3$. The two triangles contribute $3^{-3/2}t$ and
$3^{-3/2}(1-t)$. So every $t$ between $0$ and $1$ gives a best weight, and none of these weights is constant.

**Proof that (8) is sufficient.** The $l$-cliques in $W$ are the sets with one vertex in each of $l$ classes. So the sum of
$\prod_{v\in H}t_v$ over them is $\binom\omega l$, and $\sum_Hx(H)^l=1$. An $(l+1)$-clique contributes to $f_G$ only if it
lies in $W$. Each of its vertices lies in $l$ of its $l+1$ faces, so it contributes
$\binom\omega l^{-(l+1)/l}\prod_{v\in H'}t_v$. The sum of these products over all $(l+1)$-cliques in $W$ is $\binom\omega{l+1}$.

**Proof that (8) is necessary.** Let $c_q=\binom q{l+1}\binom ql^{-(l+1)/l}$ for integers $q\ge l+1$. This increases strictly with
$q$. Indeed, let $q<q'$ and $\rho_j=(q-j)/(q'-j)$ for $0\le j\le l$. These numbers are positive and strictly decreasing in $j$. So
$P=\rho_0\cdots\rho_{l-1}$ satisfies $P>\rho_l^l$, hence $(P\rho_l)^l<P^{l+1}$. Since
$P=\binom ql/\binom{q'}l$ and $P\rho_l=\binom q{l+1}/\binom{q'}{l+1}$, this says $c_q<c_{q'}$. (Lemma 9 of [1] is the version
without strictness.)

Let $x$ be extremal, and let $W$ be the union of the $l$-cliques $H$ with $x(H)>0$. We use induction on $|W|$.

*Case 1: $W$ is a clique.* Let $q=|W|\le\omega$. Since $f_G(x)>0$, we have $q\ge l+1$. By (1) for $r=q$ and $k=l+1$,
$c_\omega=f_G(x)\le c_q$. So $q=\omega$, and (1) is an equality. By Theorem A, $x$ is constant on the $l$-subsets of $W$. This
is (8) with one vertex in every class and all $t_v=1$.

*Case 2: $W$ contains two vertices $a\ne b$ that are not adjacent.* No clique contains both. Let $X_a$ and $X_b$ be the sets of $l$-cliques that contain $a$
and $b$, and let $X_0$ be the set of all other $l$-cliques. If an $(l+1)$-clique contains $a$, then $l$ of its faces lie in $X_a$ and
one lies in $X_0$. The same holds for $b$. So, with the values on $X_0$ fixed, $f_G$ is a constant plus a homogeneous polynomial of degree $l$ in the
values on $X_a$ plus another one in the values on $X_b$. This is the setting of the Transfer Lemma of Sós and Straus.

Let $M_a>0$ and $M_b>0$ be the sums of $x(H)^l$ over $X_a$ and $X_b$. For $0\le h\le1$ multiply $x^l$ on $X_a$ by $(1-h)(M_a+M_b)/M_a$ and on
$X_b$ by $h(M_a+M_b)/M_b$. The sum of the $l$-th powers does not change, and $f_G$ becomes a function of $h$ of the form
$\gamma+\delta h$. For $h=M_b/(M_a+M_b)$, which lies strictly between $0$ and $1$, we get $x$ back, and there the
function is largest. So it is constant. Hence the weights $x'$ (for $h=1$, zero on $X_a$) and $x''$ (for $h=0$, zero on $X_b$)
are extremal too. Let $W'$ and $W''$ be the unions of the $l$-cliques on which they are positive. Then $W'\subset W\setminus\{a\}$ and
$W''\subset W\setminus\{b\}$, and the induction hypothesis applies to $x'$ and $x''$.

*Step (i): $W'=W\setminus\{a\}$ and $W''=W\setminus\{b\}$.* Suppose that some $y\in W\setminus\{a\}$ is not in $W'$. Then every $l$-clique $H$ with
$x(H)>0$ and $y\in H$ contains $a$. There is such a clique. It avoids $b$, so $a$ and $y$ lie in $W''$ and are adjacent. By
the induction hypothesis $G[W'']$ is complete $\omega$-partite, and $x''$ is positive on all its $l$-cliques. Since $l\le\omega-1$, there is an
$l$-clique $H\subset W''$ that contains $y$ and has no vertex in the class of $a$. It contains neither $a$ nor $b$, so $x(H)=x''(H)>0$. This is a
contradiction, because $H$ contains $y$ but not $a$. The second equation follows in the same way.

*Step (ii): $G[W]$ is complete $\omega$-partite.* In Step (i), $a,b$ was any pair of vertices of $W$ that are not adjacent. So, by the induction hypothesis, $G[W\setminus\{z\}]$ is complete $\omega$-partite for every $z\in W$ that has a non-neighbour in
$W$ other than itself. We show that non-adjacency is transitive on $W$. Suppose that $p,q,s\in W$ are distinct, $p$ and $q$ are not adjacent, $q$ and $s$ are not adjacent,
but $p$ and $s$ are adjacent. Let $Z=W\setminus\{p,q,s\}$. If some $z\in Z$ has a non-neighbour in $W$ other than itself, then $G[W\setminus\{z\}]$ is complete
$\omega$-partite and contains $p,q,s$, which is impossible. Otherwise $Z$ is a clique, and every vertex of $Z$ is adjacent to $p$, $q$ and $s$. The
classes of $G[W\setminus\{p\}]$ are then $\{q,s\}$ and the single vertices of $Z$, so $|Z|=\omega-1$. But then $Z\cup\{p,s\}$ is a clique with $\omega+1$ vertices,
which is impossible. So $G[W]$ is complete multipartite. The vertex $a$ lies in the class of $b$, so $W$ has as many classes as $W\setminus\{a\}$, namely $\omega$.

*Step (iii): the numbers $t_v$.* By the induction hypothesis, $x'$ and $x''$ have the form (8) with numbers $t'_v$ on $W\setminus\{a\}$ and $t''_v$ on
$W\setminus\{b\}$. Let $P$ be the class of $G[W]$ that contains $a$ and $b$, let $R=W\setminus\{a,b\}$, and let $\theta_v=t'_v/t''_v$ for $v\in R$. The weights
$x$, $x'$ and $x''$ agree on the $l$-cliques in $R$. So $\prod_{v\in H}\theta_v=1$ for each of these. The set $R$ meets all classes other than $P$, and
there are $\omega-1\ge l$ of them. If $v$ and $v'$ lie in $R$ and in the same class, we can therefore choose an $l$-clique in $R$ that contains $v$ and
replace $v$ by $v'$. This gives $\theta_v=\theta_{v'}$. In a class other than $P$ both $t'$ and $t''$ add up to $1$, so $\theta_v=1$ there. If $P$ meets $R$, an $l$-clique
in $R$ with exactly one vertex in $P$ shows that $\theta_v=1$ on $P\cap R$ as well. So $t'=t''$ on $R$. Call the common values $t_v$.

Let $g$ be the sum of $t_v$ over $P\cap R$. Then $t'_b=t''_a=1-g>0$. Put $t_a=(1-g)M_a/(M_a+M_b)$ and $t_b=(1-g)M_b/(M_a+M_b)$. Now the numbers $t_v$ add up to $1$ in every class, also in
$P$. Formula (8) holds on the cliques in $R$. For $H\in X_a$ with $H\subset W$ we have $x(H)^l=\frac{M_a}{M_a+M_b}x''(H)^l$, which is (8)
because $t_a=\frac{M_a}{M_a+M_b}t''_a$. The same argument works for $X_b$. By the definition of $W$, $x(H)=0$ for all other $l$-cliques. $\square$

**A route through known entropy inequalities (sketch).** Inequality (1) and Theorems A and B also follow from the entropic Turán theorem of Chao and Yu ([9], Theorem 1.2). It says: if two random vertices $X,Y$ of
a graph without cliques of size $q+1$ are always adjacent, and $(X,Y)$ and $(Y,X)$ have the same distribution, then $\mathrm H(X,Y)\le2\,\mathrm H(X)+\log(1-\frac1q)$, where $\mathrm H$ is entropy. Let $f_G(x)>0$. Choose an
$(l+1)$-clique with probability proportional to its term in $f_G(x)$, and list its vertices in random order as $X_1,\dots,X_{l+1}$. Put $\theta_j=\exp\mathrm H(X_j\mid X_1,\dots,X_{j-1})/(\omega-j+1)$.
Once $X_1,\dots,X_{j-1}$ are given, $X_j$ and $X_{j+1}$ lie in a graph without cliques of size $\omega-j+2$. So the theorem gives $\theta_{j+1}\le\theta_j$ for $1\le j\le l$. Gibbs' inequality gives
$\log f_G(x)\le\log c_\omega+\log\theta_{l+1}-\frac1l\sum_{j\le l}\log\theta_j$, with $c_\omega=\binom\omega{l+1}\binom\omega l^{-(l+1)/l}$. Hence $f_G(x)\le c_\omega$. If equality holds, all $\theta_j$ are equal, so every use of the two inequalities
is an equality. The equality case of the theorem of Motzkin and Straus ([4], Theorem 3 with $s=1$) then leads to (8). A complete graph gives (1) and Theorem A. For a complete graph one can also use
inequality (4.1) of Chao and Yu [10]. They use it for a uniformly random clique, but their proof does not need that. We did not find this argument in print. A separate AI session that checked the literature pointed it out after our proofs were written.

## 6. All extremal coloured families (written proof only)

**This section is not checked in Lean.**

Let $r\ge k\ge2$, and let $V_1,\dots,V_r$ be disjoint sets, the **colour classes**. A set is **rainbow** if it has at most one element in each
class and lies in their union. Let $F$ be a finite family of rainbow $k$-sets. Its **shadow** $\partial F$ consists of the $(k-1)$-sets that are contained in a
member of $F$. Snellman's paper gives two short proofs of the bound (Proposition 13 of [1])
$$
|F|^{k-1}\binom r{k-1}^k\le\binom rk^{k-1}|\partial F|^k .
\qquad(9)
$$
It is the main step for a theorem about all levels (Theorem 15 of [1]): if $|F|=\binom rkx^k$ and $1\le l\le k$, then at least $\binom rlx^l$ sets of size $l$ are contained in
members of $F$. The paper credits this theorem to Frankl, Füredi and Kalai [5] for $r=k$ and to Frohmader [6] for $r>k$.

**Theorem C.** *Let $F$ be nonempty. Equality holds in (9) if and only if there are nonempty sets $X_i\subset V_i$ with $|X_1|=\dots=|X_r|$ such that $F$ consists of all
rainbow $k$-sets contained in $X_1\cup\dots\cup X_r$. For $1\le l<k$ these are also the only nonempty families with equality in Theorem 15 of [1].*

Example 16 of [1] shows that these families give equality. The paper also reports that in its computations equality in (9) occurred exactly at the sizes $|F|=\binom rkx^k$ with
an integer $x$. Theorem C explains this. The size alone is not enough: for $r=k=2$ the four pairs $\{a,b_1\},\dots,\{a,b_4\}$ with $a\in V_1$ and
$b_j\in V_2$ have $|F|=2^2$ and $|\partial F|=5$, and (9) reads $16<25$.

**Proof.** Suppose that equality holds in (9). For a set $A$ of $k$ colours let $F_A$ be the family of members of $F$ with exactly the colours $A$. For a set $B$ of
$k-1$ colours let $f_B$ be the number of sets in $\partial F$ with exactly the colours $B$. For $j\in A$ let $\pi_j$ remove the element of colour $j$. The proof of
Proposition 14 in [1] uses the Loomis–Whitney inequality [7]
$$
|F_A|^{k-1}\le\prod_{j\in A}|\pi_j(F_A)|\le\prod_{B\subset A}f_B .
\qquad(10)
$$
With $u(B)=f_B^{1/(k-1)}$ this gives $|F|\le K(u)$, and $S(u)=|\partial F|$. So (1) gives (9).

Equality in (9) forces equality in (1). By Theorem A all $f_B$ have the same value $p$, and $p>0$ because $\partial F$ is not empty. Also both parts of
(10) are equalities for every $A$. Hence $|F_A|=p^{k/(k-1)}$, and $\pi_j(F_A)$ is the set of all members of $\partial F$ with the colours $A\setminus\{j\}$.

*Equality in the Loomis–Whitney inequality forces a box.* This is known (see [8]). Here is a proof with entropy. Choose a member of $F_A$ uniformly at random, and let $Y_1,\dots,Y_k$ be its elements,
listed in any fixed order of the $k$ colours. Write $\mathrm H$ for entropy. The entropy of a random variable is at most the logarithm of the number of its values, so
$$
\sum_{j}\log|\pi_j(F_A)|\ \ge\ \sum_j\mathrm H(\text{all }Y_i\text{ with }i\ne j)\ \ge\ (k-1)\,\mathrm H(Y_1,\dots,Y_k)=(k-1)\log|F_A|.
$$
For the second inequality expand each entropy by the chain rule in the chosen order. The term of $Y_i$ on the left is $\mathrm H(Y_i\mid Y_h: h<i,\ h\ne j)$, which is at least
$\mathrm H(Y_i\mid Y_h:h<i)$, and for each $i$ it occurs for the $k-1$ values $j\ne i$. Equality holds throughout. So removing one variable from the condition
$\{Y_h:h<i\}$ does not change the entropy of $Y_i$. This is true for every order of the colours. So we can remove the variables one after the other, and $Y_i$ is
independent of $(Y_h:h<i)$. Hence $Y_1,\dots,Y_k$ are independent. The set of values of
$(Y_1,\dots,Y_k)$, which is $F_A$, is then a product of nonempty sets $X_i^A\subset V_i$ with $i\in A$.

*The sizes agree.* For $i\in A$ we get $|X_i^A|=|F_A|/|\pi_i(F_A)|=p^{k/(k-1)}/p=p^{1/(k-1)}$, which does not depend on $i$ or $A$.

*The boxes fit together.* Let $A$ and $A'$ be sets of $k$ colours with $k-1$ colours in common. The members of $\partial F$ with the colours $A\cap A'$ are the projection of $F_A$
and also the projection of $F_{A'}$. So $X_i^A=X_i^{A'}$ for $i\in A\cap A'$. Any two $k$-sets of colours that contain $i$ are linked by a chain of such sets in which one colour is
exchanged at a time and $i$ stays. So $X_i^A=X_i$ does not depend on $A$, and $F$ consists of all rainbow $k$-sets contained in $X_1\cup\dots\cup X_r$.

*All levels.* In [1] Theorem 15 is proved by writing the size of the $(k-j)$-th level as $\binom r{k-j}x_j^{k-j}$ and applying (9) repeatedly, which gives
$x=x_0\le x_1\le\dots\le x_{k-l}$. Equality for some $l<k$ forces $x_0=x_1$, which is equality in (9). The converse is Example 16 of [1]. $\square$

## 7. What Lean checks

The file `lean/Main.lean` proves inequality (1) (`maclaurin_le`), Theorem A (`equality_iff`) and Theorem A′
(`maclaurin_with_loss`). The formal statements are about weights on the $(k-1)$-subsets of an arbitrary finite set $V$ with $r=|V|\ge k\ge2$. The file `lean/Audit.lean`
states Theorems A and A′ again without the definitions of this study. It also states the strict form: on $[r]$ a weight that takes two different values stays strictly below the bound. The proof uses only
Lean's three standard axioms.

Inequality (1) is Snellman's, and the paper reports a Lean proof of it. Those files are public in the author's repository. We did not use them. We wrote our own, because the equality cases need every step of the induction. Only the definitions of the two sums, `cliqueSum` and `powerSum`, have the same names and the same form as in those files. Section 5.1 of [1] prints them.

**Not checked in Lean:** Theorems B and C, the numbers in Section 3, the remark on the shorter route in Section 4, the stronger loss term in Section 10, the statement that (2) is an equality for $k=2$, and everything said about
other papers.

## 8. Computer checks

The program `tests/check.py` recomputes the table in Section 3 and the example in Section 5 with exact fractions. Only the two bounds in the table are rounded floating-point numbers. It tests (2) with floating-point numbers on random weights for seven pairs $(r,k)$ with $k\ge3$ and $r\le7$, and for $(5,2)$, where it is an equality. It
compares Theorem B with the results of a numerical search for extremal weights on random graphs with at most seven vertices and $l\le3$. It
tests the first statement of Theorem C, on equality in (9), on every nonempty family for five small choices of $k$ and class sizes. It does not test the statement on the other levels. These are tests and not proofs. The output is in `tests/output.txt`.

## 9. Prior work and credit

- **Snellman [1]** proved (1), left the equality cases open in general in Remark 7, and settled them for $k=2$ (Example 2). The proof here
  uses that paper's induction. The paper says that instances of Claude found its Theorem 1 and its proof. For $k=3$ its
  second proof, with eigenvalues, also leads to the equality cases with little extra work.
- **Sós and Straus [3]** found the theorem on clique weights, the transfer argument and the description of the set where an extremal weight is positive (Theorem 3.2). Their text does not claim that the
  equal weights in Theorem 1.2 are the only extremal ones on a clique.
- **Nikiforov [4]** determined the equality cases for weights of product form in every graph. For $l=1$ this is the equality case of the theorem of Motzkin and Straus.
- **Chao and Yu [9], [10]** proved entropy inequalities for random cliques. Inequality (1) and Theorems A and B follow from them in a few lines (sketch at the end of Section 5). They do not state these results.
- **Theorem C** combines Theorem A with the second proof in [1] and with the known equality case of the Loomis–Whitney inequality.

We found no earlier determination of the equality cases of (1). Novelty is not established. The search and its limits are described in `novelty_assessment.md`.

## 10. Limits

This is a modest result. It settles a remark, not a stated conjecture, and the proof is close to the one in [1]. For $k=2$ the source already has the equality case. An expert would probably call Theorem A routine once (1) is known, and Theorems A and B a short consequence of the entropy inequalities in [9] and [10].

Formula (2) controls only the numbers $d_i$. The last row of the table in Section 3 shows that it gives no estimate for the distance of $u$ from a constant weight. We do not have such an
estimate. Nor is $\lambda$ the best loss term that the method gives. If Step 3 keeps Hölder's inequality from Lemma 5 of [1], $\sum_id_i(S-d_i)^{1/m}\le(\sum_id_i)^{1-1/m}(\sum_id_i(S-d_i))^{1/m}$, and uses the exact value $\sum_id_i(S-d_i)=mS^2-\sum_id_i^2=m\rho S(1-m\lambda)$, then the factor $1-\lambda$ in (2) becomes $(1-(k-1)\lambda)^{1/(k-1)}$. By Bernoulli's inequality this is at most $1-\lambda$, with equality only when $k=2$ or $\lambda=0$. This stronger form has a written proof only. We do not claim that it is best possible for $k\ge3$.

We used version 1 of [1], the only one on arXiv on 25 December 2026.

## References

[1] J. Snellman. *A Maclaurin inequality on the faces of a simplex*. [arXiv:2612.38604v1](https://arxiv.org/abs/2612.38604v1), 23 December 2026.

[2] T. S. Motzkin and E. G. Straus. *Maxima for graphs and a new proof of a theorem of Turán*. Canadian Journal of Mathematics 17 (1965), 533–540.
[doi:10.4153/CJM-1965-053-6](https://doi.org/10.4153/CJM-1965-053-6). We know it through [1], [3] and [4].

[3] V. T. Sós and E. G. Straus. *Extremals of functions on graphs with applications to graphs and hypergraphs*. Journal of Combinatorial Theory, Series B 32 (1982), 246–257.
[doi:10.1016/0095-8956(82)90002-8](https://doi.org/10.1016/0095-8956%2882%2990002-8). We read the copy in the repository [REAL](https://real.mtak.hu/110470/).

[4] V. Nikiforov. *An extension of Maclaurin's inequality*. [arXiv:math/0608199v3](https://arxiv.org/abs/math/0608199v3), 2013 (first version 2006).

[5] P. Frankl, Z. Füredi and G. Kalai. *Shadows of colored complexes*. Mathematica Scandinavica 63 (1988), 169–178.
[doi:10.7146/math.scand.a-12231](https://doi.org/10.7146/math.scand.a-12231). We know it through [1].

[6] A. Frohmader. *Approximations to the Kruskal–Katona theorem*. [arXiv:1010.2288](https://arxiv.org/abs/1010.2288), 2010. We know it through [1].

[7] L. H. Loomis and H. Whitney. *An inequality related to the isoperimetric inequality*. Bulletin of the American Mathematical Society 55 (1949), 961–962.
[doi:10.1090/S0002-9904-1949-09320-5](https://doi.org/10.1090/S0002-9904-1949-09320-5). We know it through [1] and [8].

[8] G. Jakhar, G. R. Kurri, S. Chillara and V. M. Prabhakaran. *On Han- and Shearer-type information inequalities: equality conditions and combinatorial applications*.
[arXiv:2610.18693v1](https://arxiv.org/abs/2610.18693v1), 2026.

[9] T.-W. Chao and H.-H. H. Yu. *When entropy meets Turán: new proofs and hypergraph Turán results*. Journal of the London Mathematical Society 113 (2026), e70473.
[doi:10.1112/jlms.70473](https://doi.org/10.1112/jlms.70473), [arXiv:2412.08075v3](https://arxiv.org/abs/2412.08075v3).

[10] T.-W. Chao and H.-H. H. Yu. *Kruskal–Katona-type problems via the entropy method*. Journal of Combinatorial Theory, Series B 169 (2024), 480–506.
[doi:10.1016/j.jctb.2024.08.003](https://doi.org/10.1016/j.jctb.2024.08.003), [arXiv:2307.15379](https://arxiv.org/abs/2307.15379).
