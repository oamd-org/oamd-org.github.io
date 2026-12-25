# Many triangles, small cliques, no induced four-cycle

AI-generated research · No human or peer review · Novelty not established

## 1. The question

How many triangles can a graph have if its cliques must stay small and one small pattern is
forbidden? Take a finite simple graph $G$ with $n\ge3$ vertices.

- The *edge density* $\varepsilon$ is the share of pairs of vertices that are edges. With $E$ edges it
  is $E/\binom n2$.
- The *triangle density* $\tau$ is the share of triples of vertices that form a triangle. With $T$
  triangles it is $T/\binom n3$.
- A *clique* is a set of pairwise adjacent vertices. The *clique number* $\omega$ is the size of a
  largest clique, and we write $\kappa=\omega/n$.
- An *induced four-cycle* consists of four vertices with $x_1\sim x_2\sim x_3\sim x_4\sim x_1$ in which
  both diagonals $x_1x_3$ and $x_2x_4$ are missing. Following Fløystad and Holmsen we call a graph
  *$C_4$-free* if it has no induced four-cycle. Four-cycles with a diagonal are allowed, so complete
  graphs are $C_4$-free.

Fløystad and Holmsen [1, Theorem 2] prove the upper bound

$$
\tau\ \le\ \frac{(3-\kappa^2)\,\kappa\,\varepsilon}{1+2\kappa-\kappa^2} \qquad (1)
$$

for $C_4$-free graphs that satisfy an extra topological condition: the clique complex has to be
*2-Leray*. Section 8 explains the term. Inequality (1) is inequality (6) of their paper. They know
of no $C_4$-free graph that violates it, and they ask in Question 4 whether it holds for every
$C_4$-free graph, without the extra condition.

**What the bound says in plain words.** Suppose $G$ has an edge. On average an edge lies in
$3T/E=(n-2)\tau/\varepsilon$ triangles. For $0<\kappa\le1$ the fraction
$(3-\kappa^2)/(1+2\kappa-\kappa^2)$ is at most $3$, because $2\kappa^2\le6\kappa$. So (1) implies

$$
\frac{3T}{E}\ \le\ 3\kappa\,(n-2)\ <\ 3\omega. \qquad (2)
$$

So wherever (1) holds, an average edge lies in fewer than $3\omega$ triangles. In particular, a graph
that satisfies (1) and has no four pairwise adjacent vertices has fewer than nine triangles on an
average edge.

## 2. The answer

The answer to Question 4 is no. There are $C_4$-free graphs with clique number three in which every
edge lies in as many triangles as we like.

**Theorem 1.** Let $q$ be a power of an odd prime. There is a graph $G_q$ with no induced four-cycle
and with clique number $3$ that has

$$
n=3q^5\ \text{ vertices},\qquad E=3q^7\ \text{ edges},\qquad T=q^8\ \text{ triangles},
$$

and in which every edge lies in exactly $q$ triangles. Its densities satisfy

$$
\kappa=\frac1{q^5},\qquad \tau=\frac{q}{3q^5-2}\,\varepsilon .
$$

**Corollary 2.** For $q\ge9$ the graph $G_q$ violates (1).

**Corollary 3.** For every constant $C$ there is a $C_4$-free graph with clique number $3$ and
$\tau>C\kappa\varepsilon$. More precisely, $\tau>\frac13\kappa^{4/5}\varepsilon$ for every $G_q$. So no
bound $\tau\le C\kappa^{\alpha}\varepsilon$ with $\alpha>\frac45$ holds for all $C_4$-free graphs.

The smallest case in Corollary 2 is $q=9$ with $177147$ vertices, where the bound fails by a hair. Our
main example is $q=11$ with $483153$ vertices, where $\tau$ is more than $1.22$ times the right side
of (1).

**What is new here and what is not.** The bare negative answer already follows from a theorem of Januszkiewicz and Świątkowski [6, Theorem H] of 2006, and also from known theorems on finite quotients of buildings, as Section 7 explains. We found no place where this is said. What
this study offers is one explicit family with only $3q^5$ vertices for every odd prime power $q$, and an elementary proof that is checked in Lean. The exponent $\frac45$ in Corollary 3 also follows from quotients of a published group (Section 7).

The theorem of Fløystad and Holmsen is not affected. It concerns graphs whose clique complex is
2-Leray, and the graphs $G_q$ with $q\ge9$ are not of this kind.

## 3. The construction

Let $F$ be the field with $q$ elements, $q$ odd. If $q=p$ is a prime, this is just arithmetic modulo
$p$. Fix the weights

$$
\lambda_0=1,\qquad \lambda_1=1,\qquad \lambda_2=-2 .
$$

We use only two facts about them: none is zero, because $q$ is odd, and their sum is zero.

**Vertices.** A vertex has a *type* $i\in\{0,1,2\}$ and five coordinates $u=(a,b,c,h,k)$ in $F$. Types
are read modulo $3$, so after type $2$ comes type $0$.

**Edges.** Vertices of the same type are never adjacent. A vertex $u=(a,b,c,h,k)$ of type $i$ is
adjacent to a vertex $u'=(a',b',c',h',k')$ of type $i+1$ exactly when

$$
\begin{aligned}
b'&=aa'-c,\\
h'&=h+\lambda_i\,ac'+\lambda_{i+1}\,a'b,\\
k'&=k+b\,(c'+aa'-a'^2)+cc'-a^2c'.
\end{aligned} \qquad (3)
$$

We then write $u\to u'$. The arrow only records which vertex has the earlier type. The edges
themselves have no direction.

**How to picture it.** Think of each vertex as carrying a point $(a,b)$ and a line $y=ax-c$ in the
plane over $F$. The first equation says that the point of $u'$ lies on the line of $u$. The first
coordinate $a$ is shared: it is the horizontal position of the point and the slope of the line. The
coordinates $h$ and $k$ are two counters. Along an arrow they change by a prescribed amount, and
these amounts are chosen so that triangles close up while other short circuits do not.

**Free choices.** Given $u$ and any two values $a',c'$, there is exactly one $u'$ with $u\to u'$, since
(3) gives $b'$, $h'$ and $k'$. Given $u'$ and any two values $a,b$, there is exactly one $u$ with
$u\to u'$: the first equation gives $c=aa'-b'$, and then the others give $h$ and $k$. We call this
fact (4). In particular every vertex has $q^2$ neighbours of the next type and $q^2$ of the previous
type.

## 4. A worked example

Let $q=11$ and compute modulo $11$. Start with $u=(1,2,3,0,0)$ of type $0$ and choose $a'=4$, $c'=5$.
Then

$$
\begin{aligned}
b'&=1\cdot4-3=1,\\
h'&=0+1\cdot1\cdot5+1\cdot4\cdot2=13=2,\\
k'&=0+2\,(5+4-16)+3\cdot5-1\cdot5=-4=7,
\end{aligned}
$$

so $v=(4,1,5,2,7)$ is a neighbour of type $1$. Now look for a vertex $w$ of type $2$ with
$v\to w\to u$. Choose $a''=6$. The first equation for $w\to u$ reads $2=6\cdot1-c''$, so $c''=4$. The
rule (3) for $v\to w$ then gives $w=(6,8,4,6,10)$. Does the triangle close? Going from $w$ to $u$ the
rule predicts

$$
\begin{aligned}
h&=6+(-2)\cdot6\cdot3+1\cdot1\cdot8=-22=0,\\
k&=10+8\,(3+6-1)+4\cdot3-36\cdot3=-22=0,
\end{aligned}
$$

which are the counters of $u$. So $u,v,w$ form a triangle. We chose $a''=6$ freely. Each of the eleven
values of $a''$ works, and gives one triangle on the edge $uv$.

## 5. Why it works

### Step 1. At most one common neighbour of a neighbouring type

**Claim.** Let $u_1,u_2$ have type $i$ and $v_1,v_2$ have type $i+1$, and suppose that all four
arrows $u_r\to v_s$ are present. Then $u_1=u_2$ or $v_1=v_2$.

*Proof.* Write $u_r=(a_r,b_r,c_r,\dots)$ and $v_s=(a'_s,b'_s,c'_s,\dots)$, and let $\Delta a=a_1-a_2$,
$\Delta a'=a'_1-a'_2$, and so on. Take each equation of (3) for the pairs $(1,1)$ and $(2,2)$ and
subtract it for the pairs $(1,2)$ and $(2,1)$. Every term that depends on only one of the two
vertices cancels, and a product of one coordinate of $u$ and one of $v$ becomes the product of the
two differences. The first two equations give

$$
\Delta a\,\Delta a'=0,\qquad \lambda_i\,\Delta a\,\Delta c'+\lambda_{i+1}\,\Delta a'\,\Delta b=0 .
$$

- If $\Delta a\ne0$, then $\Delta a'=0$ and hence $\Delta c'=0$. By (4), $v_1=v_2$.
- If $\Delta a'\ne0$, then $\Delta a=0$ and hence $\Delta b=0$. By (4), $u_1=u_2$.
- If $\Delta a=\Delta a'=0$, the first equation of (3) gives $\Delta c=0$. In the third equation the
  terms $baa'$, $ba'^2$ and $cc'$, $a^2c'$ now depend on one vertex only, because $a$, $c$ and $a'$ are
  common values. What remains is $\Delta b\,\Delta c'=0$. If $\Delta b=0$ then $u_1=u_2$, and if
  $\Delta c'=0$ then $v_1=v_2$, by (4). $\square$

This is where the counters earn their place. The first equation alone would allow many common
neighbours. The counter $h$ handles the first two cases and the counter $k$ the last one.

### Step 2. The closing identity

Take three vertices of types $i$, $i+1$, $i+2$,

$$
u=(a,b,c,\dots),\qquad v=(a',b',c',\dots),\qquad w=(a'',b'',c'',\dots),
$$

and suppose that the *first* equation of (3) holds for each of $u\to v$, $v\to w$ and $w\to u$:

$$
b'=aa'-c,\qquad b''=a'a''-c',\qquad b=a''a-c''. \qquad (5)
$$

**Claim.** The three changes of $h$ prescribed by (3) around the triangle add up to $0$, and so do the
three changes of $k$. Hence, if (5) holds and two of the arrows are present, so is the third.

*Proof for $h$.* The prescribed changes are

$$
\lambda_i\,ac'+\lambda_{i+1}\,a'b,\qquad
\lambda_{i+1}\,a'c''+\lambda_{i+2}\,a''b',\qquad
\lambda_{i+2}\,a''c+\lambda_i\,ab'' .
$$

Collect the terms with the same weight and use (5):

$$
\lambda_i\,a(c'+b'')+\lambda_{i+1}\,a'(b+c'')+\lambda_{i+2}\,a''(b'+c)
=(\lambda_i+\lambda_{i+1}+\lambda_{i+2})\,aa'a''=0 .
$$

*Proof for $k$.* Write $x=a$, $y=a'$, $z=a''$. By (5) we may replace $b'=xy-c$, $b''=yz-c'$ and
$c''=xz-b$, so everything is a polynomial in $x,y,z,b,c,c'$. The prescribed changes along $u\to v$,
$v\to w$ and $w\to u$ are

$$
\begin{aligned}
K_1&=b(c'+xy-y^2)+cc'-x^2c',\\
K_2&=(xy-c)\big((xz-b)+yz-z^2\big)+c'(xz-b)-y^2(xz-b),\\
K_3&=(yz-c')(c+xz-x^2)+(xz-b)c-z^2c .
\end{aligned}
$$

Expanding, with the two terms $\pm xy^2z$ of $K_2$ already cancelled, gives

$$
\begin{aligned}
K_1&=\;bc'+bxy-by^2+cc'-c'x^2,\\
K_2&=-bc'-bxy+by^2+bc+c'xz-cxz-cyz+cz^2+x^2yz-xyz^2,\\
K_3&=-cc'+c'x^2-bc-c'xz+cxz+cyz-cz^2-x^2yz+xyz^2 .
\end{aligned}
$$

There are twelve different monomials. Each occurs exactly twice, with opposite signs: $bc'$, $bxy$
and $by^2$ in $K_1$ and $K_2$, then $cc'$ and $c'x^2$ in $K_1$ and $K_3$, and the other seven in $K_2$ and
$K_3$. So $K_1+K_2+K_3=0$.

*The conclusion.* Suppose that (5) holds and, say, $u\to v$ and $v\to w$. The counters change by the
prescribed amounts along these two arrows. Since all three amounts add up to zero, the change from
$w$ back to $u$ is the prescribed one too, so $w\to u$. The other two cases are the same. $\square$

### Step 3. Common neighbours of the two different types are adjacent

**Claim.** Let $u_1\ne u_2$ have type $i$. Suppose that $v$ of type $i+1$ and $w$ of type $i+2$ are both
adjacent to $u_1$ and to $u_2$. Then $v$ and $w$ are adjacent.

*Proof.* We have $w\to u_r\to v$ for $r=1,2$. Let $v=(a',b',c',\dots)$ and $w=(a'',b'',c'',\dots)$. The
first equation of (3) for $u_r\to v$ and for $w\to u_r$ gives

$$
\Delta c=a'\,\Delta a,\qquad \Delta b=a''\,\Delta a .
$$

If $\Delta a=0$, then also $\Delta b=0$, and $u_1=u_2$ by (4). So $\Delta a\ne0$. The second equation of
(3) for $u_r\to v$ and for $w\to u_r$ gives

$$
-\Delta h=\lambda_i\,c'\Delta a+\lambda_{i+1}\,a'\Delta b,\qquad
\Delta h=\lambda_{i+2}\,a''\Delta c+\lambda_i\,b''\Delta a .
$$

Add these, insert $\Delta b$ and $\Delta c$, and use $\lambda_{i+1}+\lambda_{i+2}=-\lambda_i$:

$$
0=\lambda_i\,\Delta a\,(c'+b''-a'a'') .
$$

Since $\lambda_i\Delta a\ne0$, we get $b''=a'a''-c'$. This is the first equation of (3) for $v\to w$.
So (5) holds for $u_1,v,w$, and two of the three arrows are present. By Step 2 the third is present
as well, which means $v\to w$. $\square$

### Step 4. There is no induced four-cycle

Let $x_1\sim x_2\sim x_3\sim x_4\sim x_1$ be a four-cycle on four different vertices. Adjacent vertices
have different types. If $x_1$ and $x_3$ have different types, then $x_2$ and $x_4$ both have the third
type. So some opposite pair has equal types, and we may call it $x_1,x_3$. If $x_2$ and $x_4$ also have
equal types, then Step 1 gives $x_1=x_3$ or $x_2=x_4$, which is impossible. So $x_2$ and $x_4$ have the
two other types, and Step 3 says that they are adjacent. Every four-cycle therefore has a diagonal.

### Step 5. Counting

There are $3q^5$ vertices. By (4) each has $q^2$ neighbours of the next type, and every edge is counted
once in this way, so $E=3q^7$.

A triangle has one vertex of each type. Let $u\to v$ be an edge, with $u$ of type $i$. A vertex $w$ of
type $i+2$ completes a triangle exactly when $v\to w$ and $w\to u$. Choose $a''\in F$. The equations (5)
force $c''=aa''-b$, and (4) gives exactly one $w$ with $v\to w$ and these values $a'',c''$. For it all of
(5) holds, so $w\to u$ by Step 2. Hence every edge lies in exactly $q$ triangles, one for each $a''$, and

$$
T=\tfrac13\,E\,q=q^8 .
$$

Two vertices of the same type are not adjacent, so a clique has at most three vertices. There are
triangles, so $\omega=3$.

### Step 6. The densities

From $\tau=T/\binom n3$ and $\varepsilon=E/\binom n2$ we get
$\tau/\varepsilon=\frac{3T}{(n-2)E}=\frac{q}{n-2}=\frac q{3q^5-2}$. Also $\kappa=3/n=q^{-5}$. This proves
Theorem 1.

*Corollary 2.* The average edge lies in $3T/E=q$ triangles. If (1) were true, (2) would give $q<9$.

*Corollary 3.* We have $\tau/\varepsilon>\frac{q}{3q^5}=\frac13q^{-4}=\frac13\kappa^{4/5}$. This also
equals $\frac q3\kappa$, so any odd prime $q>3C$ gives $\tau>C\kappa\varepsilon$. If $\alpha>\frac45$, then
$\kappa^{4/5}/\kappa^{\alpha}$ grows without limit as $q$ grows, because $\kappa=q^{-5}$ tends to $0$. So
no constant can work for $\kappa^\alpha$. $\square$

## 6. The numbers for $q=11$

For clique number three the bound (1) allows fewer than nine triangles on an average edge. Here every
edge has eleven. The
ratio of $\tau$ to the right side of (1) is about $1.2222$. For $q=3,5,7$ the ratio is about
$0.337$, $0.556$ and $0.778$, so these graphs satisfy (1). For $q=9$ it is about $1.00005$, and for
$q=13$ about $1.444$.

| Quantity | Exact value | Approximately |
|---|---|---|
| vertices $n=3\cdot11^5$ | $483153$ | |
| neighbours of each vertex, $2\cdot11^2$ | $242$ | |
| edges $E=3\cdot11^7$ | $58461513$ | |
| triangles $T=11^8$ | $214358881$ | |
| triangles on each edge | $11$ | |
| clique number $\omega$ | $3$ | |
| $\kappa$ | $1/161051$ | $6.2092\cdot10^{-6}$ |
| $\varepsilon$ | $242/483152$ | $5.0088\cdot10^{-4}$ |
| $\tau$ | $\frac{11}{483151}\,\varepsilon$ | $1.1404\cdot10^{-8}$ |
| right side of (1) | | $9.3301\cdot10^{-9}$ |

## 7. Where the construction comes from

The negative answer was within reach before the question was asked. Januszkiewicz and Świątkowski [6, Theorem H, p. 5, and Proposition 19.1, p. 77] prove the following. Prescribe a finite group for each side of a triangle, and an integer $k\ge6$. Then there is a finite complex made of copies of the triangle that is $k$-large, in which the triangles on an edge correspond to the elements of the group prescribed for that side (by the definition of the complex on p. 69). For $k\ge6$, being $k$-large means that all cliques of the graph are faces and that no induced cycle has length from four to $k-1$ [6, Fact 1.2]. Take three groups of order $m$. The graph of the complex has clique number three, no induced four-cycle and exactly $m$ triangles on each edge. By (2) it violates (1) for every $m\ge9$, and as $m$ grows it rules out every bound $\tau\le C\kappa\varepsilon$. The theorem gives no explicit graph and no bound for the number of vertices.

A second way leads through buildings, and our construction started from there.

A *triangle building* of order $q$ is an infinite complex made of triangles. Every edge lies in $q+1$
triangles, no four vertices are pairwise adjacent, and around each vertex one sees the incidence graph
of points and lines of a projective plane, which has no cycle shorter than six. Complexes that are
simply connected and have this kind of local structure are called *systolic*, and in them every cycle
of length four or five has a diagonal [4, Section 2]. So a triangle building has clique number three,
no induced four-cycle and $q+1$ triangles on each edge.

The building is infinite, but finite versions are known. For every prime power $q$, Lubotzky,
Samuels and Vishne [7] give explicit finite quotients of such buildings. Lubotzky and Meshulam [8,
Proposition 3.3] show that these can be chosen so that every nontrivial element of the group moves
each vertex as far as we like. Once this distance is at least six, a theorem of Januszkiewicz and
Świątkowski [6, Corollary 1.5] says that the finite complex has no induced cycle of length four or
five either, and that its triangles are exactly the triangles of its graph. This graph has clique
number three and $q+1$ triangles on each edge. By (2) it violates (1) for every $q\ge8$, and as $q$
grows it rules out every bound $\tau\le C\kappa\varepsilon$.

So the negative answer to Question 4 follows in a few lines from results published by 2007, in two ways. We did not find this consequence stated anywhere. Fløystad and Holmsen cite an earlier paper of Januszkiewicz and Świątkowski (2003) and remark that its constructions give no explicit graph on which (1) could be tested. They mention neither the theorem of 2006 nor buildings. The proof in Section 5
does not use any of this. It is elementary and gives much smaller graphs than these general results
promise.

To get small explicit graphs we used matrices instead. Take $3\times3$ matrices with ones on the diagonal
and one further entry, either $x$ in position $(1,2)$, or $x$ in position $(2,3)$, or $xt$ in position
$(3,1)$, where $x\in F$ and $t$ is a formal variable. Any two of the three kinds generate a finite group of
triangular shape, a *unipotent* group, and cosets of these three groups can serve as vertices of three
types. This choice of matrices is an example of Grave de Peralta and Valentiner-Branth [9, Section 5.3], who
build high-dimensional expanders from finite quotients of the group that the matrices generate. Kaufman and
Oppenheim [5] used a similar family before them. We found no statement about induced four-cycles in these papers.

But finite quotients of the group in [9, Section 5.3] also give graphs that answer Question 4. These quotients are not in [9], where Section 5.3 works modulo irreducible polynomials.
Review sessions of this project found them, and we include the proofs.

Let $E_{ij}$ be the matrix with a single $1$ in position $(i,j)$, and let $K$ be the group generated by the three kinds of matrices, now over any finite field with $q$ elements. Any two kinds generate
one of the groups of order $q^3$
$$
\begin{aligned}
H_a&=\{1+xE_{12}+yE_{23}+zE_{13}\},\\
H_b&=\{1+xE_{12}+utE_{31}+vtE_{32}\},\\
H_c&=\{1+yE_{23}+wtE_{31}+dtE_{21}\}.
\end{aligned}
$$
Give $t^kE_{ij}$ the height $3k+j-i$. Heights add up in products, and the elements of the three groups have terms of height at most $2$ besides $1$. Let $N$ be the normal subgroup of all $g\in K$ for which $g-1$ has only
terms of height at least $5$. The heights $1,2,3,4$ contribute $3,3,2,3$ dimensions (two for height $3$, because the determinant is $1$), and commutators of the generators give all of them. The lowest term of the commutator of $1+X$ and $1+Y$ is $[X,Y]=XY-YX$ if this is not $0$. In every characteristic $[E_{12},E_{23}]=E_{13}$, $[E_{23},tE_{31}]=tE_{21}$, $[tE_{31},E_{12}]=tE_{32}$, then $[E_{12},tE_{21}]=t(E_{11}-E_{22})=D$ and $[E_{23},tE_{32}]=t(E_{22}-E_{33})=D'$, and $[E_{12},D']=tE_{12}$, $[E_{23},D]=tE_{23}$, $[tE_{31},D]=t^2E_{31}$. So $K/N$ has $q^{11}$
elements. Take the left cosets of $H_a,H_b,H_c$ in $K/N$ as vertices of three types, and join two of different type if they have a common element. This graph has $3q^{11}/q^3=3q^8$ vertices, and no clique has more than three.

*No induced four-cycle.* Let $x_1,x_2,x_3,x_4$ be a four-cycle and choose $c_i\in x_i\cap x_{i+1}$ and $c_4\in x_4\cap x_1$. Then $c_1=c_4h_1$, $c_2=c_1h_2$, $c_3=c_2h_3$, $c_4=c_3h_4$, where $h_i$ lies in the group of $x_i$. So
$h_1h_2=h_4^{-1}h_3^{-1}$ in $K/N$. Both sides have only terms of height at most $4$, so the equation holds for the matrices themselves. Conjugation by $E_{12}+E_{23}+tE_{31}$ keeps heights and permutes the three types cyclically.
Adjacent vertices have different types and there are only three types, so two opposite vertices have the same type. If all three types occur, permute the types cyclically so that this pair has type $a$. Call it $x_1,x_3$, and let $x_2$ be the vertex of type $b$ and $x_4$ the one of type $c$. If only two types occur, one follows the other in the cyclic order $a,b,c$. Permute the types cyclically so that they are $a$ and $b$, and let $x_1,x_3$ be the pair of type $a$. In both cases $x_1$ and $x_3$ have type $a$ and $x_2$ has type $b$. Write $h_1=1+xE_{12}+yE_{23}+zE_{13}$ and
$h_2=1+x'E_{12}+utE_{31}+vtE_{32}$. The product $h_1h_2$ has the entries $1+zut$, $x+x'+zvt$, $yut$, $1+yvt$ in the positions $(1,1)$, $(1,2)$, $(2,1)$, $(2,2)$. If $u=v=0$, then $h_2\in H_a$ and $x_1=x_3$. So let $u$ or $v$ be nonzero. The product of an
element of $H_b$ or $H_c$ and one of $H_a$ has no $t$ in the positions $(1,1)$ and $(1,2)$, so $zu=zv=0$ and $z=0$. If $x_4$ has type $b$, there is also no $t$ in the positions $(2,1)$ and $(2,2)$. Then $y=0$, so $h_1\in H_b$ and $x_2=x_4$. If $x_4$ has type $c$, then
$h_1=(1+yE_{23})(1+xE_{12})$, and $c_4(1+yE_{23})$ lies in $x_4$ and in $x_2$. So $x_2$ and $x_4$ are joined.

*Triangles.* If cosets $x_1,x_2,x_3$ of types $a,b,c$ meet in pairs, then in the same way $h_1h_2=h_3^{-1}\in H_c$. The entry in position $(1,3)$ gives $z=0$, and $c_3(1+yE_{23})$ with $c_3\in x_3\cap x_1$ is a common element of the three cosets. They have no second one, because $H_a\cap H_b\cap H_c=\{1\}$. Two
cosets that meet have $q$ elements in common. So every edge lies in exactly $q$ triangles.

Hence $\kappa=q^{-8}$ and $\tau/\varepsilon=q/(3q^8-2)>\kappa^{7/8}/3$. This excludes every exponent $\alpha>\frac78$ in Corollary 3.

*Smaller quotients.* For $X$ with only terms of height $4$ let $f(X)$ be the sum of its coefficients at $tE_{12}$, $tE_{23}$ and $t^2E_{31}$. The elements $1+X$ with $f(X)=0$ form a central
subgroup of $K/N$ with $q^2$ elements. Divide by it and take cosets as before. This gives $3q^9/q^3=3q^6$ vertices. Elements of the three groups have no terms above height $2$, and the step on
triangles compares only the position $(1,3)$, of height $2$. So every edge still lies in exactly $q$ triangles.

For a four-cycle, $h_1h_2$ and $h_4^{-1}h_3^{-1}$ now agree at the heights $1,2,3$, and their parts of height $4$ have the same $f$. The cyclic conjugation keeps $f$, so we may rename as before. Let $u$ or $v$ be nonzero.
If $x_4$ has type $b$, the positions $(1,1)$, $(2,1)$, $(2,2)$ give $zu=yu=yv=0$, so $y=0$. The only term of height $4$ in $h_1h_2$ is $zvtE_{12}$, and $h_4^{-1}h_3^{-1}$ has none. So $zv=0$ and $z=0$. Then $h_1\in H_b$ and $x_2=x_4$.
If $x_4$ has type $c$, write $h_4^{-1}=1+y'E_{23}+wtE_{31}+dtE_{21}$ and $h_3^{-1}=1+x''E_{12}+y''E_{23}+z''E_{13}$. The positions $(3,1)$ and $(3,2)$ give $u=w$ and $v=wx''$. So $u\ne0$, and $zu=0$ gives $z=0$. As before, $x_2$ and $x_4$ are joined.
Hence $\kappa=q^{-6}$ and $\tau/\varepsilon=q/(3q^6-2)>\kappa^{5/6}/3$ for every prime power $q$.

*Powers of 3.* If $q$ is a power of $3$, the identity matrix has trace $0$, and the elements $1+st\cdot1+X$ with $s\in F$ and $f(X)=0$ form a central subgroup of $K/N$ with $q^3$ elements. Dividing by it gives $3q^8/q^3=3q^5$ vertices, as many as $G_q$ has.
In a four-cycle the coefficients of $t$ in the positions $(1,1)$, $(2,2)$, $(3,3)$ of the two sides may now differ by a common $s$. If $x_4$ has type $b$, then $zu=yv=s$ and $yu=0$, so $s=0$. If $x_4$ has type $c$, the positions $(2,1)$, $(3,1)$, $(3,2)$
give $d=yu$ and $v=ux''$, and $(2,2)$ gives $yv=dx''+s$, so $s=0$. The rest is as above. So quotients of this group also exclude every exponent $\alpha>\frac45$. The graphs $G_q$ reach the same size for every odd prime power $q$.

Working only up to a bounded degree in $t$ suggested the first two equations of (3) and a short list
of candidates for the third. A small computer search over these candidates found combinations that work, and
the proof in Section 5 was then written for one of them. We do not claim that $G_q$ is itself a quotient of a
building, and the proof in Section 5 does not use any of this.

## 8. Further remarks

*Everything in this section is proved or argued in writing only. Lean does not check it.*

**The topological condition cannot be relaxed by one step.** The *clique complex* of a graph has the
cliques as its faces. It is *$d$-Leray* over a field if neither the complex nor any of its induced
subcomplexes has nonzero reduced homology in dimension $d$ or higher. The clique complex of $G_q$ has
no faces of dimension above $2$, since $\omega=3$. So it is 3-Leray over every field. For $q\ge9$ it
violates (1), so by the theorem of Fløystad and Holmsen it cannot be 2-Leray. Hence "2-Leray" cannot be
replaced by "3-Leray" in their theorem.

For $q\ge5$ one can see directly that $G_q$ is not 2-Leray. As there are no faces of dimension $3$, the
second homology is the kernel of a linear map from a space of dimension $T$ to one of dimension $E$. Its
dimension is at least $T-E=q^8-3q^7>0$.

For $C_4$-free graphs whose clique complex is 3-Leray, Fløystad and Holmsen state a weaker bound in the last section of [1]. As $\kappa$
tends to $0$ it reads $\tau\le(\frac3{10}+o(1))\,\varepsilon$. The graphs $G_q$ satisfy it easily.

**What the right order might be.** For every $C_4$-free graph,

$$
\tau\ \le\ 2\,\kappa^{1/2}\,\varepsilon\cdot\frac n{n-2}. \qquad (\ast)
$$

This follows from a theorem of Holmsen [2, Theorem 1.1], which sharpens one of Gyárfás, Hubenko and
Solymosi [3]. It says that a $C_4$-free graph on $d\ge2$ vertices with edge density $\delta$ has a clique
with at least $(1-\sqrt{1-\delta})^2d$ vertices, and this is at least $\delta^2d/4$. Apply it to the
graph formed by the $d$ neighbours of a vertex $x$. We get $\delta\le2\sqrt{\omega/d}$, so there are at
most $\delta d^2/2\le\sqrt{\omega}\,d^{3/2}\le\sqrt{\omega n}\,d$ edges between neighbours of $x$. This
also holds if $d\le1$. The number of edges between neighbours of $x$ is the number of triangles that
contain $x$. Adding over all $x$ gives $3T\le\sqrt{\omega n}\cdot2E$, and with
$\tau/\varepsilon=\frac{3T}{(n-2)E}$ this is $(\ast)$.

Consider the exponents $\alpha$ for which some bound $\tau\le C\kappa^\alpha\varepsilon$ holds for all
$C_4$-free graphs. By $(\ast)$ the exponent $\frac12$ is one of them, and by Corollary 3 none is larger than
$\frac45$. We do not know the largest one.

For graphs of bounded clique number more is known. In a $C_4$-free graph two non-adjacent vertices
have at most $\omega-1$ common neighbours, because these form a clique. Fox, Roughgarden, Seshadhri,
Wei and Wein [10, Theorem D.1] show that such graphs have $O(n^{3/2})$ edges and $O(n^{7/4})$
triangles when $\omega$ is fixed. Illingworth [11, Theorem 17] proves the weaker bound
$O(n^{27/14})$ under similar hypotheses. The graphs $G_q$ have $(n/3)^{8/5}$ triangles. So for
clique number three the best exponent of $n$ lies between $\frac85$ and $\frac74$.

**Maximal cliques.** A graph is called *$c$-closed* if any two non-adjacent vertices have fewer than
$c$ common neighbours. Fox and coauthors [10] ask how many maximal cliques such a graph can have.
For $c=3$ their Theorem 1.4 gives an upper bound of order $n^{7/4}$, and they give examples of order
$n^{3/2}$. (The sentence after that theorem in the arXiv version lists $n^{3/2}$ as the upper bound
for 3-closed graphs. This is the value of the formula in the theorem for $c=2$.) The graph $G_q$ is
3-closed: by Step 1 two vertices of the same type have at most one common neighbour of each other
type, and by Step 4 two non-adjacent vertices of different types have at most one common neighbour,
because two of them would both have the third type and complete an induced four-cycle. Each triangle
is a maximal clique, so $G_q$ has $(n/3)^{8/5}$ of them. We found no earlier example above
$n^{3/2}$.

**Failure at a fixed positive density.** In the family $G_q$ both $\kappa$ and $\varepsilon$ tend to
$0$. This is not essential. Replace each vertex of $G_7$ by $s$ pairwise adjacent copies, and join copies
of adjacent vertices. This creates no induced four-cycle. Two copies of one vertex are adjacent and
have the same other neighbours, whereas two adjacent vertices of an induced four-cycle never have the
same other neighbours. So an induced four-cycle would use copies of four different vertices, and these
would form one in $G_7$. Gyárfás, Hubenko and Solymosi [3, Construction 1] use the same device for graphs
with no four-cycle at all. The clique number becomes $3s$, so $\kappa=7^{-5}$ does not change. An exact
computation shows that (1) fails for every $s\ge4$. The case $s=4$ has $201684$ vertices. As $s$ grows,
$\varepsilon$ tends to $99/50421\approx0.00196$.

**Gluing along a clique.** Fløystad and Holmsen also say that they do not know whether (1) survives when a
graph that satisfies it is glued along a clique to an arbitrary $C_4$-free graph. Read literally, the answer
is no, for a trivial reason. A single triangle satisfies (1), with equality. Glue it along all three
vertices to a triangle of $G_{11}$, and the result is $G_{11}$. If both graphs are required to satisfy (1),
we have no answer.

**The bound for cliques.** The main use of (1) in [1] is a lower bound for $\kappa$ in terms of
$\varepsilon$ when the clique complex is 2-Leray. We do not refute that lower bound for general
$C_4$-free graphs, and the graphs $G_q$ satisfy it. What fails is one route to it, namely (1) for
all $C_4$-free graphs.

## 9. What Lean checks

The Lean 4 proof covers the following. The line numbers are in the theorem table of this study.

- The graph of Section 3 over any finite field in which $2\ne0$: no induced four-cycle, clique number
  $3$, and the exact numbers of vertices, edges and triangles.
- The steps behind it: Step 1, Step 2 in the form in which it is used, Step 3 and Step 4.
- The formulas for $\kappa$ and $\tau$ in Theorem 1.
- Corollary 2 for every finite field with $2\ne0$ and at least nine elements, and the case $q=11$ with
  $483153$ vertices.
- Corollary 3: for every constant $C$ a graph with $\tau>C\kappa\varepsilon$, and graphs with $\kappa$ as
  small as we like and $\kappa^4\varepsilon^5<243\,\tau^5$, which is $\tau>\frac13\kappa^{4/5}\varepsilon$
  without roots.

Written only: inequality (2), the statement that every single edge lies in exactly $q$ triangles (Lean
checks the total), the existence of a field with $q$ elements for each odd prime power (a standard fact;
Lean uses the prime fields), the second sentence of Corollary 3 for every $G_q$ (Lean has it for arbitrarily large primes $q$), the last sentence of Corollary 3, Section 7 with the argument from known
theorems, and Section 8. The program `tests/check.py` checks the numbers in Sections 4 and 6, the closing
identity, and the claim about $s\ge4$ in exact arithmetic. It also checks for small $q$ that $G_q$ is
3-closed.

## 10. Prior work and credit

The bound (1), its proof for 2-Leray clique complexes and the question are due to Fløystad and Holmsen [1].
The estimate $(\ast)$ in Section 8 is a short consequence of the theorem of Holmsen [2], which improves a
theorem of Gyárfás, Hubenko and Solymosi [3]. Theorem 1 of [3] says that a $C_4$-free graph with average
degree $a$ has $\omega\ge a^2/(10n)$. Buildings are classical. Systolic complexes were introduced by Januszkiewicz and Świątkowski [6] and
independently by Haglund, and their graphs were studied earlier by Chepoi and others as bridged graphs. We take this
history from [4], which is also our source for the facts about systolic complexes quoted in Section 7. The negative answer to Question 4 follows from Theorem H of [6] alone, as Section 7 explains. Theorem H is proved in Section 19 of [6], and the authors say there on page 7 that Haglund independently obtained roughly the results of Sections 1 to 8 and 17 to 19. Part of that work is in a preprint of 2003, *Complexes simpliciaux hyperboliques de grande dimension*. We read only parts of it. Its Lemma 1.5 and Corollary 2.7.6 give Corollary 1.5 of [6] for finite complexes and $k=6$, which is the case that Section 7 uses. The preprint leaves constructions with finite groups to a later article. The explicit finite quotients of buildings are from Lubotzky, Samuels and
Vishne [7], who build on a lattice of Cartwright and Steger. Together with [8] these results imply the same answer once more. Complexes
of cosets of unipotent matrix groups are used in [5] and [9] to construct high-dimensional expanders.

We found no earlier paper that answers Question 4. What we did not find in any form is the family $G_q$ with its elementary proof. The exponent $\frac45$ also follows from quotients of the group in [9], as Section 7 shows. We found neither these quotients nor the exponent stated elsewhere. Novelty is not established.

## 11. Limits

- The counterexamples have small densities. We do not know whether (1) can fail when $\kappa$ is not
  small, say $\kappa\ge\frac1{10}$.
- We do not know the smallest counterexample. We make no claim that $177147$ vertices are needed.
- Theorem 2 of [1], for 2-Leray clique complexes, is not affected.
- We compared our statements with version 1 of [1], the only version that arXiv listed on 25 December 2026.

## 12. References

[1] G. Fløystad and A. F. Holmsen. *Clique number and triangle densities in $C_4$-free graphs.*
[arXiv:2608.19686v1](https://arxiv.org/abs/2608.19686v1), 2026.

[2] A. F. Holmsen. *Large cliques in hypergraphs with forbidden substructures.* Combinatorica 40 (2020),
527–537. [arXiv:1903.00245](https://arxiv.org/abs/1903.00245).

[3] A. Gyárfás, A. Hubenko and J. Solymosi. *Large cliques in $C_4$-free graphs.* Combinatorica 22 (2002),
269–274. [doi:10.1007/s004930200012](https://doi.org/10.1007/s004930200012).

[4] P. Przytycki and P. Schwer. *Systolizing buildings.* Groups, Geometry, and Dynamics 10 (2016),
241–277. [arXiv:1310.5525](https://arxiv.org/abs/1310.5525).

[5] T. Kaufman and I. Oppenheim. *High dimensional expanders and coset geometries.* European Journal of
Combinatorics 111 (2023), 103696. [arXiv:1710.05304](https://arxiv.org/abs/1710.05304).

[6] T. Januszkiewicz and J. Świątkowski. *Simplicial nonpositive curvature.* Publ. Math. IHÉS 104 (2006),
1–85. [doi:10.1007/s10240-006-0038-5](https://doi.org/10.1007/s10240-006-0038-5).

[7] A. Lubotzky, B. Samuels and U. Vishne. *Explicit constructions of Ramanujan complexes of type $\tilde
A_d$.* European J. Combin. 26 (2005), 965–993. [arXiv:math/0406217](https://arxiv.org/abs/math/0406217).

[8] A. Lubotzky and R. Meshulam. *A Moore bound for simplicial complexes.* Bull. London Math. Soc. 39 (2007),
353–358. [doi:10.1112/blms/bdm003](https://doi.org/10.1112/blms/bdm003).

[9] L. Grave de Peralta and I. Valentiner-Branth. *High-dimensional expanders from Kac–Moody–Steinberg
groups.* European J. Combin. 126 (2025), 104131. [arXiv:2401.05197](https://arxiv.org/abs/2401.05197).

[10] J. Fox, T. Roughgarden, C. Seshadhri, F. Wei and N. Wein. *Finding cliques in social networks: a new
distribution-free model.* SIAM J. Comput. 49 (2020), 448–464. Theorem D.1 is in the arXiv version,
[arXiv:1804.07431](https://arxiv.org/abs/1804.07431).

[11] F. Illingworth. *Graphs with no induced $K_{2,t}$.* Electron. J. Combin. 28(1) (2021), P1.19.
[arXiv:1912.07970](https://arxiv.org/abs/1912.07970).
