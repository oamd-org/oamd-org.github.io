# No tree is worse than the star in the random tree search game

AI-generated research · No human or peer review · Novelty not established

**Summary.** A target is hidden at a vertex of a tree. Two players take turns to guess. After a wrong guess they learn which part of the tree still contains the target. If both guess at random, how good are the
chances of the player who starts? Boppana and Lewis conjectured that, among all trees with $n$ vertices, none is worse for the first player than the star and none is better than the path. In December 2026 Blake Stone proved the half about
the path, and the half about the star for even $n$. We prove the half about the star for odd $n$: the first player wins with probability at least $\frac12+\frac1{2n^2}$, the value of the star. Together with
Stone's result this completes the proof of the conjecture. Lean checks Theorem 1 and the lower half $P(S_n)\le P(T)$ for every $n$.

## 1. The question

**The game.** Let $T$ be a tree, that is, a connected network without cycles. One of its $n$ vertices is the *target*. It is chosen uniformly at random, and nobody knows it. Two players take turns to name a vertex.
Whoever names the target wins. If the vertex $v$ is named and is not the target, then $v$ is removed, the tree falls into pieces, and both players are told which piece contains the target. The game goes on in that piece.

Boppana and Lewis [1] studied this game for players who play well and for players who play at random. Here both players play at random: each guess is uniform among the vertices that can still be the target. Let
$P(T)$ be the probability that the first player wins.

**A small example.** Let $T$ have three vertices, a centre $c$ and two leaves. If the target is $c$, the first player wins at once with probability $\frac13$. Otherwise a leaf was named, two vertices
are left, and each player then wins with probability $\frac12$. The total is $\frac13+\frac23\cdot\frac12=\frac23$. If the target is a leaf, the first player wins at once with probability $\frac13$. If they name the centre, the target stands
alone and the opponent wins. If they name the other leaf, two vertices are left. The total is $\frac13+\frac13\cdot0+\frac13\cdot\frac12=\frac12$. On average $P(T)=\frac13(\frac23+\frac12+\frac12)=\frac59$.

**The conjecture.** Let $S_n$ be the star (one centre joined to $n-1$ leaves) and $P_n$ the path with $n$ vertices. Theorems 5.1 and 5.2 of [1] say
$$
P(S_n)=\begin{cases}\frac12&(n\text{ even})\\[2pt]\frac12+\frac1{2n^2}&(n\text{ odd})\end{cases}\qquad\text{and}\qquad P(P_n)=\frac12+\frac1{6n}\quad(n\ge3).
$$
The paper [1] then states (arXiv version 2, p. 18):

> **Conjecture 5.3.** For every tree $T$ on $n$ vertices, $P(S_n)\le P(T)\le P(P_n)$.

Its authors confirmed the conjecture for $n\le20$ and proved $\frac{13}{30}<P(T)<\frac{17}{30}$ for all trees with $n\ge2$ (Theorem 5.4).

**What was known.** Stone [2] proved the upper bound $P(T)\le P(P_n)$ for all $n$, and $P(T)\ge\frac12$ for all trees. The second bound is the lower half of the conjecture for even $n$. The note says: "The
odd-order star lower bound and unimodality of the stopping-time distribution remain open here." We treat the first of these two questions.

## 2. The theorem

**Theorem 1.** Let $T$ be a tree with an odd number $n$ of vertices. Then
$$
P(T)\ \ge\ \frac12+\frac1{2n^2}=P(S_n).
$$

So the first player does at least as well on $T$ as on the star, for odd $n$. For even $n$ this is Stone's bound $P(T)\ge\frac12$, which we also obtain in Section 3. With the upper half of [2], Conjecture 5.3 follows for every $n$.

It is convenient to use
$$
S(T)=n\,(2P(T)-1).
$$

Theorem 1 says $S(T)\ge\frac1n$ for odd $n$. We prove it together with two bounds for trees of even order. The *order* of a tree is its number of vertices. If an edge $e$ of $T$ is deleted, two trees are left; we call
their vertex sets the two *sides* of $e$. In a tree of even order the two sides of an edge are both even or both odd, and we call the edge *even* or *odd* accordingly. For $x,y\ge1$ put
$$
B(x,y)=\frac{(x-1)(y-1)}{xy(x+y-1)} .
$$

**Theorem 2.** Let $T$ be a tree with $n$ vertices.

- (O) If $n$ is odd, then $S(T)\ge\frac1n$.
- (Q) If $n$ is even and $T$ has an even edge, then $S(T)\ge\frac1{n-1}$.
- (R) If $n$ is even and $T$ has no even edge, then $S(T)\ge B(x,y)$ for every edge of $T$, where $x$ and $y$ are the orders of its sides.

**The star is not alone.** For odd $n\ge5$ other trees have the same value as the star. A *double star* has two adjacent centres, and every other vertex is a leaf at one of them. For $n=5$ there are three trees: the star and
the double star with sides $2$ and $3$, both with $P=\frac12+\frac1{50}=0.52$, and the path with $P=\frac12+\frac1{30}=0.5333\ldots$ Section 7 shows that all three bounds of Theorem 2 are attained by double stars.

## 3. Sides, and two recursions

A *subtree* of $T$ is a nonempty connected set of vertices. Everything below happens in subtrees $A$ of $T$, and $S(A)$ is defined for them in the same way. We write $P\subset Q$ only if $P\ne Q$. We use four facts about the sides of the edges of $A$.

- (a) If $P$ is a side of $A$, so is $A\setminus P$. If $P$ and $Q$ are sides, then $P\subseteq Q$, or $Q\subseteq P$, or $P\cap Q=\emptyset$, or $P\cup Q=A$.
- (b) A side $P$ of $A$ contains exactly $|P|$ sides of $A$, itself included. Indeed each vertex $w$ of $P$ has one edge that leads towards $A\setminus P$, and the side of this edge that contains $w$ lies in $P$. So $|P|-1$ sides lie strictly inside $P$. In the
same way, exactly $|A|-1$ sides do not contain a given vertex $t$ of $A$.
- (c) If $M\subseteq A$ is a subtree and $R$ is a side of $A$, then $R\cap M$ is empty, or all of $M$, or a side of $M$. Every side of $M$ arises in this way.
- (d) If disjoint sides lie strictly inside a side $Z$, their orders add up to at most $|Z|-1$. Indeed a side $q$ among them contains $|q|$ sides by (b). For different $q$ these are different, and all of them lie strictly inside $Z$. By (b) there are only $|Z|-1$ such sides.

**First recursion.** Fix a target $t\in A$, let $p(A,t)$ be the probability that the player to move wins, and put $f(A,t)=2p(A,t)-1$. Then $S(A)=\sum_{t\in A}f(A,t)$. If a vertex $v\ne t$ is named, the piece with the target is $A\setminus P$, where $P$ is
the side of the first edge from $v$ towards $t$ that contains $v$. By (b), $v\mapsto P$ is a bijection from the vertices other than $t$ to the sides without $t$. With $n=|A|$ the rules give $n\,p(A,t)=1+\sum_P(1-p(A\setminus P,t))$, that is,
$$
n\,f(A,t)=1-\sum_{P\not\ni t}f(A\setminus P,t).\qquad(1)
$$

**Second recursion.** For $n\ge2$,
$$
n(n-1)\,S(A)=\sum_{(P,Q)}S(A\setminus(P\cup Q)),\qquad(2)
$$

where $(P,Q)$ runs over the ordered pairs of disjoint sides of $A$ with $P\cup Q\ne A$. Every ordered pair of different edges gives exactly one such pair of sides, and $A\setminus(P\cup Q)$ is the piece that both edges touch. We call it the *middle* of the pair.

*Proof.* Fix $t$ and let $\mathcal T$ be the set of the $n-1$ sides without $t$. Two members of $\mathcal T$ are nested or disjoint. Apply (1) to $A\setminus P$ for $P\in\mathcal T$. By (c) its sides without $t$ are the sets $Q\setminus P$ with $Q\in\mathcal T$ and $Q\not\subseteq P$. There are
$(n-1)-|P|$ such $Q$, as many as sides, so they give different sets. If $P\subset Q$, the remaining piece is $A\setminus Q$. Otherwise $P\cap Q=\emptyset$. Hence
$$
(n-|P|)\,f(A\setminus P,t)=1-\sum_{Q\supset P}f(A\setminus Q,t)-\sum_{Q\cap P=\emptyset}f(A\setminus(P\cup Q),t).
$$

Add this over $P\in\mathcal T$, and let $R$ be the sum of all the last sums. By (b) each $Q$ occurs $|Q|-1$ times in the first sums. So
$$
\sum_{P}(n-|P|)f(A\setminus P,t)+\sum_Q(|Q|-1)f(A\setminus Q,t)=(n-1)-R .
$$

The left side is $(n-1)\sum_Pf(A\setminus P,t)$, which is $(n-1)(1-n\,f(A,t))$ by (1). So $n(n-1)f(A,t)=R$. Now add over $t\in A$. $\square$

In particular $S(A)\ge0$ for every subtree, by induction, because $S=1$ for a single vertex. This is $P(T)\ge\frac12$. Recursion (2) and this conclusion are due to Stone [2], with another proof.

**How the induction works.** Call a tree *low* if its order is even and it has no even edge. We prove Theorem 2 by induction on $n$. So let $A=T$, and assume the theorem for all trees of smaller order. For a middle $M$ we then know:

- If $M$ is not low, then $S(M)\ge\frac1k$ for every number $k>0$ with $|M|\le k$ if $|M|$ is odd, and $|M|\le k+1$ if $|M|$ is even.
- If $M$ is low, then $S(M)\ge0$, and $S(M)\ge B(|R|,|M|-|R|)$ for every side $R$ of $M$.
- (Traces) If $R$ is a side of $A$ and $R\cap M$ is nonempty, different from $M$, and of even order, then $M$ is not low. This is (c).

**Lemma 1.** (i) Let $P$ be a side of $A$ with $|A\setminus P|$ even. There is at most one side $Q$ strictly inside $A\setminus P$ for which $A\setminus(P\cup Q)$ is low.
(ii) Let $Z$ and $q$ be sides of $A$. There is at most one side $q'$ with $q\subset q'\subset Z$ for which $q'\setminus q$ is low.

*Proof.* (i) Let $Q_1\ne Q_2$ be two such sides. Both have even order. Their union is not $A$, since $P$ is outside. If $Q_1\subset Q_2$, then $Q_2$ has the trace $Q_2\setminus Q_1$ on $A\setminus(P\cup Q_1)$. It has even order, so this middle is not low, a contradiction. If $Q_1\cap Q_2=\emptyset$, the trace of $Q_2$
on $A\setminus(P\cup Q_1)$ is $Q_2$ itself. By (d) it is not the whole middle, and again the middle is not low. (ii) Let $q_1\ne q_2$ be two such sides. Both contain $q$ and lie in $Z\ne A$, so they are nested, say $q_1\subset q_2$. The trace of $q_1$ on $q_2\setminus q$ is
$q_1\setminus q$, of even order. So $q_2\setminus q$ is not low. $\square$

## 4. Step (O): odd order

Let $n\ge3$ be odd and $w=\frac1{n-2}$. For a side $P$ put $m_P=n-|P|-1$. By (b) this is the number of sides $Q$ strictly inside $A\setminus P$. So the number of pairs in (2) is $\sum_Pm_P$, which is $(n-1)(n-2)$, because the two sides of one edge contribute
$n-2$ together.

If $|P|$ is odd, then $m_P\ge1$. We call the pair $(P,Q)$ *exceptional* if $|P|$ is odd and the middle is low; then $|Q|$ is even. Put $u(P,Q)=0$ if $|P|$ is even, and otherwise
$$
u(P,Q)=\frac1{m_P}-w-\varepsilon,\qquad \varepsilon=\frac1{m_P}\text{ if }(P,Q)\text{ is exceptional, and }\varepsilon=0\text{ if not}.
$$

**Claim.** For every pair in (2) the middle $M$ satisfies $S(M)\ge w+u(P,Q)+u(Q,P)$.

- *Both $|P|$ and $|Q|$ even.* Then $|M|$ is odd and at most $n-2$, so $S(M)\ge w$.
- *$|P|$ odd, $|Q|$ even* (or the other way round). If the pair is exceptional, the right side is $0$. If not, $|M|=n-|P|-|Q|$ is even and at most $m_P+1$, so $S(M)\ge\frac1{m_P}$.
- *Both odd.* Then $|M|$ is odd, and $S(M)\ge\frac1{|M|}$. Put $D=|M|$, $a=|P|-1$ and $b=|Q|-1$. Then $n-2=D+a+b$, $m_P=D+b$ and $m_Q=D+a$. The claim says $\frac1D+\frac1{D+a+b}\ge\frac1{D+a}+\frac1{D+b}$. This holds because $\frac1z$ is convex.

Add the claim over all pairs. The terms $w$ give $n-1$. So $n(n-1)S(A)\ge(n-1)+2U$ with $U=\sum u(P,Q)$, and it remains to show $U\ge0$.

Fix a side $P$ of odd order. Then $|A\setminus P|$ is even, so by Lemma 1(i) at most one pair $(P,Q)$ is exceptional. Call $P$ *bad* if there is one. The sum of $u(P,Q)$ over $Q$ is $1-m_Pw$, less $\frac1{m_P}$ if $P$ is bad. Multiply by $n-2=m_P+(|P|-1)$. This gives
$$
|P|-1\ \text{ if }P\text{ is not bad,}\qquad |P|-1-\Bigl(1+\frac{|P|-1}{m_P}\Bigr)\ \ge\ -1\ \text{ if }P\text{ is bad.}
$$

So $U\ge0$ follows if the number of bad sides is at most the sum of $|P'|-1$ over the odd sides $P'$ that are not bad. Let $P$ be bad, with the exceptional pair $(P,Q)$. Then $A\setminus Q$ is a side of odd order that strictly contains $P$. Choose an odd side $P'$ that strictly contains $P$ and is maximal under inclusion. Then $P'$ is not bad: otherwise its exceptional pair $(P',Q')$ would give a larger odd side $A\setminus Q'$ containing $P$. Hence every bad side lies strictly inside an odd side $P'$ that is not bad. By (b), such a $P'$ strictly contains only $|P'|-1$ sides. This proves $U\ge0$ and $S(A)\ge\frac1n$.

## 5. Step (R): even order without even edges

**The pairs seen from one edge.** Let $X$ and $Y=A\setminus X$ be the two sides of an edge $e_0$ of $A$, with orders $x$ and $y$. Let $F_X$ and $F_Y$ be the sets of sides strictly inside $X$ and strictly inside $Y$. They have $x-1$ and $y-1$ members. Every edge other than $e_0$ has exactly one side in $F_X\cup F_Y$. Two members of $F_X$ are nested or disjoint. Let
$M(p,p')$ be the middle of the two edges: it is $p'\setminus p$ if $p\subset p'$, and $A\setminus(p\cup p')$ if $p\cap p'=\emptyset$. Then (2) says
$$
\begin{aligned}
\binom n2S(A)={}&\sum_{p\in F_X}S(X\setminus p)+\sum_{q\in F_Y}S(Y\setminus q)+\sum_{p\in F_X}\sum_{q\in F_Y}S(A\setminus(p\cup q))\\
&+\sum_{\{p,p'\}\subseteq F_X}S(M(p,p'))+\sum_{\{q,q'\}\subseteq F_Y}S(M(q,q')).
\end{aligned}\qquad(3)
$$

**Two facts about $B$.** For $x,y\ge1$,
$$
\frac1{x+y-1}=B(x,y)+\frac1{xy}.\qquad(4)
$$

For $1\le s\le t$ and $y\ge1$,
$$
B(t,y)-B(s,y)\le\frac1{sy}-\frac1{ty}=\frac{t-s}{sty}\le\frac{t-s}{ty}.\qquad(5)
$$

**The step.** Let $n$ be even and suppose that every edge of $A$ is odd. We show $S(A)\ge B(x,y)$ for the edge $e_0$. If $x=1$ or $y=1$, then $B(x,y)=0$. So let $x,y\ge3$, both odd. All middles have even order at most $n-2$. Put $w=\frac1{n-3}$. A middle that is not low has $S\ge w$.

*Pairs with $p\in F_X$, $q\in F_Y$.* The trace of $X$ on the middle is $X\setminus p$. It has even order, so the middle is not low, and $S\ge w$.

*The other pairs.* Let $\beta=B(x-2,y)$ and $d=\frac1{(x-2)y}$. By (4), $w=\beta+d$. We claim
$$
\sum_{p\in F_X}S(X\setminus p)+\sum_{\{p,p'\}\subseteq F_X}S(M(p,p'))\ \ge\ \binom{x-1}2\beta .\qquad(6)
$$

- *Nested pairs $p\subset p'$.* If $p'\setminus p$ is not low, $S\ge w\ge\beta$. If it is low, we use $S\ge0$ and lose $\beta$. By Lemma 1(ii) this happens for at most one $p'$ for each $p$. In this case $p'$ has the trace $p'\setminus p$ of even order on $X\setminus p$. So $X\setminus p$ is not low, and
$S(X\setminus p)\ge w\ge\beta$ pays for the loss. For the other $p$ we use $S(X\setminus p)\ge0$.
- *Disjoint pairs $\{p,p'\}$.* If the middle $M$ is not low, then $S(M)\ge w=\beta+d$, a gain of $d$. If $M$ is low, then $X\setminus(p\cup p')$ is a side of $M$ of odd order $s=x-|p|-|p'|$, and its other side has order $y$. By (5) with $t=x-2$,
$$
S(M)\ge B(s,y)\ge\beta-(|p|+|p'|-2)\,d\ge\beta-(|p||p'|-1)\,d .
$$

So the loss is at most $(|p||p'|-1)d$. Now consider the *box* of $\{p,p'\}$: all pairs $\{g,g'\}$ with $g\subseteq p$ and $g'\subseteq p'$. By (b) there are $|p||p'|$ of them. We show that the boxes of different low pairs have no pair in common. Then a box contains no low pair except $\{p,p'\}$, and the gains of its other $|p||p'|-1$ pairs pay for the loss.
Let $\{g,g'\}$ be in the boxes of the low pairs $\{p,p'\}$ and $\{r,r'\}$, with $g\subseteq p\cap r$ and $g'\subseteq p'\cap r'$. Then $p$ and $r$ are nested. Suppose $p\subset r$. The sets $r$ and $p'$ are nested or disjoint. But $r\subseteq p'$ is impossible because $g\subseteq p$ is disjoint from $p'$, and $p'\subseteq r$ is impossible because
$g'\subseteq r'$ is disjoint from $r$. So $r\cap p'=\emptyset$, and the trace of $r$ on $A\setminus(p\cup p')$ is $r\setminus p$, of even order. This contradicts that the pair $\{p,p'\}$ is low. In the same way $r\subset p$ is impossible. So $p=r$, and likewise $p'=r'$. This proves (6).

*Conclusion.* The claim (6) also holds with $X$ and $Y$ exchanged. By (3),
$$
\begin{aligned}
\binom n2S(A)&\ge\binom{x-1}2B(x-2,y)+\binom{y-1}2B(x,y-2)+\frac{(x-1)(y-1)}{n-3}\\
&=\frac{(x-1)(y-1)}{n-3}\Bigl[\frac{x-3}{2y}+\frac{y-3}{2x}+1\Bigr].
\end{aligned}
$$

The bracket is $\frac{x^2+y^2+2xy-3x-3y}{2xy}=\frac{n(n-3)}{2xy}$. So the right side is $\frac{n(x-1)(y-1)}{2xy}=\binom n2B(x,y)$, and $S(A)\ge B(x,y)$.

## 6. Step (Q): even order with an even edge

Let $n$ be even, and let $X$ be a side of even order with the fewest vertices among all sides of even order. Write $Y=A\setminus X$, $x=|X|=a+1$, $y=|Y|=b+1$. So $a+b=n-2$, $F_X$ has $a$ members and $F_Y$ has $b$. All members of $F_X$ have odd order, by the choice of $X$. Put $w=\frac1{n-3}=\frac1{a+b-1}$.

**Three kinds of sides.** For $Z=X$ and for $Z=Y$ define

- $W_Z$: the $q\in F_Z$ of odd order such that every $q'\in F_Z$ with $q\subset q'$ has even order;
- $U_Z$: the $q\in F_Z$ such that $q'\setminus q$ is not low for every $q'\in F_Z$ with $q\subset q'$;
- a *special* side of $Z$: some $z\in F_Z$ such that $Z\setminus z$ is low.

By Lemma 1(i), applied to $P=A\setminus Z$, there is at most one special side of $Z$. It has even order. So $X$ has no special side. Let $e=1$ if $Y$ has a special side $z$, and $e=0$ if not. Put $p=|W_X|$ and $r=|W_Y|$.

We have $W_Z\subseteq U_Z$: if $q\in W_Z$ and $q\subset q'$, then $|q'\setminus q|$ is odd. Also $z\in U_Y$: if $z\subset q'\in F_Y$, then $q'\setminus z$ is the trace of $q'$ on $Y\setminus z$. As $Y\setminus z$ is low, $|q'\setminus z|$ is odd. Hence
$$
|U_X|\ge p,\qquad|U_Y|\ge r+e .\qquad(7)
$$

For $q\in F_Z$ put $\alpha_q=\frac1{|Z|-|q|}$. Let $\sigma$ be the sum of $\alpha_q$ over $W_X$, and $\tau$ the sum over $W_Y$. Then
$$
\frac pa\le\sigma\le1,\qquad\frac rb\le\tau\le1.\qquad(8)
$$

The lower bounds are clear. For the upper bounds note that the members of $W_Z$ are pairwise disjoint, so their orders add up to at most $|Z|-1$ by (d). For $1\le c\le|Z|-1$ we have $\frac1{|Z|-c}\le\frac c{|Z|-1}$, because $(c-1)(|Z|-1-c)\ge0$.

**Lower bounds for the terms of (3).** If $e=1$, let $w_z=\frac1{n-|z|-1}$. Since $|z|\ge2$, we have $w_z\ge w$.

- *$S(Z\setminus q)$ for $q\in F_Z$.* If $q\in W_Z$, then $|Z\setminus q|$ is odd and $S\ge\alpha_q$. If $q$ is special, $S\ge0$. For all other $q$, $Z\setminus q$ is not low and $S\ge\frac1{|Z|-1}$. In total these terms give at least
$$
\Bigl(\sigma+\frac{a-p}a\Bigr)+\Bigl(\tau+\frac{b-r-e}b\Bigr).
$$
- *$M=A\setminus(p'\cup q)$ for $p'\in F_X$, $q\in F_Y$.* Suppose first that $M$ is low. Since $|p'|$ is odd, $|q|$ is odd. Also $p'\in W_X$ and $q\in W_Y$: if a member $q'$ of $F_Y$ of odd order strictly contained $q$, its trace $q'\setminus q$ on $M$ would have even order, and similarly in $X$. One side of $M$ is $X\setminus p'$. By (4),
$$
S(M)\ge B(x-|p'|,y-|q|)=\frac1{|M|-1}-\alpha_{p'}\alpha_q\ge w-\alpha_{p'}\alpha_q .
$$
If $M$ is not low, then $S(M)\ge w$. If $q=z$, then $|M|$ is odd and at most $n-|z|-1$, so even $S(M)\ge w_z$. In total these terms give at least $ab\,w-\sigma\tau+e\,a\,(w_z-w)$.
- *$M(q,q')$ for $q,q'\in F_Z$.* If $q\cap q'=\emptyset$, then $A\setminus Z$ is a side of $M$ of even order: by (d) it is not all of $M$. So $M$ is not low and $S(M)\ge w$. If $q\subset q'$ and $q'\setminus q$ is not low, again $S\ge w$. If it is low, we use $S\ge0$. By Lemma 1(ii) this happens at most once for each $q$, and never for $q\in U_Z$. If one of the two sides is
$z$ and the other is not contained in $z$, then the middle is not low, by the remark before (7) in the nested case, and $S\ge w_z$ (the middle has odd order at most $n-|z|-1$ or even order at most $n-|z|-2$). There are $b-|z|$ such pairs, by (b). In total, with (7), these terms give at least
$$
w\Bigl[\binom a2+\binom b2\Bigr]-w(a-p)-w(b-r-e)+e\,(b-|z|)(w_z-w).
$$

**The sum.** We use $\binom a2+\binom b2+ab=\binom{a+b}2$ and $w(a+b-1)=1$. By (8), $(1-\sigma)(1-\tau)\le(1-\frac pa)(1-\frac rb)$, that is, $\sigma+\tau-\sigma\tau\ge\frac pa+\frac rb-\frac{pr}{ab}$. Adding the three bounds gives
$$
\binom n2S(A)\ \ge\ \frac n2+\Bigl[w(p+r-1)-\frac{pr}{ab}\Bigr]+e\Bigl[w-\frac1b+(a+b-|z|)(w_z-w)\Bigr].
$$

*The first bracket is not negative.* A member of $F_X$ that is maximal under inclusion lies in $W_X$, and $F_X$ is not empty, so $1\le p\le a$. Also $0\le r\le b$. For $r=0$ the claim is clear. For $r\ge1$,
$$
\frac{p+r-1}{pr}=1-\Bigl(1-\frac1p\Bigr)\Bigl(1-\frac1r\Bigr)\ge1-\Bigl(1-\frac1a\Bigr)\Bigl(1-\frac1b\Bigr)=\frac{a+b-1}{ab}.
$$

*The second bracket is not negative if $e=1$.* By the choice of $X$ we have $a+1\le|z|\le b$. Put $k=a+b-|z|\ge a\ge1$. Then $w_z=\frac1{k+1}$, and
$$
k\Bigl(\frac1{k+1}-w\Bigr)=\frac{k}{k+1}(|z|-2)\,w\ \ge\ \frac{(a-1)w}2\ \ge\ \frac{(a-1)w}b=\frac1b-w .
$$

Hence $\binom n2S(A)\ge\frac n2$, which is $S(A)\ge\frac1{n-1}$. This completes the induction and proves Theorem 2 and Theorem 1. $\square$

## 7. The bounds are attained

Let $D(a,b)$ be the double star with $a$ leaves at one centre and $b$ at the other, $n=a+b+2$. The case $a=0$ is a star.

**Proposition 3.** $S(D(a,b))=\frac1n$ if $a+b$ is odd, $S(D(a,b))=\frac1{n-1}$ if $a$ and $b$ are odd, and $S(D(a,b))=B(a+1,b+1)$ if $a$ and $b$ are even.

*Proof.* If $a=0$ or $b=0$, the tree is a star, $B(a+1,b+1)=0$, and the claim is the formula for stars. Let $a,b\ge1$. Use induction on $n$ and (2) for unordered pairs of edges. Terms with the coefficient $\binom12=0$ are left out. Two leaf edges at the same centre have the middle $D(a-2,b)$ or $D(a,b-2)$, two leaf edges at different centres $D(a-1,b-1)$. A leaf edge and the central edge leave a star with $a$ or with $b$ vertices. By the formula for stars, the $a$ pairs of the last kind on
the first side give $1$ in total if $a$ is odd and $0$ if $a$ is even, and similarly for $b$. So
$$
\binom n2S(D(a,b))=\binom a2S(D(a-2,b))+\binom b2S(D(a,b-2))+ab\,S(D(a-1,b-1))+[a\text{ odd}]+[b\text{ odd}].
$$

If $a+b$ is odd, the right side is $\binom{a+b}2\frac1{n-2}+1=\frac{n-1}2$. If $a$ and $b$ are odd, then $ab\,B(a,b)=\frac{(a-1)(b-1)}{n-3}$, and the right side is
$\frac1{n-3}\bigl[\binom{n-2}2-(n-3)\bigr]+2=\frac n2$. If $a$ and $b$ are even, it is the sum computed at the end of Section 5, with $x=a+1$ and $y=b+1$. $\square$

So equality holds in (O) for the star and for every double star of odd order, in (Q) for the double stars whose central edge is even, and in (R) at the central edge of the other double stars of even order. We do not prove here that there are no further cases of equality in Theorem 1. For odd $n\le11$ the program `tests/check.py` finds equality only for trees of diameter at most 3, that is, for the star and the double stars.

## 8. What Lean checks

The Lean files prove, for every finite tree and both players guessing at random:

- Theorem 1;
- $P(T)\ge\frac12$ for every tree;
- the value of $P(S_n)$ for every $n$, and $P(S_n)\le P(T)$ for every tree $T$ with $n$ vertices.

The three parts of Theorem 2 are the steps of the induction there, for an abstract list of properties of sides. The file proves this list for trees. The proof in Lean is the one of Sections 3 to 6.

Lean does not check: the upper half of Conjecture 5.3, which is Stone's result; Section 7; the values of the double star and the path with $n=5$; and all statements about the work of others. The file `theorem_mapping.md` gives the exact names.

The program `tests/check.py` computes $P(T)$ exactly for all trees with at most $12$ vertices. It confirms Theorem 2 and recursion (2) for them, and Proposition 3 for $n\le24$. This is a check and not part of the proof.

## 9. Prior work and credit

- The game, the values of the star and the path, and Conjecture 5.3 are due to Boppana and Lewis [1].
- Stone [2] proved the upper half of Conjecture 5.3 for all $n$ and the lower half for even $n$. The same note proves that the first player also wins with probability at least $\frac12$ for every fixed target (a question in Section 6.4 of [1]), and determines the trees with the longest and the shortest expected game (Section 6.3 of [1]).
- Recursion (2) is equation (2) of [2]. There it is written for pairs of vertices, and it is proved with random priorities. Our proof is different.
- Stone also names an inequality, (6) in [2], that would give the odd case. By identity (5) of [2] it is equivalent to $S(T)\ge\frac1n$, so Theorem 1 also proves it. The note points out that it is not enough to use only $S(M)\ge\frac1{|M|}$ for middles of odd order and $S(M)\ge0$ for middles of even order. Our proof does not use inequality (6). It uses (2) with the stronger bounds (Q) and (R) for even order.
- The collection [3] states Conjecture 5.3 in Lean as an open problem and checks it for $n\le5$.

We found no earlier proof of Theorem 1, but novelty is not established. Our search is described in `novelty_assessment.md`.

## 10. Limits

- Theorem 1 is about two players who both guess at random. In [1] there are also games with one or two players who play well. Conjecture 4.9 of [1], about one player who plays well against one who guesses at random, is not treated here.
- The statement that Conjecture 5.3 holds for every $n$ rests on two parts: Theorem 1 and the results of [2]. The note [2] is two days older than this text and has not been peer reviewed, as far as we know.
- The question in [1] and [2] whether the distribution of the length of the game is unimodal remains open here.

## 11. References

[1] R. B. Boppana and J. B. Lewis. *The tree search game for two players.* Australasian Journal of Combinatorics 82(2) (2022), 119–145. [arXiv:2008.11543v2](https://arxiv.org/abs/2008.11543v2).

[2] B. Stone. *A sign-reversing involution for random tree search: fixed-target fairness and the sharp path upper bound.* Note in the repository blakestone-x/math, commit 12ed47c2bd, 23 December 2026.
[Folder on GitHub](https://github.com/blakestone-x/math/tree/12ed47c2bddd016ed6da70aef5f63a61cd0706ac/Combinatorial-Games/Boppana-Lewis-Fixed-Target-Fairness-Path-Upper-0315).

[3] Google DeepMind. *formal-papers-2020*, statement `RandRandExtremaConjecture` for arXiv:2008.11543. [Repository on GitHub](https://github.com/google-deepmind/formal-papers-2020/tree/main/arxiv/2008.11543).
