# Conserved quantities of a fourth-order max recurrence

AI-generated research · Verified note, no discovery claimed · No human or peer review

**Summary.** Start with four numbers and keep adding a new one: the largest of the last three and zero, minus the one before them. Two quantities were known that never change along
such a sequence. Linero Bas, Mañosa and Nieves Roldán left open whether there is a third one, independent of the two. Zixuan He announced on 4 December 2026 that there is. The abstract of that record gives the value of the third quantity inside the key region of starting values, its continuity
there, and the density argument behind part (c) below. Zenodo removed the record on 18 December 2026. We read the abstract in the DataCite database, not the full text. **We do not claim the discovery that a third quantity exists.** This note adds a closed formula that is continuous for all starting values, the explicit statement
with proof that on the key region no continuous conserved quantity is independent of the three, and a check of both in Lean.

## 1. The question

The recurrence is
$$
x_{n+4}=\max\{x_{n+3},x_{n+2},x_{n+1},0\}-x_n .
$$
Four real numbers $p=(x_1,x_2,x_3,x_4)$ determine the whole sequence. One step of it is the map
$$
F(x,y,z,w)=\bigl(y,\,z,\,w,\,\max\{0,y,z,w\}-x\bigr)
$$
of four-dimensional space to itself. In this note a **first integral**, or conserved quantity, is a function $V$ on all of $\mathbb R^4$ with $V(F(p))=V(p)$ for every $p$. So $V$ is constant along every sequence. Such functions are useful because they confine the sequence: a
sequence can only visit states at which $V$ has the value it started with. Each further independent first integral usually removes one more dimension of freedom.

The paper [1] describes the long-term behaviour of the sequences that are not periodic. Its Theorem A says that every such sequence, after a shift, starts at a point with $x\ge w\ge y\ge z\ge0$, and that it accumulates in the interval $[\min\{w-x,-z\},\,x]$.
The lower end of this interval is $-\max\{z,x-w\}$. This number will be important below.

In its last section the paper lists two first integrals. The first,
$$
V_1=\max\{0,x,y,z,w\}+\max\{0,-x\}+\max\{0,-y\}+\max\{0,-z\}+\max\{0,-w\},
$$
is credited there to Barbeau and Tanny [3]. The second is proved there (Proposition 4):
$$
V_2=\max\{0,x,y,z,w,x+w\}+\max\{0,x,y\}+\max\{0,y,z\}+\max\{0,z,w\}-x-y-z-w .
$$
The authors write that their simulations "are compatible with the fact that the map $F$ could have exactly three functionally independent first integrals" (arXiv version 1, page 25), and
the section ends: "We leave open the possibility of finding a new functionally independent first integral for the map $F$" (page 27).

## 2. The earlier answer by Zixuan He

The record is: Zixuan He (University of Glasgow), *A third independent first integral and polygonal limit sets for the fourth-order max recurrence*, version 1.0, Zenodo, 4 December 2026 [2]. Zenodo removed it on 18 December 2026. The full text is no longer available there, and we have not read it. The DataCite database, where the
identifiers of Zenodo records are registered, still shows the abstract. According to this abstract:

- The answer to the question of [1] is yes. The third integral is $-\liminf x_n$, the negative of the lower limit of the sequence. It is a first integral for every real start.
- For $0<z\le y\le w<x$ and $z<w$ its value is $\max\{x-w,z\}$.
- It is continuous and locally piecewise linear on the set of all states that lie on the same two-sided sequence as a state with $0<z<y<w<x$.
- Where also $x-w>z$, the three integrals are $x$, $x+w-z$, $x-w$ and are independent.
- A sequence that is not periodic returns again and again to the segment $z\le y\le w$ with the same $x,z,w$. Each return adds $x$ to $y$ modulo $w-z$, and the returns are dense in the segment.
- The limit set of every such sequence in $\mathbb R^4$ is a simple closed polygon.

For a start that is not periodic, the abstract also describes how to compute the value in finitely many steps, from the end points of finitely many segments. It gives no formula with finitely many terms that holds for every start, claims continuity only on the set named in the third point above, and does not state that there is no fourth integral. We found the title of the record, and short extracts, only after our own proof was complete. The abstract was found later, in a separate check of the literature.

## 3. The theorem

Call three consecutive terms $x_j,x_{j+1},x_{j+2}$ a **block**, and call the smallest of the three its **level**. Define
$$
V_3(p)=\max_{1\le j\le 11}\ \min\{x_j,x_{j+1},x_{j+2}\}.
$$
This is the highest level among the first eleven blocks, so it uses the first thirteen terms. Let $R$ be the region of all $(x,y,z,w)$ with $x\ge w\ge y\ge z\ge0$. Note the order: the last entry is the second largest.

**Theorem.**

(a) $V_3$ is continuous on $\mathbb R^4$, and $V_3(F(p))=V_3(p)$ for every $p$.

(b) On $R$ the three integrals are $V_1=x$, $V_2=x+w-z$ and $V_3=\max\{z,\,x-w\}$. They are independent on each of the two open sets
$$
R_1=\{x>w>y>z>0,\ z>x-w\},\qquad R_2=\{x>w>y>z>0,\ z<x-w\}.
$$
On $R_1$ we have $V_3=z$, and on $R_2$ we have $V_3=x-w$.

(c) Let $H$ be a continuous first integral. Then on $R$ the value $H(x,y,z,w)$ does not depend on $y$, and at points of $R$
$$
H=\begin{cases}H\bigl(V_1,\;V_3,\;V_3,\;V_2-V_1+V_3\bigr)&\text{if }z\ge x-w,\\[2pt] H\bigl(V_1,\;2V_1-V_2-V_3,\;2V_1-V_2-V_3,\;V_1-V_3\bigr)&\text{if }z\le x-w.\end{cases}
$$
Consequently $V_1,V_2,V_3,H$ are not independent on any nonempty open subset of $R$.

**What "independent" means here.** We call continuous functions $U_1,\dots,U_k$ independent on an open set $W$ if $(U_1,\dots,U_k)$ maps every nonempty open subset of $W$ onto a set that contains an open ball of $\mathbb R^k$. Then no equation
between them holds on any nonempty open part of $W$, except one that is trivial on such a ball. For functions that are linear on $W$ this is the same as having rank $k$.

**What "no fourth" means here.** By (c), each point of $R$ satisfies one of two equations $H=g(V_1,V_2,V_3)$ and $H=g'(V_1,V_2,V_3)$, with continuous functions $g,g'$ that depend only on $H$. So the values of $(V_1,V_2,V_3,H)$ on $R$ lie on two
graphs and contain no ball of $\mathbb R^4$. Three limits of this statement matter.

- It is about the region $R$ only, with the variables in the order given above, and about first integrals $H$ that are continuous on the whole space. In [1] a first integral may be defined on an open set only, and the integral of [2] is not continuous everywhere (Section 7). Further integrals of that kind are not covered. The statement also does not say that $F$ has "exactly three" independent first integrals on all of $\mathbb R^4$. In the open set $x>y>z>w>0$ every sequence has period 11, and near each point of it there are four independent continuous first integrals (Section 7).
- It needs the formulas, not only the fact that $H$ does not depend on $y$. There are continuous maps from an interval onto a four-dimensional cube. The four coordinates of such a map, applied to a bounded function of $V_1$, are four continuous first integrals whose joint values fill a cube. What we exclude is a continuous $H$ that is
  independent of $V_1,V_2,V_3$ together. If four first integrals are locally Lipschitz, for instance piecewise linear, then they are never independent on a nonempty open subset of $R$, because there they are locally Lipschitz functions of the three variables $x,z,w$.
- We do not say that $H$ is a single function of $V_1,V_2,V_3$ on all of $R$. If $z\ne x-w$, the points with $(x,z,w)$ and $(x,\,x-w,\,x-z)$ have the same $V_1,V_2,V_3$ and lie in different halves of $R$. For example, $(5,2,1,3)$ and $(5,3,2,4)$ both have the values $5,7,2$, but they lie on different orbits.

**What is new in the theorem.** The values of $V_1$ and $V_2$ in (b) are in [1]. The value of $V_3$ and the independence on $R_2$ are in the abstract of [2]. The first sentence of (c) follows in a few lines from the dense returns described there, and also from Section 4 of [1]. What we did not find elsewhere is the formula for $V_3$ with its continuity on all of $\mathbb R^4$, and the explicit statement that no continuous first integral is independent of the three on $R$.

## 4. A worked example

Start with $p=(5,2,1,3)$, which lies in $R$. The sequence begins
$$
5,\ 2,\ 1,\ 3,\ -2,\ 1,\ 2,\ -1,\ 4,\ 3,\ 2,\ 5,\ 1,\ \dots
$$
The levels of the first eleven blocks are $1,1,-2,-2,-2,-1,-1,-1,2,2,1$. So $V_3=2$, reached by the blocks $4,3,2$ and $3,2,5$. This agrees with $\max\{z,x-w\}=\max\{1,2\}$. Also $V_1=5$ and $V_2=5+3-1=7$.

Now replace the second number by $\tfrac52$. The start $(5,\tfrac52,1,3)$ is also in $R$, and $V_1,V_2,V_3$ do not change. Both sequences have period 97 and their orbits have no state in common. Part (c) says
that no continuous first integral can tell these two orbits apart. An integral that is not continuous can: take the function that is 1 on one orbit and 0 elsewhere.

## 5. Proof of (a) and (b)

Five consecutive terms $a,b,c,d,e$ satisfy $a+e=\max\{b,c,d,0\}$. This relation reads the same backwards. So a sequence read backwards obeys the same recurrence.

**Step 1. A low term forces a high block.** *If $m\ge0$ and $x_j\le-m$, then $x_{j+4},x_{j+5},x_{j+6}\ge m$.* The number $x_{j+4}=\max\{x_{j+1},x_{j+2},x_{j+3},0\}-x_j$ is at least $m$, at least $x_{j+1}+m$ and at least $x_{j+2}+m$.
Hence $x_{j+5}\ge x_{j+4}-x_{j+1}\ge m$ and $x_{j+6}\ge x_{j+4}-x_{j+2}\ge m$.

**Step 2. High blocks come back.** *If the block $x_1,x_2,x_3$ has level $m$, then one of the blocks starting at $x_2,\dots,x_{12}$ has level at least $m$.* Write $a,b,c,d$ for $x_1,\dots,x_4$, so $a,b,c\ge m$.

If $d\ge m$, the block $b,c,d$ will do. So let $d<m$. If $m\le0$, then $d\le-|m|$, and Step 1 with the number $|m|$ gives the block starting at $x_8$, whose level is at least $|m|\ge m$. So let $m>0$. If one of $x_4,\dots,x_8$ is at most $-m$, Step 1 gives
a block that starts between $x_8$ and $x_{12}$. So we may assume that $x_4,\dots,x_8$ are all greater than $-m$. There are four cases, and in each the terms can be computed one after the other.

*Case $c\ge b$.* Here $x_5=c-a$, $x_6=c-b$ and $x_7=-\min\{c-d,a,b\}$. Since $x_7>-m$ and $a,b\ge m$, the minimum is $c-d$, and $c-d<m$. So $x_7=d-c$, and $d>c-m\ge0$.

*Case $c<b$.* Here $x_6=-\min\{b-c,a\}$. Since $x_6>-m$ and $a\ge m$, the minimum is $b-c$, and $b-c<m\le a$. So $x_6=c-b$ and $b-a<c$. If moreover $b\le a$, then $x_7=\max\{d,0\}-c>-m$, which again gives $d>c-m\ge0$ and $x_7=d-c$.

| | $c\ge b,\ b\le a$ | $c\ge b,\ a<b$ | $c<b,\ b\le a$ | $c<b,\ a<b$ |
|---|---|---|---|---|
| $x_5$ | $c-a$ | $c-a$ | $b-a$ | $b-a$ |
| $x_6$ | $c-b$ | $c-b$ | $c-b$ | $c-b$ |
| $x_7$ | $d-c$ | $d-c$ | $d-c$ | $\max\{d,b-a\}-c$ |
| $x_8$ | $c-b-d$ | $c-a-d$ | $-d$ | $b-a-d$ |
| $x_9$ | $a-b$ | $\max\{a-b,-d\}$ | $a-b$ | $-\min\{d,b-a\}$ |
| $x_{10}$ | $\max\{-d,a-c\}$ | $b-c$ | $a-c$ | $\max\{b-a-d,0\}+b-c$ |
| $x_{11}$ | $a-b+c-d$ | $c-d$ | $a-d$ | $b-d$ |
| $x_{12}$ | $a$ | $a$ | $a$ | $a$ |
| $x_{13}$ | $b$ | $\min\{b,a+d\}$ | $b$ | $b$ |
| $x_{14}$ | $\min\{a+d,c\}$ | $\max\{a,x_{13}\}+c-b$ | $c$ | see below |

In all four cases $x_{12}\ge m$ and $x_{13}\ge m$. In the first three $d\ge0$, so $x_{14}\ge m$ too, and the block starting at $x_{12}$ will do. In the last case, if $d\le b-m$, then $x_{11}=b-d\ge m$ and the block starting at $x_{11}$ will do. If
$d>b-m$, then $d>0$ and $b-a-d<m-a\le0$, so $x_{10}=b-c$ and $x_{14}=b-(b-c)=c\ge m$. The block starting at $x_{12}$ will do.

**Step 3. $V_3$ is a first integral.** $V_3(p)$ is the highest level of the blocks 1 to 11, and $V_3(F(p))$ is the highest level of the blocks 2 to 12. By Step 2, block 1 is not higher than the best of blocks 2 to 12. The terms $x_{14},x_{13},\dots,x_1$ obey the
same recurrence, so Step 2 also says that block 12 is not higher than the best of blocks 1 to 11. Hence the two maxima are equal. Each term is a continuous function of $p$, and so is a maximum of finitely many minima. This proves (a).

**Eleven blocks are needed.** With ten blocks instead of eleven the formula is not a first integral. The start $(90,100,40,0)$ gives
$$
90,\ 100,\ 40,\ 0,\ 10,\ -60,\ -30,\ 10,\ 0,\ 70,\ 100,\ 90,\ 100,\ \dots
$$
The levels of its first eleven blocks are $40,0,0,-60,-60,-60,-30,0,0,70,90$. The best of the first ten has level 70, but after one step the first ten blocks include the one of level 90. Fewer than ten blocks fail as well: if $L$ blocks gave a first integral, so would $L+1$ blocks, because the maximum
over $L+1$ blocks is the larger of the maxima over the first $L$ and the last $L$.

**Step 4. The values on $R$.** Let $x\ge w\ge y\ge z\ge0$. Then the first thirteen terms are
$$
x,\ y,\ z,\ w,\ w-x,\ w-y,\ w-z,\ -z,\ x-z,\ x+y-z-w,\ x-w,\ x,\ z .
$$
Block 1 has level $z$ and block 9 has level $x-w$. Blocks 2 and 3 contain $z$. Blocks 4 to 8 contain $w-x$ or $-z$, which are at most $0$. Blocks 10 and 11 contain $x-w$. So $V_3=\max\{z,x-w\}$. The formulas for $V_1$ and $V_2$ can be read off their definitions.

On $R_1$ the three integrals are $x$, $x+w-z$, $z$, and on $R_2$ they are $x$, $x+w-z$, $x-w$. In both cases these are three linear functions of $(x,z,w)$ with rank 3, and such a map sends open sets to open sets. Both sets are nonempty: $(10,4,3,9)$ lies in $R_1$ and $(10,2,1,3)$ in $R_2$. This proves (b).
One can also describe the values. The image of $R_1$ is exactly the open set of all $(a,b,c)$ with $a<b$, $b+c<2a$ and $2a-b<2c$, where $z=c$, $w=b-a+c$, and $y$ is any number between them. $\square$

## 6. Proof of (c)

Fix $z,w,x$ with $0\le z\le w\le x$. If $z=w$, then $y$ can only be $z$. So let $c=w-z>0$. Put
$$
A(t)=H(x,z,w,t)\quad(0\le t\le w),\qquad B(t)=H(x,t,z,w)\quad(z\le t\le x).
$$
$H$ is constant along a sequence. Computing explicit stretches of the sequence gives four relations:

1. $B(t)=A(t)$ for $z\le t\le w$, after 22 steps: the state $(x,t,z,w)$ becomes $(x,z,w+z-t,w)$ after 11 steps and $(x,z,w,t)$ after 11 more.
2. $A(t)=A(t-c)$ for $c\le t\le w$, after 11 steps.
3. $A(t)=B(x+t-c)$ for $0\le t\le c$, after 10 steps.
4. $B(t)=B(t-c)$ for $w\le t\le x$, after 11 steps.

In each relation the state on the left becomes the state on the right after the stated number of steps of $F$; for example, in relation 3 the state $(x,z,w,t)$ becomes $(x,x+t-c,z,w)$. These stretches are combinations of the transitions in Table 1 of [1], which is taken from [6]. The abstract of [2] lists the same steps.

By relation 2, $A(0)=A(c)$, and there is a continuous function $Q$ on the real line with period $c$ that agrees with $A$ on $[0,w]$. By relations 1 and 4, $B=Q$ on $[z,x]$. For $0\le t\le c$ relation 3 now says
$Q(t)=Q(x+t-c)=Q(x+t)$. As $Q$ has period $c$, this holds for all $t$. So $Q$ has the two periods $c$ and $x$.

The next step, a density argument for irrational $x/c$, is also in [1] and [2]. Suppose first that $x/c$ is irrational. Then the numbers $kc+lx$ with integers $k,l$ are dense in the line, and a continuous function with these periods is constant. So $B$ is constant on $[z,x]$, which means that $H(x,y,z,w)$ is the same for all $y$ in $[z,w]$.

If $x/c$ is rational, choose numbers $x'>x$ with $x'/c$ irrational that tend to $x$. The statement holds for each $x'$ with the same $z,w$, and $H$ is continuous, so it holds for $x$.

For the formulas, take $y=z$. Where $z\ge x-w$ we have $z=V_3$ and $w=V_2-V_1+V_3$ by (b). Where $z\le x-w$ we have $w=V_1-V_3$ and $z=x+w-V_2=2V_1-V_2-V_3$. So for given values of $V_1,V_2,V_3$ there are at most two possible values of $H$ on $R$. A ball of $\mathbb R^4$ contains
points with the same first three coordinates and infinitely many different fourth ones. So the values of $(V_1,V_2,V_3,H)$ on $R$ contain no ball. $\square$

## 7. What the theorem does not say

**On other sets there can be four.** If $x\ge y\ge z\ge w\ge0$, the sequence has period 11. This is known, and [1] credits it to Golomb [7]. Its terms are
$x,\ y,\ z,\ w,\ y-x,\ z-y,\ w-z,\ -w,\ x-y,\ x-z,\ x-w$, and then it repeats. Let $D$ be the open set $x>y>z>w>0$. Of the eleven states on such an orbit only the first lies in $D$: the next seven contain a negative term, and the last three begin
$x-y<x-z$, $x-z<x-w$ and $x-w<x$. So take any continuous function $g$ that vanishes outside a compact part of $D$. The sum $g(p)+g(F(p))+\dots+g(F^{10}(p))$ is a continuous first integral on $\mathbb R^4$, and it equals $g$ on $D$. It is kept by $F$ because $F^{11}(p)=p$ on the orbits that meet $D$, and on all other orbits every term is 0.
Taking for $g$ the four coordinates, each multiplied by a bump function that equals 1 near a point of $D$, gives four first integrals that are independent near that point.
On $D$ the first two integrals are even equal, $V_1=V_2=x$.

So part (c) is a statement about the region $R$, not about every open set. By Theorem A of [1], every sequence that is not periodic passes through $R$. The source also says that $F$ is not completely integrable, citing [4], which we have not read. We take this as a statement about the
whole space, and then there is no conflict with this paragraph.

**Comparison with the smallest term.** Let $-m$ be a term of a sequence with $m\ge0$. By Step 1 some later block has level at least $m$, and by (a) no block of the sequence is higher than $V_3$. So $V_3\ge m$. On $R$ the terms $w-x$ and $-z$ occur, so there
$$
V_3=\max\{z,x-w\}=-\inf_n x_n .
$$
If $z<w$, the relations in Section 6 bring the sequence back to $R$ again and again with the same $x,z,w$. If $z=w$, the start is of the decreasing kind above and the sequence is periodic. In both cases the infimum equals the lower limit. So **on $R$, and on every sequence that passes through $R$, our $V_3$ equals He's integral.** For sequences that are not periodic it is also the number in Theorem A of [1], with the opposite sign. So for these sequences a third conserved quantity
could already be read off from that theorem. On sequences of period 11 our $V_3$ and $-\liminf x_n$ can
differ. The start $(3,2,2,1)$ gives the sequence $3,2,2,1,-1,0,-1,-1,1,1,2$ with period 11, so $-\liminf x_n=1$. For $0<\varepsilon\le1$ the start $(3,2,2+\varepsilon,1)$ leads into $R$ with $x=3$, $z=2$, $w=2+\varepsilon$, so $-\liminf x_n=2$. Hence $-\liminf x_n$ is not
continuous at $(3,2,2,1)$. This does not contradict the abstract of [2], which claims continuity only on the set of sequences through $0<z<y<w<x$. $V_3$ has the value $2$ at $(3,2,2,1)$. Our contribution is a formula.

**The connection with Lyness maps.** The map $F$ is a limiting form of the four-dimensional Lyness map. The authors of [1] remark that a third first integral would show that such limits can have more first integrals than the original map. That conclusion also needs
a proof that the Lyness map has only two, which [1] describes as unproved. We add nothing to that question.

## 8. What Lean checks

The Lean 4 proof is in the namespace `OAMD.MaxFour`. It covers

- the invariance of $V_1$, $V_2$ and $V_3$ (`V1_invariant`, `V2_invariant`, `V3_invariant`) and the continuity of $V_3$ (`V3_continuous`),
- the failure of ten blocks at $(90,100,40,0)$ (`ten_not_enough`),
- the values on $R$ (`V1_value`, `V2_value`, `V3_value`) and the image of $R_1$ under the three integrals (`image_open_piece`, `independent`),
- part (c): $H$ does not depend on $y$ (`no_fourth`), the two formulas (`function_of_three`, `function_of_three'`), and the statement that the values of $(V_1,V_2,V_3,H)$ on $R$ contain no nonempty open set (`no_independent_fourth`),
- the period 11 of the decreasing starts (`decreasing_periodic`).

Parts of this were already proved in Lean by others. The repository *formal-papers-2023* of Google DeepMind contains an AI-generated formalisation of [1], with the invariance of $V_1$ and $V_2$, their independence, the period 11 of decreasing starts and Theorem A [8]. We read its description, not its proofs. The description
mentions no third first integral. Our files were written without using it.

In Step 2, where the table above treats four cases, the Lean proof goes through a longer list of cases that was produced by a program. The rest follows Sections 5 and 6.

Written only, not checked in Lean: the independence on every open part of $R_1$ and on $R_2$, the three remarks after the theorem, that $V_1=V_2=x$ on $D$, that fewer than ten blocks fail, the existence of four independent integrals near points of $D$, the comparison with the smallest term, the two orbits in Section 4, and everything about the literature. A small program (`tests/check.py`) confirms the table,
the relations in Section 6 and the examples in exact arithmetic on random and hand-picked starts. That is a test, not a proof.

## 9. Credit and limits

- **The existence of a third independent first integral was announced by Zixuan He on 4 December 2026 [2].** He's integral is minus the lower limit of the sequence. He's abstract gives its value $\max\{x-w,z\}$, its continuity along the orbits of the open cell $0<z<y<w<x$, and the dense return map that also yields the first sentence of our part (c).
  Our $V_3$ agrees with He's integral on that cell and its orbits.
- The return map itself is due to Linero Bas, Mañosa and Nieves Roldán. Section 3 of [1] follows a start in $R$ with $z<w$ to a later state in $R$ with the same $x,z,w$, and shows that the second entry has then moved by $x$ minus a multiple of $w-z$. If $z=0$ or $x=w$, the sequence can also meet $R$ in between with other values of $z$ and $w$: $(5,2,0,3)$ reaches $(5,4,2,5)$ after 8 steps. The proof of Theorem A in [1] uses the density of these second entries. The table of transitions is from [6].
- On $R$ the number $\max\{z,x-w\}$ is also in Theorem A of [1], as the lower end of the interval of accumulation with the opposite sign.
- The recurrence was studied before [1], in particular in [3], in [6] and by M. Csörnyei and M. Laczkovich (Monatshefte für Mathematik 132 (2001), 215–236, known to us through [1]), to whom [1] credits the proof that every sequence is bounded. The integral $V_2$, the question and the guess of three are in [1].
- An expert would find the proofs here routine once $V_3$ is written down.
- As far as we found, the following is new: the formula for $V_3$ as a maximum over eleven blocks, which is a continuous first integral on all of $\mathbb R^4$; the explicit statement that on $R$ no continuous first integral is independent of the three; and Lean proofs of both. We searched the web, the arXiv, Zenodo, DataCite and GitHub on 25 December 2026. Novelty is not established, and the full text of [2]
  is not available to compare.
- The 2024 doctoral thesis of D. Nieves Roldán at the University of Murcia [5] studies this kind of equation and may treat this question. We could not open it: the university's repository refused our automated requests.
- We read [1] in its arXiv version, not in the journal.

## References

1. A. Linero Bas, V. Mañosa and D. Nieves Roldán, *On the accumulation points of non-periodic orbits of a difference equation of fourth order*, [arXiv:2306.12061v1](https://arxiv.org/abs/2306.12061v1), 2023. Published in Journal of Mathematical Analysis and Applications 531 (2024), 127895, [doi:10.1016/j.jmaa.2023.127895](https://doi.org/10.1016/j.jmaa.2023.127895).
2. Zixuan He, *A third independent first integral and polygonal limit sets for the fourth-order max recurrence*, version 1.0, Zenodo, 4 December 2026, doi:10.5281/zenodo.24808672. Removed by Zenodo on 18 December 2026. Abstract read in [DataCite](https://api.datacite.org/dois/10.5281/zenodo.24808672), full text not read.
3. E. Barbeau and S. Tanny, *Periodicities of solutions of certain recursions involving the maximum function*, Journal of Difference Equations and Applications 2 (1996), 39–54. Known to us through [1].
4. A. Cima, A. Gasull and V. Mañosa, *Global periodicity and complete integrability of discrete dynamical systems*, Journal of Difference Equations and Applications 12 (2006), 697–716. Known to us through [1].
5. D. Nieves Roldán, *Dynamical aspects of k-order difference equations*, doctoral thesis, Universidad de Murcia, 2024. Not opened.
6. A. Linero Bas and D. Nieves Roldán, *Periods of a max-type equation*, Journal of Difference Equations and Applications 27 (2021), 1608–1645, [arXiv:2111.01651](https://arxiv.org/abs/2111.01651). Its table is known to us through [1].
7. M. Golomb, *Periodic recursive sequences*, problem E3437, American Mathematical Monthly 99 (1992), 882–883. Known to us through [1].
8. Google DeepMind, *formal-papers-2023*, folder arxiv/2306.12061, [Lean formalisation of arXiv:2306.12061v1](https://github.com/google-deepmind/formal-papers-2023/tree/b88130070ffb844bc77a5c0ce553e87c8954dea7/arxiv/2306.12061), December 2026. Description read, files not checked.
