# Frobenius monoid algebras whose character sets are not ideals

*A note on Open Problem 3.10 of M. H. Shahzamanian. The first answer to that problem is not ours: it was published by the account ElonSG in [GitHub issue 45195](https://github.com/the-omega-institute/trureturing/issues/45195) on 17 December 2026.*

AI-generated research · No human or peer review · No discovery is claimed

**Summary.** In December 2026 Shahzamanian asked whether the contracted algebra of a finite monoid can be a Frobenius algebra
although some set $I_\chi$, attached to a character $\chi$ of the unit group, is not an ideal. One day later a public GitHub issue
answered yes, with an example of 14 elements and unit group $C_2\times C_2$. This note adds two facts. First, every finite group $G$ with a nontrivial character is
the unit group of such a monoid. It has $4|G|+5$ elements, and $I_\chi$ fails to be an ideal for all nontrivial $\chi$ at once. Second, if $G$ is
cyclic and the orbits $Gm$ can be multiplied in a well-defined way, no example exists.


## In plain words


A monoid is a set with an associative multiplication and an identity element. Unlike in a group, elements need not have
inverses. Those that do form the group of units $G$. Out of a finite monoid one can build an algebra: take formal sums of its elements with
complex coefficients and multiply them out. Such an algebra is called Frobenius if a single linear function on it detects every
nonzero element, in a sense made precise below. This property matters in coding theory. It also decides whether the
determinant of the multiplication table, with a variable for each element, is a nonzero polynomial.

To compute such determinants, Shahzamanian [1] extends a method that Steinberg [3] developed for commutative semigroups. The method removes, for each character $\chi$ of $G$, a set
$I_\chi$ of elements that are fixed by too many units. For this the set has to be an ideal, which means that multiplying one
of its elements by anything stays in the set. In a commutative monoid this is automatic. In general it could fail on one side.
Shahzamanian asked whether it can fail when the algebra is Frobenius.

**Why this is a note.** Issue 45195 [2] answered the question first, with an explicit monoid of 14 elements, which we have checked by computer. The
unit group there is $C_2\times C_2$. This note adds two things. Examples exist for all other finite groups with a nontrivial character too,
including $C_2$. But in these examples the orbits $Gm$ cannot be multiplied in a well-defined way, which the section of [1] with the question assumes at its start. Under that
assumption, cyclic groups give no example, and we show why. Both proofs are short.


## The question


Let $M$ be a finite monoid with a zero element $0$. Let $G$ be its group of units and $N$ the set of all other elements. The *contracted
algebra* $\mathbf C_0M$ has the nonzero elements of $M$ as a basis. Basis elements are multiplied as in $M$, and a product equal to
the zero of $M$ counts as the zero vector. The algebra is *Frobenius* if there is a linear function
$\lambda:\mathbf C_0M\to\mathbf C$ such that

- the only $u$ with $\lambda(uv)=0$ for all $v$ is $u=0$, and
- the only $v$ with $\lambda(uv)=0$ for all $u$ is $v=0$.

In finite dimension each of the two conditions implies the other. For $m\in M$ let $G_m=\{g\in G:gm=m\}$ be the left stabilizer. A *character* is a homomorphism $\chi:G\to\mathbf C^\times$. It is
nontrivial if it takes a value other than $1$. Put
$$
I_\chi=\{m\in M:G_m\not\subseteq\ker\chi\}.
$$
So $m$ lies in $I_\chi$ if some unit $g$ with $\chi(g)\ne1$ fixes $m$ from the left. If $gm=m$ then $g(mn)=mn$, so $I_\chi$ is always closed under
multiplication from the right. Only multiplication from the left can lead out of it.

Section 3.2 of [1] asks (p. 21):

> Open Problem 3.10. Does there exist a finite monoid with zero $M=G\sqcup N$, where $G$ is an abelian group of units, $N$ is a
> nilpotent ideal, and all idempotents of $M$ are central, such that $\mathbf C_0M$ is Frobenius, but $I_\chi$ is not an ideal of $M$ for some
> nontrivial character $\chi\in\widehat G$?

**Two readings.** Section 3.2 of [1] begins by restricting to monoids for which the multiplication $(Gm)(Gn)=Gmn$ of orbits is well defined.
By Proposition 3.1 of [1] this means that $mG\subseteq Gm$ for every $m\in M$. The problem itself does not mention this restriction, and Section 3.3, which contains
the partial answers, says that it is not assumed. So there are two questions.

- *Literal reading*, without the restriction. The example of [2] answers it. Theorem 1 below gives an example for every nontrivial finite abelian group.
- *Restricted reading*, with the orbit product well defined. The example of [2] answers this too, for $C_2\times C_2$. The examples of Theorem 1 do
  not, because their orbit product is not well defined. Theorem 2 shows that no example with a cyclic group exists.


## The results


**Theorem 1.** For every finite group $G$ there is a finite monoid $M$ with zero whose group of units is isomorphic to $G$ and which has the following properties.

(a) $M$ has $4|G|+5$ elements. Its nonunits form an ideal $N$ with $N^4=\{0\}$ and $N^3\ne\{0\}$, and its only idempotents are $0$ and $1$.

(b) $\mathbf C_0M$ is a Frobenius algebra.

(c) There are $a,x\in N$ with $a\in I_\chi$ and $xa\notin I_\chi$ for every nontrivial character $\chi$ of $G$. So no such $I_\chi$ is an ideal.

(d) If $G$ has more than one element, the orbit product is not well defined.

**Theorem 2.** Let $M$ be a finite monoid with zero whose group of units $G$ is cyclic. Suppose that $mG\subseteq Gm$ for every $m\in M$ and that
$\mathbf C_0M$ is Frobenius. Then $I_\chi$ is closed under multiplication by $M$ from both sides, for every character $\chi$ of $G$.

Theorem 2 needs no assumption on the nonunits or the idempotents. Two comparisons show what its hypotheses do.

- The assumption $mG\subseteq Gm$ cannot be left out, for any cyclic group with more than one element. This is Theorem 1.
- "Cyclic" cannot be replaced by "abelian". This is the example of [2].

The third result explains the number four in Theorem 1. It is known in the setting of the question: for $|G|=2$ it is Proposition 3.21 of [1], and for all abelian $G$ it is
proved in [2].

**Proposition 3 (known for abelian unit groups).** Let $M$ be a finite monoid with zero in which every product of three nonunits is $0$. If $\mathbf C_0M$ is Frobenius, then
every $I_\chi$ is closed under multiplication by $M$ from both sides.


## A worked example: the group with two elements


Let $G=\{1,g\}$ with $g^2=1$. The monoid of Theorem 1 has 13 elements:
$$
0,\quad 1,\ g,\quad x,\ gx,\quad a,\ ag,\quad y,\quad s,\ gs,\quad ay,\quad yx,\quad b.
$$
The unit $g$ acts in different ways on the two sides: $ga=a$ but $ag\ne a$, and $xg=x$ but $gx\ne x$. It fixes $y$, $ay$, $yx$ and $b$ from both sides, and $gs=sg$. The other rules are
$$
xa=s,\qquad ax=b,\qquad agx=0,\qquad xay=ayx=yxa=b,
$$
and all products of nonunits that do not follow from these are $0$. For instance $xx=0$, $ya=0$ and $xy=0$.

The only nontrivial character has $\chi(g)=-1$, so $I_\chi$ consists of the elements $m$ with $gm=m$:
$$
I_\chi=\{0,\ a,\ ag,\ y,\ ay,\ yx,\ b\}.
$$
It contains $a$. It does not contain $xa=s$, because $gs\ne s$. So $I_\chi$ is not an ideal.

The linear function $\lambda$ that is $1$ on $s$ and $b$ and $0$ on the other nonzero elements shows that the algebra is Frobenius. For example, the element $a-ag$ is detected
by $x$: we have $\lambda((a-ag)x)=\lambda(b)-\lambda(0)=1$.

For $|G|=2$, Section 3.3 of [1] shows that any example needs $N^3\ne\{0\}$. Here $N^3\ne\{0\}$ and $N^4=\{0\}$, so this bound is attained.


## Proof of Theorem 1


Write $e$ for the identity of $G$.

**Step 1: the monoid.** The elements are $0$, the units $g$, and
$$
gx,\quad ag,\quad gs\quad(g\in G),\qquad y,\quad ay,\quad yx,\quad b .
$$
These are $1+4|G|+4=4|G|+5$ different symbols. We write $x,a,s$ for $ex,ae,es$. Units multiply as in $G$. For $h\in G$ let
$$
\begin{aligned}
h\cdot gx&=(hg)x,\qquad & gx\cdot h&=gx,\\
h\cdot ag&=ag,\qquad & ag\cdot h&=a(gh),\\
h\cdot gs&=(hg)s,\qquad & gs\cdot h&=(gh)s,
\end{aligned}
$$
and let $h$ fix $y,ay,yx,b$ and $0$ from both sides. The products of two nonunits are
$$
\begin{aligned}
gx\cdot ah&=(gh)s,\qquad & ah\cdot gx&=\begin{cases}b&\text{if }hg=e,\\0&\text{otherwise,}\end{cases}\\
ah\cdot y&=ay,\qquad & y\cdot gx&=yx,\\
gs\cdot y&=y\cdot gs=b,\qquad & gx\cdot ay&=ay\cdot gx=b,\\
yx\cdot ah&=ah\cdot yx=b,
\end{aligned}
$$
and all others are $0$.

**Step 2: associativity.** We check $(pq)r=p(qr)$.

*At least two of the three are units.* The rules for $h$ define an action of $G$ from the left and one from the right, and the two commute. Three units associate by the group law.
Among nonunits, only elements of type $s$ can be changed by both actions, and $h\cdot gs\cdot k=(hgk)s$.

*Exactly one is a unit $h$.* We need $(hp)q=h(pq)$, $(ph)q=p(hq)$ and $(pq)h=p(qh)$ for nonunits $p,q$. Only two of the products of nonunits depend on
the group elements in them. For $p=gx$, $q=ak$ the three equations read $(hgk)s=(hgk)s$, $(gk)s=(gk)s$ and $(gkh)s=(gkh)s$. For $p=ak$, $q=gx$ the first and the third hold because
$hp=p$, $qh=q$ and $h$ fixes $b$ and $0$. In the second, both sides are $b$ if $khg=e$ and $0$ otherwise. In all remaining cases the product $pq$ lies in $\{ay,yx,b,0\}$, does not depend on the group elements and is fixed by $h$.

*None is a unit.* Give $gx,ag,y$ the weight $1$, give $gs,ay,yx$ the weight $2$, and give $b$ the weight $3$. The weight of a nonzero product of nonunits is at least the sum of the weights, and no weight exceeds $3$. So both sides are $0$ unless $p,q,r$ all have weight $1$. Then each of them is of type $x$, $a$ or $y$. Three
patterns give
$$
\begin{aligned}
(gx\cdot ah)\,y&=(gh)s\cdot y=b,\qquad & gx\,(ah\cdot y)&=gx\cdot ay=b,\\
(ah\cdot y)\,gx&=ay\cdot gx=b,\qquad & ah\,(y\cdot gx)&=ah\cdot yx=b,\\
(y\cdot gx)\,ah&=yx\cdot ah=b,\qquad & y\,(gx\cdot ah)&=y\cdot(gh)s=b.
\end{aligned}
$$
In the other $24$ patterns both sides are $0$. To see this, note that a product of two elements of weight $1$ is $0$ or $b$ or has type $s$, $ay$ or $yx$, and that $b$ times a nonunit is $0$.
A product of an element of weight $2$ and one of weight $1$ is nonzero only for $s\cdot y$, $y\cdot s$, $x\cdot ay$, $ay\cdot x$, $yx\cdot a$ and $a\cdot yx$. These come from the
three patterns above and from no others.

**Step 3: part (a).** A product with a nonunit factor is never a unit. So $N$ is an ideal and the group of units is $G$. By the weights, every product of four nonunits is $0$, while
$xay=b\ne0$. An idempotent $f\in N$ satisfies $f=f^4=0$, and the only idempotent of $G$ is $e$, the identity of $M$. Both are central.

**Step 4: part (b).** Let $\lambda$ be the linear function with $\lambda(s)=\lambda(b)=1$ and with value $0$ on all other nonzero elements. It satisfies $\lambda(mn)=\lambda(nm)$ for all $m,n\in M$.
For $gx$ and $ah$ both sides are $1$ if $gh=e$ and $0$ otherwise. For $h$ and $gs$ the same holds with $hg=e$. The other pairs can be read off from the
tables in Step 1. So it is enough to show that $u=0$ if $\lambda(uv)=0$ for all $v$.

Write $u=\sum c(m)\,m$ over the nonzero $m\in M$. Taking for $v$ single elements of $M$ gives eight families of equations, for all $h\in G$:
$$
\begin{aligned}
v&=b: & \textstyle\sum_g c(g)&=0,\qquad & v&=h^{-1}s: & c(h)+c(y)&=0,\\
v&=y: & \textstyle\sum_g c(gs)&=0,\qquad & v&=h^{-1}: & c(hs)+c(b)&=0,\\
v&=ay: & \textstyle\sum_g c(gx)&=0,\qquad & v&=ah^{-1}: & c(hx)+c(yx)&=0,\\
v&=yx: & \textstyle\sum_g c(ag)&=0,\qquad & v&=h^{-1}x: & c(ah)+c(ay)&=0.
\end{aligned}
$$
In each line, the equation on the right says that $|G|$ coefficients are all equal to $-C$, where $C$ is one further coefficient. The equation on the left then gives $|G|\,C=0$. So $C=0$, and all coefficients in the line are $0$. The four
lines contain every coefficient of $u$, so $u=0$.

**Step 5: parts (c) and (d).** All units fix $a$ from the left, so $G_a=G$. Hence $a\in I_\chi$ for every nontrivial $\chi$. We have $xa=s$, and $gs=s$ only for $g=e$. So $G_{xa}=\{e\}$ is contained in $\ker\chi$, and $xa\notin I_\chi$.
Finally $aG=\{ag:g\in G\}$ has $|G|$ elements, while $Ga=\{a\}$. If $|G|>1$, then $aG\not\subseteq Ga$. $\square$

The complex numbers can be replaced by any field whose characteristic does not divide $|G|$. The proof is the same. If $G$ has no nontrivial
character, for example if $G$ is trivial, part (c) says nothing.


## Proof of Theorem 2


**Step 1: left and right orbits agree.** Let $\lambda$ be as in the definition of a Frobenius algebra. Consider two subspaces of $\mathbf C_0M$:
$$
L=\{u:gu=u\text{ for all }g\in G\},\qquad R=\{u:ug=u\text{ for all }g\in G\}.
$$
An element $u=\sum c(m)\,m$ lies in $L$ exactly if $c$ is constant on each left orbit $Gm$, and in $R$ exactly if $c$ is constant on each right orbit $mG$. By assumption $mG\subseteq Gm$. So $L\subseteq R$.

We show that $\dim R\le\dim L$. Send $u\in R$ to the linear function $w\mapsto\lambda(uw)$ on $L$. This map from $R$ to the dual space of $L$ is injective. Indeed, suppose
$\lambda(uw)=0$ for all $w\in L$. For $v\in M$ the element $w=\sum_{k\in G}kv$ lies in $L$, and $uk=u$ gives
$$
0=\lambda(uw)=\sum_{k\in G}\lambda(ukv)=|G|\,\lambda(uv).
$$
So $\lambda(uv)=0$ for all $v$, and $u=0$. Hence $\dim R\le\dim L$, and $L=R$.

For $m\ne0$ the sum of the elements of $mG$ lies in $R=L$. So the set $mG$ is closed under multiplication by $G$ from the left, which gives $Gm\subseteq mG$. For $m=0$ this is clear. Together with the assumption,
$Gm=mG$ for every $m\in M$.

**Step 2: cyclic groups.** Let $g$ generate $G$, let $a\in I_\chi$ and $x\in M$. There is a unit $k$ with $ka=a$ and $\chi(k)\ne1$. We saw that $k(ax)=ax$, so $ax\in I_\chi$. For $xa$, Step 1 gives an integer $t$ with $gx=xg^t$.
Write $k=g^i$. Then
$$
kx=g^ix=xg^{ti}=xk^t,\qquad\text{so}\qquad k(xa)=x\,k^ta=xa .
$$
So the same unit $k$ fixes $xa$, and $xa\in I_\chi$. $\square$

Together with Step 1, cyclicity gives, for each $x\in M$, an integer $t$ such that $kx=xk^t$ for every $k\in G$. This fails in the example of [2].


## Proof of Proposition 3


We include a proof because we also checked it in Lean. The proof in [2] uses a lemma of [1] instead of Step 1.

**Step 1.** *Let $b,c\in M$ be nonzero with $bN=cN=\{0\}$. If $\mathbf C_0M$ is Frobenius, then $c\in bG$.* Put $S_b=\sum_{h\in G}bh$ and $S_c=\sum_{h\in G}ch$. For $v\in N$ we have $S_bv=0$. For $v\in G$ we have $S_bv=S_b$. The same holds for $c$. So with $\beta=\lambda(S_b)$ and
$\gamma=\lambda(S_c)$, the element $u=\gamma S_b-\beta S_c$ satisfies $\lambda(uv)=0$ for all $v\in M$, and $u=0$. Suppose $c\notin bG$. Then $c$ has coefficient $0$ in $S_b$ and a positive coefficient in $S_c$, so $\beta=0$. But then
$\lambda(S_bv)=0$ for all $v$, so $S_b=0$. This is false, because $b$ has a positive coefficient in $S_b$.

**Step 2.** Let $a\in I_\chi$, with $ga=a$ and $\chi(g)\ne1$, and let $x\in M$. As before, only $xa$ matters. If $x$ is a unit, then $xgx^{-1}$ fixes $xa$ and has the same value under $\chi$. If $xa=0$, then
$g$ fixes it. So let $x\in N$ and $xa\ne0$. Then $a\ne0$, and $a\in N$ because a unit is fixed only by the identity. By assumption $xaN=\{0\}$.

If $aN=\{0\}$, Step 1 gives $xa=ah$ for a unit $h$. Otherwise there is $n\in N$ with $an\ne0$. Then $anN=\{0\}$, and Step 1 gives $xa=anh$ for a unit $h$. In both cases $xa=ac$ for some $c\in M$, and $g(xa)=gac=ac=xa$. So $xa\in I_\chi$. $\square$


## Comparison with the partial answers in the source


Section 3.3 of [1] treats the cyclic groups of order 2 and 4 and does not assume that the orbit product is well defined unless it says so.

- **Order 2.** Proposition 3.21 of [1] implies that an example needs $N^3\ne\{0\}$. The source leaves open whether there is one. The 13-element monoid above is an example, with $N^4=\{0\}$. Its orbit
  product is not well defined, and by Theorem 2 this is unavoidable.
- **Order 4.** Corollary 3.20 of [1] assumes that the orbit product is well defined, that $\mathbf C_0M$ is Frobenius, and that some nonzero $b$ with $bN=Nb=\{0\}$ has a stabilizer of order 2. It concludes that $I_\chi$ is an ideal for the faithful characters $\chi$.
  Theorem 2 gives this for all characters and without the condition on $b$. Theorem 1 gives a monoid of 21 elements with unit group $C_4$ for which $I_\chi$ is not an ideal. It does not contradict the corollary, because its orbit product is not well defined.


## What Lean checks and what is only written


The proof assistant Lean 4 with its library Mathlib checks Theorem 1, Theorem 2 and Proposition 3, for all finite groups and monoids in question and over the complex numbers. The contracted algebra is defined
there as the quotient of the monoid algebra by the ideal that the zero of $M$ generates. A second file repeats the statements without using
any definition made for this study.

The following is written but not checked by Lean: that $a$ and $x$ in Theorem 1(c) are nonunits, the statement about other fields, the list of 13 elements in the worked example, the claim that the orbit product is well defined exactly if $mG\subseteq Gm$ (Proposition 3.1 of [1]), the example of [2],
and the comparison with the literature.

A short program, `tests/check.py`, builds the monoid of Theorem 1 for the groups of order 1, 2 and 3, both groups of order 4 and the symmetric group of order 6. It checks
associativity, the units, the idempotents, the powers of $N$ and the rank of the matrix $\lambda(mn)$. It also checks the example of [2] and the worked example.


## Prior work and credit


- The question, the definitions, the reduction to the condition $mG\subseteq Gm$ and the partial answers for cyclic groups of order 2 and 4 are due to Shahzamanian [1].
- **The first answer to Open Problem 3.10 is in issue 45195** [2], created on 17 December 2026 by the account ElonSG, one day after the paper. It attributes its 14-element monoid to a "Nyx algebra follow-up". In it $N^4=\{0\}$ and the orbit product is well defined. The issue also
  proves Proposition 3 for abelian $G$. It reports a Lean proof, which we have not seen. We had Theorem 2 and a first version of Theorem 1, with larger monoids, before we knew the issue. This gives us no priority.
- The sets $I_\chi$ go back to Steinberg [3], who shows in Proposition 6.8 that they are ideals for commutative monoids.
- Step 2 in the proof of Theorem 2 is close to the proof of Proposition 3.9 of [1], which uses $Gx=xG$ in the same way under other assumptions. The use of a cyclic group is in [1] too: for $G=\langle w\rangle\cong C_4$ the proofs of Proposition 3.19 and Corollary 3.20 write $dw=w^td$, a unit moved past an element as a power of the generator. There the orbit condition gives this directly. Step 2 needs the other direction, $gx=xg^t$, and Step 1 provides it.

For groups other than $C_2\times C_2$ we did not find an example in earlier work, and we did not find Theorem 2. Novelty is not established.


## Limits


- We do not claim that $4|G|+5$ is the smallest possible number of elements. For $C_2\times C_2$ it is not: Theorem 1 gives 21 elements, and [2] has 14.
- For the restricted reading this note does not decide for which noncyclic groups other than $C_2\times C_2$ an example exists. An unpublished earlier version had a statement for all noncyclic finite abelian groups. It is left out, and we do not claim it here (see AI_DISCLOSURE.md).
- An expert would probably find both proofs routine once the statements are known. Theorem 1 needs the right multiplication table, and the rest is a direct check.


## References


1. M. H. Shahzamanian, *The determinant of a class of finite semigroups with central idempotents*, [arXiv:2612.27017v1](https://arxiv.org/abs/2612.27017v1), 16 December 2026.
2. ElonSG, *Preregister a finite Frobenius monoid for Shahzamanian Open Problem 3.10*, [issue 45195](https://github.com/the-omega-institute/trureturing/issues/45195) in the GitHub repository the-omega-institute/trureturing, 17 December 2026.
3. B. Steinberg, *Factoring the Dedekind–Frobenius determinant of a semigroup*, Journal of Algebra 605 (2022), 1–36, [doi:10.1016/j.jalgebra.2022.01.040](https://doi.org/10.1016/j.jalgebra.2022.01.040). We used the preprint [arXiv:2108.02166v1](https://arxiv.org/abs/2108.02166v1).
