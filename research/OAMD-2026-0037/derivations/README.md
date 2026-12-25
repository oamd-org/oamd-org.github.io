# When are the largest p-singular families of GL(n,q) Sylow translates?

AI-generated research · No human or peer review · Novelty not established

**Summary.** Lindzey conjectured in 2026 that the largest sets of invertible $n\times n$ matrices over a field with $q$ elements, in
which any two members differ by an element of order divisible by the characteristic $p$, are the double translates of the Sylow
$p$-subgroups. The GitHub user Javiops showed on 4 December 2026 that this fails for $q\ge3$. We complete the answer. For $n\ge2$
the characterisation is true exactly for $q=2$ and $n\in\{2,3\}$. Where it fails, allowing scalar factors repairs it for $n=2$, $q\ge4$, and
in no other case. The weaker statement that no such set is larger than a Sylow $p$-subgroup is not refuted. We prove it for $n=2$ and
every $q$, and it holds in the few other cases that could be decided. For $n\ge3$ it is open in general.

## 1. The question

Take a collection of invertible matrices and compare any two of them, $g$ and $h$, by forming the quotient $gh^{-1}$. Suppose that
every such quotient has an order divisible by a fixed prime $p$. How large can the collection be, and what do the largest ones look
like? For permutations and $p=2$ this is a relative of the "eventown" problem on sets with even intersections, and it was studied by
N. Lindzey [1].

**Notation.** Let $K$ be the field with $q$ elements, where $q$ is a power of a prime $p$, and let $n\ge2$. We write $GL_n(q)$ for the
group of invertible $n\times n$ matrices over $K$.

- An element of a finite group is **$p$-singular** if $p$ divides its order.
- A **$p$-singular family** is a set $F$ of group elements such that $gh^{-1}$ is $p$-singular for all distinct $g,h\in F$.
- A **double translate** of a Sylow $p$-subgroup $P$ is a set $aPb=\{aub:u\in P\}$ with group elements $a$ and $b$.

The Sylow $p$-subgroups of $GL_n(q)$ have $q^{n(n-1)/2}$ elements. One of them is the group of upper triangular matrices with ones
on the diagonal. Each double translate is a $p$-singular family (Lemma 1 below).

**The conjecture** (Conjecture 17, page 12 of the preprint [1], arXiv version 1). "Let $p\in\mathbb N$ be a prime and $q$ be a power of
$p$. Then the Sylow $p$-subgroups and their double-translates are the extremal $p$-singular families of $GL_{n,q}$ for all $n\ge2$."

It can be read in two ways.

- **As a characterisation:** the $p$-singular families of largest size are exactly the double translates of Sylow $p$-subgroups. The
  text before the companion Conjecture 16 on permutations says that the Sylow 2-subgroups "are precisely the extremal families", which
  supports this reading.
- **As a statement about size:** no $p$-singular family has more than $q^{n(n-1)/2}$ members.

The preprint proves that every $p$-singular family has at most $q^{n^2-n}$ members (Theorem 15 there). It has since appeared in the
Proceedings of the American Mathematical Society. We could not read the journal text, so we do not know whether the
conjecture is worded in the same way there.

## 2. What was already known

The characterisation was refuted before this study. On 4 December 2026 the GitHub user Javiops published a counterexample in $GL_2(3)$
with a proof in Lean, and the remark that scalar factors give counterexamples for every $q\ge3$ and $n\ge2$ [2]. The same entry reports
computer checks for small groups. They find that the characterisation holds for $GL_2(2)$ and $GL_3(2)$, that the largest size is that of a Sylow subgroup for $GL_3(3)$ and for $GL_2(q)$ with
$q\in\{2,3,4,5,7,8,9,11,13\}$, and that for $n=2$ the characterisation up to scalars holds for $q=2,5,7$ and fails for $q=3$. The entry points out that the question about the largest size is not affected.

This leaves three questions, which we answer here.

1. What happens for $q=2$, where there are no scalars other than 1?
2. For which $n$ and $q$ is the characterisation correct up to scalar factors?
3. What is the largest size for $n=2$ and every $q$?

## 3. Results

**Theorem 1.** Let $n\ge2$. The largest $p$-singular families of $GL_n(q)$ are exactly the double translates of its Sylow $p$-subgroups
if and only if $q=2$ and $n\in\{2,3\}$. In every other case there is a $p$-singular family with exactly $q^{n(n-1)/2}$ members that is not a
double translate of a Sylow $p$-subgroup.

To *rescale* a family means to multiply each member $g$ by a nonzero scalar $c_g$, which may be different for each member. This does not
affect whether the family is $p$-singular (Lemma 2 below). We say that a $p$-singular family is **Sylow up to scalars** if some rescaling of it
is a double translate of a Sylow $p$-subgroup.

**Theorem 2.** Let $n\ge3$ and $(n,q)\ne(3,2)$. Then there is a $p$-singular family in $GL_n(q)$ with exactly $q^{n(n-1)/2}$ members that is not
Sylow up to scalars.

**Theorem 3.** Let $n=2$. Every $p$-singular family in $GL_2(q)$ has at most $q$ members. If $q\ne3$, then the families with $q$ members are
exactly the $p$-singular families that are Sylow up to scalars. In $GL_2(3)$ there are 1024 families with 3 members. Of these, 256 are Sylow
up to scalars and 64 are double translates.

The three theorems answer for all $n$ and $q$ whether the largest $p$-singular families are exactly the double translates, or exactly the
families that are Sylow up to scalars:

| $n$ | $q$ | double translates | Sylow up to scalars |
|---|---|---|---|
| 2 | 2 | yes | yes |
| 2 | 3 | no | no |
| 2 | 4 or more | no | yes |
| 3 | 2 | yes | yes |
| 3 | 3 or more | no | no |
| 4 or more | any | no | no |

**The statement about size is a different matter.** None of these results refutes it. It holds in every case that we could decide: for $GL_2(q)$ with every $q$ (Theorem 3), and for $GL_3(2)$,
$GL_4(2)$ and $GL_3(3)$ (Section 10). For $n\ge3$ in general it is not established.

In each "no" for $n\ge3$ the family in Theorem 1 or 2 has the size of a Sylow subgroup. So the characterisation fails there whatever the largest size is.
If the largest size is that of a Sylow subgroup, then the family is a largest one of the wrong shape. If it is not, then the Sylow
subgroups are not largest.

## 4. Two examples

**With scalars** (the counterexample of [2]). Let $q=3$, $n=2$ and
$$
u=\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad F=\{1,\ u,\ 2u^2\},\qquad 2u^2=\begin{pmatrix}2&1\\0&2\end{pmatrix}.
$$
The matrix $w=2u^2$ has order 6, and $w^2=4u^4=u$. So $F=\{1,w,w^2\}$, and the six quotients are $w$ and $w^{-1}$, each twice, of order 6, and
$w^2$ and $w^{-2}$ of order 3. A double translate that contains 1 is itself a Sylow 3-subgroup, and its elements have order 1 or 3. So $F$ is
not a double translate. Replacing $2u^2$ by its multiple $u^2$ gives the Sylow subgroup $\{1,u,u^2\}$.

**Without scalars.** Let $q=2$ and $n=4$. The upper triangular matrices with ones on the diagonal form a group $P$ of 64 elements. Keep the
32 of them that have a 1 in row 1, column 2. Conjugate the other 32 by the matrix that adds row 3 to row 4. The result is again a
2-singular family of 64 matrices, but no double translate of a Sylow 2-subgroup. The reason is that all members fix the first unit
vector and send the second one to itself plus a multiple of the first. For such matrices the entry in row 1, column 2 behaves like a sign: it adds up
when they are multiplied. If two members differ in this entry, then their quotient is again such a matrix and has a 1 there, and for such a matrix this
forces even order. So one half can be conjugated while the other stays where it is.

## 5. Two lemmas

**Lemma 1.** Let $P$ be a Sylow $p$-subgroup of a finite group $G$.

- (a) Every double translate of $P$ is a $p$-singular family with $|P|$ members.
- (b) A double translate of $P$ that contains 1 is a Sylow $p$-subgroup.
- (c) If some $p$-singular family with $|P|$ members is not a double translate of a Sylow $p$-subgroup, then the largest $p$-singular
  families of $G$ are not exactly these double translates.

*Proof.* (a) For $u\ne v$ in $P$ we have $(aub)(avb)^{-1}=a(uv^{-1})a^{-1}$. This is conjugate to a nontrivial element of $P$, and its order is a
power of $p$ greater than 1. (b) If $1=aub$ with $u\in P$, then $b=u^{-1}a^{-1}$, so $aPb=aPa^{-1}$. (c) Suppose the largest families are exactly
the double translates. Then the largest size is $|P|$ by (a), so the given family is a largest one, and it would have to be a double
translate. $\square$

**Lemma 2.** Let $\lambda\in K$ be nonzero and $g\in GL_n(q)$. Then $\lambda g$ is $p$-singular if and only if $g$ is.

*Proof.* Let $p$ divide the order of $g$, and let $m$ be the order of $\lambda g$. Since $\lambda^{q-1}=1$, we get
$g^{m(q-1)}=(\lambda g)^{m(q-1)}=1$. So $p$ divides $m(q-1)$. It does not divide $q-1$, so it divides $m$. The converse follows with
$\lambda^{-1}$ in place of $\lambda$. $\square$

Rescaling therefore turns $p$-singular families into $p$-singular families. The number of members stays the same, because the quotient of
two distinct members is never a scalar matrix: scalar matrices have an order that divides $q-1$.

## 6. Proof of Theorems 1 and 2: the cases where they say "no"

From now on we number rows and columns from 0. Let $P$ be the group of upper triangular matrices with ones on the diagonal, and let
$E_{ij}$ be the matrix with a single 1 in place $(i,j)$.

**Step 1. Scalars, for $q\ge3$ and $n\ge2$.** Choose $\lambda\in K$ with $\lambda\ne0,1$ and $u\in P$ with $u\ne1$. Replace the member $u$ of $P$
by $\lambda u$. By Lemma 2 the result $F$ is a $p$-singular family with $|P|$ members, and it contains 1. If it were a double translate, it
would be a Sylow $p$-subgroup by Lemma 1(b), so $(\lambda u)^N=1$ for some power $N$ of $p$. We may take $N$ so large that $u^N=1$ as well, and
then $\lambda^N=1$. With $\lambda^{q-1}=1$ and $\gcd(N,q-1)=1$ this gives $\lambda=1$, a contradiction. This argument is in [2].

**Step 2. A map that detects $p$-singular matrices.** Let $n\ge3$, and let $L$ be the set of $g\in GL_n(q)$ whose column 0 is $e_0$ and whose
column 1 is $e_1+c(g)e_0$ for some $c(g)\in K$. Here $e_0,\dots,e_{n-1}$ are the unit vectors, so $c(g)$ is the entry of $g$ in place $(0,1)$. For
$g,h\in L$ we have $gh\,e_0=e_0$ and $gh\,e_1=g(e_1+c(h)e_0)=e_1+(c(g)+c(h))e_0$. So $L$ is a group that contains $P$, and
$$
c(gh)=c(g)+c(h).
$$
If $g\in L$ has order $m$, then $m\cdot c(g)=0$ in $K$. Hence
$$
c(g)\ne0\quad\text{implies that } g \text{ is } p\text{-singular}.
$$

**Step 3. Conjugating one part, for $n\ge4$ and every $q$.** Let $x=1+E_{32}$. It lies in $L$, and $c(x)=0$. Put
$$
F=\{g\in P:c(g)\ne0\}\ \cup\ \{xgx^{-1}:g\in P,\ c(g)=0\}.
$$
*$F$ is a $p$-singular family with $|P|$ members.* Take two different elements of $P$ and the two members of $F$ that come from them. If both
belong to the same part, then their quotient is a nontrivial element of $P$ or of $xPx^{-1}$. If they belong to different parts, then the
value of $c$ at the quotient is not zero, because $c(xgx^{-1})=c(g)=0$. In both cases the quotient is $p$-singular, and in particular it is not 1.

*$F$ is not a double translate.* It contains 1, so by Lemma 1(b) we have to show that it is not a subgroup. Let $t=1+E_{01}$ and $k=1+E_{23}$.
Both are in $P$, with $c(t)=1$ and $c(k)=0$, so $t$ and $y=xkx^{-1}$ belong to $F$. If $F$ is a subgroup, then it contains $ty$. Since $c(ty)=1$, this
means $ty\in P$, and so $y\in P$. But on the vectors $e_2,e_3$ the matrices $x$ and $k$ act as
$$
x:\begin{pmatrix}1&0\\1&1\end{pmatrix},\qquad k:\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad
xkx^{-1}:\begin{pmatrix}0&1\\-1&2\end{pmatrix}.
$$
So $y$ has the entry $-1\ne0$ in place $(3,2)$, below the diagonal, and is not in $P$.

This proves the "no" part of Theorem 1. The cases with $q\ge3$ are Step 1, and those with $q=2$ and $n\ge4$ are Step 3.

**Step 4. Failure up to scalars, for $n\ge3$ and $q\ge3$.** Choose $\lambda\in K$ with $\lambda\ne0,1$. Let $D$ be the diagonal matrix with $\lambda$ in
place $(2,2)$ and 1 in the other diagonal places. It lies in $L$, and $c(D)=0$. Put
$$
F=\{g\in P:c(g)=0\}\ \cup\ \{gD:g\in P,\ c(g)\ne0\}.
$$
*$F$ is a $p$-singular family with $|P|$ members.* Take different $g,h\in P$ and the members of $F$ that come from them. If
$c(g)=c(h)$, then either both are multiplied by $D$ or neither is, and the quotient is $gh^{-1}\ne1$ in $P$. If $c(g)\ne c(h)$, then the value of $c$ at
the quotient is $c(g)-c(h)\ne0$. In both cases the quotient is $p$-singular.

*$F$ is not Sylow up to scalars.* It contains 1 and $tD$, where $t=1+E_{01}$. Suppose that after rescaling, the members $\alpha\cdot1$ and
$\beta\cdot tD$ lie in a common double translate. By the proof of Lemma 1(a) their quotient $\mu tD$, with $\mu=\beta/\alpha$, is conjugate to an element
of a Sylow $p$-subgroup. So $(\mu tD)^N=1$ for some power $N$ of $p$, and we may take $N$ so large that $t^N=1$. The matrices $t$ and $D$ commute, so
$\mu^ND^N=1$. The diagonal entries in places $(0,0)$ and $(2,2)$ give $\mu^N=1$ and $\mu^N\lambda^N=1$. Hence $\lambda^N=1$, and $\lambda=1$ as in Step 1, a
contradiction.

This proves Theorem 2. For $q\ge3$ it is Step 4. For $q=2$ and $n\ge4$ the only nonzero scalar is 1, and the family of Step 3 does it.

## 7. Proof of Theorem 1: the two true cases

By Lemma 1(a) it is enough to prove two things for $G=GL_2(2)$ and $G=GL_3(2)$: a 2-singular family has at most $|P|$ members, and a 2-singular family $F$
with $|P|$ members is a double translate. For the second, choose $f\in F$ and replace $F$ by $Ff^{-1}$, which has the same quotients. So we may assume $1\in F$,
and we show that $F$ is a subgroup.

**Step 5. $GL_2(2)$.** This group has 6 elements and permutes the three nonzero vectors of $K^2$ in all possible ways. Its elements of even order are
the three transpositions, and $|P|=2$. If $a,b,c$ were distinct members of a 2-singular family, then $ab^{-1}$, $bc^{-1}$ and their product $ac^{-1}$
would all be transpositions. But a product of two transpositions is an even permutation. So there are at most two members, and a family $\{1,g\}$ with a
transposition $g$ is a subgroup.

**Step 6. $GL_3(2)$: a trace test.** This group has 168 elements, and $|P|=8$. If $g$ has even order, then $g$ has trace 1. Indeed, the characteristic
polynomial is $x^3+\operatorname{tr}(g)x^2+ax+1$. If the trace is 0, it is $x^3+1$ or $x^3+x+1$. These polynomials divide $x^3-1$ and $x^7-1$, so $g^3=1$ or
$g^7=1$, and the order of $g$ is odd.

**Step 7. $GL_3(2)$: at most eight members.** The group has a subgroup $H$ of order 21, the normaliser of a cyclic subgroup of order 7. If $g$ and $h$ are different
members of the same coset $Hr$, then $gh^{-1}\in H$ has odd order. So a 2-singular family has at most one member in each of the $168/21=8$ cosets.

**Step 8. $GL_3(2)$: equality.** Let $F$ be a 2-singular family with eight members and $1\in F$. It has exactly one member in each coset $Hr$, and by Step 6 any two
members $g,h$ satisfy $\operatorname{tr}(gh^{-1})=\operatorname{tr}(hg^{-1})=1$. A finite search lists all sets with these properties. It starts with 1 and adds one
member from each further coset, as long as the trace condition holds. In every case the resulting set of eight matrices is closed under multiplication, so it is a
subgroup of order 8. There are 21 such sets, the 21 Sylow 2-subgroups. The search is carried out inside Lean, and a separate program confirms it without using the
cosets or the trace test. $\square$

## 8. Proof of Theorem 3

**Step 9. A quadratic condition.** A matrix $x\in GL_2(q)$ is $p$-singular if and only if it is not a scalar matrix and its characteristic polynomial has a double
root. If there is a double root $\mu$, then $\mu\in K$ and $x=\mu(1+N)$ with $N^2=0$. For $N\ne0$ we have $(1+N)^p=1+pN=1$, so $1+N$ has order $p$, and $x$ is
$p$-singular by Lemma 2. If there are two different roots, then $x$ is diagonalisable over the field with $q^2$ elements, and its order divides $q^2-1$.

For $2\times2$ matrices let $B(x,y)=\operatorname{tr}(x\operatorname{adj}(y))$, where $\operatorname{adj}(y)$ is the adjugate, so that $y\operatorname{adj}(y)=\det y$. This is a symmetric bilinear form on the
four-dimensional space of $2\times2$ matrices. It is nondegenerate, and
$$
\det(x+y)=\det x+\det y+B(x,y),\qquad B(x,x)=2\det x.
$$
The quotient $gh^{-1}$ has trace $B(g,h)/\det h$ and determinant $\det g/\det h$. A characteristic polynomial $X^2-sX+d$ has a double root exactly when $s^2=4d$. So
$gh^{-1}$ is $p$-singular if and only if
$$
g,h\text{ are not proportional and } B(g,h)^2=4\det g\,\det h.
$$

Let $F$ be a $p$-singular family with at least two members, let $W$ be the subspace spanned by $F$, and let $R$ be the set of all $r\in W$ with $B(r,w)=0$ for every $w\in W$.

**Step 10. The last step in all cases.** *Suppose $W$ has dimension 2, and there are $g\in F$ and a nonzero $r\in R$ with $\det r=0$ such that every member of $F$ is a
nonzero multiple of some $g+cr$ with $c\in K$. Then $|F|\le q$, and if $|F|=q$, then $F$ is Sylow up to scalars.* Distinct members are not proportional, so
they have different values of $c$, and $|F|\le q$. Let $|F|=q$, so that every $c\in K$ occurs. Put $N=rg^{-1}$. Then $\det N=0$ and
$\operatorname{tr}N=B(r,g)/\det g=0$, so $N^2=0$. We have $g+cr=(1+cN)g$, and the matrices $1+cN$ form a subgroup of order $q$, which is a Sylow $p$-subgroup.

**Step 11. Even $q$.** Here the condition says $B(g,h)=0$, and also $B(x,x)=0$ for all $x$. So $B$ vanishes on $W$, that is, $R=W$. Since $B$ is nondegenerate on a
space of dimension 4, $W$ has dimension at most 2, and then exactly 2, because distinct members are not proportional. On $W$ the determinant is additive, and
$\det(ax)=a^2\det x$. So $x\mapsto\sqrt{\det x}$ is a linear map from $W$ to $K$. It is not zero, and its kernel is spanned by one matrix $r$. Fix $g\in F$. Every member
of $F$ has the form $ag+cr$ with $a\ne0$, and Step 10 applies.

**Step 12. Odd $q$: normalisation.** For members $g,h$ the product $\det g\det h$ is a nonzero square. So after rescaling, all members have the same determinant $\delta$. Then
$\langle x,y\rangle=B(x,y)/(2\delta)$ satisfies
$$
\langle g,g\rangle=1,\qquad\langle g,h\rangle=\pm1\qquad(g,h\in F).
$$
Every $r\in R$ has $2\det r=B(r,r)=0$. So $R$ contains no member of $F$, and $R\ne W$. Since $W$ is contained in the orthogonal space of $R$, which has dimension $4-\dim R$, and $R\subseteq W$, the
dimension of $R$ is at most 1.

**Step 13. Odd $q$, $\dim R=1$.** Now $\dim W\le3$. If it were 3, there would be two members $g,h$ whose classes form a basis of $W/R$, on which the form is nondegenerate. But its Gram
matrix has the diagonal entries 1 and the other entries $\varepsilon=\pm1$, and its determinant is $1-\varepsilon^2=0$. So $\dim W=2$. Fix $g\in F$ and let $R$ be spanned by $r$. A
member $h=ag+cr$ has $1=\langle h,h\rangle=a^2$, so $a=\pm1$, and Step 10 applies.

**Step 14. Odd $q$, $R=0$.** *In this case $|F|\le4$ if $p\ge5$, and $|F|\le5$ if $p=3$.* Let $d$ be the dimension of $W$, so $2\le d\le4$. Choose a basis $g_1,\dots,g_d$ of $W$ from $F$, with
signs such that $\langle g_1,g_i\rangle=1$ for all $i$. The Gram matrix $M$ of this basis is invertible, its entries are $\pm1$, and its diagonal, first row and first column consist of ones.
Every member $h$, the $g_i$ included, can be multiplied by $\pm1$ so that $\langle g_1,h\rangle=1$. It is then determined by the vector $\varepsilon=(1,\varepsilon_2,\dots,\varepsilon_d)$ of the values
$\langle g_i,h\rangle=\pm1$, and $\langle h,h\rangle=1$ means $\varepsilon M^{-1}\varepsilon^T=1$. Different members have different vectors, because they are not proportional.

- For $d=2$ all entries of $M$ are 1, so $M$ is not invertible.
- For $d=3$ there are only four vectors $\varepsilon$.
- For $d=4$ look at the three entries $\langle g_2,g_3\rangle$, $\langle g_2,g_4\rangle$, $\langle g_3,g_4\rangle$. If at most one of them is $-1$, then one of the rows 2, 3, 4 of $M$ equals the
  first row. If exactly two are $-1$, then two of the rows 2, 3, 4 are equal. Since $M$ is invertible, all three are $-1$. Then $M^2=4$, so $M^{-1}=M/4$. With
  $s=\varepsilon_2+\varepsilon_3+\varepsilon_4$ and $e=\varepsilon_2\varepsilon_3+\varepsilon_2\varepsilon_4+\varepsilon_3\varepsilon_4$ the condition $\varepsilon M\varepsilon^T=4$ becomes
  $4+2s-2e=4$, that is, $s=e$ in $K$. The possible pairs $(s,e)$ are $(3,3)$, which occurs for one vector, $(1,-1)$ for three, $(-1,-1)$ for three, and $(-3,3)$ for one. The second pair is
  excluded because $2\ne0$. The last is possible only if $6=0$ in $K$, that is, $p=3$. This leaves four vectors for $p\ge5$ and five for $p=3$.

**Step 15. Conclusion for $q\ne3$.** For odd $q\ne3$ we have $q\ge5$ if $p\ge5$, and $q\ge9$ if $p=3$. So the families of Step 14 have fewer than $q$ members. Together with Steps 10, 11 and 13 this
shows that every $p$-singular family has at most $q$ members, and that those with $q$ members are Sylow up to scalars. Conversely, a $p$-singular family that is Sylow up to scalars has
$|P|=q$ members.

**Step 16. $q=3$.** The group $GL_2(3)$ permutes the four lines through 0 in $K^2$. The scalar matrices $\pm1$ act trivially, and every permutation of the four lines occurs. By Lemma 2 and its
proof, a matrix is 3-singular exactly when its permutation is, that is, when the permutation is a 3-cycle. The 3-cycles are the elements of the alternating group $A_4$ outside the normal subgroup $V$
of order 4. So a set of permutations is a 3-singular family exactly when it lies in one coset of $A_4$ and has at most one member in each coset of $V$. Each of the two cosets of $A_4$ consists of
three cosets of $V$. This gives at most 3 members, and $2\cdot4^3=128$ families with 3 members. Each member comes from two matrices, so there are $128\cdot2^3=1024$ families of matrices.

There are 4 Sylow 3-subgroups. The double translates are the right cosets of these subgroups, because $aPb=(aPa^{-1})ab$, and a set $C$ is a coset of only one of them, namely of $\{xy^{-1}:x,y\in C\}$. This gives $4\cdot24/3=32$ double translates among the permutations, hence $32\cdot2^3=256$ families that are
Sylow up to scalars, and $4\cdot48/3=64$ double translates among the matrices. $\square$

## 9. A remark on permutations

The companion Conjecture 16 of [1] says the same for the symmetric groups $S_n$ and $p=2$. It has been refuted by others. A. Wilms [3] found a 2-singular family in $S_7$ that is larger than a
Sylow 2-subgroup. K. Buehler [4] gave largest families in $S_5$ and $S_6$ that are not double translates, and showed that the size part fails for many further $n$. The idea of Step 3 adds one statement for all $n\ge5$.

**Proposition 4.** For every $n\ge5$ there is a 2-singular family in $S_n$ that has as many members as a Sylow 2-subgroup and is not a double translate of one.

*Proof.* Odd permutations have even order, so the sign plays the role of $c$. Let $a,b,c,d,e$ be five different points, and let $P$ be a Sylow 2-subgroup that contains $k=(a\,b)(c\,d)$. All Sylow
2-subgroups are conjugate, and one of them contains a transposition, so $P$ contains a transposition $t$. Let $x=(d\,e)(a\,b)$, and let $F$ consist of the odd elements of $P$ and of the elements $xgx^{-1}$ with $g\in P$ even. As in
Step 3, $F$ is a 2-singular family with $|P|$ members, and it contains 1. If it were a subgroup, then $t\cdot xkx^{-1}$ would be an odd member and hence in $P$, so $xkx^{-1}=(a\,b)(c\,e)$ would be in $P$. Then $P$ would contain
$k\cdot xkx^{-1}=(c\,d)(c\,e)$, which has order 3. This is impossible. $\square$

If $n\ge8$ is a power of 2, then the Sylow 2-subgroups do have the largest possible size $2^{n-1}$, by Theorem 2 of [1]. So for these $n$ there are largest families of another shape.

## 10. What remains open

The question about size is open: we do not know whether $q^{n(n-1)/2}$ is the largest size of a $p$-singular family in $GL_n(q)$ for all $n\ge3$. It is the largest size in these cases.

- $n=2$, by Theorem 3.
- $GL_3(2)$, by Theorem 1.
- $GL_4(2)$, by Lindzey's theorem. This group is isomorphic to the alternating group $A_8$. If $F\subseteq A_8$ is a 2-singular family and $\tau$ is a transposition, then $F\cup F\tau$ is a 2-singular family in
  $S_8$, since odd permutations have even order. So $2|F|\le2^7$ by Theorem 2 of [1], and $|F|\le64=2^6$.
- $GL_3(3)$, by an exhaustive computer search, which is included with this study but is not a written proof. It found the largest size 27. The same value
  was reported before in [2].

A second open question is what all $p$-singular families of the size of a Sylow subgroup look like for $n\ge3$. Steps 1, 3 and 4 only give some of them.

## 11. What Lean checks

The Lean 4 proof covers these statements, for every finite field $K$ of characteristic $p$.

- Theorem 1, both the exact list of cases and the family in all other cases.
- Theorem 2, and its consequence that for $n\ge3$ the version up to scalars is true exactly for $(n,q)=(3,2)$.
- Proposition 4.
- The order $q^{n(n-1)/2}$ of the Sylow $p$-subgroups of $GL_n(q)$.

These parts are written only: Lemma 2 for a general matrix, with the remark after it (Lean proves the case that Step 1 uses), Theorem 3 with all of Section 8, the number 21 in Step 8, the entries "up to scalars" for $n=2$ in the table, the examples in Section 4, the consequence for powers of 2 in Section 9, and
Section 10. A small program confirms the examples, the numbers in Theorem 3 for $q=3$, Theorem 3 for $q=2,5,7$, and Steps 7 and 8.

## 12. Prior work and credit

- The question, the conjecture, the bound $q^{n^2-n}$ and the theorem on $S_n$ are due to Lindzey [1].
- The refutation of the characterisation, the example in $GL_2(3)$ and Step 1 for all $q\ge3$ were published by Javiops [2] before this study. We found the argument again on our own and learned of [2] afterwards. The
  same source reports that uniqueness holds for $GL_2(2)$ and $GL_3(2)$ by computer. It also reports the largest size 27 in $GL_3(3)$, with 1612 largest families through 1 against 52 Sylow subgroups modulo scalars, and suggests from
  this that uniqueness fails modulo scalars. For $n=2$ it reports the largest size $q$ for $q\in\{2,3,4,5,7,8,9,11,13\}$, the numbers 1024 and 64 for $GL_2(3)$, and that uniqueness modulo scalars holds
  for $q=2,5,7$ and fails for $q=3$. Theorem 3 proves this pattern for every $q$.
- The counterexamples to the companion conjecture on permutations are due to Wilms [3] and Buehler [4].

We found no earlier proof of Theorem 1 for $q=2$, of Theorem 2, of Theorem 3 or of Proposition 4 for all $n\ge5$. Novelty is not established. The proofs use standard tools, and a specialist would find each step routine.

## 13. Limits

- The question about the largest size for $n\ge3$ is not settled here.
- The case $GL_3(2)$ rests on a finite search and not on a conceptual argument.
- We compared our reading with the first arXiv version, the only one listed on 25 December 2026. We could not read the journal version.

## 14. References

[1] N. Lindzey. *An eventown result for permutations.* [arXiv:2601.12613v1](https://arxiv.org/abs/2601.12613v1), January 2026. Published in Proceedings of the American Mathematical Society 155, 1007–1022,
[doi:10.1090/proc/17883](https://doi.org/10.1090/proc/17883).

[2] Javiops. *Lindzey's conjecture on extremal p-singular families of GL_n(q).* Result 17 of the repository conjeturas-resultados,
[GitHub](https://github.com/Javiops/conjeturas-resultados/tree/main/results/lindzey-p-singular-families-gl), 4 December 2026.

[3] A. Wilms. *eventown7-lean.* [GitHub](https://github.com/8xp4jtb47i5h/eventown7-lean), November 2026.

[4] K. Buehler. *Halving the eventown bound: even-cycle-intersecting families of permutations and exact values.* Version 10, [doi:10.5281/zenodo.25544673](https://doi.org/10.5281/zenodo.25544673), 22 December 2026.
