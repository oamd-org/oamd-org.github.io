# When more than n sets of odd size k force five odd intersections

*The answer to a question of J. O'Neill depends on the remainder of k modulo 4*

**Summary.** Suppose that $\mathcal F$ consists of more than $n$ subsets of an $n$-element set, all of the same odd size $k$. A classical theorem says that two of them meet in an odd number of points. J. O'Neill proved that at least three pairs do, and asked whether there are at least four such pairs for $k=3$ and at least five for larger $k$. We show that five pairs are forced for every $n$ if $k\equiv1\pmod4$. If $k\equiv3\pmod4$, three pairs can be enough, for infinitely many $n$. For $k=3$ an example in O'Neill's own paper already shows this with $n=5$. Lean checks Theorems A and B and the answer to the question. Theorem C and the least values have written proofs only.

## 1. The question

**Clubs in a town.** A town has $n$ inhabitants. Every club has an odd number of members, and any two different clubs share an even number of members. How many clubs can there be? At most $n$. This is the *oddtown theorem*, found independently by Berlekamp and by Graver, as the source [1] reports. The bound is reached, for example by $n$ clubs with one member each.

So if there are more than $n$ clubs of odd size, some two of them share an odd number of members. How many such pairs must there be?

**Notation.** Let $[n]=\{1,\dots,n\}$. For a family $\mathcal F$ of different sets let $\mathrm{op}(\mathcal F)$ be the number of pairs $\{A,B\}$ of different members of $\mathcal F$ such that $|A\cap B|$ is odd. We call them the *odd pairs* of $\mathcal F$. We write $\binom{[n]}k$ for the family of all subsets of $[n]$ with $k$ elements.

O'Neill [1] proved that $\mathrm{op}(\mathcal F)\ge3$ if $\mathcal F$ consists of more than $n$ subsets of $[n]$ of odd size, and that this is best possible. One of the examples for this consists of six triples in $[5]$ (p. 2 of [1], see Section 3). The concluding remarks then ask about sets of equal size (Problem 3 on p. 7 of version 2 on arXiv):

> Let $k\ge3$ be odd. If $\mathcal F\subset\binom{[n]}k$ is such that $|\mathcal F|\ge n+1$, then is $\mathrm{op}(\mathcal F)\ge4$ for $k=3$ and $\mathrm{op}(\mathcal F)\ge5$ otherwise?

After the question the paper gives a family of six triples in $[5]$ with four odd pairs. It also gives, for every odd $k\ge5$, a family of $2k+3$ sets of size $k$ in $[2k+2]$ with five odd pairs. So the numbers 4 and 5 in the question could not be larger. However, the six triples on p. 2 have only three odd pairs. So they already answer the question for $k=3$. The paper does not point this out.

**Why it matters.** Statements of this kind are called *supersaturation*. A classical theorem says that a forbidden pattern must appear as soon as a family is too large. Supersaturation asks how often it must appear. The proof of the oddtown theorem uses only linear algebra modulo 2. Here the sizes modulo 4 decide the answer.

## 2. The results

**Theorem A.** Let $\mathcal F$ be a family of more than $n$ subsets of $[n]$ such that $|A|\equiv1\pmod4$ for all $A\in\mathcal F$. Then $\mathrm{op}(\mathcal F)\ge5$.

The sizes in Theorem A may differ.

**Theorem B.** Let $k\equiv3\pmod4$. Then there are infinitely many $n$ with a family $\mathcal F\subset\binom{[n]}k$ such that $|\mathcal F|=n+1$ and $\mathrm{op}(\mathcal F)=3$.

**Corollary.** Let $k\ge3$ be odd. The answer to the question is yes for every $n$ if $k\equiv1\pmod4$. It is no if $k\equiv3\pmod4$. The least value of $\mathrm{op}(\mathcal F)$, over all $n$ and all $\mathcal F\subset\binom{[n]}k$ with $|\mathcal F|>n$, is 5 in the first case and 3 in the second.

The first two statements follow from the theorems, because three is less than four and five. For $k=3$ the answer no is already contained in [1]. The least values also need O'Neill's bound 3 and the family with five odd pairs (Section 3).

**Theorem C.** Let $k\equiv3\pmod4$, let $\mathcal F\subset\binom{[n]}k$ with $|\mathcal F|>n$, and suppose that $\mathrm{op}(\mathcal F)=3$. Then $|\mathcal F|=n+1$ and $n\equiv1\pmod4$.

So for the other values of $n$ at least four odd pairs are forced. Lean checks Theorems A and B and the first two statements of the corollary. It does not check Theorem C or the least values.

## 3. Examples

**Three odd pairs with $k=3$.** Take the six triples in $[5]$ that contain the point 5:

$$\{1,2,5\},\ \{3,4,5\},\quad\{1,3,5\},\ \{2,4,5\},\quad\{1,4,5\},\ \{2,3,5\}.$$

There are $6=n+1$ sets. The two triples in each of the three groups share only the point 5. Two triples from different groups share the point 5 and one more. So there are exactly three odd pairs, and not four. Up to the names of the points, this is O'Neill's family $\mathcal X$ on p. 2 of [1]. It is also the first case of a later construction of Wei, Zhao, Zhang and Ge ([2], Construction III.1 with $s=1$ and $n=5$).

**Five odd pairs.** Take the five sets $\{1\},\dots,\{5\}$ and the set $[5]$. All sizes are 1 modulo 4, there are $6=n+1$ sets, and the odd pairs are the five pairs that contain $[5]$. So Theorem A cannot be improved. With equal sizes this is shown by the family in [1] for odd $k\ge5$: take all $k$-subsets of $P=\{1,\dots,k+1\}$, all $k$-subsets of $Q=\{k+2,\dots,2k+2\}$, and the set $E=\{1,\dots,k-2\}\cup\{k+2,k+3\}$. Two $k$-subsets of $P$ share $k-1$ points, which is an even number, and the same holds for $Q$. The set $E$ shares $k-2$ points with $P\setminus\{i\}$ for the three points $i\in P\setminus E$ and $k-3$ points for the others. It shares one point with $Q\setminus\{i\}$ for the two points $i\in Q\cap E$ and two points for the others. So there are $3+2=5$ odd pairs.

## 4. Proof of Theorem B

**The case $k=3$.** This is the first example above, with $n=5$.

**The case $k=4t+3$ with $t\ge1$.** Let the ground set be the disjoint union of sets $D,Y,A_1,A_2,B_1,B_2$ with

$$|D|=4,\quad|Y|=1,\quad|A_1|=|A_2|=2t,\quad|B_1|=2t+1,\quad|B_2|=2t-1.$$

It has $n=8t+5=2k-1$ points. Take the following sets.

1. $P\cup A_1\cup B_1$ for the six pairs $P\subset D$.
2. $D\cup A_1\cup(A_2\setminus\{a\})$ for $a\in A_2$.
3. $Y\cup\{a\}\cup A_2\cup B_1$ for $a\in A_1$.
4. $D\cup(B_1\setminus\{b\})\cup B_2$ for $b\in B_1$.
5. $D\cup Y\cup A_1\cup(B_2\setminus\{b\})$ for $b\in B_2$.

There are $6+2t+2t+(2t+1)+(2t-1)=8t+6=n+1$ of them. Each has $4t+3=k$ points. Two different sets of type 1 share $|P\cap P'|+4t+1$ points. This is odd exactly when $P\cap P'$ is empty, and $D$ has three partitions into two pairs. All other intersections are even:

- type 1 with type 2: $2+2t$; with type 3: $1+(2t+1)$; with type 4: $2+2t$; with type 5: $2+2t$;
- type 2 with type 2: $4+2t+(2t-2)$; with type 3: $1+(2t-1)$; with type 4: $4$; with type 5: $4+2t$;
- type 3 with type 3: $1+2t+(2t+1)$; with type 4: $2t$; with type 5: $1+1$;
- type 4 with type 4: $4+(2t-1)+(2t-1)$; with type 5: $4+(2t-2)$;
- type 5 with type 5: $4+1+2t+(2t-3)$.

All these numbers are smaller than $k$, so the sets are different. Hence $\mathrm{op}(\mathcal F)=3$.

**Larger $n$.** Add $k+1$ new points and all $k$-subsets of the set of new points. This gives $k+1$ new sets. Two of them share $k-1$ points, an even number, and they are disjoint from the old sets. So $n$ and $|\mathcal F|$ grow by $k+1$ and the number of odd pairs does not change. Repeat this. $\square$

## 5. Proof of Theorem A

We identify a subset of $[n]$ with a vector in $\mathbf F_2^n$. Then $x+y$ is the symmetric difference. Let $x\cdot y$ be the parity of $|x\cap y|$. We say that $x$ *meets* $y$ *evenly* or *oddly*. We often use that

$$|x+y|=|x|+|y|-2|x\cap y|.\qquad(1)$$

Call a family $W$ of subsets of $[n]$ *orthogonal* if all its members have size 1 modulo 4 and any two different members meet evenly. A member of an orthogonal family meets itself oddly. The plan is as follows. If $\mathcal F$ has at most four odd pairs, it contains an orthogonal family that is almost as large as possible. This family can be completed, and then every other member of $\mathcal F$ has many odd partners.

**Step 1. A sum.** Let $W$ be orthogonal and let $y\subset[n]$ meet every member of $W$ evenly. Then, with $i^2=-1$,

$$\sum_{u\subset[n]}(-i)^{|u|}(-1)^{u\cdot y}\prod_{w\in W}\bigl(1+(-1)^{u\cdot w}\bigr)=(1-i)^n\,i^{|y|}\,(1+i)^{|W|}.\qquad(2)$$

We use induction on $|W|$. If $W$ is empty, the sum is a product over the points of $[n]$. A point outside $y$ gives the factor $1-i$, and a point of $y$ gives $1+i=i(1-i)$. This is (2). Now let (2) hold for $W$, and let $W\cup\{w\}$ be orthogonal with $w\notin W$. Let $y$ meet all its members evenly. The left side for $W\cup\{w\}$ and $y$ is the left side for $W$ and $y$ plus the left side for $W$ and $y+w$. The set $y+w$ meets the members of $W$ evenly, and $|y+w|\equiv|y|+1\pmod4$ by (1), since $|y\cap w|$ is even. So the right side is multiplied by $1+i$.

**Step 2. A count.** For $W$ and $y$ as in Step 1,

$$\sum_{u\subset[n]}(-1)^{u\cdot y}\prod_{w\in W}\bigl(1+(-1)^{u\cdot w}\bigr)=\begin{cases}2^n&\text{if }y=\emptyset,\\0&\text{if }y\ne\emptyset.\end{cases}\qquad(3)$$

The induction is the same. For empty $W$ the sum is again a product, and a point of $y$ gives the factor 0. In the induction step $y+w$ is not empty, because $w$ meets $y$ evenly and itself oddly.

The product in (3) is $2^{|W|}$ if $u$ meets all members of $W$ evenly, and 0 otherwise. So (3) with $y=\emptyset$ says that exactly $2^{n-|W|}$ sets $u$ meet all members of $W$ evenly. One of them is $u=\emptyset$. Hence $|W|\le n$. If $|W|=n$, then only the empty set meets all members of $W$ evenly.

**Step 3. Completion.** Let $W$ be orthogonal with $n-3\le|W|\le n$. Then $W$ is contained in an orthogonal family $B$ with $|B|=n$.

Let $j=n-|W|$. There is nothing to do for $j=0$. For $j\in\{1,2,3\}$ we use (2) with $y=\emptyset$ and divide by $2^{|W|}=(1-i)^{|W|}(1+i)^{|W|}$. The sum of $(-i)^{|u|}$ over all $u$ that meet all members of $W$ evenly is $(1-i)^j$, that is $1-i$, $-2i$ or $-2-2i$. The imaginary part is negative. So one of these sets $u$ has $|u|\equiv1\pmod4$. It is not in $W$, because it would then meet itself evenly. So $W\cup\{u\}$ is orthogonal. Repeat this until there are $n$ sets.

**Step 4. Many odd partners.** Let $B$ be orthogonal with $|B|=n$, and let $v\subset[n]$ with $|v|\equiv1\pmod4$ and $v\notin B$. Then $v$ meets at least five members of $B$ oddly.

Let $N$ be the set of members of $B$ that $v$ meets oddly, and let $x$ be the sum of the members of $N$ in $\mathbf F_2^n$. By (1), applied repeatedly, $|x|\equiv|N|\pmod4$. Moreover $x$ meets the members of $N$ oddly and the other members of $B$ evenly. So $v+x$ meets all members of $B$ evenly, and $v=x$ by Step 2. Therefore $|N|\equiv|v|\equiv1\pmod4$. If $|N|=1$, then $v=x$ is the only member of $N$ and lies in $B$, which was excluded. So $|N|\ge5$.

**Step 5. The end.** Let $|\mathcal F|>n$ and suppose that $\mathrm{op}(\mathcal F)\le4$. Remove one set from each odd pair. What remains is an orthogonal family $W\subset\mathcal F$ with $|W|\ge|\mathcal F|-4\ge n-3$, and $|W|\le n$ by Step 2. Let $B\supset W$ be the family from Step 3. Let $s$ be the number of members of $\mathcal F$ that are not in $B$. Then $s\ge1$, because $|\mathcal F|>n=|B|$. Also $s\le4$, because $W\subset B$. The number of members of $B$ that are not in $\mathcal F$ is $n-(|\mathcal F|-s)\le s-1$.

By Step 4, each of the $s$ members of $\mathcal F$ outside $B$ meets at least $5-(s-1)=6-s$ members of $\mathcal F\cap B$ oddly. These pairs are all different, since each of them has exactly one set in $B$. So

$$\mathrm{op}(\mathcal F)\ge s(6-s)\ge5\qquad\text{for }s=1,2,3,4.$$

The values are 5, 8, 9, 8. This contradicts $\mathrm{op}(\mathcal F)\le4$. $\square$

**Where 1 modulo 4 is used.** For sizes 3 modulo 4 the completion in Step 3 can fail. Remove one triple from each odd pair in the first example, so that $\{1,2,5\}$, $\{1,3,5\}$ and $\{1,4,5\}$ remain. They meet pairwise evenly, and $n-3\le3\le n$. But the only sets that meet all three evenly are $\emptyset$, $\{1,5\}$, $\{1,2,3,4\}$ and $\{2,3,4,5\}$. All of them have even size. So no fourth set of odd size can be added.

## 6. Proof of Theorem C

Let $k\equiv3\pmod4$, $|\mathcal F|>n$ and $\mathrm{op}(\mathcal F)=3$.

**The number of sets.** If $|\mathcal F|\ge n+2$, remove a set that belongs to an odd pair. More than $n$ sets of odd size remain, with at most two odd pairs. This contradicts O'Neill's bound. So $|\mathcal F|=n+1$.

**The three odd pairs are disjoint.** The $n+1$ members of $\mathcal F$ are linearly dependent in $\mathbf F_2^n$. So there is a nonempty $S\subset\mathcal F$ with sum $\emptyset$. Let $e$ be the number of odd pairs inside $S$. A member of $S$ meets itself oddly and the sum of $S$ evenly. So it belongs to an odd number of odd pairs inside $S$. A member of $\mathcal F$ outside $S$ has an even number of odd partners in $S$. If we count the odd pairs inside $S$ from both ends, we see that $|S|$ is even. By (1), applied repeatedly,

$$0\equiv k|S|-2\sum_{\{A,B\}\subset S}|A\cap B|\equiv k|S|+2e\pmod4.$$

So $|S|/2$ and $e$ have the same parity. Two different sets do not have the sum $\emptyset$, so $|S|\ge4$. Each member of $S$ is in an odd pair inside $S$, so $|S|/2\le e\le3$. This leaves two cases. If $|S|=6$, then $e=3$ and the three odd pairs are disjoint. If $|S|=4$, then $e=2$, and these two pairs are disjoint. The third odd pair has at most one member in $S$, since $e=2$. It does not have exactly one member in $S$, because the other member would then have exactly one odd partner in $S$. So it is disjoint from $S$. In both cases the odd pairs are $\{U_1,W_1\},\{U_2,W_2\},\{U_3,W_3\}$ with six different sets.

**A set that meets everything evenly.** Let $d=U_1+W_1$. It is not empty. It meets $U_1$ and $W_1$ evenly, because each of these sets meets both itself and the other one oddly. It meets all other members of $\mathcal F$ evenly as well. Moreover $|d|=2(k-|U_1\cap W_1|)\equiv0\pmod4$, because $k$ and $|U_1\cap W_1|$ are odd.

Let $\mathcal E=\mathcal F\setminus\{W_1,W_2,W_3\}$. These are $n-2$ sets of size $k$ that meet pairwise evenly, and all of them meet $d$ evenly. The $n-1$ vectors in $\mathcal E\cup\{d\}$ are linearly independent. Indeed, if a sum of some of them is $\emptyset$, then no $A\in\mathcal E$ occurs in it, because $A$ meets itself oddly and the others evenly; and $d\ne\emptyset$. So they form a basis of the space $d^\perp$ of all $x$ with $x\cdot d=0$, which has dimension $n-1$.

**Two ways to compute a sum.** Let $x$ be the sum of $r$ different members of $\mathcal E$. By (1), $|x|\equiv kr\equiv3r\pmod4$ and $|x+d|\equiv|x|\pmod4$. Hence

$$\sum_{x\in d^\perp}i^{|x|}=2\sum_{r}\binom{n-2}r i^{3r}=2(1-i)^{n-2}.$$

On the other hand,

$$\sum_{x\in d^\perp}i^{|x|}=\frac12\sum_{x\subset[n]}i^{|x|}\bigl(1+(-1)^{x\cdot d}\bigr)=\frac12\Bigl((1+i)^n+(1+i)^{n-|d|}(1-i)^{|d|}\Bigr)=(1+i)^n,$$

because $(1-i)^4=(1+i)^4$ and $4$ divides $|d|$. So $2(1-i)^{n-2}=(1+i)^n$. We divide by $(1+i)^{n-2}$ and use $(1+i)^2=2i$ and $(1-i)/(1+i)=-i$. This gives $(-i)^{n-2}=i=(-i)^3$. So $n-2\equiv3$ and $n\equiv1\pmod4$. $\square$

## 7. What Lean checks

The file `lean/Main.lean` proves the following in Lean 4 with Mathlib. The number $\mathrm{op}(\mathcal F)$ is defined there as the number of two-element subfamilies $\{A,B\}$ of $\mathcal F$ with $|A\cap B|$ odd.

- Theorem A, for every finite ground set (`five_le_op`).
- Theorem B: for $k\equiv3\pmod4$ and every $N$ there are $n\ge N$ and a family with $n+1$ members, all of size $k$, and exactly three odd pairs (`three_odd_pairs_large`). The six triples are `small_spec`.
- For odd $k$: at least five odd pairs are forced for every $n$ if and only if $k\equiv1\pmod4$ (`uniform_iff`). This includes $k=1$, where there is no family with more than $n$ sets, so the statement holds trivially.

The file `lean/Audit.lean` states these results again with $\mathrm{op}(\mathcal F)$ written out. It also states O'Neill's question as printed, with 4 for $k=3$ and 5 for larger $k$, and proves that the answer is yes exactly when $k\equiv1\pmod4$ (`printed_question`).

**Written proof only, not checked in Lean:** Theorem C, the example with five singletons, the family with five odd pairs for equal sizes, and the least values in the corollary. O'Neill's bound 3 is quoted from [1]. The proof of Theorem C and the least value 3 use it. The program `tests/check.py` counts the odd pairs in the examples, for $k\le35$ in Theorem B and $k\le21$ in the family from [1]. It also finds the least number of odd pairs in four small cases by exhaustive search (Section 9). These are tests and not proofs.

## 8. Prior work and credit

- **The question, the bound 3 for odd sizes, and the family with five odd pairs for odd $k\ge5$** are due to O'Neill [1].
- **The six triples with three odd pairs, and so the answer for $k=3$,** are due to O'Neill as well. They are the family $\mathcal X$ on p. 2 of [1], an example for the bound 3. The paper does not connect them with the question.
- **Families with more sets.** Wei, Zhao, Zhang and Ge [2] show that a family of $n+s$ subsets of $[n]$ of odd size, $1\le s\le n-4$, has at least $s+2$ odd pairs, and that this is best possible. This disproves another conjecture from [1]. The six triples are the case $s=1$, $n=5$ of their Construction III.1. The paper does not mention the question about equal sizes.
- **The oddtown theorem** is due to Berlekamp and to Graver. We know their papers through [1].
- **Steps 1 to 3 are a special case of a known theorem.** The size of a set modulo 4 is a quadratic form on $\mathbf F_2^n$ with values modulo 4. Brown [3] gave such forms an invariant modulo 8. For a given space with its product this invariant determines the form up to isomorphism, and it adds up over orthogonal sums. We know this through Kirby and Melvin ([4], Section 3). If $W$ is orthogonal with $n-j$ members, then the sets that meet all members of $W$ evenly form a space of dimension $j$ with invariant $j$. For $j\le3$ there is only one such form, and it has a basis of $j$ sets of size 1 modulo 4 that meet pairwise evenly. This is Step 3. An expert in this theory gets Theorem A from it in about ten lines, with a count like that in Steps 4 and 5. The last part of the proof of Theorem C also follows. The sets that meet all members of $\mathcal E$ evenly form a space of dimension 2 with invariant $2n-2$, and only the empty set in this space meets all its members evenly. Such a space has invariant 0 if it contains a nonempty set $d$ with $|d|\equiv0\pmod4$. So $2n-2\equiv0\pmod8$. Our proofs do not quote this theorem and compute with sums of powers of $i$. These sums are not new either: Kirby and Melvin use the same kind of sum to show that the invariant adds up. The families of Theorem B do not follow from this theory.

We found no earlier proof of Theorem A, of Theorem B for $k\ge7$, or of Theorem C. Novelty is not established. The file `novelty_assessment.md` describes the search and its gaps.

## 9. Limits and open points

- For a given $n$ the least number of odd pairs is not determined in general. It can be larger than 5. An exhaustive search gives the least values 6 and 9 for $k=3$ with $n=6$ and $n=7$, and 8 for $k=5$ with $n=7$.
- For $k\equiv3\pmod4$, Theorem C gives only a necessary condition on $n$. For $k=3$ our examples have $n=5+4j$ with $j\ge0$, so three odd pairs occur exactly when $n\equiv1\pmod4$ and $n\ge5$. For $k\ge7$ our examples have $n=2k-1+j(k+1)$ with $j\ge0$. We do not know for which other $n\equiv1\pmod4$ three odd pairs are possible.
- We consider families with more than $n$ sets. How the least number of odd pairs grows with $|\mathcal F|-n$ for equal sizes is not studied here.

## References

1. J. O'Neill, [A short note on supersaturation for oddtown and eventown](https://doi.org/10.1016/j.dam.2023.03.003), Discrete Applied Mathematics 334 (2023) 63–67. We used [arXiv:2109.09925v2](https://arxiv.org/abs/2109.09925v2) and did not see the journal version.
2. X. Wei, Y. Zhao, X. Zhang, G. Ge, [On supersaturation for oddtown and eventown](https://doi.org/10.1137/23M1586781), SIAM Journal on Discrete Mathematics 39(4) (2025) 2311–2327. We used [arXiv:2302.05586v2](https://arxiv.org/abs/2302.05586v2).
3. E. H. Brown, [Generalizations of the Kervaire invariant](https://doi.org/10.2307/1970804), Annals of Mathematics 95 (1972) 368–383. Not read, cited through [4].
4. R. Kirby, P. Melvin, [Local surgery formulas for quantum invariants and the Arf invariant](https://doi.org/10.2140/gtm.2004.7.213), Geometry & Topology Monographs 7 (2004) 213–233. We used [arXiv:math/0410358](https://arxiv.org/abs/math/0410358).
