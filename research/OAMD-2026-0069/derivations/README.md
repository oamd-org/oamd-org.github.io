# The random-order bound for permanents is not the best row-by-row bound

AI-generated. No human has reviewed this text and it has not been peer reviewed. Novelty is not established.

## 1. The question

Take a square table of nonnegative numbers. Choose one entry from every row, so that no two chosen entries share a column, and multiply them. The sum of these products over all possible choices is the permanent of the table. If the entries are $0$ and $1$, it counts the ways to pair every row with its own column. The permanent is hard to compute, so simple upper bounds are useful.

A natural kind of bound gives a number to each row and multiplies these numbers. We call a rule of this kind a row factor. The number may depend only on the entries of the row, not on their order, and additional zeros must not change it. The bound must hold for tables of every size. The Brégman–Minc inequality for tables of zeros and ones is a bound of this kind.

One strong row factor comes from an entropy argument in which the rows are revealed in random order. We write $\mathcal R$ for it. In a preprint of 24 December 2026, T. Nguyen [1] proved that $\mathcal R$ is at least as good as two other bounds, which Gurvits and Samorodnitsky had conjectured. The list of open problems at the end (Section 11, item 5, of version 1) asks:

> Among all functions $\mathcal N$ on nonnegative vectors, symmetric and unchanged by adding zero coordinates, for which $\mathrm{per}\,A\le\prod_i\mathcal N(a_i)$ holds in every dimension, is $\mathcal R$ minimal at vectors that are not uniform on their support? It is minimal at uniform vectors, by $J_k$.

Here $a_i$ is row $i$ of $A$, a vector is uniform on its support if its nonzero entries are all equal, and $J_k$ is the $k\times k$ table of ones.

The answer is no in general. For rows with one entry $1$ and two entries $t$, where $0<t\le1/20$, we give an explicit row factor with a smaller value (Theorem 1). For rows with two nonzero entries the answer is yes (Theorem 2). Theorem 3, which has a written proof only, decides every vector.

## 2. Definitions and results

Logarithms are natural and $0\log 0=0$. Let $A$ be a nonnegative $n\times n$ matrix with rows $a_1,\dots,a_n$, and

$$\mathrm{per}\,A=\sum_{\sigma}\prod_{i=1}^n a_{i\,\sigma(i)},$$

where $\sigma$ runs over the permutations of $1,\dots,n$. A **row factor** is a function $\mathcal N$ with values in $[0,\infty)$, defined on nonnegative vectors of every length, which is symmetric, does not change when a zero coordinate is added, and satisfies $\mathrm{per}\,A\le\prod_i\mathcal N(a_i)$ for every $n$ and every nonnegative $n\times n$ matrix $A$.

For a probability vector $p$ put

$$\Lambda(p)=\sum_j p_j\,\mathbb E_\pi\log\frac{p(\pi_{\ge j})}{p_j},$$

where $\pi$ is a uniformly random order of the coordinates and $p(\pi_{\ge j})$ is the sum of $p_j$ and of all $p_l$ with $l$ after $j$. For a nonzero vector $a\ge0$ put

$$\log\mathcal R(a)=\max_p\Bigl\{\Lambda(p)+\sum_j p_j\log a_j\Bigr\},$$

the maximum over all probability vectors $p$ that vanish where $a$ vanishes. For the zero vector put $\mathcal R(0)=0$. The source shows that $\mathcal R$ is a row factor (Proposition 1.1 there, stated for nonzero rows and described as implicit in work of Anari and Rezaei [2]).

We say that $\mathcal R$ is **minimal at** $a$ if $\mathcal N(a)\ge\mathcal R(a)$ for every row factor $\mathcal N$. This is what $J_k$ shows at uniform vectors: if $a$ has $k$ entries, all equal to $1$, then $\mathcal N(a)^k\ge\mathrm{per}\,J_k=k!=\mathcal R(a)^k$.

**Theorem 1.** Let $0<t\le\frac1{20}$. There is a row factor $\mathcal N$ with

$$\mathcal N(1,t,t)=\exp\Bigl(t^2+\frac{4t^3}{1-2t}\Bigr)<\mathcal R(1,t,t).$$

So $\mathcal R$ is not minimal at $(1,t,t)$.

**Theorem 2.** Let $a,b>0$. Every row factor satisfies $\mathcal N(a,b)\ge\mathcal R(a,b)$. So $\mathcal R$ is minimal at every vector with exactly two nonzero entries.

**Theorem 3 (written proof only, not checked by Lean).** Let $a\ne0$ be a nonnegative vector with $r$ nonzero entries. Then $\mathcal R$ is minimal at $a$ if and only if $r\le2$ or the nonzero entries of $a$ are all equal. If $r\ge3$ and they are not all equal, there is $\delta=\delta(a)>0$ such that $\mathrm{per}\,A\le(e^{-\delta}\mathcal R(a))^n$ for every $n$ and every $n\times n$ matrix $A$ whose rows are all rearrangements of $a$ with zeros added.

Lean checks Theorems 1 and 2. Theorem 3 contains both, apart from the explicit formula in Theorem 1, but its proof gives no usable value of $\delta$.

## 3. A worked example

Let $t=\frac1{20}$. Theorem 1 gives a row factor whose value at $(1,\frac1{20},\frac1{20})$ is $e^{11/3600}=1.003060\ldots$, while $\mathcal R(1,\frac1{20},\frac1{20})=1.003143\ldots$. The difference is small, but it counts once for every row. There is a lower limit for every row factor: the matrix

$$\begin{pmatrix}1&t&t\\t&1&t\\t&t&1\end{pmatrix}$$

has permanent $1+3t^2+2t^3=1.00775$, so every row factor is at least $1.00775^{1/3}=1.002576\ldots$ at this vector. At $t=\frac1{20}$ the room left below the first number, about $0.00048$, is thus about six times its gain over $\mathcal R$, about $0.00008$.

As $t\to0$, the proof of Theorem 1 and this matrix show that the smallest possible value at $(1,t,t)$ is $1+t^2+O(t^3)$, while $\mathcal R(1,t,t)=1+2^{1/3}t^2+O(t^4)$, and $2^{1/3}=1.2599\ldots$.

## 4. Proof of Theorem 1

Fix $0<t\le\frac1{20}$ and put

$$\varepsilon=\frac{2t^2}{1-2t},\qquad G=\exp(t^2+2t\varepsilon)=\exp\Bigl(t^2+\frac{4t^3}{1-2t}\Bigr).$$

Then $2t(t+\varepsilon)=\varepsilon$. Steps 1 to 5 use only $0<t\le\frac14$. Call a row *special* if it is a rearrangement of $(1,t,t)$ with zeros added. Define $\mathcal N(b)=G$ if $b$ is such a vector, and let $\mathcal N(b)$ be the sum of the entries of $b$ otherwise. This function is symmetric and ignores zeros. We must bound permanents.

**Step 1: what has to be shown.** For a set $S$ of rows and a set $T$ of columns with $|S|=|T|$ let $P(S,T)$ be the permanent of the corresponding submatrix, and $P(\emptyset,\emptyset)=1$. We show:

*Claim.* If all rows in $S$ are special, then $P(S,T)\le G^{|S|}$.

The claim gives $\mathrm{per}\,A\le\prod_i\mathcal N(a_i)$ for every nonnegative $A$. Indeed, expand along the rows that are not special, one after the other. Expansion along row $i$ replaces the permanent by a combination of smaller ones, with entries of row $i$ as coefficients. So each such row costs at most the factor $\sum_ja_{ij}=\mathcal N(a_i)$. What remains is a submatrix with special rows only.

For a special row $i$ let $h(i)$ be the column of its entry $1$. The claim is proved by induction on $|S|$.

**Step 2: two easy cases.** Suppose $h(i)\notin T$ for some $i\in S$. Then row $i$ has at most two nonzero entries in $T$, both equal to $t$. Expansion along this row gives $P(S,T)\le2tG^{|S|-1}\le G^{|S|}$.

Suppose now that $h(i)=h(k)=c\in T$ for two different rows $i,k\in S$. Expand along row $i$. The entries $t$ contribute at most $2tG^{|S|-1}$. The entry $1$ contributes $P(S\setminus\{i\},T\setminus\{c\})$. In this submatrix row $k$ has lost its entry $1$, so by the first case, applied to it, the contribution is at most $2tG^{|S|-2}$. Together this is at most $4tG^{|S|-1}\le G^{|S|}$.

In the remaining case $h$ maps $S$ bijectively to $T$.

**Step 3: the remaining case, notation.** For $U\subseteq S$ let $Q(U)=P(U,h(U))$. This is the permanent of a matrix with ones on the diagonal. For $i\ne j$ in $S$ let $x_{ij}\in\{0,t\}$ be the entry of row $i$ in column $h(j)$. Each row has at most two entries $t$, so $\sum_{j\ne i}x_{ij}\le2t$. Expansion along row $i$ shows $Q(U)\ge Q(U\setminus\{i\})$ for $i\in U$.

**Step 4: one row and one other column removed.** For $i\ne j$ in $U\subseteq S$ we show

$$P\bigl(U\setminus\{i\},\,h(U\setminus\{j\})\bigr)\le(x_{ji}+\varepsilon)\,Q(U\setminus\{i\}).$$

Use induction on $|U|$ and expand along row $j$. Column $h(i)$ contributes $x_{ji}\,Q(U\setminus\{i,j\})\le x_{ji}\,Q(U\setminus\{i\})$. Let $k\in U$ be different from $i$ and $j$, and $U'=U\setminus\{j\}$. Column $h(k)$ contributes $x_{jk}\,P(U'\setminus\{i\},h(U'\setminus\{k\}))$. By induction and $x_{ki}\le t$ this is at most $x_{jk}(t+\varepsilon)\,Q(U'\setminus\{i\})\le x_{jk}(t+\varepsilon)\,Q(U\setminus\{i\})$. The sum over $k$ is at most $2t(t+\varepsilon)\,Q(U\setminus\{i\})=\varepsilon\,Q(U\setminus\{i\})$.

**Step 5: removing rows one after the other.** Expand $Q(U)$ along row $i\in U$ and use Step 4:

$$Q(U)\le Q(U\setminus\{i\})\Bigl(1+\sum_{j\in U\setminus\{i\}}x_{ij}(x_{ji}+\varepsilon)\Bigr)\le Q(U\setminus\{i\})\exp\bigl(t^2b_i(U)+2t\varepsilon\bigr),$$

where $b_i(U)$ is the number of $j\in U\setminus\{i\}$ with $x_{ij}=x_{ji}=t$. Remove all elements of $S$ in turn. Every unordered pair $\{i,j\}$ with $x_{ij}=x_{ji}=t$ is counted exactly once. There are at most $|S|$ such pairs, since every row takes part in at most two. Hence $Q(S)\le\exp(|S|(t^2+2t\varepsilon))=G^{|S|}$. This proves the claim.

**Steps 4 and 5 from a classical theorem.** The bound just proved is not new in substance. A slightly better one follows from MacMahon's Master Theorem [6]. Let $B=(b_{ij})$ be a nonnegative square matrix. The theorem says that $1/\det(I-B)$, as a power series in the entries of $B$, is the sum, over all vectors $m$ of nonnegative integers, of the coefficient of $\prod_ix_i^{m_i}$ in $\prod_i\bigl(\sum_jb_{ij}x_j\bigr)^{m_i}$. None of these coefficients is negative. The vectors $m$ of zeros and ones contribute the permanents of the principal submatrices of $B$, and their sum is $\mathrm{per}(I+B)$. If all row sums of $B$ are less than $1$, the series converges, and

$$
\mathrm{per}(I+B)\le\frac1{\det(I-B)}=\exp\Bigl(\sum_{k\ge1}\frac{\mathrm{tr}\,B^k}k\Bigr).
$$

In Step 3 we have $Q(S)=\mathrm{per}(I+B)$, where $b_{ij}=x_{ij}$ for $i\ne j$ and $b_{ii}=0$. So $\mathrm{tr}\,B=0$ and $\mathrm{tr}\,B^2\le2t^2|S|$. The entries of $B^{k-1}$ are at most $t(2t)^{k-2}$, so $\mathrm{tr}\,B^k\le t(2t)^{k-1}|S|$ for $k\ge3$. Therefore

$$
Q(S)\le\exp\Bigl(|S|\Bigl(t^2+\frac{4t^3}{3(1-2t)}\Bigr)\Bigr).
$$

With Steps 1, 2, 6 and 7 this gives Theorem 1 with the smaller value $\exp\bigl(t^2+\frac{4t^3}{3(1-2t)}\bigr)$ and for $0<t\le\frac19$: the comparison in Step 7 becomes $\frac{4t}{3(1-2t)}+\frac83\,2^{2/3}\,t^2<2^{1/3}-1$, and at $t=\frac19$ the left side is less than $0.2428$. Lean does not check this paragraph.

**Step 6: a lower bound for $\mathcal R$.** Insert $p=(1-2q,q,q)$ with $0<q\le\frac14$ into the definition of $\mathcal R$. Averaging over the six orders gives

$$\Lambda(p)+2q\log t=q\log\frac{2^{1/3}t^2}{q}+\frac{1-q}3\log(1-q)-\frac{2(1-2q)}3\log(1-2q).$$

For $0<x<1$ we have $(1-x)\log(1-x)\ge-x$ and $(1-x)\log(1-x)\le-x(1-x)$. So the right side is at least $q\log(2^{1/3}t^2/q)+q-\frac83q^2$. With $q=2^{1/3}t^2$ we get

$$\log\mathcal R(1,t,t)\ge2^{1/3}t^2-\frac83\,2^{2/3}\,t^4.$$

**Step 7: comparison.** We need $t^2+\frac{4t^3}{1-2t}<2^{1/3}t^2-\frac83\,2^{2/3}t^4$, that is,

$$\frac{4t}{1-2t}+\frac83\,2^{2/3}\,t^2<2^{1/3}-1.$$

The left side increases with $t$. At $t=\frac1{20}$ it is less than $0.2329$, and $2^{1/3}-1>0.2599$. This proves Theorem 1. $\blacksquare$

*The expansions for small $t$.* The claim and the $3\times3$ matrix in the worked example give the statement about the smallest possible value. For $\mathcal R$, the maximiser is unique (Proposition 1.1 of the source; Step 3 of the proof of Theorem 3 proves it again), so it has the form $(1-2q,q,q)$. The formula in Step 6 and $-x\le(1-x)\log(1-x)\le-x+x^2$ bound the function there from above by $q\log(2^{1/3}t^2/q)+q+\frac{q^2}3$, whose maximum over $0<q\le\frac12$ is $2^{1/3}t^2+O(t^4)$.

## 5. Proof of Theorem 2

For two coordinates $\Lambda(p)=\frac12\bigl(p_1\log\frac1{p_1}+p_2\log\frac1{p_2}\bigr)$. With $s=a^2+b^2$ and $\log x\le x-1$,

$$2\Bigl(\Lambda(p)+p_1\log a+p_2\log b\Bigr)=p_1\log\frac{a^2}{p_1}+p_2\log\frac{b^2}{p_2}\le\log s+\Bigl(\frac{a^2}{s}-p_1\Bigr)+\Bigl(\frac{b^2}{s}-p_2\Bigr)=\log s.$$

So $\mathcal R(a,b)\le\sqrt{a^2+b^2}$. The matrix with rows $(a,b)$ and $(b,a)$ has permanent $a^2+b^2$, so every row factor satisfies $\mathcal N(a,b)^2\ge a^2+b^2$. $\blacksquare$

## 6. Proof of Theorem 3

This proof is not checked by Lean.

**Step 1: the smallest value of a row factor at $a$.** Let $\mathcal N^*(a)$ be the supremum of $(\mathrm{per}\,A)^{1/n}$ over all $n\ge r$ and all $n\times n$ matrices $A$ whose rows are rearrangements of $a$ with zeros added. Then $0<\mathcal N^*(a)\le|a|_1$, where $|a|_1$ is the sum of the entries.

*Lemma 1.* Every row factor has $\mathcal N(a)\ge\mathcal N^*(a)$, and there is a row factor with $\mathcal N(a)=\mathcal N^*(a)$.

The first part is clear from the definitions. For the second put $\mathcal N(b)=\mathcal N^*(a)$ if $b$ is a rearrangement of $a$ up to zeros, and $\mathcal N(b)=|b|_1$ otherwise. Let $A$ be a nonnegative square matrix, $K$ the set of its rows of the first kind and $k=|K|$. Expansion along the other rows gives

$$\mathrm{per}\,A\le\prod_{i\notin K}|a_i|_1\cdot\max_{|T|=k}\mathrm{per}\,A[K,T].$$

It remains to show $\mathrm{per}\,M\le\mathcal N^*(a)^k$ for $M=A[K,T]$. Each row of $M$ contains some of the $r$ nonzero entries of $a$ and lacks the others. For $m\ge1$ build a square matrix of size $mk+r$ as follows. Put $m$ copies of $M$ on the diagonal. Add $r$ columns, in which each of the $mk$ rows receives its missing nonzero entries, in different columns. Add $r$ rows that are zero in the first $mk$ columns and form, in the last $r$ columns, a circulant matrix $Z$ of the nonzero entries of $a$. All rows are rearrangements of $a$ with zeros, so $(\mathrm{per}\,M)^m\,\mathrm{per}\,Z\le\mathcal N^*(a)^{mk+r}$, and $\mathrm{per}\,Z>0$. Take $m$-th roots and let $m\to\infty$. $\square$

Since $\mathcal R$ is a row factor, $\mathcal N^*(a)\le\mathcal R(a)$, and $\mathcal R$ is minimal at $a$ exactly if $\mathcal N^*(a)=\mathcal R(a)$.

**Step 2: the cases with equality.** If $r=1$, then $\mathcal R(a)$ is the nonzero entry, and so is $\mathcal N^*(a)$. The case $r=2$ is Theorem 2. If all nonzero entries equal $c$, then $\Lambda$ is concave and symmetric, so the uniform vector is a maximiser and $\mathcal R(a)=c\,(r!)^{1/r}$; the matrix $cJ_r$ gives equality. This last case is known from the source.

From now on $r\ge3$, and the nonzero entries of $a$ are not all equal. We may drop the zeros of $a$ when we speak about $\Lambda$.

**Step 3: the maximiser.** *(a) $\Lambda$ is strictly concave.* The function $f(x,y)=x\log(y/x)$ is concave and homogeneous of degree one, and $\Lambda(p)=\mathbb E_\pi\sum_jf(p_j,p(\pi_{\ge j}))$. Let $p\ne q$ be probability vectors. If their supports differ, say $p_j=0<q_j$, take an order in which some $l$ with $p_l>0$ comes after $j$. The term of $j$ at the midpoint is $f(\frac{q_j}2,\frac{y+z}2)$, where $y=p(\pi_{\ge j})>0$ and $z=q(\pi_{\ge j})$, and this is larger than $f(\frac{q_j}2,\frac z2)=\frac12f(p_j,y)+\frac12f(q_j,z)$. If the supports are equal, some ratios $p_j/q_j$ and $p_l/q_l$ in the support differ. Take an order that ends with $j,l$. Then $(p_j,p_j+p_l)$ and $(q_j,q_j+q_l)$ are not proportional, and $f$ is strictly concave between points on different rays. So the maximiser $p^*$ is unique. Both facts are stated in the source (Proposition 1.1 there), which proves strict concavity in another way, by showing that $\Lambda-\frac12H$ is concave.

*(b) All coordinates of $p^*$ are positive.* If $p^*_j=0$, move to $(1-s)p^*+se_j$, where $e_j$ is the $j$-th unit vector. The term of $j$ contributes at least $\frac12s\log\frac1s-O(s)$, because a fixed $l$ with $p^*_l>0$ comes after $j$ with probability $\frac12$. All other changes are at least $-O(s)$. For small $s>0$ this contradicts maximality.

*(c) $p^*$ is not uniform.* At an interior maximum the numbers $\partial_j\Lambda(p^*)+\log a_j$ are all equal. If $p^*$ were uniform, the derivatives $\partial_j\Lambda(p^*)$ would be equal by symmetry, and then all $a_j$ would be equal.

Let $m=\min_jp^*_j>0$. Then $\max_jp^*_j\le1-m$.

**Step 4: a formula for the loss.** Let $A$ be $n\times n$ with $\mathrm{per}\,A>0$ and with rows that are rearrangements of $a$ with zeros. Let $\sigma$ be the random permutation with probability $\prod_ia_{i\sigma(i)}/\mathrm{per}\,A$, and let $p_i$ be the law of $\sigma(i)$. Then

$$\log\mathrm{per}\,A=H(\sigma)+\sum_i\sum_jp_i(j)\log a_{ij},\qquad\sum_ip_i(j)=1\ \text{ for every column }j,$$

where $H$ is the entropy. Reveal the rows in a uniformly random order that is independent of $\sigma$. Let $L_i$ be the conditional law of $\sigma(i)$ given the order and the values $\sigma(k)$ of all rows $k$ before $i$. Let $S_i$ be the support of $a_i$ without the columns used by rows before $i$. For a set $S$ let $q_i(\cdot|S)$ be $p_i$ restricted to $S$ and normalised. We write $D$ for relative entropy. By the chain rule

$$H(\sigma)=\sum_i\Bigl(\mathbb E\log\frac{p_i(S_i)}{p_i(\sigma(i))}-\kappa_i\Bigr),\qquad\kappa_i=\mathbb E\,D\bigl(L_i\,\|\,q_i(\cdot|S_i)\bigr)\ge0.$$

Given $\sigma$, the $r$ rows that use the columns in the support of $a_i$ are in uniformly random relative order, and such a column is in $S_i$ exactly if its row is $i$ or comes after $i$. So the expectation of the logarithm is $\Lambda(p_i)$. With

$$\gamma_i=\log\mathcal R(a)-\Lambda(p_i)-\sum_jp_i(j)\log a_{ij}\ge0$$

we obtain

$$n\log\mathcal R(a)-\log\mathrm{per}\,A=\sum_{i=1}^n(\gamma_i+\kappa_i).$$

(The same computation for arbitrary rows proves that $\mathcal R$ is a row factor. This part is the known entropy method.) We have to show that the right side is at least $\delta n$.

**Step 5: two rows that share a column.** For rows $i\ne k$ let

$$\lambda(i,k)=\sum_jp_k(j)\,D\bigl(\text{law of }\sigma(i)\text{ given }\sigma(k)=j\ \|\ q_i(\cdot\,|\,\mathrm{supp}(a_i)\setminus\{j\})\bigr).$$

By continuity and the uniqueness of $p^*$ there is $\gamma_0>0$, depending only on $a$, such that $\gamma_i<\gamma_0$ implies $\frac m2\le p_i(j)\le1-\frac m2$ for all $j$ in the support of $a_i$.

*Lemma 2.* There is $\beta>0$, depending only on $a$, such that $\gamma_i+\gamma_k+\lambda(i,k)\ge\beta$ whenever the supports of $a_i$ and $a_k$ intersect.

Up to the names of the columns there are finitely many pairs of rows. For a fixed pair, the left side is a function of the joint law $\mu$ of $(\sigma(i),\sigma(k))$. This $\mu$ lies in the compact set of probability measures on the product of the two supports that give no mass to equal columns. We may assume $\frac m2\le p_i\le1-\frac m2$ on the support of $a_i$, since otherwise $\gamma_i\ge\gamma_0$. On this compact part $\gamma_i$ and $\gamma_k$ are continuous. Moreover $\lambda(i,k)=D(\mu\|\nu)$, where $\nu(j',j)=p_k(j)\,p_i(j')/(1-p_i(j))$ for $j'\ne j$ is a probability measure that depends continuously on $\mu$ (with $p_i(j)=0$ outside the support). So the sum is lower semicontinuous and attains its minimum.

Suppose the minimum is $0$. Then $p_i$ and $p_k$ are the rearrangements of $p^*$ that belong to $a_i$ and $a_k$, and $\mu=\nu$. The first marginal of $\nu$ is $p_i$. With $W=\sum_jp_k(j)/(1-p_i(j))$ this says

$$\frac{p_k(j')}{1-p_i(j')}=W-1\qquad\text{for all }j'\text{ in the support of }a_i.$$

At a common column the left side is positive. So $W>1$, the support of $a_i$ is contained in that of $a_k$, and the two are equal because both have $r$ elements. Summation over $j'$ gives $W=r(W-1)$, hence

$$p_k(j)=\frac{1-p_i(j)}{r-1}$$

on the common support. Therefore $\max p_k-\min p_k=\frac1{r-1}(\max p_i-\min p_i)$. Both vectors are rearrangements of $p^*$, so both differences are $\max p^*-\min p^*$. As $r\ge3$, this number is $0$ and $p^*$ is uniform. That contradicts Step 3(c). $\square$

**Step 6: rows in sparse columns.** *Lemma 3.* Suppose every column in the support of $a_i$ has at most $d$ nonzero entries, and row $k\ne i$ shares a column with row $i$. Then $\kappa_i\ge(rd)^{-2}\lambda(i,k)$.

Let $T$ be the set of rows with a nonzero entry in some column of the support of $a_i$. It contains $i$ and $k$, and $|T|\le rd$. With probability at least $(rd)^{-2}$ the random order puts $k$ first and $i$ second among the rows in $T$. This event is independent of $\sigma$. When it occurs, $S_i=\mathrm{supp}(a_i)\setminus\{\sigma(k)\}$, because rows outside $T$ never use a column of the support of $a_i$. Now $\sigma(k)$ is known when row $i$ is revealed, and $S_i$ depends only on it. Relative entropy is convex in its first argument, so averaging over the other information gives $\mathbb E\,D(L_i\|q_i(\cdot|S_i))\ge\lambda(i,k)$ for each such order. $\square$

**Step 7: counting.** Let $B$ be the set of rows with $\gamma_i\ge\gamma_0$, and $d=\lceil8r/m\rceil$. If $|B|\ge n/4$, then $\sum\gamma_i\ge\gamma_0n/4$. Let $|B|<n/4$. The matrix has $rn$ nonzero entries, so at most $rn/d$ columns have more than $d$ of them. A column meets at most $2/m$ rows outside $B$, since each of these has $p_i(j)\ge\frac m2$ there and the sum over all rows is $1$. So at most $\frac{2rn}{dm}\le\frac n4$ rows outside $B$ meet a column with more than $d$ nonzero entries. Let $V$ be the set of the remaining rows outside $B$. Then $|V|\ge\frac n2$.

For $i\in V$ choose a column $c$ in the support of $a_i$. Since $p_i(c)<1$, some other row $k(i)$ has a nonzero entry in column $c$. Lemmas 2 and 3 give $\gamma_i+\gamma_{k(i)}+\kappa_i\ge(rd)^{-2}\beta$. Each row is $k(i)$ for at most $rd$ rows $i\in V$. Summation gives

$$(1+rd)\sum_{i=1}^n(\gamma_i+\kappa_i)\ge\sum_{i\in V}(\gamma_i+\gamma_{k(i)}+\kappa_i)\ge\frac{\beta n}{2(rd)^2}.$$

So the loss is at least $\delta n$ with $\delta=\min\bigl\{\frac{\gamma_0}4,\frac{\beta}{2(rd)^2(1+rd)}\bigr\}$, which depends only on $a$. Hence $\mathcal N^*(a)\le e^{-\delta}\mathcal R(a)<\mathcal R(a)$, and Lemma 1 finishes the proof. $\blacksquare$

## 7. What Lean checks

Lean checks Theorem 1, Theorem 2, and the bound $\mathrm{per}\,A\le G^n$ for all $n\times n$ matrices whose rows are rearrangements of $(1,t,t)$ with zeros, for $0<t\le\frac14$. In Lean, $\mathcal R$ is defined by the formula above, with a supremum in place of the maximum, and Lean checks that this supremum is over a set that is bounded above. A row factor is a function on real vectors of every length with the four properties in the definition.

Lean states Theorem 2 for the vector $(a,b)$ with two coordinates. That added zeros do not change $\mathcal R$ is immediate from the definition, but Lean does not check it. Lean also does not check Theorem 3, that $\mathcal R$ itself is a row factor, that the maximum is attained, the case of equal entries, the expansions for small $t$, the paragraph on MacMahon's theorem in Section 4, or the decimal numbers. The program `tests/check.py` compares the formulas with small matrices numerically.

## 8. Prior work and credit

The question and the case of equal entries are from the preprint of Nguyen [1], who describes the bound by $\mathcal R$ as implicit in work of Anari and Rezaei [2]. The entropy method with a random order goes back to Radhakrishnan's proof [3] of the Brégman–Minc inequality [4]. We have not read [3] or [4]. The source [1] (p. 4) names [3] as an entropy proof, and Henry [5] (p. 2) describes how it reveals the rows in a uniformly random order. Step 4 of the proof of Theorem 3 is this method, with the lost terms written down. The source does the same for its own bound: its Proposition 2.1, which it attributes to [2, Section 4], is this argument, and its Section 8 writes the total loss $\sum_i\Lambda(p_i)-H(\sigma)$ into an identity (its (8.4)) and uses it to prove a near-equality theorem (its Theorem 1.6). New compared with the source are the splitting of this loss into the terms $\kappa_i$, Lemma 2, and the use for a fixed vector. The case of two entries is short and may be known to experts. Theorem 1 is a short consequence of known theory, too: the bound for permanents behind it follows in a few lines, and in a slightly stronger form, from MacMahon's Master Theorem [6] (Section 4, after Step 5). What remains of its proof is an expansion along rows and the comparison with $\mathcal R$. So the part of this study that may be new is Theorem 3, which has a written proof only.

A Zenodo record of K. Henry [5], dated 22 December 2026, studies the same function $\Lambda$, under the name Radhakrishnan–Brégman row functional. It determines the largest value of $\Lambda$ at given entropy (its Theorem 3.1) and derives bounds for permanents from it (its Theorem 5.1). It does not treat row factors at a given vector, nor the question treated here, and its open problems (its Section 8) are other questions. A literature reviewer of this edition read the paper for us.

We found no earlier answer to the question. The source appeared one day before this text, so our search says little about work in progress. Novelty is not established.

## 9. Limits

- "Minimal at $a$" is meant for one vector at a time. Our row factors are smaller than $\mathcal R$ at $a$ and its rearrangements, but larger at many other vectors. We do not know whether some row factor is at most $\mathcal R$ everywhere and smaller somewhere.
- Theorem 1 covers $0<t\le\frac1{20}$. The paragraph after Step 5 in Section 4 extends this to $t\le\frac19$, with a smaller value. Numerically, the formula in Theorem 1 is no longer below $\mathcal R(1,t,t)$ at $t=\frac1{10}$, and the smaller value is no longer below it at $t=\frac{13}{100}$, where only Theorem 3 applies.
- We do not know the exact smallest value $\mathcal N^*(a)$ for any vector that has at least three nonzero entries, not all equal.
- The gain is small. For small $t$ the logarithm falls by about $0.26\,t^2$ per row at best.

## References

1. T. Nguyen, *Random-order entropy bounds for permanents and two conjectures of Gurvits and Samorodnitsky*, [arXiv:2612.40351v1](https://arxiv.org/abs/2612.40351v1), 24 December 2026.
2. N. Anari and A. Rezaei, *A tight analysis of Bethe approximation for permanent*, SIAM Journal on Computing 54 (2025), FOCS19-81–FOCS19-101; [arXiv:1811.02933](https://arxiv.org/abs/1811.02933).
3. J. Radhakrishnan, *An entropy proof of Bregman's theorem*, Journal of Combinatorial Theory, Series A 77 (1997), 161–164; [doi:10.1006/jcta.1996.2727](https://doi.org/10.1006/jcta.1996.2727).
4. L. M. Brègman, *Some properties of nonnegative matrices and their permanents*, Soviet Mathematics Doklady 14 (1973), 945–949.
5. K. Henry, *Sharp Fano-Radhakrishnan Permutation Entropy and Nonlinear Birkhoff Tropical-Permanent Power Laws*, Zenodo, 22 December 2026; [doi:10.5281/zenodo.25527970](https://doi.org/10.5281/zenodo.25527970). Read for this edition: abstract, introduction, Theorems 3.1 and 5.1, Section 8.
6. S. Garoufalidis, T. T. Q. Lê, D. Zeilberger, *The quantum MacMahon Master Theorem*, Proceedings of the National Academy of Sciences 103 (2006), 13928–13931; [doi:10.1073/pnas.0606003103](https://doi.org/10.1073/pnas.0606003103), [arXiv:math/0303319](https://arxiv.org/abs/math/0303319). It states MacMahon's theorem as equation (1), which is where we read it. We have not opened MacMahon's own book.
