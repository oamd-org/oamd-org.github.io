# When can the entropy of a sum exceed the entropy of a difference?

AI-generated research · No human or peer review · Novelty not established

**Summary.** Roll the same die twice, independently. Is the sum of the two results less predictable than the difference? Predictability is measured by Shannon entropy. For some dice the sum has the larger entropy, and Abbe, Li and Madiman asked how small such an example can be. We answer their question for remainders modulo $m$: there is an example exactly when $m\ge4$. More generally, we determine all abelian groups in which there is an example. All of them have one, except the groups in which every element is its own inverse and the group with three elements. For whole numbers we find an example with five values, where the examples of the source have eight. We also give a written proof, not checked by Lean, that three whole numbers are not enough. Whether four are enough stays open.

## 1. The question

**Entropy.** Let $Z$ be a random quantity that takes finitely many values, with probabilities $z_1,z_2,\dots$. Its **Shannon entropy** is $H(Z)=-\sum_iz_i\log z_i$, where $0\log0=0$. It is $0$ if $Z$ is certain and it is largest if all possible values are equally likely. We use natural logarithms. Another base changes all entropies by the same factor and changes no comparison.

**Sum and difference.** Let $X$ and $Y$ be independent with the same distribution, or **i.i.d.** for short. Compare $H(X+Y)$ with $H(X-Y)$. Because $x+y=y+x$, the outcomes $(x,y)$ and $(y,x)$ always give the same sum, while they give two different differences unless $x+x=y+y$. So one may expect the difference to have the larger entropy. This is not always so. The source of our question gives three examples in which the entropy of the sum is larger, and calls such variables "MSTD" random variables, after the *more sums than differences* sets of number theory.

**The source.** E. Abbe, J. Li and M. Madiman, *Entropies of weighted sums in cyclic groups and an application to polar codes* [1]. We quote version 4 of the preprint, page 5. The journal version has the same two remarks.

> **Remark 2.** [...] We do not know the smallest support of "MSTD" random variables taking values in $\mathbb Z$, although 8 is clearly an upper bound.

> **Remark 3.** We also do not know the smallest $m$ such that there exist "MSTD" random variables taking values in $\mathbb Z/m\mathbb Z$; however, the third example shows that this $m$ cannot be greater than 12.

Here $\mathbb Z/m\mathbb Z$ is the group of remainders modulo $m$. The **support** is the set of values that have positive probability, and we read "smallest support" as the smallest number of such values. The source also proves (Theorem 1 there) that $H(X+Y)\le H(X-Y)$ always holds in $\mathbb Z/3\mathbb Z$.

## 2. The results

The question makes sense in every **abelian group**, that is, wherever one can add and subtract with the usual rules. In this text all distributions have finitely many values unless we say otherwise.

**Theorem 1.** Let $G$ be an abelian group, finite or infinite. There are i.i.d. $X,Y$ with values in $G$ and $H(X+Y)>H(X-Y)$ if and only if both of the following hold: some $g\in G$ has $g+g\ne0$, and $G$ does not have exactly three elements.

**Corollary 2 (Remark 3).** For a whole number $m\ge1$ there is an example in $\mathbb Z/m\mathbb Z$ if and only if $m\ge4$. The smallest $m$ is $4$.

**Theorem 3 (number of values).**

1. In every abelian group, two values are not enough: if $X$ takes at most two values, then $H(X+Y)\le H(X-Y)$. In $\mathbb Z/4\mathbb Z$ three values are enough.
2. In $\mathbb Z$ five values are enough.
3. In $\mathbb Z$ three values are not enough. *This part has a written proof only. Lean does not check it.*

So the number asked for in Remark 2 is $4$ or $5$. We do not know which. Section 7 reports numerical evidence for $5$.

## 3. Worked example: a die with faces 1, 2, 2, 2, 3, 3

Roll this die twice and work modulo $4$, as on a clock with four hours. The probabilities of $1,2,3$ are $\frac16,\frac12,\frac13$. Of the $36$ equally likely pairs, so many give each result:

| Result modulo 4 | 0 | 1 | 2 | 3 |
|---|---|---|---|---|
| Sum | 13 | 12 | 5 | 6 |
| Difference | 14 | 9 | 4 | 9 |

For example, the sum is $0$ for the pairs with $2+2=4$, which are $3\cdot3=9$, and for the pairs with $1+3$ or $3+1$, which are $2+2=4$. The entropies are $H(X+Y)\approx1.8854$ bits and $H(X-Y)\approx1.8821$ bits. The gain is small, but it can be checked with whole numbers. For counts $c_1,c_2,\dots$ with total $36$ the entropy is $\log36-\frac1{36}\log(c_1^{c_1}c_2^{c_2}\cdots)$. So the claim $H(X+Y)>H(X-Y)$ says that
$$
13^{13}\cdot12^{12}\cdot5^5\cdot6^6\ <\ 14^{14}\cdot9^9\cdot4^4\cdot9^9 .
$$
The right side is about $1.084$ times the left side.

In whole numbers without a clock, a die with the twelve faces $0,0,0,1,1,1,3,4,4,4,4,5$ does the same. This is the example for Theorem 3, part 2.

## 4. Proof of Theorem 1: the examples

Write $f(x)=x\log x$ for $x>0$ and $f(0)=0$. If $s$ and $d$ are the distributions of $X+Y$ and $X-Y$, then
$$
H(X+Y)-H(X-Y)=\sum_vf(d(v))-\sum_uf(s(u)).
$$

**Step 1 (whole numbers instead of logarithms).** Let $X$ take the values $x_1,\dots,x_n$ with probabilities $w_i/T$, where the $w_i$ are positive whole numbers with sum $T$. Let $S(u)$ be the sum of $w_iw_j$ over all pairs with $x_i+x_j=u$, and let $D(v)$ be the same for $x_i-x_j=v$. Both families have the total $T^2$. As in Section 3,
$$
H(X+Y)-H(X-Y)=\frac1{T^2}\log\frac{\prod_vD(v)^{D(v)}}{\prod_uS(u)^{S(u)}}.
$$
So we have an example as soon as $\prod S^S<\prod D^D$, which is an inequality between whole numbers.

**Step 2 (moving an example to another group).** Let $\varphi$ be a homomorphism from the group of the $x_i$ to $G$. If $\varphi$ sends different sums $x_i+x_j$ to different elements, and different differences $x_i-x_j$ to different elements, then the variable $\varphi(X)$ gives the same families $S$ and $D$. So it is an example in $G$.

**Step 3 (the list).** For each line of the table, $\prod S^S<\prod D^D$.

| Group | Values | Weights | $S$ | $D$ |
|---|---|---|---|---|
| $\mathbb Z$ | 0, 1, 3, 4, 5 | 3, 3, 1, 4, 1 | 9, 18, 9, 6, 30, 30, 7, 8, 18, 8, 1 | 3, 15, 15, 4, 17, 36, 17, 4, 15, 15, 3 |
| $\mathbb Z/4\mathbb Z$ | 1, 2, 3 | 1, 3, 2 | 13, 12, 5, 6 | 14, 9, 4, 9 |
| $\mathbb Z/5\mathbb Z$ | 0, 1, 2, 3, 4 | 1, 1, 2, 7, 5 | 39, 71, 75, 43, 28 | 80, 57, 31, 31, 57 |
| $\mathbb Z/6\mathbb Z$ | 0, 1, 2, 3 | 1, 3, 2, 2 | 5, 6, 13, 16, 16, 8 | 18, 13, 8, 4, 8, 13 |
| $\mathbb Z/7\mathbb Z$ | 0, 1, 2, 4 | 5, 1, 3, 7 | 25, 59, 31, 6, 79, 14, 42 | 84, 8, 36, 42, 42, 36, 8 |
| $\mathbb Z/8\mathbb Z$ | 0, 1, 3, 4, 5 | 3, 3, 1, 4, 1 | 27, 26, 10, 6, 30, 30, 7, 8 | 36, 17, 4, 18, 30, 18, 4, 17 |
| $\mathbb Z/9\mathbb Z$ | 0, 1, 3, 4, 5 | 3, 3, 1, 4, 1 | 17, 19, 9, 6, 30, 30, 7, 8, 18 | 36, 17, 4, 15, 18, 18, 15, 4, 17 |
| $\mathbb Z/10\mathbb Z$ | 0, 1, 3, 4, 5 | 3, 3, 1, 4, 1 | 10, 18, 9, 6, 30, 30, 7, 8, 18, 8 | 36, 17, 4, 15, 15, 6, 15, 15, 4, 17 |

One more example is needed in $(\mathbb Z/3\mathbb Z)^2$, the group of pairs of remainders modulo $3$. The values $(0,0)$, $(1,0)$, $(0,1)$, $(1,1)$, $(2,1)$, $(1,2)$, $(2,2)$ get the weights $2,1,1,8,2,2,5$. Then $S$ consists of $92,28,43,28,59,28,43,28,92$ and $D$ of $103,38,38,38,70,23,38,23,70$, and again $\prod S^S<\prod D^D$. The program `tests/check.py` recomputes all lines, and Lean checks all of them.

**Step 4 (every other group receives one of these examples).** Let $G$ contain $g$ with $g+g\ne0$, and let $G$ not have exactly three elements. The **order** of $h$ is the smallest $k\ge1$ with $kh=0$, or infinite if there is none.

- Some $h$ has infinite order or an order of at least $11$. Then $k\mapsto kh$ sends the numbers $0,\dots,10$ to different elements, and also the numbers $-5,\dots,5$. All sums and differences in the first line of the table lie in these ranges. Use the first line and Step 2.
- Some $h$ has an order $m$ with $4\le m\le10$. Then $k\mapsto kh$ embeds $\mathbb Z/m\mathbb Z$ into $G$. Use the line for $m$.
- All orders are $1$, $2$ or $3$. Since $g+g\ne0$, the order of $g$ is $3$. Suppose that some $h$ has order $2$. Then $2(g+h)=2g\ne0$ and $3(g+h)=h\ne0$, so $g+h$ has none of the orders $1,2,3$, which is impossible. So every nonzero element has order $3$. Since $G$ does not have exactly three elements, there is $h$ outside $\{0,g,2g\}$. Then $(a,b)\mapsto ag+bh$ embeds $(\mathbb Z/3\mathbb Z)^2$ into $G$. Use the last example.

## 5. Proof of Theorem 1: the exceptions

**Every element is its own inverse.** If $g+g=0$ for all $g$, then $X-Y=X+Y$, and there is nothing to compare.

**Three elements.** This case is Theorem 1 of the source. We give another proof, because we use it again in Section 6. Let $a,b,c\ge0$ be the probabilities of the three elements. Put
$$
S=a^2+b^2+c^2,\qquad q=ab+bc+ca .
$$
The probabilities of the difference are $S,q,q$. Those of the sum are
$$
x_1=a^2+2bc,\qquad x_2=b^2+2ca,\qquad x_3=c^2+2ab .
$$
Direct computation gives $0\le x_i\le S$, $q\le S$ and
$$
x_1+x_2+x_3=S+2q,\qquad x_1^2+x_2^2+x_3^2=S^2+2q^2 .
$$
So the two distributions have the same sum and the same sum of squares. The proof in the source also starts from this equality. The rest is a special case of a known theorem of Harremoës and Topsøe [4]: among all distributions on $n$ values with a given sum of squares, the entropy is largest for one with probabilities $S,q,\dots,q$ and $S\ge q$. We read it in the form of Sakai and Iwata ([5], Theorem 2). We include a direct proof for $n=3$. We claim
$$
f(x_1)+f(x_2)+f(x_3)\ \ge\ f(S)+2f(q),\qquad(1)
$$
which is $H(X+Y)\le H(X-Y)$. The proof below does not use $a+b+c=1$, so (1) holds for all $a,b,c\ge0$.

If $q=0$, at most one of $a,b,c$ is not $0$. If $q=S$, then $a=b=c$. In both cases (1) is an equality. Let $0<q<S$, and put
$$
\psi(x)=x\log\frac xq-x+q .
$$

**Claim.** $\psi(x)\,(S-q)^2\ge\psi(S)\,(x-q)^2$ for $0\le x\le S$.

*Proof.* Replace $x$ by $qy$ and $S$ by $qz$. With $h(y)=y\log y-y+1$ the claim becomes $h(y)(z-1)^2\ge h(z)(y-1)^2$ for $0\le y\le z$ and $z>1$. The function $h(y)-\frac12(y-1)^2$ has the derivative $\log y-(y-1)\le0$ and is $0$ at $y=1$. So $h(y)\ge\frac12(y-1)^2$ for $y\le1$ and $h(z)\le\frac12(z-1)^2$. This proves the claim for $y\le1$. For $y>1$ the derivative of $h(y)/(y-1)^2$ is
$$
\frac{2(y-1)-(y+1)\log y}{(y-1)^3}\ \le\ 0,
$$
because $\log y\ge2(y-1)/(y+1)$ for $y\ge1$. So $h(y)/(y-1)^2\ge h(z)/(z-1)^2$ for $1<y\le z$. $\square$

Now add the claim for $x_1,x_2,x_3$. We have
$$
\sum_i(x_i-q)^2=(S^2+2q^2)-2q(S+2q)+3q^2=(S-q)^2 .
$$
Hence $\sum_i\psi(x_i)\ge\psi(S)=\psi(S)+2\psi(q)$, since $\psi(q)=0$. The function $\psi$ is $f$ plus a function of the form $\alpha x+\beta$, and such functions have the same total over $x_1,x_2,x_3$ as over $S,q,q$. So (1) follows, and Theorem 1 is proved. Corollary 2 is the case $G=\mathbb Z/m\mathbb Z$: for $m=1,2$ every element is its own inverse, for $m=3$ the group has exactly three elements, and for $m\ge4$ we have $1+1\ne0$ and more than three elements. $\square$

## 6. Proof of Theorem 3

**Part 1.** Let $X$ take the values $x\ne y$ with probabilities $a$ and $b$. If $2x=2y$, then $x-y=y-x$. The sum has the value $2x$ with probability $a^2+b^2$ and $x+y$ with probability $2ab$. The difference has the value $0$ with probability $a^2+b^2$ and $x-y$ with probability $2ab$. The entropies are equal. If $2x\ne2y$, then the sum has the probabilities $a^2,2ab,b^2$ and the difference has $a^2+b^2,ab,ab$. This is the case $c=0$ of (1). The example for three values is in Section 3. Part 2 is the first line of the table in Section 4.

For later use we write (1) with $c=0$ in another form. Put $L(x,y)=f(x+y)-f(x)-f(y)$. Since $f(2ab)=2f(ab)+2ab\log2$, inequality (1) becomes $L(a^2,b^2)\le2ab\log2$. So
$$
L(x,y)\ \le\ 2\log2\,\sqrt{xy}\qquad(x,y\ge0).\qquad(2)
$$

**Part 3.** *The rest of this section is not checked by Lean.* We allow arbitrary weights $\ge0$ instead of probabilities and put
$$
\Delta=\sum_vf(d(v))-\sum_uf(s(u)),
$$
where $s$ and $d$ are formed from the weights as before. If all weights are multiplied by $\lambda>0$, then $\Delta$ is multiplied by $\lambda^2$, because $\sum s(u)=\sum d(v)$. So we must show $\Delta\le0$.

**Step 1 (free points).** Let $A$ be a finite set of integers with weights $p_x$. Let $\sigma$ be the sum of the weights and $S$ the sum of their squares, so $S\le\sigma^2$. Add a number $e$ with weight $w$. Suppose that the new sums $x+e$ and $2e$ are different from each other and from all old sums, and that the new differences $\pm(x-e)$ are different from each other and from all old differences. We call $e$ **free**. The sums get the new weights $2wp_x$ and $w^2$. The differences get the new weights $wp_x$, each twice, and the weight of $0$ grows from $S$ to $S+w^2$. So $\Delta$ changes by
$$
L(S,w^2)-2w\sigma\log2\ \le\ 2w\log2\,\bigl(\sqrt S-\sigma\bigr)\ \le\ 0
$$
by (2). If three integers do not form an arithmetic progression, then each of them is free with respect to the other two. By Part 1 this gives $\Delta\le0$ for them.

**Step 2 (progressions: the formula).** Let the values $k-\delta,k,k+\delta$ have the weights $a,b,c$. If $a=c=0$, then $\Delta=0$. Otherwise we may assume $a\ge c$ and $a+c=2$, that is, $a=1+x$, $c=1-x$ with $0\le x\le1$. Put $t=x^2$ and $M=2+b^2$. The sums have the weights $a^2,\ 2ab,\ b^2+2ac,\ 2bc,\ c^2$. The differences have $a^2+b^2+c^2$, twice $b(a+c)=2b$, and twice $ac=1-t$. If $t=0$, then $\Delta=0$. Let $t>0$. Define
$$
\begin{aligned}
q(t)&=\frac{f(1+x)+f(1-x)}t=\sum_{k\ge0}\frac{t^k}{(k+1)(2k+1)},\\
r(t)&=\frac{f(1+x)-f(1-x)}x=2-\sum_{k\ge1}\frac{t^k}{k(2k+1)} .
\end{aligned}
$$
Then $2f(2b)-f(2ab)-f(2bc)=-2bt\,q(t)$ and $2f(ac)-f(a^2)-f(c^2)=-4t\,r(t)$. The remaining two terms are $f(M+2t)-f(M-2t)$, the integral of $1+\log(M+s)$ over $-2t\le s\le2t$. Write $\mathrm{av}_t$ for the average over these $s$. Together,
$$
\Delta=-4t\,F_t(b),\qquad F_t(b)=\frac b2\,q(t)+r(t)-1-\mathrm{av}_t\log(M+s).
$$
We must show $F_t(b)\ge0$ for $b\ge0$ and $0<t\le1$. For $t=1$ one of the weights is $0$, and Part 1 gives $F_1(b)\ge0$. Expanding the logarithm gives
$$
\mathrm{av}_t\log(M+s)=\log M-\sum_{j\ge1}\frac{(2t/M)^{2j}}{2j(2j+1)} .
$$
We also use $F_0(b)=1+\frac b2-\log M$, the limit for $t\to0$.

**Step 3 ($0\le b\le2$).** The function $F_t(b)$ is continuous in $t$ for $0<t\le1$, also for $b=0$: the average in it is $\frac{f(M+2t)-f(M-2t)}{4t}-1$, and $f$ is continuous at $0$. We show that it does not increase when $t$ grows. Then $F_t(b)\ge F_1(b)\ge0$. For $0<t<1$ and $u=2/M$ we have
$$
-\frac{\partial F}{\partial t}=\sum_{k\ge1}\frac{c_k\,t^{k-1}}{2k+1}-\sum_{j\ge1}\frac{u^{2j}t^{2j-1}}{2j+1},\qquad c_k=1-\frac{bk}{2(k+1)} .
$$
The numbers $c_k$ are at least $0$ and decrease when $k$ grows. In the first sum, the terms with $k=2j-1$ and $k=2j$ together are at least
$$
t^{2j-1}c_{2j}\Bigl(\frac1{4j-1}+\frac1{4j+1}\Bigr)=t^{2j-1}c_{2j}\,\frac{8j}{16j^2-1}\ \ge\ \frac{t^{2j-1}c_{2j}}{2j}.
$$
So it is enough to show $\bigl(1+\frac1{2j}\bigr)c_{2j}\ge u^{2j}$, where $c_{2j}=1-\frac{bj}{2j+1}$ and $u=(1+\frac{b^2}2)^{-1}$.

- If $b\le\frac2{2j+1}$, then $c_{2j}\ge1-\frac b2\ge\frac{2j}{2j+1}$, so the left side is at least $1$.
- If $\frac2{2j+1}\le b\le2$, then $u^{2j}\le(1+jb^2)^{-1}$ by Bernoulli's inequality. The inequality $c_{2j}(1+jb^2)\ge1$ says that $(2j+1)b-1-jb^2\ge0$. The left side is concave in $b$. At $b=\frac2{2j+1}$ it is $1-\frac{4j}{(2j+1)^2}\ge\frac12$, and at $b=2$ it is $1$. So it is positive in between.

**Step 4 ($b\ge3$).** The logarithm is concave, so $\mathrm{av}_t\log(M+s)\le\log M$ and
$$
F_t(b)\ \ge\ 1+\frac b2-\log(2+b^2)-\sum_{k\ge1}\frac{t^k}{2k+1}\Bigl(\frac1k-\frac b{2(k+1)}\Bigr).
$$
For $k\ge2$ the bracket is at most $\frac{2-k}{2k(k+1)}\le0$. For $k=1$ it is $1-\frac b4$. If $3\le b\le4$, then $F_t(b)\ge\frac23+\frac{7b}{12}-\log(2+b^2)$. This grows with $b$, because $\frac{2b}{2+b^2}\le\frac6{11}<\frac7{12}$, and at $b=3$ it is larger than $0.018$. If $b\ge4$, then $F_t(b)\ge1+\frac b2-\log(2+b^2)$, which grows with $b$ and is larger than $0.1$ at $b=4$.

**Step 5 ($2\le b\le3$).** With $v=2+s+b^2$, the second derivative of $F_t(b)$ with respect to $b$ is the average of $\frac{4b^2}{v^2}-\frac2v$. This expression is convex in $v$ for $v\le6b^2$, and here $v\le4+b^2\le2b^2$. So the average is at least the value at $v=2+b^2$, which is
$$
\frac{2b^2-4}{(b^2+2)^2}\ \ge\ \frac19,\qquad\text{because}\quad(b^2-4)(10-b^2)\ge0 .
$$
Let $A=F_t(2)$, and let $B$ be the derivative of $F_t(b)$ at $b=2$. Then
$$
F_t(b)\ \ge\ A+B(b-2)+\tfrac1{18}(b-2)^2 .
$$
If $B\ge0$, this is at least $A$. If $B<0$, it is at least $A-\frac92B^2$. We now estimate $A$ and $B$.

- *$A\ge(1-t)(2-\log6)$.* In (2) with $x=y=4$ equality holds, so $F_1(2)=0$. The series give $A=F_t(2)-F_1(2)=\sum_{k\ge1}e_k(1-t^k)$ with $e_k=\frac1{k(k+1)}\bigl(\frac1{2k+1}-\varepsilon_k\bigr)$, where $\varepsilon_k=3^{-k}$ for even $k$ and $\varepsilon_k=0$ for odd $k$. All $e_k$ are positive. So $A\ge(1-t)\sum_ke_k=(1-t)F_0(2)$. In particular $A\ge0$.
- *$B\ge-\frac12g$, where $g=q(1)-q(t)$.* We have $B=\frac12q(t)-\mathrm{av}_t\frac4{6+s}$. The function $\frac4{6+s}$ is convex, so its average grows with $t$, and for $t=1$ it is $\log2=\frac12q(1)$.

So it remains to prove $\frac98g^2\le A$. Write $\rho=1-t$ and $g=g(\rho)$. Since $\frac89(2-\log6)>0.1851$, it is enough that
$$
g(\rho)^2\ \le\ 0.1851\,\rho\qquad(0<\rho\le1).\qquad(3)
$$
The series for $q$ has positive coefficients, so $q$ is convex, $g(\rho)$ is concave in $\rho$, and the graph of $g$ lies below its tangents.

- *$0.218\le\rho\le1$.* The tangent at $\rho=\frac12$ gives $g(\rho)\le0.2797\,(\rho+\frac12)$. The square of the right side is at most $0.1851\,\rho$ in this range.
- *$0.029\le\rho\le0.326$.* The tangent at $\rho=0.15$ gives $g(\rho)\le0.14319+0.58165\,(\rho-0.15)$. The square of the right side is at most $0.1851\,\rho$ in this range.
- *$0<\rho\le0.1$.* Let $K\ge10$ be the whole number with $K\le1/\rho<K+1$, let $w_k=\frac1{(k+1)(2k+1)}$ and $\Sigma_K=\sum_{k\le K}kw_k$. We have $1-(1-\rho)^k\le\min(k\rho,1)$ and $w_k\le\frac1{2k(k+1)}$. So $g(\rho)=\sum_{k\ge1}w_k\bigl(1-(1-\rho)^k\bigr)\le\rho\,\Sigma_K+\frac1{2(K+1)}\le\rho\,(\Sigma_K+\frac12)$, and $g(\rho)/\sqrt\rho\le(\Sigma_K+\frac12)/\sqrt K$. This bound decreases for $K\ge10$. Indeed $\sqrt{(K+1)/K}\ge1+\frac1{2K+1}$, because $4K(K+1)\le(2K+1)^2$. Since $\Sigma_K+\frac12\ge\Sigma_{10}+\frac12>1.33$ and $\Sigma_{K+1}-\Sigma_K\le\frac1{2K+5}$, we get $(\Sigma_K+\frac12)\sqrt{(K+1)/K}>\Sigma_K+\frac12+\frac1{2K+5}\ge\Sigma_{K+1}+\frac12$. At $K=10$ it is less than $0.4235$, and $0.4235^2<0.1794$.

This proves (3) and Part 3. The program `tests/three_values.py` checks the formula $\Delta=-4tF_t(b)$ and the constants of Steps 4 and 5 in floating-point arithmetic. $\square$

## 7. What stays open

**Four integers.** Step 1 of Part 3 also settles some sets of four integers, namely those with a free point. Without this point three integers are left, and Part 3 covers them. What remains are the sets with the same coincidences $x+y=z+w$ among their elements as $\{0,1,3,4\}$, $\{0,1,2,3\}$ or $\{0,1,2,4\}$. To see this, suppose that no element is free. Then every element takes part in a coincidence.

- If there is one with four different elements, the set is $\{k,\ k+u,\ k+v,\ k+u+v\}$ with $0<u<v$. A further coincidence can only be an arithmetic progression of three elements, and that forces $v=2u$. So the set is like $\{0,1,3,4\}$ or like $\{0,1,2,3\}$.
- Otherwise two progressions of three elements cover the set and share two elements $x<y$. Each third element is one of $2x-y$, $\frac{x+y}2$, $2y-x$. The three possible pairs give $\{0,1,2,3\}$ or $\{0,1,2,4\}$, up to shifting, scaling and reflecting, which do not change the entropies.

So there are five kinds of sets of four integers: these three, and two kinds with a free point, where the other three elements form an arithmetic progression or do not. For the three sets above, and for $\{0,1,2,10\}$ and $\{0,1,5,25\}$ as examples of the other two kinds, we computed both entropies for all distributions whose probabilities have a common denominator of at most $70$. We also ran a random search for a maximum. The entropy of the sum was never larger, up to rounding errors of about $10^{-15}$. This suggests that the smallest number of values in $\mathbb Z$ is $5$. It is not a proof.

**Other questions.** We do not determine the largest possible value of $H(X+Y)-H(X-Y)$ in a given finite group. In $\mathbb Z$ there is no largest value: for any real number $M$ there are i.i.d. $X,Y$ with values in $\mathbb Z$ and finite entropy such that $H(X+Y)-H(X-Y)=M$ (Theorem 4 of [1]). Theorem 1 does not change if distributions with infinitely many values are allowed: in the exceptional groups either $X-Y=X+Y$ or there are only three possible values.

**What an expert would find routine.** The examples come from a computer search, and checking them is a finite computation. The reduction to a short list of groups is elementary.

## 8. What Lean checks

The file `lean/Main.lean` contains full proofs of Theorem 1, Corollary 2 and Theorem 3, parts 1 and 2. The file `lean/Audit.lean` states them again without the definitions of this study. Lean does **not** check Theorem 3, part 3 (Section 6 from "Part 3" on), the rewriting of (1) as inequality (2) in Section 6, the reduction of sets of four integers, the numerical evidence and the remark on infinitely many values in Section 7, the decimal numbers in Section 3, or the text. The file `theorem_mapping.md` has the details.

## 9. Earlier work and credit

The question, the first three examples and the case of $\mathbb Z/3\mathbb Z$ are due to Abbe, Li and Madiman [1]. Their third example lies in $\mathbb Z/12\mathbb Z$ and has six values, and their introduction states that every cyclic group of order at least $21$ has an example. So Corollary 2 adds the moduli from $4$ to $20$ other than $12$. Their first example is uniform on a set of eight integers due to Conway, and their second is uniform on another set of eight integers. They report that Hegarty [2] proved that no set of seven integers has more sums than differences. Such sets concern the *number* of sums and differences, not the entropy, and our examples are not uniform. That $H(X-Y)$ can exceed $H(X+Y)$ by an arbitrarily large amount for integers is a theorem of Lapidoth and Pete [3]. They report that Cohen and Zamir [6] showed the existence of i.i.d. $X,Y$ for which $|H(X+Y)-H(X-Y)|$ is as close to one bit as desired. We could not read [6], so we do not know which of the two entropies is larger there, or whether that paper contains small examples. The source cites it and still asks both questions. Inequality (2) is a well-known bound for the entropy of a biased coin: with natural logarithms, a coin that shows heads with probability $p$ has entropy at most $2\log2\sqrt{p(1-p)}$. We prove it here to keep the text complete. The second half of our proof for three elements is a special case of a theorem of Harremoës and Topsøe [4], see Section 5.

We found no earlier answer to Remark 3 and no example with fewer than eight integers. Novelty is not established. The file `novelty_assessment.md` lists the searches.

## References

- [1] E. Abbe, J. Li and M. Madiman, Entropies of weighted sums in cyclic groups and an application to polar codes, Entropy 19 (2017), no. 9, article 235, [doi:10.3390/e19090235](https://doi.org/10.3390/e19090235). Preprint [arXiv:1512.00135v4](https://arxiv.org/abs/1512.00135v4).
- [2] P. V. Hegarty, Some explicit constructions of sets with more sums than differences, Acta Arithmetica 130 (2007), 61-77. Cited through [1].
- [3] A. Lapidoth and G. Pete, On the entropy of the sum and of the difference of independent random variables, 2008 IEEE 25th Convention of Electrical and Electronics Engineers in Israel, 623-625, [doi:10.1109/EEEI.2008.4736607](https://doi.org/10.1109/EEEI.2008.4736607).
- [4] P. Harremoës and F. Topsøe, Inequalities between entropy and index of coincidence derived from information diagrams, IEEE Transactions on Information Theory 47 (2001), 2944-2960, [doi:10.1109/18.959272](https://doi.org/10.1109/18.959272). Cited through [5].
- [5] Y. Sakai and K. Iwata, Extremal relations between Shannon entropy and $\ell_\alpha$-norm, preprint [arXiv:1601.07678](https://arxiv.org/abs/1601.07678) (2016).
- [6] A. S. Cohen and R. Zamir, Entropy amplification property and the loss for writing on dirty paper, IEEE Transactions on Information Theory 54 (2008), 1477-1487, [doi:10.1109/TIT.2008.917675](https://doi.org/10.1109/TIT.2008.917675). Not read, cited through [3].
