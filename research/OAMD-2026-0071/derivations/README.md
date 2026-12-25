# The set-tuple inequality of O'Neill and Verstraëte is not tight beyond t = 2

*For t ≥ 3 the bound 1 can be replaced by 1/2, and six permutations reach 1/2 for t = 3*

**Summary.** In 1965 Bollobás proved an inequality for pairs of finite sets that is now a standard tool. J. O'Neill and J. Verstraëte generalised it, in a paper published in 2021, from pairs to tuples, with a parameter $t$. The case $t=2$ contains the old inequality, and there the bound 1 is reached. The authors had no example that reaches it for any $t>2$, and asked whether their inequality is tight in general. It is not. For every $t\ge3$ the sum is at most $1/2$, and it tends to 0 when the number of indices grows. The value $1/2$ is reached for $t=3$, by the six permutations of $1,2,3$. The bound and this example are checked in Lean. That no other example with $t\ge3$ reaches $1/2$ has a written proof only.

## 1. The question

**A small case.** Take six cards. Write on each card one of the six orders of the numbers 1, 2, 3. Let $A_{1,a}$ be the set of cards with $a$ in first place, $A_{2,b}$ the set of cards with $b$ in second place, and $A_{3,c}$ the set of cards with $c$ in third place. Then $A_{1,a}$, $A_{2,b}$ and $A_{3,c}$ have a common card exactly when $a,b,c$ are different. Families of sets with this property are the subject of this text. How large must such sets be if there are many indices? An inequality of O'Neill and Verstraëte gives one answer.

**The general case.** Let $k\ge t\ge2$ and $m\ge t$ be integers and $[m]=\{1,\dots,m\}$. A *Bollobás $(k,t)$-tuple of size $m$* consists of finite sets $A_{j,i}$ for $j\in[k]$ and $i\in[m]$ such that

$$A_{1,i_1}\cap A_{2,i_2}\cap\dots\cap A_{k,i_k}\ne\emptyset\quad\text{exactly when at least } t \text{ of the indices } i_1,\dots,i_k \text{ are distinct.}$$

Choose a surjective map $\varphi:[k]\to[t]$. It sorts the $k$ families into $t$ groups. For $j\in[t]$ and $i\in[m]$ let $A_{j,i}(\varphi)$ be the intersection of all $A_{h,i}$ with $\varphi(h)=j$. Let $\sigma=(\sigma(1),\dots,\sigma(t-1))$ be a sequence of $t-1$ distinct elements of $[m]$, and put $\sigma(t)=\sigma(1)$. The *blocks* of $\sigma$ are the sets

$$D_j=A_{j,\sigma(j)}(\varphi)\setminus\bigcup_{h<j}A_{h,\sigma(h)}(\varphi)\qquad(1\le j\le t).$$

They are pairwise disjoint. The source [1] subtracts the earlier blocks instead of the earlier sets; the unions are the same, so the blocks agree. Theorem 2 of the source ([1], p. 2) says for $m\ge t$ that

$$\Sigma:=\sum_{\sigma}\binom{|D_1|+\dots+|D_t|}{|D_1|,\ |D_2|,\ \dots,\ |D_t|}^{-1}\le1,\qquad(1)$$

where $\sigma$ runs over all sequences of $t-1$ distinct elements of $[m]$ and the bracket is the multinomial coefficient $(|D_1|+\dots+|D_t|)!/(|D_1|!\cdots|D_t|!)$. For $k=t=2$ this is the inequality of Bollobás [2].

About the value 1 the paper says, after Theorem 2 (p. 2):

> We show in Section 2.1 that this inequality is tight for all $k\ge t=2$, but do not have an example to show that this inequality is tight for any $t>2$.

And in the concluding remarks (Section 4, p. 11):

> It would be interesting to generalize this example to $2<t\le k$ to determine whether Theorem 2 is tight in general. The first open case is $t=k=3$.

"Tight" refers to examples in which the sum is equal to 1. This is what Section 2.1 of the paper gives for $t=2$.

**Why it matters.** The inequality for pairs is used for saturation problems, for coverings of graphs, and in many other places; the paper lists applications. The version for tuples belongs to coverings of hypergraphs, which are networks whose links join $k$ points. If a bound of this kind is far from the truth, estimates that use it lose something.

## 2. The results

**Theorem A.** Let $k\ge t\ge3$ and $m\ge t$. For every Bollobás $(k,t)$-tuple of size $m$ and every surjective $\varphi:[k]\to[t]$,

$$\Sigma\le\frac{m}{(m-1)^2+2}\le\frac12.\qquad(2)$$

So (1) is not tight for any $t\ge3$, not even approximately, and $\Sigma$ tends to 0 when $m$ grows. For $t\ge3$ and $m\ge4$ the sum is less than $1/2$; since $m\ge t$, this includes every case with $t\ge4$.

**Theorem B.** Let $k$, $t$, $m$, $\varphi$ and the sets be as in Theorem A, so $t\ge3$. The sum is equal to $1/2$ exactly when $k=t=m=3$ and the sets come from the six permutations as in the small case above. In detail: there are six different points $x_{abc}$, one for each order $(a,b,c)$ of $1,2,3$, such that $A_{1,a}(\varphi)$, $A_{2,b}(\varphi)$ and $A_{3,c}(\varphi)$ consist of the points with $a$ in first, $b$ in second and $c$ in third place.

So $1/2$ is the best constant in the first open case $t=k=3$. That (1) is never an equality for $t\ge3$ is the easy part of the answer: it follows in a few lines from the proof in the source, as the end of Section 4 shows. The contribution of this study is the bound (2), its decay in $m$, and the exact constant $1/2$ for $t=k=3$. Lean checks Theorem A, that the six permutations give exactly $1/2$, and that for $t\ge3$ the value $1/2$ forces $t=m=3$. That $k=3$ in this case, and that no other example with $t\ge3$ has this value, has only the written proof in Section 5.

## 3. Example

Take the six cards, so $k=t=m=3$, and $\sigma=(1,2)$. Then $\sigma(3)=1$. The first block $D_1$ consists of the two cards with 1 in first place, 123 and 132. The second block consists of the cards with 2 in second place that are not in $D_1$: only 321. The third block consists of the cards with 1 in third place that are in no earlier set: only 231. The multinomial coefficient is $4!/(2!\,1!\,1!)=12$. The other five sequences also give 12, by symmetry. So $\Sigma=6/12=1/2$.

Now add a seventh card that belongs to $A_{1,1}$ and to no other set. The defining property still holds. The two sequences that start with 1 now have $|D_1|=3$ and the coefficient $5!/3!=20$. So $\Sigma=2/20+4/12=13/30$, less than $1/2$.

With one point for each sequence of $t$ distinct indices the sum drops quickly: it is $2/35035$ for $t=3$, $m=4$ and $1/1401400$ for $t=m=4$. The bound (2) is $4/11$ in both cases, so it is far from the value in these examples.

## 4. Proof of Theorem A

The proof uses two classical facts. A family of sets is an *antichain* if no member contains another one. For an antichain $\mathcal F$ of subsets of a set with $n$ elements, the *LYM inequality* of Lubell [4], Meshalkin [5] and Yamamoto [6] says that $\sum_{F\in\mathcal F}\binom n{|F|}^{-1}\le1$. It implies *Sperner's theorem* [8]: $|\mathcal F|\le M(n)$, where $M(n)=\binom n{\lfloor n/2\rfloor}$. We also use that $\binom{u+v}{u}$ does not decrease when $u$ or $v$ grows.

**Step 0. Reduction to k = t.** The sets $A_{j,i}(\varphi)$ form a Bollobás $(t,t)$-tuple of size $m$, as the paper notes: the sets $A_{1,i_1}(\varphi),\dots,A_{t,i_t}(\varphi)$ have a common point exactly when the sequence $(i_{\varphi(h)})_{h\in[k]}$ has at least $t$ distinct entries, that is, when $i_1,\dots,i_t$ are distinct. The sum $\Sigma$ depends only on these sets. So let $k=t$ and write $A_{j,i}$ for $A_{j,i}(\varphi)$.

For a point $x$ let $S_j(x)=\{i:x\in A_{j,i}\}$. Call $x$ *full* if none of the sets $S_1(x),\dots,S_t(x)$ is empty. We need two facts.

- **(i)** If $x$ is full, the sets $S_1(x),\dots,S_t(x)$ are pairwise disjoint. Suppose that $i\in S_j(x)\cap S_l(x)$ with $j\ne l$. Choose the index $i$ for $j$ and for $l$, and any element of $S_h(x)$ for every other $h$. The corresponding sets have the common point $x$, but the indices are not distinct. This is impossible.
- **(ii)** For distinct $i_1,\dots,i_t$ there is a full point $x$ with $i_j\in S_j(x)$ for all $j$. This is the defining property.

**Step 1. Two factors.** Fix $a=\sigma(1)=\sigma(t)$ and write $b_j=\sigma(j)$ for $2\le j\le t-1$. Let $P$ be the set of full points of $A_{1,a}$ and $R$ the set of full points of $A_{t,a}$. By (i), $R$ and $A_{1,a}$ are disjoint. Let $d_j=|D_j|$ and $N_j=d_j+d_{j+1}+\dots+d_t$. The multinomial coefficient is the product of the binomial coefficients $\binom{N_j}{d_j}$ for $1\le j\le t-1$. Let $R_2=R$ and

$$R_j=R\setminus(A_{2,b_2}\cup\dots\cup A_{j-1,b_{j-1}})\qquad(3\le j\le t-1).$$

A point of $R_j$ lies in $A_{t,a}$ and in none of the first $j-1$ sets $A_{h,\sigma(h)}$. So it lies in one of the blocks $D_j,\dots,D_t$, and it lies in $D_j$ exactly when it lies in $A_{j,b_j}$. In particular $N_1-d_1=N_2\ge|R|$. Hence

$$\binom{N_1}{d_1}\ge\binom{|P|+|R|}{|P|},\qquad\binom{N_j}{d_j}\ge\binom{|R_j|}{|R_j\cap A_{j,b_j}|}\quad(2\le j\le t-1).\qquad(3)$$

**Step 2. The LYM inequality.** Fix $a,b_2,\dots,b_{j-1}$, where $2\le j\le t-1$. We claim that the sets $R_j\cap A_{j,b}$ with $b\notin\{a,b_2,\dots,b_{j-1}\}$ form an antichain, with different sets for different $b$. Let $b\ne b'$ be two such indices. By (ii) there is a full point $x$ with

$$a\in S_t(x),\quad b\in S_j(x),\quad b'\in S_{j-1}(x),\quad b_i\in S_{i-1}(x)\ \text{ for }2\le i<j.$$

These are $j+1\le t$ different positions with different indices, and the remaining positions can be filled with other indices because $m\ge t$. By (i), $x\notin A_{i,b_i}$ for $2\le i<j$, so $x\in R_j$. Also $x\in A_{j,b}$, and $x\notin A_{j,b'}$ by (i). This proves the claim. The LYM inequality gives

$$\sum_b\binom{|R_j|}{|R_j\cap A_{j,b}|}^{-1}\le1.$$

By (3), the terms of $\Sigma$ with $\sigma(1)=a$ have a sum of at most $\binom{|P|+|R|}{|P|}^{-1}$ times a sum of products of such reciprocals over $b_2,\dots,b_{t-1}$. Sum over $b_{t-1}$ first, then over $b_{t-2}$, and so on down to $b_2$. Each sum is at most 1. So

$$\text{the terms of }\Sigma\text{ with }\sigma(1)=a\text{ add up to at most }\binom{|P|+|R|}{|P|}^{-1}.\qquad(4)$$

**Step 3. Sperner's theorem.** Let $b\ne b'$ be different from $a$. By (ii) there is a full point $x$ with $a\in S_1(x)$, $b\in S_2(x)$ and $b'\in S_3(x)$. This is where $t\ge3$ is needed. It lies in $P\cap A_{2,b}$ and not in $A_{2,b'}$. So the $m-1$ sets $P\cap A_{2,b}$ with $b\ne a$ form an antichain in $P$. By Step 2 with $j=2$, the $m-1$ sets $R\cap A_{2,b}$ form an antichain in $R$. Let $s$ be the smaller of $|P|$ and $|R|$. Sperner's theorem gives $M(s)\ge m-1\ge2$, so $s\ge2$. Then

$$\binom{|P|+|R|}{|P|}\ge\binom{2s}{s}=\sum_{i=0}^s\binom si^2\ge1+M(s)^2+1\ge(m-1)^2+2,\qquad(5)$$

because $i=0$, $i=\lfloor s/2\rfloor$ and $i=s$ are three different terms for $s\ge2$.

**Conclusion.** By (4) and (5) each of the $m$ values of $a$ contributes at most $1/((m-1)^2+2)$. This is the first inequality in (2). The second one is $2m\le(m-1)^2+2$, that is $(m-1)(m-3)\ge0$. It holds for $m\ge3$, with equality only for $m=3$. $\square$

**A shorter way to see only that equality fails.** Let $k=t$ again. The source proves (1) as follows. For each $\sigma$ let $C_\sigma$ be the set of all orderings of the ground set in which every element of $D_j$ comes before every element of $D_{j+1}$, for $1\le j<t$. The term of $\sigma$ in $\Sigma$ is the share of the orderings that lie in $C_\sigma$, and the sets $C_\sigma$ are pairwise disjoint. So $\Sigma$ is the share of the orderings that are covered by the sets $C_\sigma$, and $\Sigma=1$ means that every ordering is covered. For the six permutations 360 of the 720 orderings are covered.

For $t\ge3$ some ordering is never covered. Fix an index $e$. By (ii) there is a full point $u$ with $e\in S_t(u)$, and for each $a\ne e$ a full point $v_a$ with $a\in S_1(v_a)$ and $e\in S_2(v_a)$. By (i), $u$ is none of the points $v_a$. Take an ordering that starts with $u$ and ends with the points $v_a$. Now let $\sigma(1)=a$. No block of $\sigma$ is empty: $D_1=A_{1,a}$ contains a full point by (ii), and for $D_j$ with $2\le j\le t$ take a full point $x$ with $\sigma(j)\in S_j(x)$, with $\sigma(h)\in S_{h-1}(x)$ for $2\le h<j$, and, if $j<t$, with $a\in S_t(x)$. By (i) it is in none of the earlier sets $A_{h,\sigma(h)}$, so it lies in $D_j$. Hence in an ordering from $C_\sigma$ all points of $A_{1,a}$ come before all other points of $A_{t,a}$. For $a=e$ this fails, because $u$ lies in $A_{t,e}$, not in $A_{1,e}$, and comes first. For $a\ne e$ take a full point $w$ with $e\in S_1(w)$ and $a\in S_t(w)$. By (i) it is not in $A_{1,a}$ and is none of the points $v_b$. So it comes before $v_a\in A_{1,a}$, and the condition fails again. This argument gives $\Sigma<1$, but no bound that is the same for all examples.

## 5. Proof of Theorem B

Let $\Sigma=1/2$. By (2), $m=3$, and so $t=3$. As in Step 0 we first look at the sets $A_{j,i}(\varphi)$ and write $A_{j,i}$ for them.

**The six points.** By (ii) there is for each order $(a,b,c)$ of $1,2,3$ a full point $x_{abc}$ with $a\in S_1$, $b\in S_2$, $c\in S_3$. By (i) these three sets are disjoint, so each has one element. Hence the six points are different, and $x_{abc}$ lies in $A_{1,a}$, $A_{2,b}$, $A_{3,c}$ and in no other set.

**Every term.** Let $\sigma=(a,b)$ and let $c$ be the third index. Then $D_1$ contains $x_{abc}$ and $x_{acb}$, $D_2$ contains $x_{cba}$, and $D_3$ contains $x_{bca}$. So the multinomial coefficient is at least $4!/(2!\,1!\,1!)=12$, and it is larger if one of the blocks has a further point. There are six sequences $\sigma$. So $\Sigma\le6/12$, with equality only if no block has a further point.

**No further points.** Let $x$ be a point of some $A_{j,i}$ that is not one of the six. If $a\in S_1(x)$, then $x\in D_1$ for $\sigma=(a,b)$ with any $b\ne a$. If $S_1(x)$ is empty and $b\in S_2(x)$, then $x\in D_2$ for $\sigma=(a,b)$ with any $a\ne b$. If both are empty and $a\in S_3(x)$, then $x\in D_3$ for $\sigma=(a,b)$ with any $b\ne a$. In each case a block has a further point. So $\Sigma=1/2$ holds only if the six points are the only ones, and then it does hold, as in Section 3.

**The number k.** It remains to show that $k=3$. Suppose that $k>3$. Then $\varphi$ takes some value $l$ at least twice, say at $h\ne h'$. Let $l'$ and $l''$ be the other two values, let $a\ne c$ be two indices and $b$ the third one. Consider the sequence of indices that is $a$ at all places of group $l'$, $c$ at all places of group $l''$, and in group $l$ is $b$ at $h$ and $a$ at the other places. It has three distinct entries, so the corresponding sets have a common point $y$. Let $y'$ be a point that we get in the same way with $h'$ in place of $h$. Both $y$ and $y'$ lie in $A_{l',a}(\varphi)\cap A_{l'',c}(\varphi)$. This set has only one point, because the six points are the only ones. So $y=y'$. Because of $y$, this point lies in the original set $A_{g,a}$ for every place $g\ne h$ of group $l$, and because of $y'$ also for $g=h$. So it is a common point for the sequence that is $a$ on the groups $l$ and $l'$ and $c$ on the group $l''$. That sequence has only two distinct entries. This contradicts the defining property. $\square$

## 6. What Lean checks

The file `lean/Main.lean` proves the following in Lean 4 with Mathlib:

- for all $k\ge t\ge3$, all $m\ge t$ and all surjective $\varphi$: the first inequality in (2) (`tupleSum_le`), the bound $1/2$ (`tupleSum_le_half`), and $\Sigma<1/2$ if also $m\ge4$ (`tupleSum_lt_half`);
- that for $t\ge3$ the value $\Sigma=1/2$ implies $t=m=3$ (`eq_half_only`);
- that the six permutations form a Bollobás $(3,3)$-tuple with $\Sigma=1/2$ (`perms_tuple`, `perms_sum`).

The LYM inequality and Sperner's bound are proved in the same file. `lean/Audit.lean` states the bound, the comparison of the bound with $1/2$, and the example again with notions of Mathlib only.

**Written proof only, not checked in Lean:** the rest of Theorem B. This means that for $t\ge3$ the value $\Sigma=1/2$ forces $k=3$, and that the six permutations are the only example with $t\ge3$ and this value. The short argument at the end of Section 4 is not in Lean either; its conclusion $\Sigma<1$ also follows from Theorem A. The numbers in Section 3 for the seventh card and for one point per sequence come from the program `tests/check.py`, which uses exact fractions. The program also counts the 360 orderings at the end of Section 4, and it compares the sum with (2) for several hundred random examples. These are tests and not proofs.

## 7. Prior work and credit

- **O'Neill and Verstraëte [1]** introduced Bollobás $(k,t)$-tuples, proved (1), showed that it is tight for $t=2$, and asked the question. The reduction to $k=t$ in Step 0 is theirs. They prove (1) by counting permutations of the ground set, and that equality fails for $t\ge3$ follows easily from this proof (end of Section 4). The remark on open cases is the same in the arXiv version 2 and in the journal. The question is older: the first arXiv version, of 3 December 2018, already has the inequality (Theorem 4) and this remark (p. 15). On the last page of slides of 12 March 2019 O'Neill lists as an open problem "Show that the Bollobás type Inequality is tight in any case where $t\ge3$."
- **Bollobás [2]** proved the case $k=t=2$. For $t\ge3$ one can read off from (i) and (ii) that the sets $P$ and $R$ for the different indices $a$ satisfy the hypothesis of that inequality.
- **Lubell [4], Meshalkin [5], Yamamoto [6]** and **Sperner [8]** found the classical results on antichains, the LYM inequality and Sperner's theorem, that do most of the work here.
- **Yue [3], [7]** studies other inequalities of this kind. The second paper refutes a conjecture of Hegedüs and Frankl on a different notion of tuples. In these two papers we found no statement on whether (1) is tight for $t\ge3$.

We found no earlier answer to the question. Novelty is not established. The search had gaps. In particular, we could not read O'Neill's thesis, and we did not see a complete list of the papers that cite [1]. Details are in `novelty_assessment.md`.

## 8. Limits

The proof is short and uses only classical tools. An expert would probably call it routine once the question is taken up.

Let $t\ge3$, as in Theorems A and B. The bound $m/((m-1)^2+2)$ is reached only for $t=m=3$: for $m\ge4$ the number $s$ in Step 3 is at least 3, and then (5) is strict. This has a written proof only. For $k=t=m$ the maximum is the sum for the $t!$ permutations of $1,\dots,t$, which is $1/1401400$ for $t=4$. Indeed, each of the $t$ sets $S_j(x)$ of a full point then has exactly one element, every permutation must occur, and further points only make blocks larger. This has a written proof only, too. For $m>t$ we do not know the true maximum. For $t=3$ and $k\ge4$ the sum is always less than $1/2$; for $m=3$ this rests on the written part of Theorem B, not on Lean. We do not know the best constant there. We also do not give new bounds for the covering numbers of hypergraphs that the paper studies.

We used version 2 of [1] on arXiv, dated 7 June 2020 there, and the journal version. We used version 1 only for the history in Section 7.

## References

[1] J. O'Neill and J. Verstraëte. *A generalization of the Bollobás set pairs inequality*. Electronic Journal of Combinatorics 28(3) (2021), #P3.8. [doi:10.37236/9627](https://doi.org/10.37236/9627), [arXiv:1812.00537v2](https://arxiv.org/abs/1812.00537v2).

[2] B. Bollobás. *On generalized graphs*. Acta Mathematica Academiae Scientiarum Hungaricae 16 (1965), 447–452. We know it through [1].

[3] E. Yue. *Some new Bollobás-type inequalities*. [arXiv:2405.17639v2](https://arxiv.org/abs/2405.17639v2), 2024.

[4] D. Lubell. *A short proof of Sperner's lemma*. Journal of Combinatorial Theory 1 (1966), 299. We know it through [3].

[5] L. D. Meshalkin. *Generalization of Sperner's theorem on the number of subsets of a finite set*. Theory of Probability and its Applications 8 (1963), 203–204. We know it through [3].

[6] K. Yamamoto. *Logarithmic order of free distributive lattice*. Journal of the Mathematical Society of Japan 6 (1954), 343–353. We know it through [3].

[7] E. Yue. *On Bollobás-type theorems of d-tuples*. [arXiv:2411.17192v3](https://arxiv.org/abs/2411.17192v3), 2024.

[8] E. Sperner. *Ein Satz über Untermengen einer endlichen Menge*. Mathematische Zeitschrift 27 (1928), 544–548. [doi:10.1007/BF01171114](https://doi.org/10.1007/BF01171114). We have not read it; the data are from Crossref.
