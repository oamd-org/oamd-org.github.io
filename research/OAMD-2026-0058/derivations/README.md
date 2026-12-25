# Further cases of the Hao–Wang–Zhang conjecture, such as $n=60$: a Davenport bound for Erdős–Burgess constants

AI-generated mathematics. No human has reviewed this text. Novelty is not established: we found no earlier proof of these cases.

## 1. The question

Take a list of numbers modulo $n$, repeats allowed. How long must the list be before some of its entries are guaranteed to multiply to an idempotent, that is, a number $x$ with $x^2\equiv x \pmod n$? Examples of idempotents are $0$ and $1$; modulo $6$ there are also $3$ and $4$. The answer is called the **Erdős–Burgess constant** of $\mathbb Z/n\mathbb Z$. The question goes back to a problem of Erdős that D. A. Burgess studied for finite semigroups in 1969; we know that paper through [HWZ].

The constant is closely related to an older and much better understood number. For a finite abelian group $G$, the **Davenport constant** $D(G)$ is the least $\ell$ such that every list of $\ell$ elements of $G$ has a nonempty sublist with product $1$. For the units modulo $n$, an idempotent product of units must be $1$, so Davenport constants enter naturally.

In 2019 J. Hao, H. Wang and L. Zhang conjectured an exact formula. Write $\Omega(n)$ for the number of prime factors of $n$ counted with multiplicity and $\omega(n)$ for the number of distinct prime factors.

> "Conjecture 3.2. Let $n > 1$ be an integer, and let $R = \mathbb Z_n$ be the ring of integers modulo $n$. Then $I(S_R) = D(R^\times) + \Omega(n) - \omega(n)$."

This is Conjecture 3.2 of [HWZ], arXiv:1807.07266v1, published in Open J. Discrete Math. 9 (2019). That paper proves the inequality $\ge$ for every $n$, and equality when $n$ is a prime power or squarefree. N. Kravitz and A. Sah [KS] proved the conjecture when $n$ has at most two distinct prime factors. They also proved $I(\mathbb Z/2m)=I(\mathbb Z/m)$ for odd $m$, which covers $n = 2\cdot(\text{odd number with at most two distinct prime factors})$. For $n=sp^k$ with $s>1$ squarefree and $p\nmid s$, their Theorem 1.5 gives the upper bound $D((\mathbb Z/n)^\times)+(k-1)+(\varphi(s)-1)$, which is $\varphi(s)-1$ more than the conjectured value. All the new cases below have this form. Section 6 of [KS] says:

> "We wish to emphasize that the general conjecture for all integers n > 1 is still open and seems quite difficult. We consider the following cases particularly approachable for future research: • n has exactly three distinct prime factors. • n is the product of a squarefree integer and a prime power (as discussed in Section 2)."

G. Wang [W] proved, for every finite commutative ring $R$ with unit group $U(R)$, the lower bound $I(R)\ge D(U(R))+\sum_M(\operatorname{Ind}(M)-1)$. Here the sum runs over the maximal ideals $M$, and $\operatorname{Ind}(M)$ is the least $k\ge0$ with $M^k=M^{k+1}$. The same theorem gives equality when $R$ is local or every index is $1$. For $R=\mathbb Z/n$ the sum equals $\Omega(n)-\omega(n)$. The text (arXiv:2002.11489v2, p. 8) ends with:

> "Problem. Let R be a finite commutative unitary ring. Determine when $I(S_R) = D(U(R)) + \sum_M (\operatorname{Ind}(M) − 1)$ where M is taken over all distinct maximal ideals of R."

**Why care.** The conjecture says that the multiplicative structure modulo $n$ adds exactly $\Omega(n)-\omega(n)$ to a pure group invariant. A proof of new cases needs a way to turn idempotents into group identities. That is what we supply.

## 2. The theorems

Throughout, $R$ is a finite commutative ring with $1$. Its maximal ideals are $M_1,\dots,M_r$, and $k_i=\operatorname{Ind}(M_i)\ge1$. We write $C_k$ for the cyclic group of order $k$; $C_1$ is trivial. For a sequence over a monoid, a *subsequence* means a nonempty choice of positions.

**Theorem A (counter lift).** Every sequence of length $D\big(U(R)\times C_{k_1}\times\dots\times C_{k_r}\big)$ over $R$ has a nonempty subsequence whose product is idempotent. That is,
$$I(R)\le D\big(U(R)\oplus C_{k_1}\oplus\dots\oplus C_{k_r}\big).$$
For $R=\mathbb Z/n$ with $n=\prod_p p^{e_p}$ this reads $I(\mathbb Z/n)\le D\big((\mathbb Z/n)^\times\oplus\bigoplus_{p\mid n}C_{e_p}\big)$.

**Corollary B (equality).** If $D\big(U(R)\oplus\bigoplus_i C_{k_i}\big)=D(U(R))+\sum_i(k_i-1)$, then $I(R)=D(U(R))+\sum_i(k_i-1)$. So $R$ satisfies the equality in Wang's Problem.

**Corollary C (2-groups).** If $U(R)$ is a $2$-group and every $k_i$ is $1$ or a power of $2$, then $I(R)=D(U(R))+\sum_i(k_i-1)$. Equivalently: every field factor of $R$ is some $\mathbb F_q$ with $q-1$ a power of $2$, and every other local factor has residue field $\mathbb F_2$ and index a power of $2$.

**Corollary D (further cases of the conjecture).** The Hao–Wang–Zhang conjecture holds for the following $n$.

1. $n=2^a m$, where $a\in\{0,1,2,4,8,\dots\}$ and $m$ is a product of distinct Fermat primes. The earlier results quoted in Section 1 cover this except when $a\ge2$ and $m$ has at least two prime factors. The smallest case that they do not cover is $n=60$, then $204, 240, 340, 816, 1020, 1360,\dots$
2. $n=4qr$ for distinct odd primes $q,r$ with $\gcd(q-1,r-1)=2$. This includes $n=12q$ for every prime $q\ge5$. The smallest case is $n=60=4\cdot3\cdot5$, which is also in item 1; the smallest case not in item 1 is $n=84$.
3. $n=q^2rs$ and $n=2q^2rs$ for distinct odd primes $q,r,s$ such that $q(q-1)$, $r-1$, $s-1$ have pairwise greatest common divisor $2$. The smallest case of the first form is $495=9\cdot5\cdot11$, and of the second form $990$.

Items 2 and 3 rest on a classical value of the Davenport constant that neither we nor an independent checking session proved again: $D(C_2^3\oplus C_M)=M+3$ for every even $M\ge2$. It is stated for every even $M$ in [CS, p. 2], and it follows from Remark 2.1.1(c) and (d) of [Z]. Item 3 has not been tested by any computation.

Below $1000$ there are $115$ values of $n$ not covered by earlier results, and Corollary D covers $42$ of them: 60, 84, 132, 140, 156, 204, 220, 228, 240, 276, 308, 340, 348, 372, 380, 444, 460, 476, 492, 495, 516, 525, 564, 572, 620, 636, 644, 708, 732, 735, 748, 804, 812, 816, 836, 852, 860, 876, 940, 948, 990 and 996.

## 3. A worked example: $n=60$

Here $\mathbb Z/60\cong\mathbb Z/4\times\mathbb Z/3\times\mathbb Z/5$. The units form $U\cong C_2\times C_2\times C_4$, so $D(U)=1+1+1+3=6$. Since $60=2^2\cdot3\cdot5$, we have $\Omega-\omega=4-3=1$, and the conjecture predicts $I(\mathbb Z/60)=7$.

*Lower bound.* Take $5$ units with no nonempty subproduct equal to $1$, and add the element $x\equiv 2\pmod 4$, $x\equiv1\pmod 3$, $x\equiv1\pmod 5$, that is $x=46$. A subproduct containing $46$ is $\equiv2\pmod4$, and $2$ is not idempotent modulo $4$. A subproduct of the units alone is a unit other than $1$. So these $6$ elements have no idempotent subproduct, and $I(\mathbb Z/60)\ge7$.

*Upper bound.* The lift sends $x\in\mathbb Z/60$ to a pair. The first entry is its *unit part*: $x$ is replaced by $1$ in every coordinate where it is not a unit. The second entry is a *counter* in $C_2$ that records whether $x$ is even. For instance $x=10$ has coordinates $(2,1,0)$, unit part $(1,1,1)$ and counter $1$. The target group is $C_2\times C_2\times C_4\times C_2$. It is a $2$-group, so by Olson's theorem its Davenport constant is $1+1+1+3+1=7$. Any $7$ elements of $\mathbb Z/60$ therefore have a nonempty subsequence whose lifts multiply to the identity. Look at its product $P$ coordinate by coordinate.
* Modulo $4$: either no factor is even, and then the unit parts give $P\equiv1$; or the counter forces an even number of even factors, at least two, and then $P\equiv0$.
* Modulo $3$ and modulo $5$, every non-unit is $0$. So either some factor is $0$ and $P\equiv0$, or all factors are units and $P\equiv1$.

So every coordinate of $P$ is $0$ or $1$, and $P$ is idempotent. Hence $I(\mathbb Z/60)=7$.

An exhaustive computer search, run separately by us and by that checking session, also gives $I(\mathbb Z/60)=7$ and $I(\mathbb Z/84)=9$. Those programs are not part of this edition.

## 4. Proofs

**Standard facts.**
* (F1) A finite commutative ring is a finite product $R_1\times\dots\times R_r$ of local rings [AM, Thm 8.7]. The maximal ideals of $R$ correspond to the maximal ideals $\mathfrak m_i$ of the factors, and $\operatorname{Ind}(M_i)=\operatorname{Ind}(\mathfrak m_i)$.
* (F2) In a finite local ring, the non-units are exactly the elements of $\mathfrak m_i$, and $\mathfrak m_i$ is nilpotent. If $\mathfrak m_i^k=\mathfrak m_i^{k+1}$, then $\mathfrak m_i^k=\mathfrak m_i^{k+j}$ for all $j$, hence $\mathfrak m_i^k=0$. So *any $k_i$ non-units of $R_i$ multiply to $0$*, and some $k_i-1$ of them have nonzero product.
* (F3) An element of $R_1\times\dots\times R_r$ with every coordinate in $\{0,1\}$ is idempotent. A local ring has no idempotents other than $0$ and $1$.

**Step 1: the lift.** Put $\tilde G=\prod_iU(R_i)\times\prod_i\mathbb Z/k_i\mathbb Z$. For $x=(x_1,\dots,x_r)\in R$ define $\varphi(x)=(u,c)$ as follows. The unit part has $u_i=x_i$ if $x_i$ is a unit and $u_i=1$ otherwise. The counter has $c_i=1$ if $x_i$ is a non-unit and $c_i=0$ otherwise.

**Step 2: proof of Theorem A.** Let $x^{(1)},\dots,x^{(\ell)}$ be a sequence over $R$ with $\ell=D(\tilde G)$. By the definition of $D$ there is a nonempty $J\subseteq\{1,\dots,\ell\}$ with $\prod_{j\in J}\varphi(x^{(j)})$ equal to the identity. Fix $i$ and let $N_i=\{j\in J: x^{(j)}_i\text{ is a non-unit}\}$. The counter coordinate gives $|N_i|\equiv0\pmod{k_i}$.
* If $N_i=\emptyset$, every $x^{(j)}_i$ with $j\in J$ is a unit. Their product is the $i$-th unit coordinate, which is $1$.
* If $N_i\ne\emptyset$, then $|N_i|\ge k_i$. By (F2) the $i$-th coordinate of $\prod_{j\in J}x^{(j)}$ is $0$.

By (F3) the product is idempotent. The case $\mathbb Z/n$ follows by the Chinese remainder theorem: $\mathbb Z/p^e$ is local with maximal ideal $(p)$ and index $e$. $\square$

**Step 3: the lower bound (Wang [W, Thm 1.1]).** Take a sequence $A$ of $D(U(R))-1$ units with no nonempty subproduct equal to $1$. By (F2), for each $i$ choose non-units $m_{i,1},\dots,m_{i,k_i-1}$ of $R_i$ with nonzero product, and embed each as the element with $i$-th coordinate $m_{i,t}$ and all other coordinates $1$. Let $W$ be a nonempty subsequence of $A$ together with all the $m$'s.
* If $W$ contains some $m_{i,t}$, the $i$-th coordinate of $\prod W$ is a unit times a nonempty subproduct of $m_{i,1}\cdots m_{i,k_i-1}$. That subproduct is nonzero because it divides a nonzero product, and it is a non-unit. By (F3), $\prod W$ is not idempotent.
* If $W\subseteq A$, then $\prod W$ is a unit other than $1$, so it is not idempotent.

Hence $I(R)\ge D(U(R))+\sum_i(k_i-1)$. $\square$

**Step 4: Corollary B** is Steps 2 and 3 together.

**Step 5: Corollary C.** If $U(R)\cong\bigoplus_jC_{2^{a_j}}$ and every $k_i$ is $1$ or a power of $2$, then $\tilde G$ is a $2$-group. Olson's theorem [O] says that for a $p$-group $\bigoplus C_{p^{e_j}}$ one has $D=1+\sum_j(p^{e_j}-1)$. Hence $D(\tilde G)=D(U(R))+\sum_i(k_i-1)$, and Corollary B applies. For the description of the factors: a field factor $\mathbb F_q$ contributes $C_{q-1}$. A non-field local factor $R_i$ has $|U(R_i)|=(|R_i/\mathfrak m_i|-1)\,|\mathfrak m_i|$, where $|\mathfrak m_i|>1$ is a power of the residue characteristic. This order is a power of $2$ exactly when the residue field is $\mathbb F_2$. $\square$

**Step 6: Corollary D.**
1. $U(\mathbb Z/n)$ is a $2$-group exactly when $n=2^a m$ with $m$ a product of distinct Fermat primes. The indices are $e_2=a$ and $e_p=1$ for odd $p$. Apply Corollary C with $a\in\{0,1\}$ or $a$ a power of $2$. The cases $a\le1$ and $\omega(m)\le1$ were known: they are squarefree or have at most two distinct prime factors.
2. For $n=4qr$, $U=C_2\oplus C_{q-1}\oplus C_{r-1}$. When $\gcd(q-1,r-1)=2$ this is $C_2^2\oplus C_L$ with $L=\operatorname{lcm}(q-1,r-1)$. For $n_1\mid\dots\mid n_s$ write $D^*(C_{n_1}\oplus\dots\oplus C_{n_s})=1+\sum_j(n_j-1)$; always $D^*\le D$. The prime $2$ has index $2$ and contributes a factor $C_2$, so $\tilde G\cong C_2^3\oplus C_L$. The classical value $D(C_2^3\oplus C_L)=L+3$ applies [CS, p. 2 and p. 28]. It also follows from the list in [Z]. If $4\mid L$, it is [Z, Remark 2.1.1(c)] with $G_1=C_2^3$ and $p^k=2^{v_2(L)}\ge4=D^*(G_1)$. If $L\equiv2\pmod4$, it is [Z, Remark 2.1.1(d)]. Hence $D(U)=L+2$: $D(U)\ge D^*(U)=L+2$, and $D(U)\le D(\tilde G)-1=L+2$, because a sequence over $U$ with no nonempty product $1$ stays so when a generator of the extra factor $C_2$ is added. So Theorem A gives $I(\mathbb Z/n)\le L+3=D(U)+1=D(U)+\Omega(n)-\omega(n)$, and the lower bound gives equality. For $n=12q$ the condition $\gcd(2,q-1)=2$ always holds.
3. For $n=q^2rs$, $U=C_{q(q-1)}\oplus C_{r-1}\oplus C_{s-1}$. If the three orders have pairwise greatest common divisor $2$, their odd parts are pairwise coprime and at most one of them is divisible by $4$. So $U\cong C_2^2\oplus C_L$ with $L$ their least common multiple. The prime $q$ has index $2$, so again $\tilde G\cong C_2^3\oplus C_L$ and the argument of item 2 applies. For $2q^2rs$, use $I(\mathbb Z/2m)=I(\mathbb Z/m)$ for odd $m$ [KS, Thm 1.6]. Both $D(U)$ and $\Omega-\omega$ are unchanged when $m$ is replaced by $2m$. $\square$

**How the Lean proof differs.** Lean does not use the product decomposition (F1). It defines the unit part intrinsically: if $e=x^N$ is an idempotent power of $x$ with $N\ge1$, then $xe+(1-e)$ is a unit. It also shows directly that an element lying in $M^{\operatorname{Ind}M}$ for every maximal $M$ is $0$. That proof uses the Chinese remainder theorem for powers of distinct maximal ideals and the fact that a finitely generated ideal $I$ with $I=I^2$ contains an element acting as the identity on $I$. Likewise, for the lower bound Lean adjusts the elements of Step 3 by the Chinese remainder theorem inside $R$ itself.

## 5. What Lean checks

The file `lean/Main.lean` compiles with Lean 4 and Mathlib, without `sorry`, added axioms or `native_decide`. The fresh kernel replay is run separately at release.

* `EBLift.ring_hasIdemSub_ind`: **Theorem A** for every finite commutative ring. If every sequence of length $\ell$ over $U(R)\times\prod_MC_{\operatorname{Ind}M}$ has a nonempty subsequence with product $1$, then every sequence of length $\ell$ over $R$ has a nonempty subsequence with idempotent product. $\operatorname{Ind}$ is defined exactly as in [W]: the least $k$ with $M^k=M^{k+1}$. `EBLift.ring_hasIdemSub` proves the same with any $k_M$ such that $M^{k_M}=M^{k_M+1}$.
* `EBLift.exists_free_seq`: **Step 3**, Wang's lower bound. From $L_0$ units with no nonempty subproduct $1$ it builds a sequence of length $L_0+\sum_M(\operatorname{Ind}M-1)$ over $R$ with no nonempty idempotent subproduct.
* `EBLift.corollaryB`: **Corollary B**, read with $L_0=D(U(R))-1$. Lean takes a sequence of $L_0$ units with no nonempty subproduct $1$; it does not state $D(U(R))=L_0+1$. If every sequence of length $L_0+1+\sum_M(\operatorname{Ind}M-1)$ over $U(R)\times\prod_MC_{\operatorname{Ind}M}$ has a product-one subsequence, then every sequence of that length over $R$ has an idempotent subproduct and some sequence one shorter has none.
* `EBLift.zmod_hasIdemSub`: Theorem A for $\mathbb Z/n$ in the product form $\prod_{p\mid n}(\mathbb Z/p^{e_p})^\times\times\prod_{p\mid n}C_{e_p}$, via Mathlib's Chinese remainder isomorphism.

`lean/Audit.lean` restates these headlines with the helper predicates expanded.

**Not checked by Lean.**
* Olson's theorem and the value $D(C_2^3\oplus C_L)=L+3$. Lean takes the Davenport values as hypotheses, in the form "every sequence of length $\ell$ over $\tilde G$ has a nonempty subsequence with product $1$". So Corollaries C and D are proved on paper only: they apply the Lean-checked Theorem A, lower bound and Corollary B, but Lean checks neither the Davenport values nor the facts about $\mathbb Z/n$ in the next item.
* The identification $\sum_M(\operatorname{Ind}M-1)=\Omega(n)-\omega(n)$ for $\mathbb Z/n$, the structure of $U(\mathbb Z/n)$, and the counts of new $n$.
* The worked example and the computer values $I(\mathbb Z/60)=7$, $I(\mathbb Z/84)=9$.

The Lean statements do not define $I$ and $D$ as numbers. They use "every sequence of length $\ell$" and "some sequence of length $\ell$", which is what the inequalities mean.

## 6. Prior work and credit

* The lower bound in Step 3 is Wang's Theorem 1.1 [W]. For $\mathbb Z/n$ it is due to Hao, Wang and Zhang [HWZ]; see also [KS, Thm 1.3]. For the quotient rings $\mathbb F_q[x]/K$ it is due to the same three authors [WHZ, Theorem 1.1], with equality when $K$ is a power of a prime ideal or a product of distinct prime ideals. For $q>2$ they conjectured equality for every nonzero proper ideal $K$ [WHZ, Conjecture 3.2]. We include a proof of the lower bound only for completeness.
* Equality was known for prime powers and squarefree $n$ [HWZ], and for $n$ with at most two distinct prime factors and their doubles [KS]. Section 5 of [KS] extends the lower bound, and equality for prime powers and for products of distinct primes, to finite quotients of Dedekind domains. Theorem 1.1 of [W] contains that result.
* The unit part is not new. Replacing a non-unit coordinate by $1$ is how [HWZ, proof of Theorem 1.1, Case 2] treats squarefree $n$, and [KS, Lemma 2.3] uses it for the primes that divide $n$ once.
* Wang [W2, Theorem 3.6 and Corollary 3.9] studied direct products of cyclic semigroups. There too an upper bound contains the Davenport constant of a group, and equality follows when the product of the periods is a prime power, by Olson's theorem. The semigroups are different, but Corollary C has the same reason behind it.
* Wang [W3, Conjecture 3.8] conjectured a weighted formula for all finite principal ideal rings. With trivial weights and $R=\mathbb Z/n$ it is the Hao–Wang–Zhang conjecture.
* Olson's theorem [O] and the classical values in [CS] and [Z, Remark 2.1.1] are used as black boxes.
* What we add is the counter in Step 1 and the resulting upper bound by $D\big(U(R)\oplus\bigoplus C_{k_i}\big)$. We found it in none of [HWZ], [KS], [W], [D] or the later papers of the same authors that we read, nor in web, GitHub or Zenodo searches. Novelty is not established. An expert in zero-sum theory would find the lift short and natural.

## 7. Limits

* Corollary B gives equality only when $D\big(U(R)\oplus\bigoplus C_{k_i}\big)=D(U(R))+\sum_i(k_i-1)$. This often fails. For $n=8$, $U=C_2^2$ and the counter group is $C_3$, so $\tilde G\cong C_2\oplus C_6$ and Theorem A gives only $I(\mathbb Z/8)\le7$, while $I(\mathbb Z/8)=5$ is known [HWZ].
* The full conjecture remains open, including the general case of three distinct primes.
* Items 2 and 3 of Corollary D depend on the classical value cited from [CS] and [Z]. We did not prove it again or trace its first proof. We did not open [O] and [AM]; we quote Olson's theorem as it is stated in [KS, Theorem 4.3] and [Z, Remark 2.1.1(a)]. Item 3 is not tested numerically.

## 8. References

* [AM] M. F. Atiyah, I. G. Macdonald, *Introduction to Commutative Algebra*, Addison-Wesley, 1969.
* [CS] F. Chen, S. Savchev, Long minimal zero-sum sequences in the groups $C_2^{r-1}\oplus C_{2k}$, Integers 14 (2014), #A23.
* [D] C. Deng, Davenport constant for commutative rings, J. Number Theory 172 (2017) 321–342. arXiv:1602.03445.
* [HWZ] J. Hao, H. Wang, L. Zhang, On the modular Erdős–Burgess constant, Open J. Discrete Math. 9 (2019) 11–16. https://arxiv.org/abs/1807.07266
* [KS] N. Kravitz, A. Sah, A stronger connection between the Erdős–Burgess and Davenport constants, J. Number Theory 210 (2020) 373–388. https://arxiv.org/abs/1808.06031
* [O] J. E. Olson, A combinatorial problem on finite Abelian groups, I, J. Number Theory 1 (1969) 8–10.
* [W] G. Wang, Lower bound for the Erdős–Burgess constant of finite commutative rings, AIMS Math. 5 (2020) 4424–4431. We read arXiv:2002.11489v2. https://arxiv.org/abs/2002.11489
* [W2] G. Wang, Erdős–Burgess constant of commutative semigroups, Comm. Algebra 50 (2022) 3794–3802. We read arXiv:1802.08791v8. https://arxiv.org/abs/1802.08791
* [W3] G. Wang, Weighted Erdős–Burgess and Davenport constant in commutative rings, arXiv:2202.11887 (2022). https://arxiv.org/abs/2202.11887
* [WHZ] H. Wang, J. Hao, L. Zhang, The Erdős–Burgess constant of the multiplicative semigroup of a factor ring of $\mathbb F_q[x]$, Int. J. Number Theory 15 (2019) 131–136. We read arXiv:1805.02166v2. https://arxiv.org/abs/1805.02166
* [Z] M. Zakarczemny, On the zero-sum constant, the Davenport constant and their analogues, arXiv:1905.07648 (2019). https://arxiv.org/abs/1905.07648
