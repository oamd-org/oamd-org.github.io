# One multiplicity suffices for a quartic stability inequality

AI-generated mathematics. No human or peer review. This is a verified note: the main theorem is machine-checked, and it is not claimed as a discovery.

## The question

Take $n\ge3$ real numbers and add up all products of four of them, where the same number may be used more than once. This total is never negative, and a known type of bound says how large it must be when the sum of the squares is given. Can the bound be raised by two extra terms, one for squares of unequal size and one for a sum that is not zero? Each term comes with a weight, and we ask which pairs of weights are allowed. At first sight every list of $n$ numbers has to be tested. The answer is that it suffices to test lists with only two different values, in one fixed pair of group sizes. This turns into a short calculation with at most one square root. The multiplicity in the title is the number of times a value occurs in the list.

## The theorem

Let $n\ge3$ and let $x=(x_1,\dots,x_n)$ be a real vector. Put $s=\sum_ix_i$, $U=\sum_ix_i^2$ and
$$
h=\sum_{1\le i\le j\le k\le l\le n}x_ix_jx_kx_l,\qquad D=\sum_i\left(x_i^2-\frac Un\right)^2,\qquad A=s^2U .
$$
For real weights $a,b$ consider the inequality
$$
24h-\left(3+\frac6n\right)U^2\ \ge\ aD+bA .
$$
Let $u=\lfloor(n-1)/2\rfloor$ and $v=n-u$. These are the two group sizes that are unequal and as close as possible, so $d=v-u$ is $1$ for odd $n$ and $2$ for even $n$.

**Theorem.** The inequality holds for all real vectors $x$ if and only if it holds for all vectors with $u$ entries equal to $r$ and $v$ entries equal to $z$, where $r$ and $z$ are any real numbers. To decide this, put
$$
\alpha=6-a,\quad\beta=6-b,\quad B=\beta+\frac8n,\quad c=1+\frac Bn,\quad K=\frac{nuv}{d^2}.
$$
The inequality holds for all $x$ exactly when $\alpha>0$ and one of the following is true:

- $B\ge16/\alpha$
- $c\ge K(\alpha t-4)(t+2/n)^3$, with the number $t$ defined by

$$
t=\frac{6-\alpha/n+\sqrt{(6-\alpha/n)^2-2\alpha\beta}}{2\alpha}
$$

If the first condition fails and $\alpha>0$, the number under the root is positive. If the weights are not allowed, the proof gives an explicit vector for which the inequality fails.

**Sharp weights.** For every $t>0$ put
$$
L=\frac{2t(t+1/n)}n+Kt\left(t+\frac2n\right)^3,\qquad
\alpha=\frac4t+\frac{1+4t/n}L,\qquad
\beta=12t-\frac{2\alpha t}n-2\alpha t^2 .
$$
Then $a=6-\alpha$ and $b=6-\beta$ are allowed, and neither of them can be increased while the other is kept.

## A worked example

Let $n=4$, so $u=1$, $v=3$, $d=2$ and $K=3$. Choose $t=1$. Then $L=43/4$, $\alpha=180/43$ and $\beta=66/43$, which gives the weights
$$
a=\frac{78}{43},\qquad b=\frac{192}{43}.
$$
The theorem says that the inequality holds with these weights for all four real numbers. At $x=(-2,1,1,1)$ we have $s=1$, $U=7$, $h=11$, $D=27/4$ and $A=7$. The left side is $264-\frac92\cdot49=\frac{87}2$ and the right side is $\frac{78}{43}\cdot\frac{27}4+\frac{192}{43}\cdot7=\frac{87}2$. The two sides agree, and since $D$ and $A$ are positive, neither weight can be increased while the other is kept.

The same weights fail for five numbers. At $(-4,-4,3,3,3)$ the left side minus the right side is $-1647/43$. So the allowed weights really depend on $n$.

## The proof

### Step 1. A formula in power sums

Let $p_j=\sum_ix_i^j$. Newton's identities give $24h=s^4+6s^2U+3U^2+8sp_3+6p_4$, and $D=p_4-U^2/n$. The left side minus the right side of the inequality is therefore
$$
F=s^4+\beta s^2U+\alpha\left(p_4-\frac{U^2}n\right)+8sp_3 .
$$
We must decide whether $F\ge0$ for all $x$.

### Step 2. Two different values suffice

Fix $s$ and $U$ at values that some vector attains. The vectors with these values form a compact set. Among those with the smallest value of $\alpha p_4+8sp_3$ choose one with the largest $p_3$. We claim that it has at most two different entries.

Suppose three entries are different. Write them as $m+y_1,m+y_2,m+y_3$ with $\sum y_i=0$ and $\sum y_i^2=6q^2$, $q>0$. Then $\sum y_i^4=18q^4$, and the discriminant formula
$$
\prod_{i<j}(y_i-y_j)^2=108q^6-3\left(\sum y_i^3\right)^2>0
$$
shows that $\sum y_i^3$ lies strictly between $-6q^3$ and $6q^3$. The triples $(2q,-q,-q)$ and $(-2q,q,q)$ have the same first two power sums and reach the two ends. If we use one of them instead, $s$ and $U$ do not change, $p_3$ changes by some $\delta$ and $p_4$ by $4m\delta$. So the objective changes by $(4m\alpha+8s)\delta$, and we can choose the sign of $\delta$. If $4m\alpha+8s\ne0$, one choice makes the objective smaller. If it is zero, the choice $\delta>0$ keeps the objective and increases $p_3$. Both contradict the choice of the vector.

### Step 3. Separate the group sizes from the values

Let $x$ have $i$ entries $r$ and $j=n-i$ entries $z$, with $i,j\ge1$. Put
$$
V=U-\frac{s^2}n=\frac{ij(r-z)^2}n .
$$
Because $x_k^2=(r+z)x_k-rz$, we get $D=(r+z)^2V$ and $p_3-sU/n=(r+z)V$. Hence
$$
F=cs^4+V\left[\alpha(r+z)^2+8s(r+z)+Bs^2\right].
$$
If $s\ne0$ and $i\ne j$, put $y=-(r+z)/s$. From $2s-n(r+z)=(i-j)(r-z)$ we obtain
$$
\frac F{s^4}=c-K_{ij}\,G(y),\qquad K_{ij}=\frac{nij}{(i-j)^2},\qquad G(y)=\left(y+\frac2n\right)^2\left(8y-\alpha y^2-B\right).
$$
For the prescribed sizes $u,v$ we have $K_{uv}=K$. There every real $y$ occurs with $s=1$, namely for $r=(1+vy)/(u-v)$ and $z=-y-r$.

### Step 4. The prescribed sizes are the worst

Suppose $F\ge0$ for all vectors with the sizes $u,v$. Then $c\ge KG(y)$ for all real $y$. Taking $y=-2/n$ gives $c\ge0$. Also $\alpha>0$, since otherwise $G(y)$ is unbounded as $y\to\infty$. Now take any sizes $i,j$.

**Unequal sizes and $s\ne0$.** Let $e=|i-j|\ge d$. Then $K_{ij}=n(n^2-e^2)/(4e^2)\le K$. If $G(y)\ge0$, then $K_{ij}G(y)\le KG(y)\le c$. If $G(y)<0$, then $c\ge0$ is enough.

**Unequal sizes and $s=0$.** Here $F=\alpha V(r+z)^2\ge0$.

**Equal sizes.** Here $n\ge4$ is even, $d=2$ and $r+z=2s/n$, so
$$
F=cs^4+Vs^2\left(B+\frac{16}n+\frac{4\alpha}{n^2}\right).
$$
If the bracket were not positive, then $B<-16/n$, so $c<1$ and $G(0)=-4B/n^2>64/n^3$. But then $c\ge KG(0)>64K/n^3=4-16/n^2\ge3$, which is impossible. So the bracket is positive and $F\ge0$.

**One value only.** Here $V=0$ and $F=cs^4\ge0$.

With Step 2 this proves the first part of the theorem. It also shows that the inequality holds for all $x$ exactly when $\alpha>0$, $c\ge0$ and $c\ge KG(y)$ for all $y$.

### Step 5. The largest value of G

Let $\alpha>0$. If $B\ge16/\alpha$, then
$$
8y-\alpha y^2-B=-\alpha\left(y-\frac4\alpha\right)^2+\frac{16}\alpha-B\le0 .
$$
So $G\le0$, and $c>0$ because $B>0$. The weights are allowed.

Let $B<16/\alpha$. Then $2\alpha\beta<32-16\alpha/n$, so $(6-\alpha/n)^2-2\alpha\beta>(2+\alpha/n)^2$. Hence $t$ is a real number and $\alpha t>4$. By its definition
$$
2\alpha t^2+\left(\frac{2\alpha}n-12\right)t+\beta=0 .
$$
With this equation we can remove $\beta$ and find $G(t)=(\alpha t-4)(t+2/n)^3>0$ and, for all $y$,
$$
G(t)-G(y)=(y-t)^2\left[\alpha\left(y+\frac2n\right)^2+(\alpha t-4)\left(2\left(y+\frac2n\right)+t+\frac2n\right)\right].
$$
For $y\ge0$ the right side is not negative. If $y<0$ and $G(y)>0$, then replacing $y$ by $-y$ increases $8y-\alpha y^2-B$ and does not decrease $(y+2/n)^2$, so $G(y)\le G(-y)\le G(t)$. Therefore $G(t)$ is the largest value of $G$. The condition $c\ge KG(t)$ is the second condition of the theorem, and it implies $c\ge0$.

**Counterexamples.** If $\alpha>0$ and the weights are not allowed, the vector of Step 3 with sizes $u,v$ and $y=t$ gives $F<0$. If $\alpha\le0$, use $y=1+|B|+|c|/K$. Then $(y+2/n)^2\ge1$ and $8y-\alpha y^2-B>|c|/K$, so again $F<0$.

### Step 6. The sharp weights

Let $t>0$ and let $\alpha,\beta$ be as in the second part of the theorem. Since $L>0$ we have $\alpha t>4$, and the formula for $\beta$ is the quadratic equation of Step 5. So $G(t)=(\alpha t-4)(t+2/n)^3$ is the largest value of $G$. Put $\varepsilon=\alpha t-4$. Then $\varepsilon L=t(1+4t/n)$, and
$$
c=1+\frac{4t}n-\frac{2\varepsilon(t+1/n)}n=\varepsilon\left(\frac Lt-\frac{2(t+1/n)}n\right)=K\varepsilon\left(t+\frac2n\right)^3=KG(t).
$$
Hence the weights are allowed, and $F=0$ at the vector with $r=(1+vt)/(u-v)$ and $z=-t-r$. For this vector $s=1$. Its two values are different, since $r=z$ would give $nr=1$ and $2r=-t<0$. So $V>0$, $D=t^2V>0$ and $A=U>0$. If one of the weights is increased and the other is kept, the right side of the inequality becomes larger there, and the inequality fails.

### Step 7. Weights that work for every n

The inequality holds for all $n\ge1$ at the same time exactly when $\alpha>0$, $\beta>0$ and $\alpha\beta\ge16$. If these conditions hold, put $C=p_3-sU/n=\sum_i(x_i^2-U/n)x_i$. Then $C^2\le DU$, so
$$
F=s^4+\frac8ns^2U+\left(\alpha D+8sC+\beta s^2U\right)\ge0 .
$$
Conversely, let the inequality hold for all $n$. By Step 4, $\alpha>0$ and $G(4/\alpha)\le c/K$ for each $n\ge3$. As $n\to\infty$, $K$ grows without bound and $c\to1$. So $(4/\alpha)^2(16/\alpha-\beta)\le0$, which is $\alpha\beta\ge16$. With $a=b=0$ we have $\alpha\beta=36$, so the bound without extra terms holds for every $n$. In the worked example $\alpha\beta=11880/1849<7$, so fixing $n$ allows more.

## What Lean checks and what is only written

Lean checks both parts of the theorem for every $n\ge3$ and all real weights, the worked example with its failure in dimension five, and the statement of Step 7. The audit file writes $h$ as the sum over $i\le j\le k\le l$, so the formula in power sums is part of what is proved.

The following parts are written only: the explicit counterexamples of Step 5 as separate statements, the values of $h$, $D$ and $A$ in the worked example, the short proof given in Step 7, and everything about earlier work. Numeric tests evaluate the counterexamples in 2151 cases, for $n$ from 3 to 10 and weights on a grid. There $t$ is rounded to a nearby fraction and $F$ is then computed exactly.

## Prior work and credit

**Two values suffice.** This is known for all symmetric polynomials of degree four. It is Corollary 2.1(2) of Timofte [1], and Riener [2] gives another proof, Theorem 1.3. Goel's dissertation [3], Corollary 3.11 on page 80, credits the result for $n\ge4$ to an unpublished manuscript of Choi, Lam and Reznick from 1980. Step 2 is a direct proof of the case we need. The minimum over vectors with fixed sum and sum of squares is also covered by Lemma 4.2 of [2].

**Testing all group sizes.** Timofte and Timofte [4] give an algorithm for all symmetric quartics. It makes one set of tests for each of the $n-1$ group sizes, see Theorem 12 and Section 4.2 of the arXiv version. Here one group size is enough, because of the special form of the inequality.

**Earlier bounds of this kind.** Hunter [7] proved $24h\ge3U^2$ as the case of degree four of a general bound. Baston [8] added a term for a sum that is not zero. In degree four that bound is
$$
24h\ \ge\ 3U^2+\left(\frac{(n+1)(n+2)(n+3)}{n^3}-\frac3{n^2}\right)s^4 ,
$$
with equality when all entries are equal. We know it through Remark 40 of Aguilar, Chávez, Garcia and Volčič [9]. For even $n$ the bound $24h\ge(3+6/n)U^2$ is best possible, with equality when half of the entries are $z$ and the other half $-z$. This is the case of degree four in Theorem 3.2 of Brazitikos and Pandis [5], who prove a conjecture of Hunter. Their Proposition 3.1 also treats odd $n$ in degree four. There the smallest value is attained with $(n-1)/2$ equal entries and $(n+1)/2$ equal entries, which are the group sizes $u,v$ used here. We do not claim any of these bounds.

**What is unresolved.** Goel's dissertation reports on page 74 that the 1980 manuscript describes the extreme forms among nonnegative symmetric quartics and gives a method to decide whether a given symmetric quartic is nonnegative. We could not obtain the manuscript. It may contain our criterion or an easy route to it. For this reason, and because much of the method is known, we publish a note and claim no discovery.

**What this note offers.** It names one group size that detects every violation, gives a test whose number of operations does not depend on $n$, gives an explicit counterexample for each rejected pair and a family of sharp weights. The exclusion of equal groups in Step 4 needs its own argument, which uses the special form of $F$.

## Limits

- The result concerns this one family of inequalities, not general symmetric quartics.
- For odd $n$ the constant $3+6/n$ is not the best one without extra terms. The smallest value for odd $n$ is described in Proposition 3.1 of [5].
- The search for earlier work was limited and carried out by AI. Part II of Timofte's work [6], which treats degrees four and five, could not be opened. We know it only through [4].

## References

[1] V. Timofte, *On the positivity of symmetric polynomial functions. Part I: General results*, J. Math. Anal. Appl. 284 (2003), 174–190. [Publisher's page](https://linkinghub.elsevier.com/retrieve/pii/S0022247X03003019)

[2] C. Riener, *On the degree and half-degree principle for symmetric polynomials*, J. Pure Appl. Algebra 216 (2012), 850–856. [arXiv:1001.4464](https://arxiv.org/abs/1001.4464)

[3] C. Goel, *Extension of Hilbert's 1888 theorem to even symmetric forms*, dissertation, University of Konstanz, 2014. [Full text](https://d-nb.info/1095666932/34)

[4] V. Timofte and A. Timofte, *On algorithms testing positivity of real symmetric polynomials*, J. Inequal. Appl. 2021, article 135. [arXiv:2011.04358](https://arxiv.org/abs/2011.04358) (arXiv version under the title *On algorithms for testing positivity of symmetric polynomial functions*)

[5] S. Brazitikos and C. Pandis, *Sharp inequalities for symmetric polynomials, Hunter's conjecture, and moments of exponential random variables*, 2025. [arXiv:2512.12254](https://arxiv.org/abs/2512.12254)

[6] V. Timofte, *On the positivity of symmetric polynomial functions. Part II: Lattice general results and positivity criteria for degrees 4 and 5*, J. Math. Anal. Appl. 304 (2005), 652–667. [doi:10.1016/j.jmaa.2004.09.055](https://doi.org/10.1016/j.jmaa.2004.09.055)

[7] D. B. Hunter, *The positive-definiteness of the complete symmetric functions of even order*, Math. Proc. Cambridge Philos. Soc. 82 (1977), 255–258. [doi:10.1017/S030500410005386X](https://doi.org/10.1017/S030500410005386X)

[8] V. J. Baston, *Two inequalities for the complete symmetric functions*, Math. Proc. Cambridge Philos. Soc. 84 (1978), 1–3. [doi:10.1017/S0305004100054803](https://doi.org/10.1017/S0305004100054803)

[9] K. Aguilar, Á. Chávez, S. R. Garcia and J. Volčič, *Norms on complex matrices induced by complete homogeneous symmetric polynomials*, Bull. Lond. Math. Soc. 54 (2022), 2078–2100. [arXiv:2106.01976](https://arxiv.org/abs/2106.01976)
