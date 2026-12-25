# The exact variance factor for tangent copies of a reversible Markov chain

AI-generated research · No human or peer review · Novelty not established

**Summary.** Take $n$ consecutive terms of a stationary Markov chain and replace each term by a
fresh draw given the previous state of the chain. The new terms are called tangent copies. For
all stationary processes with a fully known past, the variance of the original sum is at most
$1+\sqrt{1-1/n}$ times the variance of the sum of the copies, and no smaller factor works. Here we
treat reversible chains, a class that is common in computer simulation. For every
$n\ge2$ we give the exact best factor $C_n$. It is smaller, and a chain with two states reaches it.
For two terms it is $4/3$. It grows with $n$ and tends to $2$. We also describe all cases of
equality. The proof combines the spectral theorem with a maximum in one variable. The first step is
standard, and an expert would find the case of two terms routine.

## 1. The question

Suppose the weather is either good or bad, each equally likely at the start, and each day it stays as it was with probability $3/4$.
Write $+1$ for a good day and $-1$ for a bad day, and add the numbers of two consecutive days. Now
make a second, artificial record. For each day look at the true weather of the day before and draw
a fresh value with the same probabilities. The artificial values are never used to continue the
weather. How much more does the true sum vary than the artificial one? Here the two variances
are $3$ and $9/4$, as Section 3 shows, and their ratio is $4/3$. We shall see that no stationary reversible
chain gives a larger ratio for two days.

In general let $S_0,S_1,S_2,\dots$ be a stationary Markov chain on any state space, with stationary law $\pi$.
Write $(Pg)(s)$ for the mean of $g(S_t)$ given $S_{t-1}=s$. Let $f$ be a real function with
$\int f^2\,d\pi<\infty$ and put $X_t=f(S_t)$. The **tangent copies** $Y_1,\dots,Y_n$ are made as follows.
Given the whole path $S_0,S_1,\dots$, draw independent states $S'_1,\dots,S'_n$, where $S'_t$
follows the transition law from the state $S_{t-1}$, and put $Y_t=f(S'_t)$. Fix $n$ and compare
$$
\operatorname{Var}X=\operatorname{Var}\Big(\sum_{t=1}^nX_t\Big),\qquad
\operatorname{Var}Y=\operatorname{Var}\Big(\sum_{t=1}^nY_t\Big).
$$

Bou-Rabee and de la Peña [1] studied such copies for Markov chain simulations. They proved
$\operatorname{Var}X\le2\operatorname{Var}Y$ for every $n$ (Theorem 3.1 there), from a general inequality of V. H. de la
Peña, Yao, Alemayehu and V. K. de la Peña [2]. Our earlier study OAMD-2026-0011 [3] lowered the factor to
$1+\sqrt{1-1/n}$ for stationary processes with a fully known past, showed that this is best
possible, and left reversible chains open: "We do not treat reversible chains, where a smaller
factor may hold."

The chain is **reversible** if a film of it run backwards has the same statistics. Formally,
$$
\langle Pg,h\rangle=\langle g,Ph\rangle\quad\text{for all square-integrable }g,h,\qquad
\langle g,h\rangle=\int gh\,d\pi.
$$
For a finite chain with transition probabilities $P(s,t)$ this says $\pi(s)P(s,t)=\pi(t)P(t,s)$ for all states $s,t$.
What is the best factor for reversible chains?

## 2. The theorem

Define two polynomials
$$
V_n(x)=n+2\sum_{k=1}^{n-1}(n-k)x^k,\qquad D_n(x)=n(1-x^2)+x^2V_n(x),
$$
and the number
$$
C_n=\max_{0\le x\le1}\frac{V_n(x)}{D_n(x)}.
$$
The denominator is positive on $[0,1]$, since $V_n(x)\ge n$ there. We write $\bar f=f-\int f\,d\pi$.

**Theorem.** Let $n\ge2$.

- (a) For every stationary reversible chain and every square-integrable $f$ we have
  $\operatorname{Var}X\le C_n\operatorname{Var}Y$.
- (b) The maximum $C_n$ is taken at exactly one point $x_n$ of $[0,1]$, and $0<x_n<1$.
- (c) Equality holds in (a) exactly when $\bar f=g+h$ with $Pg=x_ng$ and $Ph=-h$ at $\pi$-almost every state (for a finite chain: at all states of positive mass), where $h=0$ if $n$ is
  odd. The stationary two-state chain that changes its state with probability $(1-x_n)/2$ in each step, with
  $f=\pm1$, is an example with $\operatorname{Var}Y>0$. So $C_n$ is the best factor, and it is reached.
- (d) $C_2=4/3$, with $x_2=1/2$. The numbers $C_n$ increase strictly with $n$, they satisfy
  $C_n<1+\sqrt{1-1/n}$, and $C_n=2-\frac4{3n}+O(n^{-2})$.

The factor $4/3$ is therefore sharp for two terms, and it is too small for every $n\ge3$. Some values, rounded:

| $n$ | $x_n$ | $C_n$ (reversible) | $1+\sqrt{1-1/n}$ (stationary) |
|---|---|---|---|
| $2$ | $0.5000$ | $1.3333$ | $1.7071$ |
| $3$ | $0.4970$ | $1.5173$ | $1.8165$ |
| $5$ | $0.4985$ | $1.7034$ | $1.8944$ |
| $10$ | $0.5018$ | $1.8573$ | $1.9487$ |
| $50$ | $0.5010$ | $1.9730$ | $1.9899$ |

The simple choice $x=1/2$, which means changing the state with probability $1/4$, is best for $n=2$ and
close to best in the other rows. It gives the lower bound
$$
C_n\ge\frac{V_n(1/2)}{D_n(1/2)}=\frac{2\,(3n-4+2^{2-n})}{3n-2+2^{1-n}}.
$$
For $n=3$ this is $44/29\approx1.51724$, while $C_3\approx1.51727$.

## 3. A worked example with two terms

Take the weather chain of Section 1. Here $\pi$ gives mass $1/2$ to each state and $f=\pm1$. The mean of $X_t$ given $S_{t-1}$ is
$\frac34X_{t-1}-\frac14X_{t-1}=\frac12X_{t-1}$, where $X_0=f(S_0)$. So $Pf=\frac12f$ and $E[X_1X_2]=\frac12$. Hence
$$
\operatorname{Var}(X_1+X_2)=1+1+2\cdot\tfrac12=3 .
$$
Each copy also has variance $1$. Given the path, $Y_1$ and $Y_2$ are independent with means $\frac12X_0$ and
$\frac12X_1$. So $E[Y_1Y_2]=\frac14E[X_0X_1]=\frac18$ and
$$
\operatorname{Var}(Y_1+Y_2)=1+1+2\cdot\tfrac18=\tfrac94 .
$$
The ratio is $4/3$, the largest possible value for stationary reversible chains and two terms. A stationary chain that is not
reversible can exceed it. An example in [3] has ratio $3/2$.

## 4. Two terms in a few lines

For $n=2$ and a stationary reversible chain no spectral theory is needed. Replace $f$ by $\bar f$, which changes neither variance, and
put $g=f-2Pf$. Then
$$
\tfrac43\operatorname{Var}Y-\operatorname{Var}X=\tfrac13\,E\big[(g(S_0)+g(S_1))^2\big]\ge0 .
$$
*Proof.* As in the example, $\operatorname{Var}X=2\langle f,f\rangle+2\langle f,Pf\rangle$ and
$\operatorname{Var}Y=2\langle f,f\rangle+2\langle Pf,P^2f\rangle$. By reversibility
$\langle P^if,P^jf\rangle=m_{i+j}$ depends on $i+j$ only. The left side is
$\frac23(m_0-3m_1+4m_3)$. By stationarity $E[g(S_0)^2]=E[g(S_1)^2]=\langle g,g\rangle$, so the right side is
$\frac23(\langle g,g\rangle+\langle g,Pg\rangle)$. Here $\langle g,g\rangle=m_0-4m_1+4m_2$ and
$\langle g,Pg\rangle=m_1-4m_2+4m_3$, and the two sides agree. $\square$

## 5. Proof of the theorem

**Step 1. One measure gives both variances.** Replace $f$ by $\bar f$. The operator $P$ is self-adjoint
by reversibility. Its norm is at most $1$, because $(Pf)^2\le P(f^2)$ by Jensen's inequality and $\int P(f^2)\,d\pi=\int f^2\,d\pi$ by
stationarity. Let $\mu$ be the spectral measure of $f$ for $P$. It is a positive measure on $[-1,1]$ with total mass $\langle f,f\rangle$ and
$$
\langle f,P^kf\rangle=\int x^k\,d\mu(x)\qquad(k=0,1,2,\dots).
$$
For a finite chain in which every state has positive mass this is elementary. Write $f$ as a sum of orthogonal eigenvectors of $P$. Then $\mu$ puts the mass
$\langle v,v\rangle$ of each part $v$ at its eigenvalue.

By stationarity $E[X_sX_t]=\int x^{|s-t|}\,d\mu$. Among the pairs $(s,t)$ with $1\le s,t\le n$ the difference
$0$ occurs $n$ times, and $|s-t|=k$ occurs $2(n-k)$ times for $1\le k\le n-1$. So
$$
\operatorname{Var}X=\int V_n\,d\mu .
$$
Given the path, the $Y_t$ are independent with means $(Pf)(S_{t-1})$. The variance of the conditional mean of
the sum is
$$
\sum_{s,t=1}^n\langle Pf,P^{|s-t|}Pf\rangle=\int x^2V_n(x)\,d\mu(x),
$$
and the mean of the conditional variance is
$n(\langle f,f\rangle-\langle Pf,Pf\rangle)=n\int(1-x^2)\,d\mu$. Adding the two,
$$
\operatorname{Var}Y=\int D_n\,d\mu .
$$

**Step 2. Signs.** Let $-1\le x\le1$ and let $\xi_1,\xi_2,\dots$ be the stationary chain with values $\pm1$ that changes its sign with
probability $(1-x)/2$. Then $E[\xi_s\xi_t]=x^{|s-t|}$, so $V_n(x)=E[(\xi_1+\dots+\xi_n)^2]\ge0$. Therefore
$D_n(x)\ge n(1-x^2)>0$ for $|x|<1$. At the ends $V_n(1)=D_n(1)=n^2$, and $V_n(-1)=D_n(-1)$ is $0$ for even $n$ and
$1$ for odd $n$. Moreover
$$
D_n-V_n=(1-x^2)(n-V_n),\qquad V_n(x)-n=2\sum_{m=1}^{n-1}(x+x^2+\dots+x^m).
$$
For $-1\le x\le0$ each inner sum equals $x(1-x^m)/(1-x)\le0$, so $V_n\le n$ and $V_n\le D_n$. For $0<x<1$ we have
$V_n>n$ and hence $V_n>D_n$. In particular $C_n>1$.

**Step 3. The bound.** On $[0,1]$ we have $V_n\le C_nD_n$ by the definition of $C_n$. On $[-1,0]$ we have
$V_n\le D_n\le C_nD_n$. Integration against $\mu$ and Step 1 give (a).

**Step 4. An inequality for the polynomial $V_n$.** *For $0<x<1$ we have $V_nV_n''\le2(V_n')^2$.*

Fix $x$. Let $w_0=n$ and $w_k=2(n-k)$ for $1\le k\le n-1$, and let $K$ be a random integer with
$P(K=k)=p_k=w_kx^k/V_n(x)$ for $0\le k\le n-1$. Put $p_k=0$ for $k\ge n$. The quotients $w_{k+1}/w_k$ decrease in $k$. Indeed the first two are
$2(n-1)/n$ and $(n-2)/(n-1)$, with $2(n-1)^2\ge n(n-2)$, and $(n-k-1)/(n-k)$ decreases in $k$. Hence for each $i\ge1$ the
quotient $p_{k+i}/p_k$ does not increase in $k$ for $0\le k\le n-1$.

Let $T_j=P(K\ge j)$. For $1\le j\le n-1$ the number $T_{i+j}/T_j$ is the average of the quotients
$p_{k+i}/p_k$ over the indices $k\ge j$ with weights $p_k$, and $T_i$ is their average over all indices
$k\ge0$. A sequence that does not increase has the smaller average over the later indices. So
$T_{i+j}\le T_iT_j$, and for $j\ge n$ both sides are $0$. For a value $K=m$ there are $m(m-1)/2$ pairs $i,j\ge1$ with
$i+j\le m$. Therefore
$$
\tfrac12E[K(K-1)]=\sum_{i,j\ge1}T_{i+j}\le\Big(\sum_{i\ge1}T_i\Big)^2=(E[K])^2 .
$$
Since $E[K]=xV_n'/V_n$ and $E[K(K-1)]=x^2V_n''/V_n$, this is the claim.

**Step 5. The maximum is taken once.** On $[0,1]$ put
$$
G(x)=\frac{D_n(x)}{V_n(x)}=x^2+(1-x^2)\,u(x),\qquad u=\frac n{V_n}.
$$
Then $u''=n\,(2(V_n')^2-V_nV_n'')/V_n^3\ge0$ on $(0,1)$ by Step 4. There also $u<1$ and $u'<0$. So
$$
G''=2(1-u)-4xu'+(1-x^2)u''>0\qquad(0<x<1).
$$
Hence $G$ is strictly convex on $[0,1]$ and has exactly one minimum point $x_n$. By Step 2,
$G(0)=G(1)=1$ and $G<1$ between, so $0<x_n<1$. Since $C_n=1/G(x_n)$, this proves (b).

**Step 6. Equality.** Equality in (a) means $\int(C_nD_n-V_n)\,d\mu=0$. The integrand is continuous and nonnegative on
$[-1,1]$, so equality holds exactly when $\mu$ is concentrated on its zeros. By (b) the only zero in $[0,1]$ is $x_n$. For $-1\le x<0$ we have
$C_nD_n-V_n\ge(C_n-1)D_n$, which is zero only where $D_n(x)=0$, that is, at $x=-1$ for even $n$. There $V_n$ is zero as well. So
the zeros are $x_n$, and in addition $-1$ if $n$ is even. That $\mu$ is concentrated on them means that $f=g+h$ with $Pg=x_ng$ and $Ph=-h$ at $\pi$-almost every state, where $h=0$ if $n$ is odd.

Conversely, let $f=g+h$ be of this form. Eigenfunctions of a self-adjoint operator for different eigenvalues are orthogonal, so $\mu$ has mass
$\langle g,g\rangle$ at $x_n$ and mass $\langle h,h\rangle$ at $-1$. The second part contributes nothing to either variance, because it occurs only for even $n$, where
$V_n(-1)=D_n(-1)=0$. So $\operatorname{Var}X=V_n(x_n)\langle g,g\rangle$ and $\operatorname{Var}Y=D_n(x_n)\langle g,g\rangle$, and
equality holds. Also $\operatorname{Var}Y>0$ exactly when $\langle g,g\rangle>0$.

For the two-state chain with change probability $q=(1-x_n)/2$ and $f=\pm1$ we get
$Pf=(1-q)f-qf=x_nf$, so equality holds, with $\operatorname{Var}Y=D_n(x_n)>0$. This proves (c).

**Step 7. The numbers $C_n$.** For $n=2$ we have $V_2=2+2x$ and $D_2=2+2x^3$, so
$$
\frac{V_2}{D_2}=\frac{1+x}{1+x^3}=\frac1{1-x+x^2},
$$
which is largest at $x=1/2$, with value $4/3$.

*The numbers increase.* For $0<x<1$ the quotient $V_n(x)/n=1+2\sum_{k=1}^{n-1}(1-\frac kn)x^k$ increases strictly with $n$. So
$G$ decreases strictly with $n$ at each such point, and its minimum, which is taken inside $(0,1)$, does the same.

*They are smaller than the stationary factor.* The two-state chain in (c) has $\operatorname{Var}Y>0$. Theorem 1 of [3]
gives $\operatorname{Var}X<(1+\sqrt{1-1/n})\operatorname{Var}Y$ for it, with strict inequality.

*The expansion.* Summing the geometric series, for $0<x<1$,
$$
\frac{V_n(x)}n=\frac{1+x}{1-x}\Big(1-\frac{2x(1-x^n)}{n(1-x^2)}\Big).
$$
Let $J=[\frac14,\frac34]$. Uniformly on $J$ we get
$$
G(x)=x^2+(1-x)^2+\frac{B(x)}n+O\Big(\frac1{n^2}\Big),\qquad B(x)=\frac{2x(1-x)}{1+x},\qquad B(\tfrac12)=\tfrac13 .
$$
At the ends of $J$ the function $G$ tends to $5/8$, and at $1/2$ it tends to $1/2$. Since $G$ is convex, $x_n$ lies in $J$ for large $n$. Put $y=x-\frac12$ and
let $L$ be the largest value of $|B'|$ on $J$. Since $2y^2-L|y|/n\ge-L^2/(8n^2)$, we have on $J$
$$
G(x)\ge\frac12+2y^2+\frac1{3n}-\frac{L|y|}n-O\Big(\frac1{n^2}\Big)\ge\frac12+\frac1{3n}-O\Big(\frac1{n^2}\Big),
$$
and $G(\frac12)=\frac12+\frac1{3n}+O(n^{-2})$. So the minimum of $G$ is $\frac12+\frac1{3n}+O(n^{-2})$, and
$C_n=2-\frac4{3n}+O(n^{-2})$. This proves (d). $\square$

## 6. Remarks

- **Distance to the factor two.** It is about $4/(3n)$ for reversible chains and about $1/(2n)$ for all
  stationary processes with a fully known past.
- **Sign of the eigenvalues.** If the spectral measure $\mu$ of $\bar f$ is carried by $[-1,0]$, then $\operatorname{Var}X\le\operatorname{Var}Y$
  by Step 2. For a finite chain in which every state has positive mass this means that $\bar f$ is a sum of eigenvectors of $P$ with eigenvalues in $[-1,0]$. If $\mu$ is
  carried by $[0,1]$, then $\operatorname{Var}X\ge\operatorname{Var}Y$.
- **Chains without negative eigenvalues.** The chain in (c) has the eigenvalues $1$ and $x_n>0$. So the best factor does not become smaller if one
  allows only reversible chains without negative eigenvalues.
- **Another example.** The stationary Gaussian process $S_{t+1}=x_nS_t+\varepsilon_t$ with independent
  centred normal $\varepsilon_t$ of the same positive variance is reversible, and $f(s)=s$ satisfies $Pf=x_nf$. It reaches $C_n$ as well.

## 7. What Lean checks

The Lean 4 proof covers **finite** chains. Both variances are written as finite sums over all paths and all
copies, with no hidden conditional expectation. For these it proves the following.

- The bound (a), for every $n\ge1$, every stationary reversible finite chain and every $f$. This includes Step 1 for finite chains.
- That $C_n$ is the largest ratio $\operatorname{Var}X/\operatorname{Var}Y$ over all stationary reversible finite
  chains with $\operatorname{Var}Y>0$ for which some power of the transition matrix has only positive entries. In particular it is reached.
- $C_2=4/3$, and the last statement for two terms with this value.
- Part (b): for $n\ge2$ the maximum is taken at exactly one point of $[0,1]$, which lies strictly inside.
- The cases of equality in (c), in this form. For odd $n\ge3$ equality holds exactly when $P\bar f=x_n\bar f$ at all states of
  positive mass. For even $n$ it holds exactly when $P^2\bar f+(1-x_n)P\bar f-x_n\bar f=0$ at these states.

Written only, and not checked by Lean: the theorem for infinite state spaces, including Step 1 there; the translation of the last equation into the decomposition
$\bar f=g+h$, and that $\operatorname{Var}Y>0$ exactly when $\langle g,g\rangle>0$; the worked example of Sections 1 and 3; the identity of Section 4; in (d), the location $x_2=1/2$, the monotonicity, the comparison with $1+\sqrt{1-1/n}$, which rests on [3], and the expansion;
the table and the lower bound at $x=1/2$; the equation for $x_3$ in Section 9; the remarks of Section 6; and all statements about other papers. The table, the identity and the
lower bound were also tested by exact or high-precision computation for small cases, see `tests/`.

## 8. Prior work and credit

The factor $2$ for sums of arbitrary dependent square-integrable variables is due to [2] (Theorem 3.3 there). Its use for Markov chains is
due to [1], Theorem 3.1. Remark 3.2 of [1] notes that for the stationary process $X_{t+1}=aX_t+\xi_t$ with $a=1/2$ the
ratio of the long-run variances is $2$. With normal $\xi_t$ this chain is reversible. So it was already known that $2$ is the best factor
for reversible chains when all $n$ are taken together. Section 5 of [1] also contains the case of one eigenvalue. For every $a$ with
$|a|<1$ it lists the covariances at lag $k\ge1$, which are $a^k$ for the process and $a^{k+2}$ for its copies, as multiples of the variance. It finds the
ratio $2(a-\frac12)^2+\frac12$ of the long-run variance of the copies to that of the process. Adding up these covariances over $n$ terms gives $V_n(a)$ and $D_n(a)$, and
the ratio is the limit of $D_n(a)/V_n(a)$ for large $n$. Proposition 5.1 there compares the covariance matrices of all finite lengths, again with the factor $2$.

The representation of Step 1 is standard for reversible chains. In [1] it is used in Proposition 6.1 to show that certain sums of
autocorrelations of the copies are nonnegative. The proof there uses the covariances of $Pf$ also at lag zero, where a copy has the additional variance
$\langle f,f\rangle-\langle Pf,Pf\rangle$ of Step 1. This does not affect the conclusion of that proposition.

Given Step 1, the question is a maximum in one variable, and an expert would find part (a), the example in (c) and the value $4/3$ routine. The inequality of
Step 4 follows from a standard type of argument for sequences with decreasing quotients.

What we have not found stated elsewhere is the exact factor for a fixed number of terms, the fact that the maximum is taken at one
eigenvalue only, and the description of equality. The project's own unpublished notes of 21 December 2026 already contained $C_n$, the
uniqueness and the expansion. A later internal review of [3], on 25 December 2026, found the case $n=2$ again. We found no earlier proof by others. Novelty is not established.

## 9. Limits

- The chain must be reversible, stationary, and observed through its full state. Without reversibility the best factor is $1+\sqrt{1-1/n}$ [3].
- The comparison is between sums with the same number of terms. It says nothing about the cost of making the copies.
- For $n\ge3$ we give $C_n$ as the maximum of an explicit function, not as a closed formula. For $n=3$ the point $x_3$ is the
  positive root of $3+3x-9x^2-14x^3-8x^4-2x^5$.
- The best factor for reversible chains with a prescribed bound on their eigenvalues is not treated here.

## 10. References

[1] N. Bou-Rabee and V. H. de la Peña. *Decoupling for Markov chains.*
[arXiv:2512.19351v1](https://arxiv.org/abs/2512.19351v1), 2025. Theorem 3.1, Remark 3.2, Section 5 with Proposition 5.1, and Proposition 6.1.

[2] V. H. de la Peña, H. Yao, D. Alemayehu and V. K. de la Peña. *Sharp decoupling inequalities
for the variances and second moments of sums of dependent random variables.* Electronic
Communications in Probability 31 (2026), 1–11,
[doi:10.1214/26-ECP798](https://doi.org/10.1214/26-ECP798). We used the preprint
[arXiv:2512.19063v2](https://arxiv.org/abs/2512.19063v2), Theorem 3.3.

[3] OAMD-2026-0011. *The sharp variance factor for tangent copies of a stationary process.* AI-generated, 2026, not peer
reviewed. Theorems 1 and 2, Section 3 and Section 11.
