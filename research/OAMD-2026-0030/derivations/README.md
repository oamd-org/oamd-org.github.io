# The accuracy factor of path-dependent quadratic Lyapunov functions is attained

*One extra matrix, the identity, carries a known worst case over to every path length*

**Summary.** A standard computer test for the stability of a switching system overestimates the
true growth rate by at most a known factor, which depends on the dimension $n$ and on a path length $M$.
Is this factor ever reached? For $M=0$ Gurvits and Samorodnitsky proved in 2005 that it is, for every $n$. For $M=1$ the
authors of the bound stated the question as open in 2014, and a thesis of 2017 repeats it for all $M$. We show that the factor is reached for every $n$ and every $M$. The
argument is short: put the identity matrix into the set of 2005, and the case $M=0$ gives all other cases. For real
$2\times2$ matrices and $M=1$ we also show that three matrices can reach the factor and that two cannot.

## 1. The question

**Switching systems.** Take a finite set $\mathcal A=\{A_1,\dots,A_m\}$ of real $n\times n$
matrices. Start from a vector $x_0$ and in each step multiply by one matrix of the set. An
opponent chooses which one. Such systems model controllers that change modes, networks that
lose packets, and many other processes with sudden changes. The basic question is whether $x_k$ tends to
zero whatever the opponent does.

The answer is given by one number, the **joint spectral radius**

$$\rho(\mathcal A)=\lim_{k\to\infty}\ \max_{i_1,\dots,i_k}\|A_{i_k}\cdots A_{i_1}\|^{1/k}.$$

It does not depend on the norm. The system is stable exactly when $\rho(\mathcal A)<1$. The number is hard to
compute, so in practice one looks for a certificate.

**Certificates.** For a symmetric matrix $P$ write $P(x)=x^{T}Px$. We write $P\succ0$ if $P$ is
positive definite, and $P\preceq Q$ if $P(x)\le Q(x)$ for all $x$. A *certificate with path length $M$ and rate $r>0$* consists of one matrix
$P_w\succ0$ for each word $w=i_1\cdots i_M$ in the letters $1,\dots,m$, such that

$$A_j^{T}P_{i_1i_2\cdots i_M}A_j\ \preceq\ r^2\,P_{i_2\cdots i_Mj}\qquad\text{for all } i_1,\dots,i_M,j. \qquad (1)$$

For $M=0$ there is a single $P$, a common quadratic Lyapunov function. For $M=1$ there is one $P_i$ for each
matrix, and (1) says $A_i^{T}P_jA_i\preceq r^2P_i$ for all $i,j$. A certificate with rate $r$
proves $\rho(\mathcal A)\le r$, and a computer can search for one by semidefinite programming. Let $\hat\rho_M(\mathcal A)$ be the infimum of the
rates that have a certificate with path length $M$.

*A warning about counting.* Our $M$ is the number of letters in the words $w$, as in the phrase "path length 1" in [1] for the case $M=1$.
Theorem 6.1 of [1] uses the number $l=M+1$ instead, so there $l=1$ is a common quadratic function.
The exponent below is $\frac1{2(M+1)}=\frac1{2l}$.

**What was known.** Ahmadi, Jungers, Parrilo and Roozbehani [1] study these certificates as part
of a general theory. Their inequalities (5.1) are the case $M=1$ with $r=1/\gamma$, and their inequalities (6.2) are (1) with $l=M+1$ for the matrices $A_j/r$. They prove
(Theorem 5.4 for $M=1$, Theorem 6.1 in general)

$$\rho(\mathcal A)\ \le\ \hat\rho_M(\mathcal A)\ \le\ n^{1/(2(M+1))}\,\rho(\mathcal A). \qquad (2)$$

After Theorem 5.4 they write (page 20 of the arXiv version 2):

> "Numerical evidence suggests that the performance of both the bound obtained by sum of squares
> polynomials and the bound obtained by the LMIs in (5.1) and (5.2) is much better than the
> provable bounds in (1.7) and in Theorem 5.4. The problem of improving these bounds or
> establishing their tightness is open."

Philippe's thesis [3] asks again in 2017. It extends (2) to systems whose switching is
restricted, writes $K$ for the path length, and says in Remark 2.46:

> "To our knowledge, in general, there exist no methods/construction to produce switching
> systems that attain the accuracy bound $n^{1/(2(K+1))}$ for the K-path-dependent methods, for
> all K."

For $M=0$ the answer was known. Gurvits and Samorodnitsky [7, Proposition 1.7] proved in 2005 that for
every $n$ there are real matrices with $\hat\rho_0=\sqrt n\,\rho$. We found no earlier answer for $M\ge1$, and we
give one here. The other bound in the first quotation, (1.7) for sums of squares, is not settled here.

## 2. The results

**Theorem 1 (adding the identity).** Suppose that the identity matrix $I$ belongs to $\mathcal A$. If
$\mathcal A$ has a certificate with path length $M$ and rate $r$, then it has a common quadratic
certificate (path length $0$) with rate $r^{M+1}$.

**Theorem 2 (the factor is attained).** For every $n\ge1$ there is a finite set $\mathcal A$ of
real $n\times n$ matrices such that $\rho(\mathcal A)=1$ and

$$\hat\rho_M(\mathcal A)=n^{1/(2(M+1))}\qquad\text{for every } M\ge0 .$$

If there is a Hadamard matrix of order $n$, that is, an $n\times n$ matrix with entries $\pm1$ and orthogonal
rows, then $n+1$ matrices are enough.

So the factor in (2) is the best one that depends only on $n$ and $M$. The case $M=0$ is the result of [7],
and our set is the set used there together with $I$.

**Theorem 3 (dimension two, path length one).** Let $n=2$ and $M=1$, so that the factor in (2) is $2^{1/4}=1.1892\ldots$

(a) The three matrices

$$I=\begin{pmatrix}1&0\\0&1\end{pmatrix},\qquad X=\begin{pmatrix}1&0\\1&0\end{pmatrix},\qquad
Y=\begin{pmatrix}0&1\\0&-1\end{pmatrix}$$

have $\rho=1$ and $\hat\rho_1=2^{1/4}$.

(b) Let $c$ be the supremum of $\hat\rho_1(\mathcal A)/\rho(\mathcal A)$ over all pairs
$\mathcal A$ of real $2\times2$ matrices with $\rho(\mathcal A)>0$. Then

$$1.1384<\sqrt{1.296}\ \le\ c\ <\ 2^{1/4}.$$

So three is the least number of real $2\times2$ matrices that attains the factor for $M=1$. The restriction to
$M=1$ matters. For $M=0$ two matrices suffice: the pair $X,Y$ has $\hat\rho_0=\sqrt2$, as [1] notes in Example 5.2. For
$M\ge2$ we do not know whether two $2\times2$ matrices can attain the factor.

Part (b) is about the certificates (1). There is another way to reach the bound $2^{1/4}\rho$, namely a common quadratic
certificate for all products of two matrices. For that method two matrices are enough to attain the factor: by the same Example 5.2 the pair $X,Y$ does it (see also
[3, Remark 2.34]).

## 3. A worked example

The pair $X,Y$ is Example 5.2 of [1]. There path length one gives the exact answer, $\hat\rho_1=1$.
Adding the identity changes nothing about the growth of products, because multiplying by $I$ does nothing. But it changes what the certificates can prove.

*Why $\rho=1$.* In each of the three matrices the absolute values in a row add up to at most one. So each of them maps the square
$|x_1|\le1,\ |x_2|\le1$ into itself, and no product can grow. Powers of $I$ do not shrink.

*Why no rate below $2^{1/4}$ works.* Let $P_I,P_X,P_Y$ be a certificate with rate $r$, and let $e_1,e_2$ be the unit
vectors. The inequality for the letter $X$ after $I$ is $X^{T}P_IX\preceq r^2P_X$. As $Xe_1=(1,1)$, it gives
$P_I(1,1)\le r^2P_X(e_1)$. The inequality for the letter $I$ after $X$ is $P_X\preceq r^2P_I$. Together

$$P_I(1,1)\le r^4P_I(e_1),\qquad\text{and in the same way}\qquad P_I(1,-1)\le r^4P_I(e_2).$$

The parallelogram law says $P_I(1,1)+P_I(1,-1)=2\bigl(P_I(e_1)+P_I(e_2)\bigr)$. Adding the two inequalities
gives $2\le r^4$.

*Why $r=2^{1/4}$ works.* Take $P_I=(1+\frac1{\sqrt2})I$, $P_X=I+\sqrt2\,e_1e_1^{T}$ and
$P_Y=I+\sqrt2\,e_2e_2^{T}$. For instance, $X^{T}P_XX=P_X(1,1)\,e_1e_1^{T}=(2+\sqrt2)\,e_1e_1^{T}$, and this is at most
$\sqrt2\,P_X=\sqrt2\,I+2e_1e_1^{T}$. The other eight inequalities are checked in the same way.

*What this means.* Divide the three matrices by $1.1$. The new system is stable, since its joint
spectral radius is $1/1.1<1$. But its best rate with path length one is $2^{1/4}/1.1>1.08$, so this test cannot prove the
stability.

## 4. Proof of Theorem 1

Let $o$ be the letter of the identity, so $A_o=I$. Put $Q=P_{oo\cdots o}$, the matrix of the word with $M$ letters
$o$. Let $j$ be any letter. Consider the sequence

$$\underbrace{o,\dots,o}_{M},\ j,\ \underbrace{o,\dots,o}_{M}$$

and slide a window of length $M$ along it. The window shows $o\cdots o$ at the start and at the end, and it moves $M+1$ times.
Each move is one of the inequalities (1), and the letter that enters the window is the letter of the matrix. In the first move the letter is $j$. In the other $M$ moves
it is $o$, and there the matrix is $I$. So for every $x$

$$Q(A_jx)\ \le\ r^2P_{o\cdots oj}(x)\ \le\ r^4P_{o\cdots ojo}(x)\ \le\ \cdots\ \le\ r^{2(M+1)}Q(x).$$

This is $A_j^{T}QA_j\preceq (r^{M+1})^2Q$. The letter $j$ was arbitrary, so $Q$ is a common quadratic
certificate with rate $r^{M+1}$. $\square$

**Remark.** The paper [1] also uses the inequalities of the dual graph,

$$A_j^{T}P_{i_2\cdots i_Mj}A_j\ \preceq\ r^2\,P_{i_1i_2\cdots i_M}, \qquad (3)$$

which are (5.2) there when $M=1$. These are the path-dependent functions in the strict sense of [1] and [3]: the word lists the last $M$ letters. In (1) it lists the next $M$ letters in reverse order: the last letter of the word is used first. The same window gives the same conclusion. Now the moves with the identity give
$Q(A_jx)\le r^{2M}P_{o\cdots oj}(A_jx)$, and the move with letter $j$ gives $P_{o\cdots oj}(A_jx)\le r^2Q(x)$. The proof does not
use that the functions are quadratic. Passing to the inverse matrices $P_w^{-1}$ turns (3) for $\mathcal A$ into (1) for the transposed matrices (Theorem 5.1 of [1], which refers to an earlier proof by others for some families of graphs), and transposing does not change $\rho$. So (2) holds for (3) as well, as [1] states in Remark 6.1. The same is true of Theorem 3(b), and the sets of Theorem 2 attain the factor for both kinds of certificate. The rate itself has a certificate of the kind (3) too: Step 3 of Section 5 also works for the transposed matrices, because $|Hx|^2\le n|x|^2$ for all $x$ implies $|H^{T}x|^2\le n|x|^2$ for all $x$.

## 5. Proof of Theorem 2

For $M=0$ the matrices $he_k^{T}$ and the trace argument in Step 2 are those of [7]. We give all details so that the
text can be read alone.

**The set.** Let $e_1,\dots,e_n$ be the unit vectors, and let $\mathcal A$ consist of $I$ and all matrices $he_k^{T}$ with $h\in\{1,-1\}^n$
and $1\le k\le n$. The matrix $he_k^{T}$ has $h$ in column $k$ and zeros elsewhere, and it maps $e_k$ to $h$.

**Step 1: $\rho(\mathcal A)=1$.** In each matrix of $\mathcal A$ the absolute values in every row add up to exactly one. So all
these matrices, and all their products, map the cube $\{x:|x_i|\le1\}$ into itself. In the operator norm for the
norm $|x|_\infty=\max|x_i|$ every product has norm at most one, and the powers of $I$ have norm one. Hence
the maximum in the definition of $\rho$ is one for every $k$.

**Step 2: no smaller rate.** Let a certificate with path length $M$ and rate $r$ be given, and put
$R=r^{2(M+1)}$. By Theorem 1 there is $Q\succ0$ with $Q(Ax)\le R\,Q(x)$ for all $A\in\mathcal A$ and all $x$. With $A=he_k^{T}$
and $x=e_k$ this says

$$Q(h)\le R\,Q(e_k)\qquad\text{for all } h \text{ and } k.$$

Add these $n2^n$ inequalities. On the left we use $\sum_h hh^{T}=2^nI$, which gives $\sum_hQ(h)=2^n\operatorname{tr}Q$.
On the right, $\sum_kQ(e_k)=\operatorname{tr}Q$. So $n2^n\operatorname{tr}Q\le R\,2^n\operatorname{tr}Q$. As
$\operatorname{tr}Q>0$, we get $R\ge n$, that is, $r\ge n^{1/(2(M+1))}$.

**Step 3: this rate works.** Let $r=n^{1/(2(M+1))}$. For a word $w=i_1\cdots i_M$ let $G_k(w)$ be the product of
the matrices of its last $k$ letters, $G_k(w)=A_{i_{M-k+1}}\cdots A_{i_M}$, with $G_0(w)=I$. Put

$$P_w=\sum_{k=0}^{M}r^{-2k}\,G_k(w)^{T}G_k(w).$$

This is the construction of [1], started from the Euclidean norm. The term $k=0$ is $I$, so $P_w\succ0$. Take a word
$i_1\cdots i_Mj$ of length $M+1$ and let $H_k$ be the product of the matrices of its last $k$ letters. Then $G_k(i_2\cdots i_Mj)=H_k$ and
$G_k(i_1\cdots i_M)A_j=H_{k+1}$ for $0\le k\le M$. So the sums cancel except for two terms:

$$r^2P_{i_2\cdots i_Mj}-A_j^{T}P_{i_1\cdots i_M}A_j
=r^2\Bigl(I-r^{-2(M+1)}H_{M+1}^{T}H_{M+1}\Bigr)=r^2\Bigl(I-\tfrac1n H_{M+1}^{T}H_{M+1}\Bigr).$$

By Step 1 the product $H=H_{M+1}$ satisfies $|Hx|_\infty\le|x|_\infty$. With the Euclidean norm $|x|$ we get
$|Hx|^2\le n|Hx|_\infty^2\le n|x|_\infty^2\le n|x|^2$. So the difference is positive semidefinite, which is (1).

**Hadamard matrices.** Let $h_1,\dots,h_n$ be the rows of a Hadamard matrix, written as columns, and let $\mathcal A$ consist of $I$ and
$h_1e_1^{T},\dots,h_ne_n^{T}$. Steps 1 and 3 do not change. In Step 2 use the $n$ inequalities $Q(h_k)\le R\,Q(e_k)$ and
$\sum_kh_kh_k^{T}=nI$. They give $n\operatorname{tr}Q\le R\operatorname{tr}Q$. $\square$

**Fewer matrices.** For every $n$, the identity and at most $n(n+1)/2$ of the matrices $he_k^{T}$ are
enough. This is the argument of [7, Proposition 1.7]. The matrices $hh^{T}-n\,e_ke_k^{T}$ are symmetric with trace zero, so they lie
in a space of dimension $n(n+1)/2-1$, and their average is zero. By Carathéodory's theorem at most
$n(n+1)/2$ of them have a convex combination equal to zero. If we add the inequalities $Q(h)\le R\,Q(e_k)$ with the weights of this
combination, we get $R\ge n$ as before.

For $n=2$ and the rows $(1,1)$, $(1,-1)$ this is the set $I,X,Y$, which proves Theorem 3(a).

## 6. Proof of Theorem 3(b)

### The lower bound

Consider the pair

$$J=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad B=\begin{pmatrix}0&1\\0&1\end{pmatrix}.$$

Both map the square into itself, and $J^4=I$. So $\rho=1$. Let $P$ and $S$ be the matrices for $J$ and $B$ in a certificate with path
length one, and suppose that $\lambda=r^2\le\mu=1.296$. For all real $s,t$ the inequalities give

$$P(1,1)\le\lambda S(-s,1),\qquad S(-s,1)\le\lambda P(1,s),\qquad P(-t,1)\le\lambda P(1,t).$$

Since $P$ is positive, we may replace $\lambda$ by $\mu$. So for every weight $\omega\ge0$

$$0\ \le\ \mu^2P(1,s)-P(1,1)+\omega\bigl(\mu P(1,t)-P(-t,1)\bigr).$$

Write $P=\begin{pmatrix}a&b\\b&d\end{pmatrix}$. For $s=\frac{27}{250}$, $t=\frac{1219}{500}$ and $\omega=\frac{117}{800}$ the right side is
$N_{11}a+2N_{12}b+N_{22}d$ with

$$N_{11}=-\frac{26237}{200000000},\qquad N_{12}=\frac{13637}{250000000},\qquad N_{22}=-\frac{3922951}{62500000000}.$$

Here $N_{11}<0$ and $N_{11}N_{22}>N_{12}^2$, so $N$ is negative definite. Then $N_{11}a+2N_{12}b+N_{22}d<0$ for every $P\succ0$, a
contradiction. So $r^2>1.296$ for every certificate, and $c\ge\hat\rho_1\ge\sqrt{1.296}>1.1384$.

An exact rational certificate shows that $r^2=1.2961$ is possible for this pair. So its value $\hat\rho_1$ lies between
$1.1384$ and $1.1385$. A separate AI session, which checked our claims without seeing our proofs, also found a closed form: $\hat\rho_1$ is the positive root
$1.138456\ldots$ of $2g^3=(\sqrt2-1)g^2+(\sqrt2+1)$. We confirmed this numerically and do not use it.

### The upper bound

By (2), $c\le2^{1/4}$. We assume $c=2^{1/4}$ and derive a contradiction. Write $\mathcal A^2$ for the set of
the four products $A_iA_j$.

**Step 1: reduction to one pair.** The value $\hat\rho_1/\rho$ does not change if the pair is multiplied by a nonzero number or if the basis of the plane is
changed. So there are pairs $\mathcal A^{(k)}$ with $\rho=1$ and $\hat\rho_1(\mathcal A^{(k)})\to2^{1/4}$. By (2) with $M=0$ each has a common
quadratic certificate with rate $\frac32$. We choose the basis so that the quadratic form is the Euclidean one. Then all matrices have
Euclidean norm at most $\frac32$, and a subsequence converges to a pair $\mathcal A=\{A_1,A_2\}$.

The joint spectral radius is continuous (see [5]), so $\rho(\mathcal A)=1$. If $r>\hat\rho_1(\mathcal A)$, then there is a certificate for
$\mathcal A$ in which all inequalities with rate $r$ are strict. It is then also a certificate for all nearby pairs. Hence $\hat\rho_1(\mathcal A)\ge2^{1/4}$.

Next, $\hat\rho_1(\mathcal A)^2\le\hat\rho_0(\mathcal A^2)$. This is the argument of [1]. If $Q$ is a common quadratic certificate for $\mathcal A^2$ with
rate $s$, then the matrices $P_i=Q+s^{-1}A_i^{T}QA_i$ satisfy $A_i^{T}P_jA_i\preceq A_i^{T}QA_i+sQ=sP_i$. So

$$\hat\rho_0(\mathcal A^2)\ \ge\ \sqrt2. \qquad (4)$$

The matrices $A_1,A_2$ have no common real eigenvector. Otherwise they are upper triangular in a suitable basis, and by stretching one
basis vector we can make the entries above the diagonal as small as we like. The diagonal entries are eigenvalues, so they are at most $\rho=1$ in absolute value. This
gives $\hat\rho_1\le\hat\rho_0\le1$, a contradiction. A pair without a common real eigenvector has an *extremal norm* (see [5]), that is, a norm with
$\|A_ix\|\le\|x\|$ for $i=1,2$ and all $x$. Let $K$ be its unit ball. All products of the matrices map $K$ into itself.

**Step 2: $K$ is a parallelogram.** We show that otherwise there are an ellipse $E$ centred at the origin and a number $t<\sqrt2$ with $E\subseteq K\subseteq tE$. Let $|\cdot|_E$ be the
norm with unit ball $E$. Then $\|x\|\le|x|_E\le t\|x\|$, so $|Bx|_E\le t\|Bx\|\le t\|x\|\le t|x|_E$ for all $B\in\mathcal A^2$, against (4).

Choose coordinates in which the ellipse of least area that contains $K$ is the unit disc $D$. By John's theorem there are unit vectors $u_i\in K$ and numbers
$c_i>0$ with $\sum c_iu_iu_i^{T}=I$. An open arc of the unit circle of length more than $\pi/2$ always contains one of the points $\pm u_i$. Otherwise let
$w$ be the centre of the arc. Then $\langle u_i,w\rangle^2<\frac12$ for all $i$. The trace gives $\sum c_i=2$, so $\sum c_i\langle u_i,w\rangle^2<1$, but this sum is $|w|^2=1$. So
neighbouring points $\pm u_i$ are at most $\pi/2$ apart.

*If all gaps are smaller than $\pi/2$*, then the polygon with corners $\pm u_i$ contains a disc of radius larger than $1/\sqrt2$, and we are done
with a circle $E$.

*If some gap is $\pi/2$*, we rotate so that $\pm e_1,\pm e_2\in K$. Let $T$ be the square with these corners. It is a parallelogram, so
$K\ne T$. Hence $K$ contains a point beyond one of the sides of $T$. We say that a quadrant is *full* if $K$ has a point beyond the side of $T$ in this quadrant. Opposite quadrants
behave alike. In a full quadrant the midpoint of the side is an interior point of $K$. All other points of the side and all points beyond it are farther than
$1/\sqrt2$ from the origin. So the boundary points of $K$ in a full quadrant have distance larger than $1/\sqrt2$ from the origin, and by compactness their squared distance is at
least some $m'>\frac12$.

If all quadrants are full, $K$ again contains a disc of radius larger than $1/\sqrt2$. Otherwise, after a reflection, the first and third quadrants are full and the
other two are not. Let $w=(-1,1)/\sqrt2$ and $w'=(1,1)/\sqrt2$, and for $\varepsilon>0$ let

$$q_\varepsilon(x)=\langle x,w'\rangle^2+(1+\varepsilon)\langle x,w\rangle^2=|x|^2+\varepsilon\langle x,w\rangle^2 .$$

In the second quadrant the boundary of $K$ is the side of $T$, where $\langle x,w\rangle=1/\sqrt2$. So
$q_\varepsilon\ge\min\bigl(\tfrac{1+\varepsilon}2,m'\bigr)$ on the whole boundary of $K$. For small $\varepsilon$ the minimum is $\frac{1+\varepsilon}2$. On the other hand, let $\sigma$ be the maximum of
$\langle x,w\rangle^2$ on $K$. As $K\subseteq D$ and $\pm w\notin K$, we have $\sigma<1$, and $q_\varepsilon\le1+\varepsilon\sigma$ on $K$. So the
ellipse $E=\{q_\varepsilon\le\frac{1+\varepsilon}2\}$ satisfies $E\subseteq K\subseteq tE$ with $t^2=2\,\frac{1+\varepsilon\sigma}{1+\varepsilon}<2$.

**Step 3: two special products.** We now choose the basis so that $K$ is the square $|x_1|\le1$, $|x_2|\le1$. Then in $A_1,A_2$ and in all products the
absolute values in each row add up to at most one. We claim that $\mathcal A^2$ contains matrices

$$ue_1^{T}\quad\text{and}\quad u'e_2^{T}\qquad\text{with } u,u'\in\{1,-1\}^2,\ \ u'\ne\pm u.$$

For $B\in\mathcal A^2$ and a vector $x$ of Euclidean length one we have $|Bx|^2\le2|Bx|_\infty^2\le2|x|_\infty^2\le2$. Equality forces
$x=\pm e_i$ for some $i$, and $u=Be_i\in\{1,-1\}^2$. Then the other column of $B$ is zero, so $B=ue_i^{T}$. For a symmetric matrix $S$
let

$$f_\varepsilon=\max_{B,\,|x|=1}\frac{(Bx)^{T}(I+\varepsilon S)(Bx)}{x^{T}(I+\varepsilon S)x}.$$

At $\varepsilon=0$ the maximum is at most two. The derivative of the quotient at $\varepsilon=0$ in a case of equality is
$u^{T}Su-2e_i^{T}Se_i$. If this is negative in every case of equality, then by compactness $f_\varepsilon<2$ for small
$\varepsilon>0$, against (4). Suppose the claim is false. Then we are in one of two cases.

- In all cases of equality $i$ has the same value. Take $S=e_ie_i^{T}$. The derivative is $1-2=-1$.
- In all cases of equality $u$ is, up to sign, the same vector $(1,\tau)$. Take $S=-\tau(e_1e_2^{T}+e_2e_1^{T})$. The derivative is
  $-2-0=-2$.

Both contradict (4). If there is no case of equality at all, (4) fails already for $\varepsilon=0$.

**Step 4: the shape of the pair.** The two special products have rank one, so at least one of $A_1,A_2$ is singular.

*Suppose both are singular.* If one is zero, then $\mathcal A^2$ has at most one nonzero element, against Step 3. So both have rank one, $A_i=x_iy_i^{T}$. From $\rho=1$ we get
$|y_1^{T}x_1|\le1$, $|y_2^{T}x_2|\le1$ and $|y_1^{T}x_2|\,|y_2^{T}x_1|\le1$. Replacing $x_1,y_1$ by $\kappa x_1,y_1/\kappa$ with a suitable $\kappa>0$, we may assume
$|y_j^{T}x_i|\le1$ for all $i,j$. Then $P_i=y_iy_i^{T}+\delta I$ satisfies
$A_i^{T}P_jA_i=P_j(x_i)\,y_iy_i^{T}\preceq(1+\delta|x_i|^2)P_i$. For $\delta\to0$ this gives $\hat\rho_1\le1$, a contradiction.

*So one matrix is $B=xy^{T}$ and the other, $C$, is invertible.* Since $C^2$ is invertible, the special products are among $B^2$, $BC$ and $CB$. The images of $B^2$ and $BC$ lie in the line of $x$, so these two
cannot be $ue_1^{T}$ and $u'e_2^{T}$, whose images differ. The products $B^2$ and $CB$ vanish on the line orthogonal to $y$, so they cannot be the special
pair either. Hence the special products are $BC$ and $CB$.

Exchanging the two coordinates if necessary, we have $BC=ue_1^{T}$ and $CB=u'e_2^{T}$. So $x$ is a multiple of $u$, $y$ is a
multiple of $e_2$, and $B=\kappa ue_2^{T}$ for some $\kappa$ with $0<|\kappa|\le1$. From $BC=\kappa u(e_2^{T}C)$ the second row of $C$ is
$\kappa^{-1}e_1^{T}$. Its absolute row sum is at most one, so $\kappa=\pm1$. Then $CB=\kappa Cue_2^{T}$ gives $Cu=\pm u'$.

The certificates do not change if $B$ or $C$ is replaced by its negative. They also allow the change of basis that flips the sign of one
coordinate. So we may assume $u=(1,1)$, $B=ue_2^{T}$, and that the second row of $C$ is $(1,0)$. Let $(\alpha,\beta)$ be the first row of $C$. The first
entry of $Cu=\pm u'$ is $\alpha+\beta=\pm1$, and $|\alpha|+|\beta|\le1$. So $\alpha,\beta$ do not have opposite signs. If $\alpha+\beta=1$, then $Cu=(1,1)=u$, against
$u'\ne\pm u$. So for some $p\in[0,1]$

$$B=\begin{pmatrix}0&1\\0&1\end{pmatrix},\qquad C=C_p=\begin{pmatrix}-p&-(1-p)\\1&0\end{pmatrix},$$

and $p<1$ because $C$ is invertible. For $p=0$ this is the pair $B,J$ of the lower bound.

**Step 5: a certificate for these pairs.** Let $q=1-p\in(0,1]$ and

$$P_C=\begin{pmatrix}\frac34&0\\0&\frac{7q}{12}\end{pmatrix},\qquad P_B=e_2e_2^{T}+\delta I .$$

We show that for every $\lambda>\frac43$ and all small $\delta>0$ these matrices are a certificate with $r^2=\lambda$. There are four inequalities.

- $B^{T}P_BB=P_B(1,1)\,e_2e_2^{T}=(1+2\delta)\,e_2e_2^{T}\preceq\lambda P_B$ for small $\delta$.
- $B^{T}P_CB=P_C(1,1)\,e_2e_2^{T}$ and $P_C(1,1)=\frac34+\frac{7q}{12}\le\frac43$. So this is $\preceq\lambda P_B$.
- $C^{T}P_BC=e_1e_1^{T}+\delta C^{T}C$, because $C^{T}e_2=e_1$. Now $\frac43P_C=e_1e_1^{T}+\frac{7q}9e_2e_2^{T}$, and $(\lambda-\frac43)P_C$ is positive
  definite, so it exceeds $\delta C^{T}C$ for small $\delta$.
- For $C^{T}P_CC\preceq\frac43P_C$ we compute

$$\frac43P_C-C^{T}P_CC=\begin{pmatrix}1-\frac34p^2-\frac{7q}{12}&-\frac34pq\\-\frac34pq&\frac{7q}9-\frac34q^2\end{pmatrix}.$$

The lower right entry is $q(\frac79-\frac34q)>0$. With $p=1-q$ the determinant is

$$q\Bigl(\frac7{36}-\frac q{27}-\frac{7q^2}{48}\Bigr).$$

The bracket decreases in $q$ and equals $\frac5{432}$ at $q=1$. So the determinant is positive, and the matrix is positive definite.

Hence $\hat\rho_1(\{B,C_p\})\le\sqrt{4/3}$ for every $p$, and $(4/3)^2=\frac{16}9<2$. This contradicts $\hat\rho_1(\mathcal A)\ge2^{1/4}$, so $c<2^{1/4}$. $\square$

The argument uses compactness in Step 1. It gives no explicit number below $2^{1/4}$.

## 7. What Lean checks

The Lean 4 proof covers the following statements. The line numbers are in the theorem table of this study.

- Theorem 1 (`transfer`).
- Theorem 2 in full, for every $n\ge1$ and all $M\ge0$, including the attained rate and $\rho=1$ (`tight`), and with the inequalities in the
  form (5.1) of [1] for $M=1$ (`tight_one`).
- The version with a Hadamard matrix (`tight_hadamard`) and Theorem 3(a) for every $M$ (`tight_two`).
- For the dual inequalities (3): the same sets have no smaller rate (`tight_dual`).
- For the pair $X,Y$ alone: path length one certifies every rate above one (`pair_exact`).
- The lower bound in Theorem 3(b): $\rho=1$ for the pair $J,B$ (`pair_jsr`), and $r^2\ge1.296$ for each of its certificates with path length one (`pair_lower`).

The following is written only:

- **the upper bound $c<2^{1/4}$ in Theorem 3(b)**, and with it the statement that two real $2\times2$ matrices are not enough for $M=1$,
- the inequality (2), which is a theorem of [1] and which we use only to say that the factor is best possible and in Step 1 of Section 6,
- the independence of $\rho$ from the norm, and the link between $\rho$ and stability,
- the remarks in Section 4 that Theorem 1 holds for functions that are not quadratic, and that (2), Theorem 3(b) and the attained rate carry over to (3),
- the statement on fewer matrices at the end of Section 5,
- the two remarks in Section 2 on the pair $X,Y$ without the identity: that $\hat\rho_0=\sqrt2$, and that the pair attains the factor for a common quadratic certificate of all products of two matrices.

A small program checks the certificate for $r^2=1.2961$ in exact arithmetic, and the certificate of Step 5 at 1001 rational values of $p$.

## 8. Prior work and credit

The inequality (2) and the question are from Ahmadi, Jungers, Parrilo and Roozbehani [1]. The certificates are older. According to [1], the inequalities (1) for every path length
appear in a paper of Lee and Khargonekar of 2009, the path-dependent functions of the kind (3) in a paper of Lee and Dullerud of 2006, and (1) for path length one also in a paper of Daafouz and Bernussou of 2001. We know these three papers only through [1]. The matrices $P_w$ in Step 3 of Section 5 and the inequality
$\hat\rho_1(\mathcal A)^2\le\hat\rho_0(\mathcal A^2)$ are from [1]. Philippe, Essick, Dullerud and Jungers [2] extend (2) to restricted switching (Corollary 3.6),
and Philippe [3] repeats the question. Since free switching is a special case, the factor in [2] cannot be lowered for all such systems at once either.

**Path length zero was known.** Gurvits and Samorodnitsky [7] proved in 2005 that real matrices attain the factor
$\sqrt n$ for every $n$ (Proposition 1.7). Their proof uses the matrices $he_k^{T}$ with sign vectors $h$. They also
treat the sets built from Hadamard matrices (Lemma 2.6 for complex matrices, Proposition 1.7 for real ones), and they show that $n$ real
$n\times n$ matrices can attain $\sqrt n$ only if a real Hadamard matrix of order $n$ exists (Theorem 3.1). Their appendix studies extremal sets further (Lemma 1.6 in part C, and part D), and Step 3 of our Section 6 is related to it. So Theorem 2 with $M=0$ is
theirs. The source [1] calls the factor $\sqrt n$ tight with a reference to Ando and Shih [4], whose full text we did
not see. The thesis [3, Example 2.23] says that the real case with $n\ge3$ had not been proved to the author's
knowledge, but [7] had done so.

**Step 2 of Section 6 is classical.** It says that a convex body in the plane that is symmetric about the origin and is not a parallelogram lies between an ellipse and a multiple of it by a factor below $\sqrt2$. Grundbacher and Kobos [8, p. 3] trace this to John (1936) and Behrend (1937), whose papers we did not open. We give a proof so that the text can be read alone.

**What we add** is Theorem 1, Theorem 2 for $M\ge1$, and Theorem 3.

Ahmadi and Jungers [6] show that no fixed number of quadratic pieces suffices for all stable pairs of matrices in a fixed dimension. That
result gives no approximation factor.

The number of matrices can also bound the ratio. For $m$ matrices and $M=0$ the ratio is at most $\sqrt m$. This is stated in [7], which credits an earlier paper by Gurvits from 2002 that we did not see.

Theorem 1 is a short observation: a closed walk in a graph, on which all matrices but one are the identity. An expert
may call it easy, and Theorem 2 for $M\ge1$ is then a known example plus this observation. The value of the result is that it
answers a question that was stated in print more than once. We found no earlier answer for $M\ge1$. Novelty is not established.

## 9. Limits

- The bound (1.7) of [1] for sum of squares polynomials is not settled here.
- The factor in (2) is best possible among factors that depend only on $n$ and $M$. Better factors may hold for sets
  with few matrices, and Theorem 3(b) shows that this happens for pairs when $n=2$ and $M=1$.
- In general we do not know the least number of matrices that attains the factor. For $n=2$ it is two when $M=0$ and
  three when $M=1$.
- Theorem 3(b) is about pairs of $2\times2$ matrices with $M=1$ only. Its upper bound fails for $M=0$, and we have no such result
  for $M\ge2$. We do not study pairs of larger matrices.
- We do not know the exact value of $c$ in Theorem 3(b). A numerical search with 244 random starts found no ratio above
  $1.13846$, which is the ratio for the pair $J,B$ rounded up. This is evidence, not proof.
- The proof of $c<2^{1/4}$ is not checked by Lean.
- The examples contain the identity. This is allowed in [1]. The quotient $\hat\rho_M/\rho$ does not change when all matrices are divided by the same number, so there are
  stable systems with the same quotient.

## 10. References

[1] A. A. Ahmadi, R. M. Jungers, P. A. Parrilo and M. Roozbehani. *Joint spectral radius and path-complete graph Lyapunov functions.* SIAM
Journal on Control and Optimization 52(1) (2014), 687–717, [doi:10.1137/110855272](https://doi.org/10.1137/110855272). We cite
[arXiv:1111.3427v2](https://arxiv.org/abs/1111.3427v2).

[2] M. Philippe, R. Essick, G. E. Dullerud and R. M. Jungers. *Stability of discrete-time switching systems with constrained switching sequences.* Automatica
72 (2016), 242–250. [arXiv:1503.06984](https://arxiv.org/abs/1503.06984).

[3] M. Philippe. *Path-complete methods and analysis of constrained switching systems.* PhD thesis, Université catholique de Louvain, 2017.
[hdl:2078.5/81434](https://hdl.handle.net/2078.5/81434).

[4] T. Ando and M.-H. Shih. *Simultaneous contractibility.* SIAM Journal on Matrix Analysis and Applications 19(2) (1998), 487–498,
[doi:10.1137/S0895479897318812](https://doi.org/10.1137/S0895479897318812). Known to us through [1] and [3].

[5] J. Epperlein and F. Wirth. *Auerbach bases, projection constants, and the joint spectral radius of principal submatrices.*
[arXiv:2504.17505](https://arxiv.org/abs/2504.17505), 2025. Used here
as a source for the continuity of the joint spectral radius and the existence of extremal norms, with references to the original works.

[6] A. A. Ahmadi and R. M. Jungers. *Lower bounds on complexity of Lyapunov functions for switched linear systems.*
[arXiv:1504.03761](https://arxiv.org/abs/1504.03761), 2015.

[7] L. Gurvits and A. Samorodnitsky. *A note on common quadratic Lyapunov functions for linear inclusions: exact
results and open problems.* Proceedings of the 44th IEEE Conference on Decision and Control, and the European Control
Conference 2005, 2350–2355, [doi:10.1109/CDC.2005.1582513](https://doi.org/10.1109/CDC.2005.1582513). We used the
[proceedings text](https://skoge.folk.ntnu.no/prost/proceedings/cdc-ecc05/pdffiles/papers/2081.pdf).

[8] F. Grundbacher and T. Kobos. *On certain extremal Banach–Mazur distances and Ader's characterization of distance ellipsoids.* Mathematika
72(1) (2026), e70062, [doi:10.1112/mtk.70062](https://doi.org/10.1112/mtk.70062). We used [arXiv:2407.08829](https://arxiv.org/abs/2407.08829).
