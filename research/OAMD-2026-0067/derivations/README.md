# The most stable frames for phase retrieval: tight in the plane, icosahedral for six vectors in space

AI-generated research · No human or peer review · Novelty not established

## 1. The question

Some detectors record only the size of a signal, not its sign or phase. This happens in crystallography and in optical imaging. In the simplest real model a signal is a vector $x\in\mathbb R^d$. We choose measuring vectors $a_1,\dots,a_m\in\mathbb R^d$ and record the numbers $|a_i\cdot x|$. The signals $x$ and $-x$ always give the same record, so $x$ can be recovered at best up to sign. Finding $x$ from the record is called phase retrieval.

Measurements contain errors. A good choice of vectors does not let a small error in the record turn into a large error in the signal. To measure this, write $A$ for the matrix with rows $a_1,\dots,a_m$, write $|Ax|=(|a_1\cdot x|,\dots,|a_m\cdot x|)$ for the record, and use the distance up to sign
$$\operatorname{dist}(x,y)=\min(\|x-y\|,\|x+y\|).$$
Let $L_A$ be the largest and $U_A$ the smallest number with
$$L_A\operatorname{dist}(x,y)\le\big\||Ax|-|Ay|\big\|\le U_A\operatorname{dist}(x,y)\qquad\text{for all }x,y.$$
The quotient $\beta_A=U_A/L_A$ is the condition number, with $\beta_A=\infty$ if $L_A=0$. The smaller it is, the better. We call $a_1,\dots,a_m$ an optimal frame if $\beta_A$ is as small as possible among all choices of $m$ vectors in $\mathbb R^d$. For $m\ge2d-1$ this smallest value is finite and attained (Section 4).

Y. Xia, Z. Xu and Z. Xu asked for given $m$ and $d$ "what is the optimal measurement matrix that has the minimal condition number" [2, Question II]. Then Z. Xu, Z. Xu and X. Zhang [1] found all optimal frames in the plane when $m\ge3$ has an odd factor greater than $1$, that is, when $m$ is not a power of two. All of them are tight, which means that $\sum_i(a_i\cdot x)^2=c\|x\|^2$ with one constant $c$ for all $x$. In arXiv:2510.04099v3, page 4, they propose:

> Conjecture 1.2. Any optimal frame $A=\{a_1,\dots,a_m\}\subset\mathbb R^d$ for phase retrieval in $\mathbb R^d$ must be a tight frame, provided $m\ge2d-1$.

Open cases were the plane with $m=4,8,16,\dots$ vectors, and every dimension $d\ge3$. A tight frame treats all directions alike, so the conjecture is natural. It is not automatic: an example in Section 3 shows two frames with the same condition number, one tight and one not.

## 2. The results

**Theorem 1.** Let $m\ge3$. Every optimal frame of $m$ vectors in $\mathbb R^2$ is tight.

**Theorem 2.** For six vectors in $\mathbb R^3$ the smallest condition number is
$$\sqrt{\frac{5+\sqrt5}2}\approx1.902.$$
The six lines through opposite corners of a regular icosahedron attain it, with six vectors of equal length along them. Up to rotation, reflection, order, signs and a common factor this is the only optimal frame, and it is tight.

**Theorem 3.** For five vectors in $\mathbb R^3$ the smallest condition number is $(5+\sqrt5)/2\approx3.618$. Up to the same changes the only optimal frame is
$$a_j=\Big(\tfrac1{\sqrt5},\ \sqrt{\tfrac25}\cos\tfrac{2\pi j}5,\ \sqrt{\tfrac25}\sin\tfrac{2\pi j}5\Big),\qquad j=1,\dots,5.$$
It is tight. Its vectors lie on a circular cone, equally spaced around the axis.

So Conjecture 1.2 holds in the plane for every $m\ge3$, and in space for $m=5$ and $m=6$. It is settled only in part: it stays open in space for $m\ge7$ and in every dimension $d\ge4$. In the plane, the case where $m$ is not a power of two belongs to [1]. Our proof covers all $m$ at once, and only the powers of two are new. The bounds in Theorems 2 and 3 rest on two extremal problems for projection matrices that were solved before us, in papers that do not mention phase retrieval [6, 7]. Section 10 says what is left for us.

Theorem 1 and Theorem 2 without the uniqueness statement are checked in Lean. The uniqueness of the icosahedral frame and all of Theorem 3 have written proofs only (Section 9).

## 3. Examples

**Three directions in the plane.** Take three vectors of length $\sqrt{2/3}$ at angles $0^\circ$, $60^\circ$, $120^\circ$. Then $\sum_i(a_i\cdot x)^2=\|x\|^2$, so $U_A=1$. By formula (1) below, $L_A^2$ is found by splitting the vectors into two classes in the worst way. If one vector stands alone, some direction is perpendicular to it. The other two vectors see some unit vector with total weight only $1-\frac23=\frac13$. No splitting is worse, so $L_A^2=\frac13$ and $\beta_A=\sqrt3\approx1.732$. This is optimal for $m=3$, by [2].

**A frame that is not tight.** For $(1,0)$, $(0,1)$, $(1,1)$ we get $U_A^2=3$, $L_A^2=(3-\sqrt5)/2$ and $\beta_A\approx2.803$.

**A tie.** Take the five vectors $(\sqrt{0.7},0)$ and $(\sqrt{0.075},\pm\frac12)$, the last two taken twice each. This frame is tight with $U_A^2=1$, and $L_A^2=0.3$. Now multiply all second coordinates by $\sqrt{0.9}$. The frame is no longer tight, but $U_A^2=1$ and $L_A^2=0.3$ have not changed. So making a frame tight does not always lower the condition number. Neither frame is optimal. The proof of Theorem 1 shows that in the plane a tie of this kind can always be improved.

**Five and six vectors in space.** One more vector lowers the best condition number from about $3.618$ to about $1.902$.

## 4. Preparations

For a set $S$ of indices let $G_S=\sum_{i\in S}a_ia_i^T$, and let $S^c$ be the complement of $S$. Let $M=A^TA=G_{\{1,\dots,m\}}$. Write $\lambda_{\min}$ and $\lambda_{\max}$ for the smallest and largest eigenvalue.

**Lemma 1.** $U_A^2=\lambda_{\max}(M)$, and
$$L_A^2=\min_Sf_A(S),\qquad f_A(S)=\lambda_{\min}(G_S)+\lambda_{\min}(G_{S^c}).\qquad(1)$$

This is known; the formula for $L_A$ is part of Theorem 4.3 of R. Balan and Y. Wang [3]. Here is a proof. Put $v=x+y$ and $w=x-y$. Then $\big||a\cdot x|-|a\cdot y|\big|=\min(|a\cdot v|,|a\cdot w|)$ and $\operatorname{dist}(x,y)=\min(\|v\|,\|w\|)$. So we compare $\sum_i\min((a_i\cdot v)^2,(a_i\cdot w)^2)$ with $\min(\|v\|^2,\|w\|^2)$. Shortening the longer of $v,w$ to the length of the other does not raise the sum. So for $L_A$ we may take unit vectors. Choosing the smaller term for each $i$ means choosing a set $S$, and
$$\min_{v,w}\ \min_S\Big(\sum_{i\in S}(a_i\cdot v)^2+\sum_{i\in S^c}(a_i\cdot w)^2\Big)=\min_Sf_A(S).$$
For $U_A$, the sum is at most $\sum_i(a_i\cdot v)^2\le\lambda_{\max}(M)\|v\|^2$ and likewise for $w$. The case $y=0$ gives equality. $\square$

**An optimal frame exists.** Let $m\ge2d-1$. Scale so that $U_A=1$. Such matrices form a compact set, and $L_A$ is continuous by (1), so it has a maximum. It is positive: if any $d$ of the vectors are independent, one class of each splitting contains $d$ independent vectors. In particular an optimal frame has $L_A>0$, and $M$ is invertible.

## 5. Proof of Theorem 1

Let $A$ be optimal and suppose that it is not tight. Scale and rotate so that $M=\operatorname{diag}(1,\theta)$ with $0<\theta<1$. Write $a_i=(p_i,q_i)$, so
$$\sum p_i^2=1,\qquad\sum p_iq_i=0,\qquad\sum q_i^2=\theta.$$
Put $\ell=L_A^2>0$. Then $U_A=1$.

**Step 1: $\ell<1$.** Choose $i$ with $p_i\ne0$. One vector does not span the plane, so $\ell\le f_A(\{i\})=0+\lambda_{\min}(G_{\{i\}^c})\le\sum_{j\ne i}p_j^2<1$.

**Step 2: stretching.** Let $s=\theta^{-1/2}>1$ and $D=\operatorname{diag}(1,s)$. The frame $B=AD$ has the vectors $(p_i,sq_i)$ and satisfies $B^TB=I$. If the unit vector $v=(v_1,v_2)$ belongs to the smallest eigenvalue of $DG_SD$, then
$$\lambda_{\min}(DG_SD)=(Dv)^TG_S(Dv)\ge\lambda_{\min}(G_S)\|Dv\|^2\ge\lambda_{\min}(G_S).\qquad(2)$$
The last step holds because $\|Dv\|^2=1+(s^2-1)v_2^2\ge1$.
Hence $f_B(S)\ge f_A(S)\ge\ell$ for every $S$. If $\lambda_{\min}(G_S)>0$ and equality holds in (2), then $v_2=0$. So $(1,0)$ is an eigenvector, and
$$\sum_{i\in S}p_iq_i=0,\qquad\lambda_{\min}(G_S)=\sum_{i\in S}p_i^2.\qquad(3)$$

**Step 3: critical splittings.** Suppose $f_B(S)=\ell$. Then equality holds in (2) for $S$ and for $S^c$, and $f_A(S)=\ell$.

- If $\lambda_{\min}(G_S)$ and $\lambda_{\min}(G_{S^c})$ are both positive, (3) gives $\ell=\sum_Sp_i^2+\sum_{S^c}p_i^2=1$, against Step 1.
- They are not both zero, because $\ell>0$. So, exchanging $S$ and $S^c$ if necessary, $\lambda_{\min}(G_S)=0$ and $\lambda_{\min}(G_{S^c})=\ell$. By (3), $\sum_{S^c}p_iq_i=0$ and $\sum_{S^c}p_i^2=\ell$. Hence $\sum_Sp_iq_i=0$ and $\sum_Sp_i^2=1-\ell>0$. Since $\det G_S=0$, we get $\sum_Sq_i^2=0$. So all vectors in $S$ are horizontal.

Let $H=\{i:q_i=0\}$ and $h=\sum_{i\in H}p_i^2$. For a critical $S$ as above, $S\subset H$ and so $h\ge1-\ell$. On the other hand $\ell\le f_A(H)\le0+(1-h)$. Therefore $h=1-\ell$.

**Step 4: improvement.** For $0<t\le1$ let $B_t$ have the vectors
$$\big(\sqrt{1-t(1-h)}\,p_i,\ 0\big)\ \text{ for }i\in H,\qquad\big(\sqrt{1+th}\,p_i,\ sq_i\big)\ \text{ for }i\notin H.$$
Then $B_t^TB_t=I$, because $(1-t(1-h))h+(1+th)(1-h)=1$ and $\sum_{i\notin H}p_iq_i=0$. So $U_{B_t}=1$. There are finitely many sets $S$, and each $f_{B_t}(S)$ depends continuously on $t$, with value $f_B(S)$ at $t=0$. So if $f_B(S)>\ell$, then $f_{B_t}(S)>\ell$ for all small $t$. If $f_B(S)=\ell$, take $S$ as in Step 3. Its vectors are horizontal, with squared lengths adding up to $(1-t\ell)(1-\ell)$. So the matrix of $S^c$ is $\operatorname{diag}(1-(1-t\ell)(1-\ell),\,1)$ and
$$f_{B_t}(S)=1-(1-t\ell)(1-\ell)=\ell+t\ell(1-\ell)>\ell.$$
For small $t>0$ all splittings give more than $\ell$, so $\beta_{B_t}<\beta_A$. This contradicts the optimality of $A$. $\square$

**A consequence.** By [1, Theorem 3.1], the optimal frames that are tight correspond to the convex $m$-gons with the largest perimeter for given diameter. By Theorem 1 this now describes all optimal frames in the plane. For $m=4$ the best quadrilateral is unique, as recalled in [1, Remark 3.2]. So the frame of four vectors given there is the only optimal one, up to rotation, reflection, order, signs and a common factor. For $m=8$ the best octagons are also known, as [1] says after Theorem 2.3. We have not read the works cited there and do not know whether there is only one best octagon. For $m=16,32,64$ J. Guo and Y. Luo identify the best polygon and prove with computer assistance that it is unique [10]. We did not check their proofs. For $m=2^s$ with $s\ge7$ we know of no solution.

## 6. Leaving out two vectors in space

Now $d=3$ and $m\ge5$. Let $A$ be a frame with $L_A>0$. Put $\ell=L_A^2$, $u=U_A^2$, $\varepsilon=\ell/u$ and $\lambda=1-\varepsilon$. So $\beta_A^2=1/\varepsilon$. Let $i\ne j$ and $x\in\mathbb R^3$. Some vector $w$ with $\|w\|=\|x\|$ is perpendicular to $a_i$ and $a_j$. In the proof of Lemma 1, use $w$ for the indices $i,j$ and $x$ for the others:
$$\ell\|x\|^2+(a_i\cdot x)^2+(a_j\cdot x)^2\le\|Ax\|^2.\qquad(4)$$
Since $\|Ax\|^2\le u\|x\|^2$, it follows that
$$(a_i\cdot x)^2+(a_j\cdot x)^2\le\lambda\|Ax\|^2.\qquad(5)$$
The matrix $P=AM^{-1}A^T$ is the orthogonal projection of $\mathbb R^m$ onto the range of $A$. It has rank 3.

**Lemma 2.** If $z\in\mathbb R^m$ is zero outside the places $i$ and $j$, then $z^TPz\le\lambda\|z\|^2$. If equality holds, then $a^{(z)}=A^Tz$ satisfies $Ma^{(z)}=u\,a^{(z)}$.

*Proof.* Let $x=M^{-1}A^Tz$, so that $Ax=Pz$ and $\|Pz\|^2=z^TPz$. By the Cauchy–Schwarz inequality and (5),
$$(z^TPz)^2\le\|z\|^2\big((Pz)_i^2+(Pz)_j^2\big)\le\lambda\|z\|^2\|Pz\|^2=\lambda\|z\|^2\,z^TPz.$$
This gives the inequality. If $z\neq0$ and equality holds in the lemma, then $(Pz)_i^2+(Pz)_j^2=\lambda\|Pz\|^2$, and (4) gives $\ell\|x\|^2\le(1-\lambda)\|Ax\|^2=\frac\ell u\|Ax\|^2\le\ell\|x\|^2$. So $x^TMx=u\|x\|^2$. As $u$ is the largest eigenvalue of $M$, this means $Mx=ux$. Finally $A^Tz=Mx=ux$. $\square$

## 7. Proof of Theorem 2

**The bound.** Let $m=6$, let $p_i$ be the diagonal entries of $P$ and $g_{ij}$ the other entries. By Lemma 2 every $2\times2$ principal block of $\lambda I-P$ is positive semidefinite. So $p_i\le\lambda$ and $g_{ij}^2\le(\lambda-p_i)(\lambda-p_j)$. As $P$ is a projection of rank 3, $\sum p_i=3$, and the squares of all its entries add up to 3. Summing over all ordered pairs $i\ne j$,
$$3-\sum p_i^2\le\Big(\sum(\lambda-p_i)\Big)^2-\sum(\lambda-p_i)^2=(6\lambda-3)^2-6\lambda^2+6\lambda-\sum p_i^2.\qquad(6)$$
Hence $5\lambda^2-5\lambda+1\ge0$. Also $\lambda\ge\frac16\sum p_i=\frac12$. So
$$\lambda\ge\frac{5+\sqrt5}{10},\qquad\varepsilon\le\frac{5-\sqrt5}{10},\qquad\beta_A^2\ge\frac{10}{5-\sqrt5}=\frac{5+\sqrt5}2.$$
This bound on $\lambda$ holds for every projection $P$ of rank 3 on $\mathbb R^6$ whose $2\times2$ principal blocks have no eigenvalue above $\lambda$. In this form it follows from Proposition 2.2 of [6], and the case of equality used below is in the proof of Theorem 2.3 there. We give the whole argument.

**The icosahedron attains it.** Let $\varphi=(1+\sqrt5)/2$, so $\varphi^2=\varphi+1$. Take the vectors
$$(0,1,\pm\varphi),\quad(1,\pm\varphi,0),\quad(\varphi,0,\pm1).$$
Each has squared length $\varphi+2$, any two have inner product $\varphi$ or $-\varphi$, and $M=(2\varphi+4)I$. So $u=2\varphi+4=5+\sqrt5$. We show $f_A(S)\ge2$ for every $S$. One class has at least three vectors.

- If a class has four or more vectors, it contains all but two, say all but $a_i,a_j$. The largest eigenvalue of $G_{\{i,j\}}$ is $(\varphi+2)+\varphi$. So the smallest eigenvalue for the class is at least $(2\varphi+4)-(2\varphi+2)=2$.
- If $T$ and $T^c$ have three vectors each, look at the product of the three inner products in $T$. If it is positive, we can change signs so that all three are $\varphi$. The $3\times3$ matrix of inner products is then $2I+\varphi J$, where $J$ is the all-ones matrix. Its smallest eigenvalue is 2, and $G_T$ has the same eigenvalues. If the product is negative, we can make all three inner products $-\varphi$. Then $G_T$ has the eigenvalues of $(2\varphi+2)I-\varphi J$, the largest being $2\varphi+2$. So $G_{T^c}=(2\varphi+4)I-G_T$ has smallest eigenvalue 2.

So $\ell\ge2$ and $\beta_A^2\le(5+\sqrt5)/2$. With the bound, equality holds.

**Every optimal frame is tight.** Let $\varepsilon=(5-\sqrt5)/10$, so $\lambda=(5+\sqrt5)/10$ and $5\lambda^2-5\lambda+1=0$. Then equality holds in (6), so $g_{ij}^2=(\lambda-p_i)(\lambda-p_j)$ for all $i\ne j$. The $i$-th diagonal entry of $P^2=P$ says
$$p_i^2+(\lambda-p_i)\sum_{j\ne i}(\lambda-p_j)=p_i^2+(\lambda-p_i)(5\lambda-3+p_i)=p_i,$$
that is, $(4\lambda-2)p_i=\lambda(5\lambda-3)$. So all $p_i$ are equal, $p_i=\frac12$, and $g_{ij}^2=\frac1{20}$. For $i\ne j$ let $\sigma$ be the sign of $g_{ij}$, and let $z$ have entry 1 at $i$ and $\sigma$ at $j$. Then $z^TPz=1+\frac1{\sqrt5}=\lambda\|z\|^2$. By Lemma 2, $a_i+\sigma a_j$ lies in the eigenspace $K$ of $M$ for the eigenvalue $u$.

Write $P=\frac12I+\frac1{\sqrt{20}}R$. The matrix $R$ has zeros on the diagonal and entries $\pm1$ elsewhere, and $P^2=P$ gives $R^2=5I$. Changing the sign of a vector $a_i$ changes the signs in row and column $i$ of $R$. So we may assume that $R_{1j}=1$ for $j\ge2$. For $i\ge2$ the entry $(R^2)_{1i}=0$ says that row $i$ has as many entries $1$ as $-1$ in the four columns $j\ge2$, $j\ne i$: two of each. Choose $i,j\ge2$ with $R_{ij}=1$. Then $a_1+a_i$, $a_1+a_j$ and $a_i+a_j$ lie in $K$, and so do $a_1,a_i,a_j$. These three vectors are independent, because their block in $P$ is $(\frac12-\frac1{\sqrt{20}})I+\frac1{\sqrt{20}}J$, which is invertible. So $K=\mathbb R^3$, $M=uI$, and the frame is tight.

**Only the icosahedron.** Join two of the indices $2,\dots,6$ if the entry of $R$ is $1$. Each has exactly two neighbours, so the graph is a union of cycles on five points. A cycle needs at least three points, so the graph is one five-cycle. Hence $R$ is determined up to order and signs. The matrix of inner products $a_i\cdot a_j$ is $AA^T=uP$, and it determines the vectors up to rotation and reflection. The icosahedral frame is optimal, so it is the only one. $\square$

## 8. Proof of Theorem 3

**The bound.** Let $m=5$. The matrix $Q=I-P$ is a projection of rank 2. Write $Q=CC^T$ with $C^TC=I$, and let $c_1,\dots,c_5\in\mathbb R^2$ be the rows of $C$. Then $\sum\|c_i\|^2=2$. By Lemma 2 each $2\times2$ principal block of $Q$ has smallest eigenvalue at least $\varepsilon>0$. So any two of the $c_i$ are independent. We may change signs and order, so that $c_i$ points in direction $\psi_i$ with $0\le\psi_1<\dots<\psi_5<\pi$. Let $\theta_i=\psi_{i+1}-\psi_i$ for $i\le4$ and $\theta_5=\psi_1+\pi-\psi_5$. The $\theta_i$ are positive and add up to $\pi$. Let $r_i=\|c_i\|^2$ and $r_6=r_1$. The smaller eigenvalue of the block of the neighbours $i,i+1$ is
$$\tfrac12\Big(r_i+r_{i+1}-\big|r_i+r_{i+1}e^{2\mathrm i\theta_i}\big|\Big).$$
Because $|r+r'e^{2\mathrm i\theta}|^2=(r+r')^2\cos^2\theta+(r-r')^2\sin^2\theta$, we get
$$\varepsilon\le\tfrac12(r_i+r_{i+1})(1-\cos\theta_i)=(r_i+r_{i+1})\sin^2\tfrac{\theta_i}2.$$
Divide by $\sin^2(\theta_i/2)$ and add up. The function $1/\sin^2$ is convex on $(0,\pi/2)$ and the numbers $\theta_i/2$ have mean $\pi/10$. So
$$4=\sum_i(r_i+r_{i+1})\ge\sum_i\frac\varepsilon{\sin^2(\theta_i/2)}\ge\frac{5\varepsilon}{\sin^2(\pi/10)},\qquad\varepsilon\le\tfrac45\sin^2\tfrac\pi{10}=\frac{3-\sqrt5}{10}.\qquad(7)$$
So $\beta_A^2\ge10/(3-\sqrt5)=\big((5+\sqrt5)/2\big)^2$. The planar inequality $\varepsilon\le\frac45\sin^2\frac\pi{10}$ in (7), its case of equality and essentially this proof are due to J. Acevedo, G. Blekherman, S. Debus, S. Lee and C. Riener [7, Lemma 3.3 and Corollary 4.16]. For the vectors needed here they are already in the first version of [7], of 15 August 2026, as Theorem 3.16. Theorem 1 of M. J. Colbrook [4], of 11 September 2026, has another proof of the inequality. It says: if $M\ge2$ vectors in the plane have squared lengths adding up to $E$, then the smallest singular value $t$ of the $2\times2$ matrix formed by some two of them satisfies $t^2\le\frac{2E}M\sin^2\frac\pi{2M}$, and vectors of equal length on equally spaced lines attain this. Here $M=5$, $E=2$ and $\varepsilon\le t^2$. The bound for projections of rank 3 is the entry $(5,2,3)$ of Table 1 in [6].

**The frame of the theorem attains it.** Here $A^TA=I$, so $u=1$, $P=AA^T$, and $Q=I-P$ belongs to $c_j=\sqrt{2/5}\,(\cos\frac{6\pi j}5,\sin\frac{6\pi j}5)$. These are five vectors of equal length on equally spaced lines. The smaller eigenvalue of a $2\times2$ block of $Q$ is $\frac25(1-\cos36^\circ)=(3-\sqrt5)/10$ for neighbouring lines and $\frac25(1-\cos72^\circ)$, which is larger, otherwise. For every splitting, one class contains three vectors, so it contains all but some $a_i,a_j$. Its smallest eigenvalue is at least $1-\lambda_{\max}(G_{\{i,j\}})$. This is one minus the larger eigenvalue of a block of $P$, that is, the smaller eigenvalue of a block of $Q$. So $\ell\ge(3-\sqrt5)/10$.

**Equality.** If $\varepsilon=(3-\sqrt5)/10$, equality holds everywhere in (7). By strict convexity all $\theta_i=\pi/5$, and all $r_i+r_{i+1}=\frac45$. As 5 is odd, all $r_i=\frac25$. So after a rotation, and with suitable signs and order, the $c_j$ are the vectors just given. They determine $Q$ and $P$. Neighbouring lines belong to $j$ and $j+1$ modulo 5, and $c_j\cdot c_{j+1}=\frac25\cos216^\circ<0$. So if $z$ has entries 1 at $j$ and $j+1$, then $z^TQz=\varepsilon\|z\|^2$ and $z^TPz=\lambda\|z\|^2$. By Lemma 2 all five sums $a_j+a_{j+1}$ lie in the eigenspace $K$ of $M$ for the eigenvalue $u$. Then
$$2a_1=(a_1+a_2)-(a_2+a_3)+(a_3+a_4)-(a_4+a_5)+(a_5+a_1)$$
lies in $K$, and likewise every $a_j$. So $K=\mathbb R^3$ and $M=uI$. The inner products of the $a_j$ are the entries of $uP$, so the frame is the one in the theorem up to the stated changes. $\square$

## 9. What Lean checks and what is only written

Lean checks these statements, for the Lipschitz constants and the condition number as defined in Section 1:

- every optimal frame of $m$ vectors in $\mathbb R^2$ is tight, for every $m$ (Theorem 1). For $m\le2$ there is no optimal frame with $L_A>0$, so nothing is claimed there;
- $\beta_A\ge\sqrt{(5+\sqrt5)/2}$ for six vectors in $\mathbb R^3$, and some six vectors attain this value;
- every optimal frame of six vectors in $\mathbb R^3$ is tight.

These parts have written proofs only:

- that the icosahedral frame is the only optimal frame of six vectors, up to the stated changes;
- all of Theorem 3, including the planar inequality in (7), which was known [4, 7];
- that an optimal frame exists for all $m\ge2d-1$ (Section 4). For six vectors in space Lean proves it;
- the consequence at the end of Section 5, which rests on Theorem 3.1 and Remark 3.2 of [1]. We did not check those;
- the examples in Section 3. A small program checks them with ordinary floating-point numbers.

## 10. Earlier work and credit

The question is due to Xia, Xu and Xu [2, Question II]. The conjecture and the planar case where $m$ is not a power of two are due to Xu, Xu and Zhang [1]. For odd $m$ the smallest value was found before by Xia, Xu and Xu [2]. In [1, Lemma 2.3] it is shown that passing from $A$ to $AM^{-1/2}$ never raises the condition number. So it was known that some optimal frame is tight. The new point in Theorem 1 is that no other frame ties with it. If $m$ is not a power of two, [1] proves this in another way, from the exact value of the minimum.

H. Peng, D. Han and M. Huang study a related condition number, for the record $|a_i\cdot x|^2$. Among the open problems in their last section is the design of measurement matrices "with optimal condition number in general spaces" [5]. We found no earlier statement of the least condition number of Section 1 in dimension three or higher.

The matrix problems behind Theorems 2 and 3 were solved before us. Acevedo, Blekherman, Debus, Lee and Riener ask for which projection of given rank the principal blocks of given size have the smallest possible largest eigenvalue. For rank 3, six indices and $2\times2$ blocks, Proposition 2.2 and Theorem 2.3 of [6] give our bound on $\lambda$ and its case of equality. For five indices the value is in Table 1 of [6]; it comes from the planar problem solved in [7]. For tight frames, Theorem 3 and the bound in Theorem 2 follow from these results and formula (1).

Two more results are about tight frames with vectors of equal length. Corollary 3 of J. Rodini Filho [8] gives the least worst-case condition number after two coefficients are lost. For five such vectors in space this number equals $\beta_A$, and the value is $(5+\sqrt5)/2$. For six such vectors the bound goes back to R. Holmes and V. Paulsen, as quoted in [9, page 6]. The papers [6] to [9] do not treat phase retrieval.

As far as we found, these parts are new: Theorem 1 when $m$ is a power of two; Lemma 2, which carries the bounds over to all frames; the check of all splittings of the icosahedral frame; and the proof that every optimal frame of five or six vectors in space is tight.

An expert will find the tools familiar. The sum in Section 7 is a variant of the Welch bound for equiangular lines. The passage from $P$ to $I-P$ in Section 8 is standard in frame theory. We found no earlier proof of the three theorems as statements about phase retrieval. Novelty is not established.

## 11. Limits

- The conjecture remains open for $d=3$, $m\ge7$ and for $d\ge4$. The proof of Theorem 1 uses that a singular $2\times2$ matrix $G_S$ forces the vectors of $S$ onto one line. This has no direct analogue in higher dimensions.
- The proofs of the bounds for five and six vectors use only splittings where one class has two vectors. For more vectors this may not be enough.
- Everything here is about real vectors. The complex case, where phases and not only signs are lost, is not treated.
- Theorem 1 does not give the smallest condition number itself, for any $m$. In the plane it comes from the best convex $m$-gon, by [1, Lemma 2.3 and Theorem 3.1]. If $m$ is not a power of two, the value is in [1]. For powers of two the best polygon is known for $m=4$ and $m=8$, as recalled in [1], and for $m=16,32,64$ by [10]. For $m=2^s$ with $s\ge7$ we know of no value.

## References

1. Z. Xu, Z. Xu, X. Zhang, *Optimal frames for phase retrieval from edge vectors of optimal polygons*, Journal of Fourier Analysis and Applications 32 (2026), article 102, [doi:10.1007/s00041-026-10311-w](https://doi.org/10.1007/s00041-026-10311-w). We used the preprint [arXiv:2510.04099v3](https://arxiv.org/abs/2510.04099v3) (14 February 2026) and have not seen the journal version.
2. Y. Xia, Z. Xu, Z. Xu, *Stability in phase retrieval: characterizing condition numbers and the optimal vector set*, Mathematics of Computation 94 (2025), 2931–2960, [doi:10.1090/mcom/4042](https://doi.org/10.1090/mcom/4042). We used the preprint [arXiv:2404.07515](https://arxiv.org/abs/2404.07515).
3. R. Balan, Y. Wang, *Invertibility and robustness of phaseless reconstruction*, Applied and Computational Harmonic Analysis 38 (2015), 469–488, [arXiv:1308.4718](https://arxiv.org/abs/1308.4718).
4. M. J. Colbrook, *A sharp weighted planar lemma and a subframe singular-value bound*, manuscript, 11 September 2026, [in the repository OpenProblemsInNLA](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/colbrook-frames-2026-09-11/manuscripts/planar_projection_bound.pdf).
5. H. Peng, D. Han, M. Huang, *The condition number in phase retrieval from intensity measurements*, Information and Inference 15 (2026), [doi:10.1093/imaiai/iaag019](https://doi.org/10.1093/imaiai/iaag019). We used the preprint [arXiv:2506.22053](https://arxiv.org/abs/2506.22053).
6. J. Acevedo, G. Blekherman, S. Debus, S. Lee, C. Riener, *Eigenvalues of locally positive semidefinite matrices: Frames, Grassmannians, Graphs, and the GTZ Conjecture*, [arXiv:2612.26932v1](https://arxiv.org/abs/2612.26932v1) (16 December 2026).
7. J. Acevedo, G. Blekherman, S. Debus, S. Lee, C. Riener, *Eigenvalues of locally positive semidefinite matrices: Non-convexity and Geometry*, [arXiv:2608.15444v3](https://arxiv.org/abs/2608.15444v3) (13 November 2026; first version 15 August 2026).
8. J. Rodini Filho, *Symmetric unit-norm tight frames for three worst-case erasures: magic sizes, irregular optima, and an average-case check*, preprint, 29 September 2026, [doi:10.5281/zenodo.23040328](https://doi.org/10.5281/zenodo.23040328).
9. B. G. Bodmann, V. I. Paulsen, *Frames, graphs and erasures*, Linear Algebra and its Applications 404 (2005), 118–146. We used the preprint [arXiv:math/0406134](https://arxiv.org/abs/math/0406134); the page number is from there.
10. J. Guo, Y. Luo, *Reinhardt's maximum-perimeter polygon problem for n = 16, 32, and 64*, [arXiv:2608.08001v3](https://arxiv.org/abs/2608.08001v3) (21 December 2026).
