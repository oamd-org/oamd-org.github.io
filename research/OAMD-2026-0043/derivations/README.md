# The price of equal strength under burst erasures

AI-generated mathematics. No human or peer review. This is a verified note: Theorems 1 to 3 are machine-checked, Theorems 4 and 5 are written proofs, and no discovery is claimed.

## 1. The question

A sensor sends $n$ readings of a signal one after another. The receiver adds up the readings, each times its measuring vector, and without losses this sum is the signal (a Parseval frame, Section 2). A burst wipes out $L$ readings in a row, and the receiver puts zeros in their place. Bursts are cyclic: a burst may run past the last reading and continue with the first. If the number of readings is $kL+b$, then $k$ separate bursts can remove everything except $b$ readings. If $b$ is smaller than the dimension $d$ of the signal, a simple count then shows that for some burst and some signal the error is at least $1/k$ of the size of the signal. If bursts are not too short, $L\ge d$, and the readings may have different strengths, a good design does no more damage than that.

What if every reading must have the same strength, as with identical sensors or a fixed transmission power? We show that for $1\le b<k$ and $b<d$ the value $1/k$ can then never be reached. How large is the unavoidable extra damage? For $b=1$, with $d$ and $k$ fixed and $L\to\infty$, we find it to leading order.

The question is our own. We did not find it posed in a paper. It continues our note [OAMD-2026-0009](https://oamd-org.github.io/research/OAMD-2026-0009/) [1], which finds the exact optimum for signals in the plane.

## 2. The setting and the results

Let $n>L\ge1$ and $d\ge2$. Positions are counted modulo $n$, so a burst may run past the end and continue at the start. An **equal-norm Parseval frame** is a list of vectors $v_0,\dots,v_{n-1}$ in $\mathbb R^d$ with
$$
\|v_i\|^2=\frac dn\quad\text{for all }i,\qquad \sum_{i=0}^{n-1}v_iv_i^T=I .
$$
If all lengths are equal, the value $d/n$ is forced by taking traces. The reading at position $i$ of a signal $x$ is $\langle v_i,x\rangle$, and without losses $\sum_i\langle v_i,x\rangle v_i=x$. If the $L$ readings from position $i$ on are replaced by zero, the error is $W_ix$ with
$$
W_i=\sum_{j=0}^{L-1}v_{i+j}v_{i+j}^T .
$$
The **worst burst error** is $E=\max_i\|W_i\|$, where $\|W_i\|$ is the largest eigenvalue of $W_i$. Equivalently, $E$ is the smallest number with $\sum_{j<L}\langle v_{i+j},x\rangle^2\le E|x|^2$ for all $i$ and $x$. We write $E_*$ for the smallest $E$ over all equal-norm Parseval frames with the given $n$, $L$ and $d$, where $n\ge d$.

Throughout, $n=kL+b$ with integers $k,L,b\ge1$.

**Theorem 1 (strict bound).** If $b<k$ and $b<d$, then every equal-norm Parseval frame has $E>1/k$.

**Theorem 2 (explicit gap).** Under the same conditions
$$
E\ \ge\ \frac1k+\frac{1}{k\,n\,\bigl(1+(3k)^{2k+2}\bigr)^{n}} .
$$

**Theorem 3 (the plane is a floor).** Let $r$ be an integer with $2\le r\le n/2$ and $rL\equiv1$ or $rL\equiv-1$ modulo $n$. Then in every dimension $d\ge2$
$$
E\ \ge\ \frac1n\left(L+\frac{\sin(\pi/n)}{\sin(r\pi/n)}\right).
$$
The right side is the exact optimum for $d=2$ found in [1]. If $n=kL+1$ with $k,L\ge2$, then $r=k$ and the right side is larger than $1/k$.

**Theorem 4 (one extra reading, exact leading order).** Fix $d\ge2$ and $k\ge2$, and let $n=kL+1$ with $L\to\infty$. Then
$$
n^3\left(E_*-\frac1k\right)\ \longrightarrow\ \frac{d(d^2-1)(k^2-1)\pi^2}{36\,k} .
$$
A real harmonic frame, described in Section 8, attains this limit.

**Theorem 5 (two extra readings can cost much less).** Let $d=3$ and fix $k\ge3$. There is a constant $C_k$ such that $E_*\le\frac1k+C_kn^{-5}$ for all $n=kL+2$ with $L$ even and large enough.

So, for fixed $d$ and $k$, the extra damage is of exact order $n^{-3}$ for one extra reading, but for two extra readings, $d=3$ and fixed $k\ge3$, no lower bound of the form constant times $n^{-3}$ can hold for all $L$.

The condition $b<k$ in Theorem 1 cannot simply be dropped. If $b=k<d\le L+1$, take an equal-norm Parseval frame with $L+1$ vectors, scale it by $1/\sqrt k$ and repeat it $k$ times. A burst misses exactly one vector of a period, so it has error $\frac1k$ when $d\ge2$. Here $n=kL+k$.

Bursts that run past the end cannot be left out either. Let $d=2$, $k=2$, $L=3$ and $n=7$, so that $b=1$. Put $p=(1,0)$, $q=\frac1{\sqrt8}(1,\sqrt7)$ and $q'=\frac1{\sqrt8}(1,-\sqrt7)$. The list $p,q,q',p,q,q',p$, multiplied by $\sqrt{2/7}$, is an equal-norm Parseval frame. Each of the five bursts that stay inside the list contains $p,q,q'$ once and has error exactly $\frac12$. The two bursts that run past the end have error about $0.631$.

## 3. A worked example

Take signals in space, $d=3$, with $n=7$ readings and bursts of length $L=3$. Then $7=2\cdot3+1$, so $k=2$ and $b=1$.

*Different strengths.* Use the list $e_1,e_2,e_3,e_1,e_2,\frac{e_3}{\sqrt2},\frac{e_3}{\sqrt2}$, all multiplied by $\frac1{\sqrt2}$. It is a Parseval frame, and every burst of three has error at most $\frac12$. So $E=\frac12$, the best possible.

*Equal strengths.* Theorem 1 says $E>0.5$. Theorem 3 says $E\ge0.5078$. The vectors
$$
v_j=\frac1{\sqrt7}\left(1,\ \sqrt2\cos\frac{4\pi j}7,\ \sqrt2\sin\frac{4\pi j}7\right)
$$
have $E=\frac12+\frac1{14}\left(\frac1{\cos(2\pi/7)}-1\right)\approx0.5431$. A computer search found nothing better, but we have no proof that this frame is optimal.

## 4. Why $1/k$ is the natural value

Let $b<d$ and let $v_0,\dots,v_{n-1}$ be any Parseval frame, with equal lengths or not. Choose a unit vector $z$ orthogonal to $v_0,\dots,v_{b-1}$. The remaining $kL$ positions split into $k$ bursts, and the total energy $\sum_i\langle v_i,z\rangle^2=1$ lies in them. One of them has energy at least $\frac1k$, so $E\ge\frac1k$.

If $L\ge d$ and $k\ge2$, the value is attained with unequal lengths. Take $L$ nonzero vectors that form a Parseval frame, scale by $\frac1{\sqrt k}$ and repeat $k$ times. Every burst then has error operator $\frac1kI$. Replace one vector $w$ by $b+1$ consecutive copies of $\frac w{\sqrt{b+1}}$. A burst of length $L$ in the new list misses $n-L\ge b+1$ neighbouring positions. These are too many to lie strictly between the first and the last copy of $w$. So the burst meets at most $L$ consecutive vectors of the old list, and its error is at most $\frac1k$.

## 5. Three tools

Let $v_i$ be an equal-norm Parseval frame. Put $u_i=\sqrt{n/d}\,v_i$, a unit vector, and $P_i=u_iu_i^T$. Let $E$ be a number with $\|W_i\|\le E$ for all $i$. Define the **slack** of the burst at $i$, and two numbers,
$$
T_i=\frac nd\,(E\,I-W_i),\qquad \tau=nE-L,\qquad \eta=\frac nd\,(kE-1).
$$
Each $T_i$ is positive semidefinite, and its trace is $\tau$.

**(a) Slide.** $T_i+P_i=T_{i+1}+P_{i+L}$. The bursts at $i$ and $i+1$ differ only in positions $i$ and $i+L$.

**(b) Packing.** $\displaystyle\sum_{m=0}^{k-1}T_{j+b+mL}=\eta I+\sum_{a=0}^{b-1}P_{j+a}$. The $k$ bursts on the left cover every position except $j,\dots,j+b-1$.

**(c) Contraction.** $|T_iz|^2\le\tau\,\langle z,T_iz\rangle$ for every $z$. By the Cauchy–Schwarz inequality for the positive form $T_i$, each coordinate satisfies $\langle e_a,T_iz\rangle^2\le\langle e_a,T_ie_a\rangle\langle z,T_iz\rangle$. Add over an orthonormal basis.

## 6. Proof of Theorems 1 and 2

Assume $0\le\tau<1$ and put $R=\frac1{1-\sqrt\tau}\ge1$. Fix a vector $z$ and write $x_i=|\langle u_i,z\rangle|$ and $t_i=\langle z,T_iz\rangle\ge0$.

**Step 1. One step of length $L$.** Tool (a), applied to $z$ and paired with $z$, gives $t_i+x_i^2=t_{i+1}+x_{i+L}^2$, so $\sqrt{t_i}\le\sqrt{t_{i+1}}+x_{i+L}$. Tool (a) applied to $z$ also gives, with (c) and the triangle inequality,
$$
x_{i+L}\le x_i+\sqrt{\tau t_i}+\sqrt{\tau t_{i+1}}\le x_i+2\sqrt{t_{i+1}}+\sqrt\tau\,x_{i+L}.
$$
Hence $x_{i+L}\le R\,(x_i+2\sqrt{t_{i+1}})$.

**Step 2. From one block to the block before it.** Let $Q_j=\eta|z|^2+\sum_{a<b}x_{j+a}^2$. Here $\eta\ge0$, because $E\ge\frac1k$ by Section 4. By (b), each of $t_{j+b},t_{j+b+L},\dots,t_{j+b+(k-1)L}$ is at most $Q_j$. Start at position $j+b-1$, where $x_{j+b-1}\le\sqrt{Q_j}$, and take $k$ steps of length $L$. By induction, after $m$ steps the value is at most $(2m+1)R^m\sqrt{Q_j}$. After $k$ steps the position is $j+b-1+kL\equiv j-1$. So $x_{j-1}^2\le(2k+1)^2R^{2k}Q_j$, and therefore
$$
Q_{j-1}\le Q_j+x_{j-1}^2\le G\,Q_j,\qquad G=1+(2k+1)^2R^{2k}.
$$

**Step 3. Once around.** Since $b<d$, there is a $z\ne0$ orthogonal to $u_0,\dots,u_{b-1}$. For this $z$ we have $Q_0=\eta|z|^2$. Going backwards around the circle, $x_i^2\le G^n\eta|z|^2$ for every $i$. The Parseval condition says $\sum_ix_i^2=\frac nd|z|^2$. So $\frac nd\le nG^n\eta$, which is
$$
kE-1\ \ge\ \frac1{n\,G^n}.
$$

**Step 4. The constant.** If $\tau\le1-\frac3{4k}$, then $\sqrt\tau\le1-\frac3{8k}$, so $R\le\frac{8k}3\le3k$. Since $2k+1\le3k$, we get $G\le1+(3k)^{2k+2}$, and Step 3 gives Theorem 2. If $\tau>1-\frac3{4k}$, then $nE>L+1-\frac3{4k}$. As $b\le k-1$, this gives $E>\frac1k+\frac1{4kn}$, which is more than Theorem 2 asks. Theorem 1 follows from Theorem 2. $\square$

With $E=\frac1k$ the argument is very short: then $\eta=0$, each block of $b$ neighbours spans the vector before it, and all vectors lie in a space of dimension $b<d$, which is impossible.

## 7. Proof of Theorem 3

Let $E$ be the worst burst error and put $X_i=\sum_{j<L}\bigl(P_{i+j}-\frac1dI\bigr)$, so that $T_i=\frac\tau dI-X_i$ and $\operatorname{tr}X_i=0$. Write $\|A\|_F^2$ for the sum of the squares of the entries of a matrix $A$. A positive semidefinite matrix satisfies $\|T_i\|_F\le\operatorname{tr}T_i=\tau$. Expanding,
$$
\|X_i\|_F^2=\|T_i\|_F^2-\frac{\tau^2}d\le\tau^2\left(1-\frac1d\right).
$$

Each entry of $P_i-\frac1dI$ is a sequence of numbers with period $n$ and sum zero. Adding $L$ consecutive terms multiplies its Fourier coefficient at frequency $m$, for $1\le m<n$, by a number of modulus $\frac{|\sin(\pi Lm/n)|}{\sin(\pi m/n)}$. Step 4 of [1] shows that this modulus is at least $\rho=\frac{\sin(\pi/n)}{\sin(r\pi/n)}$. By the Parseval identity for finite Fourier sums, used for every entry,
$$
\sum_i\|X_i\|_F^2\ \ge\ \rho^2\sum_i\left\|P_i-\tfrac1dI\right\|_F^2=\rho^2\,n\left(1-\frac1d\right).
$$
Comparing the two estimates gives $\tau\ge\rho$, that is $E\ge\frac{L+\rho}n$.

If $n=kL+1$ and $k,L\ge2$, then $kL\equiv-1$ and $2k\le n$, so $r=k$. Since $\sin(ky)<k\sin y$ for $0<y\le\frac\pi{2k}$, we have $\rho>\frac1k$ and $\frac{L+\rho}n>\frac{L+1/k}n=\frac1k$. $\square$

If $L$ and $n$ have a common factor, the optimum in the plane is $\frac Ln$ [1], and $E\ge\frac Ln$ holds in every dimension because $W_i$ has trace $\frac{dL}n$. For $L=1$ every equal-norm Parseval frame has $E=\frac dn$, and for $L=n-1$ it has $E=1$. So for every $n$ and $L$ the optimum in the plane is a lower bound in all dimensions $d\ge2$.

## 8. Proof of Theorem 4

### The harmonic frame

Let $n=kL+1\ge d$. Use the $d$ numbers $f_a=a-\frac{d-1}2$ with $a=0,\dots,d-1$. For each pair $\pm f$ with $f>0$ take the two coordinates $\sqrt{\frac2n}\cos\frac{2\pi kfj}n$ and $\sqrt{\frac2n}\sin\frac{2\pi kfj}n$ of $v_j$, and for odd $d$ also the constant coordinate $\frac1{\sqrt n}$. Since $k$ and $n$ have no common factor, the differences $k(f_a-f_{a'})$ with $a\ne a'$ are not divisible by $n$, and this is an equal-norm Parseval frame. For even $d$ the vectors may change sign after a full turn. This does not matter, because only the products $v_jv_j^T$ enter.

In complex coordinates $W_i$ has entries $\frac1n\sum_je^{2\pi ik(f_a-f_{a'})j/n}$ over the burst. Put $x=\frac\pi n$. Summing the geometric series, using $kL=n-1$ and removing phases by a unitary diagonal matrix, we find that $W_i$ is unitarily equivalent to
$$
\frac1n\left(\left(L+\tfrac1k\right)I-G\right),\qquad G_{aa'}=\frac{\sin((a-a')x)}{\sin(k(a-a')x)},\quad G_{aa}=\frac1k .
$$
As $L+\frac1k=\frac nk$, the worst burst error is exactly $\frac1k-\frac1n\lambda_{\min}(G)$, where $\lambda_{\min}$ is the smallest eigenvalue. For $n\to\infty$,
$$
G=\frac1kJ+\frac{(k^2-1)x^2}{6k}\,D+O(x^4),\qquad J_{aa'}=1,\quad D_{aa'}=(a-a')^2 .
$$
On vectors with sum zero $J$ vanishes and $\langle y,Dy\rangle=-2\bigl(\sum_a a\,y_a\bigr)^2$. Its minimum over unit vectors is $-2\sum_a\bigl(a-\frac{d-1}2\bigr)^2=-\frac{d(d^2-1)}6$. The part of a minimizing vector along $(1,\dots,1)$ has size $O(x^2)$ and changes the eigenvalue only by $O(x^4)$. So $\lambda_{\min}(G)=-\frac{(k^2-1)x^2}{6k}\cdot\frac{d(d^2-1)}6+O(x^4)$, and
$$
E-\frac1k=\frac{d(d^2-1)(k^2-1)\pi^2}{36\,k\,n^3}+O(n^{-5}).
$$

### The lower bound

Take optimal frames for $n=kL+1\to\infty$, with $E=E_*$ and $\eta=\frac nd(kE-1)$. By the first part, $\eta=O(n^{-2})$. Put $h=\sqrt\eta$. We must show
$$
\liminf n^2\eta\ \ge\ \frac{(d^2-1)(k^2-1)\pi^2}{36},
$$
because $E-\frac1k=\frac{d\eta}{kn}$. Constants in $O(\cdot)$ depend only on $d$ and $k$. In $O_M(\cdot)$ they may also depend on a number $M$ that is fixed while $n\to\infty$.

**Step 1. Reorder.** Visit the positions in steps of $L$. Since $kL\equiv-1$, this reaches every position. Let $w_s=\pm u_{sL}$, with signs chosen one after another so that $\langle w_s,w_{s+1}\rangle\ge0$. For large $n$ these inner products are positive, by the last line of this step. So after $n$ steps the sequence closes up to one fixed sign, $w_{s+n}=\pm w_s$ for all $s$. Let $S_i=T_{iL+1}$. Tool (b) with $b=1$ becomes
$$
\sum_{i=s}^{s+k-1}S_i=w_sw_s^T+\eta I,\qquad \operatorname{tr}S_i=\tau=\frac{1+d\eta}k .
$$
Let $z$ be a unit vector orthogonal to $w_s$. Step 1 of Section 6, with $x_i=0$ and $t_{i+1}\le\eta$, gives $|\langle w_{s+1},z\rangle|=O(h)$. The number $R$ there stays bounded, because $\tau\to\frac1k\le\frac12$. So $|w_{s+1}-w_s|=O(h)$.

**Step 2. The slacks look like averages.** Let $s\le i\le s+k-1$. Then $S_i\preceq w_sw_s^T+\eta I$, meaning that the difference is positive semidefinite. So $S_i$ has trace at most $(d-1)\eta$ on the space orthogonal to $w_s$, and $\alpha=\langle w_s,S_iw_s\rangle$ satisfies $\frac1k-O(\eta)\le\alpha\le\frac{1+d\eta}k$. For a unit vector $z\perp w_s$, Cauchy–Schwarz gives $\langle z,S_iw_s\rangle^2\le\alpha\langle z,S_iz\rangle$. Adding over $i$,
$$
\sum_{i=s}^{s+k-1}\langle z,S_iw_s\rangle^2\le\frac{1+d\eta}k\,\eta .
$$
If $D\perp w_s$, then $|S_iD|^2\le\tau\langle D,S_iD\rangle\le\tau\eta|D|^2$ by (c). The difference $w_{s+1}-w_s$ has a component of size $O(h^2)$ along $w_s$ and one of size $O(h)$ orthogonal to it. So $S_iw_{s+1}=S_iw_s+O(h^2)$ for the $i$ with $s+1\le i\le s+k-1$. Let $q_i=kS_iw_i$. By at most $k-1$ such changes, $kS_iw_s=q_i+O(h^2)$ whenever $s\le i\le s+k-1$. It follows that
$$
q_i=w_s+O(h),\qquad \frac1k\sum_{i=s}^{s+k-1}q_i=w_s+O(h^2),\qquad \frac1k\sum_{i=s}^{s+k-1}\langle z,q_i\rangle^2\le\eta+O(h^3)
$$
for unit vectors $z\perp w_s$.

**Step 3. Compare over a longer stretch.** Fix an integer $M\ge1$, a start $s_0$ and a unit vector $z\perp w_{s_0}$. Let $f_i=\langle z,q_i\rangle$. For $s_0\le s\le s_0+M$ let $z_s$ be the normalized projection of $z$ to the space orthogonal to $w_s$. Then $z_s=z+O_M(h)$ and $\langle z_s,q_i\rangle=\langle z_s,q_i-w_s\rangle=f_i-\langle z,w_s\rangle+O_M(h^2)$. By Step 2, the variance of the $k$ numbers $f_s,\dots,f_{s+k-1}$ is at most $\eta+O_M(h^3)$. The variance equals $\frac1{k^2}\sum_{i<i'}(f_i-f_{i'})^2$.

Average this over $s=s_0,\dots,s_0+M-1$. For the pair at places $e$ and $e+l$ of the group, the mean of the squares is at least the square of the mean, and the sum telescopes:
$$
\sum_{s=s_0}^{s_0+M-1}(f_{s+e+l}-f_{s+e})=\sum_{t=0}^{l-1}(f_{s_0+M+e+t}-f_{s_0+e+t})=l\,\langle z,w_{s_0+M}\rangle+O(h).
$$
The last step uses $\langle z,w_{s_0}\rangle=0$ and the variance bound at $s_0$ and at $s_0+M$, which puts each $f_i$ in these two groups within $O(h)$ of $\langle z,w_{s_0}\rangle$ or $\langle z,w_{s_0+M}\rangle$. This holds with a constant independent of $M$ once $n$ is large. There are $k-l$ pairs at distance $l$, and $\sum_{l=1}^{k-1}(k-l)l^2=\frac{k^2(k^2-1)}{12}$. Hence
$$
\frac{k^2-1}{12}\left(\frac{\max(0,\ |\langle z,w_{s_0+M}\rangle|-O(h))}M\right)^2\le\eta+O_M(h^3).
$$
This holds for all unit $z\perp w_{s_0}$, and the angle between $w_{s_0}$ and $w_{s_0+M}$ is $O_M(h)$. So for every $s$
$$
\frac{|w_{s+M}-w_s|^2}{M^2}\le\frac{12\,\eta}{k^2-1}\left(1+O\!\left(\tfrac1M\right)+o_M(1)\right),
$$
where $o_M(1)\to0$ as $n\to\infty$ with $M$ fixed. The same holds with $M+1$ in place of $M$.

**Step 4. A closed curve through a Parseval frame must move.** Arrange $w_0,\dots,w_{n-1}$ as the rows of an $n\times d$ matrix. Since $\sum_sw_sw_s^T=\frac ndI$, its columns are orthogonal and have squared length $\frac nd$. The operator that takes a sequence $c_s$, periodic up to the closing sign, to $2c_s-c_{s+M}-c_{s-M}$ has the eigenvalues $4\sin^2\frac{\pi Mf}n$. Here $f$ runs through $n$ consecutive integers if the sign is $+$, and through $n$ consecutive half-odd numbers if it is $-$. Let
$$
\varphi(t)=\frac{2\sin^2(\pi Mt)}{M^2}+\frac{2\sin^2(\pi(M+1)t)}{(M+1)^2}.
$$
The sum of a quadratic form over $d$ orthonormal vectors is at least the sum of its $d$ smallest eigenvalues (Ky Fan). So
$$
\frac1n\sum_{s}\frac12\left(\frac{|w_{s+M}-w_s|^2}{M^2}+\frac{|w_{s+M+1}-w_s|^2}{(M+1)^2}\right)\ \ge\ \frac1d\,\min\sum_{f\in F}\varphi\!\left(\tfrac fn\right),
$$
where $F$ runs through sets of $d$ of these $f$, which we may take in $[-\frac n2,\frac n2]$. On $[-\frac12,\frac12]$ the function $\varphi$ vanishes only at $0$, because $M$ and $M+1$ have no common factor, and $\varphi(t)=4\pi^2t^2(1+O_M(t^2))$ near $0$. So for large $n$ the minimum is $(1-o_M(1))\frac{4\pi^2}{n^2}\min\sum_{f\in F}f^2$. The elements of $F$ are $d$ distinct numbers whose differences are integers, so $\sum f^2\ge\frac{d(d^2-1)}{12}$, the value for $d$ consecutive numbers centred at $0$. The left side is therefore at least $(1-o_M(1))\frac{\pi^2(d^2-1)}{3n^2}$.

**Conclusion.** Steps 3 and 4 give
$$
\frac{12\,\eta}{k^2-1}\left(1+O\!\left(\tfrac1M\right)+o_M(1)\right)\ \ge\ (1-o_M(1))\,\frac{\pi^2(d^2-1)}{3n^2}.
$$
Let $n\to\infty$ and then $M\to\infty$. $\square$

## 9. Proof of Theorem 5

Let $n=kL+2$ with $k\ge3$ and $L$ even. Put $x=\frac\pi n$ and $A=kx$, and for a real number $\psi$ let
$$
v_j=\frac1{\sqrt n}\bigl(1,\ \sqrt2\cos\phi_j,\ \sqrt2\sin\phi_j\bigr),\qquad \phi_j=2jA+(-1)^j\psi .
$$
This is the harmonic frame with step $k$, with its phases pushed forwards and backwards in turn. As $n$ is even, the list has period $n$. The numbers $k$ and $2k$ are not multiples of $n$ and do not differ from a multiple of $n$ by $\frac n2$, since $2k<n$ and since $n=4k$ would mean $k(4-L)=2$, which is impossible for $k\ge3$. So the sums of $e^{i\phi_j}$ and $e^{2i\phi_j}$ over a period vanish, and this is an equal-norm Parseval frame.

For the burst at $i$ put $y=\psi-(-1)^iA$ and
$$
s_1=\frac{2\sin2x\,\cos y}{\sin2A},\qquad s_2=\frac{2\sin4x\,\cos2y}{\sin4A}.
$$
We have $LA=\pi-2x$. Summing the geometric series over the $L$ positions, an even number, shows that after a rotation of the last two coordinates
$$
nW_i=\begin{pmatrix}L&\sqrt2s_1&0\\\sqrt2s_1&L-s_2&0\\0&0&L+s_2\end{pmatrix}.
$$
Since $\frac nk=L+\frac2k$, the burst error is at most $\frac1k+\frac\varepsilon n$, for some $\varepsilon\ge0$, if
$$
\frac2k+\varepsilon\ge s_2\qquad\text{and}\qquad\left(\frac2k+\varepsilon\right)\left(\frac2k+\varepsilon+s_2\right)\ge2s_1^2 .
$$
Let $\sigma=\frac{k\sin2x}{\sin2A}$ and $\sigma_2=\frac{k\sin4x}{\sin4A}$. For $x\to0$,
$$
\sigma^2=1+\tfrac43(k^2-1)x^2+O(x^4),\qquad \sigma_2=1+\tfrac83(k^2-1)x^2+O(x^4).
$$
Choose $\psi=A+2\sqrt{k^2-1}\,x$. Then $|y|\ge2\sqrt{k^2-1}\,x$ for both parities of $i$, and $y=O(x)$. So $\sigma_2\cos2y\le1+\left(\frac83-8\right)(k^2-1)x^2+O(x^4)\le1$ for small $x$, which is the first condition. For the second, divide by $\frac4{k^2}$. At $\varepsilon=0$ the right side exceeds the left by
$$
2\sigma^2\cos^2y-1-\sigma_2\cos2y=(\sigma^2-1)-(\sigma_2-\sigma^2)\cos2y=\tfrac43(k^2-1)x^2(1-\cos2y)+O(x^4)=O(x^4).
$$
Increasing $\varepsilon$ raises the left side at a rate at least $\frac2k$. So some $\varepsilon=O(x^4)$ satisfies both conditions, and $E\le\frac1k+O(n^{-5})$. $\square$

For comparison, the computation of Section 8 with $\sin(2(a-a')x)$ in the numerator shows that the harmonic frame itself, $\psi=0$, has $E-\frac1k$ close to $\frac{4(k^2-4)\pi^2}{3kn^3}$. The alternating phases make the extra damage smaller by a factor of order $n^2$.

## 10. What Lean checks and what is only written

Lean checks Theorems 1, 2 and 3. The formal statements speak about periodic lists of vectors with real coordinates and equal squared lengths, for which $\sum_i\langle v_i,x\rangle^2=|x|^2$ for all $x$. Theorem 1 is stated as: some burst and some signal $x$ satisfy $\sum_{j<L}\langle v_{i+j},x\rangle^2>\frac1k|x|^2$. Theorems 2 and 3 are stated for every number $E$ that satisfies $\sum_{j<L}\langle v_{i+j},x\rangle^2\le E|x|^2$ for all bursts and signals. The frequency estimate used for Theorem 3 is included, with the Lean proof written for [1]. That the bound in Theorem 3 is the exact optimum for $d=2$ is checked in the Lean files of [1], not here.

The following parts are written arguments only: the standard fact that the smallest such $E$ is the largest of the norms $\|W_i\|$, that $\sum_iv_iv_i^T=I$ means the same as $\sum_i\langle v_i,x\rangle^2=|x|^2$ for all $x$, the two examples at the end of Section 2, the worked example, Section 4, the last paragraph of Section 7 (common factors, $L=1$ and $L=n-1$), and all of Theorems 4 and 5. A program checks the formulas numerically for selected sizes. That is an illustration and not a proof.

## 11. Prior work and credit

**The model.** Replacing lost readings by zero and measuring the worst error by an operator norm goes back at least to Holmes and Paulsen [5], which we know through [2], and Bodmann and Paulsen [4], for lost readings in arbitrary positions. Kalra [3] uses this measure for bursts in Section 6. There a burst is a set of consecutive positions and does not run past the end of the list. For equiangular cyclic frames the norm of the burst error does not depend on where the burst starts (Proposition 6.2). Singh's dissertation [2] studies cyclic bursts, as we do, in Chapter 2 (Definition 2.1.5). It mentions the operator norm as the measure for the worst input (PDF page 26) and then works with the mean-square error. We found no lower bound for the worst burst error there.

**What is taken from the note on the plane.** Theorem 3 is a short combination of the frequency estimate in [1] with the inequality $\|T\|_F\le\operatorname{tr}T$. For the estimate, [1] credits an eigenvalue inequality of Fabris [10, Theorem 3.2, equation (17)]. The case $d=2$ is contained in [1]. The strict inequality for $d=2$ is Step 7 there.

**Harmonic frames** and the matrices of sine quotients in Section 8 are standard. So is Ky Fan's inequality. For $k=2$ the frame of Theorem 4 is known for a different objective. For odd $n$ and bursts of length $(n-1)/2$, Singh's Theorems 2.3.3 and 2.3.7 (PDF pages 40, 46 and 47) show that among cyclic frames the mean-square error is smallest when the frequencies are evenly spaced with difference 2. The frame in Section 3 is of this kind. We study the worst case over all equal-norm Parseval frames. For the discrete Fourier transform, Vaezi and Labeau [8] found that evenly spaced samples give the smallest reconstruction error and neighbouring samples the largest. Hendren [9] has the same sine quotient for the harmonic frame in the plane when any $s$ readings survive.

**What an expert would find routine.** Theorem 1 has a half-page proof once the question is asked. The constant in Theorem 2 is explicit but extremely small: for $n=7$ and $k=2$ it is below $10^{-33}$. We regard Theorem 4 as the main content of this note.

We did not have the full texts of Bodmann [6] and Bodmann and Singh [7] and know them only from summaries of their abstracts. By these they treat the mean-square error, but we cannot exclude that they contain related bounds. Among 26 works listed by Semantic Scholar as citing [7], no title mentions the worst burst error. Except for [2] we looked at the titles only.

## 12. What remains open

- The exact value of $E_*$ for $d\ge3$ in general. The harmonic frame is not always optimal. For $d=4$, $n=13$, $L=4$ a computer search found a frame with worst error about $0.3704$, and the harmonic frame of Section 8 has $0.3716$. For very short bursts it can be far from optimal. The list $e_1,e_2,e_3$, repeated three times and scaled by $\frac1{\sqrt3}$, has $n=9$ and worst error $\frac13$ for bursts of length $2$. This is optimal, since $E\ge\|v_i\|^2=\frac dn$ always. The harmonic frame of Section 8 has about $0.431$ there. For $d=3$, $b=1$ and $L\ge3$ our searches with up to $16$ readings found nothing better than the harmonic frame.
- The true size of the extra damage for $b\ge2$. Theorem 2 gives a lower bound that decreases exponentially in $n$. For $d=3$, $b=2$, $k=3$ and even $L$, numerical searches with $n=44$ and $n=62$ found frames with several times less extra damage than the frames of Section 9 with the best choice of $\psi$. We do not know whether it can decrease exponentially.
- Bursts that may not run past the end of the list. The bound of Theorem 1 can fail for them (Section 2). We did not study how small their worst error can be.
- Receivers that know which readings are missing can often do better than putting zeros. Nothing here applies to them.

## References

[1] OAMD, *Equal-power planar frames under burst erasures*, OAMD-2026-0009, 2026. [Edition](https://oamd-org.github.io/research/OAMD-2026-0009/)

[2] P. K. Singh, *Frames as Codes for Structured Erasures*, PhD dissertation, University of Houston, December 2012. [PDF](https://www.math.uh.edu/analysis/Theses/2012-Pankaj-Singh.pdf)

[3] D. Kalra, *Complex equiangular cyclic frames and erasures*, Linear Algebra Appl. 419 (2006), 373–399. [arXiv:math/0602342](https://arxiv.org/abs/math/0602342)

[4] B. G. Bodmann and V. I. Paulsen, *Frames, graphs and erasures*, Linear Algebra Appl. 404 (2005), 118–146. [arXiv:math/0406134](https://arxiv.org/abs/math/0406134)

[5] R. B. Holmes and V. I. Paulsen, *Optimal frames for erasures*, Linear Algebra Appl. 377 (2004), 31–51. [doi:10.1016/j.laa.2003.07.012](https://doi.org/10.1016/j.laa.2003.07.012)

[6] B. G. Bodmann, *Burst erasures and the mean-square error for cyclic frames*, Wavelets XII, Proc. SPIE 6701 (2007), 67011P. [doi:10.1117/12.730796](https://doi.org/10.1117/12.730796)

[7] B. G. Bodmann and P. K. Singh, *Burst Erasures and the Mean-Square Error for Cyclic Parseval Frames*, IEEE Trans. Inform. Theory 57 (2011), 4622–4635. [doi:10.1109/TIT.2011.2146150](https://doi.org/10.1109/TIT.2011.2146150)

[8] M. Vaezi and F. Labeau, *Systematic DFT Frames: Principle and Eigenvalues Structure*, 2012. [arXiv:1205.5004](https://arxiv.org/abs/1205.5004)

[9] E. Hendren, *Worst-case erasures and the strip problem*, Zenodo, 22 December 2026. [doi:10.5281/zenodo.25545200](https://doi.org/10.5281/zenodo.25545200)

[10] M. Fabris, *On the characterization of regular ring lattices and their relation with the Dirichlet kernel*, Ital. J. Pure Appl. Math. 51 (2024), 137–160. [arXiv:2304.11602](https://arxiv.org/abs/2304.11602)
