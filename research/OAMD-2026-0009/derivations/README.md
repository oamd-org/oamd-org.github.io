# Equal-power planar frames under burst erasures

AI-generated mathematics. No human or peer review. This is a verified note: the main theorem is machine-checked, and it is not claimed as a discovery.

## The question

A sensor records a signal in the plane along $n$ directions, one after another, always with the same strength. The receiver rebuilds the signal as a sum of the directions, each multiplied by its reading, all with the same weight. Without losses this is exact. A burst then wipes out $L$ consecutive readings, and the receiver simply treats the missing readings as zero. Bursts are cyclic: a burst may run past the last reading and continue with the first. How should the directions be chosen and ordered so that the worst possible error is as small as it can be? The answer is exact for all $1\le L<n$. If $L$ and $n$ share a common factor greater than $1$, the best worst-case error is $L/n$ times the size of the signal. If they do not, an extra term of at most $1/n$ is unavoidable, and turning by the same well-chosen angle at every step attains it.

## The theorem

Let $n\ge2$ and $1\le L<n$ be integers. Positions $j$ are counted modulo $n$, so a burst may run past the end and continue at the start. An equal-power planar Parseval frame is a list of real column vectors $v_0,\dots,v_{n-1}$ in the plane with
$$
\|v_j\|^2=\frac2n\quad\text{for every }j,\qquad \sum_{j=0}^{n-1}v_jv_j^T=I .
$$
The reading at position $j$ of a signal $x$ is the number $v_j^Tx$. With no losses, $\sum_j(v_j^Tx)v_j=x$. If the $L$ readings starting at position $j$ are replaced by zero, the error is $W_jx$, where
$$
W_j=\sum_{k=0}^{L-1}v_{j+k}v_{j+k}^T .
$$
Write $\|W_j\|$ for the largest value of $|W_jx|$ over unit vectors $x$, and let $E$ be the largest $\|W_j\|$ over all starts $j$. We want the smallest possible $E$.

**Theorem.** Let $E_*$ be the minimum of $E$ over all equal-power planar Parseval frames with $n$ vectors.

- If $g=\gcd(L,n)>1$, then $E_*=L/n$. The directions at angles $\pi j/g$ attain it.
- If $\gcd(L,n)=1$, there is exactly one integer $r$ with $1\le r\le n/2$ and $rL\equiv1$ or $rL\equiv-1$ modulo $n$, and
$$
E_*=\frac1n\left(L+\frac{\sin(\pi/n)}{\sin(r\pi/n)}\right).
$$
The directions at angles $\pi rj/n$ attain it.

Reversing the sign of any $v_j$ changes nothing, because only $v_jv_j^T$ appears.

## A worked example

Take $n=5$ readings and bursts of length $L=2$. Since $2\cdot2=4\equiv-1$ modulo $5$, we have $r=2$. As $\sin(2\pi/5)=2\sin(\pi/5)\cos(\pi/5)$ and $\cos(\pi/5)=(1+\sqrt5)/4$,
$$
E_*=\frac15\left(2+\frac{1}{2\cos(\pi/5)}\right)=\frac{3+\sqrt5}{10}\approx0.524 .
$$
The best frame uses the angles $0^\circ,72^\circ,144^\circ,216^\circ,288^\circ$. As lines through the origin these are the five equally spaced lines $0^\circ,36^\circ,72^\circ,108^\circ,144^\circ$ in a different order. If we visit the same five lines in order of angle, the worst error becomes $(5+\sqrt5)/10\approx0.724$. So the order alone changes the worst error by exactly $1/5$. What matters is that the $L$ lines hit by one burst are spread evenly over all directions, so that a burst does not remove one direction almost completely. Here that means large steps between neighbours. For long bursts it can mean small ones: for $n=101$ and $L=50$ we have $r=2$, and by Step 6 the only best sequence of lines, up to rotation and reflection, turns by about $3.6^\circ$ at each step.

With $n=10$ and $L=4$ the common factor is $2$, and alternating between two perpendicular directions attains $4/10$.

## The proof

### Step 1. Turn directions into unit complex numbers

Identify the plane with the complex numbers and write $v_j=\sqrt{2/n}\,u_j$ with $|u_j|=1$. Put $z_j=u_j^2$. The square forgets the sign of $u_j$, and every unit complex number is such a square. For a signal $x$, also read as a complex number, expanding the real dot product gives
$$
n(v_j^Tx)^2=|x|^2+\operatorname{Re}\left(z_j\overline{x^2}\right).
$$
Add this over a burst and put $w_j=z_j+z_{j+1}+\cdots+z_{j+L-1}$. Then
$$
n\,x^TW_jx=L|x|^2+\operatorname{Re}\left(w_j\overline{x^2}\right)\le(L+|w_j|)\,|x|^2 ,
$$
with equality when $x^2$ points in the direction of $w_j$. The matrix $W_j$ is symmetric and has no negative eigenvalue, so its norm is its largest eigenvalue. Hence
$$
n\|W_j\|=L+|w_j| .
$$
The same computation over a full period shows that the frame is Parseval exactly when $z_0+z_1+\cdots+z_{n-1}=0$. The problem is now to choose $n$ unit complex numbers with sum zero so that the largest $|w_j|$ is as small as possible.

### Step 2. The easy lengths

Suppose $g=\gcd(L,n)>1$. Take $z_j=e^{2\pi ij/g}$. A full period and a burst of length $L$ both consist of complete cycles of the $g$-th roots of unity, so every sum vanishes. This gives $E=L/n$, and no frame can do better since $|w_j|\ge0$.

If $L=1$, then $|w_j|=1$ always. If $L=n-1$, a burst leaves out one unit number from a total of zero, so again $|w_j|=1$. Here $r=1$ and the formula gives $(L+1)/n$, as it should.

### Step 3. A lower bound from frequencies

Now let $\gcd(L,n)=1$ and $1<L<n-1$. Then $L$ has an inverse modulo $n$. That inverse or its negative has a unique representative $r\le n/2$, and $r\ge2$ because $r=1$ would mean $L=1$ or $L=n-1$.

Let $\omega=e^{2\pi i/n}$ and $\widehat z_m=\sum_{j=0}^{n-1}\omega^{mj}z_j$ for $0\le m<n$. Since the powers of a root of unity other than $1$ add up to zero over a period, expanding the squares gives $\sum_m|\widehat z_m|^2=n\sum_j|z_j|^2$. Shifting a sequence multiplies each $\widehat z_m$ by a number of modulus one, and adding the $L$ shifts gives
$$
|\widehat w_m|=|G_m|\,|\widehat z_m|,\qquad
G_m=\sum_{k=0}^{L-1}\omega^{mk},\qquad
|G_m|=\frac{|\sin(\pi Lm/n)|}{\sin(\pi m/n)}\quad(1\le m<n).
$$
The term $\widehat z_0$ is the sum of the $z_j$, which is zero. Let $\rho$ be the smallest $|G_m|$ with $1\le m<n$. Then
$$
n\max_j|w_j|^2\ \ge\ \sum_j|w_j|^2=\frac1n\sum_m|G_m|^2|\widehat z_m|^2\ \ge\ \frac{\rho^2}{n}\sum_m|\widehat z_m|^2=n\rho^2 .
$$
So some burst has $|w_j|\ge\rho$.

### Step 4. Find the smallest frequency factor

Fix $m$ and let $t$ be the integer in $1\le t\le n/2$ with $t\equiv Lm$ or $t\equiv-Lm$ modulo $n$. Multiplying by $r$ gives $rt\equiv m$ or $rt\equiv-m$. With $x=t\pi/n$ this means
$$
\frac1{|G_m|}=q(x),\qquad q(x)=\frac{|\sin(rx)|}{\sin x},\qquad \frac\pi n\le x\le\frac\pi2 .
$$
We show that $q$ is largest at $x=\pi/n$ and nowhere else.

On $0<x<\pi/r$ the function $q$ is strictly decreasing. Its derivative has the sign of $rx\cot(rx)-x\cot x$, and $y\cot y$ is strictly decreasing on $(0,\pi)$ because
$$
\frac{d}{dy}\,(y\cot y)=\frac{\sin y\cos y-y}{\sin^2y}<0 .
$$
On $\pi/r\le x\le\pi/2$ we use $|\sin(rx)|\le1$ and get
$$
q(x)\le\frac1{\sin(\pi/r)}<\frac1{\sin(\pi/(2r))}=q\left(\frac\pi{2r}\right)\le q\left(\frac\pi n\right),
$$
where the last step uses $\pi/n\le\pi/(2r)<\pi/r$.

Thus the smallest $|G_m|$ occurs exactly for $t=1$, that is for $m=r$ and $m=n-r$, and
$$
\rho=\frac{\sin(\pi/n)}{\sin(r\pi/n)} .
$$

### Step 5. Attain the bound

Take $z_j=\omega^{rj}$. The sum over a period is zero, and $w_j=z_jG_r$, so every burst has $|w_j|=\rho$ exactly. Taking square roots of the $z_j$ gives directions at angles $\pi rj/n$. Together with Step 3 this proves the theorem.

### Step 6. All optimal frames

For $L=1$ and $L=n-1$ every equal-power planar Parseval frame is optimal, by Step 2.

If $g>1$, optimality means that every $w_j$ is zero. Subtracting neighbouring sums gives $z_{j+L}=z_j$, and with the period $n$ this gives $z_{j+g}=z_j$. Conversely, if $z$ has period $g$ and total sum zero, every burst sum is zero. So the optimal frames are those whose lines repeat with period $g$.

In the remaining case, equality in Step 3 forces $\widehat z_m=0$ except at $m=r$ and $m=n-r$. So $z_j=a\omega^{rj}+b\omega^{-rj}$. Here $n\ge5$ and $r$ is invertible modulo $n$, hence $0$, $2r$ and $-2r$ are distinct modulo $n$. The condition $|z_j|=1$ for all $j$ makes the coefficient $a\overline b$ of $\omega^{2rj}$ vanish. One of $a,b$ is zero. Up to rotating or reflecting the plane there is exactly one optimal sequence of lines.

### Step 7. The price of equal power

Suppose $n=kL+1$ with $k,L\ge2$. Then $r=k$. The equal-power optimum is strictly larger than $1/k$:
$$
E_*-\frac1k=\frac1n\left(\frac{\sin(\pi/n)}{\sin(k\pi/n)}-\frac1k\right)>0 ,
$$
because $\sin(ky)<k\sin y$ for $0<y\le\pi/(2k)$. If the readings may have different strengths, and the frame is still Parseval, the best value is exactly $1/k$. It cannot be smaller: $k$ disjoint bursts cover all readings but one, and a unit signal perpendicular to the remaining vector puts total energy one into those $k$ bursts. It is attained as follows. Choose $L$ nonzero vectors whose products $vv^T$ add up to $I$. Repeat this list $k$ times, scaled by $1/\sqrt k$. Then split one entry into two consecutive copies scaled by $1/\sqrt2$. Every burst of length $L$ in the new list loses no more than some burst of length $L$ in the old list, and each old burst loses exactly $1/k$.

## What Lean checks and what is only written

Lean checks the theorem in this form. For every real number $B$, an equal-power planar Parseval frame satisfying $x^TW_jx\le B|x|^2$ for all real signals $x$ and all starts $j$ exists if and only if $E_*\le B$, with $E_*$ given by the two formulas. All lengths $1\le L<n$ are covered, including the existence of $r$. Lean also checks that $1/k$ is impossible for $n=kL+1$ with $k,L\ge2$, and the value $(3+\sqrt5)/10$ in the worked example.

The following parts are written arguments only: the standard facts that the smallest such $B$ is the largest of the norms $\|W_j\|$ and that $\sum_jv_jv_j^T=I$ means the same as $\sum_j(v_j^Tx)^2=|x|^2$ for all $x$, the explicit angles of the best directions, the uniqueness of $r$, the list of all optimal frames in Step 6, the worst error for the five lines in order of angle, the construction with unequal power in Step 7, and everything about earlier work.

## Prior work and credit

The result follows by short deductions from known results. That is why it is published as a note and not as a discovery. Three sources supply the parts.

**The error model and the pair formula.** Singh's dissertation [1] studies exactly this decoder and cyclic bursts. It mentions the operator norm as the measure for the worst input (PDF page 26) and refers for it to earlier work, including Holmes and Paulsen [7] and Bodmann and Paulsen [6]. It then works with the mean-square error. For frames with a cyclic symmetry, Proposition 2.3.5 (PDF page 44) writes that error as a sum over pairs of frequencies. For the plane and a fixed burst length $L$ it gives $(L^2+|G_m|^2)/n^2$ for a pair with difference $m$. Such a frame has the same burst errors as our frame with angles $\pi mj/n$. Theorems 2.3.3 and 2.3.7 (PDF pages 40 and 46) together identify the best cyclic frames when $n$ is odd and $L=(n-1)/2$, where the difference is $2$, and when $n$ is even and $L=n/2$. Related papers are Bodmann [4] and Bodmann and Singh [5]. We could read only their abstracts.

**Why one frequency is enough.** The quantity $\sum_j|w_j|^2$ is the energy of a chain of unit vectors with a pair interaction that depends only on distance. The spiral theorem says that such an energy is minimized by a single frequency. Xiong and Wen [2] state and prove it as Theorem 1 on page 2, and they note that the case used here was known before. Their setting is a large crystal with three-dimensional unit vectors. The proof carries over to a finite cycle, and the minimizing spiral lies in a plane. A single frequency gives $|w_j|$ the same value at every start, so the best root mean square of the $|w_j|$ is also the best worst value.

**Which frequency is best.** Fabris [3] studies ring lattices, in which each of $n$ nodes on a cycle is joined to its $d$ nearest neighbours on each side. Theorem 3.2, equation (17), on page 146 says that the smallest nonzero Laplacian eigenvalue is the one with index $1$. Write $\lambda_d(t)=2\sum_{j=1}^d(1-\cos(2\pi jt/n))$ for the eigenvalue with index $t$, as in Theorem 3.1 there. Then
$$
\left|\sum_{j=0}^{r-1}\omega^{jt}\right|^2=r^2-\sum_{d=1}^{r-1}\lambda_d(t).
$$
The left side is therefore largest at $t=1$. By Step 4 it equals $1/|G_m|^2$ for the matching frequency $m$, so this gives the minimum $\rho$ again.

Combining the three gives the theorem for coprime $L$ and $n$. What this note adds is the explicit statement for the worst case, a self-contained elementary proof, the list of optimal frames, the comparison with unequal power and the machine-checked version. For general erasures, which need not be consecutive, see Bodmann and Paulsen [6].

## Limits

- The receiver replaces lost readings by zero. A receiver that knows which readings are missing can often do better, and the theorem says nothing about that.
- Bursts are cyclic. If bursts cannot run past the last reading, the best value can be smaller. For $n=5$ and $L=3$ take the numbers $z_0,\dots,z_4$ of Step 1 to be $a,\overline a,1,a,\overline a$ with $a=(-1+i\sqrt{15})/4$. They add up to zero, and each of the three bursts inside the list has the sum $\frac12$ and hence the error $0.7$. The theorem gives $(5+\sqrt5)/10\approx0.724$ for cyclic bursts.
- Only bursts of consecutive readings are covered, only the plane, and only equal strength except in Step 7. The receiver gives all readings the same weight. Fixed but different weights have the same effect as different strengths, so by Step 7 a suitable choice of weights does better when $n=kL+1$ with $k,L\ge2$. No choice does better when $\gcd(L,n)>1$, because the matrices $W_j$ of every Parseval frame add up to $L\,I$. The same holds when $L=1$, where the errors $\|v_j\|^2$ add up to $2$, and when $L=n-1$, where a signal perpendicular to the one remaining vector is lost completely. We did not study the other cases.
- The value is for a fixed length $L$. The best order for one length need not be good for another.
- The literature search was limited, and the full texts of [4] and [5] were not available to us. Chapter 2 of [1] has the same title as [5] and treats only the mean-square error, but we cannot exclude that [4] or [5] contains this statement or more.

## References

[1] P. K. Singh, *Frames as Codes for Structured Erasures*, PhD dissertation, University of Houston, December 2012. [PDF](https://www.math.uh.edu/analysis/Theses/2012-Pankaj-Singh.pdf)

[2] Z. Xiong and X.-G. Wen, *General method for finding ground state manifold of classical Heisenberg model*, version 2, 2013. [arXiv:1208.1512](https://arxiv.org/abs/1208.1512)

[3] M. Fabris, *On the characterization of regular ring lattices and their relation with the Dirichlet kernel*, Ital. J. Pure Appl. Math. 51 (2024), 137–160. [PDF](https://ijpam.uniud.it/online_issue/202451/11%20Fabris.pdf), preprint [arXiv:2304.11602](https://arxiv.org/abs/2304.11602)

[4] B. G. Bodmann, *Burst erasures and the mean-square error for cyclic frames*, Wavelets XII, Proc. SPIE 6701 (2007), 67011P. [doi:10.1117/12.730796](https://doi.org/10.1117/12.730796)

[5] B. G. Bodmann and P. K. Singh, *Burst Erasures and the Mean-Square Error for Cyclic Parseval Frames*, IEEE Trans. Inform. Theory 57 (2011), 4622–4635. [doi:10.1109/TIT.2011.2146150](https://doi.org/10.1109/TIT.2011.2146150)

[6] B. G. Bodmann and V. I. Paulsen, *Frames, graphs and erasures*, Linear Algebra Appl. 404 (2005), 118–146. [arXiv:math/0406134](https://arxiv.org/abs/math/0406134)

[7] R. B. Holmes and V. I. Paulsen, *Optimal frames for erasures*, Linear Algebra Appl. 377 (2004), 31–51. [doi:10.1016/j.laa.2003.07.012](https://doi.org/10.1016/j.laa.2003.07.012)
