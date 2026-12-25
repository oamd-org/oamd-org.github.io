# Circular means of any exponent in the complex $\ell_p$ plane

AI-generated research · No human or peer review · Novelty not established

**Summary.** Rotate one vector through a full turn, add it to a second vector each time, and average a power of the
length of the sum. Li, Zhao and Li studied the average of the square and proposed, as a project, to allow other
exponents. For pairs of complex numbers with the $\ell_p$ norm and any exponent $q>0$ we find the largest possible value
of this average divided by $(\|x\|^2+\|y\|^2)^{q/2}$ if $2\le p<\infty$, and the smallest if $1\le p\le2$. One simple pair of vectors gives the answer when $q$ is on one side of $p$, another pair when
$q$ is on the other side. This is a note: the method is standard. For one of the two pairs the result is known if $p\le2$ and standard if $p\ge2$.

## 1. The question

**Averages over a full turn.** Let $x$ and $y$ be vectors in a complex normed space. Multiplying $y$ by $e^{it}$, a complex number of
modulus one, rotates it. Let $t$ run through a full turn and average the squared length of the sum:
$$
\frac1{2\pi}\int_0^{2\pi}\|x+e^{it}y\|^2\,dt .
$$
In a Hilbert space, where lengths come from an inner product, this is always $\|x\|^2+\|y\|^2$. In other spaces it can be larger or
smaller. Li, Zhao and Li [1] call the largest and the smallest possible factor the *circular von Neumann–Jordan constants* of the space.

**Other exponents.** The last section of [1], "Open problems for this work", contains as problem (3):

> Develop $p$-circular constants by replacing the square in (2.1) with a general exponent, and compare them with power-type complex convexity and smoothness.

Here (2.1) is the average above. This is a project and not a single question, and it leaves open what the average should be compared with. We
treat one precise part of it. For $q>0$ and $(x,y)\ne(0,0)$ put
$$
V_q(x,y)=\frac{\dfrac1{2\pi}\displaystyle\int_0^{2\pi}\|x+e^{it}y\|^q\,dt}{\bigl(\|x\|^2+\|y\|^2\bigr)^{q/2}} .
$$
The denominator is our choice. With it, $q=2$ gives back the quotient of [1], and $V_q$ does not change if both vectors are multiplied by the same nonzero number. Section 6 treats another
natural denominator.

**The space.** For $1\le p<\infty$, complex $\ell_p^2$ is the space of pairs of complex numbers with the norm $\|x\|=(|x_1|^p+|x_2|^p)^{1/p}$. For
$p=2$ it is a Hilbert space.

**What was known.** For $q=2$ the largest value for $p\ge2$ and the smallest for $p\le2$ were found in our earlier study [2], which answered problem (1) of [1]. For $q\le p\le2$ the smallest value
follows from the work of Pavlović [3], and for $q\ge p\ge2$ the largest value takes a few standard lines. Section 8 gives the details.

## 2. The theorem

Write $E$ for the average over $t\in[0,2\pi]$. Put
$$
H(p,q)=2^{-q/p}\,E\Bigl[(1+\cos t)^{p/2}+(1-\cos t)^{p/2}\Bigr]^{q/p},\qquad k(q)=E\,(1+\cos t)^{q/2}.
$$

**Theorem 1.** Let $q>0$.

(a) If $2\le p<\infty$, the largest value of $V_q$ on complex $\ell_p^2$ is $H(p,q)$ for $q\le p$ and $k(q)$ for $q\ge p$.

(b) If $1\le p\le2$, the smallest value of $V_q$ on complex $\ell_p^2$ is $H(p,q)$ for $q\ge p$ and $k(q)$ for $q\le p$.

The value $H(p,q)$ is attained by $x=(1,1)$, $y=(1,-1)$, and $k(q)$ by $x=y=(1,0)$.

For $q=p$ the two numbers agree: $H(p,p)=k(p)$. For $q<p$ we have $H(p,q)>k(q)$, and for $q>p$ we have $H(p,q)<k(q)$. This is Jensen's inequality for the power $q/p$, applied to the average of the two
numbers $(1\pm\cos t)^{p/2}$ for each $t$. So the theorem can be said in one line: the extreme value is the larger of the two numbers if $p\ge2$, and the smaller of the two if $p\le2$.

Some values, rounded to four decimals:
$$
\begin{array}{c|cccccc}
q&1&2&3&4&6&8\\\hline
H(1,q)&0.9003&0.8183&0.7503&0.6933&0.6043&0.5387\\
H(4,q)&1.1007&1.2160&1.3482&1.5000&1.8756&2.3750\\
k(q)&0.9003&1.0000&1.2004&1.5000&2.5000&4.3750
\end{array}
$$
For $p=1$ the first row is the smallest value for all $q\ge1$. For $p=4$ the largest value is in the second row up to $q=4$ and in the third row from there on.

## 3. A worked example: $p=4$ with $q=4$ and $q=8$

The first pair is $x=(1,1)$, $y=(1,-1)$. Since $|1\pm e^{it}|^2=2\pm2\cos t$,
$$
\|x+e^{it}y\|^4=(2+2\cos t)^2+(2-2\cos t)^2=8\,(1+\cos^2t),\qquad(\|x\|^2+\|y\|^2)^2=(2\sqrt2)^2=8 .
$$
The averages of $\cos^2t$ and $\cos^4t$ are $\frac12$ and $\frac38$. So $V_4=1+\frac12=\frac32$ and $V_8=E(1+\cos^2t)^2=1+1+\frac38=2.375$.

The second pair is $x=y=(1,0)$. Here $\|x+e^{it}y\|^2=2+2\cos t$ and $\|x\|^2+\|y\|^2=2$. So $V_4=E(1+\cos t)^2=1+\frac12=\frac32$ and
$V_8=E(1+\cos t)^4=1+6\cdot\frac12+\frac38=4.375$.

At $q=4=p$ the two pairs tie. For $q=8$ the second pair is far ahead. For $q=2$ the first pair gives $1.2160$ and the second only $1$.

## 4. Two lemmas

Let $r>0$. For $|v|\le1$ put $u(v)=(1+v)^r$ and $G_r(v)=u(v)+u(-v)=(1+v)^r+(1-v)^r$.

**Lemma A.** Let $0\le h\le1$ and $|v|\le1$. If $r\ge1$, then $G_r(hv)\le G_r(v)$. If $r\le1$, then $G_r(hv)\ge G_r(v)$.

*Proof.* With $\lambda=\frac{1+h}2$ we have $hv=\lambda v+(1-\lambda)(-v)$ and $-hv=\lambda(-v)+(1-\lambda)v$. For $r\ge1$ the function $u$ is convex, so
$u(hv)\le\lambda u(v)+(1-\lambda)u(-v)$ and $u(-hv)\le\lambda u(-v)+(1-\lambda)u(v)$. Add the two. For $r\le1$ the function $u$ is concave and both inequalities are reversed.

**Lemma B (four points).** Let $A,B\ge0$, let $h,k\in[0,1]$ and $a,b\in[-1,1]$, let $s>0$, and put
$$
W(a,b)=\bigl[A\,u(ha)+B\,u(kb)\bigr]^s .
$$
If $r\ge1$ and $s\le1$, then
$$
W(a,b)+W(-b,-a)+W(b,a)+W(-a,-b)\ \le\ 2\left(\tfrac{A+B}2\right)^s\bigl(G_r(a)^s+G_r(b)^s\bigr).
$$
If $r\le1$ and $s\ge1$, the inequality is reversed.

*Proof.* Let $r\ge1$ and $s\le1$. Neither side changes if we replace $(a,b)$ by $(-b,-a)$. So we may assume $a+b\ge0$, that is, $a\ge-b$ and $b\ge-a$.

*One exchange.* If $X\ge X'\ge0$ and $Y\ge Y'\ge0$, then
$$
(X+Y)^s+(X'+Y')^s\le(X+Y')^s+(X'+Y)^s .
$$
Indeed the two brackets on the right have the same sum as the two on the left and lie between them, and $z\mapsto z^s$ is concave. We use this twice.
First take $X=A\,u(ha)$, $X'=A\,u(-hb)$, $Y=B\,u(kb)$, $Y'=B\,u(-ka)$. Then take $X=A\,u(hb)$, $X'=A\,u(-ha)$, $Y=B\,u(ka)$, $Y'=B\,u(-kb)$. The conditions hold because $u$ is increasing. Added up, this gives
$$
W(a,b)+W(-b,-a)+W(b,a)+W(-a,-b)\le T(a)+T(b),
$$
$$
T(a)=\bigl[A\,u(ha)+B\,u(-ka)\bigr]^s+\bigl[A\,u(-ha)+B\,u(ka)\bigr]^s .
$$

*Half a turn.* The two brackets in $T(a)$ add up to $A\,G_r(ha)+B\,G_r(ka)$. By concavity of $z\mapsto z^s$ and Lemma A,
$$
T(a)\le2\left(\frac{A\,G_r(ha)+B\,G_r(ka)}2\right)^s\le2\left(\tfrac{A+B}2\right)^sG_r(a)^s .
$$
The same holds for $T(b)$. This proves the first case. If $r\le1$ and $s\ge1$, then $u$ is still increasing, $z\mapsto z^s$ is convex, and Lemma A is reversed. So the exchange inequality and both estimates of $T$ are reversed. $\square$

## 5. Proof of Theorem 1

Put $r=\frac p2$, $s=\frac qp$ and $m=\frac q2=rs$. For $j=1,2$ let $S_j=|x_j|^2+|y_j|^2$. Since $2|x_j||y_j|\le S_j$, there are an angle $c_j$ and a number $h_j\in[0,1]$, both independent of
$t$, with
$$
|x_j+e^{it}y_j|^2=S_j\bigl(1+h_j\cos(t-c_j)\bigr).
$$
Let $A=S_1^r$ and $B=S_2^r$. Then
$$
\|x+e^{it}y\|^q=\bigl[A\,u(h_1\cos(t-c_1))+B\,u(h_2\cos(t-c_2))\bigr]^s.\qquad(1)
$$

**The denominator.** For $r\ge1$, Minkowski's inequality in the plane with exponent $r$ gives
$$
(S_1^r+S_2^r)^{1/r}\le(|x_1|^{2r}+|x_2|^{2r})^{1/r}+(|y_1|^{2r}+|y_2|^{2r})^{1/r}=\|x\|^2+\|y\|^2 .
$$
For $r\le1$ and nonnegative numbers the inequality is reversed. Raised to the power $m$, this says
$$
(A+B)^s\le(\|x\|^2+\|y\|^2)^{q/2}\ \text{ if }p\ge2,\qquad(A+B)^s\ge(\|x\|^2+\|y\|^2)^{q/2}\ \text{ if }p\le2.\qquad(2)
$$

**The cases with $H(p,q)$.** Let $p\ge2$ and $q\le p$, so $r\ge1$ and $s\le1$. Put $a=\cos(t-c_1)$, $b=\cos(t-c_2)$, $h=h_1$, $k=h_2$. By (1), $\|x+e^{it}y\|^q=W(a,b)$. The substitutions $t\mapsto t+\pi$,
$t\mapsto c_1+c_2-t$ and $t\mapsto c_1+c_2+\pi-t$ do not change an average over a full turn. They replace $(a,b)$ by $(-a,-b)$, $(b,a)$ and $(-b,-a)$. So $4\,E\|x+e^{it}y\|^q$ is the average of
the left-hand side of Lemma B. The average of $G_r(\cos(t-c))^s$ is the same for every $c$. Hence
$$
E\|x+e^{it}y\|^q\le\left(\tfrac{A+B}2\right)^sE\,G_r(\cos t)^s=(A+B)^s\,H(p,q)\le H(p,q)\,\bigl(\|x\|^2+\|y\|^2\bigr)^{q/2}
$$
by (2). So $V_q(x,y)\le H(p,q)$. For $p\le2$ and $q\ge p$ we have $r\le1$ and $s\ge1$, and both inequalities are reversed.

For $x=(1,1)$, $y=(1,-1)$ we have $|1\pm e^{it}|^2=2(1\pm\cos t)$. So $\|x+e^{it}y\|^q=2^m\,G_r(\cos t)^s$. Also $(\|x\|^2+\|y\|^2)^{q/2}=(2\cdot2^{2/p})^m=2^m\,2^s$. The quotient is
$2^{-s}E\,G_r(\cos t)^s=H(p,q)$.

**The cases with $k(q)$.** Let $q\ge p\ge2$, so $s\ge1$ and $m\ge1$. Since $(x,y)\ne(0,0)$, we have $A+B>0$. The function $z\mapsto z^s$ is convex and $u^s=(1+v)^m$. Convexity with the weights $\frac A{A+B}$ and $\frac B{A+B}$ in (1) gives
$$
\|x+e^{it}y\|^q\le(A+B)^{s-1}\Bigl[A\,(1+h_1\cos(t-c_1))^m+B\,(1+h_2\cos(t-c_2))^m\Bigr].
$$
For $0\le h\le1$, half a turn and Lemma A with $m$ in place of $r$ give
$$
E(1+h\cos t)^m=\tfrac12E\,G_m(h\cos t)\le\tfrac12E\,G_m(\cos t)=k(q).
$$
So $E\|x+e^{it}y\|^q\le(A+B)^s\,k(q)$, and (2) gives $V_q(x,y)\le k(q)$. For $q\le p\le2$ we have $s\le1$ and $m\le1$, and every inequality between averages is reversed.

For $x=y=(1,0)$ we have $\|x+e^{it}y\|^q=2^m(1+\cos t)^m$ and $(\|x\|^2+\|y\|^2)^{q/2}=2^m$. The quotient is $k(q)$. $\square$

**Remarks.** The proof of (b) nowhere uses $p\ge1$. It holds for $0<p\le2$. For $p<1$ the function $\|\cdot\|$ is only a quasi-norm. For $q=2$ this is a second proof of the theorem in [2]. The proof in [2] first reduces to
vectors with $|x_j|=|y_j|$. This is not needed here, because Lemma B allows the factors $h$ and $k$.

## 6. Three consequences, with written proofs only

Proposition 2 and Corollaries 3 and 4 are not checked in Lean.

**Proposition 2 (all $L_p$ spaces; not in Lean).** Let $1\le p<\infty$ and $L_p(\mu)\ne\{0\}$, with complex-valued functions.

(i) If $q\ge p\ge2$, the largest value of $V_q$ on $L_p(\mu)$ is $k(q)$. If $1\le p\le2$ and $0<q\le p$, the smallest value is $k(q)$.

(ii) Let $L_p(\mu)$ be infinite-dimensional. If $p\ge2$ and $0<q\le p$, then $\sup V_q=k(p)^{q/p}$. If $1\le p\le2$ and $q\ge p$, then $\inf V_q=k(p)^{q/p}$.

*Proof.* At each point of the measure space put $S=|x|^2+|y|^2$. As in Section 5, $|x+e^{it}y|^p=S^r\,u(h\cos(t-c))$, where $h\in[0,1]$ and $c$ depend only on the point. Let $Z=\int S^r\,d\mu>0$.
By Minkowski's inequality in $L_r(\mu)$, $Z^{1/r}\le\|x\|^2+\|y\|^2$ for $r\ge1$, and the reverse holds for $r\le1$.

(i) Let $q\ge p\ge2$. Jensen's inequality for $z\mapsto z^s$ and the probability measure $S^r\,d\mu/Z$ gives $\|x+e^{it}y\|^q\le Z^{s-1}\int S^r(1+h\cos(t-c))^m\,d\mu$. Take the average over $t$ and use
$E(1+h\cos t)^m\le k(q)$. This gives $E\|x+e^{it}y\|^q\le Z^s\,k(q)\le k(q)(\|x\|^2+\|y\|^2)^{q/2}$. For $q\le p\le2$ everything is reversed. Every pair $x=y\ne0$ attains the value.

(ii) Let $p\ge2$ and $q\le p$. Jensen's inequality for the average over $t$ and Lemma A give
$$
E\|x+e^{it}y\|^q\le\Bigl(E\int S^r\,u(h\cos(t-c))\,d\mu\Bigr)^s\le\bigl(k(p)\,Z\bigr)^s\le k(p)^{q/p}\bigl(\|x\|^2+\|y\|^2\bigr)^{q/2}.
$$
An infinite-dimensional $L_p(\mu)$ contains, for every $n$, unit vectors $e_1,\dots,e_n$ with disjoint supports. For $x=\sum_je_j$ and $y=\sum_je^{2\pi ij/n}e_j$,
$$
V_q(x,y)=E\Bigl(\frac1n\sum_{j=1}^n\bigl(1+\cos(t+\tfrac{2\pi j}n)\bigr)^r\Bigr)^s .
$$
The inner sum with its factor tends to $k(p)$ uniformly in $t$ as $n\to\infty$. So the bound is approached. For $p\le2$ and $q\ge p$ everything is reversed. $\square$

**Corollary 3 (a remark printed in 1988; not in Lean).** For a complex space $X\ne\{0\}$, $q>0$ and $\varepsilon\ge0$ put
$$
1+H_q^X(\varepsilon)=\inf\Bigl\{\bigl(E\|x+e^{it}y\|^q\bigr)^{1/q}:\ \|x\|=1,\ \|y\|=\varepsilon\Bigr\},\qquad1+F_p(\varepsilon)=\bigl(E|1+\varepsilon e^{it}|^p\bigr)^{1/p}.
$$
The modulus $H_q^X$ is due to Davis, Garling and Tomczak-Jaegermann, whom we know through [3]. Theorem 5 of [3] says, for infinite-dimensional $L_p$ spaces and $0<p\le2$, that $H_q^X=F_p$ if $q\ge p$, and $H_q^X=F_q$ if $q\le p$.
After it [3] states without a proof: "Note that if $q\le2$ then Theorem 5 holds for every (non-trivial) $L^p$-space." Let $1\le p<2$ and $X=\ell_p^2$. Then
$$
H_q^X(1)>F_p(1)\qquad\text{for every }q>p .
$$
So the remark, read literally, fails in this space for every $q$ with $p<q\le2$.

*Proof.* For unit vectors the denominator of $V_q$ is $2^{q/2}$. By Theorem 1(b) and Jensen's inequality for the power $q/p>1$,
$$
(1+H_q^X(1))^q\ge2^{q/2}H(p,q)=2^{q/2}E\bigl(\tfrac12G_r(\cos t)\bigr)^{q/p}>2^{q/2}\bigl(\tfrac12E\,G_r(\cos t)\bigr)^{q/p}=2^{q/2}k(p)^{q/p}.
$$
Jensen's inequality is strict because $G_r(\cos t)$ is not constant for $p<2$. Since $|1+e^{it}|^2=2(1+\cos t)$, the last number is $\bigl(E|1+e^{it}|^p\bigr)^{q/p}=(1+F_p(1))^q$. $\square$

In [2] we showed this only for $q=2$, and we guessed that "$q\le2$" is a misprint for "$q\le p$". For $q\le p\le2$ the remark is true in every nonzero $L_p$ space: Pavlović's inequality $E\|x+e^{it}y\|^q\ge E\bigl|\|x\|+e^{it}\|y\|\bigr|^q$ (Section 8) gives $H_q^X\ge F_q$, and $y=\varepsilon x$ gives equality. So for the plane $\ell_p^2$ with $p<2$, "$q\le p$" is exactly
the right condition among all $q\le2$. What was meant in 1988 remains a guess.

**Corollary 4 (another denominator; not in Lean).** Compare the average with $\|x\|^q+\|y\|^q$ instead. If $p\ge2$ and $q\ge2$, then on $\ell_p^2$
$$
\max_{(x,y)\ne(0,0)}\frac{E\|x+e^{it}y\|^q}{\|x\|^q+\|y\|^q}=2^{q/2-1}\,\max_{(x,y)\ne(0,0)}V_q(x,y).
$$
If $1\le p\le2$ and $0<q\le2$, the same holds with both maxima replaced by minima.

*Proof.* For $q\ge2$ and $\alpha,\beta\ge0$ we have $(\alpha^2+\beta^2)^{q/2}\le2^{q/2-1}(\alpha^q+\beta^q)$, with equality for $\alpha=\beta$. For $q\le2$ the inequality is reversed. The two pairs named in Theorem 1 have $\|x\|=\|y\|$. $\square$

## 7. What Lean checks

The Lean 4 proof covers Theorem 1 in full, with $p$ and $q$ real, $1\le p<\infty$ and $q>0$. In each of the four cases it shows that the stated number is a value of $V_q$ on complex $\ell_p^2$ (the proof uses the stated pair)
and that no value is larger, or smaller. The theorem table of this study gives the line numbers.

The following is written only: the comparison of $H(p,q)$ with $k(q)$, the table and the worked example, the remarks at the end of Section 5, all of Sections 6, 8 and 9, and every statement about the work of others. A small program checks the
numerical values, tests both lemmas on random numbers, and searches for pairs of vectors that beat the theorem. It found none.

## 8. Prior work and credit

- The constants for $q=2$ and the suggestion to vary the exponent are due to Li, Zhao and Li [1]. So is the use of the pair $(1,1)$, $(1,-1)$ for $q=2$. The number $H(p,2)$ is their $B_p$.
- The case $q=2$ of Theorem 1 is the theorem of our earlier study [2].
- **The case $q\le p\le2$ with the value $k(q)$ is known.** Pavlović [3] shows in the proof of Theorem 5 (p. 123) that $E\|x+e^{it}y\|^q\ge E\bigl|\|x\|+e^{it}\|y\|\bigr|^q$ for all $x,y$ in every $L_p$ space. This rests on Theorem 2 there, which is stated for exponents up to $1$, and on the remark after it (p. 118) that its proof works for all exponents up to $2$.
  For numbers $\alpha,\beta\ge0$, not both zero, $E|\alpha+e^{it}\beta|^q\ge k(q)(\alpha^2+\beta^2)^{q/2}$ if $q\le2$. This is the case of one coordinate.
- **The case $q\ge p\ge2$ with the value $k(q)$ is standard.** It takes two applications of Minkowski's inequality and the case of one coordinate. For $q=p$ it also follows from the complex Hanner inequality of Jenkins and Tkocz [4], Theorem 1.
- **Proposition 2(ii) for $p\le2$** follows from Theorem 5 of [3]. For $p\ge2$ the bound in it follows from [4], Theorem 1, the case of one coordinate and Jensen's inequality.
- For $p=2$ the theorem is elementary. In a Hilbert space $\|x+e^{it}y\|^2=S\,(1+h\cos(t-c))$ with $S=\|x\|^2+\|y\|^2$, and only Lemma A is needed.
- **Averages of a $q$-th power in this setting** already occur in a second paper of Li, Zhao and Li [5] (23 December 2026), Section 6. For $1\le q<\infty$ it studies the $q$-th root of $E\|x+e^{it}y\|^q$ in connection with another constant. On p. 45 it computes
  $E\|x+re^{it}y\|^4=1+4r^2\int|x|^2|y|^2\,d\mu+r^4\le1+4r^2+r^4$ for unit vectors in $L_4(\mu)$. For $r=1$ this is the bound $k(4)$ of Theorem 1 with $p=q=4$, for unit vectors. Its Proposition 6.6 concerns the smallest value for $p\ge2$; see Section 9.
- The two cases with the value $H(p,q)$ are a short consequence of a classical theorem on rearrangements that goes back to Lorentz (1953). Section 8 of [2] says this for $q=2$ and names the sources. The form needed here is Theorem 3.1 of Puccetti and Wang [6], and we know the paper of Lorentz only through [6]. Let $p\ge2$ and $q\le p$. By the exchange inequality in Section 4, $W(a,b)+W(a',b')\le W(a,b')+W(a',b)$ for $a\ge a'$ and $b\ge b'$. For such functions the theorem says that the average of $W(\cos(t-c_1),\cos(t-c_2))$ is at most that of $W(\cos t,-\cos t)$. The last step of Section 4 (half a turn) then gives $H(p,q)$. For $p\le2$ and $q\ge p$ the inequalities are reversed. We prove directly what is needed of that theorem, by a four-point argument that extends the one in [2]. Exchange arguments, Jensen's inequality and Minkowski's inequality are standard tools. A specialist would call the proof routine once the statement is known.

We claim no discovery. What we did not find in earlier work are the two cases with the value $H(p,q)$ for $q\ne2$ and $p\ne2$, $q\ne p$. Novelty is not established. Problem (3) of [1] is a project, and this note does not settle it.

## 9. Limits

- For $p>2$ the smallest value of $V_q$, and for $p<2$ the largest, are not part of Theorem 1. For some exponents they follow quickly from known results. The pair $(1,0)$, $(0,1)$ has $V_q=2^{q/p-q/2}$. This is the smallest value for $p\ge2$ and $q\ge2$, and the
  largest for $p\le2$ and $q\le2$: for $q=2$ these are Theorems 7.7 and 7.6 of [1], and Jensen's inequality for the power $q/2$ gives the other $q$. For $q\ge p\ge2$ it also follows from Proposition 6.6 of [5] (p. 52). We do not treat the smallest value for $p>2$, $q<2$ and the largest for
  $p<2$, $q>2$. This remark is not checked in Lean.
- Theorem 1 is about two coordinates. For $n\ge3$ coordinates the cases with $k(q)$ are covered by Proposition 2(i). If $p=2d$ is an even integer, $q\le p$ and $n\ge d+1$, the largest value is $k(p)^{q/p}$: the bound in the proof of Proposition 2(ii) holds in every dimension, and the vectors there reach it, because the average of the polynomial $(1+\cos t)^d$ over $n$ equally spaced points is exactly $k(p)$. For $p=2$ and $q\ge2$ the smallest value is $1$ in every dimension $n\ge2$. The other cases are open here. For $q=2$ see Section 9 of [2].
- The second part of problem (3) of [1], the comparison with complex convexity and smoothness of power type, is not addressed beyond Corollary 3.
- We used version 1 of [1].

## 10. References

[1] H. Li, Y. Zhao and Y. Li. *Circular von Neumann–Jordan constants in complex Banach spaces.*
[arXiv:2611.29266v1](https://arxiv.org/abs/2611.29266v1), 22 November 2026.

[2] OAMD. *The circular von Neumann–Jordan constant of the complex $\ell_p$ plane.*
[OAMD-2026-0034](https://oamd-org.github.io/research/OAMD-2026-0034/), 2026. AI-generated and not peer reviewed.

[3] M. Pavlović. *Uniform c-convexity of $L^p$, $0<p\le1$.* Publications de l'Institut Mathématique (Beograd) 43 (57) (1988),
117–124. [Full text](http://elib.mi.sanu.ac.rs/files/journals/publ/63/n057p117.pdf).

[4] J. Jenkins and T. Tkocz. *Complex Hanner's inequality for many functions.*
[arXiv:2207.09122v2](https://arxiv.org/abs/2207.09122v2), 2022.

[5] H. Li, Y. Zhao and Y. Li. *A circular Dunkl–Williams constant in complex Banach spaces.*
[arXiv:2612.38658v1](https://arxiv.org/abs/2612.38658v1), 23 December 2026.

[6] G. Puccetti and R. Wang. *Extremal dependence concepts.* Statistical Science 30 (2015), 485–517. We cite the numbering of
[arXiv:1512.03232v3](https://arxiv.org/abs/1512.03232v3).
