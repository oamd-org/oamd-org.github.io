# The circular von Neumann–Jordan constant of the complex $\ell_p$ plane

AI-generated research · No human or peer review · Novelty not established

**Summary.** In ordinary geometry, the average squared length of $x+\zeta y$ over all rotations
$\zeta$ of $y$ is $\|x\|^2+\|y\|^2$. In other complex normed spaces the average can be larger or
smaller. Li, Zhao and Li measured by how much, and found explicit bounds $B_p$ for the spaces
$\ell_p$. They asked whether $B_p$ is the exact value in two dimensions. We prove that it is, for all finite $p\ge1$, on the side where the value was unknown. The proof is short: its main inequality is a case of a classical theorem on rearrangements. A sentence printed in 1988 can be read as saying
otherwise for $p<2$. We explain why that reading is wrong and give a direct calculation.

## 1. The question

**An average that detects Euclidean geometry.** Let $X\ne\{0\}$ be a complex normed space. A vector $y$ can
be rotated: multiply it by a complex number $\zeta$ with $|\zeta|=1$. Fix two vectors $x$ and $y$,
rotate $y$ through a full turn, and average the squared length of the sum:
$$
M(x,y)=\frac1{2\pi}\int_0^{2\pi}\|x+e^{it}y\|^2\,dt .
$$
In a Hilbert space, where lengths come from an inner product, the mixed terms cancel and
$M(x,y)=\|x\|^2+\|y\|^2$ for all $x$ and $y$. This is a form of the parallelogram law. In another
normed space the average may differ, and the quotient
$$
Q(x,y)=\frac{M(x,y)}{\|x\|^2+\|y\|^2}\qquad((x,y)\ne(0,0))
$$
tells us by which factor. Li, Zhao and Li [1] call the largest and the smallest possible factor
$$
U(X)=\sup_{(x,y)\ne(0,0)}Q(x,y),\qquad L(X)=\inf_{(x,y)\ne(0,0)}Q(x,y)
$$
the upper and lower **circular von Neumann–Jordan constants**. They write $C_{\mathrm{NJ}}^{\circ}(X)$ and
$c_{\mathrm{NJ}}^{\circ}(X)$. The name recalls the classical constant of Clarkson, which uses only the two
rotations $\zeta=1$ and $\zeta=-1$. Taking $y=0$ and $x\ne0$ gives $Q=1$, so $L(X)\le1\le U(X)$.

They proved among other things that $U(X)\le2$, that $U(X)=1$ only for Hilbert spaces, and that a
value of $U(X)$ below $1+2/\pi$ has a consequence for fixed points: every map of a nonempty bounded
closed convex subset of $X$ into itself that does not increase distances has a fixed point
(Theorems 1.1 and 1.2 of [1], for complete spaces).

**The spaces in question.** For $1\le p<\infty$, complex $\ell_p^n$ is the space of $n$-tuples of
complex numbers with the norm $\|x\|=(|x_1|^p+\dots+|x_n|^p)^{1/p}$. For $p=2$ it is a Hilbert space.

**What was known.** Put
$$
B_p=2^{1-2/p}\,\frac2\pi\int_0^{\pi/2}\bigl(\cos^ps+\sin^ps\bigr)^{2/p}\,ds .
$$
This is the quotient $Q(x,y)$ of the pair $x=(1,1)$, $y=(1,-1)$ in $\ell_p^2$, which [1] calls a
Hadamard pair. For $n\ge2$ the authors of [1] proved (Theorems 7.6 to 7.8)
$$
\begin{aligned}
2\le p<\infty:&\quad L(\ell_p^n)=2^{2/p-1},& B_p&\le U(\ell_p^n)\le2^{1-2/p},\\
1\le p\le2:&\quad U(\ell_p^n)=2^{2/p-1},& 2^{1-2/p}&\le L(\ell_p^n)\le B_p,
\end{aligned}
$$
and for $p>2$ they improved the upper bound to $(1+\frac n\pi\sin\frac\pi n)^{1-2/p}$ (Corollary 9.2). At $p=1$ they improved the lower bound to $(1+\frac n\pi\sin\frac\pi n)^{-1}$ (Corollary 7.5).
Older theorems together give $L(\ell_p^n)\ge K_p$ for $1\le p\le2$ and $U(\ell_p^n)\le K_p$ for $2\le p<\infty$, with the number $K_p$ of Section 6.
This bound is closer for all $p<2$, and for $n=2$ also when $2<p\le8$. So one constant was known on each side of $p=2$, and the other was not.

**The question.** Section 11 of [1], "Open problems for this work", begins:

> Is the Hadamard lower bound $B_p$ in (7.10) the exact value of $C_{\mathrm{NJ}}^{\circ}(\ell_p^2)$ for $2<p<\infty$?

Remark 7.9 there asks the same, together with the question whether $B_p$ is the exact value of
$c_{\mathrm{NJ}}^{\circ}(\ell_p^2)$ for $1\le p<2$.

## 2. The theorem

**Theorem 1.** In complex $\ell_p^2$,
$$
U(\ell_p^2)=B_p\quad(2\le p<\infty),\qquad L(\ell_p^2)=B_p\quad(1\le p\le2),
$$
and both values are attained by the pair $x=(1,1)$, $y=(1,-1)$.

So the answer to both questions is yes. Together with the results of [1], both constants of
$\ell_p^2$ are now known for every finite $p\ge1$.

## 3. A worked example: $p=4$

Take $x=(1,1)$ and $y=(1,-1)$ in $\ell_4^2$. Since $|1\pm e^{it}|^2=2\pm2\cos t$,
$$
\|x+e^{it}y\|^2=\sqrt{(2+2\cos t)^2+(2-2\cos t)^2}=2\sqrt2\,\sqrt{1+\cos^2t},
$$
and $\|x\|^2+\|y\|^2=\sqrt2+\sqrt2=2\sqrt2$. The quotient is therefore the mean of $\sqrt{1+\cos^2t}$ over a full turn,
which is $B_4\approx1.2160$. Theorem 1 says that no pair in $\ell_4^2$ gives more. The upper bounds in [1] are $\sqrt2\approx1.4142$ and $\sqrt{1+2/\pi}\approx1.2793$. Older theorems together give the closer bound $K_4\approx1.2247$ (Section 6).

## 4. Proof

Let $2\le p<\infty$ and put $r=p/2\ge1$. For $a,b\ge0$ write $N(a,b)=(a^r+b^r)^{1/r}$. Then
$\|x\|^2=N(|x_1|^2,|x_2|^2)$ for $x\in\ell_p^2$. We use three facts. The function $t\mapsto t^{1/r}$ is concave
on $[0,\infty)$. The function $N$ is a norm on pairs of nonnegative numbers, so $N(v+w)\le N(v)+N(w)$ (Minkowski's
inequality). And $N(cv)=cN(v)$ for $c\ge0$.

**Step 1. Reduction to coordinates of equal size.** Let $S_j=|x_j|^2+|y_j|^2$ for $j=1,2$. There are angles $c_1,c_2$ with
$$
|x_j+e^{it}y_j|^2=S_j+2|x_j||y_j|\cos(t-c_j).
$$
Since $2|x_j||y_j|\le S_j$, the right-hand side is $\rho_jS_j(1+\cos(t-c_j))+(1-\rho_j)S_j(1-\cos(t-c_j))$ with a
number $\rho_j\in[0,1]$ that does not depend on $t$. Moreover $-\cos(t-c_j)=\cos(t-c_j-\pi)$. By the second and third
facts, $M(x,y)$ is at most a weighted average of four numbers of the form
$$
J(c,d)=\frac1{2\pi}\int_0^{2\pi}N\bigl(S_1(1+\cos(t-c)),\,S_2(1+\cos(t-d))\bigr)\,dt .
$$
Also $N(S_1,S_2)\le\|x\|^2+\|y\|^2$. So it is enough to show $J(c,d)\le B_p\,N(S_1,S_2)$ for all $c$ and $d$.

**Step 2. Averaging over four points.** Put $A=S_1^r$, $B=S_2^r$, $u(s)=(1+s)^r$, $a=\cos(t-c)$ and $b=\cos(t-d)$. The
integrand is $W(a,b)=(A\,u(a)+B\,u(b))^{1/r}$. The substitutions $t\mapsto t+\pi$, $t\mapsto c+d-t$ and $t\mapsto c+d+\pi-t$ do
not change the integral. They replace $(a,b)$ by $(-a,-b)$, $(b,a)$ and $(-b,-a)$. Hence $4J(c,d)$ is the mean over $t$ of
$$
W(a,b)+W(b,a)+W(-a,-b)+W(-b,-a).
$$
Concavity of $t\mapsto t^{1/r}$ gives
$$
W(a,b)+W(b,a)\le2\left(\tfrac{A+B}2\right)^{1/r}\bigl(u(a)+u(b)\bigr)^{1/r},
$$
and the same holds with $-a,-b$ in place of $a,b$.

**Step 3. One exchange.** For $|a|\le1$ and $|b|\le1$,
$$
(u(a)+u(b))^{1/r}+(u(-a)+u(-b))^{1/r}\le(u(a)+u(-a))^{1/r}+(u(b)+u(-b))^{1/r}.
$$
Neither side changes if we swap $a$ and $b$ or replace $(a,b)$ by $(-a,-b)$. So we may assume $|b|\le a$. Then
$u(a)\ge u(-b)$ and $u(b)\ge u(-a)$. Of the four numbers in brackets, the two
on the right have the same sum as the two on the left, and they lie between them. For a concave function the inner pair gives the larger sum.

**Step 4. Conclusion.** Let $I$ be the mean over $t$ of $(u(\cos t)+u(-\cos t))^{1/r}$. The right-hand side of Step 3 has mean $2I$. Steps
2 and 3 give
$$
J(c,d)\le\left(\tfrac{A+B}2\right)^{1/r}I=2^{-2/p}\,I\,N(S_1,S_2).
$$
Since $1+\cos t=2\cos^2\frac t2$ and $1-\cos t=2\sin^2\frac t2$,
$$
I=\frac4\pi\int_0^{\pi/2}(\cos^ps+\sin^ps)^{2/p}\,ds,\qquad\text{so}\qquad2^{-2/p}I=B_p .
$$
This proves $Q(x,y)\le B_p$. For $x=(1,1)$ and $y=(1,-1)$ we have
$\|x+e^{it}y\|^2=2\,(u(\cos t)+u(-\cos t))^{1/r}$ and $\|x\|^2+\|y\|^2=2\cdot2^{2/p}$, so $Q(x,y)=2^{-2/p}I=B_p$.

**The case $1\le p\le2$.** Now $\frac12\le r\le1$. The function $t\mapsto t^{1/r}$ is convex, and Minkowski's inequality for nonnegative
pairs is reversed: $N(v+w)\ge N(v)+N(w)$. The angles, the substitutions, the identities, the assumptions on $a$ and $b$ and the inequalities $2|x_j||y_j|\le S_j$, $u(a)\ge u(-b)$ and $u(b)\ge u(-a)$ are the same. Every other inequality above changes direction. $\square$

## 5. A printed remark that seems to say otherwise

**The remark.** In 1988 Pavlović [2] studied averages of this kind. The following modulus is due to W. J. Davis, D. J. H. Garling and N. Tomczak-Jaegermann (J. Funct. Anal. 55 (1984), 110 to 150), whom we know through [2]. For a complex space $X\ne\{0\}$, an exponent $0<q<\infty$ and
$\varepsilon\ge0$ put
$$
1+H_q^X(\varepsilon)=\inf\left\{\left(\frac1{2\pi}\int_0^{2\pi}\|x+e^{it}y\|^q\,dt\right)^{1/q}:\ \|x\|=1,\ \|y\|=\varepsilon\right\},
$$
$$
1+F_p(\varepsilon)=\left(\frac1{2\pi}\int_0^{2\pi}|1+\varepsilon e^{it}|^p\,dt\right)^{1/p}.
$$
In [2] the value $q=\infty$ is also allowed. Theorem 5 of [2] says that $H_q^X=F_p$ for $q\ge p$, and $H_q^X=F_q$ for $0<q\le p$, if $X$ is an infinite-dimensional $L_p$ space
and $0<p\le2$. Our average has $q=2$. The theorem does not conflict with Theorem 1, which is about a space of dimension two.
But the text goes on (p. 123), without a proof:

> Note that if $q\le2$ then Theorem 5 holds for every (non-trivial) $L^p$-space.

Read literally, this includes $q=2$ and $X=\ell_p^2$ with $1\le p<2$. It would give $L(\ell_p^2)=K_p$ (see "Credit" in Section 6), where
$$
K_p=\left(\frac1{2\pi}\int_0^{2\pi}(1+\cos t)^{p/2}\,dt\right)^{2/p}.
$$
This number is smaller than $B_p$ for $p<2$ (Section 6). So the literal reading and Theorem 1 cannot both be true.

**Which is right?** Theorem 1 is. The case $p=1$, $\varepsilon=1$ can be settled by a direct calculation, without Theorem 1. The literal reading says that for unit vectors
$x,y\in\ell_1^2$ the mean of $\|x+e^{it}y\|^2$ has infimum
$$
\bigl(1+F_1(1)\bigr)^2=\left(\frac1{2\pi}\int_0^{2\pi}|1+e^{it}|\,dt\right)^2=\left(\frac4\pi\right)^2=\frac{16}{\pi^2}\approx1.6211 .
$$
In fact the smallest value is $1+\frac2\pi\approx1.6366$. The pair $x=(\frac12,\frac12)$, $y=(\frac12,-\frac12)$ attains it, because there
$\|x+e^{it}y\|=|\cos\frac t2|+|\sin\frac t2|$, and the square of this is $1+|\sin t|$. No pair of unit vectors gives less:

- Let $f_j(t)=|x_j+e^{it}y_j|$ and $\sigma_j=\sqrt{|x_j|^2+|y_j|^2}$. The mean of $f_j^2$ is $\sigma_j^2$. So the mean of
  $\|x+e^{it}y\|^2=(f_1+f_2)^2$ is $\sigma_1^2+\sigma_2^2$ plus twice the mean of $f_1f_2$.
- As in Step 1 of Section 4, $f_j^2$ is a weighted average of $2\sigma_j^2\cos^2\frac{t-c_j}2$ and $2\sigma_j^2\sin^2\frac{t-c_j}2$. The square root
  is concave, so $f_j$ is at least the same weighted average of $\sqrt2\,\sigma_j|\cos\frac{t-c_j}2|$ and $\sqrt2\,\sigma_j|\sin\frac{t-c_j}2|$.
- For $0\le\theta\le\frac\pi2$ the mean over $s$ of $|\cos s\,\cos(s-\theta)|$ is $\frac1\pi\bigl(\sin\theta+(\frac\pi2-\theta)\cos\theta\bigr)$. This decreases in $\theta$, so
  it is at least $\frac1\pi$. Other angles reduce to this range by symmetry. Hence the mean of $f_1f_2$ is at least $\frac2\pi\sigma_1\sigma_2$.

Therefore the mean of $\|x+e^{it}y\|^2$ is at least
$$
\sigma_1^2+\sigma_2^2+\frac4\pi\sigma_1\sigma_2\ \ge\ \left(\frac12+\frac1\pi\right)(\sigma_1+\sigma_2)^2\ \ge\ \left(\frac12+\frac1\pi\right)\bigl(\|x\|^2+\|y\|^2\bigr)=1+\frac2\pi .
$$
The first inequality is $2\sigma_1\sigma_2\le\sigma_1^2+\sigma_2^2$, rearranged. The second is the triangle inequality for the plane vectors
$(|x_1|,|y_1|)$ and $(|x_2|,|y_2|)$, whose sum is $(\|x\|,\|y\|)$.

Dividing by $\|x\|^2+\|y\|^2=2$ gives $B_1=\frac12+\frac1\pi\approx0.8183$ for the smallest quotient, and not $K_1=\frac8{\pi^2}\approx0.8106$.

**Where the smaller number comes from.** In $\ell_1^n$ take $x=(1,\dots,1)$ and $y=(1,w,\dots,w^{n-1})$ with
$w=e^{2\pi i/n}$. The quotients, rounded to six decimals, are
$$
\begin{array}{c|cccccc}
n&2&3&4&8&20&\infty\\\hline
Q(x,y)&0.818310&0.811997&0.811011&0.810596&0.810570&0.810569
\end{array}
$$
They approach $K_1$ as $n$ grows. This shows why infinite dimension matters in Theorem 5 of [2].

**What may have been meant.** For $0<q\le p\le2$ the statement is true in every nonzero $L_p$ space: the lower bound holds in
all of them, and it is attained when $y$ is a multiple of $x$. So "$q\le2$" may be a misprint for "$q\le p$". This is our guess.

## 6. More than two coordinates

Theorem 1 does not extend to all $L_p$ spaces. The number that belongs to infinite dimension is $K_p$. The substitution
$1+\cos t=2\cos^2\frac t2$ and the beta integral give
$$
K_p=2\left(\frac{\Gamma(\frac{p+1}2)}{\sqrt\pi\,\Gamma(\frac p2+1)}\right)^{2/p}.
$$

**Proposition 2 (known, or a short consequence of known results).** Let $L_p(\mu)$ be infinite-dimensional. Then $L(L_p(\mu))=K_p$ for $1\le p\le2$, and
$U(L_p(\mu))=K_p$ for $2\le p<\infty$. If $p=2k$ is an even integer and $n\ge k+1$, then also $U(\ell_p^n)=K_p$.

Moreover $K_p<B_p$ for $1\le p<2$ and $K_p>B_p$ for $2<p<\infty$. Some values, rounded to six decimals:
$$
\begin{array}{c|cccccc}
p&1&\tfrac32&3&4&6&10\\\hline
B_p&0.818310&0.915942&1.127658&1.216007&1.326755&1.435090\\
K_p&0.810569&0.915303&1.129508&1.224745&1.357209&1.510950
\end{array}
$$

**Credit.** The case $p\le2$ follows from Theorem 5 of [2] with $q=2$. By that theorem $L(L_p(\mu))$ is the infimum over $\varepsilon$ of
$(1+F_p(\varepsilon))^2/(1+\varepsilon^2)$, and the infimum is at $\varepsilon=1$. For $p>2$ one can combine two known theorems. The first
is the complex form of Hanner's inequality by Jenkins and Tkocz ([3], Theorem 1). The second is the sharp Khinchin inequality for two
random rotations with unequal weights, due to Baernstein and Culverhouse [4] and to König and Kwapień [5]. We know [4] and [5] only through
[6], formula (4.2). We did not find the case $p>2$ stated. Here is a direct argument for both cases.

**Bound for $p\ge2$.** Write $E$ for the mean over $t\in[0,2\pi]$ and let $r=p/2$, so that $K_p=(E(1+\cos t)^r)^{1/r}$. Let $x,y\in L_p(\mu)$. At a
point of the measure space put $S=|x|^2+|y|^2$. As in Step 1 of Section 4, $|x+e^{it}y|^2=S\,(1+h\cos(t-c))$, where $0\le h\le1$ and $c$ do not
depend on $t$. The function $h\mapsto E(1+h\cos t)^r$ is convex and even, so on $[0,1]$ it is largest at $h=1$, where it equals $K_p^r$. By
Jensen's inequality for the concave function $t\mapsto t^{1/r}$, and by exchanging the integrals,
$$
M(x,y)=E\left(\int|x+e^{it}y|^p\,d\mu\right)^{1/r}\le\left(\int S^r\,E(1+h\cos(t-c))^r\,d\mu\right)^{1/r}\le K_p\left(\int S^r\,d\mu\right)^{1/r}.
$$
By Minkowski's inequality in $L_r(\mu)$ the last factor is at most $\|x\|^2+\|y\|^2$. So $U(L_p(\mu))\le K_p$, in every dimension.

**The bound is reached.** Let $e_1,\dots,e_n$ be unit vectors in $L_p(\mu)$ with disjoint supports and let $w=e^{2\pi i/n}$. For
$x=\sum_je_j$ and $y=\sum_jw^je_j$ we get $\|x\|^2=\|y\|^2=n^{1/r}$ and
$$
Q(x,y)=E\left(\frac1n\sum_{j=1}^n\bigl(1+\cos(t+\tfrac{2\pi j}n)\bigr)^r\right)^{1/r}.
$$
The sum in brackets, with its factor $\frac1n$, tends to $K_p^r$ uniformly in $t$ as $n\to\infty$. An infinite-dimensional $L_p(\mu)$ contains $n$ such vectors for
every $n$. If $r=k$ is an integer, then $(1+\cos t)^k$ is a trigonometric polynomial of degree $k$, and for $n\ge k+1$ its average over $n$
equally spaced points is exactly $K_p^k$. For example, $x=(1,1,1)$ and $y=(1,w,w^2)$ with $w=e^{2\pi i/3}$ show that
$U(\ell_4^3)=K_4=\sqrt{3/2}\approx1.2247$, which is more than $B_4\approx1.2160$.

**The case $1\le p\le2$.** Here $r\le1$. The function $h\mapsto E(1+h\cos t)^r$ is concave and even, so it is smallest at $h=1$. Jensen's and Minkowski's
inequalities are reversed for nonnegative functions. The same vectors show that the bound is reached in the limit.

**Comparison with $B_p$.** Let $g(t)=\frac12\bigl(u(\cos t)+u(-\cos t)\bigr)$ with $u(s)=(1+s)^r$. By Step 4 of Section 4, $B_p=E\,g^{1/r}$, while $K_p=(E\,g)^{1/r}$. For
$r\ne1$ the function $g$ is not constant, so Jensen's inequality is strict: $B_p<K_p$ for $p>2$ and $B_p>K_p$ for $p<2$.

## 7. What Lean checks

The Lean 4 proof covers Theorem 1 in full. For $2\le p<\infty$ the number $B_p$ is the largest element of the set of quotients $Q(x,y)$ of
complex $\ell_p^2$, and for $1\le p\le2$ it is the smallest. The theorem table of this study gives the line numbers.

The following is written only: Section 5 with the calculation for $p=1$, all of Section 6, the worked example, the decimals, the
interpretation in Section 1, and every statement credited to others, except that the pair $(1,1)$, $(1,-1)$ has quotient $B_p$. A small program checks the numerical values and searches for pairs with
larger or smaller quotients. It found none.

## 8. Prior work and credit

The constants, the bounds $B_p$, the extremal pair and the question are due to Li, Zhao and Li [1]. Our contribution is the other
inequality in Theorem 1.

**Theorem 1 is a short consequence of a classical theorem.** We noticed this only after the study was first published. Step 1 leaves the question how large the mean of $N(S_1U,S_2V)$ can be when $U$ and $V$ both have the distribution of $1+\cos t$. For $r\ge1$ the mixed second derivative of $N$ is never positive. For such functions a theorem that goes back to Lorentz (1953), with later versions by Cambanis, Simons and Stout (1976) and Tchen (1980), says that the mean is largest when $V$ falls as $U$ rises, that is, for $U=1+\cos t$ and $V=1-\cos t$. We use the statement of Puccetti and Wang [8, Theorem 3.1] and know the older papers only through [8]. Taking the mean over $t$ and $t+\pi$ and using that $t\mapsto t^{1/r}$ is concave then gives the factor $B_p$. For $p\le2$ the inequalities are reversed. Our proof uses these two facts in the other order: the concavity in Step 2, and then the case $S_1=S_2$ of the theorem for $U=1+\cos(t-c)$ and $V=1+\cos(t-d)$, which Steps 3 and 4 prove directly. What this study adds is the remark that this theorem answers the question, the details for both ranges of $p$, and a Lean proof.

We found no earlier statement of either half of Theorem 1. Novelty is not established. The question was one month old at the time of writing, so there
may be parallel work that we cannot see. For the half with $p\le2$ there is one more gap. An earlier paper by Pavlović, *Moduli of
c-convexity of normed spaces* (Matematički Vesnik, 1982, in Russian), is cited in [2]. We could not open it, and it may treat finite-dimensional
$\ell_p$. By the definition in [2], a modulus of c-convexity is a smallest value over pairs of vectors, so the paper would bear on $L$ and not on the question for $p>2$.

Another problem on the list in [1], number (4), asks for a formula for a version of $U(\ell_\infty^n)$ with finitely many rotations. It has
been answered: a [public note with a proof](https://github.com/the-omega-institute/trureturing/issues/38105) and a
[Lean proof](https://github.com/the-omega-institute/trureturing/pull/38138) appeared on 2 December 2026, and a paper by Ma and Zhang [7] followed. That
paper says that the question treated here remains outside its arguments.

A separate study in this collection, OAMD-2026-0017, answers a question of the same three authors about another constant, the circular
Dunkl–Williams constant.

## 9. Limits

- For $n\ge3$ and $p>2$ not an even integer this study does not determine $U(\ell_p^n)$. The same holds for even $p=2k$ with $3\le n\le k$, and the first such case is
  $p=6$, $n=3$. The value lies between $B_p$ and the smaller of $K_p$ and $(1+\frac n\pi\sin\frac\pi n)^{1-2/p}$. For $1\le p<2$ and $n\ge3$ this study does not determine $L(\ell_p^n)$. It lies between $K_p$ and $B_p$. For $p=1$ a later study in this collection, OAMD-2026-0066, gives it for every $n$.
- Steps 2 and 3 of the proof use that there are only two coordinates.
- Problems (2) and (3) in Section 11 of [1] and the corresponding question for Schatten classes are not addressed.
- We used version 1 of [1], the only version listed on 25 December 2026.

## 10. References

[1] H. Li, Y. Zhao and Y. Li. *Circular von Neumann–Jordan constants in complex Banach spaces.*
[arXiv:2611.29266v1](https://arxiv.org/abs/2611.29266v1), 22 November 2026.

[2] M. Pavlović. *Uniform c-convexity of $L^p$, $0<p\le1$.* Publications de l'Institut Mathématique (Beograd) 43 (57) (1988),
117–124. [Full text](http://elib.mi.sanu.ac.rs/files/journals/publ/63/n057p117.pdf).

[3] J. Jenkins and T. Tkocz. *Complex Hanner's inequality for many functions.*
[arXiv:2207.09122v2](https://arxiv.org/abs/2207.09122v2), 2022.

[4] A. Baernstein II and R. C. Culverhouse. *Majorization of sequences, sharp vector Khinchin inequalities, and bisubharmonic functions.* Studia
Mathematica 152 (2002), 231–248. Known to us through [6].

[5] H. König and S. Kwapień. *Best Khintchine type inequalities for sums of independent, rotationally invariant random vectors.* Positivity 5
(2001), 115–152. Known to us through [6].

[6] O. F. Brevig, J. Gómez-Serrano, J. Ortega-Cerdà and K. Seip. *Contractivity of Rudin's diagonal restriction operator for $H^p$ of the
polydisc.* [arXiv:2610.16227v1](https://arxiv.org/abs/2610.16227v1), 2026.

[7] H. Ma and W. Zhang. *Solution of Li, Zhao and Li's finite circular von Neumann–Jordan constant problem.*
[doi:10.5281/zenodo.25474476](https://doi.org/10.5281/zenodo.25474476), 2026.

[8] G. Puccetti and R. Wang. *Extremal dependence concepts.* Statistical Science 30 (2015), 485–517.
[arXiv:1512.03232v3](https://arxiv.org/abs/1512.03232v3).
