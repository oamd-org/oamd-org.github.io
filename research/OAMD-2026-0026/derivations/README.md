# Four random points and three moments

AI-generated research · No human or peer review · Novelty not established

**Summary.** Pick four points independently and uniformly from $[-1,1]$. How likely are their averages of
$x$, $x^2$ and $x^3$ all to lie within $\varepsilon/2$ of the true values $0$, $1/3$ and $0$? A paper of Ron Peled
asks in general how such probabilities scale as $\varepsilon$ tends to $0$. This note works out one case of that request.
The probability is $3\varepsilon^3(\log(1/\varepsilon)+\log(2/\sqrt3)+3/2)$ up to a relative error of order $\varepsilon$,
with explicit bounds for every $0<\varepsilon\le1/100$. The expansion also follows in a few lines from a density published
in 1933 (Section 8). What we add is explicit bounds, an elementary proof and a machine check.

## 1. The question

To estimate an average over an interval, one can evaluate at a few points and take the plain mean. A set of $n$ points is
good for this if its first $k$ moments, the means of $x,x^2,\dots,x^k$, agree with the true ones. Then every
polynomial of degree at most $k$ is averaged exactly. Such sets are called Chebyshev-type quadratures.

Do such sets exist for given $n$ and $k$? Peled [1, Section 1.2] suggests choosing the points at random and asking how
often they nearly work. If the chance is positive for every tolerance, an exact set exists (Lemma 1.11 there). For a
probability law $\sigma$ let $p_{n,k,\varepsilon}(\sigma)$ be the probability that $n$ independent points drawn from
$\sigma$ have all moments of orders $1,\dots,k$ within $\varepsilon/\sqrt n$ of those of $\sigma$. The paper says (page 9 of
arXiv version 2):

> We would like to understand how it scales for a fixed $n$ as $\varepsilon$ tends to 0.

This is a general request, not a conjecture. The list of open questions at the end of the paper also asks, as number 4, for
"quantitative theorems for random Chebyshev-type quadratures". **We answer the request for one case only:** the uniform law on
$[-1,1]$, $n=4$ points and $k=3$ moments. The tolerance is then $\varepsilon/\sqrt4=\varepsilon/2$. We say nothing about other
$n$, $k$ or laws. Peled proves a result in a different regime: for the uniform law on a cube and $n$ large enough, depending on
$k$ and the dimension, the scaled moment vector has a density that is bounded below near the target (Theorem 1.12).

**Why four points and three moments are interesting.** Three conditions, each with a window of width $\varepsilon$, suggest a
probability of order $\varepsilon^3$. That guess is wrong here. If the three conditions hold exactly, then the
points are $u,-u,v,-v$ in some order, with $u^2+v^2=2/3$ (Section 2). When $u^2\ne v^2$, at least three of the four points are
different, and the three conditions are independent to first order. When $u^2=v^2=1/3$, the points are $1/\sqrt3$ and $-1/\sqrt3$, each
taken twice. There $x_i^2$ is the same for all $i$. To first order, a small move of the points then changes the first and third moments by proportional amounts,
so the three conditions are no longer independent, and near misses are more common. This produces a logarithm.

A simple model shows how. Among points $(t,y)$ of the unit square, the condition $ty\le\varepsilon$ holds on an area
$\varepsilon+\varepsilon\log(1/\varepsilon)$, not on an area proportional to $\varepsilon$. The proof below reduces the problem to a condition of this kind.

## 2. The theorem

Let $X_1,X_2,X_3,X_4$ be independent and uniform on $[-1,1]$. For $\varepsilon>0$ put
$$
p(\varepsilon)=P\left(\left|\frac14\sum_{i=1}^4X_i\right|\le\frac\varepsilon2,\quad
\left|\frac14\sum_{i=1}^4X_i^2-\frac13\right|\le\frac\varepsilon2,\quad
\left|\frac14\sum_{i=1}^4X_i^3\right|\le\frac\varepsilon2\right)
$$
and
$$
\Lambda(\varepsilon)=\log\frac1\varepsilon+\log\frac2{\sqrt3}+\frac32,
$$
where $\log$ is the natural logarithm.

**Theorem.** For every $0<\varepsilon\le\frac1{100}$,
$$
3\varepsilon^3(1-25\varepsilon)^2\,\Lambda(\varepsilon)\ \le\ p(\varepsilon)\ \le\ 3\varepsilon^3(1+25\varepsilon)^2\,\Lambda(\varepsilon).
$$

**Corollary.**

1. For $0<\varepsilon\le\frac1{100}$ we have $|p(\varepsilon)-3\varepsilon^3\Lambda(\varepsilon)|\le170\,\varepsilon^4\Lambda(\varepsilon)$. So
   $p(\varepsilon)=3\varepsilon^3\Lambda(\varepsilon)+O(\varepsilon^4\log(1/\varepsilon))$ as $\varepsilon\to0$.
2. $\displaystyle\frac{p(\varepsilon)}{3\varepsilon^3}-\log\frac1\varepsilon\to\log\frac2{\sqrt3}+\frac32$ as $\varepsilon\to0$.
3. $\displaystyle\frac{p(\varepsilon)}{\varepsilon^3\log(1/\varepsilon)}\to3$ and $\displaystyle\frac{p(\varepsilon)}{\varepsilon^3}\to\infty$ as $\varepsilon\to0$.

The last limit has a consequence in the terms of [1]. The box around the target has volume $\varepsilon^3$, but its probability is not at most a
constant times $\varepsilon^3$. So the vector of three empirical moments of four uniform points has no density that is bounded near the target.

**Exact matches.** If $x_1+x_2+x_3+x_4=0$, then
$$
x_1^3+x_2^3+x_3^3+x_4^3=3(x_1+x_2)(x_1+x_3)(x_1+x_4).
$$
So the third moment vanishes exactly when the points split into two opposite pairs, and $u^2+v^2=2/3$ is what
remains of the condition on squares.

## 3. A worked example

Take $\varepsilon=1/100$. All three averages must be within $0.005$ of $0$, $1/3$ and $0$. Then
$$
\Lambda=4.6052+0.1438+1.5=6.2490,\qquad 3\varepsilon^3\Lambda=1.8747\cdot10^{-5}.
$$
The theorem guarantees $1.0545\cdot10^{-5}\le p\le2.9293\cdot10^{-5}$. So the event happens roughly once in fifty thousand trials.
A numerical integration by a different route (Section 7) gives $p\approx1.87491\cdot10^{-5}$, about one part in ten thousand above
$3\varepsilon^3\Lambda$. For smaller $\varepsilon$ the guaranteed range narrows: at $\varepsilon=1/1000$ it is about $5$ percent on either side.

## 4. Proof: four steps of exact reduction

Fix $0<\varepsilon\le1/100$.

**Step 1. Linear coordinates.** Write the four points as
$$
x_1=a-b-c+d,\quad x_2=a-b+c-d,\quad x_3=a+b-c-d,\quad x_4=a+b+c+d .
$$
The determinant of this map has absolute value $16$. The four points have joint density $1/16$ on the cube, so the two factors
cancel, and $p(\varepsilon)$ is the volume of the corresponding set of $(a,b,c,d)$. With $s=a^2+b^2+c^2+d^2$ one checks
$$
\frac14\sum x_i=a,\qquad \frac14\sum x_i^2=s,\qquad \frac14\sum x_i^3=3as-2a^3+6bcd .
$$
Let $S$ be the set of all real $(a,b,c,d)$ with
$$
|a|\le\frac\varepsilon2,\qquad \left|s-\frac13\right|\le\frac\varepsilon2,\qquad |3as-2a^3+6bcd|\le\frac\varepsilon2 .
$$

**Step 2. The cube imposes nothing.** We show that all points of $S$ have $|x_i|<1$. On $S$ we have $|a|\le0.005$ and $s\le0.3384$. Also
$6|bcd|\le\frac\varepsilon2+|a|\,|3s-2a^2|\le0.0101$. If $|b|,|c|,|d|$ were all larger than $0.12$, then $6|bcd|$ would exceed $0.0103$. So one of them is at most $0.12$.
The squares of the other two add up to at most $s$, so their absolute values add up to at most $\sqrt{2s}<0.87$. Hence
$|x_i|\le|a|+|b|+|c|+|d|\le0.005+0.12+0.87<1$. Therefore $p(\varepsilon)=\operatorname{vol}(S)$.

**Step 3. Symmetry.** The set $S$ does not change when $b,c,d$ are permuted, or when $a$ and one of $b,c,d$ change sign together. These
maps preserve volume. Three sign changes and six orders give $48$ copies of
$$
D=S\cap\{0<b<c<d\},
$$
which are disjoint and cover $S$ up to a set of volume zero, where one of $b,c,d$ vanishes or two of them have the same absolute value. So $p(\varepsilon)=48\operatorname{vol}(D)$.

**Step 4. Coordinates with a constant Jacobian.** On $D$ put
$$
y=\frac cd,\qquad \sigma=c^2+d^2,\qquad t=\frac b{1+y^2}.
$$
Then $0<y<1$ and $t>0$. At fixed $d$ we have $dc=d\cdot dy$. At fixed $y$ we have $\sigma=(1+y^2)d^2$, so the length elements in $d$ and $\sigma$ satisfy
$d\cdot\mathrm d(d)=\mathrm d\sigma/(2(1+y^2))$. Finally $\mathrm db=(1+y^2)\,\mathrm dt$. The factors $1+y^2$ cancel, and
$$
\mathrm da\,\mathrm db\,\mathrm dc\,\mathrm dd=\frac12\,\mathrm da\,\mathrm dt\,\mathrm dy\,\mathrm d\sigma,\qquad bcd=ty\sigma .
$$
In these coordinates $s=a^2+(1+y^2)^2t^2+\sigma$, and $D$ is described by $0<y<1$, $t>0$, $\sigma>0$, the condition $b<c$, which reads
$$
(1+y^2)^3t^2<y^2\sigma, \qquad\qquad (1)
$$
and
$$
|a|\le\frac\varepsilon2,\qquad\left|s-\frac13\right|\le\frac\varepsilon2,\qquad|3as-2a^3+6ty\sigma|\le\frac\varepsilon2. \qquad\qquad (2)
$$

Since $a$ and $t$ are small and $\sigma$ is close to $1/3$, the last condition is close to $|a+2ty|\le\varepsilon/2$. The next section makes this precise.

## 5. Proof: comparison with a simple region

For $E>0$ and $\beta>0$ let $I(E,\beta)$ be the volume of the set of $(y,t,a)$ with
$$
0<y<1,\qquad 0<t<\beta y,\qquad|a|\le\frac E2,\qquad|a+2ty|\le\frac E2 .
$$
Put
$$
E_\pm=\varepsilon(1\pm25\varepsilon),\qquad \beta_+=\frac{1+\varepsilon}{\sqrt3},\qquad \beta_-=\frac{1-10\varepsilon}{\sqrt3}.
$$
We show
$$
\frac\varepsilon2\,I(E_-,\beta_-)\le\operatorname{vol}(D)\le\frac\varepsilon2\,I(E_+,\beta_+). \qquad\qquad (3)
$$
For fixed $(y,t,a)$ the condition $|s-\frac13|\le\frac\varepsilon2$ says that $\sigma$ lies in an interval of length $\varepsilon$. So for the upper bound it
is enough that every point of $D$ has $(y,t,a)$ in the region of $I(E_+,\beta_+)$. For the lower bound it is enough that for every
$(y,t,a)$ in the region of $I(E_-,\beta_-)$ the whole interval of $\sigma$ belongs to $D$. In both parts we use
$$
3as-2a^3=a+R,\qquad R=3a\left(s-\frac13\right)-2a^3,\qquad |R|\le\frac\varepsilon2\cdot1.505\,\varepsilon=0.7525\,\varepsilon^2,
$$
which follows from the first two conditions in (2) and $a^2\le\varepsilon^2/4\le\varepsilon/400$.

**Upper bound.** Take a point of $D$. Since $b<c<d$ we have $\sigma>2b^2$, so $\sigma\ge\frac23(\frac13-\frac\varepsilon2-a^2)\ge0.2188$. Also
$\sigma\le\frac13+\frac\varepsilon2$. The last condition in (2) gives $6ty\sigma\le\varepsilon+|R|\le1.0076\,\varepsilon$, so $ty\le0.7676\,\varepsilon$. By (1), $t^2<y^2\sigma$, so
$t\le0.5818\,y$. Multiplying by $t$ gives $t^2\le0.4467\,\varepsilon$, hence $b^2\le4t^2\le1.7868\,\varepsilon$. It follows that
$$
\left|\sigma-\frac13\right|\le\frac\varepsilon2+a^2+b^2\le2.29\,\varepsilon .
$$
Now
$$
a+2ty=(a+R+6ty\sigma)-R-6ty\left(\sigma-\frac13\right),
$$
so
$$
|a+2ty|\le\frac\varepsilon2+0.7525\,\varepsilon^2+6\cdot0.7676\cdot2.29\,\varepsilon^2\le\frac\varepsilon2+12.5\,\varepsilon^2=\frac{E_+}2 .
$$
Moreover $t^2<y^2(\frac13+\frac\varepsilon2)\le\frac13(1+\varepsilon)^2y^2=\beta_+^2y^2$. So $(y,t,a)$ lies in the region of $I(E_+,\beta_+)$.

**Lower bound.** Take $(y,t,a)$ in the region of $I(E_-,\beta_-)$ and any $\sigma$ with $|s-\frac13|\le\frac\varepsilon2$. Then
$2ty\le|a+2ty|+|a|\le\varepsilon$, so $ty\le\varepsilon/2$. As $t<\beta_-y\le0.578\,y$, we get $t^2\le0.289\,\varepsilon$ and $b^2\le4t^2\le1.156\,\varepsilon$. So
$|\sigma-\frac13|\le1.66\,\varepsilon$, and in particular $\sigma>0.3$. Therefore
$$
|3as-2a^3+6ty\sigma|=\left|(a+2ty)+R+6ty\left(\sigma-\frac13\right)\right|\le\frac{E_-}2+0.7525\,\varepsilon^2+4.98\,\varepsilon^2\le\frac\varepsilon2 .
$$
This is the last condition in (2). It remains to verify (1).

- If $y^2\le3\varepsilon$, then $(1+y^2)^3t^2\le(1+3\varepsilon)^3\cdot\frac13(1-10\varepsilon)^2y^2$. For $\varepsilon\le\frac1{100}$ we have $(1+3\varepsilon)^3\le1+9.28\,\varepsilon$ and
  $(1-10\varepsilon)^2\le1-19\varepsilon$, so the product is at most $\frac13(1-9.72\,\varepsilon)y^2<(\frac13-1.66\,\varepsilon)y^2\le\sigma y^2$.
- If $y^2>3\varepsilon$, then $y^2\cdot(1+y^2)^3t^2\le8(ty)^2\le2\varepsilon^2<0.3\cdot9\,\varepsilon^2<\sigma y^4$. Divide by $y^2$.

So the point belongs to $D$. This proves (3).

## 6. Proof: the integral and the conclusion

**The simple region.** Let $0<E\le2\beta$. For given $y$ and $t$ the admissible $a$ form the interval from $-\frac E2$ to $\frac E2-2ty$. It has length $E-2ty$ if this is positive;
otherwise it is empty or a single point. Put $q=\sqrt{E/(2\beta)}\le1$.

- For $y\le q$ we have $2ty\le E$ on the whole range $0<t<\beta y$, and the integral over $t$ is $E\beta y-\beta^2y^3$.
- For $y\ge q$ the length is zero beyond $t=E/(2y)\le\beta y$, and the integral over $t$ is $E^2/(4y)$.

Integrating over $y$ gives
$$
I(E,\beta)=\frac{E\beta q^2}2-\frac{\beta^2q^4}4+\frac{E^2}4\log\frac1q
=\frac{E^2}4-\frac{E^2}{16}+\frac{E^2}8\log\frac{2\beta}E
=\frac{E^2}8\left(\log\frac{2\beta}E+\frac32\right).
$$

**Conclusion.** The condition $E_\pm\le2\beta_\pm$ holds for $\varepsilon\le1/100$. By (3) and $p(\varepsilon)=48\operatorname{vol}(D)$,
$$
3\varepsilon E_-^2\left(\log\frac{2\beta_-}{E_-}+\frac32\right)\le p(\varepsilon)\le3\varepsilon E_+^2\left(\log\frac{2\beta_+}{E_+}+\frac32\right).
$$
Finally
$$
\frac{2\beta_+}{E_+}=\frac2{\sqrt3\,\varepsilon}\cdot\frac{1+\varepsilon}{1+25\varepsilon}\le\frac2{\sqrt3\,\varepsilon}\le
\frac2{\sqrt3\,\varepsilon}\cdot\frac{1-10\varepsilon}{1-25\varepsilon}=\frac{2\beta_-}{E_-},
$$
and $\log\frac2{\sqrt3\,\varepsilon}+\frac32=\Lambda(\varepsilon)$. This proves the theorem. $\square$

**The corollary.** For $\varepsilon\le\frac1{100}$ both $(1+25\varepsilon)^2-1$ and $1-(1-25\varepsilon)^2$ are at most $50\varepsilon+625\varepsilon^2\le56.25\,\varepsilon$, and
$3\cdot56.25<170$. This is part 1. Part 2 follows since $\varepsilon\Lambda(\varepsilon)\to0$, and part 3 follows from part 2 since $\log(1/\varepsilon)\to\infty$. $\square$

## 7. What is checked, and how

**Lean checks** the theorem for every $0<\varepsilon\le1/100$, for the probability itself: four independent uniform points, modelled as the product of
four copies of Lebesgue measure conditioned on $[-1,1]$, and moments defined as integrals. It also checks all three parts of the corollary, the reformulation as
a four-dimensional volume divided by $16$, the version for any four random variables whose joint law is that product, the positivity of the lower bound, and the statement that four
numbers with sum zero have third power sum zero exactly when they split into opposite pairs. Every step of Sections 4 to 6 is part of this formal proof, including the change of
variables and the $48$ symmetric pieces.

**Only written:** the remark that the vector of moments has no bounded density near the target, the condition $u^2+v^2=2/3$ for exact matches, the discussion of near misses in Section 1, everything in Section 8 (the comparison with the known density, the short derivation from it and the remark on saddle points), and the numbers in the worked example.

**Only computed:** two numerical checks, in floating-point arithmetic without error bounds. One integrates the known density described in Section 8 and does not use our coordinates. For
$\varepsilon=0.01,\ 0.005,\ 0.002,\ 0.001,\ 0.0001$ its values lie between the two bounds. They also suggest that the true relative error is of order $\varepsilon^2$, much smaller than what we prove. The other is a
simulation with two billion samples, which agrees within its random error.

## 8. Prior work and credit

**The source of the logarithm is known.** Suppose four points come from a normal law. Their sample skewness is the third central moment divided by the $3/2$ power of the second. In our coordinates it is
$6bcd/(b^2+c^2+d^2)^{3/2}$, a function of the direction of $(b,c,d)$ alone, and that direction is uniform on the sphere. McKay [2] found the density of this skewness in 1933. Lawford [3, Corollary 2] restates it, for $0<|S|<2/\sqrt3$, as
$$
\frac1{2\sqrt3}\;{}_2F_1\left(\frac13,\frac23;1;1-\frac{3S^2}4\right),
$$
and notes its logarithmic singularity at $S=0$. The absolute value of this skewness is never larger than $2/\sqrt3$, so the density is $0$ outside this range. We read [3] but not [2], which we know through [3].

**What an expert would find routine.** The whole expansion follows from this density in a few lines. Write $g$ for this density. By Step 2 the cube imposes no condition when $0<\varepsilon\le1/100$. So in the box around the target the vector $(m_1,m_2,m_3)$ of empirical moments has the exact density
$$
\frac{2\pi}{v}\;g\left(\frac{w}{v^{3/2}}\right),\qquad v=m_2-m_1^2,\qquad w=m_3-3m_1m_2+2m_1^3 .
$$
In the box $|w|/v^{3/2}<0.06$, so only arguments of $g$ near $0$ occur. The known behaviour of ${}_2F_1$ near $1$ turns this into $(3+O(\varepsilon))\log\frac2{\sqrt3\,|w|}+O(\varepsilon)$, and integrating over the box gives $p(\varepsilon)=3\varepsilon^3\Lambda(\varepsilon)+O(\varepsilon^4\log(1/\varepsilon))$, constant included. The logarithm is also an instance of general theory: on the sphere the product $bcd$ has six saddle points at height $0$, and a saddle point in two dimensions gives a density a logarithmic singularity [4, Proposition 1]. Mulholland [5] developed such a theory for sampling distributions; we know that paper only through its abstract and through [3].

What we add is the link to Peled's request, two-sided bounds with explicit constants for every $0<\varepsilon\le1/100$, and an elementary proof that uses no special functions and is checked by machine.

Peled's paper [1] introduced the question and the notation. We found no earlier statement of this expansion or of explicit bounds. Novelty is not established.

## 9. Limits

- This is one small case. It does not bear on the main interest of [1], how many points are needed for a given number of moments.
- The factor $25$ and the range $\varepsilon\le1/100$ were chosen for a simple proof. We did not try to optimise them.
- We do not prove the next term of the expansion.

## References

1. R. Peled, *Simple universal bounds for Chebyshev-type quadratures*, Journal of Approximation Theory 162 (2010), 2317–2348,
   [doi:10.1016/j.jat.2010.08.002](https://doi.org/10.1016/j.jat.2010.08.002). We read [arXiv:0903.4625v2](https://arxiv.org/abs/0903.4625v2), and page and theorem numbers refer to it.
2. A. T. McKay, *The distribution of $\sqrt{\beta_1}$ in samples of four from a normal universe*, Biometrika 25 (1933), 204–210,
   [doi:10.2307/2332278](https://doi.org/10.2307/2332278).
3. S. Lawford, *Exact finite-sample geometry of the Jarque–Bera statistic: support, discriminants and elliptic integrals*,
   [arXiv:2609.29976v1](https://arxiv.org/abs/2609.29976v1), 24 September 2026.
4. M. Kastner, O. Schnetz, S. Schreiber, *Nonanalyticities of the entropy induced by saddle points of the potential energy landscape*, Journal of Statistical Mechanics (2008), P04025, [doi:10.1088/1742-5468/2008/04/P04025](https://doi.org/10.1088/1742-5468/2008/04/P04025). We read [arXiv:0803.1550v2](https://arxiv.org/abs/0803.1550v2).
5. H. P. Mulholland, *On singularities of sampling distributions, in particular for ratios of quadratic forms*, Biometrika 57 (1970), 155–174, [doi:10.1093/biomet/57.1.155](https://doi.org/10.1093/biomet/57.1.155).
