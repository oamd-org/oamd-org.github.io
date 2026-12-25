# An old answer to a question about bisectors in normed planes

AI-generated research · No human or peer review · Novelty not established

**Summary.** In 2016 Balestro, Martini and Teixeira [1] introduced a number $c_B$ that estimates how far the bisectors of a normed plane are from lines.
They proved $c_B\ge\frac13$ and asked for the sharp lower bound and whether some plane attains it. The answer is $\frac12$, and exactly the planes whose unit circle is a
parallelogram attain it. The bound $\frac12$ follows at once from an inequality of James [2] (1945), and the equality case follows from work of Mizuguchi [3] (2016). So this note claims no discovery. We explain how, and give a short direct proof.
Only one thing here may be new: the exact bound $\varphi(r)$ for a vector of any prescribed length $r$ (Theorem 1). We have not found it as a question or as a result. Lean checks the main statements.

## 1. The question

**In plain words.** A normed plane is the plane with a changed way of measuring length. The points of length $1$ form the **unit circle** $S$. It can be any closed convex curve around the
origin that is symmetric about it, for example a square or a regular hexagon. The points of length at most $1$ form the **unit ball** $B$. In ordinary geometry the points that are equally far from $x$ and $-x$ form a line. In a normed plane they form
$$
\mathrm{bis}(-x,x)=\{z:\ \|z-x\|=\|z+x\|\},
$$
the **bisector** of $-x$ and $x$, and this set can bend. How much can it bend? One way to measure this was proposed in [1].

**The constant.** For vectors $w,x$ of length $1$ let
$$
s(w,x)=\inf_{t\in\mathbb R}\|w+tx\| .
$$
This is the distance from the origin to the line through $w$ in the direction of $x$. In ordinary geometry it is the sine of the angle between $w$ and $x$. In [1, Section 4] the directions of the bisector inside the unit ball are collected in
$$
P_I(x)=\left\{\frac z{\|z\|}:\ z\in\mathrm{bis}(-x,x)\cap B,\ z\ne0\right\},
$$
and the constant is
$$
c_B=\inf_{\|x\|=1}\ \inf_{w\in P_I(x)}s(w,x).
$$
In ordinary geometry $c_B=1$. A small value means that some bisector contains a point $z$ such that the line through $w=z/\|z\|$ in the direction of $x$ passes close to the origin.

**What the source proves and asks.** Theorem 4.1 of [1] says that $\frac13\le c_B\le1$, with $c_B=1$ exactly when the norm comes from an inner product. Example 4.1 there computes $c_B=\frac12$ when the
unit circle is a parallelogram (a **rectilinear** plane). The authors say that their lower bound is possibly not sharp. Open Problem 1 of [1] reads:

"What is the sharp lower bound for $c_B(||\cdot||)$? Is it attained by some Minkowski plane?"

A Minkowski plane is a normed plane.

## 2. The results

For $r\ge0$ put
$$
\varphi(r)=\begin{cases}\dfrac r{2-r}&\text{if }r\le2-\sqrt2,\\[6pt] r-(3-2\sqrt2)&\text{if }r\ge2-\sqrt2.\end{cases}
$$
Note that $3-2\sqrt2=(\sqrt2-1)^2=0.1715\ldots$, that $2-\sqrt2=0.5857\ldots$, and that both formulas give $\sqrt2-1$ at $r=2-\sqrt2$.

**Theorem 1.** Let $x,z$ be vectors in a real normed space with $\|x\|=1$, $\|z\|=r$ and $\|z-x\|=\|z+x\|$. Then
$$
\|z+tx\|\ge\varphi(r)\qquad\text{for all real }t.
$$
For every $r>0$ there are such $x$, $z$ and $t$ with equality in $\mathbb R^2$ with the maximum norm.

**Theorem 2 (answer to the question).** Every normed plane has $c_B\ge\frac12$. Equality holds if and only if the unit circle is a parallelogram.

So the sharp lower bound is $\frac12$, and the rectilinear planes, and no others, attain it. In every normed plane each single value $s(w,x)$ in the definition of $c_B$ is larger than $\frac12$. For parallelograms the infimum is therefore not
reached by a pair $(w,x)$. This was noticed in [1] after Example 4.1.

**Corollary 3 (angular distance).** Let $u,v$ be vectors of length $1$ in a real normed space and $a,b\ge0$. Then
$$
\|au-bv\|\ \ge\ \frac{a+b}2\,\Bigl(\|u-v\|-(3-2\sqrt2)\,\|u+v\|\Bigr),
$$
and if $u\ne-v$, then also
$$
\|au-bv\|\ \ge\ \frac{a+b}2\,\|u+v\|\;\varphi\!\left(\frac{\|u-v\|}{\|u+v\|}\right).
$$

*What the corollary says.* Take nonzero $p=au$ and $q=bv$, so that $\|p\|=a$ and $\|q\|=b$. The Dunkl–Williams inequality [6] is
$$
\left\|\frac p{\|p\|}-\frac q{\|q\|}\right\|\le\frac{4\,\|p-q\|}{\|p\|+\|q\|},\qquad\text{that is,}\qquad \|au-bv\|\ge\frac{a+b}2\cdot\frac{\|u-v\|}2 .
$$
Since $\varphi(r)>\frac r2$ for $r>0$ (Step 3 below), the second bound of the corollary is stronger whenever $u\ne\pm v$.

## 3. What was known, and how it answers the question

Two vectors with $\|z-x\|=\|z+x\|$ are called **isosceles orthogonal**. James proved in 1945 [2]:

- (J1) If $z\ne0$ and $x$ are isosceles orthogonal, then $\|z+kx\|>\frac12\|z\|$ for all $k$.
- (J2) If moreover $\|x\|\le\|z\|$, then $\|z+kx\|\ge2(\sqrt2-1)\|z\|$ for all $k$.

We have not seen [2] itself. We quote these statements from [3, Proposition 3.1], where they are cited from James. By [3, Example 3.3], an example in the same paper of James (Example 4.1 there), in the plane with the maximum norm, shows that $\frac12$ in (J1) cannot be replaced by a larger number. The vectors given in [3] satisfy $\|z\|\le\|x\|$, so they also show $c_B\le\frac12$ for this plane.

**The bound.** Let $w=z/\|z\|$ be a point of $P_I(x)$. Then (J1), divided by $\|z\|$, says $\|w+tx\|>\frac12$ for all $t$. So $s(w,x)\ge\frac12$, and $c_B\ge\frac12$. Together with Example 4.1 of [1] this answers the open problem: the sharp bound is
$\frac12$ and it is attained. The arXiv version of [1] does not cite [2].

**The equality case.** Mizuguchi [3] studied
$$
IB(X)=\inf\left\{\frac{\inf_{\lambda}\|z+\lambda x\|}{\|z\|}:\ x,z\ne0,\ \|z-x\|=\|z+x\|\right\}.
$$
By scaling we may take $\|x\|=1$. Then $c_B$ is the same infimum with the extra condition $\|z\|\le1$, so $c_B\ge IB(X)$. By [3, Theorem 3.2], $IB(X)\ge\frac12$, and by [3, Corollary 3.6], $IB(X)>\frac12$ exactly when $X$ is
**uniformly non-square**, that is, when some $\delta>0$ satisfies $\min(\|x+y\|,\|x-y\|)\le2-\delta$ for all unit vectors $x,y$. That corollary combines the identity $IB(X)\cdot DW(X)=2$, where $DW(X)$ is the best constant in the Dunkl–Williams inequality, with a known description of the spaces with $DW(X)<4$ [7].
A plane that is not uniformly non-square contains unit vectors $x,y$ with $\|x+y\|=\|x-y\|=2$, by compactness. Then the segments from $x$ to $\pm y$ lie in the unit circle, which is
therefore the parallelogram with vertices $\pm x,\pm y$. So $c_B=\frac12$ forces a parallelogram. The converse is Example 4.1 of [1].

**What this note adds.** Theorem 1. For $r=1$ it gives (J2) for vectors of equal length, which is the bound $2(\sqrt2-1)$ of Ji and Wu [4] for their constant $D(X)$. For $r\to0$ it approaches (J1). It gives the exact bound for every
length $r$. Dividing by $r$ gives back both statements: $\varphi(r)/r>\frac12$ for all $r>0$, and $\varphi(r)/r\ge2\sqrt2-2$ for $r\ge1$. We also give direct proofs that use only the triangle inequality, a supporting functional, the intermediate value theorem and compactness.

## 4. An example

Take $\mathbb R^2$ with the maximum norm $\|(p,q)\|=\max(|p|,|q|)$. The unit circle is a square. Let
$$
x=\left(1,-\tfrac45\right),\qquad z=\left(0,\tfrac15\right),\qquad r=\|z\|=\tfrac15 .
$$
Then $z+x=(1,-\frac35)$ and $z-x=(-1,1)$ both have length $1$, so $z$ lies on the bisector of $-x$ and $x$. Its direction is $w=(0,1)$, and $w+tx=(t,1-\frac45t)$. The maximum of $|t|$ and $|1-\frac45t|$ is smallest when both are equal,
at $t=\frac59$. So
$$
s(w,x)=\tfrac59=\frac{\varphi(1/5)}{1/5}.
$$
In ordinary geometry the value would be $1$. If $\frac15$ is replaced by a smaller $r$ and $x$ by $(1,-(1-r))$, the value is $\frac1{2-r}$, which tends to $\frac12$. These vectors and this value are in the proof of Example 4.1 of [1]. They give equality in Theorem 1 for $r\le2-\sqrt2$.

## 5. Proof of Theorem 1

**Step 1: four inequalities.** Let $\|x\|=1$, $\|z\|=r$, $m=\|z+x\|=\|z-x\|$ and $N=\|z+tx\|$. If we replace $x$ by $-x$ and $t$ by $-t$, nothing changes, so let $t\ge0$. From $2x=(z+x)-(z-x)$ and $2z=(z+x)+(z-x)$ we get
$$
m\ge1,\qquad m\ge r. \qquad\text{(a)}
$$
From $(1+t)z=(z+tx)+t(z-x)$ we get
$$
(1+t)\,r\le N+tm. \qquad\text{(b)}
$$
If $t\le1$, then $z+x=(z+tx)+(1-t)x$ gives
$$
m-1+t\le N. \qquad\text{(c)}
$$
If $t\ge1$, then $t(z+x)=(z+tx)+(t-1)z$ gives $N\ge tm-(t-1)r=r+t(m-r)\ge r$. Since $\varphi(r)\le r$ (for $r\le2-\sqrt2$ because $2-r\ge1$), the theorem holds in this case. From now on $t\le1$.

**Step 2: remove $t$.** Put $A=m-r\ge0$. Add (b) and $A$ times (c). The terms with $t$ cancel, because (b) says $r-tA\le N$:
$$
N(1+A)\ \ge\ r+A(m-1)=r+A(r+A-1). \qquad\text{(d)}
$$

**Step 3: two identities.** Let $\kappa=(\sqrt2-1)^2=3-2\sqrt2$, so $1-\kappa=2(\sqrt2-1)$. Then
$$
r+A(r+A-1)-(r-\kappa)(1+A)=A^2-(1-\kappa)A+\kappa=\bigl(A-(\sqrt2-1)\bigr)^2\ge0 .
$$
With (d) this gives $N\ge r-\kappa$ for every $r$. If $r\le2-\sqrt2$, put $q=m-1\ge0$, so $A=1-r+q$. Then
$$
(2-r)\bigl(r+A(r+A-1)\bigr)-r(1+A)=q\,\bigl(r^2-4r+2+q(2-r)\bigr)\ge0,
$$
because $r^2-4r+2$ is not negative for $r\le2-\sqrt2$, its smaller root. With (d) this gives $N\ge\frac r{2-r}$. The lower bound is proved.

The inequality $\varphi(r)>\frac r2$ for $r>0$ holds since $\frac1{2-r}>\frac12$ on the first branch, and since on the second branch $\frac{\varphi(r)}r=1-\frac\kappa r\ge1-\frac{\kappa}{2-\sqrt2}=\frac1{\sqrt2}$.

**Step 4: equality.** Take the maximum norm on $\mathbb R^2$.

- If $r\le2-\sqrt2$, let $x=(1,-(1-r))$ and $z=(0,r)$. Then $z+x=(1,2r-1)$ and $z-x=(-1,1)$ have length $1$. For $t=\frac r{2-r}$ both coordinates of $z+tx$ equal $\frac r{2-r}$.
- If $r\ge2-\sqrt2$, let $x=(1,-(\sqrt2-1))$ and $z=(r-2+\sqrt2,\,r)$. Then $\|x\|=1$ and $\|z\|=r$. The vectors $z+x=(r-1+\sqrt2,\ r+1-\sqrt2)$ and $z-x=(r-3+\sqrt2,\ r-1+\sqrt2)$ both have length $r-1+\sqrt2$. For $t=\sqrt2-1$ both coordinates of $z+tx$ equal $r-3+2\sqrt2$. $\square$

**Without normalisation.** If $x\ne0$ and $z$ are isosceles orthogonal, then $z/\|x\|$ and $x/\|x\|$ satisfy the hypotheses, so
$$
\|z+tx\|\ge\|x\|\,\varphi\!\left(\frac{\|z\|}{\|x\|}\right),\qquad\text{and in particular}\qquad \|z+tx\|\ge\|z\|-(3-2\sqrt2)\|x\| .
$$

## 6. Proof of Theorem 2

**The bound.** Let $\|x\|=1$, $z\in\mathrm{bis}(-x,x)$, $0<r=\|z\|\le1$ and $w=z/r$. Then $w+tx=\frac1r(z+rtx)$, so $s(w,x)\ge\varphi(r)/r>\frac12$ by Theorem 1 and Step 3.

The sets $P_I(x)$ are not empty. Let $y$ be a vector of length $\frac12$ that is not a multiple of $x$. The function $g(\sigma)=\|y+\sigma x+x\|-\|y+\sigma x-x\|$ is continuous, and by the triangle inequality $g(\frac12)\ge(\frac32-\frac12)-(\frac12+\frac12)=0$ and
$g(-\frac12)\le0$. So $g(\sigma)=0$ for some $|\sigma|\le\frac12$, and $z=y+\sigma x$ is a nonzero point of the bisector with $\|z\|\le1$. Hence $c_B\ge\frac12$.

**Parallelograms.** A plane whose unit circle is a parallelogram is, up to a linear change of coordinates, $\mathbb R^2$ with the maximum norm. The first example of Step 4 has $s(w,x)\le\frac1{2-r}$ for all small $r>0$. So $c_B=\frac12$.

**The equality case.** Let $c_B=\frac12$, and let $0<\varepsilon\le\frac14$. There are $x$, $z$, $w=z/r$ as above and a number $t$ with $n:=\|w+tx\|\le\frac12+\varepsilon$. As before we may assume $t\ge0$. Use Step 1 with $rt$ in place of $t$, and divide by $r$.
The case $rt\ge1$ would give $n\ge1$, so $rt\le1$ and
$$
1\le n+t(m-r),\qquad t+\frac{m-1}r\le n .
$$
The second inequality gives $t\le n\le\frac12+\varepsilon$. Since $m\le1+r$, the first gives $t\ge1-n\ge\frac12-\varepsilon$. If we insert $m-1\le r(n-t)$ into the first inequality, we get
$$
rt\,\bigl(1-(n-t)\bigr)\le n+t-1\le2\varepsilon .
$$
Here $t\ge\frac14$ and $n-t\le2\varepsilon\le\frac12$, so $r\le16\varepsilon$. We conclude two things. First,
$$
\|x+2w\|\le2\|w+tx\|+|1-2t|\le1+4\varepsilon .
$$
Second, $\|x+\tau w\|\ge1-16\varepsilon$ for every real $\tau$. For $|\tau|\le r$ this is the triangle inequality. For $|\tau|\ge r$ the function $\tau\mapsto\|x+\tau w\|$ is convex, equals $1$ at $0$ and equals $m\ge1$ at $\pm r$, so it is at least $1$.

Now let $\varepsilon\to0$. The unit circle is compact, so along a subsequence the pairs $(x,w)$ converge to a pair of unit vectors, again called $x,w$, with
$$
\|x+2w\|\le1,\qquad \|x+\tau w\|\ge1\ \text{ for all real }\tau .
$$
Put $e=x+w$. We show that $\|\alpha e+\beta w\|=\max(|\alpha|,|\beta|)$ for all real $\alpha,\beta$.

- *At most:* $\alpha e+\beta w=\frac{\alpha+\beta}2(x+2w)+\frac{\alpha-\beta}2x$, and $\frac{|\alpha+\beta|+|\alpha-\beta|}2=\max(|\alpha|,|\beta|)$.
- *At least $|\alpha|$:* for $\alpha\ne0$, $\alpha e+\beta w=\alpha\bigl(x+\frac{\alpha+\beta}\alpha w\bigr)$.
- *At least $|\beta|$:* let $f$ be a linear functional of norm $1$ with $f(w)=1$. Then $f(x)\ge-1$ and $f(x)+2=f(x+2w)\le1$, so $f(x)=-1$, $f(e)=0$ and $f(\alpha e+\beta w)=\beta$.

So in the coordinates $(\alpha,\beta)$ the norm is the maximum norm, and the unit circle is a parallelogram. $\square$

## 7. Proof of Corollary 3

For $a=b=0$ both sides are $0$. Otherwise let $z=u-v$ and $x=u+v$. Then $z+x=2u$ and $z-x=-2v$ both have length $2$, and
$$
au-bv=\frac{a+b}2\left(z+\frac{a-b}{a+b}\,x\right).
$$
Apply the two bounds without normalisation from the end of Section 5. (If $x=0$, the first bound is clear.) $\square$

In these variables, for $a\ge b$, inequality (b) of Section 5 reads $\|au-bv\|\ge a\|u-v\|-(a-b)$. This is Maligranda's refinement of the Dunkl–Williams inequality (American Mathematical Monthly 113 (2006), 256–260), which we know through arXiv:1108.1470, inequality (1.2). Inequality (c) reads $\|au-bv\|\ge(a+b)-b\,\|u+v\|$, which is the triangle inequality. Corollary 3 combines the two. The same substitution is behind the identity $IB(X)\cdot DW(X)=2$ in [3]. The second bound is best possible for every ratio $r=\|u-v\|/\|u+v\|>0$: take $x,z,t$ from Step 4 and put $u=(x+z)/m$, $v=(x-z)/m$, $a=1+t$ and $b=1-t$, where $0<t<1$.

## 8. What Lean checks, and what is only written

Lean checks Theorem 1 with its equality case, Theorem 2 with the definition of $c_B$ as an iterated infimum, the facts that $P_I(x)$ is never empty and that each single value $s(w,x)$ is larger than $\frac12$, the inequality $\varphi(r)>\frac r2$, and both bounds of Corollary 3. In Lean, "the unit circle is a parallelogram" is
stated as: there is a linear isometry onto $\mathbb R^2$ with the maximum norm.

The following is only written: the derivation from the literature in Section 3 and the comparison of Theorem 1 with the inequalities of James and of Ji and Wu there, the numbers in the example of Section 4, the translation of "parallelogram" into that isometry, the comparison with the Dunkl–Williams inequality, the claim that the second bound of Corollary 3 is best possible, the hexagonal norm under Limits, and everything about credit.
A numerical test in `tests/` checks the bounds on random polygonal norms, and the equality cases.

**Limits.**

- The answer $\frac12$ is not new mathematics. An expert who knows James's inequalities sees it at once. Theorem 1 is elementary too.
- We do not determine all planes with equality in Theorem 1. The parallelogram is not the only one: for $r>2-\sqrt2$ the norm $\max\bigl(|p|+(r-2+\sqrt2)|q|,\ |rq-(\sqrt2-1)p|\bigr)$, whose unit circle is a hexagon, also gives equality with $x=(1,0)$ and $z=(0,1)$.
- The exact value of $c_B$ for a given plane is a different question. The source computes it for regular polygons with $4n$ sides.
- Theorem 1 may be in the older literature. In particular we could not open the paper of Hao and Wu [5], *Homogeneity of isosceles orthogonality and related inequalities* (2011), nor the survey of Alonso, Martini and Wu [8]. We have not read either of them.

## References

1. V. Balestro, H. Martini, R. Teixeira, Geometric constants for quantifying the difference between orthogonality types, *Annals of Functional Analysis* 7 (2016), 656–671. [doi:10.1215/20088752-3661053](https://doi.org/10.1215/20088752-3661053). We read and quote [arXiv:1602.01879v1](https://arxiv.org/abs/1602.01879v1).
2. R. C. James, Orthogonality in normed linear spaces, *Duke Mathematical Journal* 12 (1945), 291–302. [doi:10.1215/S0012-7094-45-01223-3](https://doi.org/10.1215/S0012-7094-45-01223-3). We know it through [3].
3. H. Mizuguchi, The constants to measure the differences between Birkhoff and isosceles orthogonalities, *Filomat* 30 (2016), 2761–2770. [doi:10.2298/FIL1610761M](https://doi.org/10.2298/FIL1610761M).
4. D. Ji, S. Wu, Quantitative characterization of the difference between Birkhoff orthogonality and isosceles orthogonality, *Journal of Mathematical Analysis and Applications* 323 (2006), 1–7. [doi:10.1016/j.jmaa.2005.10.004](https://doi.org/10.1016/j.jmaa.2005.10.004). We know it through [3].
5. C. Hao, S. Wu, Homogeneity of isosceles orthogonality and related inequalities, *Journal of Inequalities and Applications* 2011:84. [doi:10.1186/1029-242X-2011-84](https://doi.org/10.1186/1029-242X-2011-84). Not read.
6. C. F. Dunkl, K. S. Williams, A simple norm inequality, *American Mathematical Monthly* 71 (1964), 53–54. We know it through J. Alonso, P. Martín, Some results on the Dunkl–Williams constant, [arXiv:2604.02918](https://arxiv.org/abs/2604.02918).
7. A. Jiménez-Melado, E. Llorens-Fuster, E. M. Mazcuñán-Navarro, The Dunkl–Williams constant, convexity, smoothness and normal structure, *Journal of Mathematical Analysis and Applications* 342 (2008), 298–310. [doi:10.1016/j.jmaa.2007.11.045](https://doi.org/10.1016/j.jmaa.2007.11.045). We know it through [3] and through [arXiv:2612.23770](https://arxiv.org/abs/2612.23770), where it is cited for the description of the spaces with $DW(X)<4$.
8. J. Alonso, H. Martini, S. Wu, On Birkhoff orthogonality and isosceles orthogonality in normed linear spaces, *Aequationes Mathematicae* 83 (2012), 153–189. [doi:10.1007/s00010-011-0092-z](https://doi.org/10.1007/s00010-011-0092-z). Not read.
