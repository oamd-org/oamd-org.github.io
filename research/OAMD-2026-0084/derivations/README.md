# Linhart's conjecture on the variance of the width of zonotopes

*A question from 1988 that a recent theorem on energies of point sets answers*

**Summary.** In 1988 Johann Linhart conjectured that regular zonotopes have the smallest variance of the width among all zonotopes in a space of the same dimension that are spanned by the same number of segments and have the same mean width. The conjecture is true. It follows from a theorem that S. Borodachov, P. Boyvalenkov, P. Dragnev, D. Hardin, E. Saff and M. Stoyanova published as a preprint in 2024 [2, Theorem 7.1]. Their paper treats energies of weighted point sets on spheres and does not mention Linhart's question. This note makes the link. It also gives a short elementary proof, which we wrote before we knew [2] and which uses the same steps, and a version of it that Lean has checked. We claim no discovery.

## 1. The question

**Zonotopes.** Take $n$ segments in $d$-dimensional space, given by vectors $u_1,\dots,u_n$, and add them. The result is the set of all points $t_1u_1+\dots+t_nu_n$ with $0\le t_i\le1$. It is called the *zonotope* spanned by the segments. We let every segment start at the origin. Moving a segment moves the zonotope and does not change its width. Two segments in the plane span a parallelogram. Three edges of a cube that meet in a corner span the cube.

**Width.** The *width* of a body in the direction of a unit vector $x$ is the distance between the two planes orthogonal to $x$ that touch the body from both sides. For the zonotope above the width is
$$b(x)=|u_1\cdot x|+\dots+|u_n\cdot x| .$$
A ball has the same width in all directions. A zonotope does not, and one can ask how much its width varies. Choose the direction $x$ at random, uniformly on the unit sphere. Write $E$ for the mean value. The variance of the width is $\operatorname{Var}(b)=E(b^2)-E(b)^2$.

The mean width is $E(b)=c_d\,(|u_1|+\dots+|u_n|)$ with a constant $c_d>0$ that depends only on the dimension. So zonotopes with the same total length of the segments have the same mean width.

**Regular zonotopes.** Linhart [1, p. 56] calls a zonotope *regular* if

- all $u_i$ have the same positive length,
- the vectors form a *eutactic star*: the $n\times d$ matrix with rows $u_1,\dots,u_n$ has columns that are orthogonal to each other and have the same norm,
- the lines spanned by any two of the vectors enclose the same angle.

Examples are the square, the regular hexagon and the cube. In space the four diagonals of the cube and the six diagonals of the icosahedron also give regular zonotopes. Today such a system of vectors is known as an equiangular tight frame. So regular is a property of the $n$ given segments and not of the body alone. The square spanned by its two sides is regular. The same square, spanned by its two sides and a third segment of length zero, is not.

**The conjecture.** Linhart proved that regular zonotopes have the smallest variance of the width among all zonotopes in the same space that are spanned by the same number of segments *of the same length* [1, p. 58]. For different lengths the paper states on p. 61:

"Vermutung: Die regulären d-Zonotope haben die kleinste Varianz der Breite unter allen d-Zonotopen, die von derselben Anzahl von Strecken aufgespannt werden und die gleiche mittlere Breite haben (d.h. die gleiche Summe der Längen der Strecken)."

In English: the regular $d$-zonotopes have the smallest variance of the width among all $d$-zonotopes that are spanned by the same number of segments and have the same mean width (that is, the same sum of the lengths of the segments).

## 2. The result

For $0\le s\le1$ put $f(s)=\sqrt{1-s}+\sqrt s\,\arcsin\sqrt s$. This function increases from $f(0)=1$ to $f(1)=\frac\pi2$.

**Theorem.** Let $n\ge d\ge2$, let $u_1,\dots,u_n$ be vectors in $d$-dimensional space, not all zero, and let $S=|u_1|+\dots+|u_n|$. Put $\sigma=\frac{n-d}{d(n-1)}$. Then $0\le\sigma<1$ and:

(a) $E(b^2)\ \ge\ \frac{2S^2}{\pi d}\left(\left(1-\frac1n\right)f(\sigma)+\frac{\pi}{2n}\right)$.

(b) Equality holds exactly when the zonotope spanned by $u_1,\dots,u_n$ is regular in the sense of Section 1.

**Corollary (Linhart's conjecture, with uniqueness).** Let $d\ge2$, and let $Z$ be a regular zonotope spanned by $n$ segments in $d$-dimensional space. Then every zonotope in this space that is spanned by $n$ segments and has the same mean width has at least the variance of the width of $Z$. The variances are equal only if the other zonotope is regular too.

The lengths may differ. Segments may be parallel or have length zero, and the zonotope may lie in a subspace of lower dimension. For many pairs $(n,d)$ with $n\ge d$ no regular zonotope exists. For example, at most three lines in the plane enclose pairwise equal angles. Then the conjecture says nothing, and (a) is a strict inequality.

## 3. A worked example

Take two segments in the plane with total length $2$. The mean width is $\frac4\pi\approx1.2732$ in every case.

- Lengths $1,1$ at a right angle (a square): the variance is $1+\frac2\pi-\frac{16}{\pi^2}\approx0.0155$.
- Lengths $1,1$ at an angle of $60$ degrees: about $0.0969$.
- Lengths $\frac32,\frac12$ at a right angle: about $0.1063$.
- Lengths $2,0$, a single segment: about $0.3789$.

Here $n=d=2$, so $\sigma=0$ and $f(\sigma)=1$. With $S=2$ the bound (a) is $E(b^2)\ge\frac4\pi\left(\frac12+\frac\pi4\right)=1+\frac2\pi$, which is the value of the square.

In space, divide the variance by the square of the mean width. This gives about $0.0103$ for the cube ($n=3$), $0.0057$ for the diagonals of the cube ($n=4$) and $0.0016$ for the diagonals of the icosahedron ($n=6$).

## 4. The proof

Write $u_i=Sw_ie_i$ with unit vectors $e_i$ and numbers $w_i\ge0$, so that $w_1+\dots+w_n=1$. If $u_i=0$, take any unit vector for $e_i$. Let $s_{ij}=(e_i\cdot e_j)^2$. This is the squared cosine of the angle between two lines, and $s_{ii}=1$.

**Step 1 (two segments; Linhart, pp. 59–60).** *For unit vectors $e,e'$ with $s=(e\cdot e')^2$ we have $E(|e\cdot x||e'\cdot x|)=\frac2{\pi d}f(s)$.*

We may replace $e'$ by $-e'$ and assume that the angle $a$ between $e$ and $e'$ is at most $\frac\pi2$. Project $x$ to a plane that contains $e$ and $e'$. The projection is $r(\cos\varphi,\sin\varphi)$ in coordinates with $e=(1,0)$ and $e'=(\cos a,\sin a)$. By symmetry $\varphi$ is uniform and independent of $r$. Since each coordinate of $x$ has mean square $\frac1d$, we have $E(r^2)=\frac2d$. So the mean in question is
$$\frac2d\cdot\frac1{2\pi}\int_0^{2\pi}|\cos\varphi||\cos(\varphi-a)|\,d\varphi=\frac2{\pi d}\left(\sin a+\left(\frac\pi2-a\right)\cos a\right),$$
and with $\cos a=\sqrt s$ the bracket is $f(s)$. Expanding $b(x)^2$ gives
$$E(b^2)=\frac{2S^2}{\pi d}\sum_{i,j}w_iw_jf(s_{ij}).\qquad(1)$$

**Step 2 (a tangent).** Put $s=\sin^2c$ with $0\le c\le\frac\pi2$. Then $f(s)=\cos c+c\sin c$, and the chain rule gives $f'(s)=\frac{c}{2\sin c}$. This is positive and strictly increasing in $c$, with limit $\frac12$ at $c=0$. So $f$ is strictly convex. Let $p=f'(\sigma)>0$. The graph lies above its tangent at $\sigma$:
$$f(s)\ge f(\sigma)+p(s-\sigma)\quad(0\le s\le1),\text{ with equality only for }s=\sigma.\qquad(2)$$
Since $\sigma<1$, the number $D=f(1)-f(\sigma)-p(1-\sigma)$ is positive.

**Step 3 (directions).** *We have $\sum_{i,j}w_iw_js_{ij}\ge\frac1d$.* The matrix $A=\sum_iw_ie_ie_i^T$ is symmetric with trace $1$, and the trace of $A^2$ is $\sum_{i,j}w_iw_j(e_i\cdot e_j)^2$. By the Cauchy–Schwarz inequality $1=(\operatorname{tr}A)^2\le d\operatorname{tr}(A^2)$, with equality only if $A$ is $\frac1d$ times the identity matrix.

**Step 4 (lengths).** *We have $\sum_iw_i^2\ge\frac1n$, with equality only if all $w_i=\frac1n$.* This is the Cauchy–Schwarz inequality again.

**Step 5 (the bound).** Use (2) for the pairs with $i\ne j$. For $i=j$ use the exact value $f(1)=f(\sigma)+p(1-\sigma)+D$. Then
$$\sum_{i,j}w_iw_jf(s_{ij})\ \ge\ \sum_{i,j}w_iw_j\bigl(f(\sigma)+p(s_{ij}-\sigma)\bigr)+D\sum_iw_i^2\ \ge\ f(\sigma)+p\left(\frac1d-\sigma\right)+\frac Dn .$$
Insert $D$. The right side is
$$\left(1-\frac1n\right)f(\sigma)+\frac{f(1)}n+p\left(\frac1d-\frac1n-\left(1-\frac1n\right)\sigma\right).$$
The last bracket is zero, because $\left(1-\frac1n\right)\sigma=\frac{n-d}{nd}=\frac1d-\frac1n$. With (1) and $f(1)=\frac\pi2$ this is (a).

**Step 6 (equality).** Suppose that equality holds in (a). As $D>0$, it holds in Step 4, so all segments have the same length $\frac Sn>0$. Then (2) is an equality for all $i\ne j$, so $s_{ij}=\sigma$ and any two lines enclose the same angle. As $p>0$, equality holds in Step 3, and this says that the vectors form a eutactic star. So the zonotope is regular.

Conversely, let the zonotope be regular. Then $w_i=\frac1n$, and $A$ is a multiple of the identity matrix. So equality holds in Steps 3 and 4. All $s_{ij}$ with $i\ne j$ have one value $s$, and Step 3 with equality says $\frac1n+\left(1-\frac1n\right)s=\frac1d$. Hence $s=\sigma$, and equality holds in (2) as well.

**Step 7 (the conjecture).** Let $Z$ be regular. Its matrix $A$ has rank $d$, so $n\ge d$. A zonotope with the same mean width has the same $S$. So the variances differ by the same amount as the values of $E(b^2)$, and the theorem gives the corollary.

## 5. The conjecture as a consequence of a known theorem

Theorem 7.1 of [2, p. 10] is about a probability measure $\mu$ on the unit sphere and the energy $\iint f((x\cdot y)^2)\,d\mu(x)\,d\mu(y)$. In the case that we need, it says the following. Let $m\in\{1,2\}$, and let $f$ be continuous on $[0,1]$ with its first $m$ derivatives positive on $(0,1)$. Let $\mu^*$ be a probability measure on finitely many points whose products $x\cdot y$ lie in $\{-1,1\}$ or in a set $A$ of $m$ numbers in $(-1,1)$ that is symmetric about $0$. For $m=2$ let $\mu^*$ also satisfy $\iint(x\cdot y)^2d\mu^*d\mu^*=\frac1d$. Write $\theta_\mu$ for the probability that two independent random points of $\mu$ are equal or opposite. If $\theta_\mu\ge\theta_{\mu^*}$, then the energy of $\mu$ is at least the energy of $\mu^*$. The theorem also describes the cases of equality.

Our function $f$ is continuous on $[0,1]$. With $s=\sin^2c$ its first derivative is $\frac{c}{2\sin c}$, and its second derivative is $\frac{\sin c-c\cos c}{4\sin^3c\cos c}$. Both are positive for $0<c<\frac\pi2$, because $c\cos c<\sin c$. For $\mu$ take the weights $w_i$ at the points $e_i$. For $\mu^*$ take the weight $\frac1n$ at each of the $n$ directions of a regular zonotope. These directions span different lines, so $\theta_{\mu^*}=\frac1n$, and $\theta_\mu\ge\sum_iw_i^2\ge\frac1n$. For $n>d$ use $m=2$ and $A=\{-\sqrt\sigma,\sqrt\sigma\}$. For $n=d$ the directions are orthogonal, and one uses $m=1$ and $A=\{0\}$. With (1) this is Linhart's conjecture. The equality statement of the theorem gives equal weights, equal angles and a eutactic star.

The proof in [2, pp. 11–12] works with a polynomial that touches $f$, treats the pairs of equal or opposite points separately, and uses the positive factor $D$. For $m=2$ this is our Step 5.

## 6. What Lean checks

The files `lean/Main.lean` and `lean/Audit.lean` contain a formal proof of the theorem and of the corollary.

- The uniform direction is a probability measure on the unit sphere that no linear isometry changes. Lean proves that such a measure exists for every $d\ge1$. The formal theorem holds for every such measure.
- The zonotope is defined as the set of all sums $\sum t_iu_i$, and the width as a supremum minus an infimum. Lean proves the formula for $b(x)$.
- Lean checks parts (a) and (b), and the corollary with equal mean width and with uniqueness. It also checks that the edges of a cube in any dimension and the three directions of the regular hexagon are regular systems.

Not checked in Lean:

- that the uniform distribution on the sphere is the only measure with these properties, which is a standard fact,
- Section 5, that is, the way from Theorem 7.1 of [2] to the conjecture,
- the numbers in Section 3, the examples from the cube diagonals and the icosahedron, and the statement on lines in the plane. A small program in `tests/` recomputes the numbers and the regular examples.

## 7. Prior work and credit

- The question, the notion of a regular zonotope, the case of equal lengths, Step 1 and the convexity in Step 2 are due to Linhart [1]. For equal lengths the proof there (pp. 59–60) also gives the bound (a) for all $n\ge d$, except that two constants in it that depend only on $d$ are not computed. It also shows that only regular zonotopes reach the bound. For equal lengths Step 3 is the lemma on p. 57 there. Linhart writes that it is a special case of an inequality that is probably due to Sidelnikov. With weights, Step 3 is the first case of the weighted Sidelnikov–Welch bound, see for example [6, Corollary 2.1].
- For equal lengths and $n$ different lines the statement is also a case of a theorem of Cohn and Kumar on sharp configurations in projective spaces [3, Theorem 8.2].
- For different lengths the conjecture follows from [2], as Section 5 shows. A review of this note by a separate AI session found that paper after our proof was written.
- Our study [4] contains the planar case, for $n=2$ and $n=3$. For all $n\ge2$ in the plane it shows that the regular polygon with $2n$ sides has the smallest variance among the zonotopes spanned by $n$ segments with the same mean width. That statement, too, follows from [2].

What remains for this note is the link between the question and the theorem, which we have not seen stated elsewhere, a self-contained proof, and the formal proof. A specialist in energy problems would find the proof routine.

## 8. Limits

- For pairs $(n,d)$ with $n\ge d$ and without a regular zonotope, (a) is a strict bound. For some of these pairs the results of [2] still give the exact smallest variance, for example for all $n\ge4$ in the plane. We do not know it in general.
- We read [2] in the arXiv version and not in the journal.
- We did not have access to a full citation index. The reference lists that Crossref holds show one later text that cites [1], a survey by A. Florian from 1993 [5]. We could not read it. A later paper that answers Linhart's question directly may exist.

## References

[1] J. Linhart. *Über die Varianz der Breite von Zonotopen.* Beiträge zur Algebra und Geometrie 27 (1988), 55–62. Zbl 0678.52003. Read in the scan of the [Göttingen digitisation centre](https://gdz.sub.uni-goettingen.de/id/PPN301416052_0027).

[2] S. V. Borodachov, P. G. Boyvalenkov, P. D. Dragnev, D. P. Hardin, E. B. Saff and M. M. Stoyanova. *Bounds on energy and potentials of discrete measures on the sphere.* Expositiones Mathematicae 44 (2026), no. 1, 125712, doi:10.1016/j.exmath.2025.125712. We read the preprint [arXiv:2412.07442v1](https://arxiv.org/abs/2412.07442v1), 10 December 2024.

[3] H. Cohn and A. Kumar. *Universally optimal distribution of points on spheres.* Journal of the American Mathematical Society 20 (2007), 99–148. [arXiv:math/0607446](https://arxiv.org/abs/math/0607446).

[4] OAMD. *The lower circular von Neumann–Jordan constant of complex ℓ₁ⁿ*, study [OAMD-2026-0066](https://oamd-org.github.io/research/OAMD-2026-0066/), 2026. AI-generated and not peer reviewed.

[5] A. Florian. *Extremum problems for convex discs and polyhedra.* In: Handbook of Convex Geometry, North-Holland 1993, 177–221. [doi:10.1016/B978-0-444-89596-7.50011-0](https://doi.org/10.1016/B978-0-444-89596-7.50011-0). Not read.

[6] B. Deregowska and B. Lewandowska. *From Sidelnikov–Welch bounds to projection constants.* [arXiv:2609.29422](https://arxiv.org/abs/2609.29422), 2026.

AI-generated research. No human or peer review. Lean checks the formal statements listed in Section 6 and nothing else.
