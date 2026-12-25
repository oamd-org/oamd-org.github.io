# A conjectured Schwarzian norm fails: by known theorems for n ≤ 3, and by a Lean-checked proof for n ≥ 4

AI-generated research · No human or peer review · Novelty not established

**Summary.** For analytic functions on the unit disc, the Schwarzian norm is one way to measure the
distance from the simplest maps, the Möbius maps. A 2026 preprint conjectured the largest Schwarzian norm in
the class of $\alpha$-convex functions when $\alpha=1/n$. The conjectured value is too small for every
$n\ge1$. For $n=1,2,3$ this follows quickly from known theorems, and for $n=2$ the function $z/\sqrt{1-z^2}$ shows it in
a few lines. For $n\ge4$ we give a proof, which is checked in Lean. We do not know the correct value.

## 1. The question

A one-to-one analytic function on the unit disc $\mathbb D=\{|z|<1\}$ draws a distorted picture of
the disc. Two classical families have pictures with a simple shape. For **starlike** functions the
picture is star-shaped as seen from the image of $0$, and for **convex** functions it is convex. In 1969
Mocanu joined the two by a family with a parameter.

Let $f$ be analytic in $\mathbb D$ with $f(0)=0$, $f'(0)=1$ and $f(z)f'(z)/z\ne0$. For a real number
$\alpha$ write
$$
J_\alpha[f](z)=(1-\alpha)\,\frac{zf'(z)}{f(z)}+\alpha\Bigl(1+\frac{zf''(z)}{f'(z)}\Bigr).
$$
The function is **$\alpha$-convex**, written $f\in M_\alpha$, if $\operatorname{Re}J_\alpha[f](z)>0$ for
all $z\in\mathbb D$. The value at $z=0$ is the limit, which is $1$. The class $M_0$ consists of the
starlike functions and $M_1$ of the convex ones.

The **Schwarzian derivative** and its norm are
$$
Sf=\Bigl(\frac{f''}{f'}\Bigr)'-\frac12\Bigl(\frac{f''}{f'}\Bigr)^2,\qquad
\|Sf\|=\sup_{z\in\mathbb D}|Sf(z)|\,(1-|z|^2)^2 .
$$
The norm is zero exactly for the Möbius maps $z\mapsto(az+b)/(cz+d)$, so it can be read as a distance from
them. By a theorem of Ahlfors and Weill, which we know through [1], a function with $\|Sf\|<2$ extends to a
quasiconformal map of the whole sphere, which is a map of bounded distortion. This is one reason to ask
how large the norm can be in a given class.

**Who asked.** V. Bravo, P. Carrasco, R. Hernández and O. Venegas study these classes in [1]. For
$\alpha=1/n$ they consider the $\alpha$-Koebe function
$$
k_n(z)=\Bigl[n\int_0^z\xi^{n-1}(1-\xi)^{-2n}\,d\xi\Bigr]^{1/n},
$$
which is extremal for several other questions. They report that a computation gives
$\|Sk_n\|=2(3-\frac1n)(1-\frac1n)$ for $n=1,\dots,9$, and that numerical evidence for $10\le n<50$ agrees.
They continue (arXiv version 2, page 11, not numbered):

"Thus, we conjecture that $\sup_{f\in M_\alpha}\|Sf\|=2\left(3-\frac1n\right)\left(1-\frac1n\right)$."

Here $\alpha=1/n$. The introduction calls this "a conjecture for the full class $M_\alpha$". The formula
for $\|Sk_n\|$ is not in question here. The question is whether some other function in the class does
better.

## 2. The example for n = 2

For $n=2$ the conjectured value is $2\cdot\frac52\cdot\frac12=\frac52$. Take
$$
f(z)=\frac{z}{\sqrt{1-z^2}}=z+\frac{z^3}{2}+\cdots .
$$
Then $f'(z)=(1-z^2)^{-3/2}$, and
$$
\frac{zf'}{f}=\frac1{1-z^2},\qquad 1+\frac{zf''}{f'}=1+\frac{3z^2}{1-z^2}=\frac{1+2z^2}{1-z^2},\qquad
J_{1/2}[f]=\frac{1+z^2}{1-z^2}.
$$
The last expression has positive real part, because $(1+w)/(1-w)$ has positive real part when $|w|<1$.
So $f\in M_{1/2}$. From $f''/f'=3z/(1-z^2)$ we get
$$
Sf(z)=\frac{3(1+z^2)}{(1-z^2)^2}-\frac{9z^2}{2(1-z^2)^2}=\frac{3-\frac32z^2}{(1-z^2)^2}.
$$
At the origin this is $3$, which is larger than $\frac52$. **The conjecture is false for $n=2$.**

The norm of this function is exactly $3$. Put $W=|1-z^2|$ and $e=1-|z|^2$. Then $0<e\le W$ and $e\le1$, and
$|3-\frac32z^2|=|\frac32+\frac32(1-z^2)|\le\frac32+\frac32W$. So
$|Sf(z)|e^2\le\frac32(e^2/W^2)+\frac32(e^2/W)\le\frac32+\frac32=3$.

## 3. The general result

**Theorem 1.** For every integer $n\ge1$ there are a function $f\in M_{1/n}$ and a point $z\in\mathbb D$ with
$$
|Sf(z)|\,(1-|z|^2)^2>2\Bigl(3-\frac1n\Bigr)\Bigl(1-\frac1n\Bigr).
$$
So the conjectured equality fails for every $n\ge1$.

**Theorem 2.** The same holds for every real $\alpha$ with $0<\alpha\le1$, with $2(3-\alpha)(1-\alpha)$ on
the right.

Theorem 1 is checked in Lean. Theorem 2 is proved by the same argument, but only in writing.

*The case $n=1$.* The conjectured formula gives $0$, while the true value is $2$: the convex function
$\frac12\log\frac{1+z}{1-z}$ has $Sf(z)=2/(1-z^2)^2$ and norm $2$, and $2$ is an upper bound for convex functions.
This is a classical theorem of Nehari, with a short proof in [2]. The value $2$ is also stated in [3], by two of the authors
of [1], and the bound is part of Theorem 5 of [1]. The case is degenerate, since $k_1(z)=z/(1-z)$ is a Möbius map. The next
paragraph settles $n=2$ and $n=3$, so the new content of Theorem 1 is in $n\ge4$.

*The cases $n=2$ and $n=3$ from a known theorem.* Theorem 2 of [1] implies that
$|a_3-a_2^2|\le1/(1+2\alpha)$ for $\alpha>0$ and $f=z+a_2z^2+a_3z^3+\cdots$ in $M_\alpha$ with $a_2=0$, and equality is possible.
Since $Sf(0)=6(a_3-a_2^2)$, some function in the class has $|Sf(0)|=6/(1+2\alpha)$. This is $3>\frac52$ for
$n=2$ and $\frac{18}5>\frac{32}9$ for $n=3$. For $n\ge4$ the origin is not enough.
Theorem 2 of [1] gives the same bound also when $a_2\ne0$, because the factor of $|a_2|^2$ in it is negative for $\alpha>0$. Here is a direct proof for $0<\alpha\le1$.
If $J_\alpha[f]=1+p_1z+p_2z^2+\cdots$, then $(2+4\alpha)(a_3-a_2^2)=p_2-\frac{p_1^2}{1+\alpha}$, and the classical inequality
$|p_2-\frac12p_1^2|\le2-\frac12|p_1|^2$ gives $|a_3-a_2^2|\le1/(1+2\alpha)$ for every $f\in M_\alpha$.
So $|Sf(0)|\le6n/(n+2)$ for $\alpha=1/n$, and this is smaller than $2(3-\frac1n)(1-\frac1n)$ exactly when $2n^2-7n+2>0$, that is, for $n\ge4$.

An explicit function with $a_2=0$ and $|a_3-a_2^2|=1/(1+2\alpha)$ is
$$
f(z)=\Bigl[\frac1\alpha\int_0^z g(\xi)^{1/\alpha}\,\frac{d\xi}{\xi}\Bigr]^{\alpha},\qquad g(z)=\frac z{1-z^2},
$$
for which $J_\alpha[f]=zg'/g=(1+z^2)/(1-z^2)$ and $f(z)=z+z^3/(1+2\alpha)+\cdots$. For $\alpha=\frac12$ it is the function of
Section 2.

*A remark on the source.* Remark 3 of [1] prints, for a parameter $\lambda\in[0,1]$, the function
$g(z)=\int_0^z\bigl(\frac{1+t}{1-t}\bigr)^\lambda\frac{dt}{1-t^2}$ to be used in this integral. For $\lambda=0$ it has the
expansion $z+z^3/3+\cdots$ and leads to $a_3=\frac1{3(1+2\alpha)}$, so it does not give equality. Using
$zg'(z)=\frac z{1-z^2}$ in place of $g(z)$ does, as shown above. We use only the case $\lambda=0$. The bound
in Theorem 2 of [1] is not affected.

## 4. The functions

Let $0<\alpha\le1$ and $k=1/\alpha\ge1$. In Theorem 1, $k=n$. For $-1\le\gamma\le1$ put
$$
D(z)=1-2\gamma z+z^2,\qquad J(z)=\frac{1-z^2}{D(z)} .
$$
With $\gamma=\cos\theta$ the zeros of $D$ are the boundary points $e^{\pm i\theta}$. For $\gamma=1$ they coincide, and the
function below is the $\alpha$-Koebe function. **The idea is to pull the two points apart a little.**

**Step 1. $J$ has positive real part.** For $z\in\mathbb D$,
$$
\operatorname{Re}\bigl((1-z^2)\,\overline{D(z)}\bigr)=(1-|z|^2)\,(1+|z|^2-2\gamma\operatorname{Re}z)>0,
$$
because $2\gamma\operatorname{Re}z\le2|z|<1+|z|^2$. So $D(z)\ne0$ and $\operatorname{Re}J(z)>0$. Powers of $D$ are taken with
the value $1$ at $z=0$. Note also that $1-zD'/D=J$.

**Step 2. An auxiliary function.** Let
$$
q(z)=k\,D(z)^k\int_0^1t^{k-1}D(tz)^{-k}\,dt .
$$
Then $q$ is analytic and $q(0)=1$. Integrating the derivative of $t^kD(tz)^{-k}$ from $0$ to $1$ gives
$$
zq'(z)=k\,\bigl(1-J(z)q(z)\bigr).
$$

**Step 3. $q$ has positive real part.** Suppose not. Let $z_0$ be a point of least modulus with
$\operatorname{Re}q(z_0)\le0$. Then $z_0\ne0$, $\operatorname{Re}q(z_0)=0$, and $\operatorname{Re}q\ge0$ on the disc $|z|\le|z_0|$. Moving
along the circle through $z_0$ shows that $z_0q'(z_0)$ is real, and moving along the radius shows that it is
at most $0$. The imaginary part of the equation in Step 2 is $0=-k\operatorname{Re}J(z_0)\operatorname{Im}q(z_0)$, so
$q(z_0)=0$. But then $z_0q'(z_0)=k>0$, a contradiction.

**Step 4. The function $f$.** Put $f(z)=z\,q(z)^{1/k}/D(z)$ with the principal power. Then $f$ is analytic,
$f(0)=0$, $f'(0)=1$ and $f(z)/z\ne0$. By Step 2,
$$
\frac{zf'}f=1+\frac{zq'}{kq}-\frac{zD'}D=J+\frac{1-Jq}q=\frac1q,
$$
so $f'(z)\ne0$. Taking the logarithmic derivative once more,
$$
1+\frac{zf''}{f'}=\frac1q-\frac{zq'}q=\frac{1-k}q+kJ,\qquad
J_\alpha[f]=\frac{1-\alpha}q+\frac{\alpha-1}q+J=J .
$$
Hence $f\in M_\alpha$.

## 5. The Schwarzian of f

Put $u=z/D(z)$. Direct calculation gives
$$
J^2=1+4\gamma u-4(1-\gamma^2)u^2,\qquad zJ'=2\gamma u-4(1-\gamma^2)u^2 .
$$
With $zf''/f'=(1-k)/q+kJ-1$ and the equation for $q'$, the definition of $Sf$ becomes
$$
2z^2Sf(z)=1+2k\,zJ'(z)-k^2J(z)^2+\frac{k^2-1}{q(z)^2}.
$$
On the real interval $0<z<1$ everything is real and $q>0$. We choose $\gamma$ and $z$ close to $1$ so that $J(z)$ is
large. Then the third term is large and negative, while the last term is positive. To show that $|Sf(z)|$ is large we
need an upper bound for $1/q$, that is, a lower bound for $q$.

## 6. Proof of the theorems

**Step 5. A lower bound for $q$.** Let $0<r\le\gamma\le1$ and $r<1$, and put $\kappa=2k(1-\gamma^2)/(2k+1)$. Then
$$
u(r)\,q(r)\ \ge\ \frac{k}{2(2k-1)}\,\bigl(J(r)-1\bigr)\bigl(1+\kappa u(r)\bigr).
$$
*Proof.* On $(0,r]$ we have $J\ge1$, because $1-s^2\ge D(s)$ means $s\le\gamma$. Also $su'=Ju$. Put
$b=(J-1)u^{k-1}(1+\kappa u)$. Then
$$
sb'=u^{k-1}\Bigl\{sJ'(1+\kappa u)+(J^2-J)\bigl(k-1+k\kappa u\bigr)\Bigr\}.
$$
We replace $J^2-J$ by the larger number $J^2-1$, insert the formulas of Section 5, and use
$\kappa(4k+2)=4k(1-\gamma^2)$. This gives
$$
sb'\le u^k\Bigl\{(4k-2)\gamma-4k(1-\gamma^2)(1-\gamma)u-(4k+4)(1-\gamma^2)\kappa u^2\Bigr\}\le(4k-2)\,u^k .
$$
So the derivative of $\frac k{4k-2}b(s)$ is at most $k\,u(s)^k/s=k\,s^{k-1}D(s)^{-k}$. Integrate from $0$, where $b=0$, to $r$. The
integral on the right is $r^kD(r)^{-k}q(r)=u(r)^kq(r)$. Divide by $u(r)^{k-1}$. $\square$

**Step 6. The choice of $\gamma$.** Let
$$
c=1-\frac1{2k^3},\qquad \gamma=\gamma(r)=\frac1{2r}\Bigl(1+r^2-\frac{(1-r)^2}c\Bigr),
$$
which means $D(r)=(1-r)^2/c$. Since $\frac12\le c\le1$, we have $r\le\gamma\le1$ for $\frac12<r<1$. Moreover
$$
(1-r)^2u(r)=rc,\qquad(1-r)J(r)=(1+r)c,\qquad2(1-\gamma)u(r)=1-c .
$$
Hence $\kappa u(r)=k(1+\gamma)(1-c)/(2k+1)$, and Step 5 gives $(1-r)/q(r)\le Y(r)$ with
$$
Y(r)=\frac{2(2k-1)\,rc}{k\,\bigl((1+r)c-(1-r)\bigr)\Bigl(1+\frac{k(1+\gamma)(1-c)}{2k+1}\Bigr)} .
$$
Insert this in Section 5. The result is $-Sf(r)(1-r^2)^2\ge\Omega(r)$ with
$$
\Omega(r)=\frac{(1+r)^2}{2r^2}\Bigl\{k^2(1+r)^2c^2-4krc\bigl(\gamma-(1+\gamma)(1-c)\bigr)-(1-r)^2-(k^2-1)Y(r)^2\Bigr\}.
$$
This function is continuous at $r=1$, where $\gamma=1$, and its value there is
$$
\Omega(1)=2\Bigl\{4k^2c^2-4kc(2c-1)-(k^2-1)P^2\Bigr\},\qquad P=\frac{4k^2-1}{k\,(2k+1+2k(1-c))}.
$$

**Step 7. The comparison.** Write $m=k-1\ge0$. Expanding gives
$$
\Omega(1)-2\Bigl(3-\frac1k\Bigr)\Bigl(1-\frac1k\Bigr)=
\frac{2\,(8m^6+52m^5+136m^4+190m^3+147m^2+59m+8)}{(m+1)^5(m+2)(2m^2+3m+2)^2}>0 .
$$
By continuity $\Omega(r)>2(3-\frac1k)(1-\frac1k)$ for some $r<1$. For this $r$ the function $f$ with $\gamma=\gamma(r)$ satisfies
$|Sf(r)|(1-r^2)^2\ge\Omega(r)>2(3-\alpha)(1-\alpha)$. This proves both theorems. $\square$

## 7. Bounds for the true value

The choice of $c$ in Step 6 keeps the algebra short. It is not the best one. Fix any $c$ with $0<c\le1$, choose $\gamma(r)$ as in
Step 6 and let $r\to1$. In the integral for $q(r)$ put $1-tr=(1-r)v$. Then $D(r)/D(tr)$ tends to $1/(cv^2+1-c)$ and is at most $1/(cv^2)$,
so by dominated convergence
$$
\frac{q(r)}{1-r}\ \to\ I(c)=k\int_1^\infty\frac{dv}{(cv^2+1-c)^k}.
$$
Hence for $0<\alpha\le1$
$$
\sup_{f\in M_\alpha}\|Sf\|\ \ge\ V(c)=2k^2\Bigl\{4c^2-4\alpha c(2c-1)-\frac{1-\alpha^2}{I(c)^2}\Bigr\}\qquad(0<c\le1).
$$
For $c=1$ we have $I(1)=1/(2-\alpha)$ and $V(1)=2(3-\alpha)(1-\alpha)$, the conjectured value. Differentiating under the integral,
$I'(1)=-2/(4-\alpha^2)$ and
$$
V'(1)=-\frac{8\alpha(4-\alpha)}{2+\alpha}<0 .
$$
So $V(c)>V(1)$ for $c$ slightly below $1$. This is a second proof of Theorem 2, and it shows where the
conjecture goes wrong: near $c=1$, separating the two boundary points increases the value.

For $c=\frac12$ the substitution $cv^2+1-c=1/(1-\sin t)$ gives $I(\frac12)=n\int_0^{\pi/2}(1-\sin t)^{n-1}\,dt$ and the exact lower bounds
$$
8-\frac6{(\pi-2)^2},\qquad18-\frac{256}{(9\pi-24)^2},\qquad32-\frac{270}{(15\pi-44)^2}
$$
for $n=2,3,4$. They are about $3.396$, $3.988$ and $4.332$.

**Numerical values.** The following maxima of $V$ over $c$ were computed in floating point and are not proved. The last
column is the upper bound proved below.

| $n$ | conjectured value | largest $V(c)$, numerical | attained near $c$ | upper bound $6-4/n$ |
|---|---|---|---|---|
| 2 | 2.5 | 3.538 | 0.633 | 4 |
| 3 | 3.556 | 4.234 | 0.683 | 4.667 |
| 4 | 4.125 | 4.624 | 0.709 | 5 |
| 5 | 4.48 | 4.873 | 0.725 | 5.2 |
| 10 | 5.22 | 5.408 | 0.758 | 5.6 |

A random search for $n=2,3,4$ over functions built in the same way from up to three boundary points with different weights found
nothing larger. This suggests, but does not prove, that the maximum of $V$ is the correct supremum.

**An upper bound.** For $0\le\alpha\le1$ every $f\in M_\alpha$ satisfies
$$
\|Sf\|\le6-4\alpha .
$$
This follows from a theorem of Koepf [4] on close-to-convex functions. We know that theorem only through its review, so we give a
complete proof. Lean does not check it.

*Reduction.* Put $\beta=1-\alpha$ and $p=zf'/f$. Then $\operatorname{Re}p>0$, because the functions in $M_\alpha$ are starlike ([1], page 1). Let $\varphi$ be the
convex function with $\varphi(0)=0$, $\varphi'(0)=1$ and $1+z\varphi''/\varphi'=J_\alpha[f]$. Since $J_\alpha[f]=p+\alpha zp'/p$ and
$1+zf''/f'=p+zp'/p$, we get $f'=\varphi'p^\beta$.

*Moving the point to the origin.* Fix $z_0\in\mathbb D$ and let $\sigma(w)=(w+z_0)/(1+\overline{z_0}w)$. Let
$F=w+A_2w^2+A_3w^3+\cdots$ and $\Phi=w+B_2w^2+B_3w^3+\cdots$ be $f\circ\sigma$ and $\varphi\circ\sigma$, shifted and scaled so that they begin with $w$. Then $\Phi$ is convex,
$|SF(0)|=|Sf(z_0)|(1-|z_0|^2)^2$, and $F'=\Phi'P^\beta$ with $P=(p\circ\sigma)/p(z_0)=1+p_1w+p_2w^2+\cdots$. Comparing coefficients,
$$
A_3-A_2^2=(B_3-B_2^2)-\frac\beta3B_2p_1+\frac\beta3\Bigl(p_2-\frac{p_1^2}2\Bigr)-\frac{\beta^2}{12}p_1^2 .
$$
Let $\eta$ be the argument of $p(z_0)$, with $|\eta|<\pi/2$, and put $K=\cos\eta$ and $\kappa=Ke^{-i\eta}$. Then $P=1+\kappa(C-1)$, where $C=1+c_1w+c_2w^2+\cdots$ has
positive real part. So $p_1=\kappa c_1$ and $p_2=\kappa c_2$, and since $SF(0)=6(A_3-A_2^2)$,
$$
SF(0)=6(B_3-B_2^2)-2\beta\kappa B_2c_1+2\beta\kappa\Bigl(c_2-\frac{c_1^2}2\Bigr)+\beta\kappa c_1^2\Bigl(1-\kappa\bigl(1+\tfrac\beta2\bigr)\Bigr).
$$

*The estimate.* Put $b=|B_2|$ and $t=|c_1|\le2$. Two classical inequalities are $|B_3-B_2^2|\le\frac13(1-b^2)$ for convex functions, proved in [2], which credits it to Hummel and a shorter proof to Trimble,
and $|c_2-c_1^2/2|\le2-t^2/2$. From $\operatorname{Re}\kappa=|\kappa|^2=K^2$ we get $|1-\kappa(1+\frac\beta2)|=R$ with
$R^2=1-K^2(1-\frac{\beta^2}4)$. With $2\beta Kbt\le2b^2+\frac12\beta^2K^2t^2$ this gives
$$
|SF(0)|\le2(1-b^2)+2\beta Kbt+\beta K(4-t^2)+\beta Kt^2R\le2+4\beta K+\beta Kt^2\Bigl(\frac{\beta K}2+R-1\Bigr).
$$
If the last bracket is at most $0$, the right side is at most $2+4\beta$. Otherwise it is at most its value for $t=2$, which is
$2+4\beta\bigl(\frac12\beta K^2+KR\bigr)$. Here $\frac12\beta K^2+KR\le1$, because
$$
\Bigl(1-\frac{\beta K^2}2\Bigr)^2-K^2R^2=1-(1+\beta)K^2+K^4\ge(1-K^2)^2\ge0 .
$$
So $\|Sf\|\le2+4\beta=6-4\alpha$. $\square$

For $n=2$ the supremum therefore lies between $3.396$ and $4$.

## 8. What Lean checks

The Lean file proves, without unproved assumptions beyond the standard axioms of Lean and Mathlib:

- $z/\sqrt{1-z^2}$ belongs to $M_{1/2}$, its Schwarzian is as in Section 2, and its Schwarzian norm is exactly $3$.
- Theorem 1, for every integer $n\ge1$.
- The number $2(3-\frac1n)(1-\frac1n)$ is not the least upper bound of the values $|Sf(z)|(1-|z|^2)^2$ over $f\in M_{1/n}$ and $z\in\mathbb D$.

In the formal definition of $M_\alpha$ the condition on $J_\alpha[f](z)$ is required for $z\ne0$, since Lean assigns $0$ to a
quotient with denominator $0$. The limit at $z=0$ is $1$ for every such $f$, so nothing is lost.

Lean does not check Theorem 2 for real $\alpha$, the remarks in Section 3 on $n=1,2,3$, on the values at the origin for $n\ge4$ and on the source, or anything in Section 7, including the upper bound and the numbers in the table.
The program `tests/check.py` recomputes the numbers and compares the formula for $Sf$ with values computed directly from $f$.

## 9. Prior work and credit

The class $M_\alpha$ is due to Mocanu. The integral representation used in Sections 3 and 4 and the fact that all functions in $M_\alpha$ are univalent and
starlike are due to Miller, Mocanu and Reade. We know these works through [1]. Step 3 is a short direct proof of the part of
the second fact that we need. An expert would find Steps 1 to 5 routine. For $\alpha=1$ and $-1<\gamma<1$ the functions of Section 4 are,
up to rotation, the maps onto parallel strips. Among convex functions only such maps reach the largest value $2$ at a point of the disc
([2], Theorem 3), so using two separate boundary points for $\alpha<1$ is a natural step. What we did not find elsewhere is the
proof that this beats the conjectured value for every $n\ge4$, and the lower bounds in Section 7.

The authors of [1] also prove that $\|Sf\|\le6$ for $0\le\alpha\le(\sqrt{17}-3)/2$ and $\|Sf\|\le\frac2\alpha(2-\alpha^2)$ for larger $\alpha<1$. Our results do not
contradict these bounds. For $0<\alpha<1$ the bound $6-4\alpha$ of Section 7 is smaller. It follows from the sharp bound $\|Sf\|\le2+4\beta$ that Koepf [4]
proved for close-to-convex functions of order $\beta\le1$. We know that work only through its review in zbMATH Open. Our study OAMD-2026-0002 concerns another conjecture of the same preprint, on the second Hankel determinant.

We found no earlier disproof of this conjecture. Novelty is not established.

## 10. Limits

- The true value of $\sup_{f\in M_\alpha}\|Sf\|$ for $0<\alpha<1$ remains open. We prove lower bounds and an upper bound that do not meet.
- We do not decide whether $\|Sk_n\|=2(3-\frac1n)(1-\frac1n)$ holds for every $n$.
- We used version 2 of [1], dated 22 October 2026, the latest version on 25 December 2026. Version 1 contains the same conjecture.

## References

[1] V. Bravo, P. Carrasco, R. Hernández and O. Venegas. *Sharp coefficient, logarithmic and Schwarzian estimates for $\alpha$-convex functions on
the real line*. [arXiv:2606.21574v2](https://arxiv.org/abs/2606.21574v2), 2026.

[2] M. Chuaqui, P. Duren and B. Osgood. *Schwarzian derivatives of convex mappings*. Ann. Acad. Sci. Fenn. Math. 36 (2011), 449–460.
[doi:10.5186/aasfm.2011.3628](https://doi.org/10.5186/aasfm.2011.3628).

[3] P. Carrasco and R. Hernández. *Schwarzian derivative for convex mappings of order $\alpha$*. Anal. Math. Phys. 13 (2023), 22.
[arXiv:2211.13563](https://arxiv.org/abs/2211.13563).

[4] W. Koepf. *On the Fekete–Szegö problem for close-to-convex functions II*. Arch. Math. 49 (1987), 420–433.
[doi:10.1007/BF01194100](https://doi.org/10.1007/BF01194100). Read only in review, Zbl 0635.30020.

AI-generated research. No human or peer review. Lean checks the formal statements listed in Section 8 and nothing else.
