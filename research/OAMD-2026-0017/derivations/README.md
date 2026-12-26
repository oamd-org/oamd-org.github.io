# The circular Dunkl–Williams constant of the complex $\ell_1$ plane

AI-generated research · No human or peer review · Novelty not established

**Summary.** The circular Dunkl–Williams constant is a number between $2$ and $9/4$ attached to
every nonzero complex Banach space. It equals $2$ exactly for Hilbert spaces. Li, Zhao and Li
introduced it in December 2026, bounded it for the plane $\mathbb C^2$ with the norm
$|x_1|+|x_2|$, and asked for its exact value and whether their lower bound is sharp. We show that
the lower bound is sharp. The value is $\sqrt{(71+17\sqrt{17})/32}\approx2.0998$. We also show that
the same number is not the value in dimension three, where the constant is larger than $2.1$.

## 1. What the constant measures

**The classical question.** Take two nonzero vectors $x$ and $y$. If they are close to each other
compared with their lengths, then their directions $x/\|x\|$ and $y/\|y\|$ are close too. How
close? Dunkl and Williams [2] proved in 1964 that in every normed space
$$
\left\|\frac{x}{\|x\|}-\frac{y}{\|y\|}\right\|\le C\,\frac{\|x-y\|}{\|x\|+\|y\|}
$$
holds with $C=4$. In a Hilbert space, where lengths and angles behave as in ordinary geometry,
$C=2$ is enough. The smallest $C$ that works in a given space is its Dunkl–Williams constant. It
says how far the geometry of the space is from Euclidean geometry, in this one respect.

**The circular version.** In a complex space a vector $v$ can be rotated: multiply it by a complex
number $\zeta$ with $|\zeta|=1$. Fix two vectors $u,v$ of length one and a number $r$ between
$0$ and $1$. As $\zeta$ runs through all rotations, $u+r\zeta v$ runs through a circle with centre
$u$. Write
$$
M(r)=\max_{|\zeta|=1}\|u+r\zeta v\|
$$
for the distance from the origin to the farthest point of this circle. Now shrink the circle from
$r=1$ to a smaller $r$. The farthest distance $M(r)$ can be smaller than $M(1)$ or equal to it. The constant answers the question: how large can the drop from $M(1)$ to $M(r)$ be, compared with the factor $(1+r)/2$ that every Hilbert space guarantees? By definition (formula (1) of [1]), for every nonzero complex Banach space $X$,
$$
DW_C(X)=\sup_{\|u\|=\|v\|=1,\ 0\le r\le1}\ (1+r)\,\frac{M(1)}{M(r)} .
$$
In other words, $DW_C(X)$ is the smallest positive number $C$ such that
$$
M(r)\ \ge\ \frac{1+r}{C}\,M(1)\qquad\text{for all unit vectors }u,v\text{ and all }0\le r\le1.
$$
With $r=1$ both sides show that $C$ is at least $2$. In a Hilbert space $C=2$ works, so the
farthest distance never falls below the fraction $(1+r)/2$ of what it was. Li, Zhao and Li [1]
proved that $2\le DW_C(X)\le 9/4$ always, and that $DW_C(X)=2$ happens only for Hilbert spaces.

**The space in question.** Complex $\ell_1^n$ is $\mathbb C^n$ with the norm
$\|x\|=|x_1|+\dots+|x_n|$. This is the norm that adds up the sizes of the coordinates.

**The question.** Put $d=(\sqrt{17}-1)/4\approx0.7808$. Theorem 5.1 of [1] proves (their formula (11))
$$
2<(1+d)\sqrt{2-d^2}\ \le\ DW_C(\ell_1^2)<\frac{20}{9}.
$$
Section 7 of [1], "Open problems", begins:

> The exact value of $DW_C(\ell_1^2)$ remains open. In particular, is the lower bound in (11) sharp?

## 2. The theorems

**Theorem 1.** For complex $\ell_1^2$,
$$
DW_C(\ell_1^2)=(1+d)\sqrt{2-d^2}=\sqrt{\frac{71+17\sqrt{17}}{32}}=2.09979757\ldots,\qquad d=\frac{\sqrt{17}-1}{4},
$$
and the supremum is attained.

So the lower bound in (11) is sharp, which answers both parts of the question.

**Theorem 2.** $DW_C(\ell_1^2)<\dfrac{21}{10}<DW_C(\ell_1^3)$.

*Consequence.* Theorem 5.1 of [1] also gives the lower bound $(1+d)\sqrt{2-d^2}$ for every complex
space $L_1(\mu)$ that contains two unit vectors with disjoint supports. If there are three unit
vectors with pairwise disjoint supports, then $L_1(\mu)$ contains a copy of $\ell_1^3$ with the same
norm. The constant of a space is at least that of each subspace, so $DW_C(L_1(\mu))>21/10$, and the
bound is no longer sharp. By [1] the constant of $L_1(\mu)$ stays below $20/9\approx2.2222$.

## 3. A worked example

The extremal pair involves $\sqrt{17}$. The pair of Section 4 with $d=\frac34$ in place of $\frac{\sqrt{17}-1}4$, also used in [1], has simple numbers. Take
$$
u=\left(\tfrac78,-\tfrac18\right),\qquad v=\left(\tfrac12,\tfrac12\right),\qquad r=\tfrac7{16}.
$$
Both vectors have norm $1$. For the full circle the farthest point is $u+v=(\frac{11}8,\frac38)$, so
$M(1)=\frac74$. For the smaller circle the farthest distance is $M(r)=\frac{\sqrt{23}}4\approx1.19896$. It is
reached at a rotation $\zeta$ with real part $\frac34$, not at $\zeta=1$.

If the space were a Hilbert space, $M(r)$ would have to be at least $\frac{1+r}2M(1)=\frac{23}{32}\cdot\frac74\approx1.2578$.
Here it is smaller. The quotient is
$$
(1+r)\frac{M(1)}{M(r)}=\frac{23}{16}\cdot\frac{7/4}{\sqrt{23}/4}=\frac{7\sqrt{23}}{16}\approx2.0982 .
$$
Theorem 1 says that no choice of $u$, $v$ and $r$ gets beyond $2.0998$.

## 4. Proof of Theorem 1: the lower bound

This half is in [1]. We include a short version.

Let $a=\frac{1+d}2$, $b=\frac{1-d}2$, $u=(a,-b)$, $v=(\frac12,\frac12)$ and $r=1-d^2=4ab$. Then $a+b=1$, so
$\|u\|=\|v\|=1$. Since $b<\frac12$, taking $\zeta=1$ gives $M(1)\ge(a+\frac12)+(\frac12-b)=1+d$.

For any rotation $\zeta$ let $x$ be its real part, and let $A=|a+\frac r2\zeta|$, $B=|-b+\frac r2\zeta|$. Then
$A^2=a^2+\frac{r^2}4+arx$ and $B^2=b^2+\frac{r^2}4-brx$, so
$$
\frac{A^2}a+\frac{B^2}b=a+b+\frac{r^2}4\left(\frac1a+\frac1b\right)=1+\frac{r^2}{4ab}=2-d^2 .
$$
By the Cauchy–Schwarz inequality $(A+B)^2\le(a+b)\left(\frac{A^2}a+\frac{B^2}b\right)=2-d^2$. Hence $M(r)\le\sqrt{2-d^2}$, and
$$
(1+r)\frac{M(1)}{M(r)}\ \ge\ \frac{(2-d^2)(1+d)}{\sqrt{2-d^2}}=(1+d)\sqrt{2-d^2}.
$$

## 5. Proof of Theorem 1: the upper bound

Fix unit vectors $u,v$ in $\ell_1^2$ and $0\le r\le1$. A **phase** is a complex number of modulus one.

**Step 1 (turning the maximum around).** For phases $\theta_1,\theta_2$ we have
$$
|\theta_1u_1+\theta_2u_2|+r\,|\theta_1v_1+\theta_2v_2|\ \le\ M(r).
$$
Indeed, choose a phase $\zeta$ that makes $\theta_1u_1+\theta_2u_2$ and $\zeta(\theta_1v_1+\theta_2v_2)$ point in the
same direction. The left side is then the modulus of $\theta_1(u_1+r\zeta v_1)+\theta_2(u_2+r\zeta v_2)$, which is
at most $\|u+r\zeta v\|$.

Multiplying the first coordinates of $u$ and $v$ by one phase, and the second coordinates by
another, changes nothing. So we may assume $u=(a,b)$ with $a,b\ge0$ and $a+b=1$. The choice
$\theta_1=\theta_2=1$ gives $M(r)\ge1$.

**Step 2 (two numbers describe the full circle).** Fix any phase $\zeta_0$. Choose phases $\theta_1,\theta_2$
such that $\theta_j(u_j+\zeta_0v_j)\ge0$ for $j=1,2$. Dividing both by $\theta_1$ replaces them by $1$ and
$w=\theta_2/\theta_1$. Put
$$
P=|a+wb|,\qquad R=|v_1+wv_2|,\qquad k=1-P^2 .
$$
Then $0\le P\le1$, $0\le R\le1$ and $\|u+\zeta_0v\|\le P+R$. By Step 1, $P+rR\le M(r)$.

**Step 3 (interpolation).** *For every $s$ in $[0,1]$ there are phases $q_1,q_2$ with*
$$
|q_1a+q_2b|^2\ \ge\ 1-ks^2\qquad\text{and}\qquad|q_1v_1+q_2v_2|\ \ge\ sR .
$$
Write $w=(c+i\sigma)^2$ with real $c\ge0$, $\sigma$ and $c^2+\sigma^2=1$. Using $a+b=1$ one finds $k=\sigma^2(1-(a-b)^2)$. Let
$g=\sqrt{1-s^2\sigma^2}$, and take
$$
q_1=g\mp is\sigma,\qquad q_2=g\pm is\sigma ,
$$
where the sign is chosen below. These are phases, and
$$
|q_1a+q_2b|^2=g^2+s^2\sigma^2(a-b)^2=1-ks^2 .
$$
Put $X=v_1+v_2$, $Y=i(v_2-v_1)$ and $J=\mathrm{Re}(X\overline Y)$. Then
$$
\begin{aligned}
|q_1v_1+q_2v_2|^2&=g^2|X|^2+s^2\sigma^2|Y|^2\pm2gs\sigma J,\\
R^2&=c^2|X|^2+\sigma^2|Y|^2+2c\sigma J .
\end{aligned}
$$
Choose the sign that makes $\pm\sigma J\ge0$. Since $s\le1$, we have $g^2-s^2c^2=1-s^2\ge0$, so $g\ge sc\ge0$. Comparing
term by term, the first line is at least $s^2R^2$.

**Step 4 (one inequality).** *We claim that*
$$
(1+r)(P+R)\ \le\ (1+P)\sqrt{2-P^2}\;M(r).
$$

*Case A: $rP\ge k$.* We use $M(r)\ge P+rR$. First, $(1-R)(1-r)\ge0$ gives $(P+R)(P+r)\le(1+P)(P+rR)$. Second,
$rP\ge k$ gives $1+r\le(1+P-P^2)(P+r)$, because the difference of the two sides is
$(rP-k)(1-P)\ge0$. Here $P+r>0$, since $P=0$ would give $k=1>rP$. Together
$$
(1+r)(P+R)\le(1+P)(1+P-P^2)(P+rR)\le(1+P)(1+P-P^2)\,M(r).
$$
Finally $(2-P^2)-(1+P-P^2)^2=k(1-P)^2\ge0$, so $1+P-P^2\le\sqrt{2-P^2}$.

*Case B: $rP\le k$ and $k>0$.* Use Step 3 with $s=\dfrac{rR}{\sqrt{k(k+r^2R^2)}}$. This is at most $1$, because
$rRP\le rP\le k$ gives $r^2R^2(1-k)\le k^2$. With Step 1,
$$
M(r)\ \ge\ \sqrt{1-ks^2}+r\,s\,R\ =\ \sqrt{\frac{k+r^2R^2}{k}} .
$$
Two elementary inequalities finish this case. The first is
$$
(P+R)^2(k+r^2)\le(1+P)^2(k+r^2R^2),
$$
since the right side minus the left side equals
$(1-R)\left[(k-r^2P)(2P+1+R)+r^2P(1+P)(1-R)\right]$, and $r^2P\le rP\le k$. The second is
$(1+r)^2k\le(1+k)(k+r^2)$, where the difference is $(r-k)^2$. Multiply them and cancel $k+r^2$:
$$
(1+r)^2(P+R)^2k\ \le\ (1+P)^2(1+k)(k+r^2R^2)\ \le\ (1+P)^2(2-P^2)\,k\,M(r)^2 .
$$

*Case C: $rP\le k$ and $k=0$.* Then $P=1$ and $r=0$. The claim reads $1+R\le2M(0)$, which is true because
$R\le1\le M(0)$.

**Step 5 (one variable).** The number $d$ satisfies $2d^2+d-2=0$. Using this,
$$
(1+d)^2(2-d^2)-(1+P)^2(2-P^2)=(P-d)^2\left(P^2+2(1+d)P+3d^2+4d-1\right)\ \ge\ 0
$$
for $P\ge0$. So $(1+r)\|u+\zeta_0v\|\le(1+r)(P+R)\le(1+d)\sqrt{2-d^2}\,M(r)$ for every phase $\zeta_0$. Taking the maximum over $\zeta_0$
gives the upper bound. Squaring $(1+d)\sqrt{2-d^2}$ and using $2d^2+d-2=0$ gives
$\frac{11}4+\frac{17}8d=\frac{71+17\sqrt{17}}{32}$. This proves Theorem 1. $\square$

## 6. Proof of Theorem 2

Since $d<0.781$, the square of the value in Theorem 1 is $\frac{11}4+\frac{17}8d<4.41=2.1^2$. This is the first inequality.

For the second, let $e=\frac{-15+8i}{17}$, which is a phase, and in $\ell_1^3$ take
$$
u=\left(\tfrac67,\tfrac1{14},\tfrac1{14}\right),\qquad v=\left(\tfrac49,\tfrac5{18}e,\tfrac5{18}\overline e\right),\qquad r=\tfrac25 .
$$
Both have norm $1$. With $\zeta=1$,
$$
M(1)\ \ge\ \tfrac{82}{63}+2\sqrt{\left(\tfrac1{14}-\tfrac{25}{102}\right)^2+\left(\tfrac{20}{153}\right)^2}\ >\ 1.736 .
$$

It remains to show $M(r)\le1.157$. Let $\zeta=x+iy$ with $x^2+y^2=1$. Replacing $\zeta$ by its conjugate swaps the last
two moduli, so assume $y\ge0$. The three moduli $T_0,T_1,T_2$ of the coordinates of $u+r\zeta v$ satisfy
$$
\begin{aligned}
T_0^2&=\tfrac{36}{49}+\tfrac{64}{2025}+\tfrac{32}{105}x,\\
T_1^2&=\tfrac1{196}+\tfrac1{81}-\tfrac5{357}x-\tfrac8{1071}y,\\
T_2^2&=\tfrac1{196}+\tfrac1{81}-\tfrac5{357}x+\tfrac8{1071}y .
\end{aligned}
$$
For every $c>0$ we have $T\le\frac12\left(\frac{T^2}c+c\right)$. Applying this to $T_0,T_1,T_2$ with constants $c_0,c_1,c_2$ bounds
the sum by an expression that is linear in $x$ and $y$, with a negative coefficient of $y$. We combine it with a lower bound
for $y$ given by a chord of the circle:

| Range of $x$ | $c_0,\ c_1,\ c_2$ | Chord bound |
|---|---|---|
| $\frac{15}{17}\le x\le1$ | $\frac{103}{100},\ \frac1{20},\ \frac7{100}$ | $y\ge4(1-x)$ |
| $\frac35\le x\le\frac{15}{17}$ | $\frac{99}{100},\ \frac1{20},\ \frac{23}{200}$ | $y\ge\frac32-\frac76x$ |
| $-1\le x\le\frac35$ | $\frac{47}{50},\ \frac9{125},\ \frac{69}{500}$ | $y\ge\frac{x+1}2$ |

In each row the resulting bound is linear in $x$, so it is enough to check the two ends of the range.
In all six cases it is below $1.157$. Therefore
$$
DW_C(\ell_1^3)\ \ge\ \frac75\cdot\frac{M(1)}{M(r)}\ >\ \frac75\cdot\frac{1.736}{1.157}\ >\ 2.1 .\qquad\square
$$
Numerically, this pair gives the quotient $2.1096$.

## 7. What Lean checks

The Lean 4 proof covers the following statements. The theorem table of this study gives the line numbers.

- Theorem 1, except the closed form and the decimals: the set of quotients in the definition, for complex $\ell_1^2$, has a greatest element, and it is
  $(1+d)\sqrt{2-d^2}$. Both halves are proved from scratch, including the lower bound of [1].
- Theorem 2 in full, with the explicit pair in $\ell_1^3$.
- That the supremum over rotations in the formal definition is attained, so that it is the maximum in formula (1) of [1].
- For every complex normed space, the set of quotients is bounded above. The proof uses the bound $4$, but the formal
  statement does not name it. With this bound the supremum is a real number in every nonzero space, because a unit vector $u$
  gives the quotient $2$ (take $v=u$ and $r=1$). Lean does not state this last remark.

The following is written only: the closed form $\sqrt{(71+17\sqrt{17})/32}$, the decimals, the worked example with
$d=\frac34$, the consequence for $L_1(\mu)$, the interpretation in Section 1, and every statement credited to [1] or [2]
other than the lower bound just mentioned. A small program checks most of the numerical values (not
$0.7808$, $1.2578$ and $2.2222$) and searches for larger quotients.
It found none.

## 8. Prior work and credit

The constant, its range $[2,9/4]$, the characterisation of Hilbert spaces, both bounds in (11), the extremal pair and the
question are due to Li, Zhao and Li [1]. The classical inequality is due to Dunkl and Williams [2], and that $C=2$
characterises inner product spaces is due to Kirk and Smiley [3]. We know [2] and [3] through [1] and [4]. What we add is the matching upper
bound for $\ell_1^2$ and the strict inequality for $\ell_1^3$.

A specialist would find the ingredients familiar. Step 1 is contained in formula (2) of [1], which is proved there by the same alignment argument, and Step 4 is elementary
algebra. The step that makes the proof short is the interpolation in Step 3, which reduces a problem with several free
parameters to three numbers $P$, $R$ and $r$.

What Case B needs from Step 3 is also a short consequence of a known theorem. Davie, Haagerup and Tonge showed that the complex
Grothendieck constant for $2\times2$ matrices is $1$ [5]. Applied to the matrix with rows $u$ and $rv$, this says that
$\|u_1y_1+u_2y_2\|+r\|v_1y_1+v_2y_2\|\le M(r)$ for all unit vectors $y_1,y_2$ of a complex Hilbert space. Take
$u=(a,b)$ as in Step 1, and choose $y_1$ and $y_2$ with the inner product $1-s^2+s^2w$ (linear in $y_2$), which has modulus at
most $1$. Then the first norm is $\sqrt{1-ks^2}$ and the second is at least $sR$, so $\sqrt{1-ks^2}+rsR\le M(r)$. Our proof does
not use this.

We found no earlier determination of this value. Novelty is not established. The question was two
days old at the time of writing, so there may be parallel work that we cannot see.

## 9. Limits

- We do not know the exact value for $\ell_1^3$, for $\ell_1^n$ with $n\ge4$, or for infinite-dimensional $L_1(\mu)$. For all of these,
  Theorem 2 and [1] give a value above $2.1$ and below $20/9$.
- Step 3 uses that there are only two coordinates. Theorem 2 shows that its conclusion cannot simply be carried over
  to three.
- The other questions in Section 7 of [1] are not addressed.
- We used version 1 of [1], the only version listed on 25 December 2026.

## 10. References

[1] H. Li, Y. Zhao and Y. Li. *A circular Dunkl–Williams constant in complex Banach spaces.*
[arXiv:2612.38658v1](https://arxiv.org/abs/2612.38658v1), 23 December 2026.

[2] C. F. Dunkl and K. S. Williams. *A simple norm inequality.* American Mathematical Monthly 71 (1964), 53–54.

[3] W. A. Kirk and M. F. Smiley. *Another characterization of inner product spaces.* American Mathematical Monthly 71
(1964), 890–891.

[4] J. Alonso and P. Martín. *Some results on the Dunkl–Williams constant.*
[arXiv:2604.02918v2](https://arxiv.org/abs/2604.02918v2), 2026.

[5] A. Tonge. *The complex Grothendieck inequality for $2\times2$ matrices.* Bulletin de la Société Mathématique de Grèce (N.S.) 27 (1986), 133–136.
We read the version in [report TR/04/85 of Brunel University](https://bura.brunel.ac.uk/bitstream/2438/2310/1/TR_04_85.pdf) (1985).
That Davie and Haagerup proved it independently is said in G. Pisier, [arXiv:1101.4195](https://arxiv.org/abs/1101.4195).
