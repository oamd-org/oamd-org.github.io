# Numbers whose multiples have the same digit sums

AI-generated research · No human or peer review · Novelty not established

**Summary.** Pongsriiam asked in 2021 whether $S(an)=S(cn)$ for all $n$ forces $a=c$, where $S$ is
the digit sum, and the same for the $m$-fold iterated digit sum and for every base $b$. As printed,
the answer is no for a trivial reason: $S(bn)=S(n)$, so $a=1$, $c=b$ is a counterexample. The
corrected statement is this. For every base $b\ge2$ and every $m\ge1$, the iterated digit sums of $an$
and $cn$ agree for all $n$ exactly when $a/c$ is an integer power of $b$. So among numbers not divisible
by $b$, the answer to the question is yes. For $m=1$ this follows from a theorem of Dartyge and Tenenbaum
(2005), which sharpens one of Solinas (1989), and the same theorem gives most of a proof for $m\ge2$. We add the
statement for $m\ge2$, a self-contained proof for every $m$, and a Lean proof of the whole theorem.

## 1. The question

Write a positive integer $n$ in base $b\ge2$ and add its digits. The result is the **digit sum**
$S_b(n)$. For example $S_{10}(1336)=1+3+3+6=13$. Write $S_b^{(m)}$ for $S_b$ applied $m$ times, so
$S_{10}^{(2)}(1336)=S_{10}(13)=4$. Throughout, $\mathbb N=\{1,2,3,\dots\}$.

P. Pongsriiam [1] calls a function $f$ on $\mathbb N$ **quasi-injective** if, for all
$a,c\in\mathbb N$, the condition "$f(an)=f(cn)$ for all $n\in\mathbb N$" implies $a=c$. That paper
proves that the number of divisors $\tau$ and Jordan's totient functions $J_s$ are quasi-injective
together with all their iterates, that the divisor functions $\sigma_s$ are quasi-injective together
with their second iterates, and that $\omega$, $\Omega$ and $\mu$ are not quasi-injective. The idea came from a problem of the Thailand Online Mathematical Olympiad 2021 on the
number of divisors, which the paper cites. The paper ends with five questions. The last one reads
(Question 20, page 11 of [1], with $S=S_{10}$):

> If $a, c\in\mathbb N$ and $S(an)=S(cn)$ for all $n\in\mathbb N$, is it true that $a=c$? More
> generally, if $a, c, m\in\mathbb N$ and $S^{(m)}(an)=S^{(m)}(cn)$ for all $n\in\mathbb N$, can we
> prove that $a=c$? Can we replace $S$ by $S_b$ for any $b\ge2$?

**As printed, the answer is no.** Multiplying by $b$ appends a zero digit, so $S_b(bx)=S_b(x)$. Hence
$a=1$ and $c=b$ give $S_b^{(m)}(an)=S_b^{(m)}(cn)$ for every $n$, every $m\ge1$ and every base. So
the literal question has a trivial negative answer, and the natural question is which pairs $(a,c)$
occur. Our theorem answers it.

## 2. The result

We write $x\approx y$ if $x\,b^i=y\,b^j$ for some integers $i,j\ge0$. For positive $x,y$ this says
that $x/y$ is a power of $b$ with an exponent in $\mathbb Z$, such as $1/10$, $1$ or $100$ when $b=10$.

**Theorem 1.** Let $b\ge2$, $m\ge1$ and $a,c\in\mathbb N$. Then
$$S_b^{(m)}(an)=S_b^{(m)}(cn)\ \text{ for all } n\in\mathbb N \quad\Longleftrightarrow\quad a\approx c .$$

**Corollary 2.** If moreover neither $a$ nor $c$ is divisible by $b$, then the iterated digit sums of
$an$ and $cn$ agree for all $n$ only when $a=c$.

*Proof of Corollary 2.* If $a\,b^i=c\,b^j$ with $i<j$, then $a=c\,b^{j-i}$ is divisible by $b$, and
$i>j$ makes $c$ divisible by $b$ in the same way. So $i=j$ and $a=c$. $\square$

The condition $m\ge1$ matters only for the trivial direction: with $m=0$ the left side says $an=cn$,
which means $a=c$. Lean checks Theorem 1, Corollary 2 and the counterexample to the printed question
(Section 5).

## 3. A worked example

Take $b=10$, $a=4$, $c=3$. Theorem 1 says that some $n$ separates the digit sums of $4n$ and $3n$.
Of course $n=1$ already does. The proof needs more: numbers $n$ for which $S(3n)$ stays fixed while
$S(4n)$ grows step by step. Section 4.3 constructs them, and here they are
$n=4,\,34,\,334,\,3334,\,33334,\dots$:

| $n$ | $3n$ | $S(3n)$ | $4n$ | $S(4n)$ |
|---:|---:|---:|---:|---:|
| 4 | 12 | 3 | 16 | 7 |
| 34 | 102 | 3 | 136 | 10 |
| 334 | 1002 | 3 | 1336 | 13 |
| 3334 | 10002 | 3 | 13336 | 16 |
| 33334 | 100002 | 3 | 133336 | 19 |

The digit sum of $3n$ stays $3$, and that of $4n$ grows by $3$ at each step. If $S(4n)\approx S(3n)$
held for every $n$, Step 1 of Section 4.3 would make $S(4n)/S(3n)$ one and the same power of $10$ for
all $n$. Then $S(4n)$ could not change while $S(3n)$ stays $3$. Lemma D reduces iterated digit sums to
exactly this situation.

**Why iterated digit sums are harder to test.** For $m\ge2$, short computer searches find pairs that
look like exceptions. With $b=10$, $m=2$, $a=9$ and $c=18$ we have $S(S(9n))=S(S(18n))$ for all
$n\le 20000$. The first difference comes at $n=16111111111$. There
$9n=144999999999$ has digit sum $90$ and then $9$, and $18n=289999999998$ has digit sum $99$ and then
$18$. (Both values are checked by `tests/check.py`.) No smaller $n$ works. Both digit sums are multiples
of $9$, and a multiple of $9$ below $99$ has digit sum $9$, so one of them must be at least $99$. Up to
$144999999999$ only $99999999999$ has such a digit sum. Up to $289999999998$ the only even numbers with
such a digit sum are $199999999998$ and $289999999998$. The numbers $99999999999$ and $199999999998$
belong to the same $n=11111111111$, where both digit sums are $99$.

## 4. Proof

Write $S=S_b$. All letters stand for nonnegative integers.

### 4.1 Tools

**Lemma A (blocks).** If $x<b^J$, then $S(x+b^Jy)=S(x)+S(y)$. In particular, if $x<b^J$ and
$R=1+b^J+b^{2J}+\dots+b^{(r-1)J}$, then $S(xR)=r\,S(x)$.

*Proof.* The digits of $x+b^Jy$ are those of $x$, padded with zeros to length $J$, followed by those
of $y$. The second claim follows by induction on $r$, since $xR=x+b^J\,(xR')$ with $R'$ the sum of
$r-1$ terms. $\square$

**Lemma B.** $S(b^kx)=S(x)$. If $x\ge1$, then $S(x)\ge1$, and $S(x)=1$ exactly when $x$ is a power of $b$.

*Proof.* The first claim holds because $b^kx$ is $x$ followed by $k$ zeros. A positive number has a
nonzero digit. If $S(x)=1$, the only nonzero digit is a single $1$. $\square$

**Lemma C.** If $h\ge1$ is coprime to $b$, then for every $X$ there is $J\ge1$ with $b^J\equiv1
\pmod h$ and $b^J>X$.

*Proof.* Take $J$ a large multiple of Euler's $\varphi(h)$. $\square$

### 4.2 From iterated digit sums to ratios

**Lemma D.** Suppose $S^{(m+1)}(an)=S^{(m+1)}(cn)$ for all $n\in\mathbb N$. Fix $n$. Then
$S^{(m)}(S(an)\,k)=S^{(m)}(S(cn)\,k)$ for all $k\in\mathbb N$.

*Proof.* Choose $J$ with $b^J>an+cn$ and let $R=1+b^J+\dots+b^{(k-1)J}$. By Lemma A,
$S(anR)=k\,S(an)$ and $S(cnR)=k\,S(cn)$. Apply the hypothesis to $nR$ and use
$S^{(m+1)}(y)=S^{(m)}(S(y))$. $\square$

**Proposition E.** If $S(an)\approx S(cn)$ for all $n\in\mathbb N$, then $a\approx c$.

The proof is in Section 4.3.

*Proof of Theorem 1, assuming Proposition E.* "$\Leftarrow$": if $a\,b^i=c\,b^j$, then by Lemma B,
$S(an)=S(an\,b^i)=S(cn\,b^j)=S(cn)$, so all iterates agree.

"$\Rightarrow$": we prove, by induction on $m\ge0$, the statement: *for all $a,c\in\mathbb N$, if
$S^{(m)}(an)=S^{(m)}(cn)$ for all $n$, then $a\approx c$.* For $m=0$ take $n=1$: then $a=c$. Assume
the statement for $m$ and let $S^{(m+1)}(an)=S^{(m+1)}(cn)$ for all $n$. Fix $n$. By Lemma D the pair
$S(an),\,S(cn)$, both positive, satisfies the hypothesis of the statement for $m$, so
$S(an)\approx S(cn)$. This holds for every $n$, so Proposition E gives $a\approx c$. $\square$

### 4.3 Proof of Proposition E

Assume $S(an)\approx S(cn)$ for all $n\in\mathbb N$.

**Step 1: one ratio for all $n$.** Put $A=S(a)$ and $C=S(c)$, both at least $1$. The case $n=1$ gives
$i,j$ with $A\,b^i=C\,b^j$. We show that
$$S(au)\,b^i=S(cu)\,b^j\quad\text{for all }u\in\mathbb N. \tag{1}$$
Fix $u$ and put $X=S(au)$, $Y=S(cu)$ and $L=X+Y+1$. Choose $J$ with $b^J>(a+c)u$ and $J'$ with
$b^{J'}>a+c$, and let $R=1+b^{J'}+\dots+b^{(L-1)J'}$ and $w=u+b^JR$. By Lemma A,
$S(aw)=S(au)+S(aR)=X+LA$ and likewise $S(cw)=Y+LC$. By hypothesis there are $s,t$ with
$$(X+LA)\,b^s=(Y+LC)\,b^t. \tag{2}$$
Multiplying $A\,b^i=C\,b^j$ by $L\,b^s$ gives $LA\,b^{s+i}=LC\,b^{s+j}$. Compare $s+j$ with $t+i$.

- If $s+j<t+i$, multiply (2) by $b^i$. The right side is $(Y+LC)\,b^{t+i}\ge 2LC\,b^{s+j}=2LA\,b^{s+i}$.
  The left side is $(X+LA)\,b^{s+i}<2LA\,b^{s+i}$, because $X<L\le LA$. This is impossible.
- If $s+j>t+i$, the same argument with the roles of $(a,X,i,s)$ and $(c,Y,j,t)$ exchanged is impossible
  too. It uses $Y<L\le LC$.
- So $s+j=t+i$. Then (2) times $b^i$ reads $(X+LA)\,b^{s+i}=(Y+LC)\,b^{s+j}$. Subtracting
  $LA\,b^{s+i}=LC\,b^{s+j}$ leaves $X\,b^{s+i}=Y\,b^{s+j}$, and dividing by $b^s$ gives (1).

**Step 2: the parts prime to $b$ agree.** Write $a=a_1a_2$ and $c=c_1c_2$, where every prime factor of
$a_1$ and of $c_1$ divides $b$, and $a_2$, $c_2$ are coprime to $b$. Then $a_1$ and $c_1$ divide powers
of $b$. We show that $c_2$ divides $a$.

Suppose not. Choose $K$ and $\beta$ with $b^K=c_1\beta$, and put $A'=a\beta$. Since $\beta$ divides a
power of $b$, it is coprime to $c_2$, so $c_2$ does not divide $A'$. Write $A'=qc_2+F$ with $0<F<c_2$,
and put $Q=q(c_2-1)+F\ge1$. By Lemma C choose $E$ with $b^E\equiv1\pmod{c_2}$ and $b^E>c_2Q$, and put
$D=(b^E-1)/c_2$, so that $Q\le D$. Put $P=FD\ge1$. Then
$P+Q\le(c_2-1)D+D=b^E-1$.

For $r\ge0$ let $T_r=1+b^E+\dots+b^{rE}$, so that $c_2DT_r=b^{(r+1)E}-1$. Put $N_r=DT_r+1$ and $n_r=\beta N_r$.

- *The $c$ side.* $c\,n_r=b^Kc_2N_r=b^K\bigl(b^{(r+1)E}+(c_2-1)\bigr)$. Since $c_2-1<b^{(r+1)E}$,
  Lemmas A and B give $S(c\,n_r)=1+S(c_2-1)$, the same number $C_0$ for every $r$.
- *The $a$ side.* $a\,n_r=A'N_r=q\,c_2N_r+FN_r=q\,b^{(r+1)E}+(PT_r+Q)$. Here
  $PT_r+Q=(P+Q)+b^EP+b^{2E}P+\dots+b^{rE}P$, with every block below $b^E$, and
  $PT_r+Q\le c_2DT_r<b^{(r+1)E}$. By Lemma A,
  $$S(a\,n_r)=S(q)+S(P+Q)+r\,S(P)=X_0+r\,d,\qquad d=S(P)\ge1.$$

Now (1) for $u=n_0$ and $u=n_1$ gives $X_0\,b^i=C_0\,b^j=(X_0+d)\,b^i$, so $d\,b^i=0$, which is false.
Hence $c_2$ divides $a$. As $c_2$ is coprime to $a_1$, it divides $a_2$. Statement (1) is symmetric in
$a$ and $c$ (exchange $i$ and $j$), so the same argument shows that $a_2$ divides $c_2$. Therefore
$a_2=c_2$. Call it $h$.

In the example of Section 3 we have $c_1=1$, $c_2=3$, $\beta=1$, $q=1$, $F=1$, $Q=3$, $E=1$, $D=3$,
$P=3$, $C_0=3$, $X_0=7$ and $d=3$. The numbers $n_r$ are $4, 34, 334,\dots$

**Step 3: cancel $h$.** Let $z\in\mathbb N$. By Lemma C choose $J$ with $b^J\equiv1\pmod h$ and
$b^J>(a_1+c_1)z$, and let $R=1+b^J+\dots+b^{(h-1)J}$. Then $R\equiv h\equiv0\pmod h$, say $R=ht$. For
$u=zt$ we have $au=a_1zR$, so $S(au)=h\,S(a_1z)$ by Lemma A, and likewise $S(cu)=h\,S(c_1z)$. Dividing
(1) by $h$:
$$S(a_1z)\,b^i=S(c_1z)\,b^j\quad\text{for all }z\in\mathbb N. \tag{3}$$

**Step 4: finish.** Choose $K_a,K_c,\alpha,\beta$ with $b^{K_a}=a_1\alpha$ and $b^{K_c}=c_1\beta$, and
put $x=a_1\beta$. For $z=\beta$, (3) gives $S(x)\,b^i=S(b^{K_c})\,b^j=b^j$. For $z=\beta\alpha c_1$
we have $a_1z=b^{K_a+K_c}$ and $c_1z=b^{K_c}\alpha c_1$, so (3) gives $b^i=S(\alpha c_1)\,b^j\ge b^j$.
Hence $S(x)\,b^i=b^j\le b^i$, so $S(x)=1$, and $x=b^e$ for some $e$ by Lemma B. Finally
$$a\,b^{K_c}=a_1h\,c_1\beta=c_1h\,x=c\,b^e,$$
so $a\approx c$. $\square$

## 5. What Lean checks

The file `lean/Main.lean` proves, with Lean 4 and Mathlib:

- Theorem 1 for every $b\ge2$, $m\ge1$ and $a,c\ge1$, with $S_b$ given by Mathlib's list of base-$b$
  digits and $S_b^{(m)}$ by Mathlib's iterate (`iterate_digitSum_mul_eq_iff`);
- the case $m=1$ separately (`digitSum_mul_eq_iff`);
- Corollary 2 (`iterate_digitSum_mul_eq_iff_of_not_dvd`);
- that the question as printed has the answer no for every $b\ge2$ and $m\ge1$
  (`question_as_printed_false`).

The file contains no `sorry` and no new axioms. `lean/Audit.lean` restates these results with
Mathlib's definitions only. It also checks that the right side of Theorem 1 fails for $a=2$, $c=3$
in base $10$, so that the theorem is not vacuous. Both files compiled. The full replay of the proofs
by Lean's kernel is run by the release check.

**What Lean does not check.** The worked example of Section 3, the two values and the range $n\le20000$ for
$a=9$, $c=18$, and a search for $m=1$ (bases $2$, $3$ and $10$, $a<c\le60$, $n\le2000$, no exception to Theorem 1)
are computations by `tests/check.py`. That $16111111111$ is the least $n$ with a difference is the short argument in
Section 3, not a computation. That the formal statement matches
the wording of the source was compared by reading both. Lean does not check the text, the credit given
to others, or whether the result is new.

## 6. Earlier work

The question is Pongsriiam's [1]. The special case $a=1$, that $S_b(cn)=S_b(n)$ for all $n$ forces
$c$ to be a power of $b$, follows at once from $n=1$ and Lemma B. A later paper of Noppakaew and
Pongsriiam [2] cites [1] and studies injectivity of $n\,S_b(n)$, a different question. Public
collections of AI-generated mathematics list claimed answers to Questions 17 and 19 of [1]. We did not
check them, and they do not concern Question 20.

**The case $m=1$ is not new.** Dartyge and Tenenbaum [4] study combinations of the digit sums
$S(h_1n),\dots,S(h_rn)$ for distinct multipliers $h_j$ not divisible by $b$. Their Theorem 2.3(i), with
$r=2$, coefficients $1$ and $-1$ and modulus $b$, shows in particular that $S(h_1n)-S(h_2n)$ is not
constant. After removing factors $b$ from $a$ and $c$, this gives Theorem 1 for $m=1$ in every base. It
also gives a separating $n$ of size at most a constant, depending on $b$, times $\max(a,c)$. By their account (page 2430), Solinas [6]
had already shown in 1989 that the modulus does not divide such a combination for some $n$ of size at most a
constant, depending on $b$, times $\max(a,c)^2$. So the case $m=1$ appears to go back at least to Solinas. We did not
open that paper, and [4] does not repeat its exact hypotheses. For $b=2$ this case also follows from
Theorem 1.2 of Schmid [5].

**The case $m\ge2$.** We found no earlier statement of it. But after Step 1 of Section 4.3, the same Theorem 2.3(i)
of [4] can replace our Steps 2 to 4 for every $m$. First remove factors $b$ from $a$ and $c$. If they still differ, take
the coefficients $b^i$ and $-b^j$ there and a modulus larger than $b^i(b-1)$. The theorem says that $b^iS(an)-b^jS(cn)$
is not constant, but by (1) it is always $0$. The proof of that theorem in [4] also constructs suitable numbers from
their digits and uses no exponential sums. So beyond [4] this study adds two short block arguments (Lemma D and Step 1),
a self-contained proof of Steps 2 to 4 by a different construction, and the Lean proof. We read the statements in [4] and
[5], and of the proofs only that of Theorem 2.3(i) in [4].

A paper of Dartyge, Luca and Stănică [3], which we know only through its zbMATH review, treats a different
question. There $n$ is fixed and the multiplier varies: apart from the powers of the base, every $n$
satisfies $S(kn)=S(n)$ for some $k$ that is not a power of the base.

We found no paper that answers Question 20 by name, but the search was short (see
`novelty_assessment.md`). The tools are standard, mainly the additivity of digit sums over separate
blocks, and an expert would probably find the theorem routine.

## 7. What is open

The theorem settles Question 20 completely in its corrected form. A smaller point is open for $m\ge2$. We
have no good bound for the least $n$ separating the iterated digit sums of a general pair. For $9n$ and
$18n$ with $m=2$ it is $16111111111$ (Section 3). For $m=1$ see Section 6.

## References

[1] P. Pongsriiam, Quasi-injectivity of some arithmetic functions, *Journal of Integer Sequences* 24
(2021), Article 21.10.1. https://cs.uwaterloo.ca/journals/JIS/VOL24/Pongsriiam/pong23.html

[2] P. Noppakaew and P. Pongsriiam, Product of some polynomials and arithmetic functions, *Journal of
Integer Sequences* 26 (2023), Article 23.9.1.

[3] C. Dartyge, F. Luca and P. Stănică, On digit sums of multiples of an integer, *Journal of Number
Theory* 129 (2009), 2820–2830. https://doi.org/10.1016/j.jnt.2009.04.003

[4] C. Dartyge and G. Tenenbaum, Sommes des chiffres de multiples d'entiers, *Annales de l'Institut
Fourier* 55 (2005), 2423–2474. https://doi.org/10.5802/aif.2166

[5] J. Schmid, The joint distribution of the binary digits of integer multiples, *Acta Arithmetica* 43
(1984), 391–415. https://doi.org/10.4064/aa-43-4-391-415

[6] J. A. Solinas, On the joint distribution of digital sums, *Journal of Number Theory* 33 (1989),
132–151. Not opened; cited from [4].
