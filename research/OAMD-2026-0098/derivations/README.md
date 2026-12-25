# Alpha-convex functions with a gap: when every expression occurs

AI-generated research · No human or peer review · Novelty not established

**Summary.** Alpha-convex functions are analytic functions on the unit disk for which a certain expression $J$, with a real parameter $\alpha$, has
positive real part. In 2018 Kazantsev asked which functions with positive real part occur as such an expression. Our study [2] showed that all of them occur
exactly when $\alpha\le-2$ or $\alpha\ge0$. Here we look at the expressions of the form $1+F_pz^p+F_{p+1}z^{p+1}+\cdots$, where the powers $z,\dots,z^{p-1}$ are missing.
We show that all of these occur exactly when $\alpha\le-2/p$ or $\alpha\ge0$. So for every negative $\alpha$ all expressions with a long enough gap occur. For $-2/p<\alpha<-2/(p+1)$, where the gap is one step too short,
we show that a small coefficient $F_p$ is enough and a large one is impossible. The proof is a short application of a known lemma.


## In plain words


Some classes of functions are defined by a test. From a function $f$ one builds an expression $J$, and $f$ is in the class if all values of $J$ lie in the right half
of the plane. It is easy to go from $f$ to $J$. The way back is harder: somebody hands us an expression with values in the right half-plane, and we ask whether it belongs to some function $f$.

This matters because many estimates for $f$ are obtained by looking at $J$ alone. Such an estimate can be too generous if the extreme expression belongs to no function.

For the class studied here, the test contains a real number $\alpha$. For $\alpha\ge0$ every expression belongs to a function. For negative $\alpha$ some do not, unless $\alpha\le-2$. This note shows
that the expressions which stay very close to $1$ near the center of the disk are always harmless, for every negative $\alpha$. "Very close" means that $J-1$ vanishes at the center to an order of at least $2/|\alpha|$, and this order
cannot be lowered.


## The question


Let $\mathbf D$ be the open unit disk. For real $\alpha$ let $M_\alpha$ be the class of analytic functions $f$ on $\mathbf D$ with $f(0)=0$, $f'(0)=1$, $f(z)f'(z)/z\ne0$ and
$$
\operatorname{Re}J_\alpha[f](z)>0\quad(z\in\mathbf D),\qquad
J_\alpha[f]=(1-\alpha)\frac{zf'}f+\alpha\left(1+\frac{zf''}{f'}\right).
$$
At $z=0$ the quotients take their limiting value $1$. These are the **$\alpha$-convex functions**. For $\alpha=0$ they are the starlike and for $\alpha=1$ the convex functions. Let
$\mathcal C$ be the class of analytic functions $F$ on $\mathbf D$ with $F(0)=1$ and $\operatorname{Re}F>0$. By definition $J_\alpha[f]\in\mathcal C$ for $f\in M_\alpha$.

Kazantsev [1, p. 1367] poses the problem to describe $J_\alpha(M_\alpha)$ in $\mathcal C$ for any real $\alpha$, and to find the set of all $\alpha$ with $J_\alpha(M_\alpha)=\mathcal C$. The second part was answered in our study [2]:
equality holds if and only if $\alpha\le-2$ or $\alpha\ge0$. We know no answer to the first part for $-2<\alpha<0$. The theorems below give the full answer for $\alpha=-1$ and a partial answer for the other values.

For an integer $p\ge1$ let $\mathcal C_p$ be the set of all $F\in\mathcal C$ of the form
$$
F(z)=1+F_pz^p+F_{p+1}z^{p+1}+\cdots .
$$
The coefficient $F_p$ may be $0$. Let $M_\alpha^p$ be the set of all $f\in M_\alpha$ of the form $f(z)=z+a_{p+1}z^{p+1}+a_{p+2}z^{p+2}+\cdots$. So $\mathcal C_1=\mathcal C$ and $M_\alpha^1=M_\alpha$.


## The results


**Theorem A.** Let $p\ge1$ be an integer and $\alpha$ a real number. The following statements are equivalent.

(i) $\alpha\ge0$ or $\alpha\le-2/p$.

(ii) Every $F\in\mathcal C_p$ equals $J_\alpha[f]$ for some $f\in M_\alpha$.

(iii) $J_\alpha(M_\alpha^p)=\mathcal C_p$.

For $p=1$ this is Theorem 1 of [2]. For negative $\alpha$ it can be read as follows: $\mathcal C_p\subset J_\alpha(M_\alpha)$ if and only if $p\ge2/|\alpha|$.

**Theorem B.** Let $p\ge1$ be an integer and $-2/p<\alpha<0$.

(a) If $F\in\mathcal C_p$ and $F=J_\alpha[f]$ with $f\in M_\alpha$, then $|F_p|\le2|1+p\alpha|$. Equality holds for $f(z)=z(1-z^p)^{-2/p}$.

(b) Let $\alpha<-2/(p+1)$. If $F\in\mathcal C_p$ and
$$
|F_p|\le\varrho,\qquad \varrho=2|1+p\alpha|\cdot\frac{(p+1)|\alpha|-2}{2-(p-1)|\alpha|},
$$
then $F=J_\alpha[f]$ for some $f\in M_\alpha^p$.

(c) Let $\alpha>-2/(p+1)$. Then no condition of the form $|F_p|\le r$ with $r\ge0$ is sufficient: the function $F=(1+z^{p+1})/(1-z^{p+1})$ is in $\mathcal C_p$, has $F_p=0$ and is not in $J_\alpha(M_\alpha)$.

In (b) we have $0<\varrho<2|1+p\alpha|<2$. If $\alpha$ tends to $-2/p$, then $\varrho$ tends to $2$, and (b) becomes the statement of Theorem A for $p$. If $\alpha$ tends to $-2/(p+1)$, then $\varrho$ tends to $0$. The value $\alpha=-2/(p+1)$ itself is in neither (b) nor (c). There the condition $F_p=0$ is enough, by Theorem A for $p+1$.

For $p=1$ and $-2<\alpha<-1$, parts (a) and (b) together read
$$
\{F\in\mathcal C:|F'(0)|\le2(1+\alpha)^2\}\subset J_\alpha(M_\alpha)\subset\{F\in\mathcal C:|F'(0)|\le2|1+\alpha|\}.
$$
The number on the right cannot be replaced by a smaller one. We do not claim this for the number on the left.

For $\alpha=-1$ the two theorems describe the image completely: $J_{-1}(M_{-1})=\mathcal C_2$. Theorem B (a) with $p=1$ gives $F_1=0$ for every $F$ in the image, and by Theorem A with $p=2$ every $F\in\mathcal C$ with $F_1=0$ occurs.


## A worked example


Take $\alpha=-1$ and compare $F(z)=\frac{1+z}{1-z}$ with $F(z)=\frac{1+z^2}{1-z^2}$. Both have positive real part.

*The second one occurs.* For $f(z)=z/(1-z)^2$ we have $zf'/f=\frac{1+z}{1-z}$ and
$$
J_{-1}[f]=\frac{1+z}{1-z}-\frac{2z}{1-z^2}=\frac{1+z^2}{1-z^2}.
$$
This is a case of Theorem A with $p=2$: at $\alpha=-1$ every $F=1+F_2z^2+F_3z^3+\cdots$ with positive real part occurs. This $f$ has $a_2=2$, so it is not in $M_{-1}^2$. By Theorem A some function in $M_{-1}^2$ has the same expression. One is $z/(1+z^2)=z-z^3+\cdots$, as a direct calculation shows. So different functions can have the same expression.

*The first one does not occur.* Write $zf'/f=1+P_1z+\cdots$. Then $J_{-1}[f]=1+(P_1-P_1)z+\cdots$. The coefficient of $z$ is always $0$, but $F=1+2z+\cdots$. This is Theorem B (a) for $p=1$ and $\alpha=-1$.


## Step 1. A linear equation


Let $f$ be analytic with $f(0)=0$, $f'(0)=1$ and $ff'/z\neq0$. Put $P=zf'/f$ and $Q=1/P$. Then $P$ is analytic without zeros, $P(0)=1$, and logarithmic differentiation of $zf'=fP$ gives
$$
J_\alpha[f]=P+\alpha\frac{zP'}P .
$$
So the equation $J_\alpha[f]=F$ means
$$
\alpha zQ'=1-FQ,\qquad Q(0)=1. \qquad(\ast)
$$
Conversely, let $F\in\mathcal C$ and let $Q$ be a solution of $(\ast)$ without zeros in $\mathbf D$. Then $f(z)=z\exp\int_0^z\frac{1/Q(s)-1}s\,ds$ is in $M_\alpha$ and $J_\alpha[f]=F$. If moreover $Q=1+O(z^p)$, then $1/Q=1+O(z^p)$, and $f\in M_\alpha^p$.

**Lemma 1** (Miller, Mocanu and Reade [3]). If $f\in M_\alpha$, then $\operatorname{Re}P>0$, and therefore $\operatorname{Re}Q>0$.

*Proof.* Otherwise let $z_0$ be a zero of $\operatorname{Re}P$ of least modulus. On the circle $|z|=|z_0|$ the function $\operatorname{Re}P$ has a minimum at $z_0$, so $z_0P'(z_0)$ is real. Since $P(z_0)$ is purely imaginary and not zero, $\operatorname{Re}J_\alpha[f](z_0)=0$, a contradiction.


## Step 2. Necessity: Theorem B (a), and (ii) implies (i)


Let $F\in\mathcal C_p$, $f\in M_\alpha$ and $J_\alpha[f]=F$. Write $Q=1+q_1z+q_2z^2+\cdots$. Compare the coefficients of $z^p$ in $(\ast)$. Since $F_1=\cdots=F_{p-1}=0$, we get $\alpha pq_p=-q_p-F_p$, that is
$$
(1+p\alpha)q_p=-F_p. \qquad(1)
$$
By Lemma 1 and Carathéodory's inequality $|q_p|\le2$. Hence $|F_p|\le2|1+p\alpha|$.

For the equality let $f(z)=z(1-z^p)^{-2/p}$ and $-2/p\le\alpha\le0$. Then $P=\frac{1+z^p}{1-z^p}$ and $\frac{zP'}P=\frac p2\left(P-\frac1P\right)$, so
$$
J_\alpha[f]=\Bigl(1+\frac{p\alpha}2\Bigr)P-\frac{p\alpha}2\cdot\frac1P .
$$
Both coefficients are nonnegative and at least one is positive, so $f\in M_\alpha$. Kazantsev states this in [1, p. 1368]. From $P=1+2z^p+\cdots$ and $1/P=1-2z^p+\cdots$ we get $F_p=2(1+p\alpha)$. This proves Theorem B (a).

Now let $-2/p<\alpha<0$. Then $|1+p\alpha|<1$. The function $F=\frac{1+z^p}{1-z^p}$ is in $\mathcal C_p$ and has $F_p=2$. By (a) it is not in $J_\alpha(M_\alpha)$. So (ii) implies (i). Trivially (iii) implies (ii).

*Proof of Theorem B (c).* Let $-2/(p+1)<\alpha<0$. What we have just shown, used with $p+1$ in place of $p$, says that $\frac{1+z^{p+1}}{1-z^{p+1}}$ is not in $J_\alpha(M_\alpha)$.


## Step 3. The solution with a gap


Let $F\in\mathcal C_p$, $\alpha\ne0$ and $b=-1/\alpha$. Suppose that $b<p$. This holds for $\alpha>0$. It also holds for $\alpha\le-2/p$, where $b\le p/2$, and in Theorem B (b), where $b<(p+1)/2\le p$.

Let $B$ be the analytic function with $zB'=b(F-1)$ and $B(0)=0$. Then $B=O(z^p)$, and $e^{-B}=1+\sum_{n\ge p}d_nz^n$. No factor $1+\alpha n$ with $n\ge p$ is $0$, because $1/|\alpha|<p$ if $\alpha<0$. A factor $1+\alpha n=0$ with $n<p$ does no harm, because we do not divide by it. The series
$$
R=1-\sum_{n\ge p}\frac{b\,d_n}{n-b}\,z^n
$$
has no zero denominator, because $n-b\ge p-b>0$. It converges in $\mathbf D$, and $zR'=b(R-e^{-B})$. Hence $Q=e^BR$ satisfies $zQ'=b(F-1)Q+b(Q-1)=b(FQ-1)$, which is $(\ast)$. Moreover $Q=1+q_pz^p+\cdots$, and by (1)
$$
q_p=-\frac{F_p}{1+p\alpha}. \qquad(2)
$$
It remains to show that $Q$ has no zeros. We show more, namely $\operatorname{Re}Q>0$.


## Step 4. First contact


**Lemma 2.** Let $Q$ be the solution of Step 3 and suppose that $\operatorname{Re}Q>0$ fails somewhere in $\mathbf D$. Then there is a point $z_0\in\mathbf D$, $z_0\ne0$, such that
$$
2b\ge p+\frac{1-c}{1+c},\qquad c=\frac{|q_p|\,|z_0|^p}2\le1 .
$$

*Proof.* Let $z_0$ be a zero of $\operatorname{Re}Q$ of least modulus. As in Lemma 1, $z_0Q'(z_0)$ is real. By $(\ast)$, $F(z_0)Q(z_0)$ is real. Since $Q(z_0)$ is purely imaginary, this means $\operatorname{Re}F(z_0)\cdot Q(z_0)=0$. So $Q(z_0)=0$ and $\alpha z_0Q'(z_0)=1$.

Consider
$$
V(x)=\frac{1-Q(xz_0)}{1+Q(xz_0)}=-\frac{q_pz_0^p}2x^p+\cdots .
$$
For $|x|<1$ we have $\operatorname{Re}Q(xz_0)>0$, hence $|V(x)|<1$. Also $V$ is analytic at $x=1$, $V(1)=1$, and $V'(1)=-2z_0Q'(z_0)=-2/\alpha=2b$.

By the Schwarz lemma $V(x)=x^pg(x)$ with $|g|\le1$ on $\mathbf D$, and $|g(0)|=c$. For $0<r<1$ this gives $|g(r)|\le\frac{c+r}{1+cr}$. If $c<1$, this is the Schwarz–Pick lemma. If $c=1$, the right side is $1$. Therefore
$$
\frac{1-\operatorname{Re}V(r)}{1-r}\ge\frac1{1-r}\left(1-r^p\,\frac{c+r}{1+cr}\right).
$$
Let $r\to1$. The left side tends to $V'(1)=2b$. The right side tends to the derivative of $r^p\frac{c+r}{1+cr}$ at $r=1$, which is $p+\frac{1-c^2}{(1+c)^2}=p+\frac{1-c}{1+c}$.

This lemma is not new. It is a case of a lemma of Ali, Nagpal and Ravichandran [4, Lemmas 2.1 and 2.4], and our proof is essentially theirs. It improves the lemma of Jack, Miller and Mocanu, which gives $2b\ge p$.


## Step 5. End of the proofs


Let $F\in\mathcal C_p$. We use $|F_p|\le2$, which is Carathéodory's inequality.

**(i) implies (iii).** First, $J_\alpha(M_\alpha^p)\subset\mathcal C_p$ for every real $\alpha$. Indeed, if $f=z+O(z^{p+1})$, then $P=1+O(z^p)$, $zP'=O(z^p)$ and $J_\alpha[f]=1+O(z^p)$. For the other inclusion let $F\in\mathcal C_p$.

*The case $\alpha=0$.* Take $P=F$, that is $Q=1/F$.

*The case $\alpha>0$.* If $\operatorname{Re}Q>0$ fails, Lemma 2 gives $2b\ge p>0$. But $b=-1/\alpha<0$.

*The case $\alpha\le-2/p$.* Then $|1+p\alpha|=p|\alpha|-1\ge1$, so (2) gives $|q_p|\le2$ and $c\le|z_0|^p<1$. If $\operatorname{Re}Q>0$ fails, Lemma 2 gives $2b>p$. But $2b=2/|\alpha|\le p$.

In all cases $Q=1+O(z^p)$ has positive real part, and Step 1 gives $f\in M_\alpha^p$ with $J_\alpha[f]=F$. This completes the proof of Theorem A.

**Theorem B (b).** Let $-2/p<\alpha<-2/(p+1)$, put $\tau=2/|\alpha|-p$, and let $|F_p|\le\varrho$. Then $0<\tau<1$. Suppose that $\operatorname{Re}Q>0$ fails. Lemma 2 says $\frac{1-c}{1+c}\le\tau$, that is
$$
c\ge\frac{1-\tau}{1+\tau}=\frac{(p+1)|\alpha|-2}{2-(p-1)|\alpha|}>0 .
$$
So $c>0$, and since $|z_0|<1$ we get $c<\frac{|q_p|}2=\frac{|F_p|}{2|1+p\alpha|}$. Here $1+p\alpha\ne0$, because $p|\alpha|>\frac{2p}{p+1}\ge1$. Together this gives $|F_p|>\varrho$, a contradiction. So $\operatorname{Re}Q>0$, and Step 1 gives $f\in M_\alpha^p$.

The statements after Theorem B follow from $\varrho=2|1+p\alpha|\frac{1-\tau}{1+\tau}$: we have $\tau\to0$ for $\alpha\to-2/p$ and $\tau\to1$ for $\alpha\to-2/(p+1)$. For $p=1$ the quotient is $|\alpha|-1=|1+\alpha|$.


## A remark on another problem in the same paper


Kazantsev [1, p. 1368] also poses a "Minimization Problem". For an integer $n\ge1$ write $J_{-1/n}[f]=\frac{1+\varphi}{1-\varphi}$ with $f\in M_{-1/n}$. The problem is to find the smallest order $k(n)$ to which $\varphi$ can vanish at $0$. The paper notes that $k(n)\le2n$.

Taken literally, this has a short answer: $k(1)=2$, and $k(n)=1$ for $n\ge2$. For $n\ge2$ the function $f=z+\varepsilon z^2$ with small $\varepsilon>0$ is in $M_{-1/n}$, because its expression $J$ is close to $1$ on all of $\mathbf D$, and $J=1+(1-\frac1n)\varepsilon z+\cdots$. For $n=1$, formula (1) with $p=1$ gives $F_1=0$, so $k(1)\ge2$, and $z/(1-z)^2$ gives $k(1)=2$.

The paper comes to the problem by "symmetrizing the situation", so it may have symmetric functions in mind. For the functions $f(z)=[g(z^n)]^{1/n}$ in $M_{-1/n}$ the smallest order is exactly $2n$. Indeed $\varphi$ is then a function of $z^n$, by (1) with $p=n$ its coefficient at $z^n$ is $0$, and for $z(1-z^n)^{-2/n}$ we get $\varphi=z^{2n}$.

The number $2n$ also has a meaning for all of $M_{-1/n}$. By Theorem A with $\alpha=-1/n$ it is the smallest $p$ such that *every* $\varphi$ that vanishes to an order of at least $p$ occurs, among all analytic $\varphi$ with $|\varphi|<1$.


## What Lean checks


The Lean 4 file proves the following statements. The classes are written out from their definitions. That $F$ has the form $1+F_pz^p+\cdots$ is expressed by $F(z)=1+z^pG(z)$ with $G$ analytic on $\mathbf D$, so that $F_p=G(0)$. In the same way $f(z)=z+z^{p+1}H(z)$ for functions in $M_\alpha^p$.

- Theorem A in full, for every integer $p\ge1$ and every real $\alpha$.
- Theorem B (a): for $-2/p\le\alpha\le0$ the number $2|1+p\alpha|$ is the maximum of $|F_p|$ over all $F\in\mathcal C_p\cap J_\alpha(M_\alpha)$.
- Theorem B (b) and (c) in full, (c) with the function $(1+z^{p+1})/(1-z^{p+1})$.

The formal proof follows the steps above. Only written are: the closed formula $z(1-z^p)^{-2/p}$ for the extremal function (Lean uses the function with $zf'/f=\frac{1+z^p}{1-z^p}$), the worked example, the remarks after Theorem B with the description for $\alpha=-1$, the remark on the Minimization Problem, the second derivation for $\alpha\le-2/p$, the direct argument for $\alpha=-1$ and the reduction for functions of $z^p$ in the next section, the example under "What remains open", and every statement about other papers.

A small program, `tests/check.py`, solves $(\ast)$ numerically for random $F$ and counts the zeros of $Q$. It also evaluates the integral under "What remains open". It is an illustration and not part of the proof.


## Prior work and credit


- **The case $p=1$ of Theorem A** is Theorem 1 of our study [2]. The step from $p=1$ to general $p$ was found and proved by the AI session that refereed [2]. The proof is an extension of the one there. Part (ii) of Theorem A, the equality in Theorem B (a), part (c) and the Lean proof were added here.
- **The case $\alpha\le-2/p$ also follows from older theorems.** For $p=1$ another check of our earlier work found a derivation from the theorem of Marx and Strohhäcker, which we know through [6, p. 14]. It extends to every $p$. Let $F\in\mathcal C_p$, $zh'/h=F$ with $h'(0)=1$, and $b=-1/\alpha\le p/2$. The function $W=(h/z)^{-p/2}$ satisfies $|W-1|<1$. Otherwise the lemma of Jack, Miller and Mocanu gives a first point $z_0$ where $v=1-W$ has modulus $1$ and $z_0v'(z_0)=mv(z_0)$ with $m\ge p$. Here $v(z_0)\ne1$, because $W$ has no zeros. At $z_0$ we have $\operatorname{Re}F=1+\frac{2m}p\operatorname{Re}\frac v{1-v}=1-\frac mp\le0$, a contradiction. For $0<s\le1$ the binomial series gives $|(1-v)^s-1|<1$ if $|v|<1$. So $H=(h/z)^{-b}=W^{2b/p}$ satisfies $|H-1|<1$, and $|H(z)-1|\le|z|^p$ by the Schwarz lemma. The function $R$ of Step 3 is $1-b\int_0^1t^{-b-1}(H(tz)-1)\,dt$. Hence $|R-1|\le\frac b{p-b}|z|^p<1$, so $R$ and $Q=R/H$ have no zeros. Therefore we do not present this half of Theorem A as a new idea.
- **Functions of $z^p$.** Coonce and Miller [5, Theorem 1] show for real $\alpha$ that $f(z)=[g(z^p)]^{1/p}$ is in $M_\alpha$ exactly when $g$ is in $M_{p\alpha}$. So for expressions $F$ that depend only on $z^p$, Theorem A follows from the case $p=1$. One line has to be added for $\alpha=-1/n$, where $f$ need not be a function of this symmetric form: by Lemma 1 the average of $Q$ over the rotations $z\mapsto e^{2\pi ik/p}z$ is again a solution of $(\ast)$ without zeros, and it does belong to such a function. The threshold $-2/p$ is explained by this. The theorem says that the same threshold is right for all $F\in\mathcal C_p$.
- **The functions $z(1-z^p)^{-2/p}$** and the exact range of $\alpha$ for which they are in $M_\alpha$ are in [1, p. 1368]. The same paper proves that $\frac{1+z^2}{1-z^2}$ is not in $J_\alpha(M_\alpha)$ for $-1<\alpha<0$ [1, p. 1367]. This is Theorem B (c) for $p=1$, and for $p=2$ it is the step from (ii) to (i) in Theorem A. For $p=2$ Theorem B (a) also follows at once from that paper. It proves the sharp estimate $|a_3|\le1$ for $f\in M_\alpha$ with $a_2=0$ and $-1\le\alpha\le0$ [1, Proposition 1], and it notes that $(1+2\alpha)a_3=c$ if $J_\alpha[f]=\frac{1+\varphi}{1-\varphi}$ with $\varphi=cz^2+\cdots$. Since $F_2=2c$, this gives $|F_2|\le2|1+2\alpha|$.
- **The maximum in Theorem B (a)** is contained in our study [9] for functions $f\in M_\alpha^p$, for every $p$. For $-2/p\le\alpha\le0$ it shows that $a_{p+1}$ takes exactly the values with $|a_{p+1}|\le2/p$, and comparing coefficients gives $F_p=p(1+p\alpha)a_{p+1}$. This also gives the step from (iii) to (i) in Theorem A.
- **Lemma 1** is from [3], and **Lemma 2** is a case of [4, Lemmas 2.1 and 2.4]. With the older lemma of Jack, Miller and Mocanu, which [4] quotes from a book of Miller and Mocanu that we have not opened, the case $\alpha<-2/p$ of Theorem A follows as in Step 5.
- **The value $\alpha=-1$.** An expert can see $J_{-1}(M_{-1})=\mathcal C_2$ directly. For $h=1/f$ we have $J_{-1}[f]=-(1+zh''/h')$. If $F\in\mathcal C_2$, integration of $-(1+zh''/h')=F$ gives $h=1/z+k+\cdots$ with a free constant $k$. By a classical fact such an $h$ maps $\mathbf D$ onto the complement of a convex set, and $k$ can be chosen so that $h$ has no zeros. Then $f=1/h$ is the function we want.
- **The method for $\alpha>0$.** Sharma and Ravichandran [7, Lemma 2.11] study the equation $zq'+Fq=1$ for functions $q=1+\beta z^p+\cdots$ with $0<\beta\le2$. This is $(\ast)$ with $\alpha=1$. They apply the lemma of [4] at the first point where $\operatorname{Re}q=0$, and prove $\operatorname{Re}q>0$ under a condition on $F$ that is weaker than $\operatorname{Re}F>0$. Their result extends the "open door lemma" of Miller and Mocanu, which we have not read in the original. Steps 4 and 5 follow the same plan for negative $\alpha$. We do not claim anything new for $\alpha\ge0$.
- **The number $\varrho$.** A theorem of Alavi, Shams and Aghalary [8, Section 2] contains the condition of Theorem B (b) in another form. For $c>0$ and $0\le\beta\le2c$ let $v=c+\beta z^p+\cdots$ have no zeros, and suppose that $M=p+\frac{2c-\beta}{2c+\beta}>2c$. If $v-zv'/v$ takes no value $iy$ with $|y|>\sqrt{M(M-2c)}$, then $\operatorname{Re}v>0$. For $\alpha$ as in Theorem B (b), $c=1/|\alpha|$ and $v=c\,zf'/f$ we have $v-zv'/v=c\,J_\alpha[f]$. After a rotation that makes $\beta\ge0$, the condition $M>2c$ means exactly $|F_p|<\varrho$. Their theorem starts from a given $f$. It does not say that a given $F$ belongs to some $f$, which is what Theorem B (b) states.

An expert would find the proof routine once the question is asked. Apart from the step from (ii) to (i) for $p=2$, which is in [1], we found no earlier statement of Theorem A for $p\ge2$ and $\alpha<0$, or of Theorem B (b). But the first is close to classical theorems, and the second is a direct application of [4] in the way of [7]. We present this as a verified note and do not claim a discovery.


## What remains open


- **The full description of $J_\alpha(M_\alpha)$** for $-2<\alpha<0$, $\alpha\ne-1$. Theorem B treats only the first coefficient that can be different from $0$.
- **The best constant in Theorem B (b).** For $p=1$ and $\alpha=-\frac32$ we have $\varrho=\frac12$. By a numerical computation the best constant there is at most about $0.541$. Take $F=\frac{1-z^2}{1+2cz+z^2}$ with $0<c<1$, so that $F'(0)=-2c$. With $b=\frac23$ the function $R$ of Step 3 tends to $1-b\int_0^1t^{-b-1}\left((1+2ct+t^2)^b-1\right)dt$ for $z\to1$ along the real axis. Numerical integration gives a negative value for $2c\ge0.541$. Then $R$ and $Q=e^BR$ have a zero in $(0,1)$. Since $b$ is not an integer, $Q$ is the only solution of $(\ast)$, so $F$ does not occur. We do not know whether $\frac12$ is the best constant.
- **Complex $\alpha$.** Lemmas 1 and 2 use that $\alpha$ is real.

The literature search was automated and could not open every relevant paper. In particular, we have not read two papers from 1978 and 1979 by V. A. Zmorovich with coauthors on $\alpha$-convex functions for negative $\alpha$. They could contain part of these results. No person has reviewed this proof.


## References


[1] A. V. Kazantsev, [On some "collateral" effects in the alpha-convex theory](https://doi.org/10.1134/S199508021809041X), Lobachevskii Journal of Mathematics 39 (2018), no. 9, 1367–1369. [Text on the author's university page](https://kpfu.ru//staff_files/F1420029638/Kazancev_LJM_2018_Collateral.pdf).

[2] OAMD, [When are the bounds for alpha-convex functions of negative order sharp?](https://oamd-org.github.io/research/OAMD-2026-0029/), study OAMD-2026-0029 (2026), AI-generated and not peer reviewed.

[3] S. S. Miller, P. T. Mocanu and M. O. Reade, [All α-convex functions are univalent and starlike](https://doi.org/10.1090/S0002-9939-1973-0313490-3), Proceedings of the American Mathematical Society 37 (1973), 553–554.

[4] R. M. Ali, S. Nagpal and V. Ravichandran, [Second-order differential subordination for analytic functions with fixed initial coefficient](https://arxiv.org/abs/1208.0150), Bulletin of the Malaysian Mathematical Sciences Society (2) 34 (2011), no. 3, 611–629. Lemma numbers refer to the preprint arXiv:1208.0150.

[5] H. B. Coonce and S. S. Miller, [Distortion properties of p-fold symmetric alpha-starlike functions](https://doi.org/10.1090/S0002-9939-1974-0344440-2), Proceedings of the American Mathematical Society 44 (1974), 336–340.

[6] M. Elin, F. Jacobzon and N. Tuneski, [The Fekete–Szegö problem and filtration of generators](https://arxiv.org/abs/2111.04176v1), arXiv:2111.04176v1 (2021).

[7] K. Sharma and V. Ravichandran, [Applications of theory of differential subordination of functions with fixed initial coefficient](https://doi.org/10.7153/jca-08-10), Journal of Classical Analysis 8 (2016), no. 2, 113–121.

[8] R. Alavi, S. Shams and R. Aghalary, [Generalization of Jack's lemma for functions with fixed initial coefficient and its applications](https://doi.org/10.24193/subbmath.2024.2.05), Studia Universitatis Babeș-Bolyai Mathematica 69 (2024), no. 2, 317–334.

[9] OAMD, [The first free coefficient of alpha-convex functions for nonpositive alpha](https://oamd-org.github.io/research/OAMD-2026-0027/), study OAMD-2026-0027 (2026), AI-generated and not peer reviewed.
