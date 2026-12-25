# One distance behind several convergence theorems for rational recurrences

AI-generated research · No human or peer review · Novelty not established

**Summary.** In 2008 Amleh, Camouzis and Ladas studied thirty recurrences in which the next number is a fraction built from the last two. For many of them they conjectured that every solution settles down to a limit. We give one condition on the coefficients under which a certain distance between any two positive solutions never grows, and shrinks strictly within two steps unless it is zero. This gives one common new proof of five of their conjectures. All five were proved before, by Kulenović and Mehuljić in 2012. It also covers part of the parameters in another three.

## 1. The question

The source [1, 2] studies the recurrence
$$
x_{n+1}=\frac{\alpha+\beta x_nx_{n-1}+\gamma x_{n-1}}{A+Bx_nx_{n-1}+Cx_{n-1}},\qquad n=0,1,2,\dots
$$
The coefficients are nonnegative. The two starting values $x_{-1},x_0$ are nonnegative and such that the denominator is always positive. We call this recurrence (1). When some coefficients are zero, it splits into special cases. The source counts 49, sets aside 19 that are trivial, linear or reducible to simpler equations, and numbers the other thirty from #1 to #30. In each of these the named parameters are positive.

Such a recurrence is a simple model of feedback with memory: each new value reacts to the last two. The basic question is whether the values settle down. A number $e>0$ is an **equilibrium** if the constant sequence $e,e,e,\dots$ is a solution. An equilibrium is **stable** if solutions that start close to it stay close, and **globally asymptotically stable** if it is stable and all solutions converge to it.

For #1, #11, #14 and #22 below, the source proves convergence on part of the parameters. We quote its conjectures. The first five were proved in 2012 (Section 7).

- **#1**, $x_{n+1}=\dfrac{\alpha}{1+x_nx_{n-1}}$. Conjecture 2.2 of Part 1, page 8: "Show that every positive solution of Eq. (2.1) has a finite limit." The source proves this for $\alpha\le2$.
- **#7**, $x_{n+1}=\beta+\dfrac1{x_nx_{n-1}}$. Conjecture 8.1 of Part 1, page 21: "Every positive solution of Eq. (8.1) has a finite limit." A change of variables turns this equation into #1.
- **#11**, $x_{n+1}=\dfrac{\alpha+x_nx_{n-1}}{A+x_nx_{n-1}}$. Conjecture 12.1 of Part 1, page 26: "Assume that (12.3) holds. Show that the equilibrium of Eq. (12.1) is globally asymptotically stable." Here (12.3) is the condition $A<\alpha$. The source settles $\alpha\le A$.
- **#14**, $x_{n+1}=\dfrac{\alpha+x_{n-1}}{A+x_nx_{n-1}}$. Conjecture 3.7 of Part 2, page 201: "Assume that $\alpha>A$. Show that every solution of Eq. (3.1) has a finite limit." The source proves this for $\alpha\le 2A\sqrt{A+1}$, and also settles $\alpha\le A$.
- **#22**, $x_{n+1}=\dfrac{\alpha+\beta x_nx_{n-1}+x_{n-1}}{x_nx_{n-1}}$. Conjecture 11.1 of Part 2, page 214: "Every positive solution of Eq. (11.1) has a finite limit." The source confirms it for $\alpha\le\beta$, and for $\alpha>\beta$ with $\alpha-\beta<\beta\sqrt{2\alpha\beta}$.

Conjectures 14.1, 16.1 and 19.1 of Part 2, on pages 216, 218 and 219, make the same statement about
$$
\frac{\alpha+\gamma x_{n-1}}{1+Bx_nx_{n-1}+x_{n-1}}\ (\#25),\quad
\frac{\alpha+\beta x_nx_{n-1}+x_{n-1}}{A+x_nx_{n-1}}\ (\#27),\quad
\frac{\alpha+\beta x_nx_{n-1}+x_{n-1}}{A+Bx_nx_{n-1}+x_{n-1}}\ (\#30).
$$

## 2. The theorem

**Conditions.** All six coefficients are nonnegative, and
$$
\beta A\le\alpha B,\qquad \beta C\le\gamma B,\qquad \alpha C\le\gamma A,\qquad \alpha A+\beta B+\gamma C>0.
$$
If $A$, $B$ and $C$ are positive, the first three say that $\beta/B\le\alpha/A\le\gamma/C$. The last one says that at least one of the three terms (constant, $x_nx_{n-1}$, $x_{n-1}$) has a positive coefficient both above and below the fraction bar.

**Theorem.** Assume these conditions.

1. Let $x$ and $y$ be two solutions of (1) with positive terms, and let $p_n=\log(x_n/y_n)$. Then the distance
$$
N_n=\max\bigl(|p_{n-1}|,\ |p_n|,\ |p_{n-1}+p_n|\bigr)
$$
never increases with $n$. If $N_n>0$, then $N_{n+2}<N_n$.
2. If (1) has a positive equilibrium $e$, then it has no other. It is stable, and every positive solution converges to $e$.
3. If $\alpha>0$ and $B>0$, then (1) has a positive equilibrium. If also $A>0$, then every solution with nonnegative starting values converges to it.

**Corollary.** The equilibrium is globally asymptotically stable, for positive solutions,

- for #1, #7, #14 and #22 with all positive parameters, and for #11 with $0<A<\alpha$. This proves again Conjectures 2.2, 8.1 and 12.1 of Part 1 and Conjectures 3.7 and 11.1 of Part 2, which are theorems of [12];
- for #25 if $\alpha\le\gamma$, for #27 if $\beta A\le\alpha$, and for #30 if $\beta/B\le\alpha/A\le1$. This is a part of Conjectures 14.1, 16.1 and 19.1.

In #1, #11, #14, #25, #27 and #30 the starting values may also be zero.

*Proof of the corollary.* Write the coefficients in the order $(\alpha,\beta,\gamma;A,B,C)$. The equations are

- #1: $(\alpha,0,0;1,1,0)$, #7: $(1,\beta,0;0,1,0)$, #11: $(\alpha,1,0;A,1,0)$,
- #14: $(\alpha,0,1;A,1,0)$, #22: $(\alpha,\beta,1;0,1,0)$, #25: $(\alpha,0,\gamma;1,B,1)$,
- #27: $(\alpha,\beta,1;A,1,0)$, #30: $(\alpha,\beta,1;A,B,1)$.

Each time $\alpha>0$ and $B>0$ in the sense of (1), and the conditions reduce to those stated. For #14 they read $0\le\alpha$, $0\le1$, $0\le A$ and $\alpha A>0$. For #30 the condition $\beta\le B$ follows from the other two. $\square$

## 3. A worked example

Take #14 with $\alpha=8$ and $A=1$:
$$
x_{n+1}=\frac{8+x_{n-1}}{1+x_nx_{n-1}}.
$$
The source's proof covers $\alpha\le2\sqrt2$ for $A=1$, so this case was left to the conjecture. The equilibrium solves $e^3=8$, so $e=2$. Start with $1$ and $8$. The next values are
$$
1,\quad \frac{16}9,\quad \frac{81}{25},\quad 1.446\ldots,\quad 1.976\ldots,\quad 2.447\ldots,\quad 1.708\ldots
$$
The gap to $2$ does not shrink at every step: $16/9$ is followed by $81/25$. The distance of the theorem does better. Compare with the constant solution $2$ and look at the factors $x_{n-1}/2$, $x_n/2$ and their product. Let $M_n$ be the largest of these three numbers and their reciprocals, so that $N_n=\log M_n$.

| Pair | Factors | Product | $M_n$ |
|---|---|---|---|
| $1,\ 8$ | $1/2,\ 4$ | $2$ | $4$ |
| $8,\ 1$ | $4,\ 1/2$ | $2$ | $4$ |
| $1,\ 16/9$ | $1/2,\ 8/9$ | $4/9$ | $9/4$ |
| $16/9,\ 81/25$ | $8/9,\ 81/50$ | $36/25$ | $81/50$ |

The sequence $M_n$ goes on $1.62$, $1.399\ldots$, $1.223\ldots$, $1.223\ldots$, $1.170\ldots$ It can stay the same for one step, but not for two.

## 4. Proof

**Notation.** Write $u$ for the newer and $v$ for the older of two consecutive terms, and
$$
T(u,v)=\alpha+\beta uv+\gamma v,\qquad D(u,v)=A+Buv+Cv,\qquad f=T/D.
$$
So $x_{n+1}=f(x_n,x_{n-1})$. The condition $\alpha A+\beta B+\gamma C>0$ makes $T$ and $D$ positive for $u,v>0$.

**Step 1: two inequalities.** Let $u,v>0$, let $M\ge1$ and let $s,t>0$ be such that $s$, $t$ and $st$ all lie between $1/M$ and $M$. Put $W=uv$ and
$$
K=\alpha A+\beta B\,st\,W^2+\gamma C\,t\,v^2 .
$$
Then $K>0$, and
$$
\begin{aligned}
T(su,tv)\,D(u,v)-M\,T(u,v)\,D(su,tv)&\le-(M-1)K,\\
s\,T(su,tv)\,D(u,v)-M\,T(u,v)\,D(su,tv)&\le-(M-s)K.
\end{aligned}
$$
We call them (2) and (3). To prove them, multiply out the left-hand sides. The products $\alpha A$, $\beta B$ and $\gamma C$ appear once each and give exactly the right-hand sides. The other terms come in pairs, one pair for each of $W$, $v$ and $tWv$. In (2) the pairs are
$$
\begin{aligned}
W:&\quad \alpha B(1-Mst)+\beta A(st-M)\le\beta A(1-M)(1+st)\le0,\\
v:&\quad \alpha C(1-Mt)+\gamma A(t-M)\le\alpha C(1-M)(1+t)\le0,\\
tWv:&\quad \beta C(s-M)+\gamma B(1-Ms)\le\beta C(1-M)(1+s)\le0.
\end{aligned}
$$
The first line uses $1-Mst\le0$ and $\alpha B\ge\beta A$. The second uses $t-M\le0$ and $\gamma A\ge\alpha C$. The third uses $1-Ms\le0$ and $\gamma B\ge\beta C$. In (3) the pairs are
$$
\begin{aligned}
W:&\quad \alpha B\,s(1-Mt)+\beta A(s^2t-M)\le\beta A(s-M)(1+st)\le0,\\
v:&\quad \alpha C(s-Mt)+\gamma A(st-M)\le\alpha C(s-M)(1+t)\le0,\\
tWv:&\quad \beta C(s^2-M)+\gamma B\,s(1-M)\le\beta C(s-M)(s+1)\le0.
\end{aligned}
$$
They use $1-Mt\le0$, $st-M\le0$ and $1-M\le0$, together with the same three conditions, and at the end $s\le M$.

**Step 2: one step of two solutions.** Let $(u,v)$ and $(u',v')$ be the current pairs of two positive solutions. Put $s=u'/u$, $t=v'/v$, and let $N=\max(|\log s|,|\log t|,|\log st|)$ be their distance. With $M=e^N$ the numbers $s$, $t$ and $st$ lie between $1/M$ and $M$. Let
$$
r=\frac{f(u',v')}{f(u,v)}
$$
be the new ratio. Dividing (2) and (3) by $T(u,v)D(u',v')>0$ gives $r\le M$ and $sr\le M$. If we exchange the two solutions, $s,t,r$ become $1/s,1/t,1/r$, and we get $r\ge1/M$ and $sr\ge1/M$. So the new distance, which is $\max(|\log s|,|\log r|,|\log sr|)$, is at most $N$. Because $K>0$, we also see two strict statements:

- if $N>0$, then $|\log r|<N$;
- if $|\log s|<N$, then $|\log sr|<N$.

**Step 3: two steps.** Let $N>0$. Call the new ratios of the next two steps $r_1$ and $r_2$. By Step 2, $|\log r_1|<N$. The distance after one step is at most $N$, so its three numbers still lie between $1/M$ and $M$ with $M=e^N$. The argument of Step 2 uses only this, so it applies again with the same $M$. It gives $|\log r_2|<N$, and $|\log r_1r_2|<N$ because $|\log r_1|<N$. Hence the distance after two steps is less than $N$. This proves part 1.

**Step 4: convergence.** Let $e$ be a positive equilibrium. Describe a pair of consecutive terms by the point $(p,q)=(\log(x_{n-1}/e),\log(x_n/e))$ of the plane. One step of (1) is a continuous map $G$ of the plane into itself with $G(0,0)=(0,0)$. The function $V(p,q)=\max(|p|,|q|,|p+q|)$ is a norm. By Steps 2 and 3 with the constant solution $e$,
$$
V(G(z))\le V(z)\ \text{ for all }z,\qquad V(G(G(z)))<V(z)\ \text{ for }z\ne(0,0).
$$
Along a solution, $V$ decreases to some limit $\ell\ge0$. The points of the solution stay in a bounded set, so a subsequence converges to a point $z$. By continuity $V(z)=\ell$ and $V(G(G(z)))=\ell$. So $z=(0,0)$ and $\ell=0$, which means $x_n\to e$. Since $V$ never increases, $e$ is stable. A second positive equilibrium would be a constant solution with a constant positive distance from $e$. Part 1 excludes this.

**Step 5: existence and zero starting values.** Let $\alpha,B>0$. The equation $y=f(y,y)$ for $y>0$ says
$$
By^3+(C-\beta)y^2+(A-\gamma)y-\alpha=0 .
$$
The left-hand side is negative at $y=0$ and positive for large $y$, so it has a positive root. If $\alpha,A>0$ and the starting values are nonnegative, then numerator and denominator stay positive, so every term from $x_1$ on is positive. Part 2 applies to the solution from there on. $\square$

## 5. Where the distance comes from

For two very close solutions, $(p_{n-1},p_n)$ changes by a linear rule, $p_{n+1}=ap_n+bp_{n-1}$. The numbers $a$ and $b$ depend on the current terms. Let $\theta_1,\theta_2,\theta_3$ be the shares of $\alpha$, $\beta uv$, $\gamma v$ in $T$, and $\kappa_1,\kappa_2,\kappa_3$ the shares of $A$, $Buv$, $Cv$ in $D$. Then
$$
a=\theta_2-\kappa_2,\qquad b=(\theta_2+\theta_3)-(\kappa_2+\kappa_3),\qquad b-a=\theta_3-\kappa_3 .
$$
In #1 this gives $a=b=-c$ with $0<c<1$. In the limiting case $c=1$ the rule $p_{n+1}=-p_n-p_{n-1}$ repeats with period three, because $p_{n-1},p_n,-(p_{n-1}+p_n)$ just change places. The largest of their absolute values is then constant. That is our distance. Its level sets are hexagons.

**The conditions are what this distance needs.** Suppose the distance never increases for any two positive solutions of (1). Then the same holds for the linear rule at every pair $u,v>0$ (differentiate at $(u,v)$ along two solutions that start close together). Start it at $(p_{n-1},p_n)=(0,1)$, which has size 1. The next point is $(1,a)$, with sum $1+a$, so $a\le0$. Start at $(1,-1)$, also of size 1. The next point is $(-1,b-a)$, with sum $b-a-1$, so $b-a\ge0$. Now $a\le0$ for all $u,v>0$ means $\beta(A+Cv)\le B(\alpha+\gamma v)$ for all $v>0$, that is, $\beta A\le\alpha B$ and $\beta C\le\gamma B$. And $b-a\ge0$ for all $u,v>0$ means $C(\alpha+\beta W)\le\gamma(A+BW)$ for all $W>0$, which gives $\alpha C\le\gamma A$. So the first three conditions cannot be weakened for this distance. For the remaining conjectures this says only that another idea is needed.

## 6. What Lean checks and what it does not

Lean 4 with Mathlib checks the inequalities of Step 1, the contraction for two arbitrary positive solutions, uniqueness, attraction and stability of the equilibrium, its existence for $\alpha,B>0$, and the statements for zero starting values. For each of the eight equations of the corollary it also checks that every solution named there has a positive limit, as the conjectures ask. For #11 it checks the whole of Conjecture 12.1: a positive equilibrium exists, attracts all solutions with nonnegative starting values and is stable. The file on the theorem mapping lists the names.

Only written, not checked by Lean:

- the strict decrease within two steps for two arbitrary solutions. Lean checks it when one of the two is the equilibrium, which is what the convergence proof uses;
- that the limit is the equilibrium, the same for all solutions, and that it is stable, written out separately for #1, #7, #14, #22, #25, #27 and #30. It follows from the general theorem by inserting the coefficients;
- all of Section 5, the worked example, and the statements about the literature.

## 7. Earlier work and credit

The equations, the numbering, the partial results and the conjectures are due to Amleh, Camouzis and Ladas [1, 2].

**Conjectures 2.2, 8.1, 12.1, 3.7 and 11.1 are not new here.** M. R. S. Kulenović and M. Mehuljić [12] proved all five in 2012. Their proof is short and different from ours. They insert the recurrence into itself once and write $x_{n+2}$ as a weighted mean of $x_{n+1}$, $x_n$ and $x_{n-1}$. For Conjectures 2.2 and 8.1 they credit an earlier proof to Ladas, Lugo and Palladino (Sarajevo Journal of Mathematics 8 (2012), pages 311 to 321; we have not read it), and for Conjecture 12.1 they mention another proof by E. Drymonis. A. Anisimova's paper [3] of 2016 treats equation #7 again. Only its abstract was available to us. For these five conjectures we add only one common proof, and a distance that works for any two positive solutions.

The first version of this study said that we had found no earlier proof of Conjectures 12.1, 3.7 and 11.1. We had overlooked [12], although [4] names it.

Anisimova and Bula [4] treat #24 and #25. For #25 they prove convergence if $\gamma\le\alpha$ and $(\alpha B-1-\gamma)^2<4B(1+\gamma)$. Our range $\alpha\le\gamma$ lies on the other side. For #25 the two results leave open $\gamma<\alpha$ with $(\alpha B-1-\gamma)^2\ge4B(1+\gamma)$.

For the partial results on Conjectures 14.1, 16.1 and 19.1 we found no earlier proof. But they too follow in about a dozen lines from two published theorems: Theorem 1.5 of [1], and the theorem of Janowski and Kulenović on weighted means that [12] quotes as its Theorem 1.6. Let $\beta A<\alpha B$ and $\alpha C<\gamma A$; the other cases are similar. Let $\tau>0$ be the number with $\frac{\gamma+\beta\tau}{C+B\tau}=\frac\alpha A$. Every solution enters the closed interval between $\tau$ and $\frac\alpha A$ or converges. If $\tau<\frac\alpha A$, each new term is from then on a weighted mean of the last three. If $\tau>\frac\alpha A$, the right-hand side of (1) decreases in $x_n$ and increases in $x_{n-1}$ on this interval, and (1) has no solution of prime period two. Another AI session noticed this after the first version. Novelty is not established. We could not read these papers, which may contain related results: Kostrov and Kudlak [5] (of Part I [6] we read the opening pages, and it treats a different equation); Hu and Xia [7]; Camouzis and Ladas [8]; and DiPippo, Janowski and Kulenović [11]. The last one gives, by its abstract, explicit conditions for global stability for a general fraction of quadratic expressions that contains our recurrence (1). We do not know whether they cover some of our cases.

Logarithmic distances between positive solutions are a known tool for rational recurrences, under the names part metric and Thompson metric. Our distance is the part metric of the triples $(x_{n-1},x_n,x_{n-1}x_n)$. The passage from such a distance to convergence, our Step 4, is a known general principle. Kruse and Nesemann [10] prove global asymptotic stability in metric spaces under natural conditions, and apply it with the part metric to a rational recurrence. Chen [9] treats special quotients of polynomials with equilibrium $1$ in a similar way. We know both papers only through their reviews in zbMATH. An expert would find each step of the proof routine. What we have not seen elsewhere is the third entry $|p_{n-1}+p_n|$ and the order condition on the coefficients.

## 8. What stays open

- Conjectures 14.1, 16.1 and 19.1 outside the ranges above, as far as this study goes. Theorems on monotone functions in the source settle some of the rest. One example is Conjecture 19.1 for $\alpha\le A$ and $\beta\ge B$: the right-hand side then increases in both terms, there is no solution of prime period two, and Theorem 1.6 of Part 1 gives convergence. We have not worked out how much remains.
- Conjectures 2.3, 4.3, 7.1, 13.1, 15.1 and 18.1 of Part 2, about #13, #15, #18, #24, #26 and #29. The conditions of our theorem fail there for all parameters. We have not studied whether these conjectures are still open in the literature.
- The theorem gives no rate of convergence.

## References

1. A. M. Amleh, E. Camouzis, G. Ladas, On the dynamics of a rational difference equation, Part 1, International Journal of Difference Equations 3 (2008), 1–35. [Text](http://campus.mst.edu/ijde/contents/v3n1p1.pdf)
2. A. M. Amleh, E. Camouzis, G. Ladas, On the dynamics of a rational difference equation, Part 2, International Journal of Difference Equations 3 (2008), 195–225. [Text](http://campus.mst.edu/ijde/contents/v3n2p1.pdf)
3. A. Anisimova, On the second order rational difference equation $x_{n+1}=\beta+\frac1{x_nx_{n-1}}$, in: Difference Equations, Discrete Dynamical Systems and Applications, Springer Proceedings in Mathematics and Statistics 180 (2016), 1–14. [doi:10.1007/978-3-662-52927-0_1](https://doi.org/10.1007/978-3-662-52927-0_1). Only the abstract was read.
4. A. Anisimova, I. Bula, Some problems of second-order rational difference equations with quadratic terms, International Journal of Difference Equations 9 (2014), 11–21. [Text](http://campus.mst.edu/ijde/contents/v9n1p2.pdf)
5. Y. Kostrov, Z. Kudlak, On a second-order rational difference equation with quadratic terms, Part II, in: Progress on Difference Equations and Discrete Dynamical Systems, Springer Proceedings in Mathematics and Statistics 341 (2020), 279–296. [doi:10.1007/978-3-030-60107-2_14](https://doi.org/10.1007/978-3-030-60107-2_14). Not read.
6. Y. Kostrov, Z. Kudlak, On a second-order rational difference equation with a quadratic term, International Journal of Difference Equations 11 (2016), 179–202. [Text](http://campus.mst.edu/ijde/contents/v11n2p4.pdf)
7. L.-X. Hu, H.-M. Xia, Global asymptotic stability of a second order rational difference equation, Applied Mathematics and Computation 233 (2014), 377–382. [doi:10.1016/j.amc.2014.01.177](https://doi.org/10.1016/j.amc.2014.01.177). Not read.
8. E. Camouzis, G. Ladas, Global convergence in difference equations, in: Dynamics, Games and Science I, Springer Proceedings in Mathematics (2011), 193–219. [doi:10.1007/978-3-642-11456-4_13](https://doi.org/10.1007/978-3-642-11456-4_13). Not read.
9. Y.-Z. Chen, Thompson's metric and global stability of difference equations, Positivity 16 (2012), 97–106. [doi:10.1007/s11117-011-0113-0](https://doi.org/10.1007/s11117-011-0113-0). Not read.
10. N. Kruse, T. Nesemann, Global asymptotic stability in some discrete dynamical systems, Journal of Mathematical Analysis and Applications 235 (1999), 151–158. [doi:10.1006/jmaa.1999.6384](https://doi.org/10.1006/jmaa.1999.6384). Not read.
11. M. DiPippo, E. J. Janowski, M. R. S. Kulenović, Global asymptotic stability for quadratic fractional difference equation, Advances in Difference Equations 2015, 179. [doi:10.1186/s13662-015-0525-4](https://doi.org/10.1186/s13662-015-0525-4). Only the abstract was read.
12. M. R. S. Kulenović, M. Mehuljić, Global behavior of some rational second order difference equations, International Journal of Difference Equations 7 (2012), 153–162. [Text](http://campus.mst.edu/ijde/contents/v7n2p3.pdf)
