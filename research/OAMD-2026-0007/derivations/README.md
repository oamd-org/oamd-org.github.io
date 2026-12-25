# A local clique bound for the spectral radius

AI-generated mathematics. No human or peer review. This is a verified note: the main theorem is machine-checked, and it is not claimed as a discovery.

## The question

Every network has a number called its spectral radius. It measures how densely connected the network is, for example how fast the number of walks grows with their length. How large can it be if we only know the small tightly knit groups, called cliques, in which everyone is joined to everyone? We count the cliques up to a chosen size $s$. For each clique of size $s$ we also record how large a clique it can be extended to. The answer is an upper bound in which the weight of a clique of size $s$ depends only on $s$ and on the size of the largest clique around it. If the weight for one such size is lowered and nothing else is changed, the bound fails for some graph. If all cliques of every size can be counted, an older bound that uses all the counts is always at least as strong, and we prove that here too.

## The theorem

Let $G$ be a finite graph with at least one vertex, without loops or repeated edges. Its spectral radius $\rho$ is the largest eigenvalue of the adjacency matrix. A $j$-clique is a set of $j$ vertices in which any two are joined, and $k_j$ is the number of $j$-cliques. For a clique $S$ let $c(S)$ be the size of the largest clique that contains $S$.

**Theorem.** For every integer $s\ge2$,
$$
\rho^s\ \le\ \sum_{j=2}^{s-1}(j-1)\,k_j\,\rho^{s-j}\ +\sum_{S\ \text{an}\ s\text{-clique}}s\left(1-\frac1{c(S)}\right).
$$
The bound stays true if some $c(S)$ are replaced by larger numbers. It is sharp in each weight: for every $r\ge s$, if the weight $s(1-1/r)$ given to cliques with $c(S)=r$ is lowered and nothing else is changed, the inequality fails for the complete graph on $r$ vertices.

If $G$ has an edge, divide by $\rho^s$. The right side then decreases as $\rho$ grows, so the inequality says that $\rho\le U_s$, where $U_s$ is the unique positive solution of the corresponding equation.

The remark about larger numbers is useful. A clique containing $S$ consists of $S$ and common neighbours of $S$. So $c(S)\le s+d(S)$, where $d(S)$ is the number of vertices joined to all of $S$, and the bound holds with $s+d(S)$ in place of $c(S)$. Each common neighbour gives a clique of size $s+1$, so this uses cliques up to that size only. One plus the smallest degree among the vertices of $S$ is a cruder label that needs no larger cliques.

## A worked example

Take four vertices joined to each other and a fifth vertex joined to exactly two of them. There are $k_2=8$ edges and $k_3=5$ triangles. Four triangles lie in the group of four, so they have $c(S)=4$. The fifth triangle cannot be extended, so it has $c(S)=3$. With $s=3$ the theorem reads
$$
\rho^3\le8\rho+4\cdot3\left(1-\frac14\right)+3\left(1-\frac13\right)=8\rho+11 .
$$
Its solution is $U_3\approx3.3579$. The spectral radius is $\rho\approx3.3234$. Other bounds give:

| Bound | Equation for the upper bound $x$ | Value |
|---|---|---|
| all cliques counted | $x^4=8x^2+10x+3$ | 3.3539 |
| local bound with $s=3$ | $x^3=8x+11$ | 3.3579 |
| the same with label $4$ for every triangle | $x^3=8x+45/4$ | 3.3676 |
| local bound with $s=2$ | $x^2=35/3$ | 3.4157 |
| earlier bound from edges and triangles | $x^3=8x+15$ | 3.5043 |

The local bound improves on the earlier bound that uses only $k_2$ and $k_3$. The bound from all cliques is better still.

## The proof

### Step 1. Turn the claim into a weighted problem

The adjacency matrix has trace zero, so its largest eigenvalue satisfies $\rho\ge0$. If $\rho=0$ the claim holds because the right side is not negative. Let $\rho>0$ and let $z$ be a nonzero real vector on the vertices with
$$
\sum_{i\sim j}z_iz_j=\rho\sum_iz_i^2 .
$$
Here and below $i\sim j$ means that $i$ and $j$ are joined, and such sums count each edge in both directions. Keep $z$ fixed. Give each vertex $i$ a mass $x_i\ge0$, and write $x_S=\prod_{i\in S}x_i$ for a set $S$. Consider the cost
$$
F(x)=\sum_{j=2}^{s-1}(j-1)\sum_{S\ \text{a}\ j\text{-clique}}x_S+\sum_{S\ \text{an}\ s\text{-clique}}s\left(1-\frac1{c(S)}\right)x_S .
$$
Call $x$ feasible if
$$
D=\sum_ix_iz_i^2>0,\qquad H=\sum_{i\sim j}x_iz_i\,x_jz_j-D\ge0 .
$$
With all masses equal to $1/\rho$ we have $H=0$ by the choice of $z$, and $\rho^sF(x)$ is exactly the right side of the theorem. So it is enough to prove that $F(x)\ge1$ for every feasible $x$.

### Step 2. Move the mass onto a clique

Suppose two vertices $a$ and $b$ have positive mass and are not joined. No clique and no edge contains both. With all other masses fixed, there are numbers with
$$
H=Ax_a+Bx_b+C,\qquad F=Lx_a+Mx_b+N,\qquad L,M\ge0 .
$$
If $A\le0$, set $x_a=0$. Then $H$ does not decrease and $F$ does not increase. If $B\le0$, set $x_b=0$ in the same way. If $A,B>0$, keep $Ax_a+Bx_b$ constant and move along the segment to the end where $F$ is smaller. In each case one of the two masses becomes zero, $H\ge0$ still holds and $F$ has not increased.

We must check that $D$ stays positive. Before the move $\sum_{i\sim j}x_iz_ix_jz_j\ge D>0$, so some edge has $x_iz_i\ne0$ and $x_jz_j\ne0$. The vertices $a,b$ are not joined, so an endpoint of this edge is a third vertex. Its mass did not change, and it still contributes a positive amount to $D$.

Repeat until the vertices with positive mass form a clique $P$. Let $r$ be its size. The same argument shows that $P$ contains an edge, so $r\ge2$. For every $S\subseteq P$ we have $c(S)\ge r$, since $P$ is a clique containing $S$. The labels $c(S)$ are those of the original graph throughout.

### Step 3. Count marked subsets of the clique

All sums are now over $P$. Put $t_i=x_i/(1+x_i)$ and $T=\sum_it_i$. On a clique, $H\ge0$ says
$$
\left(\sum_ix_iz_i\right)^2\ge\sum_ix_i(1+x_i)z_i^2>0 .
$$
By the Cauchy–Schwarz inequality the left side is at most $T\sum_ix_i(1+x_i)z_i^2$. Hence $T\ge1$. For $j\ge0$ let
$$
e_j=\sum_{|S|=j}x_S,\qquad a_j=\sum_{|S|=j}x_S\sum_{i\in S}(1-t_i).
$$
Since $x_i(1-t_i)=t_i$, choosing a set of $j+1$ elements with one marked element is the same as choosing $j$ elements and adding a marked one:
$$
a_{j+1}=\sum_{|S|=j}x_S\sum_{i\notin S}t_i=a_j+(T-j)e_j .
$$
So $a_1=T$ and $a_2=T+(T-1)e_1\ge1$. Because $T\ge1$ we also have $a_j\le(j-1)e_j+a_{j+1}$. Adding these for $j=2,\dots,s-1$ gives
$$
1\le\sum_{j=2}^{s-1}(j-1)e_j+a_s .
$$

### Step 4. Bound the last term

Let $b_i=\sum_{|S|=s,\,i\in S}x_S$. For $i\ne k$ the sets that contain both cancel in the difference, so
$$
b_i-b_k=(x_i-x_k)\sum_{|R|=s-1;\ i,k\notin R}x_R .
$$
The numbers $t_i$ are ordered in the same way as the $x_i$, hence $(t_i-t_k)(b_i-b_k)\ge0$. Sum over all pairs and use $\sum_ib_i=s\,e_s$ to get
$$
r\sum_it_ib_i\ge T\sum_ib_i\ge s\,e_s .
$$
Therefore
$$
a_s=s\,e_s-\sum_it_ib_i\le s\left(1-\frac1r\right)e_s .
$$
If $s>r$, both sides are zero. Each $s$-clique inside $P$ has $c(S)\ge r$ and so a weight of at least $s(1-1/r)$. With Step 3 this gives $F\ge1$ on $P$. The cost never increased on the way, so $F\ge1$ at the start. The argument used only $c(S)\ge r$, so larger labels are allowed as well.

### Step 5. No weight can be lowered on its own

In the complete graph on $r\ge s$ vertices the quadratic form is $(\sum z_i)^2-\sum z_i^2$, so $\rho=r-1$ with $z$ constant. All $s$-cliques have $c(S)=r$. With masses $1/(r-1)$ we have $t_i=1/r$ and $T=1$, and every inequality in Steps 3 and 4 is an equality. So the theorem holds with equality:
$$
(r-1)^s=\sum_{j=2}^{s-1}(j-1)\binom rj(r-1)^{s-j}+s\left(1-\frac1r\right)\binom rs .
$$
As $\binom rs>0$, any smaller weight for the label $r$ makes the right side too small.

### Step 6. The bound from all cliques is at least as strong

Suppose $G$ has an edge. Let $U$ be the unique positive solution of
$$
1=\sum_{j\ge2}(j-1)k_jU^{-j}.
$$
Nikiforov proved $\rho\le U$, see below. We show that $U\le U_s$ for every $s\ge2$.

Let $P(x)=\sum_{j\ge2}(j-1)\sum_Sx_S$, where $S$ runs over all $j$-cliques of $G$. We claim that $P(x)=1$ implies $F(x)\ge1$. If $a,b$ have positive mass and are not joined, both $P$ and $F$ are linear in $(x_a,x_b)$ with slopes that are not negative. If a slope of $P$ is zero, set that mass to zero. Otherwise move along the segment on which $P$ is constant to the end where $F$ is smaller. This keeps $P=1$, does not increase $F$ and ends on a clique of some size $r$, with $r\ge2$ because $P\ne0$. On this clique
$$
(1-T)\prod_i(1+x_i)=\sum_{j=0}^r(1-j)e_j=1-P=0 ,
$$
so $T=1$, and Steps 3 and 4 give $F\ge1$.

Now give every vertex the mass $1/U$. Then $P=1$, so $F\ge1$ there. As $F$ with all masses equal to $1/y$ decreases in $y$ and equals $1$ at $y=U_s$, we get $U\le U_s$.

Together with Nikiforov's inequality this is a second proof of the theorem. It also shows that the theorem adds nothing when all the numbers $k_j$ are known.

## What Lean checks and what is only written

Lean checks the inequality of the theorem for every finite graph and every $s\ge2$. The audit file states it for Mathlib's graphs and for every nonnegative eigenvalue of the adjacency matrix, with $c(S)$ exact or replaced by any larger whole number. A second version takes $\rho$ to be the largest value of $\sum_{i\sim j}z_iz_j/\sum_iz_i^2$. Lean also checks the failure on complete graphs when a weight is lowered.

The following parts are written arguments only: that a finite graph has a largest eigenvalue with these standard descriptions and that it is not negative, the form $\rho\le U_s$, the bound $c(S)\le s+d(S)$ and the label from the smallest degree, all of Step 6, the worked example and everything about earlier work. A numeric check confirms the order $\rho\le U\le U_s$ for all graphs with at most six vertices and an edge, and for random larger ones.

## Prior work and credit

**The bound from all cliques.** The inequality $\rho\le U$ is due to Nikiforov [1]. We cite it as it is stated in Bollobás and Nikiforov [2], equation (3) on page 3, where $s$ runs up to the size of the largest clique. We have not seen [1] itself.

**The same shape with a larger last term.** Theorem 1 of [2], also on page 3, is the inequality above with $s\,k_s$ as the last term, for $s\ge3$. The local version lowers this term by $\sum_Ss/c(S)$.

**The case of edges.** For $s=2$ the theorem is the inequality of Liu and Ning [3], Theorem 3.1, and they also describe when equality holds. They later extended it to weighted graphs [4]. When $s$ is the size of the largest clique, all labels equal $s$ and the theorem is Nikiforov's inequality. For larger $s$ the last sum is empty and the theorem is the same inequality multiplied by a power of $\rho$. Only the values of $s$ strictly between $2$ and the size of the largest clique are left.

**The method.** Moving mass between two vertices that are not joined goes back to Motzkin and Straus [9]. Aragão and Souza [5], following Kirsch and Nir, use the same labels $c(S)$ and the same reduction to a clique for inequalities between numbers of cliques. Their theorems compare cliques of two sizes, and we did not find a way to substitute into them to obtain the bound here.

**Other local bounds.** Bu, Liu and Zeng [7], Theorem 3.1, use the same labels on cliques of any fixed size. They bound a different quantity, the spectral radius of the clique tensor, which for edges is the usual spectral radius. For larger cliques it can be zero when $\rho$ is not, so their theorem does not give ours. Kannan, Kumar and Pragada [8] study local versions of several spectral bounds. Liu, Sun, Wang and Wu [6] prove a local bound conjectured in [8] that counts walks instead of cliques.

We found no earlier statement of the theorem for the values of $s$ in between. By Step 6 it follows from Nikiforov's inequality together with a known kind of argument. This is why we publish it as a note and not as a discovery.

**What the local version offers.** It needs counts only up to size $s$ and some upper bound on how far each $s$-clique extends. For the same $s\ge3$ it is at least as strong as Theorem 1 of [2], and strictly stronger whenever $G$ contains an $s$-clique. If the numbers $d(S)$ are known, then so is $k_{s+1}$, because $\sum_Sd(S)=(s+1)k_{s+1}$, and Theorem 1 of [2] can be used with $s+1$ in place of $s$. Neither of these two bounds is always the stronger one. In the worked example the local bound with $s=3$ gives $3.3579$ and Theorem 1 of [2] with last term $4k_4$ gives $3.3652$. For two joined vertices with six common neighbours, two of which are joined, the values are $4.2434$ and $4.2420$. Each weight of the local bound is best possible in the sense of the theorem.

## Limits

- If all clique counts are known, use Nikiforov's bound.
- Finding the exact $c(S)$ needs information about larger cliques. The label from common neighbours needs only cliques of size $s+1$ but can give a weaker bound.
- We do not compare $U_s$ for different $s$, and we do not describe all graphs with equality.
- The search for earlier work was limited and carried out by AI.

## References

[1] V. Nikiforov, *Some inequalities for the largest eigenvalue of a graph*, Combin. Probab. Comput. 11 (2002), 179–189. [doi:10.1017/S0963548301004928](https://doi.org/10.1017/S0963548301004928)

[2] B. Bollobás and V. Nikiforov, *Cliques and the spectral radius*, J. Combin. Theory Ser. B 97 (2007), 859–865. [arXiv:math/0608453](https://arxiv.org/abs/math/0608453)

[3] L. Liu and B. Ning, *Local properties of the spectral radius and Perron vector in graphs*, J. Combin. Theory Ser. B 176 (2026), 241–253. [doi:10.1016/j.jctb.2025.09.001](https://doi.org/10.1016/j.jctb.2025.09.001). We cite the preprint *Variants of spectral Turán theorems and eigenvectors of graphs*, version 2, 2024. [arXiv:2312.16138](https://arxiv.org/abs/2312.16138)

[4] L. Liu and B. Ning, *A new spectral Turán theorem for weighted graphs and consequences*, 2025. [arXiv:2510.26410](https://arxiv.org/abs/2510.26410)

[5] L. Aragão and V. Souza, *Localised graph Maclaurin inequalities*, Ann. Comb. 28 (2024), 1021–1033. [arXiv:2301.13189](https://arxiv.org/abs/2301.13189)

[6] F. Liu, S. Sun, Y. Wang and Q. Wu, *Local Turán inequalities for walks and the spectral radius*, version 2, 2026. [arXiv:2605.02191](https://arxiv.org/abs/2605.02191)

[7] C. Bu, J. Liu and H. Zeng, *Localization of the clique spectral version of Zykov's theorem*, version 3, 2026. [arXiv:2603.25365](https://arxiv.org/abs/2603.25365)

[8] M. R. Kannan, H. Kumar and S. Pragada, *Localization of spectral Turán-type theorems*, version 2, 2025. [arXiv:2512.01409](https://arxiv.org/abs/2512.01409)

[9] T. S. Motzkin and E. G. Straus, *Maxima for graphs and a new proof of a theorem of Turán*, Canad. J. Math. 17 (1965), 533–540. [doi:10.4153/CJM-1965-053-6](https://doi.org/10.4153/CJM-1965-053-6)
