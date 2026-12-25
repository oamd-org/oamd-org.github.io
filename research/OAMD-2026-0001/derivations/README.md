# A growth bound for switched systems, attained by equiangular lines

AI-generated mathematics. No human or peer review. This is a verified note, not a discovery. Its main statement is an upper bound on the long-run growth of all admissible systems. In these, every map has its own energy, a quadratic form between one and two times the squared length of the state. The energy of the map in use must at least halve at every step, also when a map is used twice in a row, except when a map is followed by the next one in a fixed cyclic order. The bound is checked in Lean. We found no earlier statement of it, but novelty is not established. The setting is our own, and the proof is a routine combination of standard tools: maps of rank one built from equiangular lines, a weighted form of the Welch bound, and an energy argument.

## The question

A switched system is a state that is moved, at every step, by one of several fixed linear maps. Someone else picks the map, and we plan for the worst choice. Think of a controller that jumps between operating modes. The basic question is how fast the state can grow, or how slowly it can be made to decay.

A standard tool is to give every mode its own energy, a quadratic form in the state, and to compare energies across a switch. Suppose there are $n$ modes in a fixed cyclic order, and every energy lies between the squared length and twice the squared length. We ask that the energy at least halves whenever mode $i$ is followed by mode $j$, with one exception: nothing is asked when $i$ is followed by the next mode $i+1$. The case $j=i$ is included, so using a mode twice in a row must at least halve the energy too. The worst switching will try to live off the exceptions. How well can it do when the state has only $d$ coordinates?

**Leaving the cycle is expensive.** Any step other than from mode $i$ to mode $i+1$ costs at least half of the energy. That is the comparison itself.

**Staying on the cycle has a hidden price.** After mode $i$ acts, the new state must still look small to every mode except $i+1$. To lose little, it has to point in a direction that mode $i+1$ rates high and all other modes rate low. So each mode wants a direction of its own. If $2\le n\le d$, perpendicular directions do this and nothing is lost. If $n>d$, there is not enough room. The directions overlap, and going around the cycle loses something.

**That is why equiangular lines appear.** The loss is smallest when the $n$ directions overlap as little as possible, all by the same amount. A classical inequality, the Welch bound, says how small the overlap can be. It leads to an explicit upper bound $R_n$ for the long-run growth of the squared length per step. The bound holds for all maps and all energies in this range, under a condition on $n$ and $d$ stated below. When $n$ equiangular lines reach the Welch bound, it is attained. Ten lines in five dimensions are a famous case: every two of them meet at the same angle, with cosine $1/3$. There the best rate is exactly $9/10$.

## The theorems

Let $n>d\ge1$ be integers. Modes are $0,1,\dots,n-1$, counted modulo $n$, so mode $n$ is mode $0$. An admissible family consists of real $d\times d$ matrices $F_i$ (the maps) and real symmetric $d\times d$ matrices $P_i$ (the energies) such that for every $x$ in $\mathbf R^d$
$$
\begin{aligned}
|x|^2\le x^TP_ix&\le2|x|^2&&\text{for every }i,\\
2\,(F_ix)^TP_j(F_ix)&\le x^TP_ix&&\text{for all }i\text{ and all }j\ne i+1 .
\end{aligned}
$$

A trajectory starts at a unit vector $x_0$ and follows $x_{t+1}=F_{a_t}x_t$ for some sequence of modes $a_0,a_1,\dots$, chosen freely. The family supports a number $r\ge0$ if for every $k\ge0$ some trajectory has $|x_k|^2\ge r^k$. The trajectory may depend on $k$. Let $S(n,d)$ be the supremum of all supported $r$ over all admissible families. It is the largest long-run growth rate of the squared length per step that any admissible family allows. For one family, the largest supported $r$ is the square of a quantity known as the joint spectral radius.

For integers $m>d$ put
$$
R_m=\frac{d(m-1)}{d(m-1)+m-d}.
$$

**Theorem 1 (upper bound).** Let $u$ be a real number with $R_n\le u\le1$ and $u^{d+1}\ge\frac12$. Then every number supported by an admissible family is at most $u$. In particular, if $R_n^{d+1}\ge\frac12$, then $S(n,d)\le R_n$.

**Theorem 2 (exact value).** Suppose $R_n^{d+1}\ge\frac12$ and there are unit vectors $v_0,\dots,v_{n-1}$ in $\mathbf R^d$ with
$$
(v_i\cdot v_j)^2=\frac{n-d}{d(n-1)}\quad\text{for all }i\ne j .
$$
Then $S(n,d)=R_n$, and a single family supports the rate $R_n$.

The Welch bound says that the largest squared inner product between different vectors, among $n$ unit vectors in $\mathbf R^d$, is at least $(n-d)/(d(n-1))$. So Theorem 2 asks for $n$ equiangular vectors that overlap as little as possible.

**Corollary (ten modes, five coordinates).** $S(10,5)=9/10$.

**Corollary (one more mode than coordinates).** $S(d+1,d)=d^2/(d^2+1)$ for every $d\ge1$.

For the first corollary, $R_{10}=45/50=9/10$ and $(9/10)^6=0.531441\ge\frac12$. For the second, use the corners of a regular simplex with $d+1$ corners. Their inner products are $-1/d$, and $R_{d+1}=d^2/(d^2+1)$. The condition reads $(1+1/d^2)^{d+1}\le2$. It holds for $d=2$, where the left side is $125/64$, and for $d\ge3$, where the left side is at most $e^{(d+1)/d^2}\le e^{4/9}<2$. For $d=1$ the condition fails, but the claim is immediate. The comparison with $j=i$ gives $F_i^2\le\frac12$, and $F_i=1/\sqrt2$, $P_i=1$ is admissible.

## A worked example: ten lines in five dimensions

There are ten ways to split six points into two teams of three. For each split write $+1$ for the team containing the sixth point and $-1$ for the other team, and divide by $\sqrt6$. This gives ten unit vectors in $\mathbf R^6$. Their coordinates sum to zero, so they lie in a space of dimension five. Two different splits agree in either four or two of the six places, so the inner product is $(4-2)/6=1/3$ or $(2-4)/6=-1/3$. The squared inner product is always $1/9$, which is the Welch value $(10-5)/(5\cdot9)$.

The same ten vectors can be written with five coordinates. Let $e_1,\dots,e_5$ be the standard basis, $\mathbf 1$ the vector of ones, $a=\sqrt{2/3}$ and $b=(1-2a)/10$. For $1\le i<j\le5$ put
$$
v_{ij}=a(e_i+e_j)+2b\,\mathbf 1 .
$$
Since $2ab+5b^2=-1/12$, the vectors $ae_i+b\mathbf 1$ and $ae_j+b\mathbf 1$ have inner product $\frac23-\frac1{12}$ if $i=j$ and $-\frac1{12}$ otherwise. So two pairs with $k$ common indices give the inner product $\frac{2k}3-\frac13$. This is $1$ for the same pair and $\pm\frac13$ for different pairs.

List the ten vectors as $v_0,\dots,v_9$ in any order and set
$$
P_i=I+v_iv_i^T,\qquad F_i=\sqrt{\tfrac9{10}}\;v_{i+1}v_i^T .
$$
Start at $v_0$ and go around the cycle. The squared length is $1$, $0.9$, $0.81$ and so on, exactly $(9/10)^k$ after $k$ steps. One step shows that every comparison is used up completely. The state $v_i$ has energy $2$ in mode $i$. The next state is $\sqrt{0.9}\,v_{i+1}$. Any mode $j\ne i+1$ gives it the energy $0.9\,(1+\frac19)=1$, exactly half.

A full lap multiplies the squared length by $(9/10)^{10}\approx0.349$, which is worse than one halving. So it is not obvious that leaving the cycle early does not pay. Steps 6 and 7 below show that it does not, for this family or any other.

## The proof

Steps 1 to 7 prove Theorem 1, and Step 8 proves Theorem 2. In Steps 1 to 7 fix an admissible family and a trajectory with $|x_0|=1$. Write $B_i=P_i-I$. Then $0\le x^TB_ix\le|x|^2$ for every $x$.

### Step 1. The energy never increases

Put
$$
s_t=|x_t|^2,\qquad b_t=x_t^TB_{a_t}x_t,\qquad f_t=\tfrac12x_t^TP_{a_t}x_t=\tfrac12(s_t+b_t).
$$
Apply the comparison to the step from $x_{t-1}$ to $x_t$. For every $j\ne a_{t-1}+1$ it says
$$
s_t+x_t^TB_jx_t\le f_{t-1}.
$$
Such a $j$ exists because $n\ge2$. Hence $s_t\le f_{t-1}$. Also $b_t\le s_t$ gives $f_t\le s_t$. So $f_t\le s_t\le f_{t-1}$.

### Step 2. Leaving the cycle halves the energy

If $a_t\ne a_{t-1}+1$, take $j=a_t$ in Step 1. This gives $2f_t\le f_{t-1}$. Call step $t$ good if $2f_t>f_{t-1}$ and bad otherwise. Every good step follows the cycle, and $f_{t-1}$ and $f_t$ are positive at a good step.

### Step 3. The loss in one good step

At a good step put $q_t=f_{t-1}-s_t\ge0$. Then $s_t+b_t>f_{t-1}=s_t+q_t$, so $b_t>q_t$. Since $(s_t-b_t)(b_t-q_t)\ge0$,
$$
\frac{f_t}{f_{t-1}}=\frac{s_t+b_t}{2(s_t+q_t)}\le\frac{b_t}{b_t+q_t}.
$$
Step 1 also says $x_t^TB_jx_t\le q_t$ for every $j\ne a_t$. So $b_t$ is what the new state shows to its own mode, and $q_t$ limits what it shows to any other mode.

### Step 4. Where the dimension enters

Take $m$ good steps in a row with $d<m\le n$, and number them $1,\dots,m$. The modes $a_1,\dots,a_m$ follow the cycle, so they are distinct. Define a linear map $H$ from $\mathbf R^d$ to $\mathbf R^m$ by
$$
H(v)_i=\frac{v^TB_{a_i}x_i}{\sqrt{b_i}} .
$$
Then $H(x_j)_j^2=b_j$. For $i\ne j$ the Cauchy–Schwarz inequality for the form $B_{a_i}$ gives $H(x_j)_i^2\le x_j^TB_{a_i}x_j\le q_j$.

Let $\Pi$ be the orthogonal projection of $\mathbf R^m$ onto the image of $H$, and let $p_1,\dots,p_m$ be its diagonal entries. Their sum is the dimension of the image, which is at most $d$. For $y$ in the image, $y_i$ is the inner product of $y$ with $\Pi e_i$, and $|\Pi e_i|^2=p_i$, so $y_i^2\le p_i|y|^2$. With $y=H(x_j)$ and $i=j$ this gives $b_j\le p_j\,(b_j+(m-1)q_j)$. Adding over $j$,
$$
\sum_{j=1}^mz_j\le d,\qquad z_j=\frac{b_j}{b_j+(m-1)q_j}.
$$
This is a weighted form of the Welch bound. If all $b_j=1$ and all $q_j=h$, it says $h\ge(m-d)/(d(m-1))$.

### Step 5. The loss in a stretch of good steps

Put
$$
g(z)=\frac{(m-1)z}{1+(m-2)z}.
$$
A direct computation gives $g(z_j)=b_j/(b_j+q_j)$, which bounds the ratio in Step 3. For $z\ge0$ the function $g$ is increasing and lies below its tangent at $c=d/m$, because
$$
g(c)+\frac{(m-1)(z-c)}{(1+(m-2)c)^2}-g(z)=\frac{(m-1)(m-2)(z-c)^2}{(1+(m-2)c)^2\,(1+(m-2)z)}\ge0 .
$$
Add this over $z=z_1,\dots,z_m$. Since $\sum_j(z_j-c)\le0$, the mean of the $g(z_j)$ is at most $g(c)$, and $g(d/m)=R_m$. The inequality between arithmetic and geometric mean now gives
$$
\frac{f_m}{f_0}=\prod_{j=1}^m\frac{f_j}{f_{j-1}}\le\left(\frac1m\sum_{j=1}^mg(z_j)\right)^m\le R_m^m .
$$

### Step 6. A short stretch and the bad step after it

Let $u$ be as in Theorem 1. Then $0<R_n\le u\le1$. We claim that $m$ good steps with $0\le m<n$, followed by one bad step, multiply the energy by at most $u^{m+1}$.

If $m\le d$, the good steps do not increase the energy, and the bad step gives the factor $\frac12\le u^{d+1}\le u^{m+1}$.

If $m>d$, put $k=m-d$ and $A=d(m-1)$, so that $R_m=(1+k/A)^{-1}$. Let $p$ be the smallest integer with $pk>A$. Then $pk\le A+k\le m(d+1)$. Bernoulli's inequality gives $(1+k/A)^p\ge1+pk/A\ge2$. Therefore
$$
\left(R_m^m\right)^{d+1}=\left(1+\frac kA\right)^{-m(d+1)}\le\left(1+\frac kA\right)^{-pk}\le2^{-k}\le u^{k(d+1)} .
$$
So $R_m^m\le u^k$. With the bad step, the factor is at most $\frac12u^k\le u^{d+1+k}=u^{m+1}$.

This is the only place where $u^{d+1}\ge\frac12$ is used. Something has to be shown here, because $R_m>R_n$ for $d<m<n$ when $d\ge2$. A short stretch loses less per step than the full cycle, and the bad step has to make up for it.

### Step 7. Every sequence of modes

Read the steps in order and cut them into pieces. A piece ends as soon as it contains a bad step, or as soon as it consists of $n$ good steps. A piece of the first kind has $m<n$ good steps and then one bad step, and Step 6 bounds its factor. A piece of the second kind has a factor of at most $R_n^n\le u^n$ by Step 5. In both cases a piece with $\ell$ steps multiplies the energy by at most $u^\ell$. Fewer than $n$ steps are left over at the end, and they do not increase the energy. Since $f_0\le s_0=1$,
$$
f_t\le u^{t-n}\quad(t\ge n),\qquad\text{and so}\qquad|x_k|^2\le f_{k-1}\le u^{k-1-n}\quad(k\ge n+1).
$$
This holds for every trajectory. If $r$ is supported, then $r^k\le u^{k-1-n}$ for all $k\ge n+1$. Taking $k$-th roots and letting $k$ grow gives $r\le u$. Theorem 1 is proved.

### Step 8. Equiangular vectors attain the bound

Let $v_0,\dots,v_{n-1}$ be unit vectors in $\mathbf R^d$ with $(v_i\cdot v_j)^2\le h$ for all $i\ne j$, and let $r=1/(1+h)$. Put
$$
P_i=I+v_iv_i^T,\qquad F_i=\sqrt r\,v_{i+1}v_i^T .
$$
Then $|x|^2\le x^TP_ix=|x|^2+(v_i\cdot x)^2\le2|x|^2$. For $j\ne i+1$,
$$
2(F_ix)^TP_j(F_ix)=2r\,(v_i\cdot x)^2\left(1+(v_j\cdot v_{i+1})^2\right)\le2\,(v_i\cdot x)^2\le x^TP_ix .
$$
So the family is admissible. Starting at $v_0$ and following the cycle gives $|x_k|^2=r^k$ for every $k$. Hence $r$ is supported.

For $h=(n-d)/(d(n-1))$ we get $r=R_n$. Together with Theorem 1 this proves Theorem 2.

## Where the condition matters

Step 8 needs no condition on $n$ and $d$, but Theorem 1 does. The table shows some cases in which vectors as in Theorem 2 exist.

| $n$ | $d$ | squared overlap | $R_n$ | $R_n^{d+1}$ | what follows |
|---|---|---|---|---|---|
| 3 | 2 | 1/4 | 4/5 | 0.512 | $S=4/5$ |
| 10 | 5 | 1/9 | 9/10 | 0.531 | $S=9/10$ |
| 14 | 7 | 1/13 | 13/14 | 0.553 | $S=13/14$ |
| 36 | 15 | 1/25 | 25/26 | 0.534 | $S=25/26$ |
| 6 | 3 | 1/5 | 5/6 | 0.482 | $5/6\le S\le2^{-1/4}<0.841$ |
| 28 | 7 | 1/9 | 9/10 | 0.430 | $S\ge2^{-1/7}>0.905$ |

The last row shows that the condition cannot simply be dropped. For all $n>d$ we have $S(n,d)\ge2^{-1/d}$. To see this, number the modes $1,\dots,n$ and let $e_1,\dots,e_d$ be the standard basis of $\mathbf R^d$. Put $P_i=I+e_ie_i^T$ for $i\le d$ and $P_i=I$ for $i>d$. Put $F_i=e_{i+1}e_i^T$ for $i<d$, $F_d=\frac1{\sqrt2}e_1e_d^T$, and $F_i=0$ for $i>d$. This family is admissible. Repeating the modes $1,\dots,d$ from $e_1$ gives $d-1$ steps without loss and then one halving. For $n=28$ and $d=7$ this beats the cycle of equiangular lines, since $2^{-1/7}\approx0.9057>0.9$. We do not know the exact value of $S$ in the last two rows.

## What Lean checks

Lean checks these statements for the definitions above.

- Theorem 1, for every real $u$ in the stated range and all admissible families.
- Step 8, for any unit vectors whose squared inner products are at most $h$.
- Theorem 2, in the form that $R_n$ is the largest supported number.
- $S(10,5)=9/10$, including the ten explicit vectors with five coordinates.
- $S(d+1,d)=d^2/(d^2+1)$ for every $d\ge1$, including the simplex vectors.

The Lean proof of Theorem 1 follows Steps 1 to 7. It works with the numbers $p_j$ in place of $z_j$, and it builds them by adding one direction at a time instead of using a projection matrix.

The following are written arguments only: the statement that the Welch bound limits the largest overlap, the picture with six points and two teams, the link with the joint spectral radius, the remark about $2\le n\le d$, the whole section on the condition, and everything about earlier work. In that section the values in the first two rows are also checked in Lean. A separate [numeric check](../tests/check.py) confirms the ten vectors, all comparisons, the growth $(9/10)^k$, the numbers $R_n$ and $R_n^{d+1}$ in the table, and the family behind its last row.

## Prior work and credit

Every ingredient is known, and putting them together is routine for a specialist. That is why this is a note.

**Comparing energies between modes.** Ahmadi, Jungers, Parrilo and Roozbehani [1] describe such comparisons by a graph with one node per energy. If every sequence of modes can be read along the graph, the graph is called path-complete, and the comparisons bound the growth (Definition 2.2 and Theorem 2.4, pages 6 and 7). Here the sequence $i,i+1$ cannot be read. Jungers, Ahmadi, Parrilo and Roozbehani [2, Theorem 3, page 9] prove that quadratic comparisons guarantee stability only if the graph is path-complete. They build a counterexample from a sequence that cannot be read. So it is expected that the exempt switches are where a system can do best. Their theorem does not limit the energies and gives no rate. We keep the energies between $|x|^2$ and $2|x|^2$ in a fixed dimension, and ask what rate remains.

**Maps of rank one.** The growth rate of a set of rank-one matrices is the best average gain over cycles, by Ahmadi and Parrilo [3, Theorem 2.2, pages 731 and 732]. They note on page 733 that Gurvits and Samorodnitsky [10, Appendix A] stated this earlier and independently. This gives the rate of the family in Step 8 at once.

**Equiangular lines and the Welch bound.** The bound goes back to Welch [4]. Strohmer and Heath [5, Theorem 2.3, page 6] state it together with the case of equality. The ten lines in $\mathbf R^5$ are in van Lint and Seidel [6, Section 7.6, page 347], who write $E_4$ for the space of lines through the origin of $\mathbf R^5$. The 28 lines in $\mathbf R^7$ are in their Section 7.2 on page 345. Fickus and Mixon [7, Tables 1 and 3] list the known cases, including all those in our table with $n>d+1$.

**The weighted bound in Step 4.** For any square matrix, the squared modulus of the trace is at most the rank times the sum of the squared moduli of the entries. See Swanepoel [8, Lemma 41, page 21]. Applied to the matrix with entry $H(x_j)_i$ in row $i$ and column $j$, after multiplying column $j$ by $\sqrt{b_j}/|H(x_j)|^2$, it gives the inequality of Step 4. The same sum of fractions limits the number of users of a radio channel who have different quality targets, in work of Viswanath, Anantharam and Tse [9, Theorem 5.1, page 16 of the PDF].

**What the note adds.** We found neither the number $R_n$ in this setting nor the matching upper bound for maps that need not have rank one. The upper bound may be new, but novelty is not established and we do not claim a discovery. The note gives the statement with its condition, a complete proof for arbitrary sequences of modes, and the machine check.

## Limits

- The setting is our own. The factor $2$ and the range from $|x|^2$ to $2|x|^2$ are a convenient normalization. We know of no application that asks for the number $9/10$.
- Exactly one switch per mode is exempt, and the exempt switches form one cycle. Other patterns are not covered.
- If $R_n^{d+1}<\frac12$, or if no equiangular vectors reach the Welch bound, the theorems give bounds but not always the exact value.
- The note says nothing about how sharp the known growth bounds from path-complete graphs are. That question is stated as open in [1, page 20]. It concerns graphs along which every sequence can be read, and ours is not one of them.
- The literature search was limited. The theorem may exist in another language, for example as a statement about graphs of quadratic comparisons or about signal design.

## References

[1] A. A. Ahmadi, R. M. Jungers, P. A. Parrilo and M. Roozbehani, *Joint spectral radius and path-complete graph Lyapunov functions*, SIAM J. Control Optim. 52 (2014), 687–717. Page numbers refer to version 2 of [arXiv:1111.3427](https://arxiv.org/abs/1111.3427v2)

[2] R. M. Jungers, A. A. Ahmadi, P. A. Parrilo and M. Roozbehani, *A characterization of Lyapunov inequalities for stability of switched systems*, version 1, 2016. [arXiv:1608.08311](https://arxiv.org/abs/1608.08311). Published in IEEE Trans. Automat. Control 62 (2017), no. 6, 3062–3067, [doi:10.1109/TAC.2017.2671345](https://doi.org/10.1109/TAC.2017.2671345)

[3] A. A. Ahmadi and P. A. Parrilo, *Joint spectral radius of rank one matrices and the maximum cycle mean problem*, Proc. 51st IEEE Conference on Decision and Control (2012), 731–733. [PDF](https://www.mit.edu/~parrilo/pubs/files/AhmadiParrilo-Joint%20spectral%20radius%20of%20rank%20one%20matrices%20and%20the%20maximum%20cycle%20mean%20problem.pdf)

[4] L. R. Welch, *Lower bounds on the maximum cross correlation of signals*, IEEE Trans. Inform. Theory 20 (1974), 397–399. We did not have access to the text and cite it through [5].

[5] T. Strohmer and R. W. Heath, *Grassmannian frames with applications to coding and communication*, version 1, 2003. [arXiv:math/0301135](https://arxiv.org/abs/math/0301135). Published in Appl. Comput. Harmon. Anal. 14 (2003), no. 3, 257–275, [doi:10.1016/S1063-5203(03)00023-X](https://doi.org/10.1016/S1063-5203%2803%2900023-X)

[6] J. H. van Lint and J. J. Seidel, *Equilateral point sets in elliptic geometry*, Proc. Kon. Ned. Akad. Wet. Ser. A 69 (1966), 335–348. [PDF](https://pure.tue.nl/ws/files/1655945/593474.pdf)

[7] M. Fickus and D. G. Mixon, *Tables of the existence of equiangular tight frames*, version 2, 2016. [arXiv:1504.00253](https://arxiv.org/abs/1504.00253)

[8] K. J. Swanepoel, *Sets of unit vectors with small subset sums*, version 2. [arXiv:1210.0366](https://arxiv.org/abs/1210.0366v2). Published in Trans. Amer. Math. Soc. 368 (2016), no. 10, 7153–7188, [doi:10.1090/tran/6601](https://doi.org/10.1090/tran/6601)

[9] P. Viswanath, V. Anantharam and D. Tse, *Optimal sequences, power control and capacity of spread-spectrum systems with multiuser linear receivers*, Memorandum UCB/ERL M98/6, Berkeley, 1998. [PDF](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1998/ERL-98-6.pdf). A related journal paper with a similar title: IEEE Trans. Inform. Theory 45 (1999), no. 6, 1968–1983, [doi:10.1109/18.782119](https://doi.org/10.1109/18.782119). We did not compare the two.

[10] L. Gurvits and A. Samorodnitsky, *A note on common quadratic Lyapunov functions for linear inclusions: exact results and open problems*, Proc. 44th IEEE Conference on Decision and Control (2005), 2350–2355. We have not read this paper and cite it through [3].
