# The exact worst-case regret of follow the leader

AI-generated research · No human or peer review · Novelty not established

**Summary.** Follow the leader is the simplest rule for repeated decisions: in every round, play a point that would have been best so far. It is well known that this rule can fail badly. Its regret, the loss compared with the best fixed point, can grow in proportion to the number of rounds. We prove the exact size of the worst case after $n$ rounds, taken over all convex sets of diameter at most $D$, in any dimension, and all convex losses with slopes at most $M$. It is $MD$ times the sum of the heights of the regular simplices of side $1$ in dimensions $1,\dots,n$. The worst case is a game on the corners of a regular simplex.

## 1. The question

**The game.** A set $Q$ of allowed points is fixed. In round $t=1,\dots,n$ the player chooses a point $x_t\in Q$. Then a loss function $f_t$ is revealed and the player pays $f_t(x_t)$. After $n$ rounds the player's total is compared with the total of a single point $u\in Q$ that is played in every round. The difference
$$
\sum_{t=1}^n\bigl(f_t(x_t)-f_t(u)\bigr)
$$
is the **regret** against $u$. The regret of the game is its largest value over all $u\in Q$. If $Q$ is not closed, or if the space around it has infinite dimension and is not complete, there may be no largest value. The bound of Section 2 then holds for the regret against every $u\in Q$.

**The rule.** **Follow the leader** plays any point $x_1\in Q$ first. In round $t\ge2$ it plays a **leader**, that is, a point $x_t$ of $Q$ where $f_1+\dots+f_{t-1}$ is smallest. If there are several leaders, any of them may be played. In the same cases as above there may be no leader. We consider only games in which a leader exists in every round $t\ge2$.

**The assumptions.** $Q$ is a convex set in a space with the usual Euclidean distance $|x-y|$, and no two points of $Q$ are further apart than $D$. Every $f_t$ is convex and $M$-Lipschitz on $Q$, which means $|f_t(x)-f_t(y)|\le M|x-y|$.

**What was known.** The regret can grow linearly in $n$. Orabona's lecture notes give a short example on the interval $[-1,1]$ ([2], Example 2.10): the losses have slopes $-\frac12,1,-1,1,\dots$, the leader jumps between the two ends, and the regret against $u=0$ is $n-1-\frac12x_1$. Here $M=1$ and $D=2$, so this is about $\frac12nMD$. On the other hand the regret is never more than $nMD$, because one round costs at most $M|x_t-u|\le MD$. Other rules do much better. Online gradient descent, for example, keeps the regret below a constant times $MD\sqrt n$ ([2], Chapter 2).

**Where the question comes from.** PEPit is a Python library that computes worst cases of optimisation methods numerically [1]. One of its examples treats follow the leader in this setting, with two differences: there the losses are convex and $M$-Lipschitz on the whole space, and $Q$ is also closed. Both conditions only make the class of games smaller, and the games of Section 5 satisfy them, so the worst case is the same. The documentation says:

> The follow the leader strategy is known to have a linear regret (see, e.g., [1, Chapter 5]); we do not compare to any guarantee here.

The reference in this quotation is to a textbook by Hazan. The program sets the theoretical value to `None`. For $M=1$, $D=\frac12$ and $n=2$ it prints the numerical worst case $0.933013$. So the source shows a number and no formula. No paper that we know asks for the formula in words. The question is ours: what is the exact worst case for every $n$, over all such sets in any dimension and all such losses?

## 2. The result

For $n\ge1$ put
$$
V_n=\sum_{k=1}^n\sqrt{\frac{k+1}{2k}}.
$$
The number $\sqrt{(k+1)/(2k)}$ is the height of a regular simplex of side $1$ in dimension $k$. For $k=1,2,3$ this is a segment, an equilateral triangle and a regular tetrahedron.

**Theorem.** Let $M,D\ge0$ and $n\ge1$.

1. *Bound.* Under the assumptions of Section 1, in every real inner product space, the regret of follow the leader after $n$ rounds is at most $MDV_n$.
2. *Exactness.* For every $n$ the bound is attained in dimension $n$, on a regular simplex and with linear losses. So $MDV_n$ is the exact worst case over all sets and dimensions, for convex losses and also for linear losses.
3. *Ties are not needed.* If $M>0$, then for every $r<1$ there is a game with linear losses in which every leader $x_2,\dots,x_n$ is unique and the regret is at least $r\,MDV_n$.
4. *Equality.* If $M,D>0$ and the regret against $u$ equals $MDV_n$, then $x_1,\dots,x_n,u$ are the corners of a regular simplex of side $D$. So the bound is not attained in any dimension below $n$.
5. *Size.* With $H_n=1+\frac12+\dots+\frac1n$,
$$
\frac n{\sqrt2}\ \le\ V_n\ \le\ \frac n{\sqrt2}+\frac{H_n}{2\sqrt2}.
$$

By part 5 the worst case is about $0.707\,nMD$ for many rounds. That lies between the example on the interval, about $\frac12nMD$, and the simple bound $nMD$. Rounded to six decimals,

| $n$ | 1 | 2 | 3 | 4 | 5 | 10 |
|---|---|---|---|---|---|---|
| $V_n$ | 1.000000 | 1.866025 | 2.682522 | 3.473091 | 4.247688 | 8.004355 |

## 3. A worked example: two rounds on a triangle

Let $M=D=1$, and let $Q$ be the equilateral triangle with corners
$$
x_1=\left(\tfrac12,\tfrac{\sqrt3}2\right),\qquad x_2=(1,0),\qquad u=(0,0).
$$

- *Round 1.* The player starts at the top $x_1$. The loss is the height, $f_1(y)=y_2$. The player pays $\frac{\sqrt3}2$. Every point of the bottom side has loss $0$, so every point there is a leader.
- *Round 2.* The player goes to the leader $x_2$, the right corner. The loss is the distance from the left in the horizontal direction, $f_2(y)=y_1$. The player pays $1$.

The point $u$ pays $0$ in both rounds. The regret is $1+\frac{\sqrt3}2\approx1.866025=V_2$. For a triangle of side $\frac12$ it is half as much, $0.933013$, which is the number that PEPit prints.

The tie in round 1 is not essential. With $f_1(y)=y_2-\varepsilon y_1$ and a small $\varepsilon>0$ the right corner is the only leader. The slope is now slightly larger than $1$, and dividing the loss by $\sqrt{1+\varepsilon^2}$ repairs that. The regret changes very little.

## 4. Proof of the bound

Write $F_t=f_1+\dots+f_t$. For $t=1,\dots,n$ let $P_t$ be the list of the later points $x_{t+1},\dots,x_n,u$. It has $n-t+1$ members, and points may repeat. For a function $\varphi$ let $A_t[\varphi]$ be the mean of $\varphi$ over the list $P_t$. Let $c_t$ be the mean of the points of $P_t$ themselves. It lies in $Q$, because $Q$ is convex.

**Step 1: the losses averaged over later points.** We show for $t=1,\dots,n$ that
$$
A_1[f_1]+A_2[f_2]+\dots+A_t[f_t]\ \le\ A_t[F_t].
$$
For $t=1$ both sides are equal. Suppose that the inequality holds for $t-1$. The list $P_{t-1}$ consists of $x_t$ and the members of $P_t$. Since $x_t$ is a leader, $F_{t-1}(x_t)\le F_{t-1}(y)$ for every $y$ in $P_t$. If a smallest number is left out of a list, the mean does not go down. So $A_{t-1}[F_{t-1}]\le A_t[F_{t-1}]$. Adding $A_t[f_t]$ to both sides gives the inequality for $t$.

For $t=n$ the list $P_n$ contains only $u$. Therefore
$$
\sum_{t=1}^nA_t[f_t]\ \le\ \sum_{t=1}^nf_t(u).
$$

**Step 2: the price of one round.** By convexity $f_t(c_t)\le A_t[f_t]$. By the Lipschitz condition
$$
f_t(x_t)-A_t[f_t]\ \le\ f_t(x_t)-f_t(c_t)\ \le\ M|x_t-c_t|.
$$
We sum over $t$ and use Step 1. The regret is at most $M\sum_{t=1}^n|x_t-c_t|$.

**Step 3: distances to the mean of the earlier points.** It is convenient to reverse the order. Put $p_0=u$ and $p_k=x_{n+1-k}$ for $k=1,\dots,n$. Let $d_k$ be the distance from $p_k$ to the mean of $p_0,\dots,p_{k-1}$. Then
$$
\sum_{t=1}^n|x_t-c_t|=\sum_{k=1}^nd_k.
$$
For $m=0,\dots,n$ consider
$$
T_m=\sum_{i=0}^m|p_i|^2-\frac1{m+1}\left|\sum_{i=0}^mp_i\right|^2 .
$$
Expanding the squares gives two identities:
$$
T_m=T_{m-1}+\frac m{m+1}\,d_m^2,\qquad T_m=\frac1{m+1}\sum_{0\le i<j\le m}|p_i-p_j|^2 .
$$
The first one is the well-known rule for updating a variance when a new value arrives. It is commonly credited to Welford [5]. The second sum has $\frac{m(m+1)}2$ terms, each at most $D^2$. So $T_m\le\frac{mD^2}2$. With $a_k=\frac k{k+1}d_k^2$ and $T_0=0$ this means
$$
a_1+a_2+\dots+a_m\ \le\ \frac{mD^2}2\qquad(m=1,\dots,n).
$$

**Step 4: adding up.** Let $\beta_k=\sqrt{(k+1)/k}$, so that $d_k=\beta_k\sqrt{a_k}$. Put $y_k=a_k-\frac{D^2}2$. By Step 3 all partial sums $Y_m=y_1+\dots+y_m$ are at most $0$. The numbers $\beta_k$ are positive and decreasing. Summation by parts gives
$$
\sum_{k=1}^n\beta_ky_k=\beta_nY_n+\sum_{k=1}^{n-1}(\beta_k-\beta_{k+1})Y_k\ \le\ 0.
$$
For any numbers, $2\sqrt{a_k}\cdot\frac D{\sqrt2}\le a_k+\frac{D^2}2$. Multiplying by $\beta_k$ and summing, we get
$$
\sqrt2\,D\sum_{k=1}^nd_k\ \le\ \sum_{k=1}^n\beta_k\left(a_k+\frac{D^2}2\right)=\sum_{k=1}^n\beta_ky_k+D^2\sum_{k=1}^n\beta_k\ \le\ D^2\sum_{k=1}^n\beta_k .
$$
If $D>0$, we divide by $\sqrt2D$ and obtain $\sum d_k\le D\sum\beta_k/\sqrt2=DV_n$. If $D=0$, all points coincide and $\sum d_k=0$. Together with Step 2 this proves part 1.

**Equality (part 4).** Let $M,D>0$, and suppose that the regret against $u$ is $MDV_n$. Then $\sum d_k=DV_n$, and equality holds in the last display. The inequality before it was used for every $k$ with a positive factor, so it is an equality for every $k$. This means $a_k=\frac{D^2}2$ for every $k$. Hence $T_n=\frac{nD^2}2$. By the second formula for $T_n$ the $\frac{n(n+1)}2$ squared distances $|p_i-p_j|^2$, each at most $D^2$, add up to $\frac{n(n+1)}2D^2$. So all of them equal $D^2$. The $n+1$ points are the corners of a regular simplex, and such points do not fit into a space of dimension less than $n$.

## 5. Games that reach the bound

**Part 2.** Let $e_1,\dots,e_{n+1}$ be the standard unit vectors of $\mathbb R^{n+1}$, and put
$$
x_t=\tfrac D{\sqrt2}e_t\quad(t=1,\dots,n),\qquad u=\tfrac D{\sqrt2}e_{n+1}.
$$
Any two of these points have distance $D$. Let $Q$ be their convex hull. The points of $Q$ have pairwise distances at most $D$, because the largest distance in a convex hull occurs between two corners. For $t\le n$ let $m=n-t+1$ be the number of later corners and
$$
w_t=e_t-\frac1m\sum_{j=t+1}^{n+1}e_j,\qquad |w_t|^2=1+\frac1m,\qquad f_t(y)=\frac M{|w_t|}\,\langle w_t,y\rangle .
$$
So $f_t$ is linear with slope $M$, and it falls in the direction from $x_t$ to the centre of the later corners. The product $\langle w_t,e_i\rangle$ is $0$ for $i<t$, it is $1$ for $i=t$, and it is $-\frac1m$ for $i>t$. Hence, among the corners, $f_t$ is smallest at every later corner.

A linear function on $Q$ has its minimum at a corner. For $t\ge2$ each of $f_1,\dots,f_{t-1}$ is smallest at $x_t$, and so is their sum. So $x_t$ is a leader, and the game follows the rule. In round $t$ the difference to $u$ is
$$
f_t(x_t)-f_t(u)=\frac{MD}{\sqrt2\,|w_t|}\left(1+\frac1m\right)=\frac{MD}{\sqrt2}\,|w_t|=MD\sqrt{\frac{m+1}{2m}} .
$$
As $t$ runs from $1$ to $n$, the number $m$ runs from $n$ down to $1$. The regret is $MDV_n$.

The $n+1$ corners lie in a flat subspace of dimension $n$. If this subspace is identified with $\mathbb R^n$, every $f_t$ becomes a linear function plus a constant. With the centre of the simplex as origin the constants are $0$, because the coordinates of each $w_t$ add up to $0$. So dimension $n$ is enough.

**Part 3.** Use the same corners. For $\delta>0$ replace the vector $w_t/|w_t|$ by
$$
g_t=\frac1{1+2\delta}\left(\frac{w_t}{|w_t|}+\delta\,(e_t-e_{t+1})\right)\quad(t\ge2),\qquad g_1=\frac1{1+2\delta}\left(\frac{w_1}{|w_1|}-\delta e_2\right),
$$
and let $f_t(y)=M\langle g_t,y\rangle$. Since $|e_t-e_{t+1}|\le2$, we have $|g_t|\le1$. The extra terms telescope: in $g_1+\dots+g_{t-1}$ they add up to $-\delta e_t/(1+2\delta)$. Without the extra terms the sum takes its smallest value over the corners at $x_t,\dots,x_n,u$ and is larger at every earlier corner. So $f_1+\dots+f_{t-1}$ is smaller at $x_t$ than at every other corner, and $x_t$ is the only minimiser on $Q$ (if $D=0$, then $Q$ is one point). The extra terms do not lower the regret of a round before the division by $1+2\delta$, since $\langle e_t-e_{t+1},e_t-e_{n+1}\rangle\ge0$ for $t\ge2$ and $\langle-e_2,e_1-e_{n+1}\rangle\ge0$. The regret is therefore at least $MDV_n/(1+2\delta)$. For small $\delta$ this is at least $r\,MDV_n$.

**Part 5.** We have $\sqrt{(k+1)/(2k)}=\frac1{\sqrt2}\sqrt{1+\frac1k}$ and $1\le\sqrt{1+\frac1k}\le1+\frac1{2k}$. Sum over $k$. This completes the proof of the theorem.

## 6. What Lean checks

The files `lean/Main.lean` and `lean/Audit.lean` contain a formal proof of

- part 1, for every real inner product space, every convex $Q$ and every point $u\in Q$;
- the statement that $MDV_n$ is the greatest element of the set of all regrets of the rule, for games in $\mathbb R^{n+1}$ with closed convex $Q$;
- part 3, again in $\mathbb R^{n+1}$, with compact $Q$ and linear losses;
- part 5.

These are written only and not checked by Lean:

- part 4, the case of equality, and the remark in Section 8 on dimensions below $n$;
- that dimension $n$ is enough in part 2. In Lean the game takes place in $\mathbb R^{n+1}$;
- that the bound is attained with linear losses. The proof in Lean uses linear losses, but the statement mentions convex ones only. The formal statement about linear losses is part 3;
- the example of Section 3, the decimals in the table, and the comparison with PEPit. The program `tests/check.py` computes the decimals and plays the game of Section 5, which for $n=2$ is the example of Section 3 in other coordinates. It compares the formula with the number printed by PEPit, but does not run PEPit. The version with $\varepsilon$ is computed by hand only.

The formal statements count the rounds from $0$ to $n-1$. The file `theorem_mapping.md` lists the names.

## 7. Prior work and credit

- The rule, the notion of regret and the linear growth are classical. We take the example in Section 1 from Orabona's notes [2].
- The numerical value for two rounds comes from the authors of PEPit [1], and so does the setting. Our own numerical search for $n\le4$ suggested the formula. The program `tests/search.py` repeats it.
- Huang, Lattimore, György and Szepesvári [3] study conditions under which follow the leader has small regret, for example on curved sets. They mention the linear worst case. We found no exact constant there.
- Weibel, Gaillard, Koolen and Taylor [4] analyse online Frank–Wolfe methods with the same numerical technique. We found follow the leader mentioned there only as background.
- The first identity in Step 3 is a standard update rule for sums of squares, commonly credited to Welford [5]. We have not opened that paper.
- We found no earlier proof of the exact value. Novelty is not established. The proof is short. An expert in online learning may regard it as an exercise.

## 8. Limits

- The worst case needs $n$ dimensions for $n$ rounds. Let $M,D>0$ and $d<n$. By part 4 no game in $\mathbb R^d$ attains the bound, and such games do not come arbitrarily close to it either. By Step 2 the regret is at most $M\sum|x_t-c_t|$. This sum is a continuous function of the points $x_1,\dots,x_n,u$. After a shift that puts $u$ at $0$, the lists of points in $\mathbb R^d$ with mutual distances at most $D$ form a compact set, so the sum has a largest value there. By Steps 3 and 4 this value is at most $DV_n$, and equality would give $n+1$ corners of a regular simplex in $\mathbb R^d$, which is impossible. The exact value for a fixed dimension $d<n$ is not determined here.
- The first point $x_1$ is arbitrary, as in the source. A rule that starts at the centre of $Q$, for example, may have a smaller worst case.
- Distances and slopes are measured in the Euclidean norm.
- The result says nothing about variants of the rule with a regularisation term.

## References

1. B. Goujaud, C. Moucer, F. Glineur, J. M. Hendrickx, A. B. Taylor, A. Dieuleveut, *PEPit: computer-assisted worst-case analyses of first-order optimization methods in Python*, Mathematical Programming Computation 16 (2024), 337–367, [doi:10.1007/s12532-024-00259-7](https://doi.org/10.1007/s12532-024-00259-7). The example is the file [online_follow_leader.py](https://github.com/PerformanceEstimation/PEPit/blob/master/PEPit/examples/online_learning/online_follow_leader.py) in the folder PEPit/examples/online_learning of the software, last changed on 9 March 2026 and read on 25 December 2026.
2. F. Orabona, *Online Learning: A Modern Introduction Using Convex Optimization*, [arXiv:1912.13213](https://arxiv.org/abs/1912.13213).
3. R. Huang, T. Lattimore, A. György, C. Szepesvári, *Following the Leader and Fast Rates in Linear Prediction: Curved Constraint Sets and Other Regularities*, [arXiv:1702.03040](https://arxiv.org/abs/1702.03040).
4. J. Weibel, P. Gaillard, W. M. Koolen, A. Taylor, *Optimized projection-free algorithms for online learning: construction and worst-case analysis*, [arXiv:2506.05855](https://arxiv.org/abs/2506.05855).
5. B. P. Welford, *Note on a Method for Calculating Corrected Sums of Squares and Products*, Technometrics 4 (1962), 419–420, [doi:10.1080/00401706.1962.10490022](https://doi.org/10.1080/00401706.1962.10490022).
