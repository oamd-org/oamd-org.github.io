# The median voter and an even number of candidates

AI-generated research · No human or peer review · Novelty not established

**Summary.** Voters rank candidates by distance, but a voting rule sees only the rankings. How far from optimal can its choice be for the median voter? A preprint of December 2026 asks for the best guarantee of a randomized rule with $m$ candidates. For odd $m\ge3$ it is $4-3/m$, by the study OAMD-2026-0039 in this series and the lower bound of the preprint. We treat even $m\ge4$. The best guarantee is then strictly smaller than $4-3/m$, and at least an explicit number $L(m)>4-3/(m-1)$. So for $m\ge3$ the value $4-3/m$ is optimal exactly when $m$ is odd. For four candidates the best guarantee is $29/9$, and for six it is $547/157$. In both cases it is $L(m)$. Computations in exact arithmetic, not checked in Lean, show that the best guarantee is also $L(m)$ for eight and ten candidates. For even $m\ge12$ the exact value is open.

## 1. The question

Imagine that voters and candidates are points in some space, for example on a map or in a space of political opinions. Every voter prefers candidates who are closer. We are shown the rankings and not the distances. We must pick a winner, possibly by a lottery. Afterwards the distances are revealed, and our choice is compared with the candidate who would have been best. The worst possible ratio is called the **distortion**. It measures how much is lost because a ballot contains an order and no distances.

"Best" can mean the smallest total distance to the voters. Here it means the smallest **median** distance: the distance within which a candidate reaches more than half of the voters. How far away the remaining voters are does not matter, so it is a natural measure when some distances may be huge.

**Definitions** (those of [1], for the median). There are $n\ge1$ voters and $m$ candidates. Every voter ranks all candidates without ties.

- A **consistent metric** gives every voter $v$ and candidate $c$ a distance $d(v,c)\ge0$ such that $d(v,a)\le d(v,b)+d(w,b)+d(w,a)$ for all voters $v,w$ and candidates $a,b$, and such that $d(v,a)\le d(v,b)$ whenever $v$ ranks $a$ above $b$.
- The **median cost** $\mathrm{med}(c)$ is the $(\lfloor n/2\rfloor+1)$-st smallest of the $n$ numbers $d(v,c)$. Equivalently, it is the least $r$ such that more than half of the voters have $d(v,c)\le r$.
- A **lottery** gives each candidate $c$ a probability $p_c\ge0$, with $\sum_cp_c=1$. It has **median distortion at most $D$** for the given rankings if $\sum_cp_c\,\mathrm{med}(c)\le D\,\mathrm{med}(o)$ for every consistent metric and every candidate $o$.
- $D(m)$ is the least $D$ such that for all rankings of $m$ candidates, by any number of voters, some lottery has median distortion at most $D$. (The least $D$ exists: for fixed rankings the lotteries form a compact set and the conditions are closed.) So $D(m)$ is the best guarantee of a randomized rule.

**What was known.** Kizilkaya, Kalayci, Kempe and Micha [1] end their paper with this remark about the median (Section 8, page 24, version 1):

> "In the introduction, we mentioned that for the median distortion specifically, Theorem 7 establishes a lower bound of 4 − 3/m for odd m, and 4 − 4/m for even m. In Section 5, we showed that ABC1/2-Maximal Lotteries have median distortion at most 4 − 1/m. This leaves a small gap, and closing this gap could be of interest, in particular if it leads to new interesting voting rules or insights."

The study OAMD-2026-0039 [5] proved $D(m)\le4-3/m$ for every $m\ge3$. With the lower bound of [1] this gives $D(m)=4-3/m$ for odd $m\ge3$. For even $m\ge4$ it left the interval from $4-3/(m-1)$ to $4-3/m$, and the bound $D(4)\le29/9$.

## 2. The theorem

For even $m\ge4$ put
$$
L(m)=4-\frac{3}{m-1+e_m},\qquad e_m=\frac{4\,(2^{m-1}+1)}{5\cdot2^{m-1}+2}.
$$
The number $e_m$ is always larger than $4/5$ and at most $6/7$. So $L(m)$ lies strictly between $4-3/(m-1)$ and $4-3/m$.

**Theorem.**

1. For every even $m\ge4$ we have $L(m)\le D(m)<4-3/m$.
2. $D(4)=L(4)=29/9$ and $D(6)=L(6)=547/157$.

Together with [5]: for $m\ge3$ the best guarantee $D(m)$ equals $4-3/m$ if and only if $m$ is odd.

Three further points have a different status, and we keep them apart from the theorem.

- **Computed.** $D(8)=L(8)=3019/835$ and $D(10)=L(10)=5153/1395$. This is a computer search over all tournaments with 8 and 10 vertices, with exact certificates (Section 8). It is not checked in Lean. A separate AI session repeated the case $m=8$ with its own programs. The case $m=10$ has been run again only with the programs of this study.
- **Written proof only.** A rule that sees only who wins each pairwise majority vote cannot do better than $4-3/m$ if $m\ge6$ leaves the remainder $2$ on division by $4$ (Section 9). It is not checked in Lean.
- **Open question.** Is $D(m)=L(m)$ for every even $m\ge4$? For $m\ge12$ we know only Part 1, which leaves an interval of length less than $3/(5(m-1)^2)$.

| Candidates $m$ | 4 | 6 | 8 | 10 | 12 |
|---|---|---|---|---|---|
| Lower bound in [5] | $3$ | $3.4$ | $3.5714\ldots$ | $3.6666\ldots$ | $3.7272\ldots$ |
| $L(m)$ | $3.2222\ldots$ | $3.4840\ldots$ | $3.6155\ldots$ | $3.6939\ldots$ | $3.7457\ldots$ |
| $4-3/m$ | $3.25$ | $3.5$ | $3.625$ | $3.7$ | $3.75$ |

For $m=2$ the best guarantee is $3$ [5], which is not of this form.

## 3. A worked example

Four candidates $A,A',B,C$ and five voters with the rankings
$$
A'ABC,\quad BCAA',\quad CAA'B,\quad CAA'B,\quad ABCA'.
$$
In the pairwise votes $A$ beats $A'$ and $B$; $A'$ beats $B$; $B$ beats $C$; and $C$ beats $A$ and $A'$. So $A'$ is a "shadow" of $A$: it has the same results against $B$ and $C$, and it loses to $A$.

For each candidate there is a consistent metric in which this candidate is best with median cost $1$ and the others have the median costs in the table. (Section 5 constructs them.)

| Best candidate | cost of $A$ | cost of $A'$ | cost of $B$ | cost of $C$ | weight |
|---|---|---|---|---|---|
| $A$ | 1 | 7 | 5 | 3 | $1/9$ |
| $A'$ | 3 | 1 | 5 | 3 | $3/9$ |
| $B$ | 3 | 3 | 1 | 5 | $3/9$ |
| $C$ | 5 | 5 | 3 | 1 | $2/9$ |

With the weights in the last column, each of the four cost columns has the average $29/9$. For example, column $A$ gives $(1\cdot1+3\cdot3+3\cdot3+2\cdot5)/9=29/9$. So for every lottery the weighted average of its four expected costs is $29/9$, and in one of the four rows the expected cost is at least $29/9$ times the best.

On the other hand, the numbers in the table are also upper bounds for these ballots (Section 4). The lottery with probabilities $3/9,1/9,2/9,3/9$ for $A,A',B,C$ costs exactly $29/9$ in each row. For example, the first row gives $(3\cdot1+1\cdot7+2\cdot5+3\cdot3)/9=29/9$. So for these ballots $29/9$ is the best possible.

Here is one of the metrics, for the best candidate $A$. The first two voters are far from everybody. The third smallest number in each column is the median cost.

| Voter | $A$ | $A'$ | $B$ | $C$ |
|---|---|---|---|---|
| $A'ABC$ | 13 | 13 | 13 | 13 |
| $BCAA'$ | 13 | 13 | 13 | 13 |
| $CAA'B$ | 1 | 5 | 5 | 1 |
| $CAA'B$ | 1 | 5 | 5 | 1 |
| $ABCA'$ | 1 | 7 | 3 | 3 |

## 4. Two tools

Write $a\to b$ ("$a$ beats $b$") if more voters rank $a$ above $b$ than the other way round. If there is a tie, choose one direction arbitrarily. This gives a **tournament** $T$: for $a\ne b$ exactly one of $a\to b$, $b\to a$ holds. If $a\to b$, then at least half of the voters rank $a$ above $b$. For a digraph $G$ let $\mathrm{dist}_G(a,o)$ be the number of arrows on a shortest path from $a$ to $o$, and $\infty$ if there is none.

**Costs from above.** *Fix a consistent metric and a candidate $o$. Let $Q$ be the set of voters with $d(v,o)\le\mathrm{med}(o)$. Let $G_Q$ be the digraph with an arrow from $a$ to $b$ if some voter in $Q$ ranks $a$ above $b$. Then*
$$
\mathrm{med}(a)\le\bigl(1+2\,\mathrm{dist}_{G_Q}(a,o)\bigr)\,\mathrm{med}(o).
$$
*The set $Q$ contains more than half of the voters, and $G_Q$ contains all arrows of $T$. So the bound also holds with $\mathrm{dist}_T$.*

Proof. Let $r=\mathrm{med}(o)$. Suppose that $d(v,b)\le kr$ for all $v\in Q$ and that $w\in Q$ ranks $a$ above $b$. Then for all $v\in Q$
$$
d(v,a)\le d(v,o)+d(w,o)+d(w,a)\le r+r+d(w,b)\le(k+2)r.
$$
Start with $b=o$, $k=1$ and walk back along a shortest path. In the end all voters in $Q$ are within $(1+2\ell)r$ of $a$, where $\ell$ is the length of the path. If $a\to b$ in $T$, then at least half of the voters rank $a$ above $b$, so one of them is in $Q$. $\square$

For the tournament this is known: see [5, Step 1] and, for the total distance, [4, Proposition 1]. The version with $G_Q$ uses more of the ballots. It is needed below.

**Layers.** Let $o$ be a candidate. A **layering** around $o$ is a function $h$ from the candidates to $0,1,2,\dots$ with $h(o)=0$ and $h(c)>0$ for $c\ne o$. A ranking **fits** $h$ if it has $b$ above $c$ whenever $h(c)\ge h(b)+2$.

**Costs from below.** *Let $Q$ be a set of exactly $\lfloor n/2\rfloor+1$ voters whose rankings fit $h$. Suppose that for every candidate $c$ some voter in $Q$ ranks $c$ below all candidates $c'$ with $h(c')<h(c)$. Then there is a consistent metric with $\mathrm{med}(c)=1+2h(c)$ for all $c$.*

Proof. Let $M=1+2\sum_ch(c)$. For $v\notin Q$ put $d(v,c)=M$ for all $c$. For $v\in Q$ let $d(v,c)$ be the smallest of the numbers $2h(c')+1$, where $c'$ is $c$ or a candidate that $v$ ranks below $c$. These numbers do not decrease along the ranking of $v$. For $v\in Q$ we have $1\le d(v,c)\le2h(c)+1$. Moreover $d(v,c)\ge2h(c)-1$, because $v$ fits $h$, so nobody below $c$ has a layer smaller than $h(c)-1$.

Now the inequality $d(v,a)\le d(v,b)+d(w,b)+d(w,a)$. If $v$ or $w$ is not in $Q$, the right side contains a term $M$, and all distances are at most $M$. If both are in $Q$, the right side is at least $1+1+2h(a)-1=2h(a)+1\ge d(v,a)$.

Finally the median. All voters in $Q$ are within $2h(c)+1$ of $c$. The voter given by the assumption has distance exactly $2h(c)+1$, and the voters outside $Q$ have distance $M\ge2h(c)+1$. So fewer than $\lfloor n/2\rfloor+1$ voters are closer than $2h(c)+1$, and the median cost is $2h(c)+1$. $\square$

## 5. The lower bound for every even number of candidates

Let $m=2k+2$ with $k\ge1$. The candidates are $0,1,\dots,2k$ and a shadow $s$ of candidate $0$. Let $C_x$ be the cyclic ranking $x,x+1,\dots,2k,0,s,1,\dots,x-1$, with $s$ directly after $0$. There are $n=4k+1$ voters:

- one voter $F$ with the ranking $s,0,1,\dots,2k$;
- one voter with the ranking $C_x$ for each $x=1,\dots,2k$, and $k$ more voters with the ranking $C_{k+1}$;
- $k$ voters $E$ with the ranking $0,1,\dots,2k,s$.

For $k=1$ this is the example of Section 3 with $A=0$, $A'=s$, $B=1$, $C=2$.

**The layerings.** For $x,c\in\{0,\dots,2k\}$ let $\mathrm{pos}(x,c)\in\{0,\dots,2k\}$ be the remainder of $c-x$ modulo $2k+1$. Define $h_o$ as follows.

- $1\le o\le2k$: $h_o(o)=0$; $h_o(c)=2$ if $1\le\mathrm{pos}(o,c)\le k$; $h_o(c)=1$ if $\mathrm{pos}(o,c)>k$; and $h_o(s)=h_o(0)$.
- $o=0$: $h_o(0)=0$; $h_o(c)=2$ for $1\le c\le k$; $h_o(c)=1$ for $k<c\le2k$; and $h_o(s)=3$.
- $o=s$: $h_o(s)=0$; $h_o(0)=1$; $h_o(c)=2$ for $1\le c\le k$; $h_o(c)=1$ for $k<c\le2k$.

**The voters near $o$.** The following sets $Q_o$ have exactly $2k+1=\lfloor n/2\rfloor+1$ members, and all of them fit $h_o$. Here $F$ counts as $C_0$.

- $1\le o\le k$: one voter for each $C_x$ with $\mathrm{pos}(x,o)\le k$, and all voters $E$.
- $k<o\le2k$: one voter for each $C_x$ with $\mathrm{pos}(x,o)\le k$, and the $k$ additional voters $C_{k+1}$.
- $o=0$: the $k+1$ voters $C_{k+1}$ and all voters $E$.
- $o=s$: the voter $F$, the voters $C_{k+2},\dots,C_{2k}$, and the $k+1$ voters $C_{k+1}$.

The second condition of the lower tool also holds. The candidates in layer $1$ are below $o$ in $C_o$ (if $1\le o\le2k$), in $E$ (if $o=0$) and in $F$ (if $o=s$). The candidates in layer $2$ are below the layers $0$ and $1$ in $C_{o-k}$ (if $1\le o\le2k$, with $F$ for $o=k$ and with the index taken modulo $2k+1$) and in $C_{k+1}$ (if $o=0$ or $o=s$). Layer $3$ occurs only for $o=0$. It contains only $s$, which is last in $E$.

So for every $o$ there is a consistent metric with $\mathrm{med}(o)=1$ and $\mathrm{med}(c)=1+2h_o(c)$ for all $c$.

**The weights.** Let $A=4^k$ and $a=2(5A+1)$. Put
$$
\begin{aligned}
w_s&=6(2A+1),&w_i&=a+3\cdot4^i\quad(1\le i\le k),\\
w_0&=2(2A+1),&w_{k+1+t}&=a-6\cdot4^t\quad(0\le t<k).
\end{aligned}
$$
All weights are positive. Their sum is $W=2(2k+1)(5A+1)+4(2A+1)$.

**Claim.** *$\sum_ow_o\,(1+2h_o(c))=4W-6(5A+1)$ for every candidate $c$.*

The claim gives the lower bound. For every lottery the weighted average over $o$ of its expected median cost is $4-6(5A+1)/W$. This number is $L(m)$, because $2^{m-1}=2A$ and
$$
\frac{W}{5A+1}=2(m-1)+\frac{4(2A+1)}{5A+1}=2\,(m-1+e_m).
$$
So for some $o$ the expected cost is at least $L(m)=L(m)\,\mathrm{med}(o)$, and $D(m)\ge L(m)$.

*Proof of the claim.* Put $S_o(c)=3-2h_o(c)$. The claim says $\sum_ow_oS_o(c)=6(5A+1)=30A+6$. We have $S_o(o)=3$, $S_0(s)=-3$ and $S_s(0)=1$. In all other cases $S_o(c)$ is $1$ if $c$ beats $o$ and $-1$ if $o$ beats $c$. Here candidate $c\le2k$ beats the next $k$ candidates in cyclic order, and $s$ has the same results as $0$. Let $W_0=w_0+w_s=8(2A+1)$.

**Case $c=0$ or $c=s$.** The pair $0,s$ contributes $3w_0+w_s=12(2A+1)$ for $c=0$ and $3w_s-3w_0=12(2A+1)$ for $c=s$. The other candidates contribute
$$
\sum_{i=1}^kw_i-\sum_{t=0}^{k-1}w_{k+1+t}=3\sum_{i=1}^k4^i+6\sum_{t=0}^{k-1}4^t=6A-6.
$$
The total is $30A+6$.

**Case $1\le c\le k$.** The candidate $c$ beats $c+1,\dots,c+k$. It loses to $1,\dots,c-1$, to $0$ and $s$, and to $c+k+1,\dots,2k$. The sum is
$$
3w_c+a-W_0+3\sum_{i=c+1}^k4^i-6\sum_{t=0}^{c-1}4^t-3\sum_{i=1}^{c-1}4^i+6\sum_{t=c}^{k-1}4^t .
$$
With the geometric sums this is $4a-W_0+9\cdot4^c+(4A-4\cdot4^c)-2(4^c-1)-(4^c-4)+2(A-4^c)$. The multiples of $4^c$ cancel, and $4a-W_0+6A+6=30A+6$ remains.

**Case $c=k+1+t$ with $0\le t<k$.** The candidate $c$ beats $c+1,\dots,2k$, then $0$ and $s$, then $1,\dots,t$. It loses to $k+1,\dots,c-1$ and to $t+1,\dots,k$. The sum is
$$
3w_c+W_0-a-6\sum_{j=t+1}^{k-1}4^j+3\sum_{i=1}^t4^i+6\sum_{j=0}^{t-1}4^j-3\sum_{i=t+1}^k4^i .
$$
This is $2a+W_0-18\cdot4^t-(2A-8\cdot4^t)+(4\cdot4^t-4)+(2\cdot4^t-2)-(4A-4\cdot4^t)$. Again the multiples of $4^t$ cancel, and $2a+W_0-6A-6=30A+6$ remains. $\square$

## 6. The rules for four and for six candidates

**Four candidates.** We use the upper tool with the tournament $T$. Up to renaming there are four tournaments with four candidates.

- In two of them some candidate beats all others. Elect this candidate. The cost is at most $3$ times the best.
- In the third, three candidates beat each other in a cycle and all of them beat the fourth. Draw one of the three with equal probabilities. If one of the three is best, the expected cost is at most $(1+3+5)/3=3$ times the best. If the fourth is best, it is at most $3$ times the best.
- The fourth is the tournament of Section 3: $A\to A'$, $A\to B$, $A'\to B$, $B\to C$, $C\to A$, $C\to A'$. The table in Section 3 contains the upper bounds from the tool, and the lottery given there has the expected cost $29/9$ in every row.

So $D(4)\le29/9$. This bound is already in [5].

**Six candidates.** There are 56 tournaments with six candidates, up to renaming. For 55 of them some lottery satisfies
$$
\sum_cp_c\bigl(1+2\,\mathrm{dist}_T(c,o)\bigr)\le\frac{547}{157}\qquad\text{for all }o .
$$
This is a finite check with explicit lotteries. Lean carries it out.

The last tournament $X$ consists of three pairs $u_x,a_x$, where $x$ is taken modulo $3$. We have $u_x\to a_x$, and both members of pair $x$ beat both members of pair $x+1$. With the bounds from $X$ alone no lottery is better than $7/2=4-3/6$ (Section 9). The ballots contain more information. Suppose that the upper tool gives nothing better than $\mathrm{dist}_X$ for the best candidate $o$ and the set $Q$. Then every voter in $Q$ satisfies the following condition.

- For $o=u_x$: the candidate $u_x$ is ranked above $a_x$, $u_{x+1}$, $a_{x+1}$, and both $u_{x-1}$ and $a_{x-1}$ are ranked above $a_x$.
- For $o=a_x$: the candidate $a_x$ is ranked above $u_{x+1}$ and $a_{x+1}$.

*One ranking satisfies at most three of these six conditions.* Suppose that it satisfies both conditions for some $x$. Then $u_{x-1},a_{x-1}$ are above $a_x$, and $a_x$ is above $u_{x+1},a_{x+1}$. Each of the two conditions for $x+1$ would put a member of pair $x+1$ above the pair $x+2=x-1$, which is impossible. The condition for $u_{x-1}$ would put the pair $x-2=x+1$ above $a_{x-1}$, which is impossible, because $a_{x-1}$ is above $a_x$ and $a_x$ is above the pair $x+1$. So at most the condition for $a_{x-1}$ can be added. If no $x$ has both conditions, there is at most one condition for each $x$.

So the six conditions are satisfied by at most half of the voters on average, and some condition is satisfied by at most half of all voters. Every $Q$ contains more than half of the voters, so it contains a voter who violates this condition. For this $o$ some candidate then has a shorter path to $o$. By the symmetry of $X$ we may assume that the condition for $u_0$ or the condition for $a_0$ fails. Play the following lottery on $(u_0,a_0,u_1,a_1,u_2,a_2)$.

- If the condition for $u_0$ fails: $(42,21,51,17,48,16)/195$. The expected cost is at most $679/195=3.482\ldots$ times the best.
- If the condition for $a_0$ fails: $(19,4,21,7,18,6)/75$. The expected cost is at most $259/75=3.453\ldots$ times the best.

Both numbers are smaller than $547/157=3.484\ldots$. With Section 5 this proves $D(6)=547/157$. $\square$

## 7. The strict upper bound for every even number of candidates

The proof has two parts. The first is the key lemma of [5]. We repeat its proof, because we need to know when it is an equality. The second shows that equality is impossible for even $m$.

### 7.1 The key lemma

Let $T$ be a tournament on $y\ge3$ candidates. Say that $u$ **covers** $a$ if $u\to a$ and $u$ beats everybody whom $a$ beats. Covering is transitive, and nobody covers itself. A candidate is **uncovered** if nobody covers it. Every covered candidate is covered by an uncovered one. Put
$$
S(a,b)=\begin{cases}3&a=b,\\1&a\to b,\\-3&b\text{ covers }a,\\-1&\text{otherwise.}\end{cases}
$$
In the last case $b\to a$, and there is a path of two arrows from $a$ to $b$. Call $a$ **reaching** if it has a path of three arrows to everybody who covers it. For a reaching $a$ we have $S(a,b)\le3-2\,\mathrm{dist}_T(a,b)$ for all $b$.

Two facts:

- (i) If $u$ covers $a$ and $x\ne a,u$, then $S(x,u)\le S(x,a)$. If $x\to u$, then $x\to a$, and both values are $1$. If $u\to x$, then $S(x,u)\le-1$, and the only possible failure is $S(x,u)=-1$ and $S(x,a)=-3$. But if $a$ covers $x$, then $u$ covers $x$.
- (ii) If $a\ne b$ and neither covers the other, then $S(a,b)+S(b,a)=0$.

**Key lemma.** *For every probability vector $q$ on the candidates some reaching $a$ satisfies $\sum_bq_bS(a,b)\ge3/y$.*

Proof. If some candidate beats everybody else, take this one. All its values are at least $1\ge3/y$. Otherwise put $t=1/y$. We split the candidates into groups and choose a map $\tau$ on each group. Let $W$ be the set of candidates that are left. It always contains everybody who covers a member of $W$. If $W$ is not empty, it contains an uncovered candidate $u$. Let $C(u)$ be the set of members of $W$ that are covered by $u$. For a group $G$ let $w=\sum_{b\in G}q_b$ and $\Sigma_G=\sum_{a,b\in G}q_aq_bS(\tau(a),b)$.

- **Star.** If $C(u)$ does not have exactly one member, let $G$ consist of $u$ and $C(u)$, and let $\tau=u$ on $G$. If $C(u)$ is empty, then $\Sigma_G=3q_u^2\ge6tq_u-3t^2$. Otherwise $G$ has at least three members and $\Sigma_G=w(w+2q_u)\ge w^2\ge6tw-9t^2$.
- **Pair.** If $C(u)=\{a\}$ and only $u$ covers $a$, let $G=\{u,a\}$. If $q_a\le3q_u$, let $\tau=u$ on $G$. Then $\Sigma_G=w(3q_u+q_a)\ge\frac32w^2$. If $q_a>3q_u$, let $\tau(u)=u$ and $\tau(a)=a$. Then $\Sigma_G=3q_u^2+3q_a^2-2q_uq_a=\frac32w^2+\frac12(q_a-3q_u)(3q_a-q_u)\ge\frac32w^2$. In both cases $\Sigma_G\ge6tw-6t^2$.
- **Triple.** Otherwise $C(u)=\{a\}$ and $a$ is covered by another candidate. Then $a$ is also covered by an uncovered $z\ne u$: if all other coverers of $a$ were covered, an uncovered coverer of one of them would cover $a$, so it would be $u$, and $C(u)$ would have a second member. If $C(z)$ does not have exactly one member, use the star of $z$. If $C(z)=\{a\}$, choose the names so that $u\to z$, let $G=\{u,z,a\}$, and let $\tau(u)=\tau(a)=u$, $\tau(z)=z$. Then $\Sigma_G=w^2+q_u^2+q_z^2+(q_u-q_z)^2+2q_uq_a\ge w^2\ge6tw-9t^2$.

In every case $\Sigma_G\ge6tw-3t^2|G|$, where $|G|$ is the number of members of $G$. Everybody in $W$ who is covered by a member of $G$ is in $G$. So we can remove $G$ and go on until nobody is left.

Every $\tau(b)$ is uncovered, or $\tau(b)=b$ and $b$ is covered by exactly one candidate, its partner in a pair. In both cases $\tau(b)$ is reaching. This is clear for uncovered candidates. If only $u$ covers $a$, take somebody $z$ who beats $u$. Then $z\to a$, because $a\to z$ would give $u\to z$. Since $z$ does not cover $a$, there is a path $a\to z'\to z\to u$.

Let $a\in G$ and let $b$ be removed later. Then neither of $\tau(a),\tau(b)$ covers the other. If $\tau(a)$ covered $\tau(b)$, then $\tau(b)=b$, and $b$ would have been removed with $G$. If $\tau(b)$ covered $\tau(a)$, then $\tau(a)=a$ and $\tau(b)$ is the only coverer of $a$, which is in $G$. By (i), used twice, and (ii),
$$
S(\tau(a),b)+S(\tau(b),a)\ge S(\tau(a),\tau(b))+S(\tau(b),\tau(a))=0 .
$$
Adding everything up,
$$
\sum_aq_a\sum_bq_bS(\tau(a),b)\ \ge\ \sum_G\Sigma_G\ \ge\ \sum_b(6tq_b-3t^2)=3t=\frac3y .
$$
The left side is an average with weights $q_a$. So $\sum_bq_bS(\tau(a),b)\ge3/y$ for some $a$. $\square$

### 7.2 The game

Now let $m\ge4$ be even and $t=1/m$. Fix the rankings and let $T$ be the tournament of Section 4. Consider this game. The first player picks a candidate $a$. The second player picks a candidate $o$ and a set $Q$ of more than half of the voters. The first player receives
$$
g(a;o,Q)=3-2\,\mathrm{dist}_{G_Q}(a,o)\ \ge\ 3-2\,\mathrm{dist}_T(a,o).
$$
If a lottery guarantees the payoff $x$ in this game, then by the upper tool it has median distortion at most $4-x$. The game depends only on the set of pairs $(o,G_Q)$. For fixed $m$ there are only finitely many possible sets of this kind. So it is enough to show that *the value of each such game is larger than $3t$*. Then the smallest of these values gives a bound for $D(m)$ below $4-3/m$.

Suppose that the value of some game is at most $3t$.

**Step A. $T$ is strongly connected.** Otherwise let $X$ be the set of candidates from whom everybody can be reached. Everybody in $X$ beats everybody outside $X$, and $X$ is not the whole set. The set $X$ has one member or at least three. If it has one member, this candidate beats all others and has payoff at least $1>3t$. If it has $x\ge3$ members, the key lemma for $T$ restricted to $X$ and the minimax theorem give a lottery on $X$ with payoff at least $3/x>3t$ against every $o$ in $X$. Against $o$ outside $X$ its payoff is at least $1$. Both contradict the assumption.

**Step B. The second player needs all candidates.** Now all payoffs are finite. Take an optimal mixed strategy of the second player. Let $q_o$ be the probability that it picks $o$. Then $\sum_bq_b(3-2\,\mathrm{dist}_T(a,b))\le3t$ for every $a$. Let $Y$ be the set of all $b$ with $q_b>0$, and let $y$ be its size. If $y\ge3$, the key lemma for $T$ restricted to $Y$ gives an $a\in Y$ with $\sum_bq_b(3-2\,\mathrm{dist}_T(a,b))\ge3/y$. So $3/y\le3/m$ and $y=m$. If $y\le2$, one member of $Y$ has payoff at least $1$ against $q$, a contradiction. Hence all $q_b$ are positive.

**Step C. Equality in the key lemma.** Nobody beats everybody, by Step A. All $\tau(a)$ are reaching, so $\sum_bq_bS(\tau(a),b)\le3t$ for all $a$. The proof of the key lemma shows that the average of these sums is at least $3t$. So all inequalities there are equalities. Since all $q_b$ are positive, we get the following.

- There is no star with three or more members, because then $\Sigma_G=w^2+2q_uw>w^2$. There is no triple, because the difference to $w^2$ is positive.
- There is no pair with $q_a>3q_u$, because then $(q_a-3q_u)(3q_a-q_u)>0$. A pair with $q_a\le3q_u$ has $w=2t$ and $3q_u+q_a=\frac32w$, so $q_u=t/2$ and $q_a=3t/2$. A star with one member has $q_u=t$.
- $S(\tau(a),b)+S(\tau(b),a)=0$ for $a,b$ in different groups.
- $\sum_bq_bS(\tau(a),b)=3t$ for every $a$.

So all groups are single candidates or pairs $\{u,a\}$ in which $u$ covers $a$. Call $u$ the **head** of its group. The map $\tau$ sends every member to the head. All heads are uncovered.

**Step D. All groups are pairs.** Let $u,u'$ be the heads of two groups $G,G'$, and let $a\in G$. The third fact for $a$ and $u'$ says $S(u,u')+S(u',a)=0$. With (ii) we get $S(u',a)=S(u',u)$. This value is $1$ or $-1$, so $u'\to a$ if and only if $u'\to u$. Suppose that $u\to u'$. Then all of $G$ beats $u'$. Exchanging the roles of the two groups, $u$ beats all of $G'$. If $u'$ covers $b\in G'$ and $a\in G$, then $b\to a$ would give $u'\to a$, which is false. So all of $G$ beats all of $G'$.

The sum $\sum_bq_bS(u,b)$ over the group of $u$ is $3t$, both for a single candidate ($3\cdot t$) and for a pair ($3\cdot\frac t2+1\cdot\frac{3t}2$). By the fourth fact the sum over the other groups is $0$. A group with $s$ members has total weight $st$. So the groups that $G$ beats have as many members together as the groups that beat $G$. Hence $m$ minus the size of $G$ is even. Since $m$ is even, every group is a pair.

So there are $g=m/2$ pairs, and they form a tournament $R$ in which every pair beats as many pairs as it loses to. In particular $g$ is odd. *If $m$ is divisible by $4$, this is a contradiction, and the proof is complete.* Otherwise $g\ge3$. Write the pairs as $u_x,a_x$, where $x$ runs through the vertices of $R$ and $u_x$ covers $a_x$.

**Step E. The ballots.** The lottery $p$ with $p(u_x)=\frac3{4g}$ and $p(a_x)=\frac1{4g}$ satisfies $\sum_ap_aS(a,o)=\frac6{4g}=3t$ for every $o$. Inside the pair of $o$ the sum is $\frac{9-3}{4g}$ for $o=u_x$ and $\frac{3+3}{4g}$ for $o=a_x$. The other pairs cancel, because $S=\pm1$ there and $R$ is balanced. In this tournament $S(a,o)=3-2\,\mathrm{dist}_T(a,o)$ for all $a,o$. Both facts follow from Step F (1) below. Against the optimal strategy of the second player $p$ gains at most $3t$. Since $g(a;o,Q)\ge S(a,o)$ and all $p_a$ are positive, $g(a;o,Q)=S(a,o)$ for every $a$ and every pair $(o,Q)$ that the strategy uses. By Step B every $o$ is used with some $Q$. For this $Q$ the distances to $o$ in $G_Q$ are the same as in $T$. So every ranking in $Q$ fits the layering $h_o(c)=\mathrm{dist}_T(c,o)$. If a voter in $Q$ ranked $c$ above $b$ although $h_o(c)\ge h_o(b)+2$, then $c$ would have a shorter path.

Hence each of the $m$ layerings $h_o$ is fitted by more than half of the voters. So some voter fits more than $m/2=g$ of them.

**Step F. One ranking fits at most $g$ of the layerings $h_o$.** This contradicts Step E and completes the proof. Let $\mathrm{Out}(x)$ be the set of pairs that $x$ beats, and $\mathrm{In}(x)$ the set of pairs that beat $x$.

(1) For $y\in\mathrm{Out}(x)$ there is a $z\in\mathrm{Out}(y)$ with $z\in\mathrm{In}(x)$. Otherwise $\mathrm{Out}(y)$ would be contained in $\mathrm{Out}(x)$ without $y$, but both sets $\mathrm{Out}$ have $(g-1)/2$ members. So the distance to $u_x$ is $1$ from the pairs in $\mathrm{In}(x)$, $2$ from the pairs in $\mathrm{Out}(x)$ and $3$ from $a_x$. The distance to $a_x$ is $1$ from $u_x$ and from the pairs in $\mathrm{In}(x)$, and $2$ from the pairs in $\mathrm{Out}(x)$. In a ranking that fits $h_o$ for $o=u_x$, the candidate $u_x$ is above $a_x$ and above the pairs in $\mathrm{Out}(x)$, and the pairs in $\mathrm{In}(x)$ are above $a_x$. In a ranking that fits $h_o$ for $o=a_x$, the candidate $a_x$ is above the pairs in $\mathrm{Out}(x)$.

(2) Suppose that a ranking fits the layerings of both $u_x$ and $a_x$, and also the layering of a member $b$ of a pair $y\in\mathrm{Out}(x)$. Take $z$ as in (1). Then $b$ is above the pair $z$, the pair $z$ is above $a_x$, and $a_x$ is above $b$. This is impossible.

(3) So if both layerings of $x$ are fitted, no layering of a pair in $\mathrm{Out}(x)$ is fitted. There is at most one such $x$, because of two such pairs one would beat the other. If there is one, the number of fitted layerings is at most $2+(g-1)-\frac{g-1}2=2+\frac{g-1}2\le g$, because $g\ge3$. If there is none, each of the $g$ pairs has at most one fitted layering. $\square$

This proof gives no formula for the improvement. It shows that for each even $m\ge4$ some number below $4-3/m$ works for all elections with $m$ candidates.

## 8. Eight and ten candidates: a computation

This section describes a computer calculation. It is not part of the Lean proof. The programs are in the folder `tests`.

For a given tournament the best bound from the upper tool is found by a linear program. The program only proposes a lottery. The lottery is then rounded to rational numbers, and all inequalities are checked in exact arithmetic.

- $m=8$. There are 6880 tournaments up to renaming. For all but one of them some lottery gives a bound of at most $L(8)$.
- $m=10$. There are 9733056 tournaments up to renaming. For all but three of them some lottery gives a bound of at most $L(10)$. The program does not list them up to renaming. It adds a vertex with the largest number of wins to each of the 191536 tournaments with nine vertices in all possible ways. Every tournament with ten vertices arises in this way.

For the four exceptional tournaments the bounds from the tournament alone give the values $3.6190\ldots$ for $m=8$, and $3.7$, $3.6952\ldots$ and $3.6943\ldots$ for $m=10$. There the argument for six candidates helps. The program finds rational weights for the layerings $\mathrm{dist}_T(\cdot,o)$ such that the layerings that one ranking can fit have a total weight of at most $4/9$ for $m=8$, and of at most $9/25$, $4/9$ and $9/22$ for $m=10$. All these numbers are smaller than $1/2$. So one of the layerings with positive weight is not fitted by a majority of the voters, and for this $o$ some candidate has a shorter path. The program goes through all cases. Each case ends with a lottery whose bound is smaller than $L(m)$.

With Section 5 this gives $D(8)=L(8)$ and $D(10)=L(10)$, if the programs are correct. The value for $m=8$ was confirmed by a separate AI session that had not seen our programs or this text. The value for $m=10$ rests on our programs alone.

## 9. Rules that see only the majority tournament

This section is a written proof. It is not checked in Lean.

**Proposition.** *Let $m\ge6$ leave the remainder $2$ on division by $4$. Suppose that a randomized rule depends only on who wins each pairwise majority vote. Then its median distortion is at least $4-3/m$. The rule from the key lemma attains this value.*

By Part 1 of the theorem, a rule with the best guarantee for these $m$ must use more of the ballots than the majority relation. The rule of [1] for the median and the rule of [5] use only the majority relation.

*Proof.* The key lemma with $y=m$ and the minimax theorem give a lottery that depends only on $T$ and has median distortion at most $4-3/m$. This is the result of [5].

For the other direction let $m=2g$ with $g=2k+1\ge3$. The candidates are $u_x,a_x$, where $x$ is taken modulo $g$. Let $T$ be the tournament in which $u_x\to a_x$ and pair $x$ beats the pairs $x+1,\dots,x+k$. For each candidate $o$ we give $g$ rankings with the majority tournament $T$, and a set $Q$ of $k+1=\lfloor g/2\rfloor+1$ voters as in the lower tool, for the layering $h_o(c)=\mathrm{dist}_T(c,o)$.

Start with one voter for each $i$ modulo $g$, who ranks the pairs in the order $i,i+1,\dots,i+g-1$, with $u$ directly above $a$ in each pair. Let $Q$ consist of the voters $x,x-1,\dots,x-k$. All of them rank the pair $x$ above the pairs $x+1,\dots,x+k$.

- $o=a_x$. Exchange $u_x$ and $a_x$ in the ranking of voter $x$. The majority tournament does not change. In every ranking of $Q$ the candidate $a_x$ is above the pairs that $x$ beats, so these rankings fit $h_o$. Layer $1$ consists of $u_x$ and the pairs that beat $x$. It is below $a_x$ for voter $x$. Layer $2$ is last for voter $x-k$.
- $o=u_x$. The voters $x,x-1,\dots,x-k+1$ move $a_x$ to the bottom. The $k$ voters outside $Q$ move $a_x$ to the top. Voter $x-k$ changes nothing. Now $a_x$ is above the pairs $x+1,\dots,x+k$ for voter $x-k$ and the $k$ voters outside $Q$. These are $k+1$ votes, a majority. And $a_x$ is below $u_x$ and below the pairs that beat $x$ for all $k+1$ voters in $Q$. So the majority tournament is again $T$. In every ranking of $Q$ the candidate $u_x$ is above the pairs that $x$ beats and above $a_x$, and the pairs that beat $x$ are above $a_x$. So these rankings fit $h_o$. Layer $1$ is below $u_x$ for voter $x$. Layer $2$ is below the layers $0$ and $1$ for voter $x-k$. Layer $3$ consists of $a_x$, which is last for voter $x$.

The rule uses the same lottery for all these elections, because they have the same majority tournament. Choose $o$ at random: each $u_x$ with probability $\frac1{4g}$ and each $a_x$ with probability $\frac3{4g}$. The average median cost of $u_x$ is
$$
\frac1g\Bigl(\frac14\cdot1+\frac34\cdot3+k\cdot3+k\cdot5\Bigr),
$$
and that of $a_x$ is
$$
\frac1g\Bigl(\frac14\cdot7+\frac34\cdot1+k\cdot3+k\cdot5\Bigr).
$$
Both are equal to $(8k+\frac52)/g=4-\frac3{2g}=4-\frac3m$. So for some $o$ the lottery has expected cost at least $4-3/m$, while $\mathrm{med}(o)=1$. $\square$

## 10. What Lean checks

The Lean 4 proof uses Mathlib and nothing else. It repeats the parts of [5] that it needs. It covers the following statements. The theorem table of this study gives the lines.

- Part 1 of the theorem for every even $m\ge4$, all finite nonempty sets of voters and all rankings without ties: every $D$ that can be guaranteed is at least $L(m)$, and some $D<4-3/m$ can be guaranteed.
- Part 2: $29/9$ and $547/157$ are the least numbers that can be guaranteed for four and six candidates. The finite checks are done by the kernel of Lean.
- For $m\ge3$ the number $4-3/m$ is the least number that can be guaranteed if and only if $m$ is odd. This includes a proof of the result of [5] for odd $m$.
- $L(m)$ lies strictly between $4-3/(m-1)$ and $4-3/m$.
- The key lemma for every tournament with at least three candidates.
- As a check of the definitions: every assignment of distances has median costs.

The following is **not** checked in Lean: the values for eight and ten candidates (Section 8), the proposition of Section 9, the existence of the least number $D(m)$ for even $m\ge8$, the bounds for $e_m$ and the length of the interval in Section 2, the example of Section 3, and the comparison with other papers. A small program checks the example, the constructions of Section 5 for $m\le14$, the lotteries of Section 6 and the constructions of Section 9 for $m=6,10,14,18$ in exact arithmetic.

## 11. Prior work and credit

The question, the lower bound $4-3/m$ for odd $m$ and the upper bound $4-1/m$ are due to Kizilkaya, Kalayci, Kempe and Micha [1]. The definitions are older. According to [1], the median cost was already studied in this setting by Anshelevich, Bhardwaj, Elkind, Postl and Skowron [3].

The bound $D(m)\le4-3/m$, its key lemma, the bound $D(4)\le29/9$ and the lower bound $4-3/(m-1)$ for even $m$ are in OAMD-2026-0039 [5]. That study was also prepared by Claude Opus 5.6.

Frank and Lederer [4] study the total distance in place of the median, for rules that use only the majority relation. They bound costs by path lengths in the majority relation [4, Proposition 1], and the best such rule makes the largest expected cost of this kind as small as possible [4, Remark 2]. They prove that every such rule has distortion at least $4-3/m$ for odd $m$ and at least $4-3/(m-1)$ for even $m$ [4, Theorem 1]. For even $m$ they add a candidate who loses to everybody. By computer they found that $4-3/m$ is attained for odd $m\le9$ [4, Remark 2]. For the median and rules that use only the majority relation, [1, Corollary 5] already has the lower bound $4-3/m$ when $m$ is a power of $3$. Our Section 9 is a statement of this type for other $m$, with a different tournament. By [4, Proposition 1(2)] the same tournament gives the bound $4-3/m$ for the total distance too, for $m=6,10,14,\dots$ and every rule that uses only the majority relation. We read Section 3 of [4] and the proof of Theorem 1 in its appendix, after we had written Section 9.

Randomized rules for the median, with the bounds $3$ and $4$, go back to Anshelevich and Postl [2]. We know [2] and earlier work on path bounds [3] only through [1], [4] and [5].

The tournament with a shadow candidate in Section 5 already occurs in [1, Section 4]. There one vertex of a cyclic digraph is replaced by a pair $c_0\to c^*$, and [1, Lemma 7] gives an election and a metric in which $c^*$ has cost $1$, $c_0$ has cost $3$, and the other candidates have the costs $5$ and $3$. If the parameter $\lfloor1/(1-\alpha)\rfloor$ of [1] is $2$ and all other vertices stay single, these are our tournament and our costs for the case that the shadow is the best candidate. In [1] the construction is used only when this parameter is at least $3$, and only against the lotteries of [1]. What we add is: the lower bound $L(m)$ for every rule, which needs a metric for each of the $m$ candidates and the weights of Section 5; the exact values for four and six candidates, where the upper bound for four is from [5]; the proof that equality in the key lemma is impossible for even $m$, which uses that one ballot cannot fit more than half of the worst cases; and the two statements of Sections 8 and 9. We found no earlier proof of these statements. Novelty is not established.

## 12. Limits

- For even $m\ge12$ the exact value is open. We know $D(m)=L(m)$ only for $m=4,6,8,10$, and two of these four cases are computations. This is too little to suggest it for every even $m$.
- Our improvement over $4-3/m$ is small. It is at most $3/(5(m-1)^2)$, and for $m=4$ it is $1/36$. The point is the exact value and what it says about the ballots.
- The lower bound says that for one special election no lottery is better. It does not say that typical elections are bad.
- For percentiles other than the median we claim nothing.

## 13. References

[1] F. E. Kizilkaya, Y. H. Kalayci, D. Kempe and E. Micha. *The Percentile Distortion of Asymmetric Maximal Lotteries and the Surprising Equivalence to the Caccetta-Häggkvist Conjecture.* [arXiv:2612.20914v1](https://arxiv.org/abs/2612.20914v1), 13 December 2026.

[2] E. Anshelevich and J. Postl. *Randomized Social Choice Functions Under Metric Preferences.* Journal of Artificial Intelligence Research 58 (2017), 797–827, [doi:10.1613/jair.5340](https://doi.org/10.1613/jair.5340).

[3] E. Anshelevich, O. Bhardwaj, E. Elkind, J. Postl and P. Skowron. *Approximating optimal social choice under metric preferences.* Artificial Intelligence 264 (2018), 27–51, [doi:10.1016/j.artint.2018.07.006](https://doi.org/10.1016/j.artint.2018.07.006).

[4] F. Frank and P. Lederer. *The Metric Distortion of Randomized Social Choice Functions: C1 Maximal Lottery Rules and Simulations.* AAMAS 2025, 785–793, [doi:10.65109/nrzu4488](https://doi.org/10.65109/nrzu4488). We used the preprint [arXiv:2403.18340v2](https://arxiv.org/abs/2403.18340v2).

[5] OAMD-2026-0039. *The best randomized voting rule for the median voter.* Study in this series, December 2026.
