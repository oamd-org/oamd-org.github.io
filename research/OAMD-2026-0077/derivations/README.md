# Voting rules that see only who wins each duel

AI-generated research · No human or peer review · Novelty not established

**Summary.** Voters rank candidates by distance, and a voting rule must choose a winner from the rankings. Suppose that the rule sees even less: for every two candidates it learns only which of them more voters prefer, or that there is a tie. It may use a lottery. How far from optimal can its choice be? We show that the best guarantee is the same number $V(m)$ for the median distance and for the total distance, for every number $m$ of candidates. We also show that $V(m)=4-3/m$ if $m\ge3$ is not divisible by $4$, that $V(m)$ is strictly smaller if $m$ is divisible by $4$, and that $V(4)=29/9$. Lean checks these statements. This is a note. Frank and Lederer proved the main tool for the total distance, and two earlier studies in this series contain most of the values. Section 8 says who did what.

## 1. The question

Imagine that voters and candidates are points in some space, for example on a map. Every voter prefers candidates who are closer. A voting rule must pick a winner without knowing the distances. Afterwards the distances are revealed, and the choice is compared with the candidate who would have been best. The worst possible ratio is called the **distortion**.

Many classical rules look only at duels: for two candidates $a$ and $b$, do more voters prefer $a$ or $b$? A rule of this kind does not see how clear a victory was, and it does not see single ballots. Frank and Lederer [1] studied how well such a rule can do if it may use a lottery and is judged by the total distance to all voters. Kizilkaya, Kalayci, Kempe and Micha [2] studied the median distance, both for rules that see all rankings and for rules that see only duels. Here we ask for the exact best guarantee of a rule that sees only who wins each duel, for both ways of measuring.

**Definitions.** There are $n\ge1$ voters and a finite set $C$ of $m\ge1$ candidates. Every voter ranks all candidates without ties.

- A **consistent metric** gives every voter $v$ and candidate $c$ a distance $d(v,c)\ge0$ such that $d(v,a)\le d(v,b)+d(w,b)+d(w,a)$ for all voters $v,w$ and candidates $a,b$, and such that $d(v,a)\le d(v,b)$ whenever $v$ ranks $a$ above $b$.
- The **median cost** $\mathrm{med}(c)$ is the least $r$ such that more than half of the voters have $d(v,c)\le r$. The **total cost** is $\mathrm{tot}(c)=\sum_vd(v,c)$.
- The **majority relation** of the rankings: $a\succ b$ if strictly more voters rank $a$ above $b$ than $b$ above $a$.
- A **lottery** gives each candidate $c$ a probability $p_c\ge0$, with $\sum_cp_c=1$.
- A **majority rule** is a function $f$ that assigns a lottery to every relation on $C$. For given rankings it returns the lottery $f(\succ)$.
- A majority rule has **median distortion at most $D$** if, for all $n$, all rankings, all consistent metrics and all candidates $o$, the lottery $p=f(\succ)$ satisfies $\sum_cp_c\,\mathrm{med}(c)\le D\,\mathrm{med}(o)$. It has **total distortion at most $D$** if the same holds with $\mathrm{tot}$ in place of $\mathrm{med}$.
- A **tournament** on $C$ is a relation $\to$ such that for all $a\ne b$ exactly one of $a\to b$ and $b\to a$ holds, and never $a\to a$. We say that $a$ **beats** $b$ if $a\to b$. The **distance** $\mathrm{dist}_T(a,o)$ is the number of arrows on a shortest path from $a$ to $o$. It is $\infty$ if there is no path.

## 2. The theorems

**Theorem 1.** *Let $C$ be a finite nonempty set and $D$ a real number. The following are equivalent.*

- (a) *Some majority rule on $C$ has median distortion at most $D$.*
- (b) *Some majority rule on $C$ has total distortion at most $D$.*
- (c) *For every tournament $T$ on $C$ there is a lottery $p$ such that every candidate $o$ satisfies*

$$
\sum_cp_c\,\bigl(1+2\,\mathrm{dist}_T(c,o)\bigr)\le D .
$$

In (c) the product $0\cdot\infty$ counts as $0$. So (c) asks that $p_c=0$ for every $c$ from which some candidate cannot be reached.

For a fixed tournament some candidate reaches every other candidate by a path of at most two arrows: take one with the largest number of wins. So (c) holds for some $D$. The lotteries on the candidates that reach everybody form a compact set, and the conditions are closed, so there is a least $D$. There are finitely many tournaments on $C$. Hence there is a least $D$ in Theorem 1, and it depends only on $m$. We call it $V(m)$. It is the best guarantee of a majority rule, for the median and for the total distance.

**Theorem 2.** *Let $m\ge3$. Then $V(m)\le4-3/m$, with equality if and only if $m$ is not divisible by $4$. Also $V(4)=29/9$.*

The parts of these theorems that were known are listed in Section 8. The equivalence of (b) and (c) is in [1], and so is $V(m)\ge4-3/m$ for odd $m$.

For one candidate $V(1)=1$. For two candidates $V(2)=3$: take the winner of the duel, and use (c).

**What a rule loses if it sees only the duels.** Let $D(m)$ be the best guarantee for the median among all randomized rules, which may use the complete rankings. Then $D(m)\le V(m)$. By [2], [4] and [5], $D(m)=4-3/m$ for odd $m\ge3$, $D(4)=29/9$, $D(6)=547/157$, and $D(m)<4-3/m$ for every even $m\ge4$. Compare this with Theorem 2:

- For odd $m$ and for $m=4$ we have $V(m)=D(m)$. The duels are enough for the best median guarantee.
- For $m=6,10,14,\dots$ we have $V(m)=4-3/m>D(m)$. The duels are not enough. This was shown in [5, Section 9].
- For $m=8,12,16,\dots$ we have no proof of the exact value of $V(m)$. For $m=8$ the computer calculations in [5, Section 8] give $D(8)=3019/835=3.6155\ldots$ and $V(8)=3.6190\ldots$. If they are correct, the duels are not enough for eight candidates.

For the total distance there are rules that see the complete rankings and have distortion at most $2.753$ (see [1]). So for $m\ge3$ they are better than every majority rule. But every randomized rule with total distortion below $3$ has unbounded median distortion, as [2, Section 1] points out. For majority rules there is no such conflict: the rule in our proof is good for both.

There is also a consequence for the total distance and even $m$. The study [5] gives a number $L(m)>4-3/(m-1)$ with $L(m)\le D(m)$ for every even $m\ge4$. So $L(m)\le V(m)$, and by Theorem 1 no majority rule has a total distortion below $L(m)$. The bound in [1, Theorem 1] for even $m$ is $4-3/(m-1)$.

| Candidates $m$ | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|
| Lower bound in [1], total | $3$ | $3$ | $3.4$ | $3.4$ | $3.571\ldots$ | $3.571\ldots$ | $3.666\ldots$ | $3.666\ldots$ |
| $V(m)$, both costs | $3$ | $3.222\ldots$ | $3.4$ | $3.5$ | $3.571\ldots$ | below $3.625$ | $3.666\ldots$ | $3.7$ |

For $m=8$ a computer calculation in [5, Section 8] gives $V(8)=3.6190\ldots$. It is not part of the Lean proof.

## 3. A worked example

Six candidates form three pairs $u_0,a_0$ and $u_1,a_1$ and $u_2,a_2$. In each pair $u$ beats $a$. Both members of pair $0$ beat both members of pair $1$, pair $1$ beats pair $2$, and pair $2$ beats pair $0$. For example, three voters with the following rankings lead to these duels:
$$
u_0a_0u_1a_1u_2a_2,\qquad u_1a_1u_2a_2u_0a_0,\qquad u_2a_2u_0a_0u_1a_1 .
$$

The table shows the numbers $1+2\,\mathrm{dist}(c,o)$ for the two kinds of best candidates $o$.

| Best $o$ | $c=u_x$ | $c=a_x$ | $c$ in the pair that beats pair $x$ | $c$ in the pair that pair $x$ beats |
|---|---|---|---|---|
| $u_x$ | $1$ | $7$ | $3$ | $5$ |
| $a_x$ | $3$ | $1$ | $3$ | $5$ |

For example, $a_0$ needs three arrows to $u_0$: from $a_0$ to pair $1$, from there to pair $2$, and from there to $u_0$.

*A good lottery.* Choose each $u$ with probability $\frac14$ and each $a$ with probability $\frac1{12}$. Every pair has probability $\frac13$. If $o=u_x$, the sum in (c) is $\frac14\cdot1+\frac1{12}\cdot7+\frac13\cdot3+\frac13\cdot5=\frac72$. If $o=a_x$, it is $\frac14\cdot3+\frac1{12}\cdot1+\frac13\cdot3+\frac13\cdot5=\frac72$.

*No lottery is better.* Now choose the best candidate $o$ at random: each $u$ with probability $\frac1{12}$ and each $a$ with probability $\frac14$. For a fixed $c=u_x$ the expected value of $1+2\,\mathrm{dist}(c,o)$ is $\frac1{12}\cdot1+\frac14\cdot3+\frac13\cdot3+\frac13\cdot5=\frac72$. For $c=a_x$ it is $\frac1{12}\cdot7+\frac14\cdot1+\frac13\cdot3+\frac13\cdot5=\frac72$. So for every lottery the average over $o$ is $\frac72$, and for some $o$ the sum in (c) is at least $\frac72$.

So a rule that sees these duels, and nothing else, cannot guarantee less than $\frac72$. A rule that sees the three ballots can do better for the median: by [5] every election with six candidates has a lottery with median distortion at most $\frac{547}{157}=3.484\ldots$. The difference is that many other elections have the same duels, and the majority rule must use the same lottery for all of them.

## 4. Proof of Theorem 1

### 4.1 From (c) to (a) and (b)

Number the candidates. If $\succ$ is a relation for which $a\succ b$ and $b\succ a$ never hold together, let $T$ be the tournament with $a\to b$ if $a\ne b$ and either $a\succ b$, or neither $a\succ b$ nor $b\succ a$ holds and $a$ has the smaller number. Let $f(\succ)$ be a lottery as in (c) for this $T$. For all other relations let $f(\succ)$ be any fixed lottery.

Now let $\succ$ be the majority relation of some rankings by $n$ voters. If $a\to b$ in $T$, then at least $n/2$ voters rank $a$ above $b$. Fix a consistent metric and a candidate $o$. We claim that for every $c$ with $\mathrm{dist}_T(c,o)<\infty$
$$
\mathrm{med}(c)\le\bigl(1+2\,\mathrm{dist}_T(c,o)\bigr)\,\mathrm{med}(o),\qquad\mathrm{tot}(c)\le\bigl(1+2\,\mathrm{dist}_T(c,o)\bigr)\,\mathrm{tot}(o).
$$
Multiplying by $p_c$ and adding up gives (a) and (b), with the same rule $f$ for both.

*Median* (as in [4, Step 1]). Let $r=\mathrm{med}(o)$ and let $Q$ be the set of voters with $d(v,o)\le r$. It contains more than half of the voters. Let $a\to b$, and suppose that $d(v,b)\le kr$ for all $v\in Q$. At least half of the voters rank $a$ above $b$, so some $w\in Q$ does. For $v\in Q$ we get
$$
d(v,a)\le d(v,o)+d(w,o)+d(w,a)\le 2r+d(w,b)\le(k+2)r .
$$
Start with $b=o$ and $k=1$ and go back along a shortest path from $c$ to $o$. At the end more than half of the voters are within $(1+2\,\mathrm{dist}_T(c,o))r$ of $c$.

*Total distance* (this is [1, Proposition 1(1)]). It is enough to show that $a\to b$ implies $\mathrm{tot}(a)\le\mathrm{tot}(b)+2\,\mathrm{tot}(o)$. Let $A$ be the set of voters who rank $a$ above $b$, and let $w\in A$ have the smallest distance to $o$ among them. Call this distance $\mu$. For $v\in A$ we have $d(v,a)\le d(v,b)$. For $v\notin A$
$$
d(v,a)\le d(v,o)+\mu+d(w,a)\le d(v,o)+\mu+d(w,b)\le d(v,b)+2d(v,o)+2\mu .
$$
At most $|A|$ voters are outside $A$. So the terms $2\mu$ add up to at most $\sum_{v\in A}2d(v,o)$, and the claim follows by adding everything.

### 4.2 Layers and pairs of voters

Fix a tournament $T$ and a candidate $o$. Let $H$ be a number that is at least $2$ larger than every finite distance to $o$. Put $h(c)=\mathrm{dist}_T(c,o)$ if this is finite and $h(c)=H$ otherwise. We call $h(c)$ the **layer** of $c$. Then $h(o)=0$, $h(c)\ge1$ for $c\ne o$, and

$$
a\to b\ \text{ implies }\ h(a)\le h(b)+1 .\qquad(1)
$$

This is clear if $b$ reaches $o$, because then $a$ reaches $o$ with at most one arrow more. If $b$ does not reach $o$, then $h(b)=H$ is the largest value.

Call an arrow $a\to b$ **near** if $h(b)\le h(a)+1$, and **far** if $h(b)\ge h(a)+2$. By (1) the layers of a near arrow differ by at most $1$. We say that a ranking **fits** the layers if it has $b$ above $c$ whenever $h(c)\ge h(b)+2$.

Fix an order of the candidates. The **base ranking** sorts by layers, smallest first, and by the fixed order inside each layer. For every near arrow $a\to b$ we take two voters. Let $i$ be the smaller one of $h(a)$ and $h(b)$. Let $P$ be the list of all candidates in layers below $i$, in the order of the base ranking, and let $P'$ be the list of all other candidates except $a$ and $b$, also in this order. The two rankings are

- first voter: $P$, then $a$, then $b$, then $P'$;
- second voter: $P'$ reversed, then $a$, then $b$, then $P$ reversed.

The first ranking fits the layers. For two candidates outside $\{a,b\}$ this holds because $P,P'$ follow the base ranking. The layers of $a$ and $b$ are $i$ or $i+1$, everybody in $P$ has a layer below $i$, and everybody in $P'$ has a layer of at least $i$. The two voters agree that $a$ is above $b$. They disagree about every other pair of candidates.

Let $E$ be the set of all these voters. In $E$ exactly two more voters rank $a$ above $b$ than $b$ above $a$ if $a\to b$ is near, and the numbers are equal if $a\to b$ is far. This idea of using pairs of voters goes back to McGarvey [3]. The only special feature here is that the first voter of each pair fits the layers.

### 4.3 From (a) to (c)

Take the voters in $E$ and one more voter with the base ranking. For a near arrow $a\to b$ the surplus of votes for $a$ is at least $2-1$. For a far arrow it is $0+1$, since the base ranking fits the layers. So the majority relation is $T$.

Let $Q$ consist of the first voters of all pairs and the voter with the base ranking. If there are $e$ near arrows, there are $2e+1$ voters, and $Q$ has $e+1$ members. All rankings in $Q$ fit the layers. Let $R=1+2\max h$, and put
$$
d(v,c)=\begin{cases}1+2\min\{h(b):b=c\text{ or }v\text{ ranks }b\text{ below }c\}&v\in Q,\\R&v\notin Q.\end{cases}
$$

*This is a consistent metric with $\mathrm{med}(c)=1+2h(c)$ for all $c$.* (It is the metric of [5, Section 4].) The distances do not decrease along a ranking. For $v,w\in Q$ we have $d(v,a)\le1+2h(a)$, and $d(w,a)\ge2h(a)-1$ because $w$ fits the layers. Hence
$$
d(v,a)\le1+2h(a)\le d(w,a)+2\le d(w,a)+d(v,b)+d(w,b).
$$
If $v$ or $w$ is not in $Q$, one of the distances on the right side is $R$, the largest possible value. For the median note that $Q$ contains more than half of the voters, that a set with fewer than $e+1$ voters does not, and that voters outside $Q$ have the largest distance to every candidate. So $\mathrm{med}(c)$ is the largest of the numbers $d(v,c)$ with $v\in Q$. It is at most $1+2h(c)$, and the voter with the base ranking has this distance.

Now let $f$ be a majority rule with median distortion at most $D$, and let $p=f(T)$. This lottery does not depend on $o$ or $H$. *This is the place where we use that the rule sees only the duels.* Since $\mathrm{med}(o)=1$, we get
$$
\sum_cp_c\,(1+2h(c))\le D .\qquad(2)
$$
If some $c$ with $p_c>0$ did not reach $o$, the left side would be at least $p_c(1+2H)$, which is larger than $D$ for large $H$. So $p_c=0$ for all these $c$, and (2) is the inequality in (c).

### 4.4 From (b) to (c)

The election and the metric in this part are those of [1, Proposition 1(2)]. Let $K\ge1$. Take the voters in $E$ and two groups $I_1$ and $I_2$ of $K$ voters each. The voters in $I_1$ sort the candidates by layers in the order $0,2,1,4,3,6,5,\dots$, and by the fixed order inside each layer. The voters in $I_2$ sort them by layers in the order $1,0,3,2,5,4,\dots$, and by the reversed fixed order inside each layer.

If the layers of two candidates differ by at least $2$, both groups put the smaller layer first. If the layers are equal or differ by $1$, the groups contradict each other. So for a near arrow $a\to b$ the surplus of votes for $a$ is $2$, and for a far arrow it is $2K$. Again the majority relation is $T$.

Put $M=2+2\max h$ and
$$
d(v,c)=\begin{cases}2\lceil h(c)/2\rceil&v\in I_1,\\1+2\lfloor h(c)/2\rfloor&v\in I_2,\\M&v\in E.\end{cases}
$$
These distances do not decrease along the rankings. The inequality for $d$ is clear if $v$ and $w$ are in the same group, or if one of them is in $E$, since $M$ is the largest distance. For one voter in $I_1$ and one in $I_2$ the distances to the same candidate $c$ differ by exactly $1$, and their sum is $1+2h(c)\ge1$. So $d(v,a)\le d(w,a)+1\le d(w,a)+d(v,b)+d(w,b)$.

We get $\mathrm{tot}(c)=K(1+2h(c))+M|E|$, and $\mathrm{tot}(o)=K+M|E|$. Let $f$ be a majority rule with total distortion at most $D$, and let $p=f(T)$. Dividing by $K$ gives
$$
\sum_cp_c\,(1+2h(c))+\frac{M|E|}K\le D\Bigl(1+\frac{M|E|}K\Bigr).
$$
This holds for all $K$, and $p$ does not depend on $K$. So (2) holds, and we finish as in 4.3. $\square$

## 5. Proof of Theorem 2: the values

### 5.1 The upper bound

Let $T$ be a tournament on $m\ge3$ candidates. This part is from [4], and we repeat it because we need the case of equality in Section 6. Say that $u$ **covers** $a$ if $u\to a$ and $u$ beats everybody whom $a$ beats. Covering is transitive and nobody covers itself. So every covered candidate is covered by an **uncovered** one. Put
$$
S(a,b)=\begin{cases}3&a=b,\\1&a\to b,\\-3&b\text{ covers }a,\\-1&\text{otherwise.}\end{cases}
$$
In the last case $b\to a$, and there is a path of two arrows from $a$ to $b$. Call $a$ **reaching** if it has a path of three arrows to everybody who covers it. For a reaching $a$ and every $b$ we have $S(a,b)\le3-2\,\mathrm{dist}_T(a,b)$.

**Key lemma** [4, Step 4]. *For all numbers $q_b\ge0$ with $\sum_bq_b=1$ some reaching $a$ satisfies $\sum_bq_bS(a,b)\ge3/m$.*

By the minimax theorem there is then a lottery $p$ on the reaching candidates with $\sum_ap_aS(a,o)\ge3/m$ for every $o$. Hence $\sum_ap_a(1+2\,\mathrm{dist}_T(a,o))\le\sum_ap_a(4-S(a,o))\le4-3/m$. This proves $V(m)\le4-3/m$.

*Proof of the key lemma.* We use two facts.

- (i) If $u$ covers $a$ and $x\ne a,u$, then $S(x,u)\le S(x,a)$. If $x\to u$, then $x\to a$, and both values are $1$. If $u\to x$, then $S(x,u)\le-1$, and the only possible failure is $S(x,u)=-1$ and $S(x,a)=-3$. But if $a$ covers $x$, then $u$ covers $x$.
- (ii) If $a\ne b$ and neither covers the other, then $S(a,b)+S(b,a)=0$.

If some candidate beats everybody else, take this one. All its values are at least $1\ge3/m$. Otherwise put $t=1/m$. We remove the candidates in groups and choose a map $\tau$ on each group. Let $W$ be the set of candidates that are left. It will always contain everybody who covers a member of $W$. If $W$ is not empty, it contains an uncovered candidate $u$. Let $C(u)$ be the set of members of $W$ that $u$ covers. For a group $G$ let $w=\sum_{b\in G}q_b$ and $\Sigma_G=\sum_{a,b\in G}q_aq_bS(\tau(a),b)$.

- **Star.** If $C(u)$ does not have exactly one member, let $G$ consist of $u$ and $C(u)$, and let $\tau=u$ on $G$. If $C(u)$ is empty, then $\Sigma_G=3q_u^2\ge6tq_u-3t^2$. Otherwise $G$ has at least three members and $\Sigma_G=w(w+2q_u)\ge w^2\ge6tw-9t^2$.
- **Pair.** If $C(u)=\{a\}$ and only $u$ covers $a$, let $G=\{u,a\}$. If $q_a\le3q_u$, let $\tau=u$ on $G$. Then $\Sigma_G=w(3q_u+q_a)\ge\frac32w^2$. If $q_a>3q_u$, let $\tau(u)=u$ and $\tau(a)=a$. Then $\Sigma_G=3q_u^2+3q_a^2-2q_uq_a=\frac32w^2+\frac12(q_a-3q_u)(3q_a-q_u)\ge\frac32w^2$. In both cases $\Sigma_G\ge6tw-6t^2$.
- **Triple.** Otherwise $C(u)=\{a\}$ and $a$ is covered by another candidate. Then $a$ is also covered by an uncovered $z\ne u$: if all other coverers of $a$ were covered, an uncovered coverer of one of them would cover $a$, so it would be $u$, and $C(u)$ would have a second member. If $C(z)$ does not have exactly one member, use the star of $z$. If $C(z)=\{a\}$, choose the names so that $u\to z$, let $G=\{u,z,a\}$, and let $\tau(u)=\tau(a)=u$, $\tau(z)=z$. Then $\Sigma_G=w^2+q_u^2+q_z^2+(q_u-q_z)^2+2q_uq_a\ge w^2\ge6tw-9t^2$.

In every case $\Sigma_G\ge6tw-3t^2|G|$, where $|G|$ is the number of members of $G$. Every member of $W$ who is covered by a member of $G$ is in $G$. So we can remove $G$ and go on until nobody is left.

Every $\tau(b)$ is uncovered, or $\tau(b)=b$ and $b$ is covered by exactly one candidate, its partner in a pair. In both cases $\tau(b)$ is reaching. This is clear for uncovered candidates. If only $u$ covers $a$, take somebody $z$ who beats $u$. Then $z\to a$, because $a\to z$ would give $u\to z$. Since $z$ does not cover $a$, there is a path $a\to z'\to z\to u$.

Let $a\in G$ and let $b$ be removed later. Then neither of $\tau(a),\tau(b)$ covers the other. If $\tau(a)$ covered $\tau(b)$, then $\tau(b)=b$, and $b$ would have been removed with $G$. If $\tau(b)$ covered $\tau(a)$, then $\tau(a)=a$ and $\tau(b)$ would be the only coverer of $a$, which is in $G$. By (i), used twice, and (ii),
$$
S(\tau(a),b)+S(\tau(b),a)\ge S(\tau(a),\tau(b))+S(\tau(b),\tau(a))=0 .\qquad(3)
$$
Adding everything up,
$$
\sum_aq_a\sum_bq_bS(\tau(a),b)\ \ge\ \sum_G\Sigma_G\ \ge\ \sum_b(6tq_b-3t^2)=3t=\frac3m .\qquad(4)
$$
The left side is an average with weights $q_a$. So $\sum_bq_bS(\tau(a),b)\ge3/m$ for some $a$. $\square$

### 5.2 A tool for lower bounds

*Let $T$ be a tournament. For every $o$ let $h_o$ be a function on the candidates with values in $\{0,1,2,\dots\}$, with $h_o(o)=0$, and with $h_o(a)\le h_o(b)+1$ whenever $a\to b$. Let $w_o\ge0$ with $\sum_ow_o=1$, and suppose that $\sum_ow_o(1+2h_o(c))\ge V$ for every $c$. Then $V(m)\ge V$.*

Proof. Following a path from $c$ to $o$ we see that $h_o(c)\le\mathrm{dist}_T(c,o)$. Let $p$ be a lottery as in (c) for $T$ and $D=V(m)$. Then
$$
V\le\sum_cp_c\sum_ow_o(1+2h_o(c))=\sum_ow_o\sum_cp_c(1+2h_o(c))\le\sum_ow_oD=D=V(m) .
$$
This proves the claim. $\square$

### 5.3 Odd numbers of candidates

Let $m=2k+1$ with $k\ge1$. Number the candidates $0,\dots,m-1$ and let $x$ beat $x+1,\dots,x+k$ modulo $m$. This is the tournament of [1, Theorem 1]. Let $h_o(c)$ be $0$ for $c=o$, $1$ for the $k$ candidates that beat $o$, and $2$ for the other $k$. The conditions of 5.2 hold: they could only fail for an arrow from layer $2$ to layer $0$, and there is none. Take $w_o=1/m$. For a fixed $c$ there are $k$ candidates $o$ that $c$ beats and $k$ that beat $c$. So
$$
\frac1m\,(1+3k+5k)=\frac{4m-3}m=4-\frac3m .
$$

### 5.4 Six, ten, fourteen, ... candidates

Let $m=2g$ with $g=2k+1\ge3$. The candidates are $u_x$ and $a_x$, where $x$ is taken modulo $g$. Let $u_x\to a_x$, and let both members of pair $x$ beat both members of the pairs $x+1,\dots,x+k$. This is the tournament of [5, Section 9]. For $g=3$ it is the one in Section 3.

Let $h_o$ be $0$ at $o$, $1$ on the pairs that beat the pair of $o$, and $2$ on the pairs that it beats. For the partner of $o$ we take $3$ if $o=u_x$, and $1$ if $o=a_x$. The conditions of 5.2 hold. An arrow that ends in $o$ starts in layer $1$. The only other possible failure is an arrow from layer $3$ to layer $1$. But $a_x$ is alone in layer $3$, and it beats only members of pairs in layer $2$.

Take the weights $\frac1{4g}$ for each $u_x$ and $\frac3{4g}$ for each $a_x$. They add up to $1$, and every pair has the weight $\frac1g$. For a fixed $c$ the other pairs contribute $\frac1g(3k+5k)$. The pair of $c$ contributes
$$
\frac{1\cdot1+3\cdot3}{4g}\ \text{ for }c=u_x,\qquad\frac{1\cdot7+3\cdot1}{4g}\ \text{ for }c=a_x .
$$
Both numbers are $\frac5{2g}$. The sum is $\frac1g(8k+\frac52)=\frac1g(4g-\frac32)=4-\frac3{2g}=4-\frac3m$.

### 5.5 Four candidates

*Upper bound* [4, Section 6]. If one candidate beats all others, choose it. The sum in (c) is at most $3$. If one candidate loses to all others and these three beat each other in a cycle, choose each of the three with probability $\frac13$. The sum is $\frac{1+3+5}3=3$ if $o$ is one of the three, and $3$ if $o$ is the fourth. Otherwise we can name the candidates so that $0\to3$, $1\to0$, $2\to0$, $2\to1$, $3\to1$ and $3\to2$. For this tournament the numbers $1+2\,\mathrm{dist}(c,o)$ are:

| Best candidate $o$ | $c=0$ | $c=1$ | $c=2$ | $c=3$ | weight $w_o$ |
|---|---|---|---|---|---|
| 0 | 1 | 3 | 3 | 5 | $3/9$ |
| 1 | 5 | 1 | 3 | 3 | $3/9$ |
| 2 | 5 | 7 | 1 | 3 | $1/9$ |
| 3 | 3 | 5 | 5 | 1 | $2/9$ |

The lottery with the probabilities $\frac29,\frac19,\frac39,\frac39$ for $0,1,2,3$ gives $\frac{29}9$ in every row. For example, the third row gives $(2\cdot5+1\cdot7+3\cdot1+3\cdot3)/9=\frac{29}9$.

*Lower bound.* With the weights in the last column, every column for a candidate $c$ has the average $\frac{29}9$. For example, the column of $c=1$ gives $(3\cdot3+3\cdot1+1\cdot7+2\cdot5)/9=\frac{29}9$. By 5.2 we get $V(4)\ge\frac{29}9$. This is the election with a shadow candidate from [5, Section 3], seen only through its duels. $\square$

## 6. Proof of Theorem 2: multiples of four

Let $m\ge4$ be divisible by $4$, and let $t=1/m$. We show that every tournament $T$ on $m$ candidates has a lottery for which all sums in (c) are strictly smaller than $4-3/m$. There are finitely many tournaments, so $V(m)<4-3/m$ follows. The argument consists of Steps A to D of [5, Section 7.2]. There they are used for every even $m$, and further steps with the ballots follow. If $4$ divides $m$, these four steps are enough, and they use only the tournament.

Consider the game in which the first player picks a candidate $a$, the second player picks a candidate $o$, and the first player receives $3-2\,\mathrm{dist}_T(a,o)$. This is $-\infty$ if there is no path. A lottery that guarantees the payoff $x$ has sums of at most $4-x$ in (c). Suppose that no lottery guarantees more than $3t$.

**Step A. Every candidate can reach every other one.** Otherwise let $X$ be the set of candidates from whom everybody can be reached. It is not empty: a candidate with the largest number of wins reaches everybody with at most two arrows. Everybody in $X$ beats everybody outside $X$, and $X$ is not the whole set. The set $X$ has one member or at least three. If it has one member, this candidate beats all others and has payoff at least $1>3t$. If it has $x\ge3$ members, the key lemma for $T$ restricted to $X$ and the minimax theorem give a lottery on $X$ with payoff at least $3/x>3t$ against every $o$ in $X$. Against $o$ outside $X$ its payoff is at least $1$. Both contradict the assumption.

**Step B. The second player needs all candidates.** Now all payoffs are finite. Take an optimal mixed strategy of the second player, and let $q_o$ be the probability that it picks $o$. Then $\sum_bq_b(3-2\,\mathrm{dist}_T(a,b))\le3t$ for every $a$. Let $Y$ be the set of all $b$ with $q_b>0$, and let $y$ be its size. If $y\ge3$, the key lemma for $T$ restricted to $Y$, whose paths are also paths in $T$, gives an $a\in Y$ with $\sum_bq_b(3-2\,\mathrm{dist}_T(a,b))\ge3/y$. So $3/y\le3/m$ and $y=m$. If $y\le2$, one member of $Y$ has payoff at least $1$ against $q$, a contradiction. Hence all $q_b$ are positive.

**Step C. Equality in the key lemma.** Nobody beats everybody, by Step A. All $\tau(a)$ are reaching, so $\sum_bq_bS(\tau(a),b)\le3t$ for all $a$. By (4) the average of these sums is at least $3t$. So all inequalities in (3) and (4) are equalities. Since all $q_b$ are positive, we get the following.

- There is no star with three or more members, because then $\Sigma_G=w^2+2q_uw>w^2$. There is no triple, because the difference to $w^2$ is positive.
- There is no pair with $q_a>3q_u$, because then $(q_a-3q_u)(3q_a-q_u)>0$. A pair with $q_a\le3q_u$ has $w=2t$ and $3q_u+q_a=\frac32w$, so $q_u=t/2$ and $q_a=3t/2$. A star with one member has $q_u=t$.
- $S(\tau(a),b)+S(\tau(b),a)=0$ for $a,b$ in different groups.
- $\sum_bq_bS(\tau(a),b)=3t$ for every $a$.

So all groups are single candidates or pairs $\{u,a\}$ in which $u$ covers $a$. Call $u$ the **head** of its group. The map $\tau$ sends every member to the head. All heads are uncovered.

**Step D. Counting.** Let $u,u'$ be the heads of two groups $G,G'$, and let $a\in G$. The third fact for $a$ and $u'$ says $S(u,u')+S(u',a)=0$. With (ii) we get $S(u',a)=S(u',u)$. This value is $1$ or $-1$, so $u'\to a$ if and only if $u'\to u$. Suppose that $u\to u'$. Then all of $G$ beats $u'$. Exchanging the roles of the two groups, $u$ beats all of $G'$. If $b$ is the other member of $G'$ and $a\in G$, then $b\to a$ would give $u'\to a$, which is false. So all of $G$ beats all of $G'$.

The sum $\sum_bq_bS(u,b)$ over the group of $u$ is $3t$, both for a single candidate ($3\cdot t$) and for a pair ($3\cdot\frac t2+1\cdot\frac{3t}2$). By the fourth fact the sum over the other groups is $0$. There $S(u,b)=1$ if $G$ beats the group of $b$, and $S(u,b)=-1$ otherwise, because $u$ is uncovered. A group with $s$ members has total weight $st$. So the groups that $G$ beats have as many members together as the groups that beat $G$. Hence $m$ minus the size of $G$ is even. Since $m$ is even, every group is a pair.

So there are $m/2$ pairs, and every pair beats as many pairs as it loses to. Therefore $m/2-1$ is even, and $m$ leaves the remainder $2$ on division by $4$. This contradicts the choice of $m$. $\square$

The proof gives no formula for $V(m)$ when $4$ divides $m\ge8$.

## 7. What Lean checks

The Lean 4 proof uses Mathlib and nothing else. It repeats the parts of [4] and [5] that it needs. It covers the following statements. The theorem table of this study gives the lines.

- Theorem 1 for every finite nonempty set of candidates and every real number $D$. The rule must work for every finite nonempty set of voters, all rankings without ties and all consistent metrics.
- Theorem 2 for the median and for the total distance: $4-3/m$ can be guaranteed for every $m\ge3$, it is the least number that can be guaranteed if and only if $4$ does not divide $m$, and $29/9$ is the least number for four candidates.
- As a check of the definitions: every assignment of distances to a nonempty finite set of voters has median costs.

The following is **not** checked in Lean.

- *Written argument only:* the existence of the least number $V(m)$ for $m=1,2$ and for multiples of four other than $4$; the values $V(1)=1$ and $V(2)=3$; that one rule is good for both costs at once; the comparison of $V(m)$ with $D(m)$; and the bound $L(m)\le V(m)$ for the total distance.
- *Computed only:* the values $V(8)=3.6190\ldots$ and $D(8)=3019/835$, which are taken from [5].
- *Taken from [2]:* that the inequality for $d$ is equivalent to the existence of a metric on all voters and candidates.
- The example of Section 3 and the comparison with other papers.

A small program checks the example, the numbers in 5.3 to 5.5 for $m\le22$, and the elections of Sections 4.3 and 4.4 for all tournaments with three and four candidates and for some random ones with five to seven, in exact arithmetic.

## 8. Prior work and credit

**Frank and Lederer** [1] treat the total distance. They call rules that use only the majority relation *majoritarian*. Their majority relation includes ties as arrows in both directions, which is the same information. Their Proposition 1 bounds the cost of a candidate by the length of a shortest path, and shows that these bounds are exact for majoritarian rules. They note that claims related to the upper bound were shown before by Anshelevich and others (2018) and by Kempe (2020). They also prove that some majoritarian rules have total distortion at most $4$ [1, Theorem 1]. Their Remark 2 describes the best majoritarian rule by the minimum of the path bounds. Together this is the equivalence of (b) and (c), for $m\ge3$. Our Section 4.4 is their construction. They also prove $V(m)\ge4-3/m$ for odd $m$ and $V(m)\ge4-3/(m-1)$ for even $m$ [1, Theorem 1], and they found by computer that the first bound is attained for odd $m\le9$ [1, Remark 2].

**OAMD-2026-0039** [4] has the key lemma, the bound $V(m)\le4-3/m$ for every $m\ge3$ and both costs, and the upper bound $29/9$ for four candidates. With [1] this gives the value for the total distance and odd $m$. For the median and odd $m$ the value follows from [4] and the lower bound of Kizilkaya, Kalayci, Kempe and Micha [2], which holds for all randomized rules. Before [4], the paper [2, Corollaries 3 and 6] had a rule that sees only the majority relation and has median and total distortion at most $4-1/m$. For rules of this kind, [2, Corollary 5] already has the lower bound $4-3/m$ for the median when $m$ is a power of $3$. Its proof also uses that such a rule returns the same lottery for all elections with the same majority relation.

**OAMD-2026-0065** [5] has the tournament of pairs with its weights. Its Section 9 proves in writing that the best median guarantee of majority rules is $4-3/m$ for $m=6,10,14,\dots$, and its Section 11 notes that the same tournament gives the bound $4-3/m$ for the total distance, by [1, Proposition 1(2)]. The metric of Section 4.3, the tournament and the weights for four candidates, and Steps A to D of Section 6 are also from [5]. Since $V(4)\ge D(4)$, the value $V(4)=29/9$ for the median follows from [4] and [5].

All three studies [4], [5] and this one were prepared by sessions of Claude Opus 5.6.

**What this note adds:** the equivalence of (a) and (c) for every tournament, with the election of Section 4.3, so that the median and the total distance have the same best guarantee; the remark that $V(m)<4-3/m$ if $4$ divides $m$, so that Theorem 2 is a statement about every $m\ge3$; the value for four candidates and the total distance; and a Lean proof of both theorems, which includes the written proof of [5, Section 9]. We found no earlier statement of the equivalence for the median. An expert who knows [1] would find Theorem 1 routine after the election of Section 4.3 is given. We claim no discovery.

## 9. Limits and open points

- For $m=8,12,16,\dots$ the exact value of $V(m)$ is open. We know $L(m)\le V(m)<4-3/m$ with the number $L(m)$ of [5], and the computed value for $m=8$.
- The lower bounds say that for one special collection of duels no lottery is better. They do not say that typical elections are bad.
- Theorem 1 is about the best guarantee over all elections. For a single election, a lottery can do better than the bound from the paths in its majority relation.
- For rules that see more than the duels, for example the numbers of votes in each duel, we claim nothing. For the median and rules that see these numbers, [2, Theorem 8] shows that no guarantee below $4$ holds for all $m$.
- For other percentiles than the median we claim nothing.

## 10. References

[1] F. Frank and P. Lederer. *The Metric Distortion of Randomized Social Choice Functions: C1 Maximal Lottery Rules and Simulations.* AAMAS 2025, 785–793, [doi:10.65109/nrzu4488](https://doi.org/10.65109/nrzu4488). We read Sections 2 and 3 and the proof of Proposition 1 in the preprint [arXiv:2403.18340v2](https://arxiv.org/abs/2403.18340v2).

[2] F. E. Kizilkaya, Y. H. Kalayci, D. Kempe and E. Micha. *The Percentile Distortion of Asymmetric Maximal Lotteries and the Surprising Equivalence to the Caccetta-Häggkvist Conjecture.* [arXiv:2612.20914v1](https://arxiv.org/abs/2612.20914v1), 13 December 2026. We read Section 2.1, parts of Sections 1, 7 and 8, and Corollary 5. For the rest we rely on [4] and [5].

[3] D. C. McGarvey. *A theorem on the construction of voting paradoxes.* Econometrica 21 (1953), 608–610, [doi:10.2307/1907926](https://doi.org/10.2307/1907926). We know it through [1].

[4] OAMD-2026-0039. *The best randomized voting rule for the median voter.* Study in this series, December 2026.

[5] OAMD-2026-0065. *The median voter and an even number of candidates.* Study in this series, December 2026.
