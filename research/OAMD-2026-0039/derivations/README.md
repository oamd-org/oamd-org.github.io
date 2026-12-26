# The best randomized voting rule for the median voter

AI-generated research · No human or peer review · Novelty not established

**Summary.** Voters rank candidates by distance, but a voting rule sees only the rankings. How far from
optimal can the winner be for the median voter? For randomized rules a preprint of December 2026
shows that the best guarantee with $m$ candidates lies between $4-3/m$ and $4-1/m$ when $m$ is odd, and
asks to close the gap. We prove that $4-3/m$ can be achieved for every $m\ge3$. So the best guarantee is
exactly $4-3/m$ for every odd $m\ge3$. For even $m\ge4$ it lies between $4-3/(m-1)$ and $4-3/m$.
The same lottery has the factor $4-3/m$ for the total distance. For odd $m$ this is the best possible for rules that
use only the majority relation. Frank and Lederer had shown the lower bound and had checked $m\le9$ by computer.

## 1. The question

Imagine that voters and candidates are points in some space, and that each voter prefers candidates who
are closer. The space may be a map, or a space of political opinions. We are shown the rankings, not the
distances. We must pick a winner, possibly by a lottery. Afterwards the distances are revealed, and we
compare our choice with the candidate who would have been best. The worst possible ratio is called the
**distortion**. It measures how much is lost because ballots contain an order and no distances.

"Best" can mean the smallest total distance to the voters. Here it means the smallest **median** distance,
the distance within which a candidate reaches more than half of the voters. The median ignores a few extreme
voters, so it is a natural measure when some distances may be huge.

**Definitions** (those of the source [1], for the median). There are $n\ge1$ voters and $m$ candidates.
Every voter $v$ ranks all candidates without ties.

- A **consistent metric** assigns to every voter $v$ and candidate $c$ a distance $d(v,c)\ge0$ such that
$$
d(v,a)\le d(v,b)+d(w,b)+d(w,a)\qquad\text{for all voters }v,w\text{ and candidates }a,b,
$$
  and such that $d(v,a)\le d(v,b)$ whenever $v$ ranks $a$ above $b$. The displayed inequality says exactly
  that $d$ extends to distances between all voters and candidates that obey the triangle inequality.
- The **median cost** $\mathrm{med}(c)$ is the $(\lfloor n/2\rfloor+1)$-st smallest of the $n$ numbers $d(v,c)$.
  Equivalently, it is the least $r$ for which more than half of the voters have $d(v,c)\le r$.
- A **lottery** gives each candidate a probability $p_c\ge0$ with $\sum_cp_c=1$. Its cost is the expected median cost
  $\sum_cp_c\,\mathrm{med}(c)$.
- A lottery has **median distortion at most $D$** for the given rankings if $\sum_cp_c\,\mathrm{med}(c)\le D\cdot\mathrm{med}(o)$
  for every consistent metric and every candidate $o$. This is the bound on the ratio in [1], written without a division. A randomized rule has median distortion at most $D$ if it
  returns such a lottery for all rankings, with any number of voters.

**What was known.** Anshelevich and Postl [2, Theorems 12 and 16] gave a randomized rule with median distortion at most $4$
and showed that no rule is better than $3$. Without a lottery the best value is $5$ for $m\ge3$ (we know this through [1] and [2]).
Kizilkaya, Kalayci, Kempe and Micha [1] recently improved both ends. Their Corollary 4 says that every randomized rule has
median distortion at least $4-3/m$ for odd $m$ and at least $4-4/m$ for even $m$. Their Corollary 3 gives a rule with
median distortion at most $4-1/m$. Their conclusion (Section 8, page 24, version 1) says:

> "This leaves a small gap, and closing this gap could be of interest, in particular if it leads to new interesting
> voting rules or insights."

The main subject of [1] is a wider family of cost measures, the percentiles of the distances, and a link to a famous open problem about directed graphs. One rule in [1] has the factor $4-1/m$ for the median and also for every higher percentile. Part 4 of our theorem improves this factor for the same percentiles. We say nothing about the open problem.

**The same question for the total distance.** Frank and Lederer [4] study the expected *total* distance. They look at rules that
use only the majority relation, that is, for any two candidates which of them more voters rank higher, or that there is a tie. They show that such a rule has distortion at least
$4-3/m$ for odd $m$ and at least $4-3/(m-1)$ for even $m$ [4, Theorem 1]. By computer they found that $4-3/m$ is attained
for odd $m\le9$ [4, Remark 2]. For all $m$ the paper [1, Corollary 6] gives the upper bound $4-1/m$ and notes that a small gap is left.

## 2. The theorem

**Theorem.**

1. *Upper bound.* For $m\ge3$ candidates and any rankings there is a lottery with median distortion at most $4-3/m$.
   It can be chosen so that it depends only on who wins each pairwise majority vote.
2. *Odd $m$.* For odd $m\ge3$ there are rankings by $m$ voters for which no lottery has median distortion below $4-3/m$.
   So the best possible value is exactly $4-3/m$.
3. *Even $m$.* For even $m\ge4$ the best possible value lies between $4-3/(m-1)$ and $4-3/m$.
4. *Other costs.* The lottery of Part 1 also has an expected total distance of at most $4-3/m$ times the total distance of every candidate, for every consistent
   metric. The same holds for the $t$-th smallest distance in place of the median, for every $t$ with $n/2<t\le n$.

Part 2 is the lower bound of [1, Theorem 7] together with Part 1. Part 3 combines Part 1 with a small remark: an additional candidate whom everybody
ranks last does not help. The remark is used in [4] for the total distance.

**Consequence.** For every odd $m\ge3$ the best distortion for the total distance among randomized rules that use only the majority relation is exactly $4-3/m$. The lower
bound is [4, Theorem 1]. The upper bound is Part 4.

For odd $m\le9$, Part 1 also follows from the computer result in [4] together with Step 1 below. What we add is a proof for every $m\ge3$. We found no earlier proof.

| Candidates $m$ | 3 | 4 | 5 | 6 | 7 | 9 |
|---|---|---|---|---|---|---|
| Lower bound | $3$ | $3$ | $3.4$ | $3.4$ | $3.571\ldots$ | $3.666\ldots$ |
| Upper bound in [1] | $3.666\ldots$ | $3.75$ | $3.8$ | $3.833\ldots$ | $3.857\ldots$ | $3.888\ldots$ |
| Upper bound here | $3$ | $3.222\ldots$ | $3.4$ | $3.5$ | $3.571\ldots$ | $3.666\ldots$ |

The entry $3.222\ldots=29/9$ for $m=4$ is slightly better than $4-3/4$. It is explained in Section 6. For $m=1$ the best value is
$1$ and for $m=2$ it is $3$ (Section 6), so the condition $m\ge3$ cannot be dropped.

## 3. A worked example

Three voters rank three candidates in a cycle: $abc$, $bca$, $cab$. Two of three prefer $a$ to $b$, two of three
prefer $b$ to $c$, and two of three prefer $c$ to $a$. Nobody stands out, and the rule draws one of the
three with probability $1/3$ each.

Suppose that $c$ is the best candidate, with median cost $1$. Then:

- $b$ beats $c$ in the majority vote, and this forces $\mathrm{med}(b)\le3$;
- $a$ beats $b$, who beats $c$, and this forces $\mathrm{med}(a)\le5$ (Step 1 below).

The expected median cost is at most $(1+3+5)/3=3$. By symmetry the same holds whoever is best, so the distortion is at
most $3=4-3/3$. The following distances are consistent with the rankings and have median costs exactly $5,3,1$:

| | $a$ | $b$ | $c$ |
|---|---|---|---|
| voter $abc$ | 5 | 5 | 5 |
| voter $bca$ | 5 | 1 | 1 |
| voter $cab$ | 3 | 3 | 1 |

The proof of the bound $4-1/m$ in [1] uses $3,3,5$ for $c,b,a$. This gives $(3+3+5)/3=11/3=4-1/3$.
The difference is that a lottery sometimes picks the best candidate itself, and then the cost is $1$,
not $3$. Counting in this way is not new. It is in the proof of [2, Theorem 15] for the median, in [4] for the total distance and in [1, Appendix B.1] for another rule.

With more candidates it is not always enough. Take six candidates in three pairs. The pairs beat each other in a cycle, and within each pair the first
beats the second. The bound $5$ holds for the three first members only (the uncovered candidates of Step 2). If a lottery uses only these, then the bounds from Step 1 give no better guarantee than $11/3$, while
$4-3/6=7/2$. So our lottery must sometimes use candidates for whom the bound is $7$. This is the main difficulty in the proof.

## 4. Proof of the upper bound

Fix the rankings, with $m\ge3$.

**Step 0. The majority tournament.** For any two candidates write $a\to b$ ("$a$ beats $b$") if more voters rank $a$ above $b$
than the other way round. If there is a tie, let the candidate who comes first in a fixed list of all candidates beat the other.
(Any choice would do for the bounds. With a fixed list the tournament depends only on the results of the pairwise votes.) So exactly one of $a\to b$, $b\to a$ holds for $a\ne b$,
and $a\to b$ implies that at least $n/2$ voters rank $a$ above $b$.

**Step 1. Paths bound costs.** *If there is a path $a\to\cdots\to o$ with $\ell$ arrows, then $\mathrm{med}(a)\le(1+2\ell)\,\mathrm{med}(o)$.*

Let $r=\mathrm{med}(o)$ and let $Q$ be the set of voters with $d(v,o)\le r$. It contains more than half of the voters. We show: if $a\to b$ and
$d(v,b)\le kr$ for all $v\in Q$, then $d(v,a)\le(k+2)r$ for all $v\in Q$. More than half of the voters are in $Q$ and at least half rank $a$ above $b$, so
some $w\in Q$ ranks $a$ above $b$. Then $d(w,a)\le d(w,b)\le kr$, and for $v\in Q$
$$
d(v,a)\le d(v,o)+d(w,o)+d(w,a)\le r+r+kr.
$$
Start with $b=o$ and $k=1$ and walk back along the path. In the end more than half of the voters are within $(1+2\ell)r$ of $a$. For $\ell=1,2$ this is
in [1, Lemmas 10 and 11], and earlier in [2, Lemmas 13 and 14] and [3]. For the total distance and all $\ell$ it is [4, Proposition 1].

**Step 2. Covering.** Say that $u$ **covers** $a$ if $u\to a$ and $u$ beats everybody whom $a$ beats. If $u$ covers $a$ and $a$ covers $b$, then $u$ covers $b$.
Nobody covers itself. Every covered candidate is covered by an **uncovered** one, for example by a coverer with the largest number of wins. Put
$$
S(a,b)=\begin{cases}3&a=b,\\1&a\to b,\\-3&b\text{ covers }a,\\-1&\text{otherwise.}\end{cases}
$$
In the last case $b\to a$ and $b$ does not cover $a$, so $a$ beats some $z$ whom $b$ does not beat. Here $z\ne b$, so $a\to z\to b$. Call $a$ **reaching** if
from $a$ there is a path with three arrows to every candidate that covers $a$. Uncovered candidates are reaching. By Step 1,
$$
\mathrm{med}(a)\le\bigl(4-S(a,o)\bigr)\,\mathrm{med}(o)\qquad\text{for reaching }a\text{ and every }o.
$$
The four cases are the costs $1,3,7,5$.

**Step 3. Two facts about $S$.**

(i) *If $u$ covers $a$ and $x\ne a,u$, then $S(x,u)\le S(x,a)$.* If $x\to u$, then also $x\to a$, since $a\to x$ would give $u\to x$. Then both values are $1$.
If $u\to x$, then $S(x,u)\le-1$, and the only way to fail is $S(x,u)=-1$, $S(x,a)=-3$. But if $a$ covers $x$, then $u$ covers $x$ and $S(x,u)=-3$.

(ii) *If $a\ne b$ and neither covers the other, then $S(a,b)+S(b,a)=0$.* One value is $1$ and the other is $-1$.

**Step 4. Key lemma.** *Let $q$ be a probability vector on the candidates. Then some reaching $a$ satisfies $\sum_bq_b\,S(a,b)\ge3/m$.*

If some $w$ beats everybody else, take $a=w$. All values $S(w,b)$ are at least $1$, and $1\ge3/m$. So assume that everybody is beaten by somebody. Put $t=1/m$.
We construct a map $\tau$ from candidates to candidates such that for every $b$

- (A) $\tau(b)=b$ or $\tau(b)$ covers $b$, and moreover $\tau(b)$ is uncovered, or $\tau(b)=b$ and $b$ is covered by exactly one candidate;
- (B) $\displaystyle\sum_{a,b}q_aq_b\,S(\tau(a),b)\ \ge\ \sum_b\bigl(6tq_b-3t^2\bigr)=6t-3t^2m=\frac3m.$

*This is enough.* The left side of (B) is an average, with weights $q_c$, of the sums $\sum_bq_bS(\tau(c),b)$. So one of them is at least $3/m$, and we take
$a=\tau(c)$. It is reaching. This is clear if it is uncovered. Otherwise it has exactly one coverer $u$. Some $y$ beats $u$. Then $y\ne a$ and $y$ does not cover $a$, and $y\to a$, because
$a\to y$ would give $u\to y$. Since $y$ does not cover $a$, there is $z$ with $a\to z\to y$. So $a\to z\to y\to u$.

*Construction.* We remove candidates group by group. Let $W$ be the set of remaining candidates. At every stage, *$W$ contains all coverers of its members*. This is true at the start.
If $W$ is not empty, it contains an uncovered $u$. Let $C(u)$ be the set of members of $W$ covered by $u$. We remove a group $G$ and define $\tau$ on it. Write
$w=\sum_{b\in G}q_b$ and
$$
\Sigma_G=\sum_{a,b\in G}q_aq_bS(\tau(a),b).
$$

- **Star.** If $C(u)$ does not have exactly one member, let $G=\{u\}\cup C(u)$ and $\tau=u$ on $G$. With $s=w-q_u$ we get $\Sigma_G=(q_u+s)(3q_u+s)$. If $C(u)$ is empty, this is
  $3q_u^2\ge6tq_u-3t^2$. Otherwise $|G|\ge3$ and $\Sigma_G\ge w^2\ge6tw-9t^2$.
- **Pair.** If $C(u)=\{a\}$ and only $u$ covers $a$, let $G=\{u,a\}$. If $q_a\le3q_u$, put $\tau=u$ on $G$, so
  $\Sigma_G=(q_u+q_a)(3q_u+q_a)\ge\frac32w^2$. If $q_a>3q_u$, put $\tau(u)=u$ and $\tau(a)=a$, so
$$
\Sigma_G=3q_u^2+3q_a^2-2q_uq_a=\tfrac32w^2+\tfrac12(q_a-3q_u)(3q_a-q_u)\ge\tfrac32w^2.
$$
  In both cases $\Sigma_G\ge6tw-6t^2$.
- **Triple.** Otherwise $C(u)=\{a\}$ and $a$ has a coverer $y\ne u$. Such a $y$ is in $W$. We may take $y$ uncovered: if every coverer of $a$ other than $u$ were covered, an uncovered coverer of
  $y$ would also cover $a$, so it would be $u$, and $y$ would be a second member of $C(u)$. If $C(y)$ does not have exactly one member, use the star of $y$. If $C(y)=\{a\}$, name the two so that
  $u\to y$, let $G=\{u,y,a\}$, and put $\tau(u)=\tau(a)=u$ and $\tau(y)=y$. Then
$$
\Sigma_G=3q_u^2+3q_y^2+q_a^2+4q_uq_a+2q_yq_a\ge w^2\ge6tw-9t^2,
$$
  because the difference to $w^2$ is $q_u^2+q_y^2+(q_u-q_y)^2+2q_uq_a$.

In every case $\Sigma_G\ge6tw-3t^2|G|$, and (A) holds on $G$. Also, *every member of $W$ that is covered by a member of $G$ is in $G$*: whatever is covered by a member of $C(u)$ is
covered by $u$, and similarly for $y$. So the set that remains again contains all coverers of its members, and we can go on until nothing is left.

*Different groups.* Let $a\in G$, and let $b$ be removed later. Put $x=\tau(a)\in G$ and $y=\tau(b)\notin G$. Neither of $x,y$ covers the other. If $x$ covered $y$, then $y$ would be covered, so $y=b$ by (A), and $b$ would be
in $G$. If $y$ covered $x$, then $x=a$ by (A), and $y$ would be the only coverer of $a$. In that case $G$ is a pair and contains this coverer, but $y\notin G$. Now (i), used twice, and (ii) give
$$
S(x,b)+S(y,a)\ \ge\ S(x,y)+S(y,x)=0 .
$$
So the terms of (B) with $a,b$ in different groups have a sum that is not negative. The terms within groups are bounded by the $\Sigma_G$. Adding up gives (B). $\square$

**Step 5. The lottery.** Consider the game in which one player picks a reaching candidate $a$, the other picks any candidate $b$, and the first receives $S(a,b)$. By Step 4 the first player
has an answer worth at least $3/m$ to every mixed strategy $q$. By the minimax theorem there is one lottery $p$ on reaching candidates with $\sum_ap_aS(a,o)\ge3/m$ for every $o$. By Step 2
$$
\sum_ap_a\,\mathrm{med}(a)\le\sum_ap_a\bigl(4-S(a,o)\bigr)\mathrm{med}(o)\le\Bigl(4-\frac3m\Bigr)\mathrm{med}(o).
$$
The lottery was found from the tournament alone, before any metric was chosen. It can be computed with one linear program. If there are several solutions, take one by a fixed rule, so that the same tournament always gives the same lottery. This proves Part 1. $\square$

**Step 6. Other costs.** Steps 2 and 5 use Step 1 and nothing else about the median. So it is enough to prove Step 1 for the other costs. For the $t$-th smallest distance with $t>n/2$ the proof of Step 1 is the same, with the $t$-th smallest distance to $o$ as $r$. Now $Q$ contains at least $t$ voters. This is more than half of all voters, and at the end all of $Q$ is within $(1+2\ell)r$ of $a$. For the total distance $D(c)=\sum_vd(v,c)$ we show, following [4, Proposition 1]: if $a\to b$, then $D(a)\le D(b)+2D(o)$ for
every candidate $o$. Along a path with $\ell$ arrows this gives $D(a)\le(1+2\ell)D(o)$.

Let $A$ be the set of voters who rank $a$ above $b$. It contains at least half of the voters. Let $w\in A$ have the smallest $d(w,o)$ in $A$, and call this number $\mu$. For $v\in A$ we have $d(v,a)\le d(v,b)$. For $v\notin A$
$$
d(v,a)\le d(v,o)+\mu+d(w,a)\le d(v,o)+\mu+d(w,b)\le d(v,b)+2d(v,o)+2\mu .
$$
At most $|A|$ voters are not in $A$, so the terms $2\mu$ add up to at most $\sum_{v\in A}2d(v,o)$. Adding everything gives the claim. This proves Part 4. $\square$

## 5. Proof of the lower bounds

**Odd $m$.** This is the construction of [1, Theorem 7], specialised to the median. Let $m=2k+1$ with $k\ge1$. Voters and candidates are both numbered $0,\dots,m-1$, and voter $i$ ranks $i,i+1,i+2,\dots$ in cyclic
order. Let $\mathrm{pos}(i,c)\in\{0,\dots,m-1\}$ be the position of $c$ in the ranking of $i$, where $0$ is the top. For a candidate $o$ put $x=\mathrm{pos}(i,o)$ and
$$
d_o(i,c)=\begin{cases}5&x>k,\\1&x\le k,\ \mathrm{pos}(i,c)\le x,\\5&x=k,\ \mathrm{pos}(i,c)>x,\\3&x<k,\ \mathrm{pos}(i,c)>x.\end{cases}
$$
In every row the values do not decrease along the ranking. All values are $1$, $3$ or $5$, so the inequality for $d$ can only fail if $d_o(v,a)=5$ and the other three values are $1$.
Then $\mathrm{pos}(v,o)\le k$, since otherwise $d_o(v,b)=5$. So voter $v$ has $o$ in position $k$ and $a$ later, which means $1\le\mathrm{pos}(o,a)\le k$. The value $d_o(w,a)=1$ means that $w$ ranks $a$ no
lower than $o$ and has $o$ in a position at most $k$. But then $a$ comes at least $m-k=k+1$ places before $o$, a contradiction.

The $k+1$ voters with $x\le k$ decide the median, because the others are at distance $5$ from everybody. This gives $\mathrm{med}(o)=1$, $\mathrm{med}(c)=5$ if $1\le\mathrm{pos}(o,c)\le k$, and $\mathrm{med}(c)=3$ if
$\mathrm{pos}(o,c)>k$. Fix $c$ and add up over all $o$: the sum is $1+5k+3k=8k+1=m(4-3/m)$. So for every lottery the average over $o$ of its expected median cost is $4-3/m$, and for some $o$ the cost is at least
$4-3/m$, while $\mathrm{med}(o)=1$. $\square$

**Even $m$.** Let $m=2k+2$ with $k\ge1$. Take the rankings above for $m-1$ candidates and add a candidate whom every voter ranks last, at distance $5$ from every voter. The inequality for $d$ and
consistency still hold, and the new candidate has median cost $5>4-3/(m-1)$. (For the total distance [4] adds a candidate in the same way.) So a lottery gains nothing by using it, and averaging over $o$ as before gives the bound $4-3/(m-1)$. $\square$

## 6. Small numbers of candidates

**Two candidates: exactly $3$.** The majority winner has median distortion at most $3$ by Step 1. For the other direction let two of three voters prefer $a$ to $b$. If these two are at $a$ and the third is at $b$, then
$\mathrm{med}(a)=0<\mathrm{med}(b)$, so a rule with finite distortion must choose $a$ with certainty. This observation is in [1, footnote 2]. The distances $(3,3),(1,1),(3,1)$ to $(a,b)$ are also consistent with these rankings, and they give
$\mathrm{med}(a)=3$ and $\mathrm{med}(b)=1$.

**Four candidates: between $3$ and $29/9$.** If some candidate beats all others, choose it. The median distortion is at most $3$. If some candidate loses to all others and the other three form a cycle, draw one of these three
with equal probabilities. The expected median cost is at most $3$ times the median cost of any candidate, including the loser. Otherwise the candidates can be named so that $0\to3$, $1\to0$, $2\to0$, $2\to1$, $3\to1$, $3\to2$. The
lottery with probabilities $\frac29,\frac19,\frac39,\frac39$ costs at most $\frac{29}9$ times the optimum, whoever is best:

| Best candidate | bounds for $0,1,2,3$ from Step 1 | expected bound |
|---|---|---|
| 0 | 1, 3, 3, 5 | $(2+3+9+15)/9=29/9$ |
| 1 | 5, 1, 3, 3 | $(10+1+9+9)/9=29/9$ |
| 2 | 5, 7, 1, 3 | $(10+7+3+9)/9=29/9$ |
| 3 | 3, 5, 5, 1 | $(6+5+15+3)/9=29/9$ |

Candidate $1$ is covered by candidate $2$, and it is $7$ away in this bound. The lottery uses it nevertheless. The rules for the median in general metric spaces in [1] and [2] use uncovered candidates only.

## 7. What Lean checks

The Lean 4 proof covers the following statements. The theorem table of this study gives the lines.

- Part 1 for every finite set of at least three candidates, every finite nonempty set of voters and all rankings without ties. The statement does not say that the lottery depends only on the tournament.
- The exact value in Part 2 as one statement: for $m=2k+1$ with $k\ge1$, the number $4-3/m$ is the least $D$ such that for all rankings some lottery has median distortion at most $D$.
  That the same rankings by $m$ voters are bad for every lottery is a separate statement (`median_distortion_ge`).
- The lower bound in Part 3.
- Part 4 as one statement: a single lottery has the factor $4-3/m$ for the $t$-th smallest distance with any $t>n/2$ and for the total distance.
- The key lemma for every tournament, and the version of the minimax theorem that is used.
- As a check of the definitions: every assignment of distances has median costs.

The following is written only: that the inequality for $d$ is equivalent to the existence of a pseudometric that extends $d$ to all voters and candidates, that is, distances that obey the triangle inequality and may be zero between different points (this is stated in [1]), the worked example, Section 6, the comparison with other papers, the remark that the
lottery depends only on the tournament, and the consequence after the theorem, which uses a lower bound from [4]. A small program checks the example, the six candidates of Section 3 and the tables of Section 6 in exact arithmetic.

## 8. Prior work and credit

The question about the median, the lower bound for odd $m$ with its construction, and the bound $4-1/m$ are due to Kizilkaya, Kalayci, Kempe and Micha [1]. The definitions are older. According to [1], the median cost was already studied in this setting by Anshelevich, Bhardwaj, Elkind, Postl and Skowron [3].

Frank and Lederer [4] treat the total distance. They bound the cost of $a$ by $1+2\ell$ times the cost of $o$, where $\ell$ is the length of a shortest path in the majority relation, and they show that the best rule that uses only this relation makes the largest expected cost of this kind as small as possible. This is the game behind our payoff $S$, although they do not call it a game. The only difference is that we do not count paths with more than three arrows. The lower bounds for the total distance and the cases $m=3,5,7,9$ are also theirs.

The use of the uncovered set and of an optimal lottery on the majority tournament goes back to the rule *Uncovered Set Min-Cover* of Anshelevich and Postl [2]. Their proof already uses the costs $1,3,5$. The bounds by $3$ and $5$ along one and two arrows are due to Anshelevich, Bhardwaj, Elkind, Postl and
Skowron [3]. We know [3] only through [1], [2] and [4].

What we add is the key lemma: in every tournament with $m\ge3$ candidates some lottery guarantees the payoff $3/m$. It turns the computer result for $m\le9$ into a proof for all $m$, and it gives the exact value for the median for every odd $m$. If no candidate is covered, the
key lemma is short: take $\tau(b)=b$ and use $\sum_bq_b^2\ge1/m$. The work is in the treatment of covered candidates.

We found no earlier proof. Novelty is not established.

## 9. Limits

- For even $m\ge4$ the exact value for the median is open here. The later study OAMD-2026-0065 treats it. The bounds in Part 3 differ by $3/(m(m-1))$.
- For high percentiles, better bounds than ours are known. The paper [1] has the factor $6-3\alpha$ for the $\alpha$-percentile and the factor $3-2/m$ for the largest distance. Its open questions about percentiles above the median remain as they are.
- For the total distance, rules that use the full rankings can have distortion below $3$ (see [1]). By [1], such rules have unbounded median distortion.
- We do not claim that our lottery is the best one for each single election.

## 10. References

[1] F. E. Kizilkaya, Y. H. Kalayci, D. Kempe and E. Micha. *The Percentile Distortion of Asymmetric Maximal Lotteries and the Surprising Equivalence to the Caccetta-Häggkvist Conjecture.*
[arXiv:2612.20914v1](https://arxiv.org/abs/2612.20914v1), 13 December 2026.

[2] E. Anshelevich and J. Postl. *Randomized Social Choice Functions Under Metric Preferences.* Journal of Artificial Intelligence Research 58 (2017), 797–827,
[doi:10.1613/jair.5340](https://doi.org/10.1613/jair.5340). We read Section 4 of the preprint [arXiv:1512.07590v2](https://arxiv.org/abs/1512.07590v2).

[3] E. Anshelevich, O. Bhardwaj, E. Elkind, J. Postl and P. Skowron. *Approximating optimal social choice under metric preferences.* Artificial Intelligence 264 (2018), 27–51.
[doi:10.1016/j.artint.2018.07.006](https://doi.org/10.1016/j.artint.2018.07.006).

[4] F. Frank and P. Lederer. *The Metric Distortion of Randomized Social Choice Functions: C1 Maximal Lottery Rules and Simulations.* AAMAS 2025, 785–793,
[doi:10.65109/nrzu4488](https://doi.org/10.65109/nrzu4488). We read Section 3 and its proofs in the preprint [arXiv:2403.18340v2](https://arxiv.org/abs/2403.18340v2).
