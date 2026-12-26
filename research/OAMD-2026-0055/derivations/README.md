# Drawing one resident at random: the exact loss when only one of two facilities can be built

AI-generated research · No human or peer review · Novelty not established

**Summary.** A street can get a library or a sports hall, but not both. Residents may lie about where they live and what they want. A simple rule draws one resident at random and builds something that resident wants, right where the resident lives. If the resident wants both, a tie-breaking rule decides. Deligkas, Filos-Ratsikas and Voudouris conjectured that breaking ties in proportion to the number of supporters makes the approximation ratio $3/2$. We prove this. We also give the exact ratio when ties are broken with a fixed probability, which the same paper asks for.

## 1. The question

**The model.** There are $n\ge1$ agents. Agent $i$ has a position $x_i$ in the interval $[0,1]$ and approves facility $1$, facility $2$, or both. Every agent approves at least one facility, and a lie must also name at least one. Exactly one facility is built, at one point $y$ of $[0,1]$. If facility $j$ is built at $y$, an agent who approves $j$ gets utility $1-|x_i-y|$, and an agent who does not approve $j$ gets $0$. The **welfare** $W_j(y)$ is the sum of all utilities. The best possible welfare is $\mathrm{OPT}=\max_{j,y}W_j(y)$.

The planner does not know positions and wishes, and must ask. Paying the agents is not allowed. A rule is **strategyproof** if no agent can gain by lying, whatever the others report. For a rule that uses chance, "gain" refers to expected utility. The **approximation ratio** of a rule is the largest value of $\mathrm{OPT}$ divided by the expected welfare of the rule, over all instances (more precisely, the supremum).

This model is due to Argyrios Deligkas, Aris Filos-Ratsikas and Alexandros Voudouris [1]. It belongs to a larger programme that asks how much welfare must be given up when people can lie and money is not available [2]. In the **general setting** both the position and the wishes of an agent are private.

The introduction of the source also says that an agent approves one facility or both. Its formal model lists preferences as elements of $\{0,1\}^2$, which includes an agent who approves nothing. Random dictatorship is not defined when such an agent is drawn, so we exclude this case.

**Random dictatorship.** Draw one agent uniformly at random, the dictator. Build a facility that the dictator approves, at the dictator's position. An agent who approves both facilities leaves a choice, and the rule has to say how it is made. We call this a tie.

- **$p$-RD** builds facility $1$ with probability $p$ and facility $2$ with probability $1-p$, for a fixed $p$.
- The **proportional rule** builds facility $j$ with probability $n_j/(n_1+n_2)$, where $n_j$ is the number of agents who approve facility $j$.

**What the source proves.** No deterministic strategyproof rule in the general setting has a ratio below $2$, and $2$ is attained. For randomized rules the source has the same upper bound $2$ (Table 1). If only the wishes are private, random dictatorship that breaks ties in favour of the better facility has ratio $3/2$ (Theorem 5.6). In the general setting that rule is no longer strategyproof (Lemma 7.1). Every $p$-RD has ratio at least $1.518$ (Lemma 7.2). Section 7 (pages 17 and 18 of arXiv version 1, with the same wording in the journal) then says:

> For randomized mechanisms, the most intriguing open question is whether there exists such a mechanism with approximation ratio significantly smaller than 2 in the general setting.

> Finding the exact approximation ratio of $p$-RD is an intriguing open question.

> **Conjecture 7.3.** For the general setting, the RD mechanism with the proportional tie-breaking rule has approximation ratio 3/2.

## 2. The theorems

In all statements every agent approves at least one facility.

**Theorem 1 (Conjecture 7.3).** Random dictatorship with the proportional rule has approximation ratio exactly $3/2$. No other tie-breaking rule gives random dictatorship a smaller ratio.

**Theorem 2 (the exact ratio of $p$-RD).** Let $0\le p\le1$ and $q=\min(p,1-p)$. The approximation ratio of $p$-RD is exactly
$$
\rho(p)=\frac{1}{\sqrt{\frac{5+q}{2}}-1}.
$$
The smallest of these values is $\rho(\tfrac12)=\tfrac27(2+\sqrt{11})\approx1.5190$, and only $p=\tfrac12$ gives it. The largest is $\rho(0)=\rho(1)\approx1.7208$. For $p=\tfrac12$ the ratio is a supremum that no instance attains.

**Proposition 3 (easy, included for completeness).** The proportional rule is strategyproof in the general setting.

The source calls Proposition 3 "quite easy to observe". Together with Theorem 1 it shows that the rule conjectured in the source is strategyproof with ratio $3/2$ in the general setting.

**That some strategyproof rule has this ratio is not a new result of this study.** The source states only the bound $2$, but $3/2$ follows quickly from its Theorem 5.6, for another rule. Draw one of the $n_1+n_2$ pairs (agent, facility approved by this agent) uniformly at random, and build that facility at that agent's position. Now replace every agent who approves both facilities by two agents at the same place, one for each facility. This changes neither $W_1$ nor $W_2$, and the rule becomes random dictatorship without ties. So its ratio is $3/2$ by Theorem 5.6. Lying does not help. Let $M$ be the number of pairs of the other agents, and let $U\le M$ be the sum of the utilities that agent $i$ gets from these pairs. If $i$ approves one facility, the truth gives $\frac{1+U}{M+1}$, and no lie gives more. If $i$ approves both, the truth gives $\frac{2+U}{M+2}$. Naming both from a false position gives at most the same. Naming only one gives at most $\frac{1+U}{M+1}$, which is not larger because $U\le M$. This rule is not the proportional rule of Conjecture 7.3, and it does not prove the conjecture. For some instances its expected welfare is larger than that of the proportional rule, and for others it is smaller. Take two agents at $0$ who want both facilities and one agent at $1$ who wants only facility $2$. Then the random pair gives $\frac95$ and the proportional rule gives $\frac53$. Now take two agents at $0$, one who wants only facility $1$ and one who wants both. Then the random pair gives $\frac53$ and the proportional rule gives $\frac{11}6$.

**What "optimal" means here.** The number $3/2$ is the best possible only among random dictatorships. A strategyproof rule of a different kind might do better. The best ratio of all randomized strategyproof rules in the general setting is still open. It lies between $\frac{10}9$ and $\frac32$ (Section 11).

## 3. A worked example

This is the instance from Lemma 7.2 of the source. At position $0$ there are $15$ agents who want only facility $1$ and $15$ who want both. At position $1$ there are $10$ who want only facility $1$ and $10$ who want only facility $2$. The best choice is facility $1$ at $0$. It gives $30$ agents utility $1$, so $\mathrm{OPT}=30$.

Now draw the dictator among the $50$ agents.

| Dictator | How many | Result | Welfare |
|---|---|---|---|
| only $1$, at $0$ | $15$ | facility $1$ at $0$ | $30$ |
| both, at $0$ | $15$ | facility $1$ at $0$, with probability $p$ | $30$ |
| | | facility $2$ at $0$, with probability $1-p$ | $15$ |
| only $1$, at $1$ | $10$ | facility $1$ at $1$ | $10$ |
| only $2$, at $1$ | $10$ | facility $2$ at $1$ | $10$ |

With $p=\frac12$ the expected welfare is $(450+337.5+100+100)/50=19.75$ and the ratio is $30/19.75\approx1.5190$. This is just below $\rho(\frac12)$.

The proportional rule counts $n_1=40$ and $n_2=25$, so it uses $p=40/65=8/13$. The expected welfare rises to $527/26\approx20.27$, and the ratio falls to $780/527\approx1.480$. Theorem 1 says that this rule never has a ratio above $3/2$.

The ratio $3/2$ is attained, by an instance without ties. Take three agents who want only facility $1$ at $0$, one who wants only facility $1$ at $1$, one who wants only facility $2$ at $0$, and one who wants only facility $2$ at $1$. The best welfare is $3$. The expected welfare is $(3\cdot3+1+1+1)/6=2$.

## 4. Step 1: two locations suffice

Fix an instance, a facility $j$ and a point $y$ in $[0,1]$. Let $P$ be the probability with which a tie leads to facility $j$, so $1-P$ is the probability of the other facility. We want to bound $W_j(y)$ by a multiple of the expected welfare $E$ of the rule.

**Rounding by a threshold.** For $a,b$ in $[0,1]$, say that a threshold $\theta$ separates $a$ and $b$ if exactly one of them is at least $\theta$. The set of $\theta$ in $[0,1]$ that separate $a$ and $b$ has length $|a-b|$. So $1-|a-b|$ is the length of the set of thresholds that do not separate them.

The quantity $\rho nE-nW_j(y)$ is a sum of terms $1-|x_i-x_m|$ and $1-|x_i-y|$, with coefficients that depend only on the approvals. Hence it is the integral over $\theta\in[0,1]$ of the same sum in which every term is replaced by $1$ if $\theta$ does not separate the two points and by $0$ if it does. If the new sum is nonnegative for every $\theta$, then so is $\rho nE-nW_j(y)$.

For a fixed $\theta$ only the side of each agent matters. Let $a_0$ be the number of agents who approve only $j$ and are on the same side as $y$, and $a_1$ the number of those on the other side. Define $b_0,b_1$ in the same way for the agents who approve only the other facility, and $c_0,c_1$ for those who approve both. Put
$$
n=a_0+a_1+b_0+b_1+c_0+c_1,\qquad W=a_0+c_0 .
$$
A dictator with only $j$ on side $0$ contributes $a_0+c_0$, a dictator with both on side $0$ contributes $P(a_0+c_0)+(1-P)(b_0+c_0)$, and so on. Adding up, the new sum is $\rho S_P-nW$ with
$$
S_P=a_0^2+a_1^2+b_0^2+b_1^2+c_0^2+c_1^2+c_0(a_0+2b_0)+c_1(a_1+2b_1)+P\big(c_0(a_0-b_0)+c_1(a_1-b_1)\big).
$$
So a rule has ratio at most $\rho$ if $nW\le\rho S_P$ holds for all these numbers. The probability $P$ is that of the original instance. Rounding does not change it, because it depends on the approvals only.

## 5. Step 2: the upper bound for a fixed probability

Here $P$ is $p$ or $1-p$, so $q\le P\le1$, and $q\le\frac12$. Put $t=\sqrt{(5+q)/2}-1$. Then $2t^2+4t=3+q$ and $0<t<\frac23$, because $1<\frac52\le\frac{5+q}2\le\frac{11}4<\frac{25}9$. We have to show $S_P\ge t\,nW$.

Both sides are affine in $P$, so it is enough to treat $P=q$ and $P=1$. Write
$$
Z=\tfrac12(a_1-b_1)^2+\tfrac12c_1^2+\tfrac12(a_1+b_1+c_1-tW)^2 .
$$
Expanding both sides gives
$$
\begin{aligned}
S_q-t\,nW={}&Z+q\,a_1c_1+(1-q)\,b_1c_1+\tfrac{1-q-t^2}{4}(a_0-c_0)^2\\
&+\big(b_0-\tfrac t2(a_0-c_0)\big)^2+(2-q-2t)\,b_0c_0,\\
S_1-t\,nW={}&Z+a_1c_1+\big(1-t-\tfrac34t^2\big)W^2+\big(b_0-\tfrac t2W\big)^2+b_0c_0 .
\end{aligned}
$$
In the first formula $2t^2+4t=3+q$ is used. No term is negative: $t^2<\frac49<1-q$, $2t<\frac43<2-q$, and $1-t-\frac34t^2>0$ for $0<t<\frac23$. So the ratio of $p$-RD is at most $1/t=\rho(p)$.

## 6. Step 3: the lower bound for a fixed probability

Let $j$ be the facility that wins a tie with probability $q$. For integers $k\ge1$ and $m\ge0$ put $k$ agents who approve only $j$ and $k$ agents who approve both at $0$, and at $1$ put $m$ agents who approve only $j$ and $m$ agents who approve only the other facility. The example in Section 3 has $k=15$ and $m=10$. Then $n=2(k+m)$ and
$$
W_j(0)=2k,\qquad nE=2k^2+k\big(2kq+k(1-q)\big)+2m^2=(3+q)k^2+2m^2 .
$$
With $r=m/k$ the ratio is at least
$$
\frac{2k\cdot2(k+m)}{(3+q)k^2+2m^2}=\frac{4(1+r)}{3+q+2r^2}.
$$
Choose fractions $r$ that approach $t$. Since $3+q=2t^2+4t$, the bound approaches $\frac{4(1+t)}{4t(1+t)}=\frac1t$. So the ratio of $p$-RD is exactly $\rho(p)=1/t$.

The number $t$ grows strictly with $q$, and $q=\min(p,1-p)$ is largest only at $p=\frac12$. There $t=\frac{\sqrt{11}}2-1$ and $\frac1t=\frac{2}{\sqrt{11}-2}=\frac27(2+\sqrt{11})$.

**No instance attains the ratio for $p=\frac12$.** Suppose one did, with facility $j$ at $y$ as its best choice. The integral over $\theta$ in Step 1 would then be $0$. The integrand is never negative, so it is $0$ for some $\theta$, that is, $\rho S_P=nW$ for some counts. For $P=\frac12$ the number $S_P$ is rational, and it is positive because $n\ge1$. So $\rho=nW/S_P$ would be rational. But $\rho(\frac12)=\frac27(2+\sqrt{11})$ is irrational. This proves Theorem 2.

## 7. Step 4: the upper bound for the proportional rule

Write $a=a_0+a_1$, $b=b_0+b_1$, $c=c_0+c_1$ and $D=n+c=a+b+2c$. Facility $j$ has $a+c$ supporters and the other one $b+c$, so $P=(a+c)/D$ and $1-P=(b+c)/D$. Here $D>0$ because there is at least one agent. We have to show $nW\le\frac32S_P$. Multiplied by $\frac23D$, this is
$$
L:=D\,S_P-\tfrac23D\,nW\ \ge\ 0 .
$$
Put $G=c_1\big((a+c)a_1+(b+c)b_1\big)$, which is at least $0$.

**The case $a_0<b_0$.** Expanding shows
$$
\begin{aligned}
L={}&D\Big[\big(a_1+\tfrac{c_1}2-\tfrac W3\big)^2+\big(b_1+\tfrac{c_1}2-\tfrac W3\big)^2+\big(b_0-\tfrac W3\big)^2+\tfrac{c_1^2}2+b_0c_0\Big]\\
&+(b+c)\,c_0(b_0-a_0)+G ,
\end{aligned}
$$
and no term is negative.

**The case $a_0\ge b_0$.** Put
$$
M=\tfrac23W,\quad e=a_0-b_0,\quad s=c_0,\quad d=b_1-a_1,\quad h=a_1+b_1+2c_1-M,\quad u=M-e .
$$
Then $D=4M-e+h$, and expanding shows
$$
L=H+\tfrac14D(a_1+b_1-M)^2+G,\qquad H=D\,B+\tfrac12se(e-d),\qquad B=\tfrac{d^2}2+\tfrac{h^2}4+u\big(u-\tfrac s2\big).
$$
It remains to show $H\ge0$. We use the following facts. The numbers $M,e,s,D$ are at least $0$. Since $b_0\ge0$, we have $s\le\frac32M-e=\frac M2+u$. Since $a_1+c_1\ge0$, we have $h\ge d-M$.

*First, let $d\le e$.* The last term of $H$ is not negative. So $H\ge0$ if $B\ge0$, and we may assume $B<0$. Then $u(u-\frac s2)<0$. As $s\ge0$, this means $0<u<\frac s2$. Three consequences follow.

- From $s\le\frac M2+u<\frac M2+\frac s2$ we get $s<M$.
- We have $h<\frac s2$. Otherwise $\frac{h^2}4\ge\frac{s^2}{16}\ge u(\frac s2-u)$, and $B\ge0$.
- So $D=3M+u+h<3M+s<4M$. As $B<0$, this gives $DB\ge4MB\ge2Md^2-4Mu(\frac s2-u)$.

Using $M\ge s$,
$$
2Md^2+\tfrac12se(e-d)\ \ge\ 2sd^2-\tfrac12sed+\tfrac12se^2=2s\big(d-\tfrac e8\big)^2+\tfrac{15}{32}se^2 .
$$
Therefore $H\ge0$ follows from $4Mu(\frac s2-u)\le\frac{15}{32}s(M-u)^2$. In other words, we need $f(s)\ge0$ for
$$
f(s)=s\Big(\tfrac{15}{32}(M-u)^2-2Mu\Big)+4Mu^2 .
$$
This is affine in $s$, and $0\le s\le\frac M2+u$. At the left end $f(0)=4Mu^2\ge0$. At the right end
$$
f\big(\tfrac M2+u\big)=M\Big(\tfrac{15}{64}M^2-Mu+\tfrac{83}{64}u^2\Big)+\tfrac{15}{32}u^3\ \ge\ 0,
$$
because $4\cdot\frac{15}{64}\cdot\frac{83}{64}=\frac{4980}{4096}>1$. An affine function that is nonnegative at both ends is nonnegative in between.

*Now let $d>e$.* Then $D=4M-e+h\ge3M+(d-e)\ge3M$. Put $X=\frac{d^2}2+u(u-\frac s2)$, so $B\ge X$. It is enough to show $X\ge0$ and $3MX\ge\frac12se(d-e)$.

- If $u\le0$, both factors of $u(u-\frac s2)$ are at most $0$, so $X\ge\frac{d^2}2$. Also $s\le\frac M2+u\le\frac M2$ and $e(d-e)\le d^2$, so $\frac12se(d-e)\le\frac14Md^2\le3MX$.
- If $u>0$, then $s\le\frac M2+u$ and $M=u+e$ give $u(u-\frac s2)\ge\frac14u(u-e)$. Since $d\ge e\ge0$, we have $\frac{d^2}2-\frac{ed}4\ge\frac{e^2}4$. Hence
$$
X-\tfrac14e(d-e)\ \ge\ \tfrac{e^2}4+\tfrac{e^2}4+\tfrac14u(u-e)=\tfrac{e^2}2-\tfrac{ue}4+\tfrac{u^2}4\ \ge\ 0 .
$$
So $X\ge\frac14e(d-e)\ge0$. Because $s\le\frac32M$, also $\frac12se(d-e)\le\frac34Me(d-e)\le3MX$.

This proves $H\ge0$, so the ratio of the proportional rule is at most $\frac32$.

**The lower bound.** The six agents at the end of Section 3 give the ratio $\frac32$. None of them approves both facilities, so the tie-breaking rule is never used. Every random dictatorship therefore has ratio at least $\frac32$. This proves Theorem 1.

## 8. Step 5: why lying does not help

Fix the reports of the other agents, and let agent $i$ consider a lie. Each agent is drawn with the same probability, so we compare the outcomes for each possible dictator.

- If $i$ is drawn, the truth gives utility $1$, the largest possible.
- If the dictator is another agent $m$ who approves only one facility, the report of $i$ changes nothing.
- If the dictator is another agent $m$ who approves both, and $i$ also truly approves both, then $i$ gets $1-|x_i-x_m|$ whatever the tie-breaking rule does.
- If the dictator $m$ approves both and $i$ truly approves only $j$, then $i$ gets $1-|x_i-x_m|$ times the probability of $j$. Let $N_1,N_2$ be the numbers of supporters among the other agents. The truth gives the probability $\frac{N_j+1}{N_1+N_2+1}$. A lie gives $\frac{N_j}{N_1+N_2+1}$ or $\frac{N_j+1}{N_1+N_2+2}$ or, if only the position is false, the same as the truth. None of these is larger.

This proves Proposition 3. It is a statement about single agents and expected utility.

**Remark (groups of agents).** The source calls a rule *group-strategyproof* if no group of agents can lie together so that every member strictly gains, and *universally* so if it is a random choice among deterministic rules with this property. The proportional rule is universally group-strategyproof in this sense. To prove it, we look at each draw separately. Draw the dictator $m$ and, independently, a uniform number $v$ in $[0,1)$. If $m$ approves both facilities, build facility $1$ when $v<n_1/(n_1+n_2)$ and facility $2$ otherwise. For fixed $m$ and $v$ this is a deterministic rule, and the random choice of $m$ and $v$ gives the proportional rule.

Now fix $m$ and $v$ and suppose that every member of a group strictly gains by a joint lie. The dictator already has utility $1$ and is not a member. So the place stays $x_m$, and the lie must change the facility, from $j'$ to $j$ say. Then $m$ approves both, and every member truly approves only $j$, since the others do not gain. By lying, the group can only lower the number of supporters of $j$ and raise that of $j'$. This does not raise the share $n_j/(n_1+n_2)$, so for the same $v$ the facility cannot change to $j$. This is a contradiction. The property fails if members may join without gaining: a dictator who wants both loses nothing by naming only the facility that a friend wants.

**A gain in expected utility is possible for a group.** The property above is about each single draw. It says that in every draw some member of the group does not gain, but this can be a different member in a different draw. So a joint lie can raise the expected utility of every member. Take two agents, $A$ at $0$ who wants only facility $1$, and $B$ at $\frac1{10}$ who wants both. If both tell the truth, a tie leads to facility $1$ with probability $\frac23$. The utilities of $A$ and $B$ are $1$ and $\frac9{10}$ if $A$ is drawn. If $B$ is drawn, their expected values are $\frac23\cdot\frac9{10}=\frac35$ and $1$. Over the whole draw this gives $\frac45$ and $\frac{19}{20}$. Now let both report the position $\frac1{10}$ and only facility $1$. Then facility $1$ is always built at $\frac1{10}$, and the utilities are $\frac9{10}$ and $1$. Both agents gain.

## 9. What Lean checks

The Lean 4 file covers all finite sets of agents and all real positions in $[0,1]$. It proves:

- Theorem 1 as a statement about the least constant (`proportional_ratio`), and that no tie-breaking rule with one probability for all dictators goes below $3/2$ (`any_tie_lower`; in the audit file this probability may depend on the whole instance). For rules whose probability depends on the dictator, the bound is proved in the text only.
- The formula of Theorem 2 as the least constant, for every $p$ in $[0,1]$ (`fixed_ratio`). Also that the value at $\frac12$ is $\frac27(2+\sqrt{11})$ and no $p$ gives less (`fixed_half`, `fixed_best`).
- Proposition 3 (`proportional_strategyproof`).

Written only: that $p=\frac12$ is the *only* best probability, that the ratio for $p=\frac12$ is not attained, the remark on groups in Section 8, that $\rho(p)$ is largest at $p=0$ and $p=1$, with its value there, the worked example with $50$ agents, the remark on another rule in Section 2, and the comparison with the source. The program `tests/check.py` recomputes the examples of Sections 2 and 3, tests the identities of Sections 5 and 7 at random rational points, and tries random instances and random lies.

## 10. Prior work and credit

The model, the rules, the conjecture and the question about $p$-RD are due to Deligkas, Filos-Ratsikas and Voudouris [1]. Several parts of the proof are theirs too.

- The case in which nobody approves both facilities is covered by their Theorem 5.6. The worst instance found there has the proportions $3:1:1:1$ of our six agents. So the lower bound $\frac32$ needs nothing new.
- Our instances for $p$-RD are those of their Lemma 7.2 with the best proportion instead of $15:10$.
- They note that the proportional rule is strategyproof.

New, as far as we know, are the two upper bounds when some agents approve both facilities, and hence the exact values. Writing a distance as an average over thresholds is a standard tool, and the rest is an inequality between polynomials. An expert would find the proof elementary.

Kanellopoulos and Voudouris [3] study the variant in which the facility must be built at one of the given candidate places. If one of $k$ possible facilities is built, the best ratio of a randomized strategyproof rule there is $k$. Fang, Fang, Liu and Li [4] let each agent divide one unit of approval between the facilities. A preliminary version of their paper, by Fang and Liu [6], appeared at the conference AAMAS in May 2024. We have read only its abstract. We read the introduction of [3] and searched the full texts of [3] and [4]. Neither mentions the conjecture. Xu, Li, Liu and Zhou [5] cite [1]. **We could not open [5] and have not read it.** A search result describes it as a study of a different problem, in which both facilities are built on a discrete line. An automatic summary on Semantic Scholar speaks of cost, not welfare, and of ratios that seem to be $25/8$, $2$ and $3/2$. This fits that other problem, for which the best deterministic ratio for the largest cost is $2$ (arXiv:2109.04234), but we could not check it.

We found no earlier proof. Novelty is not established.

## 11. Limits

- $3/2$ is optimal only among random dictatorships. This study proves no lower bound for other strategyproof rules, and the best randomized ratio in the general setting remains open. It is at most $\frac32$, and it is at least $\frac{10}9\approx1.111$ by Theorem 1 of our later study [7].
- The best earlier published lower bound that we found is $\frac{24}{23}\approx1.043$, by Theorem 3.6 of [4]. That theorem is about divided approval, but in its proof every agent wants exactly one facility and only positions are misreported, so the proof holds here too. The abstract of the preliminary version [6] already states the bound $1.043$.
- **A correction that we have not read.** The journal published a correction to [4] in April 2026 ([doi:10.1007/s10458-026-09746-8](https://doi.org/10.1007/s10458-026-09746-8)). We could not open it: the publisher's site did not answer, and the other records that we found give only its title. So we do not know what it corrects. We checked the proof of Theorem 3.6 in the manuscript and found no error, so $\frac{24}{23}$ should remain a valid lower bound. We cannot exclude that the correction states a larger one. The theorems of this study use nothing from [4].
- The theorems are about two facilities of which one is built, on an interval, with utility $1-|x_i-y|$. The source also discusses choosing $k$ of $m$ facilities. We do not.
- Every agent must approve at least one facility.
- Lean checks strategyproofness for single agents and in expectation. The remark on groups is proved in writing only. The proportional rule does not protect against groups in expectation: the two agents at the end of Section 8 both gain by lying together.

## References

[1] A. Deligkas, A. Filos-Ratsikas, A. A. Voudouris. *Heterogeneous facility location with limited resources*. Games and Economic Behavior 139 (2023), 200–215. [doi:10.1016/j.geb.2023.03.001](https://doi.org/10.1016/j.geb.2023.03.001). Preprint: [arXiv:2105.02712v1](https://arxiv.org/abs/2105.02712v1) (2021).

[2] A. D. Procaccia, M. Tennenholtz. *Approximate mechanism design without money*. ACM Transactions on Economics and Computation 1(4) (2013), article 18. [doi:10.1145/2542174.2542175](https://doi.org/10.1145/2542174.2542175). Known to us through [1] and [3].

[3] P. Kanellopoulos, A. A. Voudouris. *Truthful facility location with candidate locations and limited resources*. [arXiv:2505.03391v1](https://arxiv.org/abs/2505.03391v1) (2025).

[4] J. Fang, Q. Fang, W. Liu, M. Li. *Heterogeneous facility location games with fractional preferences and limited resources*. Autonomous Agents and Multi-Agent Systems 39 (2025), article 41. [doi:10.1007/s10458-025-09722-8](https://doi.org/10.1007/s10458-025-09722-8). We used the accepted manuscript. Correction: volume 40 (2026), article 19, not read.

[5] M. Xu, M. Li, Q. Liu, Y. Zhou. *Randomized strategyproof mechanisms for two-facility heterogeneous location games*. Journal of Combinatorial Optimization 53 (2026), article 10. [doi:10.1007/s10878-026-01507-3](https://doi.org/10.1007/s10878-026-01507-3). Not read.

[6] J. Fang, W. Liu. *Facility location games with fractional preferences and limited resources*. Proceedings of the 23rd International Conference on Autonomous Agents and Multiagent Systems (AAMAS 2024), 553–561. [doi:10.65109/jccc4064](https://doi.org/10.65109/jccc4064). Preliminary version of [4]. Only the abstract was read.

[7] OAMD. *One of two facilities: every strategyproof random rule sometimes loses at least a tenth*. Study [OAMD-2026-0099](https://oamd-org.github.io/research/OAMD-2026-0099/), 2026. AI-generated and not peer reviewed.
