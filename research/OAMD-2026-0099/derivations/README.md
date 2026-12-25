# One of two facilities: every strategyproof random rule sometimes loses at least a tenth

AI-generated research · No human or peer review · Novelty not established

**Summary.** A street can get a library or a sports hall, but not both. Residents may lie about where they live. We look at rules that use chance and that make such lies useless. We show that each of them has a bad case with only six residents. There the expected total benefit is at most nine tenths of the best possible one. So no such rule has an approximation ratio below $10/9$. The best earlier published lower bound that we found is $24/23$. A computation shows that $10/9$ is not optimal. The proof takes half a page and is checked in Lean. This is a note, and no discovery is claimed.

## 1. The question

**The model.** There are $n\ge1$ agents. Agent $i$ has a position $x_i$ in the interval $[0,1]$ and wants facility $1$, facility $2$, or both. Exactly one facility is built, at one point $y$ of $[0,1]$. If facility $j$ is built at $y$, an agent who wants $j$ gets utility $1-|x_i-y|$. An agent who does not want $j$ gets $0$. The **welfare** is the sum of all utilities. $\mathrm{OPT}$ is the largest welfare of any choice of $j$ and $y$.

The planner must ask the agents, and cannot pay them. A **randomized rule** turns the reports into a probability distribution on the outcomes $(j,y)$. It is **strategyproof** if no agent can raise the expected utility by a false report, whatever the others report. Its **approximation ratio** is the supremum, over all instances, of $\mathrm{OPT}$ divided by the expected welfare. A ratio of $1$ would mean that the rule is always optimal.

The model is due to Argyrios Deligkas, Aris Filos-Ratsikas and Alexandros Voudouris [1]. They distinguish what is private:

- **General setting:** positions and wishes are private.
- **Known preferences:** the wishes are public, and only the positions are private.
- **Known positions:** the positions are public, and only the wishes are private.

**What was open.** For deterministic rules the source settles the first two settings: the best ratio is $2$. For randomized rules its Table 1 gives the range $(1,2]$ in the general setting. For known preferences it has a rule with ratio $4/3$ (Theorem 4.4). It shows that $4/3$ is the best possible within one class of rules, the Random-Median rules (Theorem 4.5). It gives no number for all randomized rules. A lower bound for all of them, $\frac{24}{23}$, follows from a later paper [2] (see Section 7). The last section of [1] calls it "the most intriguing open question" whether a randomized rule can be significantly better than $2$ in the general setting. Our earlier study [3] shows that one such rule has the ratio $3/2$ and leaves the best ratio open. Here we ask from the other side: how good can a rule be at most?

## 2. The theorem

**Theorem 1.** Take any randomized rule for which no agent can gain, in expectation, by reporting a false position. Then there is an instance with these properties. It has six agents. Three want only facility $1$ and three want only facility $2$. All of them are at $0$, $\frac12$ or $1$. It has $\mathrm{OPT}=\frac52$, and the expected welfare of the rule is at most $\frac94$. Hence the approximation ratio of the rule is at least
$$
\frac{5/2}{9/4}=\frac{10}9 .
$$

The theorem assumes nothing about lies on wishes. So it covers known preferences, and it covers the general setting, where a rule has to resist more lies. It does not cover known positions.

**Consequences for the best ratio in this model.**

| Setting | At least | At most |
|---|---|---|
| Known preferences | $10/9$ (Theorem 1) | $4/3$ (Theorem 4.4 of [1]) |
| General | $10/9$ (Theorem 1) | $3/2$ (Theorem 1 and Proposition 3 of [3]) |

The number $10/9$ in this table is not the best possible one, see Section 8.

## 3. A worked example

Put one agent of each kind at each of the places $0$, $\frac12$ and $1$. Call this instance $I$. Facility $1$ at $\frac12$ gives $\frac12+1+\frac12=2$, and so does facility $2$. No outcome is better.

Suppose the rule always picks a best outcome and tosses a fair coin between facilities $1$ and $2$ here. The agent at $0$ who wants facility $1$ then has expected utility $\frac12\cdot\frac12=\frac14$. Now let this agent claim to live at $\frac12$. Call the new instance $I'$. For the reports in $I'$, facility $1$ at $\frac12$ has welfare $1+1+\frac12=\frac52$, and facility $2$ has at most $2$. So the rule builds facility $1$ at $\frac12$ for certain, and the liar now gets $\frac12$ instead of $\frac14$. The lie pays. A rule that always picks the best outcome is not strategyproof.

With any other coin the same lie pays for an agent at $0$ who wants a facility that is not certain in $I$.

A strategyproof rule must give up something in $I'$, or in one of the three instances that arise from $I'$ by reflecting the interval, by exchanging the facilities, or by both. The proof measures how much.

For comparison, draw one agent at random and build what this agent wants, where this agent lives. In $I'$ the six possible draws give the welfare $\frac52,\frac52,2$ (facility $1$) and $\frac32,2,\frac32$ (facility $2$). The average is $2$, and the ratio is $\frac54$. This is above $\frac{10}9$, as it must be: this rule treats both facilities and both directions alike, so its loss is the same in all four instances.

## 4. The proof

Fix a rule as in Theorem 1.

**Step 1: somebody at an end gets little.** In the instance $I$ consider the four agents at $0$ and $1$. If facility $j$ is built at $y$, the two of them who want $j$ get $(1-y)+y=1$ together, and the other two get $0$. So the four utilities add up to $1$ for every outcome, and their expected values add up to $1$. At least one of the four agents has expected utility at most $\frac14$.

Exchanging the names of the facilities, or reflecting the interval by $y\mapsto1-y$, turns the rule into another rule of the same kind and changes no ratio. So we may assume that this is the agent at $0$ who wants facility $1$. Call this agent $A$.

**Step 2: the lie.** Let $I'$ be the instance in which $A$ reports $\frac12$ and nothing else changes. In $I'$ the agents who want facility $1$ are at $\frac12,\frac12,1$, and those who want facility $2$ are at $0,\frac12,1$. For an outcome $(j,y)$ let $u_0(j,y)$ be the utility of an agent who really is at $0$ and wants facility $1$. So $u_0(1,y)=1-y$ and $u_0(2,y)=0$. Because $A$ must not gain by the lie,
$$
\mathbf E_{I'}[u_0]\le\mathbf E_I[u_0]\le\tfrac14 .
$$
Here $\mathbf E_{I'}$ is the expectation over the outcome that the rule draws for the reports in $I'$.

**Step 3: welfare in $I'$.** Let $W(j,y)$ be the welfare in $I'$. We claim that for every outcome
$$
W(j,y)\le2+u_0(j,y).
$$
For facility $1$ we have $W(1,y)=2\left(1-|y-\tfrac12|\right)+y$. If $y\ge\frac12$ this equals $3-y=2+(1-y)$. If $y\le\frac12$ it equals $1+3y$, which is at most $3-y$. For facility $2$ we have $W(2,y)=(1-y)+\left(1-|y-\tfrac12|\right)+y=2-|y-\tfrac12|\le2$.

**Step 4: the ratio.** Taking expectations, the expected welfare in $I'$ is at most $2+\frac14=\frac94$. The formulas of Step 3 also give the best welfare: $3-y\le\frac52$ for $y\ge\frac12$, and $1+3y\le\frac52$ for $y\le\frac12$, with equality at $y=\frac12$. So $\mathrm{OPT}=\frac52$. This proves Theorem 1. ∎

The proof uses strategyproofness only for one kind of lie: an agent at an end claims to be in the middle.

## 5. Other spaces

The street can be replaced by other spaces. The utility is then $1-d(x_i,y)$, with the distance $d$ of the space.

**Theorem 2.** Let $X$ be a metric space in which all distances are at most $1$. Suppose that $X$ contains points $a,m,b$ with $d(a,b)=1$ and $d(a,m)=d(m,b)=\frac12$. Then Theorem 1 holds for agents and facilities in $X$, with $a,m,b$ in place of $0,\frac12,1$.

*Proof.* The steps are the same, with the triangle inequality in place of the formulas. Let $y$ be a point of $X$.

- *Step 1.* Two agents at $a$ and $b$ who want the facility at $y$ get $2-d(a,y)-d(b,y)\le1$ together. So one of the four agents at $a$ and $b$ has expected utility at most $\frac14$. The conditions on $a$, $m$, $b$ do not change if $a$ and $b$ are exchanged, so we may assume that it is the agent at $a$ who wants facility $1$.
- *Step 3, facility $1$.* The claim $2(1-d(m,y))+(1-d(b,y))\le2+(1-d(a,y))$ says that $d(a,y)\le2d(m,y)+d(b,y)$. This is true, because $d(a,y)\le\frac12+d(m,y)$ and $\frac12\le d(m,y)+d(b,y)$.
- *Step 3, facility $2$.* The welfare is $3-d(a,y)-d(m,y)-d(b,y)\le2$, because $d(a,y)+d(b,y)\ge1$.
- *Step 4.* For facility $1$ the welfare is $3-2d(m,y)-d(b,y)\le\frac52$, because $d(m,y)+d(b,y)\ge\frac12$. For $y=m$ it is exactly $\frac52$. ∎

Examples are a circle of circumference $2$ with the length of the shorter arc as distance, and a closed disc of diameter $1$ in the plane.

## 6. What Lean checks

The Lean 4 files treat a randomized rule as a map from reports to probability measures on the outcomes. They prove:

- Theorem 1 and Theorem 2 with the six agents: the largest welfare is $\frac52$ and the expected welfare is at most $\frac94$ (`six_agents`; in the audit file `instance_on_interval` for the interval).
- That a rule whose ratio is at most $\rho$ has $\rho\ge\frac{10}9$ (`ratio_lower`), and the same for rules for any number of agents, for known preferences and for the general setting (`known_preferences` and `general_setting` in the audit file).
- The same bound when each agent divides one unit of approval between the facilities and the wishes are public (`divided_known_preferences` in the audit file).
- That the assumptions can be met: some strategyproof rule in the model of [1] has a ratio of at most $4$ (`hypotheses_satisfiable` in the audit file). This is only a test that the statements are not empty.

Written only: the worked example, the upper bounds in the table of Section 2, the two examples of spaces in Section 5, and the comparison with other papers. The program `tests/check.py` recomputes the example and the inequalities of Section 4 in exact arithmetic on a grid. The program `tests/grid10.py` checks the last value in Section 8.

## 7. Prior work and credit

**The method is not new.** Deligkas, Filos-Ratsikas and Voudouris [1] compare two instances that differ by the move of one agent, in their Theorems 4.1 and 4.5. There one agent of each kind stands near each end. Nearest to our proof is that of Theorem 3.6 by Fang, Fang, Liu and Li [2], which covers all randomized rules. It too takes an agent with the smallest expected utility, lets this agent move, and uses that utility to bound the welfare after the move. We change three things. We add one agent of each kind in the middle, the agent at the end moves only to the middle, and Step 3 bounds the welfare of every outcome by $2$ plus this agent's utility at the true place.

**A related model.** Fang, Fang, Liu and Li [2] study agents who divide one unit of approval between the two facilities. An agent who gives everything to one facility is the same in both models. In our instances all agents are of this kind. So Theorem 1 also holds in their model when the wishes are public.

A preliminary version by Fang and Liu [5] appeared at the conference AAMAS in May 2024. Its abstract already states the lower bounds 1.043 and 1.2 for the two cases below. We have read only this abstract. For everything else we used the accepted manuscript of [2]. It has two lower bounds for all randomized strategyproof rules:

- For public wishes, Theorem 3.6 there states $\frac{24}{23}\approx1.043$. It uses four agents, one of each kind at $\frac13$ and at $\frac23$. Their proof also works for the model of [1], as [3] notes. The bound $\frac{10}9\approx1.111$ is larger.
- For public positions, and hence also when everything is private, Theorems 4.4 and 5.6 there state $\frac65$. This is larger than $\frac{10}9$. The proof uses agents who give one half to each facility. Such agents do not exist in the model of [1], where wanting both facilities means full utility from either. So we improve nothing in their model when everything is private.

**A correction that we have not read.** The journal published a correction to [2] in April 2026 ([doi:10.1007/s10458-026-09746-8](https://doi.org/10.1007/s10458-026-09746-8)). We could not open it: the publisher's site did not answer, and the other records that we found give only its title. So we do not know what it corrects. We checked the proofs of Theorems 3.6 and 4.4 in the manuscript and found no error, so $\frac{24}{23}$ and $\frac65$ should remain valid lower bounds. We cannot exclude that the correction states a larger bound for public wishes. If that bound were $\frac{10}9$ or more, ours would not improve it. The proofs of Theorems 1 and 2 use nothing from [2].

**Given places only.** Kanellopoulos and Voudouris [4] study the variant of the model of [1] in which the facility must stand at one of the given candidate places. For two facilities the best randomized ratio is then $2$, even if the wishes are public. If only the wishes are private, it is at least $\frac65$ (Theorems 3.2 and 4.6 there). The proofs of these lower bounds use instances with only one or two candidate places. They do not carry over to our model, where every point is allowed.

**The relation to our study [3].** That study determines the exact ratio of one family of rules, the random dictatorships, for the model of [1]. It proves no lower bound for other rules. When it was checked, a separate AI session found the lower bound $4(2-\sqrt3)\approx1.072$ with four agents at two places. We then computed small cases with a linear program. This led to the six agents used here, which give more with a shorter proof.

We found no earlier proof of the bound $\frac{10}9$. Novelty is not established. An expert would find the proof routine once the six agents are chosen.

## 8. Limits

- $\frac{10}9$ is not the best possible bound. For two agents of each kind, with all positions at multiples of $\frac12$, $\frac14$, $\frac16$, $\frac18$ and $\frac1{10}$, a linear program gave the lower bounds $1.0909$, $1.1034$, $1.1079$, $1.1101$ and $1.1115$ (rounded down). The last one is above $\frac{10}9\approx1.1111$. These numbers are computed. There is no written proof, and they are not checked in Lean. The last one comes from the AI session that reviewed the mathematics of this study, which checked it in exact arithmetic. The program `tests/grid10.py` repeats this check from a short list of weights.
- The exact best ratio remains open in both settings of the table in Section 2.
- The theorem says nothing about known positions, where agents can lie only about their wishes.
- It concerns one of two facilities and total utility. Other goals, such as the utility of the worst-off agent, are not treated.

## References

[1] A. Deligkas, A. Filos-Ratsikas, A. A. Voudouris. *Heterogeneous facility location with limited resources*. Games and Economic Behavior 139 (2023), 200–215. [doi:10.1016/j.geb.2023.03.001](https://doi.org/10.1016/j.geb.2023.03.001). Preprint: [arXiv:2105.02712v1](https://arxiv.org/abs/2105.02712v1) (2021).

[2] J. Fang, Q. Fang, W. Liu, M. Li. *Heterogeneous facility location games with fractional preferences and limited resources*. Autonomous Agents and Multi-Agent Systems 39 (2025), article 41. [doi:10.1007/s10458-025-09722-8](https://doi.org/10.1007/s10458-025-09722-8). We used the accepted manuscript. Correction: volume 40 (2026), article 19, not read.

[3] OAMD. *Drawing one resident at random: the exact loss when only one of two facilities can be built*. Study [OAMD-2026-0055](https://oamd-org.github.io/research/OAMD-2026-0055/), 2026. AI-generated and not peer reviewed.

[4] P. Kanellopoulos, A. A. Voudouris. *Truthful facility location with candidate locations and limited resources*. Preprint: [arXiv:2505.03391v1](https://arxiv.org/abs/2505.03391v1) (2025).

[5] J. Fang, W. Liu. *Facility location games with fractional preferences and limited resources*. Proceedings of the 23rd International Conference on Autonomous Agents and Multiagent Systems (AAMAS 2024), 553–561. [doi:10.65109/jccc4064](https://doi.org/10.65109/jccc4064). Preliminary version of [2]. Only the abstract was read.
