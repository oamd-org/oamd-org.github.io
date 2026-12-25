# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| Utility and welfare for agents who want one facility (Sections 1 and 5) | [OAMD.OneOfTwo.util](lean/Main.lean#L21) (line 21), [OAMD.OneOfTwo.welfare](lean/Main.lean#L24) (line 24) |
| The wishes of the six agents; no gain from a false position (Section 2) | [OAMD.OneOfTwo.wish](lean/Main.lean#L27) (line 27), [OAMD.OneOfTwo.PositionProof](lean/Main.lean#L30) (line 30) |
| **Theorems 1 and 2**, the six agents: places, OPT = 5/2, expected welfare at most 9/4 | [OAMD.OneOfTwo.six_agents](lean/Main.lean#L89) (line 89) |
| **Theorems 1 and 2**, the ratio is at least 10/9 | [OAMD.OneOfTwo.ratio_lower](lean/Main.lean#L158) (line 158) |
| Step 1: the four agents at the ends have total utility at most 1 | [OAMD.OneOfTwo.ends_le](lean/Main.lean#L54) (line 54) |
| Step 3: welfare in I' is at most 2 plus the utility at the true place | [OAMD.OneOfTwo.after_le](lean/Main.lean#L63) (line 63) |
| Step 4: no outcome in I' has welfare above 5/2 | [OAMD.OneOfTwo.after_opt](lean/Main.lean#L75) (line 75) |
| The model of [1] on the interval, for any number of agents (Section 1) | [Audit.Report](lean/Audit.lean#L11) (line 11), [Audit.U](lean/Audit.lean#L14) (line 14), [Audit.W](lean/Audit.lean#L18) (line 18), [Audit.Valid](lean/Audit.lean#L21) (line 21), [Audit.Rule](lean/Audit.lean#L24) (line 24), [Audit.Approx](lean/Audit.lean#L35) (line 35) |
| Strategyproof for known preferences, and in the general setting (Section 1) | [Audit.TruthfulPositions](lean/Audit.lean#L27) (line 27), [Audit.TruthfulGeneral](lean/Audit.lean#L31) (line 31) |
| Theorem 1 on the interval, with the six agents | [Audit.instance_on_interval](lean/Audit.lean#L119) (line 119) |
| Theorem 1 for known preferences and for the general setting | [Audit.known_preferences](lean/Audit.lean#L68) (line 68), [Audit.general_setting](lean/Audit.lean#L79) (line 79) |
| Section 7: the bound for divided approval with public wishes | [Audit.divided_known_preferences](lean/Audit.lean#L146) (line 146) |
| Section 6: the assumptions can be met | [Audit.hypotheses_satisfiable](lean/Audit.lean#L85) (line 85) |

## How to read the formal statements

- The two facilities are the Booleans `true` and `false`. An outcome is a pair of a facility and a point.
- A randomized rule is a map from the reports to measures on the outcomes. The theorems assume that each of these is a probability measure. Expected values are integrals.
- `six_agents` and `ratio_lower` hold in every metric space with distances at most 1 that contains `a`, `m`, `b` with distances 1, 1/2, 1/2. They speak about rules for six
  agents with fixed public wishes. A rule for all numbers of agents contains such a rule.
- `Approx F ρ` in the audit file says that for every number of agents and every valid profile the welfare of every outcome is at most ρ times the expected
  welfare of the rule. The approximation ratio is the smallest such ρ.
- `Valid` requires that every agent approves at least one facility. In the general setting a false report must also approve at least one. This makes the assumption weaker and the theorem stronger.
- In the model with divided approval each agent has two numbers that are at least 0 and add up to 1.

## What Lean does not check

- That the formal definitions match those of the two papers. AI systems compared them by reading both. No human has.
- The worked example, the upper bounds 4/3 and 3/2 in the table of Section 2, and the two examples of spaces in Section 5.
- The computed values in Section 8, among them 1.1115. The program `tests/grid10.py` checks that one in exact arithmetic, outside Lean.
- Novelty, credit and the text itself.
