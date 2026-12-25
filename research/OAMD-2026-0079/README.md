# The exact worst-case regret of follow the leader

**Candidate discovery** · Online learning · OAMD-2026-0079 · version 2 · 2026-12-25

Follow the leader plays, in each round, a point that would have been best so far. Its regret, the loss compared with the best fixed point, can grow linearly. The library PEPit computes the worst case numerically, without a formula. We prove the exact value for every number of rounds, for convex Lipschitz losses on convex sets of bounded diameter, taken over all dimensions; n rounds need n dimensions. The worst game uses the corners of a regular simplex. No paper that we know asks for this value.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0079/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [PEPit, a Python library for worst-case analysis: its example for follow the leader prints a numerical worst case and says that it is not compared with any guarantee. No paper asks the question in words.](https://github.com/PerformanceEstimation/PEPit/blob/master/PEPit/examples/online_learning/online_follow_leader.py).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 2, 2026-12-25**

- The section on limits said that variants of the rule with a regularisation term are the ones used in practice. That is not true in general, and we had no source for it. The words are removed.
- The regret of the game was defined as a largest value. If the set is not closed there may be none. The text now says what the bound means in that case.
- No theorem, proof or Lean file changed.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0079-v1/research/OAMD-2026-0079)
