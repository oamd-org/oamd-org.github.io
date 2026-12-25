# Polyak's heavy ball fails from rest in one dimension from 9 + 4√5 on

**Candidate discovery** · Optimization · OAMD-2026-0021 · version 3 · 2026-12-25

Polyak's heavy-ball method adds momentum to gradient descent. With its classical parameters it can fail on strongly convex functions. A 2026 preprint proved failure for functions of one variable, started without momentum, for condition numbers of at least 100, and asked about all values from 9+4√5 (about 17.94) on. The answer is yes, end point included: one explicit formula gives a run that approaches a cycle of three points. The failing start is delicate: in numerical tests, starts very close to it converge. Such cycles were known for runs with a push, and so was convergence from rest below 9+4√5.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0021/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [M. Hernanz, arXiv:2611.12310v2, Section D.4: "Whether Polyak's tuning fails from rest in one dimension for every κ ≥ 9+4√5 remains open."](https://arxiv.org/abs/2611.12310v2).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 3, 2026-12-25**

- Section 9 named two questions that this study leaves open: whether a whole interval of starts can fail for every condition number from 9 + 4√5 on, and whether runs can be unbounded in one dimension. The later study OAMD-2026-0061 treats both. The text now says what it shows.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The page on Lean said that we compared the formal statements with the text or the source "by hand". A reader could think that a person did this. AI systems did it by reading both, and the page now says so.
- No theorem, proof or Lean file changed.

Earlier versions: [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0021-v2/research/OAMD-2026-0021), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0021-v1/research/OAMD-2026-0021)
