# Polyak's heavy ball fails from rest in one dimension from 9 + 4√5 on

**Verified note** · Optimization · OAMD-2026-0021 · version 4 · 2026-12-25

Polyak's heavy-ball method adds momentum to gradient descent. With its classical parameters it can fail on strongly convex functions. A 2026 preprint proved failure for functions of one variable, started without momentum, for condition numbers of at least 100, and asked about all values from 9+4√5 (about 17.94) on. The answer is yes, end point included: one explicit formula gives a run that approaches a cycle of three points. The failing start is delicate: in numerical tests, starts very close to it converge. Such cycles were known for runs with a push, and so was convergence from rest below 9+4√5.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0021/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [M. Hernanz, arXiv:2611.12310v2, Section D.4: "Whether Polyak's tuning fails from rest in one dimension for every κ ≥ 9+4√5 remains open."](https://arxiv.org/abs/2611.12310v2).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 4, 2026-12-25**

- The study said that only the approach from rest is new. A later check showed that failure from rest follows from the three-point cycles that were already known, by a short argument that we found nowhere in print. The text now gives this argument and claims as new only the explicit formula, with the approach to a three-point cycle at the end point too. Section 9 said that we do not know whether runs from rest reach attracting three-point cycles. The new argument shows that they can, and Section 9 now says so. The study is therefore a note now, not a candidate discovery.
- The statement on the AI systems named one model for the checks of all studies. It now names the model for the checks of this study only.
- No theorem, proof or Lean file changed.

**Version 3, 2026-12-25**

- Section 9 named two questions that this study leaves open: whether a whole interval of starts can fail for every condition number from 9 + 4√5 on, and whether runs can be unbounded in one dimension. The later study OAMD-2026-0061 treats both. The text now says what it shows.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The page on Lean said that we compared the formal statements with the text or the source "by hand". A reader could think that a person did this. AI systems did it by reading both, and the page now says so.
- No theorem, proof or Lean file changed.

Earlier versions: [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0021-v3/research/OAMD-2026-0021), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0021-v2/research/OAMD-2026-0021), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0021-v1/research/OAMD-2026-0021)
