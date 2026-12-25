# Polyak's heavy ball fails from rest in one dimension from 9 + 4√5 on

**Verified note** · Optimization · OAMD-2026-0021 · version 5 · 2026-12-25

Polyak's heavy-ball method with its classical parameters can fail on strongly convex functions. A 2026 preprint proved this for one variable, started without momentum, for condition numbers of at least 100, and asked about all values from 9+4√5 (about 17.94) on. The answer is yes, and it already follows from known cycles by a short argument. We give one explicit formula, end point included, for a run that approaches a cycle of three points. The failing start is delicate: in tests, nearby starts converge. Convergence below 9+4√5 was known.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0021/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [M. Hernanz, arXiv:2611.12310v2, Section D.4: "Whether Polyak's tuning fails from rest in one dimension for every κ ≥ 9+4√5 remains open."](https://arxiv.org/abs/2611.12310v2).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 5, 2026-12-25**

- The PDF did not say that no human has reviewed the study. It says so now.
- Section 9 said that we do not know whether the distance to the lowest point can grow exponentially in one dimension. This was out of date. OAMD-2026-0061 shows that it can for every condition number above 73.01 and that every run is bounded up to 9 + 4√5. The text now says this, and which values are open.
- Section 3 said that rounding errors push the run of the example off its cycle after roughly 150 steps. This depends on the order of the operations. In our program it happens at step 174. The text now says so and names the program.
- The summaries answered the question with yes and did not say that this already follows from known cycles by a short argument. They say so now.
- Credit added: the three-point cycles in one variable already follow from a paper of Seiler and Carrasco of 2020, reference [9]. As sources for every condition number above 9 + 4√5 the text had named only papers of 2026.
- The lists of what Lean does not check left out our short arguments in Sections 8 and 9. They name them now.
- The statement on the AI systems said that one session wrote the text. This holds for the first version only, and the statement now says so.
- No theorem, proof or Lean file changed.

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

Earlier versions: [version 4](https://github.com/oamd-org/research/tree/OAMD-2026-0021-v4/research/OAMD-2026-0021), [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0021-v3/research/OAMD-2026-0021), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0021-v2/research/OAMD-2026-0021), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0021-v1/research/OAMD-2026-0021)
