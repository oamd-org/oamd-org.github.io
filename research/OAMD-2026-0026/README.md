# Four random points and three moments

**Verified note** · Probability · OAMD-2026-0026 · version 3 · 2026-12-25

Pick four points independently and uniformly from [−1,1]. How likely are their averages of x, x² and x³ all to lie within ε/2 of the true values 0, 1/3 and 0? Peled (2010) asked in general how such probabilities scale as ε tends to 0. This note works out one case, where an extra factor log(1/ε) appears beside ε³. The expansion follows in a few lines from a density published in 1933. We add two-sided bounds for every positive ε up to 1/100, an elementary proof and a machine check.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0026/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Ron Peled, Simple universal bounds for Chebyshev-type quadratures, arXiv:0903.4625v2, Section 1.2 (p. 9), a general request of which this is one case](https://arxiv.org/abs/0903.4625v2).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 3, 2026-12-25**

- Section 8 quotes the density of the skewness of four normal observations, but left out its range. The formula holds only for values between −2/√3 and 2/√3, as the cited paper says, and the density is 0 outside. Both are now in the text and in the comment of the numerical check. The short derivation in that section uses the density only near 0 and is not affected.
- The summaries spoke of bounds for every ε up to 1/100. They now say that ε is positive, as the theorem does. The headline formula and the one-line text now say that they are meant for ε tending to 0.
- The statement on the AI systems said that one session prepared this edition. That is true for the first version only, and the statement now says so.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The page on Lean said that we compared the formal statements with the text or the source "by hand". A reader could think that a person did this. AI systems did it by reading both, and the page now says so.
- No theorem, proof or Lean file changed.

Earlier versions: [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0026-v2/research/OAMD-2026-0026), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0026-v1/research/OAMD-2026-0026)
