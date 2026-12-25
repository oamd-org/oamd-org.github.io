# Equal-power planar frames under burst erasures

**Verified note** · Signal processing · OAMD-2026-0009 · version 2 · 2026-12-25

A sensor measures a planar signal along n directions of equal strength. A burst erases L consecutive readings, and the receiver sets them to zero. Which directions, in which order, keep the worst error smallest? We give the exact optimum for every n and L, relative to signal size. It is L/n when L and n share a factor, and larger by at most 1/n otherwise. Turning by the same well-chosen angle at every step attains it. It follows by short deductions from known work and is not a discovery.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0009/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [The burst-erasure model in Chapter 2 of P. K. Singh, Frames as Codes for Structured Erasures (University of Houston, 2012), which treats the mean-square error.](https://www.math.uh.edu/analysis/Theses/2012-Pankaj-Singh.pdf).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 2, 2026-12-25**

- The formula at the top of the page left out the range of r, which is 1 ≤ r ≤ n/2. Without it the congruence has further solutions, and some of them give a wrong value. The theorem always had the range.
- No theorem, proof or Lean file changed.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0009-v1/research/OAMD-2026-0009)
