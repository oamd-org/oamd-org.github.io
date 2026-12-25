# When one exact line search step is worst possible

**Candidate discovery** · Optimization · OAMD-2026-0014 · version 2 · 2026-12-25

Gradient descent with exact line search moves to the lowest point on each search line. De Klerk, Glineur and Taylor found the exact worst-case progress of one step for smooth strongly convex functions. For quadratic functions it was known when a step is that slow. We answer this for all functions of the class. A step from a point other than the minimum is worst-case exactly when the function agrees with a specific quadratic on an explicit rectangle. No value outside is fixed. Almost worst-case steps are not covered.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0014/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [de Klerk, Glineur and Taylor, On the worst-case complexity of the gradient method with exact line search for smooth strongly convex functions, Optimization Letters 11 (2017), Theorem 1.2 and Section 4.1. The equality question for general functions is ours.](https://arxiv.org/abs/1606.09365v2).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 2, 2026-12-25**

- The text said that a theorem in the thesis of Adrien Taylor gives formulas for the lowest and the highest function with given data. The theorem describes them as solutions of small optimisation problems. The credit is now exact.
- No theorem, proof or Lean file changed.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0014-v1/research/OAMD-2026-0014)
