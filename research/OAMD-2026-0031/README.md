# An exact gain curve for a switched linear system, and a gain jump in the plane

**Verified note** · Control theory · OAMD-2026-0031 · version 5 · 2026-12-25

Let g(τ) be the worst-case gain of a switched linear system whose modes must each last at least τ. In 2004 Hespanha asked whether g is convex, smooth or continuous. A preprint by Sen Cao (December 2026) answered first: all three can fail. This note adds simple planar examples. In one, g(τ) = τ/sinh τ for τ > 0, which is not convex. A pocket calculator can confirm this. In the other, g is infinite below a prescribed T and equal to 1 from T on. Lean checks both.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0031/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [J. P. Hespanha, L2-induced gains of switched linear systems, Problem 4.1 in Unsolved Problems in Mathematical Systems and Control Theory, Princeton University Press, 2004, third question; first answered by S. Cao, preprint of 3 December 2026, doi:10.5281/zenodo.24816076](https://doi.org/10.1515/9781400826155.131).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 5, 2026-12-25**

- The page on the use of AI said that the session that found the proofs also wrote this text. It wrote the first version. Other AI sessions corrected some sentences before the first publication, and they wrote the corrections in versions 2 to 4. The page now says so.
- The same page said that the sessions that checked the study had no part in the research. There is one exception: the session that proved the claims again without seeing our proof suggested Example 5. The page now names it there too.
- No theorem, proof or Lean statement changed.

**Version 4, 2026-12-25**

- One printed decimal in the proof for Example 5 was wrong. The slope is -0.2833..., not -0.2834.... The proof only needs that it is not zero.
- No theorem, proof or Lean file changed.

**Version 3, 2026-12-25**

- One sentence was wrong and one was misleading. The worked example said that 0.7241 is the square of 0.8509. The last digit of the rounded numbers does not agree. The text now says that the ratio is one over the square of the hyperbolic sine of 1, which is the square of the gain.
- The text said that two of the three modes of Theorem 2 are not observable. In fact none of the three is.
- The statement on the AI systems named one model for the checks of all studies. It now names the model for the checks of this study only.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The text said that one property can be checked "by hand". A reader could think that a person did this. It now says that a pocket calculator is enough to check it.
- No theorem, proof or Lean file changed.

Earlier versions: [version 4](https://github.com/oamd-org/research/tree/OAMD-2026-0031-v4/research/OAMD-2026-0031), [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0031-v3/research/OAMD-2026-0031), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0031-v2/research/OAMD-2026-0031), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0031-v1/research/OAMD-2026-0031)
