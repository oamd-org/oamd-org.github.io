# When one exact line search step is worst possible

**Verified note** · Optimization · OAMD-2026-0014 · version 5 · 2026-12-25

Gradient descent with exact line search moves to the lowest point on each search line. De Klerk, Glineur and Taylor found the exact worst-case progress of one step for smooth strongly convex functions. For all functions of the class, a step from a point other than the minimum is worst-case exactly when the function agrees with a specific quadratic on an explicit rectangle. No value outside is fixed. This follows in about a page from known results, mainly a theorem of Wells (1973). We found no one who said so.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0014/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [de Klerk, Glineur and Taylor, On the worst-case complexity of the gradient method with exact line search for smooth strongly convex functions, Optimization Letters 11 (2017), Theorem 1.2 and Section 4.1. The equality question for general functions is ours.](https://arxiv.org/abs/1606.09365v2).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 5, 2026-12-25**

- The page on the reviews said about the review of the mathematics: “Version 2: a new session compared every changed sentence with the theorem and the Lean statement and passed the corrected text. No theorem, proof or Lean file changed.” That was wrong or not exact. It now says: “Version 2: a new session compared the corrected credit with the literature report. Version 4 adds two conditions that it had missed. No proof or Lean file changed.”
- The page on the reviews said about the review of earlier work: “This session found no earlier characterisation for general functions, but it found that the statement about quadratic functions follows from a paper of Pronzato, Wynn and Zhigljavsky (2006), and that the rectangle can be computed from a formula in Taylor's thesis. The study now credits both and claims only the result for general functions.” That was wrong or not exact. It now says: “This session found no earlier characterisation for general functions, but it found that for quadratic functions the statement on later steps follows from a paper of Pronzato, Wynn and Zhigljavsky (2006), and that the rectangle can be computed from a theorem in Taylor's thesis. The study credits both.”
- In the text on earlier work, one sentence about the theorem of Wells now says “the same theorem” instead of “his theorem”.
- The page on AI systems said that the sessions that checked the study had no part in the research. That was not exact: each of them supplied something that is now in the study. The page now says what came from each of them. It also says that another session found the argument with the theorem of Wells in Section 10. For the models of these sessions it now refers to the page on the reviews.
- No theorem, proof or Lean statement changed.

**Version 4, 2026-12-25**

- Section 2 said that all statements hold in every real inner product space with a minimiser. This left out a condition. In a space that is not complete a differentiable function may have no gradient at some points, and then the method is not defined there. The text now says that the function must have a gradient at every point. For n real coordinates nothing changes, and the Lean statements already had the condition.
- Section 10 said that a known result on quadratic functions is what Theorem A says for a quadratic function. This is true only if the smallest and the largest eigenvalue are the two constants of the class. Other quadratic functions of the class have no step of this kind. The text now says so.
- The statement on existence in Section 2 now says that the function belongs to the class and has the given minimiser. The headline formula now says what its two vectors are.
- No proof and no Lean file changed.

**Version 3, 2026-12-25**

- The study called its theorems a candidate discovery. They follow in about a page from known results, the equality relations of the source and a theorem of J. C. Wells of 1973. We found no one who had said so. The study is now called a note, and Section 10 shows the way from these results to the theorems.
- A paper on the step size of Polyak was described wrongly. Its examples show that the order of the known guarantee cannot be improved, not that the guarantee is reached.
- The statement on the AI systems named one model for the checks of all studies. It now names the model for the checks of this study only.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The text said that a theorem in the thesis of Adrien Taylor gives formulas for the lowest and the highest function with given data. The theorem describes them as solutions of small optimisation problems. The credit is now exact.
- No theorem, proof or Lean file changed.

Earlier versions: [version 4](https://github.com/oamd-org/research/tree/OAMD-2026-0014-v4/research/OAMD-2026-0014), [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0014-v3/research/OAMD-2026-0014), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0014-v2/research/OAMD-2026-0014), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0014-v1/research/OAMD-2026-0014)
