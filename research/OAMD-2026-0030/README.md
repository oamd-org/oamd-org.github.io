# The accuracy factor of path-dependent quadratic Lyapunov functions is attained

**Candidate discovery** · Control theory · OAMD-2026-0030 · version 3 · 2026-12-25

A freely switching linear system is stable when its joint spectral radius is below one. A standard estimate uses one quadratic function for each word of M modes. In dimension n it is too large by at most the factor n^(1/(2(M+1))). Gurvits and Samorodnitsky proved in 2005 that this is best possible for M = 0. For M = 1 the question was stated as open in 2014, and for all M in a thesis of 2017. Adding the identity to the 2005 matrices proves it for every M.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0030/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Ahmadi, Jungers, Parrilo and Roozbehani, Joint spectral radius and path-complete graph Lyapunov functions, arXiv:1111.3427v2, page 20 (SIAM J. Control Optim. 52, 2014)](https://arxiv.org/abs/1111.3427v2).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 3, 2026-12-25**

- A remark in Section 4 said that the words in inequality (1) list the next M letters. That was false for M of two or more: they list them in reverse order, so the last letter of the word is used first. The text now says this. No proof uses the remark.
- The list of what is only written, and not checked by Lean, left out two remarks in Section 2 on the pair X, Y without the identity. It now names them.
- The summary did not say that the statement on two by two matrices is about real matrices. It now does. The theorem itself was right.
- The page on earlier work listed a conference paper of 2020 by Della Rossa, Pasquini and Angeli as unread. It has been searched since then, and the page says what was found: it has no accuracy factor.
- Reference [8] now has its volume and article number.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The section on credit said that the certificates come from the paper that asks the question. They are older. That paper itself names a paper of Lee and Khargonekar (2009), one of Lee and Dullerud (2006) and one of Daafouz and Bernussou (2001), and the section now says so.
- One step of the proof of Theorem 3(b), that only parallelograms have the largest distance from an ellipse, is a classical theorem of John (1936) and Behrend (1937). The text had no credit for it. It has one now, with a new reference [8].
- The statement on the AI systems named one model for the checks of all studies. It now names the model for the checks of this study only.
- No theorem, proof or Lean file changed.

Earlier versions: [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0030-v2/research/OAMD-2026-0030), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0030-v1/research/OAMD-2026-0030)
