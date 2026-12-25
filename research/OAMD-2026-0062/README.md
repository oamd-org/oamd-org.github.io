# General linear methods of order two: the SSP coefficient is at most twice the number of stages

**Verified note** · Numerical analysis · OAMD-2026-0062 · version 4 · 2026-12-25

Time-stepping methods can inherit the stability of small forward Euler steps. The SSP coefficient says how much larger their steps may be. In 2009 Ketcheson called it an open problem to prove that general linear methods with s stages and order two have coefficient at most 2s. We give a direct, Lean-checked proof. Stages and carried values approximate the solution, every new function evaluation is a stage, and no finishing procedure is allowed. The bound also follows in a few lines from a theorem of Aldous and Shepp of 1987.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0062/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [D. I. Ketcheson, PhD thesis, University of Washington, 2009, Section 6.5, p. 102: the extension of the bound C ≤ 2s from Runge–Kutta to general linear methods is part of an open problem. Gottlieb et al., arXiv:2611.07981v1, Section 2.2, report it as a numerical observation](https://faculty.washington.edu/rjl/students/ketcheson/thesis.pdf).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 4, 2026-12-25**

- The page on the reviews said about the sessions that examined the study: “None of them wrote it, with one exception: the session that proved the claims without seeing our proof supplied the two examples in Section 2 and the second argument in Section 8.” That was wrong. It now says: “None of them wrote it, but each of them supplied something that is in the text. The session that proved the claims without seeing our proof supplied the two examples in Section 2. The session that reviewed earlier work supplied the second argument in Section 8. The session that reviewed the mathematics supplied short passages in Sections 1 and 9.”
- The page on the reviews said about the review of earlier work: “The study now gives this argument, says so in its summary and calls its result small.” That was wrong or not exact. It now says: “The study gives this argument and a shorter one found later, and is now a note.”
- The page on the reviews said about the review of earlier work: “For version 3 it corrected a sentence on two proofs in the paper of Gottlieb and coauthors that it had suggested itself.” That was wrong or not exact. It now says: “Version 3 corrects a wrong sentence, suggested by this session, on the paper of Gottlieb and coauthors.”
- The page on AI systems said that the sessions that checked the study had no part in the research. That was not exact: each of them supplied something that is now in the study. The page now says so, and it also names the short passages that came from the check of the proofs. For the models of these sessions it now refers to the page on the reviews.
- The page on the reviews said about the review of the mathematics: “This session re-derived every line of the proof, recomputed the examples with exact fractions and compared the Lean statements with the text.” That was not exact: it checked the two examples in Section 2 by hand only. The page now says so, and it also says what this session asked for in versions 2 and 3.
- The summary left out a condition of Theorem 1: every stage and every value that a method carries from step to step must approximate the solution at some time. It now states it. Theorem 1 always had this condition.
- No theorem, proof or Lean statement changed.

**Version 3, 2026-12-25**

- The headline formula and the one-line result left out a condition of Theorem 1: every stage and every value that a method carries from step to step must approximate the solution at some time. Both now state it. Theorem 1 always had this condition. For lack of room the one-line result no longer says that the bound is attained. This is still true and stands in the text.
- Section 8 said that one of the proofs in the paper of Gottlieb and coauthors uses the theorem of Aldous and Shepp. That was wrong: both proofs in the main text of that paper use it. The text now says so.
- Section 8 called the numbers sigma_l the errors of the carried values. That was wrong: they are coefficients of second order, and the text now calls them so. The proof is not affected.
- The statement on the AI systems said that one session prepared the edition. This is true only of the first version, and the statement now says so.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- Version 1 claimed too much. The bound already follows in about ten lines from a theorem on random waiting times that D. Aldous and L. Shepp proved in 1987, applied to many steps of the method at once. We had not seen this. Section 8 now gives the argument, in writing only.
- The study is now called a note and no longer a candidate discovery. Its own part is a direct proof that uses neither this theorem nor the theorem on Runge–Kutta methods, and the Lean version of that proof.
- Section 9 called the best bound for order three unknown. If the number of old values is free, order three allows no bound below 2s. The text now gives an explicit family of methods that shows this. It agrees with a table in the thesis of D. Ketcheson.
- Two credits are more exact now: for the earlier bound for multistep methods, and for the remark that the stability function alone cannot give a proof.
- No theorem and no Lean file changed. The direct proof is the same.

Earlier versions: [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0062-v3/research/OAMD-2026-0062), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0062-v2/research/OAMD-2026-0062), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0062-v1/research/OAMD-2026-0062)
