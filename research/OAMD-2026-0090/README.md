# The Kreiss constant of a 2×2 matrix and its largest transient growth

**Verified note** · Control theory · OAMD-2026-0090 · version 4 · 2026-12-25

A stable linear system can grow before it decays. The Kreiss constant estimates the peak without following the solutions. A monograph of November 2026 asks how large the ratio of peak to Kreiss constant can be for 2×2 matrices. The supremum is 2, and it is not attained. If the constant is at most K ≥ 1, the largest possible peak is K + √(K² − 1). Lean checks both statements. The analogous exact constant for powers was already public. A formula for the constant has a written proof only.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0090/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [A. Kaupp, The Non-Normal Paradigm: Physics of Collapse, monograph, Zenodo, 25 November 2026, Section 12.7, item 4, and Section 13.8, O12.4](https://doi.org/10.5281/zenodo.24524962).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 4, 2026-12-25**

- The page on the reviews said about the independent proof: “This session was given only the claims and proved them again in its own way, including the closed formula and the two statements that Lean does not check.” That was wrong or not exact. It now says: “This session was given only the claims and proved them again in its own way, including three that Lean does not check, one of them the closed formula.”
- The page on the reviews said about the independent proof: “It compared them with several hundred random matrices by computer.” That was wrong or not exact. It now says: “It tested three of them on 400 to 60,000 random matrices each.”
- The page on AI systems said that the sessions that checked the study had no part in the research. That was not exact: at least one of them supplied something that is now in the study. The page now says so.
- The page on AI systems called the models of the reviews closely related to the one that prepared the study. That said too little: some of the reviews ran on the same model. The page now refers to the page on the reviews, which names the models.
- No theorem, proof or Lean statement changed.

**Version 3, 2026-12-25**

- The table of what Lean checks named the wrong statement for one direction of Step 0, from the norm bound to the inequality with the determinant. It now names the right one. The proof always used the right one.
- The text said that the test program recomputes the numbers in Section 3. It did not do so for the matrices A_c. The program now computes them too, for five values of c, and agrees with the formula.
- The page on the AI systems said that one session prepared this edition. In fact other AI sessions supplied parts of the text before version 1 and corrected later versions, and the page now says so. No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- Version 1 did not say that two short arguments in Section 7 came from the AI session that reviewed the literature: the bound that follows from the theorem on powers, and the equality for one Möbius map. The page on AI systems now says so.
- No theorem, proof or Lean file changed.

Earlier versions: [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0090-v3/research/OAMD-2026-0090), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0090-v2/research/OAMD-2026-0090), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0090-v1/research/OAMD-2026-0090)
