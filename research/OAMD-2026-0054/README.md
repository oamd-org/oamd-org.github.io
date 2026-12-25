# Power metrics keep the Cauchy–Schwarz quadruple inequality

**Candidate discovery** · Metric geometry · OAMD-2026-0054 · version 5 · 2026-12-25

The quadruple inequality is the Cauchy–Schwarz inequality written with the six distances of four points. Statisticians use such inequalities to bound how fast averages converge in spaces without addition. Christof Schötz asked whether the inequality survives when the distance d is replaced by a power dᵃ with ½ < a < 1. It does, in every metric space. We also find the best constants for powers and a wider class. For CAT(0) spaces the first answer was known, and for a ≤ 0.85 it follows quickly from known results.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0054/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [C. Schötz, arXiv:1812.08037v5, Section 3.3, p. 17 (question after Theorem 3), and arXiv:2307.01361v5, Section 5.4, p. 20 (constants for future work)](https://arxiv.org/abs/1812.08037v5).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 5, 2026-12-25**

- The page on the reviews said about the review of the mathematics: “It asked for five corrections of the text. The main one: the text had said too much about what does not follow from a paper of September 2026. The theorems and the proofs did not change.” That was wrong or not exact. It now says: “It asked for five corrections of the text in version 1 and for eight in version 3. The main one concerned what does not follow from a paper of September 2026. The sentence it proposed was wrong too, and version 3 corrects it.”
- The page on the reviews said about the review of earlier work: “For general metric spaces it found no earlier answer, so the label "candidate discovery" stays.” That was wrong or not exact. It now says: “For exponents above 0.855 it found no earlier answer, so the label "candidate discovery" stays.”
- The page on AI systems named only a part of what the checking sessions supplied. It now also names the classical route for CAT(0) spaces, the passages in Sections 5, 6 and 7 that the session that checks the proofs wrote, and the sentences on earlier work that the session that checks the literature wrote.
- That page also said that the sessions that check an edition had no part in the research. It now makes an exception for the contributions that it names, and it refers to the page on the reviews for the models.
- No theorem, proof or Lean statement changed.

**Version 4, 2026-12-25**

- The remark at the end of Section 5 said without a reason that the example with the constant 4 satisfies the inequality in every order of the points. The claim is true, and the remark now proves it. A program checks the formulas with exact fractions.
- The two constants for the wider class divide by values of the function. Section 5 now proves that these are positive unless the function is zero everywhere. Lean does not check this, and the list of what Lean does not check now says so.
- At four places, comments in the two Lean files used the formula number and the notation of the source without saying so. They now use the names of this study. No Lean statement and no Lean proof changed.
- The page on earlier work called the list of papers that cite the first paper incomplete. A later session read the titles of all 57 entries on the list of Semantic Scholar and searched some of the papers in full text. It found no answer. The page now says so.
- The statement on the AI systems said that one session prepared the edition. This is true for the first version only.
- No theorem of this study changed.

**Version 3, 2026-12-25**

- The study said that for four points without Ptolemy's inequality Theorem 1 does not follow from the paper of Schötz of September 2026. For exponents a up to about 0.8548 it does, by a short argument that is now given. The new part for powers is the range from there to 1.
- The case of CAT(0) spaces is now also credited to classical theorems of Gromov and Schoenberg.
- The statement on the AI systems named one model for the checks of all studies. It now names the model for the checks of this study only, and it says which sessions found the new argument.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- Two sentences called this study a "note". On this site a note claims no discovery, but this study is a candidate discovery. They now say "study".
- No theorem, proof or Lean file changed.

Earlier versions: [version 4](https://github.com/oamd-org/research/tree/OAMD-2026-0054-v4/research/OAMD-2026-0054), [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0054-v3/research/OAMD-2026-0054), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0054-v2/research/OAMD-2026-0054), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0054-v1/research/OAMD-2026-0054)
