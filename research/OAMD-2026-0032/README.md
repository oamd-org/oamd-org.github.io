# For universally free numerical semigroups the Graver basis is the universal Markov basis

**Candidate discovery** · Combinatorial commutative algebra · OAMD-2026-0032 · version 6 · 2026-12-25

For universally free numerical semigroups (free for every ordering of the minimal generators) we prove that the Graver basis of the toric ideal equals the universal Markov basis. With earlier results, this proves a conjecture of García-Marco, García-Sánchez, Ojeda and Tatakis on four families of semigroups. Its Gröbner basis part follows quickly from their own theorem. Lean checks the new equality in a fibre-graph form. We also answer their four-generator question. The triple criterion and gluing theorem we use were proved in a GitHub issue of 19 December 2026.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0032/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [García-Marco, García-Sánchez, Ojeda and Tatakis, arXiv:2303.06474v2, Conjectures 3.15, 5.4 and 5.5 and the question in Section 3.2 after Example 3.12; published in Journal of Pure and Applied Algebra 228 (2024) 107551](https://arxiv.org/abs/2303.06474v2).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 6, 2026-12-25**

- The page on the reviews said about the review of the mathematics: “The summary now says that two equalities, not one, give the conjecture.” That was wrong or not exact. It now says: “The paper now says that two equalities, not one, give the conjecture.”
- The page on the reviews said about the review of earlier work: “It confirmed that two results used in the proofs were proved first in a public GitHub issue of 19 December 2026, as the text says.” That was wrong or not exact. It now says: “It found that two results used in the proofs were proved first in a public GitHub issue of 19 December 2026. The text now says so.”
- The page on the reviews said about the review of earlier work: “It asked for seven corrections of credits, titles and places in the source.” That was wrong or not exact. It now says: “Its first check asked for seven corrections, among them a title and a missing citation.”
- The page on AI systems said that the sessions that checked the study had no part in the research. That was not exact: all three supplied something that is now in the study. The page now says what each of them supplied, and it refers to the page on the reviews, which names the models.
- No theorem, proof or Lean statement changed.

**Version 5, 2026-12-25**

- The definition of a primitive binomial did not say that zero does not count as a binomial. If zero counted, no binomial would be primitive. The text now says nonzero. The proofs and Lean always used the definition in this sense.
- Lemma 1 now says that its finite set is nonempty and consists of positive integers.
- The text described some random tests as larger than they are. It spoke of 900 and of 150 random sets, but these are runs, and some sets occur more than once. In the 150 runs for Lemma 4 the set has only two elements 144 times. Sections 4.6 and 5 now say so, and the test program prints these numbers.
- Section 5 now says that the count 170 of the test program is that of the universal Markov basis, and that the program does not compute a Graver basis.
- The page on Lean listed Lemma 2 as checked. Lean checks only the direction that the proofs use. The page and Section 5 now say so. The page also says now that the first two parts of Lemma 5 are steps inside a formal proof and not separate statements.
- The page on the AI systems said that one session prepared this edition. Other sessions made the last corrections to the first version and all corrections in later versions. The page now says so.
- No theorem and no Lean file changed. The proofs are the same.

**Version 4, 2026-12-25**

- The last remark of Section 4.7 gave a wrong reason why the four-generator argument fails for five generators. The chain comes from the condition on the Betti degrees, not from the two equal smallest entries.
- No theorem, proof or Lean file changed.

**Version 3, 2026-12-25**

- The equality of the universal Gröbner basis with the set of circuits was presented as new. For numerical semigroups it is a short consequence of Theorem 3.17 of the source, and the text now says so.
- The page on earlier work said that Conjecture 3.15 follows quickly from published work, and the summary said that Conjecture 5.4 follows with published results. Both also need the triple criterion, which was proved in a public GitHub issue. The wording is now corrected.
- The page on the use of AI said that everything after the first part of the research ran as Claude Opus 5.5. The last corrections ran as Claude Opus 5.6 again. The page now agrees with the records.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The page on the use of AI said that all reviews ran on Claude Opus 5.6. The session that proved the claims again without seeing our proof ran mostly on Claude Opus 5.5. The page now says so.
- No theorem, proof or Lean file changed.

Earlier versions: [version 5](https://github.com/oamd-org/research/tree/OAMD-2026-0032-v5/research/OAMD-2026-0032), [version 4](https://github.com/oamd-org/research/tree/OAMD-2026-0032-v4/research/OAMD-2026-0032), [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0032-v3/research/OAMD-2026-0032), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0032-v2/research/OAMD-2026-0032), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0032-v1/research/OAMD-2026-0032)
