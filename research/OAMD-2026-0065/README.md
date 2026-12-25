# The median voter and an even number of candidates

**Candidate discovery** · Social choice theory · OAMD-2026-0065 · version 4 · 2026-12-25

Voters rank candidates by distance, but a voting rule sees only the rankings. How well can a lottery do for the median voter? A December 2026 preprint asked for the best guarantee with m candidates. For odd m ≥ 3 it is 4−3/m, by that preprint and an earlier study here. For even m ≥ 4 it is smaller, and at least an explicit L(m). It equals L(m) for four and six (29/9, 547/157) and, by computer search outside Lean, for eight and ten. Even m ≥ 12 stay open.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0065/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Kizilkaya, Kalayci, Kempe and Micha, arXiv:2612.20914v1, Section 8 (Conclusion and Open Problems), last paragraph](https://arxiv.org/abs/2612.20914v1).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 4, 2026-12-25**

- The page on the reviews said about the review of earlier work: “This session compared the study with its sources and repeated the searches that had failed before.” That was wrong or not exact. It now says: “This session compared the study with its sources and repeated failed searches. One failed again.”
- The page on the reviews said about the independent proof: “It advised against a conjecture for all even numbers, and the study makes none.” This advice was given in a message and is not in the report of that review. The page now says what the report says: “For even numbers from ten on it proved only the two bounds.”
- The page on AI systems called the models of the reviews closely related to the one that prepared the study. That said too little: some of the reviews ran on the same model. The page now refers to the page on the reviews, which names the models.
- The page on AI systems said that the sessions that checked the study had no part in the research. That was not exact: two of them contributed to the first version. They gave a consequence in Section 11, the closest public work, words on the searches, a test in one program and a sentence in the summary. The page now names these contributions. It also says now that another session put in the corrections that were asked for before the first publication.
- No theorem, proof or Lean statement changed.

**Version 3, 2026-12-25**

- The PDF did not say that no human has reviewed the study. It now says so on the first page and at the end.
- The subtitle of the PDF said that a lottery can do slightly better with an even number of candidates. For two candidates this is false. The subtitle now has the condition that there are at least four, and it names the number that is improved.
- The page on the Lean proof said that the audit file restates the key lemma. The restatement left out a part that the proof needs: the candidate found has a path of three arrows to everybody who covers it. The main Lean file always had this part. The audit file now has it too.
- Section 2 said that the computation for ten candidates has not been repeated. A reviewer has run it again, with the programs of this study only. The text now says so.
- The page on the AI systems now says that one session prepared the first version only.
- No theorem and no proof changed. In Lean only this one statement in the audit file changed.

**Version 2, 2026-12-25**

- Section 1 said that a few extreme voters cannot change the median distance much. That is wrong. One voter who moves far away can change it a lot. True is that it does not matter how far away the voters beyond the median are.
- The text credited the definitions, among them the median cost, to the paper that asks the question. That paper itself credits them to Anshelevich, Bhardwaj, Elkind, Postl and Skowron. The text now does the same.
- The summary credited the case of an odd number of candidates to our earlier study alone. The lower bound is from the preprint that asks the question. The summary now says so.
- Section 11 said that Frank and Lederer reduce the best rule to a game. They describe the best rule as the one that makes the largest expected path length as small as possible, and they do not call this a game. The text now says so.
- The text called our tournament with a shadow candidate a new step. The paper that asks the question already has this tournament, with our median distances for the case that the shadow is best. Section 11 and the page on earlier work now say so.
- Section 11 and the page on earlier work now also name a bound of the same paper for rules that see only who wins each duel. It covers the numbers of candidates that are powers of 3. Section 9 has such a bound for other numbers.
- No theorem, proof or Lean file changed.

Earlier versions: [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0065-v3/research/OAMD-2026-0065), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0065-v2/research/OAMD-2026-0065), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0065-v1/research/OAMD-2026-0065)
