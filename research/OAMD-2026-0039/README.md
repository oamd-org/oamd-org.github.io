# The best randomized voting rule for the median voter

**Candidate discovery** · Social choice theory · OAMD-2026-0039 · version 6 · 2026-12-26

Voters rank candidates by distance, but a voting rule sees only the rankings. How far from optimal can its choice be for the median voter? A December 2026 preprint placed the best guarantee of a randomized rule with m candidates between 4 − 3/m and 4 − 1/m for odd m, and asked to close the gap. Some lottery achieves 4 − 3/m for every m ≥ 3, the exact answer for odd m. For odd m ≤ 9 an earlier computer result implies this. OAMD-2026-0065 treats even m.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0039/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Kizilkaya, Kalayci, Kempe and Micha, arXiv:2612.20914v1, Section 8 (Conclusion and Open Problems), last paragraph](https://arxiv.org/abs/2612.20914v1).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 6, 2026-12-26**

- Section 6, on four candidates, said: “If some candidate beats all others, choose it. The cost is at most 3.” It said about the second case: “The cost is at most 3, against the loser as well.” Both sentences about the cost were false. The cost is a distance and has no such bound: if every distance is 4, every lottery costs 4. The proof bounds the cost by 3 times the cost of any candidate. The text now says: “The median distortion is at most 3.” and “The expected median cost is at most 3 times the median cost of any candidate, including the loser.”
- The table of Lean statements said: “Terms between different groups are not negative (Step 4)”. That is false for single terms, which can be negative. The Lean lemma and the proof use only the sum of two opposite terms. The table now says: “For candidates in different groups, the two opposite ordered terms have nonnegative sum (Step 4)”.
- Section 7 said that the inequality for d is equivalent to “the existence of a metric on all points”, and the page on Lean said “the existence of a metric on all voters and candidates”. In the usual sense of the word metric this is false, because two different points then never have distance zero. Here several voters and candidates may stand at the same point. Both places now say pseudometric, as the source does, and explain the word. They also say that it extends d. The old sentences left this out, as the reviewers of version 6 noticed.
- GPT-6.3 Astra, a model of another AI family than the one that prepared and reviewed the earlier versions, found the other faults when it read version 5 on 25 December 2026. The page on AI systems now says so.
- No theorem and no Lean file changed. The argument of the proof is the same.

**Version 5, 2026-12-25**

- The page on the reviews said about the review of the mathematics: “After one change in the credits it read the changed parts again.” That was wrong or not exact. It now says: “It also checked Part 4 and a new credit, both added later.”
- The page on the reviews said about the review of the mathematics: “No theorem or proof had to change.” That was wrong or not exact. It now says: “No theorem had to change. Version 4 repairs the rule for ties in the proof.”
- The page on the reviews said about the review of earlier work: “This session found that Frank and Lederer had already defined the rule behind the proof and had computed the answer for at most nine candidates.” That was wrong or not exact. It now says: “This session found that Frank and Lederer had the rule behind the proof and a computer result that implies the answer for odd numbers up to 9.”
- The page on AI systems now says that all later versions contain corrections, not only those that it named.
- The page on the reviews did not say that the independent proof was made before Part 4 was added. It now says: “Part 4 was added later and is not covered by this check.”
- The page on AI systems said that OAMD has every study checked by sessions that had no part in the research. That was not exact: in some studies such a session also supplied something that is now in the text. In this study two of them supplied some of the words, and the page now says where. It no longer names the model of these sessions itself but refers to the page on the reviews, which does.
- No theorem, proof or Lean statement changed.

**Version 4, 2026-12-25**

- The theorem says that the lottery depends only on who wins each pairwise vote. The proof decided ties arbitrarily, so this sentence was not proved for votes with ties: the same results could lead to two different lotteries. The proof now decides ties by a fixed list of the candidates. If the linear program has several solutions, it takes one by a fixed rule. The bounds were not affected.
- The PDF did not say that no human has reviewed the study. It now does.
- The page on Lean said that the file Audit.lean restates all four parts of the theorem. That was false for two sentences. That the lottery depends only on the pairwise votes is not in Lean at all, as the page said further down. That the same rankings by m voters are bad for every lottery is proved in the main file only. The page and Section 7 now say so.
- The page on the AI systems said that separate Claude Opus 5.6 sessions check every edition. That was false, because some checks of other studies ran as Claude Opus 5.5. The page now names the model for this study only.
- The same page said that one session prepared this edition. That was true only of version 1. Other Claude Opus 5.6 sessions made the corrections in versions 2 to 4, and the page now says so.
- No theorem and no Lean file changed.

**Version 3, 2026-12-25**

- The text credited the definitions, among them the median cost, to the paper that asks the question. That paper itself credits them to Anshelevich, Bhardwaj, Elkind, Postl and Skowron. The text now does the same.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The source has better bounds than ours for high percentiles, and the factor 4 − 1/m of one of its rules holds for all higher percentiles too, not only for the median. The text left this out. It now gives both facts.
- The text said that the rules in two earlier papers never use a covered candidate. That holds for their rules for the median in general metric spaces, not for all their rules.
- Frank and Lederer studied the same problem for the total distance, but they do not call it a game. The text said that the game is theirs.
- A proof step is now explained more precisely. In Step 6, for the distances above the median, the text gave only part of the reason why the argument of Step 1 still gives the claim.
- The study OAMD-2026-0065, which came later, treats an even number of candidates. The summary and Section 9 now point to it.
- The page on Lean said that we compared the formal statements with the text or the source "by hand". A reader could think that a person did this. AI systems did it by reading both, and the page now says so.
- No theorem and no Lean file changed. The argument of the proof is the same.

Earlier versions: [version 5](https://github.com/oamd-org/research/tree/OAMD-2026-0039-v5/research/OAMD-2026-0039), [version 4](https://github.com/oamd-org/research/tree/OAMD-2026-0039-v4/research/OAMD-2026-0039), [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0039-v3/research/OAMD-2026-0039), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0039-v2/research/OAMD-2026-0039), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0039-v1/research/OAMD-2026-0039)
