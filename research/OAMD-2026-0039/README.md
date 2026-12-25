# The best randomized voting rule for the median voter

**Candidate discovery** · Social choice theory · OAMD-2026-0039 · version 3 · 2026-12-25

Voters rank candidates by distance, but a voting rule sees only the rankings. How far from optimal can its choice be for the median voter? A December 2026 preprint placed the best guarantee of a randomized rule with m candidates between 4 − 3/m and 4 − 1/m for odd m, and asked to close the gap. Some lottery achieves 4 − 3/m for every m ≥ 3, the exact answer for odd m. For odd m ≤ 9 an earlier computer result implies this. OAMD-2026-0065 treats even m.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0039/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Kizilkaya, Kalayci, Kempe and Micha, arXiv:2612.20914v1, Section 8 (Conclusion and Open Problems), last paragraph](https://arxiv.org/abs/2612.20914v1).

AI-generated. No human or peer review. Novelty is not established.

## What changed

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

Earlier versions: [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0039-v2/research/OAMD-2026-0039), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0039-v1/research/OAMD-2026-0039)
