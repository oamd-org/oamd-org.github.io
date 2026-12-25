# Voting rules that see only who wins each duel

**Verified note** · Social choice theory · OAMD-2026-0077 · version 4 · 2026-12-25

Voters rank candidates by hidden distances. A voting rule sees only which of two candidates wins each majority duel, and may use a lottery. How far from the best candidate can its choice be? The best guarantee is the same for the median distance and for the total distance. With m ≥ 3 candidates it is 4−3/m if 4 does not divide m, and smaller if it does. For four candidates it is 29/9. This is a note: large parts were known from earlier work.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0077/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Frank and Lederer, arXiv:2403.18340v2, Section 3 (Proposition 1, Theorem 1 and Remark 2), and the study OAMD-2026-0065, Section 9](https://arxiv.org/abs/2403.18340v2).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 4, 2026-12-25**

- The page on the reviews said about the review of the mathematics: “This session re-derived both theorems, compared the definitions with the source and the Lean statements with the text, and recomputed the best guarantees for three to six candidates in exact arithmetic. It found no error and required no change. The value for eight candidates comes from an earlier study of this series; the session did not recompute it.” That was wrong or not exact. It now says: “This session re-derived both theorems, compared the definitions with the source and the Lean statements with the text, and recomputed the best guarantees for three to eight candidates in exact arithmetic. The values for eight candidates are computed and not proved. It found no error in the mathematics and required no change. It overlooked that the PDF of the first two versions did not say that no human has reviewed the work.”
- The page on the reviews did not say that the review of earlier work had missed three credits and had proposed misleading words for the introduction. Version 2 corrected both. The page now says so.
- The page on the AI systems said that the sessions that checked the study had no part in the research. That was not exact. The one that checked the mathematics had suggested a step of the argument in Section 2. The one that searched for earlier work had proposed a sentence in Section 8, a row of the page on earlier work and two sentences of the list of changes for version 3. The words of two passages in Section 2 came from a separate session that read the study later. The page now names all of this. For the models of the reviews it now refers to the page on the reviews.
- No theorem, proof or Lean statement changed.

**Version 3, 2026-12-25**

- The PDF did not say that no human has reviewed the study. It now says so at the end.
- The argument that a best guarantee exists left out a step: for every tournament, some candidate reaches all others by paths of at most two arrows, so that some guarantee is possible at all. The step is now in Section 2.
- For eight candidates, the comparison with rules that see complete rankings said only that the exact value is not known. Two computed values from an earlier study in this series suggest that a rule that sees only the duels loses something there, too. The text now gives both numbers and says that they are computed and not proved.
- The page on the use of AI said that one session prepared this edition. That is true for the first version only, and the page now says so.
- No theorem changed, and no proof of a theorem and no Lean file changed.

**Version 2, 2026-12-25**

- The introduction said that Kizilkaya, Kalayci, Kempe and Micha studied the median mainly for rules that see all rankings. They also have rules and bounds for rules that see only the duels. The text now says so.
- Three credits were added: a rule of the same authors with the guarantee 4 minus 1/m, and in the paper on the total distance, earlier claims by Anshelevich and others and by Kempe and a bound of 4.
- No theorem, proof or Lean file changed.

Earlier versions: [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0077-v3/research/OAMD-2026-0077), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0077-v2/research/OAMD-2026-0077), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0077-v1/research/OAMD-2026-0077)
