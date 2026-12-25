# Voting rules that see only who wins each duel

**Verified note** · Social choice theory · OAMD-2026-0077 · version 2 · 2026-12-25

Voters rank candidates by hidden distances. A voting rule sees only which of two candidates wins each majority duel, and may use a lottery. How far from the best candidate can its choice be? The best guarantee is the same for the median distance and for the total distance. With m ≥ 3 candidates it is 4−3/m if 4 does not divide m, and smaller if it does. For four candidates it is 29/9. This is a note: large parts were known from earlier work.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0077/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Frank and Lederer, arXiv:2403.18340v2, Section 3 (Proposition 1, Theorem 1 and Remark 2), and the study OAMD-2026-0065, Section 9](https://arxiv.org/abs/2403.18340v2).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 2, 2026-12-25**

- The introduction said that Kizilkaya, Kalayci, Kempe and Micha studied the median mainly for rules that see all rankings. They also have rules and bounds for rules that see only the duels. The text now says so.
- Three credits were added: a rule of the same authors with the guarantee 4 minus 1/m, and in the paper on the total distance, earlier claims by Anshelevich and others and by Kempe and a bound of 4.
- No theorem, proof or Lean file changed.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0077-v1/research/OAMD-2026-0077)
