# When can the entropy of a sum exceed the entropy of a difference?

**Candidate discovery** · Information theory · OAMD-2026-0083 · version 3 · 2026-12-25

Roll the same die twice. Is the sum less predictable than the difference? Measured by entropy, it sometimes is. Abbe, Li and Madiman asked for the smallest modulus with such an example. We show that it is 4, and we determine all abelian groups that have an example. For whole numbers we lower the known number of values from 8 to 5. A written proof, not checked by Lean, shows that three values are not enough. Whether four are enough stays open.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0083/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [E. Abbe, J. Li and M. Madiman, Entropies of weighted sums in cyclic groups and an application to polar codes, Entropy 19 (2017), article 235, arXiv:1512.00135v4, Remarks 2 and 3 on page 5 of the preprint](https://arxiv.org/abs/1512.00135v4).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 3, 2026-12-25**

- Our direct proof for groups with three elements was called different and shorter. It is a special case of a theorem of Harremoës and Topsøe (2001) on the largest entropy for a given sum of squares. The text now credits them.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The text did not say that the third example of the source has only six values. It does now. The number eight holds for whole numbers.
- One remark could be read as if the case of more than three values were settled. It concerns only some sets of four integers, and the text now says so.
- No theorem, proof or Lean file changed.

Earlier versions: [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0083-v2/research/OAMD-2026-0083), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0083-v1/research/OAMD-2026-0083)
