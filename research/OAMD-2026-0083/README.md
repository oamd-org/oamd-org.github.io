# When can the entropy of a sum exceed the entropy of a difference?

**Candidate discovery** · Information theory · OAMD-2026-0083 · version 5 · 2026-12-25

Roll the same die twice. Is the sum less predictable than the difference? Measured by entropy, it sometimes is. Abbe, Li and Madiman asked for the smallest modulus with such an example. We show that it is 4, and we determine all abelian groups that have an example. For whole numbers we give an example with 5 values, where the source had 8. A written proof, not checked by Lean, shows that three whole numbers are not enough. Whether four are enough stays open.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0083/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [E. Abbe, J. Li and M. Madiman, Entropies of weighted sums in cyclic groups and an application to polar codes, Entropy 19 (2017), article 235, arXiv:1512.00135v4, Remarks 2 and 3 on page 5 of the preprint](https://arxiv.org/abs/1512.00135v4).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 5, 2026-12-25**

- The page on the reviews said about the review of the mathematics: “This session checked every step and constant again with exact arithmetic, also in the long proof that three whole numbers are not enough.” That was wrong or not exact. It now says: “This session checked every step and recomputed every constant, also in the long proof that three whole numbers are not enough.”
- The novelty assessment and the page on the reviews said that the session that checked the literature read the four arXiv versions of the source. It read parts of the newest one and searched the three older ones for certain words. The novelty assessment also said that this session looked at the papers that cite the source or the paper of Lapidoth and Pete. It read their titles and some of the abstracts. The texts now say this.
- The page on AI systems said that the sessions that checked the study had no part in the research. That was not exact: two of them supplied wording that is now in the text. The page now names it.
- The page on AI systems called the models of the reviews closely related to the one that prepared the study. That said too little: some of the reviews ran on the same model. The page now refers to the page on the reviews, which names the models.
- No theorem, proof or Lean statement changed.

**Version 4, 2026-12-25**

- The summary said that eight was the best known number of values for whole numbers. That claimed more than we know. Eight is the number in the examples of the source, and the text now says so.
- Four short steps were missing in the proofs and are now written out: inequality (1) holds for all weights that are not negative and not only for probabilities, the function in Step 3 of Section 6 is continuous up to t = 1, the last bound in Step 5 decreases, and Corollary 2 for m = 3.
- Section 9 now names a paper of Cohen and Zamir (2008) that we could not read. According to Lapidoth and Pete, it shows that the two entropies can differ by almost one bit. We do not know whether it contains small examples. The section also repeats the credit to Harremoës and Topsøe for the case of three elements.
- The headline formula now says that the group is abelian. The theorem always said so.
- No theorem and no Lean file changed.

**Version 3, 2026-12-25**

- Our direct proof for groups with three elements was called different and shorter. It is a special case of a theorem of Harremoës and Topsøe (2001) on the largest entropy for a given sum of squares. The text now credits them.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The text did not say that the third example of the source has only six values. It does now. The number eight holds for whole numbers.
- One remark could be read as if the case of more than three values were settled. It concerns only some sets of four integers, and the text now says so.
- No theorem, proof or Lean file changed.

Earlier versions: [version 4](https://github.com/oamd-org/research/tree/OAMD-2026-0083-v4/research/OAMD-2026-0083), [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0083-v3/research/OAMD-2026-0083), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0083-v2/research/OAMD-2026-0083), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0083-v1/research/OAMD-2026-0083)
