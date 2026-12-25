# Weak Hardy quasi-arithmetic means are Hardy means near zero

**Candidate discovery** · Real analysis · OAMD-2026-0080 · version 3 · 2026-12-25

Replace each term of a positive sequence by a mean of the terms up to it. A mean is weak Hardy if every convergent series stays convergent. It is Hardy if the new sum is at most a fixed constant times the old one. For quasi-arithmetic means the two properties differ. Pasteczka conjectured in 2018 that such a mean is weak Hardy exactly when it is Hardy for terms below some positive bound. One direction was known. We prove the other, for all symmetric, monotone, repetition-invariant means.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0080/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Paweł Pasteczka, Weakening of the Hardy property for means, Bulletin of the Australian Mathematical Society 101 (2020), page 123; preprint arXiv:1812.00358v1, page 6](https://doi.org/10.1017/S0004972719000686).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 3, 2026-12-25**

- Two parts of the result were implied by known work that the text did not name. The inequality at the end of Step 3 follows in a few lines from a paper of Páles and Pasteczka (2019). For increasing concave functions with a finite limit at 0 the conjecture follows from results on Cesàro–Orlicz spaces, mainly by Kiwerski and Kolwicz (2018). Both are now credited. We found nothing that implies the conjecture as a whole.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The conjecture is from 2018, not from 2020. It is in the preprint of December 2018; 2020 is the year of the journal issue.
- Two steps of the proof use ideas that are in a paper of Páles and Pasteczka of 2016: sorting the sequence, and writing every term twice. The text now credits them.
- The section on limits said that we did not know whether the mean must be nondecreasing and repetition invariant. Neither condition can be dropped, and the section now has a short example for each. These two examples were not checked by Lean.
- Two sentences are now clearer: what the source asks in its Remark 3.7, and for which means the equivalence is routine.
- No theorem, proof or Lean file changed.

Earlier versions: [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0080-v2/research/OAMD-2026-0080), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0080-v1/research/OAMD-2026-0080)
