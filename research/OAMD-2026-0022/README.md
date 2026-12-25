# The slowest fair coupon collector: a Lean check of a known theorem

**Verified note** · Probability · OAMD-2026-0022 · version 4 · 2026-12-25

Every box holds the same number of coupons, and each coupon is in equally many allowed boxes. Which boxes make a collector wait longest? Barak-Pelleg and Berend asked this in 2026. An anonymous paper of 25 November 2026 answered it whenever sets of at least two missing coupons can form a Steiner system of pairs: exactly these families are slowest. We found the same theorem and proof a month later and claim no discovery. We add a Lean check of the theorem for fair families.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0022/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Anonymous, Extremal laws for coupon collection with group drawings, Zenodo, 25 November 2026, Theorem 3.1. It answers a question of Barak-Pelleg and Berend, arXiv:2606.28216v1, Introduction, page 2](https://doi.org/10.5281/zenodo.24534721).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 4, 2026-12-25**

- The last sentence of Section 4 said that no scheme with unequal probabilities but equal treatment of all coupons is slower. We prove this only when a Steiner system with the right parameters exists. The text now states this condition, and it says that otherwise we make no comparison with the slowest fair family.
- The summary said that the question stays open where no Steiner system exists, apart from trivial and very small cases. It now speaks of the exact answer, because the paper [6] gives the largest expected value approximately in many of these cases.
- The formula shown with the title left out that the bound is for fair families. It says so now.
- The statement on the AI systems said that one session wrote the text. This holds for the first version only, and the statement now says so.
- No theorem, proof or Lean file changed.

**Version 3, 2026-12-25**

- The text said that the question stays open where no Steiner system exists. For the exact maximum this is right, but Theorem 4.1 of the paper [6] already gives the largest expected value approximately in many of these cases, when the number of coupons is large. The text now says so.
- The list of what [6] proves beyond our theorem now also names its results on the fastest schemes and one more small case.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The page on Lean said that we compared the formal statements with the text or the source "by hand". A reader could think that a person did this. AI systems did it by reading both, and the page now says so.
- No theorem, proof or Lean file changed.

Earlier versions: [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0022-v3/research/OAMD-2026-0022), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0022-v2/research/OAMD-2026-0022), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0022-v1/research/OAMD-2026-0022)
