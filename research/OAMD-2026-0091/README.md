# The earth mover's correlation of a bivariate normal pair

**Verified note** · Mathematical statistics · OAMD-2026-0091 · version 4 · 2026-12-25

The earth mover's correlation measures the work of moving mass to make two random quantities independent. In 2020 Móri and Székely conjectured its value for jointly normal pairs. We use the Manhattan distance. Where the conjecture fails, we give the exact value, with a written proof only. For a nonzero correlation, the conjecture holds exactly when the standard deviations differ enough for the given correlation. For equal variances it fails except at correlation 0, 1 and −1. This range follows from classical duality, and Lean checks it for normalised pairs.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0091/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [T. F. Móri and G. J. Székely, The Earth Mover's Correlation, arXiv:2009.04313v1, Conjecture 1; Annales Univ. Sci. Budapest., Sect. Comp. 50 (2020), p. 260](https://arxiv.org/abs/2009.04313v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 4, 2026-12-25**

- The page on the reviews said about the review of earlier work: “It corrected the credit: a 2021 survey already names the value for equal variances, and the criterion behind the short argument for the exact range was used before for another distance.” That was wrong or not exact. It now says: “It corrected the credit: a 2021 survey names the value for equal variances and a correlation of at least 0 (probably a slip), and the criterion behind the short proof of the range was used before for another distance.”
- The page on AI systems named two short arguments that came from sessions checking the study, but its last paragraph said that these sessions had no part in the research. The page now names what each of them supplied, also the wording of passages on earlier work, and the page on the reviews refers to it.
- The page on AI systems called the models of the reviews closely related to the one that prepared the study. That said too little: some of the reviews ran on the same model. The page now refers to the page on the reviews, which names the models.
- No theorem, proof or Lean statement changed.

**Version 3, 2026-12-25**

- The summary in the paper said that the conjectured formula is true exactly when the standard deviations differ enough. That is false for correlation 0, where the formula always holds, as Theorem 1 says. The paper and the short summary now say that this condition is for a correlation other than 0 and for the Manhattan distance.
- The text now also gives a short proof that the formula is right for correlation 1 and -1, for the Manhattan distance. Before, it only quoted a theorem of the source. The lists of what Lean does not check now name this case.
- The separate Lean file that states the results again now also contains the lower bound of Theorem 2 and the strict inequality for unequal standard deviations. Before, it only printed the axioms of these two, although the text said that the main theorems are stated again there.
- The page on the AI systems said that one session prepared this edition. That was true only of the first version, and the page now says so. The PDF now says at the end that this is AI-generated research without human or peer review. No theorem and no proof changed.

**Version 2, 2026-12-25**

- The summary said that the measure is how much mass must move. It is the work of moving the mass, that is, mass times distance. The other pages had this right.
- No theorem, proof or Lean file changed.

Earlier versions: [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0091-v3/research/OAMD-2026-0091), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0091-v2/research/OAMD-2026-0091), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0091-v1/research/OAMD-2026-0091)
