# An Ore-type condition allows too few edges for a Hamiltonian Berge cycle up to about 2r² vertices

**Verified note** · Extremal hypergraph theory · OAMD-2026-0095 · version 3 · 2026-12-25

A Hamiltonian Berge cycle on n vertices needs n edges. Li, Lu and Luo asked whether an Ore-type degree condition gives one in all large hypergraphs with edges of at most r vertices. Extending our study OAMD-2026-0035 (r = 3), we ask when the condition, with additive constant d ≥ 0, allows fewer than n edges. It never does for d ≤ 2r−3 and n > (r−1)(2r−1)−d. It does for n = 2(r−2)²−d if r−3 is a prime power and d ≤ 2r−7. The question stays open.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0095/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Li, Lu and Luo, An Ore-type theorem for [3]-graphs, arXiv:2505.12035v1, Question 30](https://arxiv.org/abs/2505.12035v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 3, 2026-12-25**

- The page on the reviews said about the review of the mathematics: “It contributed Theorem 3 (a) itself, and corrected six sentences, among them the one-line summary.” That was wrong or not exact. It now says: “It contributed Theorem 3 (a). The one-line summary it wrote lacked a condition and is corrected.”
- The page on the reviews also said of the review of the mathematics: “It found no error.” It found none in the theorems, the proofs or the Lean statements, but some sentences of the text were wrong or not exact. They were corrected before publication. The page now says so.
- The page on AI systems now also names the words that the review of the mathematics supplied, and the page on the reviews refers to it.
- The page on AI systems named Claude Opus 5.5 as a second model of the reviews. Our records show only Claude Opus 5.6, the model that also prepared the study. The page now refers to the page on the reviews, which names the models.
- The page on AI systems now says that all later versions contain corrections, not only those that it named.
- No theorem, proof or Lean statement changed.

**Version 2, 2026-12-25**

- The one-line description spoke of an Ore-type condition and did not say that its additive constant must stay fixed while r grows. Read for any constant, it was false. It now speaks of Ore's condition for shadow degrees (numbers of neighbours), which is the case of the constant 0.
- The summary compared our examples only with a construction in the source of the question, which has about r²/2 vertices. Coverings of a known kind give about r², as Sections 2 and 9 already said. The summary now names them. Compared with these the gain is a factor of about 2, not 4.
- The definition of the largest number of vertices in Section 2 now says that r is at least 2. In Section 3 a sentence that did not follow from the one before is replaced by the count: ten points and seven blocks.
- The footer of the PDF did not name the study. It now gives the number and the version.
- The page on the use of AI now says that another AI session made these corrections.
- No theorem, proof or Lean file changed.

Earlier versions: [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0095-v2/research/OAMD-2026-0095), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0095-v1/research/OAMD-2026-0095)
