# The most stable frames for phase retrieval: tight in the plane, icosahedral for six vectors in space

**Verified note** · Signal processing · OAMD-2026-0067 · version 5 · 2026-12-25

Some detectors record the size of a signal but not its sign. Which m measuring vectors make small errors do the least harm? In 2025 Z. Xu, Z. Xu and X. Zhang conjectured that every best choice is a tight frame, and proved it in the plane unless m is a power of two. We prove it in the plane for every m ≥ 3, and in space for five and six vectors. The best six lie along the axes of an icosahedron. The matrix bounds for space were known.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0067/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Z. Xu, Z. Xu and X. Zhang, Optimal frames for phase retrieval from edge vectors of optimal polygons, arXiv:2510.04099v3, Conjecture 1.2](https://arxiv.org/abs/2510.04099v3).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 5, 2026-12-25**

- The page on the reviews said about the review of the mathematics: “This session re-derived all proofs, compared the Lean statements with the text and tested the bounds with its own programs.” That was wrong or not exact. It now says: “This session re-derived all proofs, compared the Lean statements with the text and recomputed the best values by program.”
- The page on the reviews said about the review of the mathematics: “Both passages were rewritten as it asked.” That was wrong or not exact. It now says: “Both passages were then rewritten.”
- The page on AI systems called the models of the reviews closely related to the one that prepared the study. That said too little: some of the reviews ran on the same model. The page now refers to the page on the reviews, which names the models.
- The page on AI systems now says that later versions contain corrections by other AI sessions.
- The page on AI systems said that the sessions that checked the study had no part in the research. That was not exact: the session that searched the literature wrote passages on earlier work, and the session that checked the proofs supplied some words. The page now names these passages.
- No theorem, proof or Lean statement changed.

**Version 4, 2026-12-25**

- Section 11 said that our Theorem 1 does not give the smallest value for eight vectors in the plane and for larger powers of two. That was misleading. Theorem 1 gives no value for any number of vectors, and for 4, 8, 16, 32 and 64 vectors the value is known from the work of others on polygons. Section 11 now says where the values come from.
- Section 5 now says that we have not read the works on the best octagon and do not know whether there is only one.
- The text and the summary said that the case of an odd factor was known. Every number has the odd factor 1. Meant are the numbers that are not powers of two, and the text now says so.
- No theorem, proof or Lean file changed.

**Version 3, 2026-12-25**

- The title now says that the icosahedral answer in space is for six vectors. The theorem always said so.
- The text on polygons left out eight vectors in the plane without saying so. It now says that this case is known, according to the source.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- Section 10 gave the question to Xu, Xu and Zhang. Xia, Xu and Xu asked it, as Section 1 and the page on earlier work already said. Section 10 now says so too.
- No theorem, proof or Lean file changed.

Earlier versions: [version 4](https://github.com/oamd-org/research/tree/OAMD-2026-0067-v4/research/OAMD-2026-0067), [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0067-v3/research/OAMD-2026-0067), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0067-v2/research/OAMD-2026-0067), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0067-v1/research/OAMD-2026-0067)
