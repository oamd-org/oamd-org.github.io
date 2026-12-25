# The most stable frames for phase retrieval: tight in the plane, icosahedral for six vectors in space

**Verified note** · Signal processing · OAMD-2026-0067 · version 3 · 2026-12-25

Some detectors record the size of a signal but not its sign. Which m measuring vectors make small errors do the least harm? In 2025 Z. Xu, Z. Xu and X. Zhang conjectured that every best choice is a tight frame, and proved it in the plane when m has an odd factor. We prove it in the plane for every m ≥ 3, and in space for five and six vectors. The best six lie along the axes of an icosahedron. The matrix bounds used in space were known.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0067/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Z. Xu, Z. Xu and X. Zhang, Optimal frames for phase retrieval from edge vectors of optimal polygons, arXiv:2510.04099v3, Conjecture 1.2](https://arxiv.org/abs/2510.04099v3).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 3, 2026-12-25**

- The title now says that the icosahedral answer in space is for six vectors. The theorem always said so.
- The text on polygons left out eight vectors in the plane without saying so. It now says that this case is known, according to the source.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- Section 10 gave the question to Xu, Xu and Zhang. Xia, Xu and Xu asked it, as Section 1 and the page on earlier work already said. Section 10 now says so too.
- No theorem, proof or Lean file changed.

Earlier versions: [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0067-v2/research/OAMD-2026-0067), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0067-v1/research/OAMD-2026-0067)
