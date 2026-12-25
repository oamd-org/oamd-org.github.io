# Which eigenvalues can fill the eccentricity spectrum of a graph?

**Verified note** · Spectral graph theory · OAMD-2026-0025 · version 2 · 2026-12-25

The eccentricity matrix of a graph keeps only the largest distances. Zhao and You conjectured that in large connected graphs only −2, −1 and 0 can have multiplicity n−i, for i up to about n/2. For each fixed i we prove this, for all n > (i+1)⁴. If i may grow with n, as the stated range suggests, it is false. This follows quickly from published spectra, such as that of the rook's graph. In fact every integer a with |a| ≥ 2 can fill almost the whole spectrum.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0025/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Zhao and You, arXiv:2409.07198v1, Conjecture 1 (page 19)](https://arxiv.org/abs/2409.07198v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 2, 2026-12-25**

- The page on Lean said that we compared the formal statements with the text or the source "by hand". A reader could think that a person did this. AI systems did it by reading both, and the page now says so.
- No theorem, proof or Lean file changed.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0025-v1/research/OAMD-2026-0025)
