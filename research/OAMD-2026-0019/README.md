# Disconnected saturated hosts for patterns of minimum degree at least three

**Verified note** · Extremal combinatorics · OAMD-2026-0019 · version 3 · 2026-12-25

A host hypergraph is saturated if it avoids a forbidden pattern but adding any missing edge creates one. Can a host with an edge fall into separate pieces? For connected patterns with edges of size r ≥ 4 and all degrees at least D ≥ 3, we find how many vertices the pattern needs. For some r one vertex is saved at certain D, which we list. The question is our own, and much of the proof carries over from OAMD-2026-0003.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0019/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [A question of our own, a sequel to OAMD-2026-0003. Background: Cooper, Desai and Sahay, arXiv:2401.10344v1, Section 7 and Conjecture 1.11, which this study does not address](https://arxiv.org/abs/2401.10344v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 3, 2026-12-25**

- The conditions on the degrees that imply our lower bound were credited to Guo, Wang, Cai and Li. That paper quotes them from an earlier one by Liu, Meng and Tian. The text now names Liu, Meng and Tian first. We did not open their paper.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The page on the use of AI said that all reviews ran on Claude Opus 5.6. The session that proved the claims again without seeing our proof ran on Claude Opus 5.5. The page now says so.
- No theorem, proof or Lean file changed.

Earlier versions: [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0019-v2/research/OAMD-2026-0019), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0019-v1/research/OAMD-2026-0019)
