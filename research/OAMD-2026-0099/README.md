# One of two facilities: every strategyproof random rule sometimes loses at least a tenth

**Verified note** · Algorithmic mechanism design · OAMD-2026-0099 · version 3 · 2026-12-25

A street can get a library or a sports hall, not both. Residents may lie about where they live. We show that every randomized strategyproof rule has a case with six residents where the expected total benefit is at most nine tenths of the best possible. So its approximation ratio is at least 10/9. The best earlier published lower bound that we found is 24/23, from 2024. A computation shows that 10/9 is not optimal. Our study OAMD-2026-0055 has a rule with ratio 3/2. The proof is checked in Lean.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0099/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [A. Deligkas, A. Filos-Ratsikas and A. A. Voudouris, arXiv:2105.02712v1, Table 1 and Section 7 (Games and Economic Behavior 139, 2023)](https://arxiv.org/abs/2105.02712v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 3, 2026-12-25**

- The program behind the number 1.1115 in Section 8 treats two agents who want the same facility as interchangeable. The explanation at its top did not say why this is allowed. It now does: one may average the rule over the exchange of such agents. The program, its result and the number are unchanged.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The earlier lower bound 24/23 was dated 2025. It already stands in the abstract of a conference paper by Fang and Liu of 2024, which the study did not name. The year is corrected and the paper is credited.
- No theorem, proof or Lean file changed.

Earlier versions: [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0099-v2/research/OAMD-2026-0099), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0099-v1/research/OAMD-2026-0099)
