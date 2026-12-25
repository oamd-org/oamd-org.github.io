# Five growth rates for planar switched systems with omitted comparisons

**Verified note** · Control theory · OAMD-2026-0013 · version 4 · 2026-12-25

A planar switched system applies one of n ≥ 2 linear maps at each step, chosen by an adversary. Each mode has an energy between one and two times the squared length. Every switch must at least halve the energy, but each mode may omit one such comparison. The largest growth factor of the squared length per step, over all such systems, is attained. It is 1, 4/5, (81/200)^(1/3), 1/√2 or 1/2. Short patterns of omitted comparisons decide which, and n plays no role.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0013/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [The question is our own and continues our study OAMD-2026-0001. The closest starting point in the literature is Theorem 3 of Jungers, Ahmadi, Parrilo and Roozbehani, A characterization of Lyapunov inequalities for stability of switched systems. It shows that comparisons that miss a switching sequence cannot guarantee stability in general.](https://arxiv.org/abs/1608.08311).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 4, 2026-12-25**

- The section on limits said that any other factor or range changes some of the five numbers. This was wrong. Multiplying both bounds on the energies by one number changes nothing, and another factor multiplies all five numbers by a known amount.
- The list of what Lean does not check left out the remarks on limits and the section on prior work. It now names them.
- No theorem, proof or Lean file changed.

**Version 3, 2026-12-25**

- The page on the use of AI said that all reviews ran on Claude Opus 5.6. The session that proved the claims again without seeing our proof ran on Claude Opus 5.5. The page now says so.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The page on Lean said that we compared the formal statements with the text or the source "by hand". A reader could think that a person did this. AI systems did it by reading both, and the page now says so.
- The description of the review that had not seen our proof used the same words. It now says that this AI session gave a written argument.
- No theorem, proof or Lean file changed.

Earlier versions: [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0013-v3/research/OAMD-2026-0013), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0013-v2/research/OAMD-2026-0013), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0013-v1/research/OAMD-2026-0013)
