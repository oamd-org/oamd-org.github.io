# The zero forcing number of every power of a cylinder

**Verified note** · Graph theory · OAMD-2026-0052 · version 5 · 2026-12-25

In a colouring game on a graph, a black vertex with exactly one white neighbour turns that neighbour black. How many black vertices must we start with to turn everything black? We answer this for all powers of a cylinder made of b circles of length ℓ. If 1 ≤ k < b, the k-th power needs k·min(2b, ℓ). Lean checks the complete theorem. This naturally continues our study of rectangular grids and a 2026 paper by Abiad, Flagg, Ghasemi Nezhad and Zeijlemaker. We know no source that asks this.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0052/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Our own question, not posed in a paper. It continues the study OAMD-2026-0024 and Abiad, Flagg, Ghasemi Nezhad and Zeijlemaker, arXiv:2610.03892v1, Section 3, on powers of paths, cycles and rectangular grids.](https://arxiv.org/abs/2610.03892v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 5, 2026-12-25**

- The page on the reviews said about the independent proof: “The study says so and leaves the real case open.” That was wrong or not exact. It now says: “The study says so. For real symmetric matrices it gives the answer only in special cases.”
- The page on AI systems said that the sessions that checked the study had no part in the research. That was not exact: the session that reviewed earlier work supplied the counting bound and the derivation for long circles in Section 8, and the derivation for long tori in Section 11. The page now says so. It also no longer says that every edition is checked by Claude Opus 5.6, because some reviews of other studies ran on Claude Opus 5.5.
- That page also said that other sessions asked for corrections before the first publication. It now adds that another AI session made them.
- Section 8 and the page on earlier work said about the counting bound: “It misses many cylinders with ℓ close to 2b.” That is true, but most of the missed cases are not close to 2b. Both places now say on which computed cylinders the bound misses a value.
- The page that compares the text with the Lean files said that the file Audit.lean states the Theorem. It states all values of the Theorem, and the page now says that.
- No theorem, proof or Lean statement changed.

**Version 4, 2026-12-25**

- The formula at the top of the study page was printed without its conditions, which are k at least 1 and circles of length at least 3. The conditions are now there. The theorem in the text always had them.
- The short summary said that the number is k times min(2b, l) for small powers, without saying which powers these are or what b and l are. It now says so: the cylinder is made of b circles of length l, and 1 ≤ k < b.
- The introduction said that Abiad, Flagg, Ghasemi Nezhad and Zeijlemaker began the study of this number for powers of graphs. Others had treated single cases before, for example powers of cycles. It now says that the four authors began the systematic study.
- Section 10 said that Lean states the whole theorem. Lean states all its values. That the power is a complete graph in part (c) is shown there only inside a proof, not as a statement of its own, and the text now says so.
- The page on earlier work said that we have no answer for real symmetric matrices. We know it in special cases, such as b = 1, and the page now says so.
- The page on the AI systems now says that one AI session wrote the first version and that other AI sessions made the later corrections.
- No theorem, proof or Lean file changed.

**Version 3, 2026-12-25**

- The study credited the value for powers of cycles to a paper of 2026. G. J. Chang and J. C.-H. Lin had proved it earlier, in a paper dated 2014, together with the largest kernel dimension of real symmetric matrices. The text, the page on earlier work and the references now say so.
- The counting bound in Section 8 is a known bound, by way of the pathwidth of a graph. The text now names the sources.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The summary said that Abiad, Flagg, Ghasemi Nezhad and Zeijlemaker started the subject. Zero forcing is older. Their paper began the systematic study for powers of graphs, as Section 8 always said.
- No theorem, proof or Lean file changed.

Earlier versions: [version 4](https://github.com/oamd-org/research/tree/OAMD-2026-0052-v4/research/OAMD-2026-0052), [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0052-v3/research/OAMD-2026-0052), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0052-v2/research/OAMD-2026-0052), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0052-v1/research/OAMD-2026-0052)
