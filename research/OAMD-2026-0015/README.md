# Many triangles, small cliques, no induced four-cycle

**Candidate discovery** · Extremal graph theory · OAMD-2026-0015 · version 2 · 2026-12-25

Fløystad and Holmsen bounded the share of triangles in a graph without induced four-cycles by its share of edges and its clique number. They proved this under a topological condition and asked whether it can be dropped. It cannot. Known theorems on finite quotients of buildings already imply this, though we found no one who said so. We give explicit graphs with 3q⁵ vertices, clique number three and q triangles on every edge, for each odd prime power q, with an elementary proof. For q ≥ 9 the bound fails.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0015/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [G. Fløystad and A. F. Holmsen, Clique number and triangle densities in C4-free graphs, arXiv:2608.19686, version 1 (20 August 2026): Question 4, about inequality (6).](https://arxiv.org/abs/2608.19686v1).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 2, 2026-12-25**

- Section 10 credited systolic complexes to Januszkiewicz and Świątkowski alone. Haglund introduced them independently, and their graphs were studied earlier. The credit for the finite quotients of buildings now also names the lattice of Cartwright and Steger on which they rest.
- The one-line description left out that known theorems already imply that such graphs exist. It now says so, as the study always did.
- The page on earlier work called this study and OAMD-2026-0004 "independent". The proofs do not depend on each other, but OAMD-2026-0004 uses a graph from this study as an example.
- The page on Lean said that we compared the formal statements with the text or the source "by hand". A reader could think that a person did this. AI systems did it by reading both, and the page now says so. The page on earlier work said that the proof can be checked by hand and by Lean. It now speaks of a written proof that is also checked in Lean.
- No theorem, proof or Lean file changed.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0015-v1/research/OAMD-2026-0015)
