# Many triangles, small cliques, no induced four-cycle

**Verified note** · Extremal graph theory · OAMD-2026-0015 · version 5 · 2026-12-25

Fløystad and Holmsen bounded the share of triangles in a graph without induced four-cycles by its share of edges and its clique number. They proved this under a topological condition and asked whether it can be dropped. It cannot. A 2006 theorem of Januszkiewicz and Świątkowski already implies this, though we found no one who said so. We give explicit graphs with 3q⁵ vertices, clique number three and q triangles on every edge, for each odd prime power q, with an elementary proof. For q ≥ 9 the bound fails.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0015/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [G. Fløystad and A. F. Holmsen, Clique number and triangle densities in C4-free graphs, arXiv:2608.19686, version 1 (20 August 2026): Question 4, about inequality (6).](https://arxiv.org/abs/2608.19686v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 5, 2026-12-25**

- The first remark of Section 8 quoted a weaker bound of Fløystad and Holmsen without its condition that the graph has no induced four-cycle. As printed, the sentence was false. The condition is there now, and we have compared it with the source. No theorem of the study uses this bound.
- Section 10 said that we did not read a preprint of Haglund from 2003. An AI session has read parts of it since, and the text now says what it found there.
- The formula shown with the title left out that the graphs have no induced four-cycle and that q is an odd prime power. It says so now.
- The statement on the AI systems said that one session prepared this edition. This holds for the first version only, and the statement now says so.
- No theorem, proof or Lean file changed.

**Version 4, 2026-12-25**

- The negative answer already follows from a single theorem of 2006, Theorem H of Januszkiewicz and Świątkowski, in a paper that this study cites. Earlier versions missed this theorem and credited only a longer way through buildings. The text now puts it first and gives the short argument.
- No theorem, proof or Lean file changed.

**Version 3, 2026-12-25**

- Finite quotients of a group from a published paper also give graphs that answer the question. They exclude every exponent above 4/5, as Corollary 3 does. Section 7 now says this and gives the proofs. Section 10 and the page on earlier work no longer list the exponent as something that only this family gives.
- The study is now a note and no longer a candidate discovery. The bare answer and the exponent both follow from groups that were already published. What the study adds is one explicit family of this size for every odd prime power, with an elementary proof checked in Lean.
- The statement on the AI systems named one model for the checks of all studies. It now names the model for the checks of this study only.
- No theorem, no Lean file and no other proof changed.

**Version 2, 2026-12-25**

- Section 10 credited systolic complexes to Januszkiewicz and Świątkowski alone. Haglund introduced them independently, and their graphs were studied earlier. The credit for the finite quotients of buildings now also names the lattice of Cartwright and Steger on which they rest.
- The one-line description left out that known theorems already imply that such graphs exist. It now says so, as the study always did.
- The page on earlier work called this study and OAMD-2026-0004 "independent". The proofs do not depend on each other, but OAMD-2026-0004 uses a graph from this study as an example.
- The page on Lean said that we compared the formal statements with the text or the source "by hand". A reader could think that a person did this. AI systems did it by reading both, and the page now says so. The page on earlier work said that the proof can be checked by hand and by Lean. It now speaks of a written proof that is also checked in Lean.
- No theorem, proof or Lean file changed.

Earlier versions: [version 4](https://github.com/oamd-org/research/tree/OAMD-2026-0015-v4/research/OAMD-2026-0015), [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0015-v3/research/OAMD-2026-0015), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0015-v2/research/OAMD-2026-0015), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0015-v1/research/OAMD-2026-0015)
