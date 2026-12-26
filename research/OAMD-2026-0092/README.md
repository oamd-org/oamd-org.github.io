# Irreducible counterexamples to a conjecture on doubly stochastic matrices

**Verified note** · Matrix analysis · OAMD-2026-0092 · version 5 · 2026-12-26

Which symmetric doubly stochastic matrices can be recovered from their eigenvalues, up to renaming the places? Mourad and Abbas conjectured that those with positive trace lie on certain line segments. Some earlier counterexamples split into blocks. Zixuan He announced irreducible counterexamples for odd orders from five on. We prove in Lean that irreducible counterexamples exist in every order from four on. Four is the least possible order. The written argument uses Theorem 3.7 of Mourad and Abbas for order three. This note also extends a known result on graphs.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0092/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [B. Mourad and H. Abbas, arXiv:1310.1273v1 (2013), Section 5, Conjecture 5.1 and open question (1); published in Linear and Multilinear Algebra 63 (2015), 869–881](https://arxiv.org/abs/1310.1273v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 5, 2026-12-26**

- The summary said “We give irreducible counterexamples in every order from four on, which is the least possible, with a proof in Lean.” This could suggest that Lean proves minimality. The summary now separates the Lean proof of existence in every order from four on from the written argument for minimality, which uses Theorem 3.7 of Mourad and Abbas for order three.
- Section 6 said “with all its claims” about Theorem 1. It now specifies that Lean checks the two families of counterexamples and the two printed matrices. The list of written proofs already included minimality.
- Section 7 said: “The link between projections with constant diagonal and spherical 2-designs is standard, also under the name "equal-norm tight frames".” That is false. The points of a spherical 2-design have sum zero, and the vectors of an equal-norm tight frame need not. The right name is balanced unit norm tight frames. The projection must also send the vector with all entries 1 to zero. The text and the page on earlier work now say so. Theorem 4 and its proof have both conditions and did not change.
- Credit was missing. The step that five points on a circle are unique, used for the cycle of five vertices in Theorem 3(b), and unions of rotated triangles, as in the example of the octahedron and the hexagon, are in a paper of Heineken, Morillas and Tarazaga from 2020. They take the classification on the circle from a paper of Hong from 1982. Section 7 and the page on earlier work now say this. That page had said “No earlier source found for the rest” about Theorem 3.
- The earlier answer to question (1), with the six-cycle, contradicts Theorem 2.14 in the preprint of Mourad and Abbas for blocks of size three. Our text did not mention this. Section 7 now does. It also says that the case of this theorem that we need is correct and has its own proof in Section 5.
- Section 7 said that “the definitions” are due to Mourad and Abbas. For graphs the notion is older. It now names the definition for matrices only. Section 1 said of the irreducible case “For odd n≥5 it was decided by He”. We know only the abstract of that paper, so the text now says that He announced it. It also says more clearly what the examples of Ma and Zhang leave undecided. Section 7 now also says that the argument of Step 5 occurs in two earlier texts, and gives a source for the fact that regular complete multipartite graphs are DS.
- A GPT-6.3 Astra session found the faults in Sections 1 and 7 when it checked the literature on 25 December 2026. The page on the AI systems now names the sessions that worked on this version and directs readers to the review record for the models used in each review. No theorem, proof or Lean file changed.

**Version 4, 2026-12-25**

- The page on the AI systems said, and the entry for version 3 says, that one session prepared the first version. That is not exact. The session that searched the literature had also written the sentences on the paper of Reams, in Sections 5 and 7 and on the page on earlier work, and the session that checked the mathematics had proposed a few short changes of wording. The page now says so.
- The page on the AI systems did not say that Theorem 1(b) was given to the blind check only after its first report, and that the last sentence of Theorem 4 and the six-cycle in Theorem 3(b) were not given to it. It now says so.
- Two expressions in earlier entries were unclear. In the entry for version 2, the starting matrix is the matrix C_n of Section 1. In the entry for version 3, the list of open points is the list of limits in Section 8.
- No theorem, proof or Lean statement changed.

**Version 3, 2026-12-25**

- The remark at the end of Section 4 and the list of open points speak of parameters for which Theorem 1(b) makes no statement. They named this range only for n at least 6. It also exists for n = 4, where it is the range of rho above 1 and up to 2. The text now says so, and it says that this study does not settle the range.
- The table of what Lean checks did not say that the two formal statements of Theorem 2 differ. The one in the main file is about the graph of the theorem. The one in the separate statement file says only that a graph with these properties exists. The table now says this.
- The page on the AI systems said that one session prepared this edition. That was true only of the first version, and the page now says so. No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- For t between 0 and 1/n, the matrix in Theorem 1(a) lies on the segment from the starting matrix to the matrix of He, and the same argument works for it. The text had listed this case next to the even orders without saying so. The credit is now given.
- No theorem, proof or Lean file changed.

Earlier versions: [version 4](https://github.com/oamd-org/research/tree/OAMD-2026-0092-v4/research/OAMD-2026-0092), [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0092-v3/research/OAMD-2026-0092), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0092-v2/research/OAMD-2026-0092), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0092-v1/research/OAMD-2026-0092)
