# Five quantum states whose overlaps no pure states have

**Verified note** · Quantum information theory · OAMD-2026-0081 · version 5 · 2026-12-26

A 2025 thesis conjectures that every list of overlaps on the boundary of the possible lists comes from pure quantum states. This is false for five states: one overlap 0 and nine overlaps ½ are possible, but not for pure states. The same happens in every graph with five pairwise adjacent vertices. Lean checks these two statements. If each state is compared with at most three others, pure states are always enough, so five is the smallest number. This part is only written and follows quickly from a known theorem.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0081/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [R. Wagner, Coherence and contextuality as quantum resources, PhD thesis, arXiv:2511.16785v1, Conjecture 7.21 (p. 164)](https://arxiv.org/abs/2511.16785v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 5, 2026-12-26**

- Section 8 said about mutually unbiased bases: “Such bases are called mutually unbiased, and C^d has at most d+1 of them”. For d = 1 that is false if bases that differ only by a phase count as different, as the text allowed. The sentence now begins “For d ≥ 2”. The study uses the bound only for d = 2, where it is three.
- The last line of the paper said: “Lean checks the formal statements listed in Section 7 and nothing else.” That was false. Lean also checks statements that Section 7 does not list, for example that every list realised by pure states belongs to the set of all possible lists. The table on the page on Lean lists this one. The line now says: “Section 7 summarises which results Lean checks.”
- GPT-6.3 Astra found these two sentences when it read the study on 25 December 2026. The page on the AI systems now says so.
- No theorem and no Lean file changed.

**Version 4, 2026-12-25**

- The page on the reviews said about the review of the mathematics: “This session re-derived every step, including the topological argument in Lemma 4, compared the quotations and definitions with the thesis, and restated the Lean theorems in basic terms.” That was wrong or not exact. It now says: “This session re-derived every step, including the topological argument in Lemma 4, compared the quotations and definitions with the thesis, and restated Theorem 1 in Lean in basic terms.”
- The page on AI systems said that the sessions that checked the study had no part in the research. That was not exact. The page now names more of the passages and arguments that came from them. For the models of these sessions the page now refers to the page on the reviews.
- No theorem, proof or Lean statement changed.

**Version 3, 2026-12-25**

- The test program and its stored output called the number 3.95e-04 the best fit by pure states to the list of Theorem 1. That was false. The fitted vectors do not have length exactly 1, and the number contains the errors of their squared lengths. The program and its output now say so. The number is the same, and neither the paper nor a proof uses it.
- The page on the AI systems now says that other AI sessions made the corrections after the first version.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The text gave the case of graphs without a K4 minor, and the failure of Conjectures 7.22 and 7.23, to our study OAMD-2026-0038 alone. That study says that both follow in a few lines from earlier work of others. The text now names this work.
- No theorem, proof or Lean file changed.

Earlier versions: [version 4](https://github.com/oamd-org/research/tree/OAMD-2026-0081-v4/research/OAMD-2026-0081), [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0081-v3/research/OAMD-2026-0081), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0081-v2/research/OAMD-2026-0081), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0081-v1/research/OAMD-2026-0081)
