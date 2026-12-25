# A counterexample to a conjecture on tight saturated hypergraphs

**Candidate discovery** · Extremal hypergraph theory · OAMD-2026-0010 · version 7 · 2026-12-25

A hypergraph is saturated if it avoids a pattern but adding any missing edge creates one. Cooper, Desai and Sahay proved that patterns without a k-bridge have only k-tight saturated hosts, and conjectured the converse for connected patterns. We show the converse fails for every edge size r ≥ 4 and every k from 1 to r−2. One example joins two complete blocks of five vertices by one edge. The existence of a bridge alone does not decide the question. For r ≥ 3 we do not settle the case k = r−1.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0010/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Cooper, Desai and Sahay, arXiv:2401.10344v1, Conjecture 1.11, published as Conjecture 1.36 in Electronic Journal of Linear Algebra 40 (2024)](https://arxiv.org/abs/2401.10344v1).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 7, 2026-12-25**

- The page on the reviews said about the review of the mathematics: “It wrote a repaired version, under which the counterexample still works, and tried to break the new statement.” That was wrong or not exact. It now says: “It wrote a repaired version and checked that the counterexample still refutes it and a single edge does not.”
- The page on the reviews said about the review of the mathematics: “… a new session compared every changed sentence with the theorem and the Lean statement and passed the corrected text.” That was wrong or not exact. It now says: “… a new session checked every changed sentence and passed the corrected text.”
- The page on the reviews said about the review of earlier work: “This session looked for an earlier disproof of the conjecture and for papers citing it, and found none.” That was wrong or not exact. It now says: “This session found no earlier disproof of the conjecture, also not in the citing papers that it opened.”
- The page on the reviews said about the review of earlier work: “… that our argument for edge size 3 repeats the authors' own construction,” That was wrong or not exact. It now says: “… that our argument for edge size 3 resembles the authors' construction,”
- The page on the reviews said about the independent proof: “… and found smaller counterexamples of its own.” That was wrong or not exact. It now says: “… and found counterexamples with fewer edges.”
- No theorem, proof or Lean statement changed.

**Version 6, 2026-12-25**

- Section 11 describes smaller counterexamples, but it gave no proof and only pointed to a review that readers cannot see. The two short proofs now stand at the end of Section 11.
- The argument for edge size 3 in Section 8 left out one reason. A forbidden hypergraph with a single edge has no further vertices, because it is connected. Without this the sentence on a single edge would be false.
- Section 8 said that our construction for edge size 3 is the one of the source, with two blocks. This was not exact. The source uses larger blocks, and for its general theorem it extends them to a saturated host. The text now says what is the same and what is not.
- The page on Lean said that the forbidden hypergraph has the vertices 0 to 2r+1. This is true only for our construction. The formal conjecture is about forbidden hypergraphs with any finite number of vertices, and the page now says so.
- The headline formula now says that the forbidden hypergraph is connected.
- The statement on the AI systems spoke of three reviewing sessions. That was the number for the first version. Two further sessions checked versions 2 to 5, and the statement now says so.
- Neither theorem changed, and no Lean file changed.

**Version 5, 2026-12-25**

- Section 11 said that we did not study how few vertices a counterexample can have. An AI session that reviewed the study had found counterexamples with fewer edges, and for k at least 2 also with fewer vertices. The text did not say so. It now describes them.
- The page on earlier work said that a correct characterisation has to look at which splits occur among the bridges. Version 3 had removed nearly the same sentence from the summary, because it says too much. It is now removed there too.
- No theorem, proof or Lean file changed.

**Version 4, 2026-12-25**

- The page on Lean said that "we" compared the formal definition with the source. AI systems did this, and no human. The page now says so.
- No theorem, proof or Lean file changed.

**Version 3, 2026-12-25**

- The summary said that what matters is which splits occur among the bridges. That is still too much: two hypergraphs can have the same splits and different hosts. The summary now says only that the existence of a bridge does not decide the question.
- One sentence in Section 5 spoke of what a single bridge does. Our lemma is about all bridges together, and the sentence now says what the lemma gives.
- Section 11 said that we do not claim ten to be the smallest number of vertices of a counterexample. A reader could take this for an open question. This study does not look at the question, and the text now says so.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The summary said that what matters is how a bridge is split. That was misleading: in our example a bridge split three against one would not save the conjecture either. What matters is which splits occur among the bridges. The subtitle of the PDF and the page on earlier work are corrected in the same way.
- Section 5 now says that the condition of Lemma 3 is necessary but not sufficient, and Section 10 says what our companion study OAMD-2026-0003 proves about it. The lists of what Lean does not check now name this remark.
- We added a missing reference. For ordinary graphs Zsolt Tuza proved one direction of the conjecture in 1989, before the authors we credited.
- The page on Lean said that a comparison was made "by hand". An AI system made it by reading both texts.
- No theorem, proof or Lean file changed.

Earlier versions: [version 6](https://github.com/oamd-org/research/tree/OAMD-2026-0010-v6/research/OAMD-2026-0010), [version 5](https://github.com/oamd-org/research/tree/OAMD-2026-0010-v5/research/OAMD-2026-0010), [version 4](https://github.com/oamd-org/research/tree/OAMD-2026-0010-v4/research/OAMD-2026-0010), [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0010-v3/research/OAMD-2026-0010), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0010-v2/research/OAMD-2026-0010), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0010-v1/research/OAMD-2026-0010)
