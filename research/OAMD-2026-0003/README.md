# Sharp orders for disconnected saturated hypergraphs

**Candidate discovery** · Graph theory and combinatorics · OAMD-2026-0003 · version 5 · 2026-12-26

A host hypergraph is saturated if it avoids a forbidden pattern but adding any missing edge creates one. Can a saturated host with at least one edge fall into separate pieces? For connected patterns with no degree-one vertices and edges of size r ≥ 4, we find exactly how many vertices the pattern needs before this can happen. At each such size we also find the largest finite value of the minimum host size. The answer changes at powers of two.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0003/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Cooper, Desai and Sahay, Electronic Journal of Linear Algebra 40 (2024), Conjecture 1.36](https://doi.org/10.13001/ela.2024.8497).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 5, 2026-12-26**

- The one-line description said: “For connected r-uniform patterns (r≥4) without degree-one vertices, we find the smallest order allowing a nonempty disconnected saturated host, and the largest minimum host order.” The last part was false as it stood. Over all these patterns there is no largest minimum host order: it grows without bound with the number h of vertices of the pattern, and some patterns have no such host at all. The theorem and the summary give the largest finite value for each fixed h. The description now says: “For connected r-uniform h-vertex patterns (r≥4, degrees ≥2), we find which h allow disconnected saturated hosts with edges, and the largest finite minimum host order.”
- GPT-6.3 Astra found this fault when it read version 4 on 25 December 2026. The page on AI systems now names this reading. It also says that the same model had led the research.
- The page on AI systems now ends with a paragraph on how OAMD has every edition checked before publication.
- No theorem, proof or Lean file changed.

**Version 4, 2026-12-25**

- The page on the reviews said about the review of the mathematics: “… a clearer one-sentence summary, and two missing remarks in the lower bound.” That was wrong or not exact. It now says: “… a correct one-line summary, and two missing remarks in the lower bound.”
- The page on the reviews said about the review of the mathematics: “… a new session compared every changed sentence with the theorem and the Lean statement and passed the corrected text.” That was wrong or not exact. It now says: “… a new session checked every changed sentence and passed the corrected text.”
- The page on the reviews said about the review of earlier work: “… already gives disconnected saturated hosts for all larger orders.” That was wrong or not exact. It now says: “… already gives, for every h above r(r+1), a forbidden hypergraph on h vertices with a disconnected saturated host.”
- The page on the reviews said about the review of earlier work: “It found no earlier source for the exact threshold, the saving just below it, or the general maximum.” That was not exact, because the threshold already contains the saving. It now says: “It found no earlier source for the exact threshold, with its saving of one vertex for some edge sizes, or the general maximum.”
- The page on the reviews said about the independent proof: “… and checked the threshold by exact search for edge sizes 4 to 16.” That was wrong or not exact. It now says: “… and a program using part of them agreed for edge sizes 4 to 16.”
- The page on AI systems now names two short passages written by the session that checked the mathematics.
- No theorem, proof or Lean statement changed.

**Version 3, 2026-12-25**

- We added a missing credit. The tree in the proof is a case of a general theorem of Cunningham, Cheng, and Fleiner and Jordán on the minimum cuts of a hypergraph. That theorem gives neither the smallest order nor the largest minimum.
- The conditions on the forbidden hypergraph stood before the theorem but not in it. The theorem now says itself that the hypergraph is connected and has no vertex of degree one, and that edges have at least four vertices. The headline formula says so too.
- The page on Lean said that the separate statement file checks three numerical pairs. It does more: it also states the threshold and the upper bound in general.
- No proof and no Lean file changed, and the theorem claims the same as before.

**Version 2, 2026-12-25**

- We added a missing reference. For ordinary graphs, the crossing argument used in one half of our split test is older than the source we credited: Zsolt Tuza published it in 1989.
- The one-line description left out two conditions of the theorem: all edges have the same size, which is at least four, and the host has at least one edge.
- No theorem, proof or Lean file changed.

Earlier versions: [version 4](https://github.com/oamd-org/research/tree/OAMD-2026-0003-v4/research/OAMD-2026-0003), [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0003-v3/research/OAMD-2026-0003), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0003-v2/research/OAMD-2026-0003), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0003-v1/research/OAMD-2026-0003)
