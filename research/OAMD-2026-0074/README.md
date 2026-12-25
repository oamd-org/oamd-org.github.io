# No tree is worse than the star in the random tree search game

**Candidate discovery** · Probability theory · OAMD-2026-0074 · version 3 · 2026-12-25

A target is hidden at a vertex of a tree. Two players guess in turn, at random, and after each wrong guess they learn which piece contains the target. Boppana and Lewis conjectured that, among trees of equal size, none is worse for the first player than the star and none better than the path. Blake Stone proved the path half, and the star half for even order, in December 2026. We prove the star half for odd order. With Stone's result this completes the proof of the conjecture.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0074/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Boppana and Lewis, The tree search game for two players, Australas. J. Combin. 82(2) (2022) 119-145, arXiv:2008.11543v2, Conjecture 5.3 (lower half for odd n, named as open in a note by B. Stone of 23 December 2026)](https://arxiv.org/abs/2008.11543v2).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 3, 2026-12-25**

- The short descriptions said that no tree is worse for the first player than the star. They left out that both must have the same number of vertices. Without this condition the sentence is false: with three vertices the star gives five ninths, with four vertices it gives only one half. The title is a short form of the same statement. It also means trees with the same number of vertices.
- The page on earlier work called the result a discovery. It is a candidate discovery: we found no earlier proof, but novelty is not established. The page now says so.
- The proof of Proposition 3 did not treat stars separately, and for them the recursion in the proof names trees that do not exist. The case is now treated first. The proposition is unchanged.
- The text said that Lean does not check the values for three and five vertices. Lean checks them for the star. Only the double star and the path with five vertices are not checked. The text now says so.
- The page on the use of AI said that one session prepared this edition. That is true for the first version only, and the page now says so.
- No theorem and no Lean file changed.

**Version 2, 2026-12-25**

- The text said that an inequality in Stone's note would give the odd case, and that the note does not prove it. By an identity in the same note the inequality is equivalent to Theorem 1, so Theorem 1 proves it. The text now says so.
- No theorem, proof or Lean file changed.

Earlier versions: [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0074-v2/research/OAMD-2026-0074), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0074-v1/research/OAMD-2026-0074)
