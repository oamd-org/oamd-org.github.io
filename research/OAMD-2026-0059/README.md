# Counting transversals of Latin squares of even order modulo four

**Verified note** · Combinatorial design theory · OAMD-2026-0059 · version 3 · 2026-12-25

In a Latin square every symbol occurs once in each row and column. A transversal is a choice of cells meeting every row, column and symbol exactly once. For even orders Best and Wanless conjectured how the number of transversals is related, modulo four, to counts of near misses. The GitHub user burgerge published Lean proofs of both conjectures on 13 December 2026. We found our proof separately and later. This note gives a complete written proof and a second proof in Lean. It claims no discovery.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0059/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Best and Wanless, Parity of transversals of Latin squares, Algebraic Combinatorics 3 (2020), Conjectures 2.13 and 4.13 (Conjectures 15 and 44 in arXiv:1912.11230v1). Proved earlier in Lean by burgerge, github.com/burgerge/latin-square-transversal-parity, 13 December 2026.](https://arxiv.org/abs/1912.11230v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 3, 2026-12-25**

- The page on the reviews said about the review of the mathematics: “In the first version one Lean file did not compile and one sentence claimed too much for Lean.” That was wrong or not exact. It now says: “In the first draft one Lean file did not compile and one sentence claimed too much for Lean.”
- The page on the reviews said about the review of the mathematics: “This session re-derived the proof line by line, compared the Lean statements with the printed conjectures, and tested every congruence with its own program, among others on all 9408 reduced squares of order six.” That was not exact: inside the proof it tested only some of the congruences. The page now says that it tested every congruence of the theorem.
- The page on AI systems said that the sessions that checked the study had no part in the research. That was not exact: the session that checked the mathematics supplied the wording of a few sentences. The page now names them. For the models of these sessions it now refers to the page on the reviews.
- The comparison with the Lean proof of burgerge did not say that this proof, too, reduces the congruences to one parity. Section 11 and the page on earlier work now say so.
- Section 7 now cites Ryser's book where it uses Ryser's formula. Before, only the list of references and a remark in Section 11 named the book.
- Version 2 also reworded the sentence on the 67 transversals in Section 3. Its entry did not name this.
- No theorem, proof or Lean statement changed.

**Version 2, 2026-12-25**

- The plan of the proof in Section 4 said that every other count can be expressed through one parity. This was false for the four types of transversals, as Section 2 already said. The plan now names the counts whose remainders this parity fixes, and says that it does not fix the parity of the four types. Two similar sentences, in Section 11 and on the page about earlier work, are corrected too.
- The section on Lean said that the formal proof covers all even orders. It covers all positive even orders, and the text now says so.
- The summary in the paper used the words near misses without a definition, and one sentence there could be read as a statement about other counts, for which it is false. That sentence now speaks of the diagonals that miss exactly one symbol.
- Section 6 used in both directions a fact that it stated in one direction only. The fact is now stated in full. It follows by counting sets.
- The statement on the AI systems now makes clear that one session wrote the first version only.
- No theorem and no Lean file changed. The argument of the proof is the same.

Earlier versions: [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0059-v2/research/OAMD-2026-0059), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0059-v1/research/OAMD-2026-0059)
