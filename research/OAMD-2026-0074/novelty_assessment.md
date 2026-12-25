# What is known and what this study adds

**Status.** Candidate discovery, for one statement: the lower half of Conjecture 5.3 of Boppana and Lewis for trees of odd order. We found no earlier proof. Novelty is not established.

## The source

R. B. Boppana and J. B. Lewis, "The tree search game for two players", Australasian Journal of Combinatorics 82(2) (2022), 119–145, [arXiv:2008.11543v2](https://arxiv.org/abs/2008.11543v2), p. 18:
"Conjecture 5.3. For every tree T on n vertices, P(Sₙ) ≤ P(T) ≤ P(Pₙ)." The authors confirmed it for n ≤ 20.

## Claim by claim

| Claim | Status |
|---|---|
| The values P(Sₙ) and P(Pₙ), and 13/30 < P(T) < 17/30 | Known: Theorems 5.1, 5.2 and 5.4 of the source |
| Upper half, P(T) ≤ P(Pₙ) for every n | Known: B. Stone, note of 23 December 2026 |
| Lower half for even n, P(T) ≥ 1/2 | Known: the same note |
| Recursion (2) over pairs of edges | Known: equation (2) of the same note, written for pairs of vertices. Our proof of it is different |
| **Lower half for odd n (Theorem 1)** | No earlier proof found |
| The bounds (Q) and (R) for even n, and the double stars that attain them | No earlier statement found |

## The closest work

Blake Stone, repository blakestone-x/math, folder
[Boppana-Lewis-Fixed-Target-Fairness-Path-Upper-0315](https://github.com/blakestone-x/math/tree/12ed47c2bddd016ed6da70aef5f63a61cd0706ac/Combinatorial-Games/Boppana-Lewis-Fixed-Target-Fairness-Path-Upper-0315).
The note says: "The odd-order star lower bound and unimodality of the stopping-time distribution remain open here." It names an inequality, its (6), that would be enough for the odd case, and does not prove it. By the note's identity (5), inequality (6) is equivalent to Theorem 1, so Theorem 1 also proves (6). It also says that
an induction with 1/|M| for middles M of odd order and 0 for middles of even order is not enough.

We take another route. The bounds (Q) and (R) strengthen the statement for even order, and all three bounds are proved together. So this study depends on the note in two ways: it uses the same recursion (2), and the full conjecture needs the upper half from
the note.

The repository google-deepmind/formal-papers-2020 states Conjecture 5.3 in Lean as `RandRandExtremaConjecture`. There it is open, with a proof for n ≤ 5.

## How much is new

The result settles the last open case of an explicit conjecture from a journal paper. The tools are elementary: a recursion, an induction with a stronger statement, and counting. The number of guesses in this game is related to the random cutting of trees, which
has a large literature. We found nothing there about the parity of this number. Conjecture 4.9 of the source, about one player who plays well, is a different statement, and we do not treat it.

## The search and its limits

On 25 December 2026 we and a separate literature review searched:

- the journal version and all arXiv versions of the source, and the one citing paper that Semantic Scholar lists ([arXiv:2411.10502](https://arxiv.org/abs/2411.10502), about a variant in which finding the target loses);
- arXiv, with 22 queries about the game and about random cutting of trees;
- GitHub issues, commits and code, for the number and the title of the source; file lists of collections of AI-generated mathematics;
- the full file list of Stone's repository, the last time at 05:47 UTC. It has two folders on the source. The second is about another question. Neither has the odd case;
- Zenodo, DataCite, Crossref, zbMATH, isitsolved.com, the alphaXiv page of the source and evidencepress.org. None of them led to a proof.

OpenAlex and some GitHub code searches refused our queries. MathSciNet and Google Scholar were not searched. Stone's repository changes often and names this case as open, so another proof may appear there at any time.
