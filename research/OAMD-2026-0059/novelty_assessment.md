# What is known

**Status.** Verified note. We claim no discovery. Both conjectures were already proved in public when we found our proof.

## The earlier proof

The GitHub user burgerge published [Parity of Transversals of Latin Squares — Lean 4 proofs of Best–Wanless Conjectures 2.13 and 4.13](https://github.com/burgerge/latin-square-transversal-parity) on 13 December 2026 (version 1.0.0, commit 5bd3ad12b2).
Its theorems `BW.bestWanless213` and `BW.bestWanless413` state both conjectures for every positive even order. They cover the signed count, the four types, the chain of congruences and display (17). Its description also gives the shared bit that fixes the remainders. It calls itself an AI-assisted formalization.

We completed our proof on 25 December 2026 without knowing of it. Our own searches had missed it. A separate literature check then found it, and we rewrote this text as a note. We read its description, its main statements and several of its proof files. We did not run Lean on it, and we used none of its code.

## The source

D. Best and I. M. Wanless state the conjectures in [Parity of transversals of Latin squares](https://doi.org/10.5802/alco.103), Algebraic Combinatorics 3 (2020), 539–557.
We read this version and the preprint [arXiv:1912.11230v1](https://arxiv.org/abs/1912.11230v1) (24 December 2019). The numbering differs:

| Item | Preprint | Journal |
|---|---|---|
| Signed count is a multiple of 4 for n ≡ 2 mod 4 | Theorem 12 | Theorem 2.10 |
| Number of transversals is a multiple of 4 for n ≡ 2 mod 4 | Theorem 13 | Theorem 2.11 |
| The four types agree modulo 2 for n ≡ 2 mod 4 | Corollary 14 | Corollary 2.12 |
| First conjecture | Conjecture 15 | Conjecture 2.13 |
| Its two parts are equivalent for even n | Lemma 16 | Lemma 2.14 |
| All t_ij have the same parity | Corollary 24 | Corollary 3.8 |
| The sum of t_rc over c is E_n + N_r | Lemma 26 | Lemma 3.10 |
| N_r is even | Corollary 29 | Corollary 3.13 |
| A conjecture on four of the numbers t_ij, not treated here | Conjecture 31 | Conjecture 3.15 |
| E_(n−1) is even (Akbari and Alipour) | Theorem 34 | Theorem 4.3 |
| Second conjecture | Conjecture 44 | Conjecture 4.13 |

## What belongs to others

- The definitions, the four types, both conjectures and the partial results in the table are due to Best and Wanless, except where another name is given.
- Pairing a set of symbols with its complement and comparing determinants modulo 2 goes back to K. Balasubramanian (1990) and was developed by S. Akbari and A. Alipour (2004) and by Best and Wanless.
- The step from signed counts of three conjugate squares to the number of transversals is equation (10) of the source.
- The first conjecture was already proved for n ≡ 2 mod 4 in the source.
- The first proofs of both conjectures in full that we know of are those of burgerge.
- The third conjecture of the source in the table has a public proof in Lean, [open-math-agents, pull request 24556](https://github.com/lefttosolve2/open-math-agents/pull/24556), 28 November 2026. We do not use it.

## What this note adds

- A complete proof in ordinary mathematical language, with a worked example. The earlier repository contains the Lean proof and a short outline of it.
- A second Lean proof, written separately. The two proofs share the general plan: inclusion and exclusion over two kinds of sets, pairing with complements, determinants for the signed count, exchange of the three coordinates, and reduction of the congruences to one parity.
 The middle part is different. The earlier proof sums the remaining terms with linear maps over the field with two elements. In ours this parity is that of the number of diagonals that miss exactly one given symbol, and sums of signs show that it
 does not change when rows, columns and symbols exchange their roles.
- The congruence for E_(n−2) modulo 2 when n ≡ 2 mod 4. The earlier repository does not state it, but it follows at once from the congruences given there.

## The search and its limits

On 25 December 2026 we searched the web, arXiv, Zenodo and GitHub issues and pull requests, and ran some GitHub code searches, for the title, the authors, the arXiv number, the conjecture numbers and related terms. Rate limits
stopped several of the GitHub code searches and the citation service Semantic Scholar. We looked through three later papers on transversals,
[arXiv:2412.12466](https://arxiv.org/abs/2412.12466), [arXiv:2607.17547](https://arxiv.org/abs/2607.17547) and [arXiv:2610.35611](https://arxiv.org/abs/2610.35611), by searching their text for the words parity, conjecture and modulo, and found neither conjecture treated there.
In these searches we found the proof of the third conjecture, but not the repository of burgerge, although it was public. This shows how easily such work is missed. We did not search MathSciNet or Google Scholar, and we have not contacted the authors. Unindexed work, theses and results in other terminology may have been missed.
