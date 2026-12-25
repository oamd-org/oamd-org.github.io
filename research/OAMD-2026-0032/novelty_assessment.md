# What is known and what may be new

**Status.** Candidate discovery. The result we put forward as ours is Theorem A: for every
universally free numerical semigroup, the Graver basis equals the universal Markov basis. The
inclusion of the Graver basis in the universal Markov basis was an open step of Conjecture 5.4 of
the source, known only for subfamilies such as Betti divisible semigroups. Together with published results and the triple criterion it gives Conjecture 5.4. The other half of Theorem A, $\mathcal U_A=\mathcal C_A$, is for numerical semigroups a short consequence of the source's Theorem 3.17. Theorem B, which answers the source's question on four generators, is also ours. Two
results that the proofs use, the triple criterion and the gluing theorem, were proved earlier by
others in a public GitHub issue, and with the triple criterion Conjecture 3.15 follows quickly from published work. We found
no earlier proof of Theorem A or Theorem B; novelty is not established.

## The source

I. García-Marco, P. A. García-Sánchez, I. Ojeda and C. Tatakis, *Universally free numerical
semigroups*, [arXiv:2303.06474v2](https://arxiv.org/abs/2303.06474v2) (9 November 2026, marked
"published version"), published in
[J. Pure Appl. Algebra 228 (2024), 107551](https://doi.org/10.1016/j.jpaa.2023.107551). We read
the arXiv v2 text. We did not open the journal version. In v2 the statements are Conjecture 3.15
($\mathcal C_A\subseteq\mathcal M_A$ characterises universal freeness), Conjecture 3.18 (initial
ideals), Conjecture 5.4 (four families coincide) and Conjecture 5.5 (gluing), and the question in
Section 3.2, in the paragraph after Example 3.12. The formal Questions 3.27 and 3.28 of v2, on
circuit ideals, are different, and we do not answer them. One later paper (arXiv:2504.06216) cites
the initial-ideal conjecture as Conjecture 3.19, so numbering may differ between versions. All
numbers here refer to v2.

## What belongs to others

| Result in this edition | Status | Where |
|---|---|---|
| Theorem 1: universally free iff the triple condition (T) | known | GitHub issue #45835, the-omega-institute/trureturing, 19 December 2026 |
| Theorem 2: Conjecture 5.5 in normalised form | known | same issue, which also notes that the printed form fails for $\{2,3\}$ |
| Theorem 3: Conjecture 3.15 | a short consequence | Theorem 1 with García-Marco and Tatakis, arXiv:2204.13136, Proposition 4.15, and the source's Theorem 4.2 and Proposition 2.5 |
| Theorem A, first part: $\mathrm{Gr}_A=\mathcal M_A$ for universally free $A$ | no earlier proof found | known before for Betti divisible semigroups (source, Theorem 3.21) |
| Theorem A, second part: $\mathcal U_A=\mathcal C_A$ | a short consequence, not stated in the source | source, Theorem 3.17 and Proposition 2.2 |
| Conjecture 5.4 | follows from Theorem A, Theorem 3 and two cited inclusions | source, Proposition 5.3(b) and (c); part (c) rests on the source's Theorem 3.17, whose proof uses arXiv:2204.13136, Proposition 4.5 |
| Theorem B: conditions (a)–(d) suffice in embedding dimension four | no earlier answer found | |

- The issue gives the triple criterion as lcm inequalities, with a proof of necessity that differs
  from ours and a proof of sufficiency of the same kind. It uses the same partition for the gluing.
  It reports a Lean check whose file our literature check did not find in the public repository.
  We found Theorems 1 and 2 and their proofs before we knew of the issue.
- García-Marco and Tatakis, *On robustness and related properties on toric ideals*,
  [arXiv:2204.13136v1](https://arxiv.org/abs/2204.13136v1),
  [J. Algebraic Combin. 57 (2023), 21–52](https://doi.org/10.1007/s10801-022-01162-x):
  Proposition 4.15 treats three generators, and Proposition 2.1 describes $\mathcal M_A$ as the
  binomials outside $\mathbf mI_A$, which we use for the fibre criterion. The passage to triples
  in our proof of Theorem 3 follows the strategy of their Theorem 4.12.
- The source proves the other directions and the special cases that we use: Propositions 2.2, 2.3,
  2.5, 3.14 and 5.3, Theorems 3.17, 3.21 and 4.2, and Lemma 3.19. Claim 2 in the proof of its
  Theorem 3.21 removes a piece of prescribed degree from a factorization, as our Lemma 4 does.
- For semigroups with a unique Betti degree, the circuits, the critical binomials and the Graver
  basis agree. The source credits this to García-Sánchez, Ojeda and Rosales, *Affine semigroups
  having a unique Betti element*, J. Algebra Appl. 12 (2013), 1250177,
  [arXiv:1203.4138](https://arxiv.org/abs/1203.4138). Our literature check read Theorem 6 there:
  a semigroup has a unique Betti element exactly when its circuits and its Graver basis are both
  given by the pairs of distinct factorizations of that element.
- García-Sánchez and Herrera-Poyatos, *Isolated factorizations and their applications in
  simplicial affine semigroups*, J. Algebra Appl. 19 (2020), 2050082,
  [arXiv:1804.00885](https://arxiv.org/abs/1804.00885), Theorem 7.12: a Betti divisible semigroup
  is a gluing of Betti divisible semigroups along every nontrivial partition of its generators,
  and so it is free for every arrangement. The source shows that the converse fails, and the
  arXiv text now says so too. Our literature check read this theorem.

## What the candidate contribution is

1. For every universally free set $A$ of positive integers, every primitive binomial of $I_A$ lies
   in the universal Markov basis. Lean checks this with $\mathcal M_A$ in its fibre-graph form. The
   proof is an induction along the gluing of Theorem 2. It uses a lemma that removes pieces of
   degree $\operatorname{lcm}A$ from a factorization, and a projection of fibre graphs onto one side
   of the gluing.
2. The same induction gives $\mathcal U_A=\mathcal C_A$ (written proof only), and with it Conjecture 5.4. For numerical
   semigroups this equality also follows in a few lines from the source's Theorem 3.17, so we do not count it as a new result.
3. Theorem B, by a reduction to the cofactors $f_i$ of the source's Lemma 3.19 (written proof only).

An expert who knows Theorems 1 and 2 would probably find these steps routine.

## Searches

- Our own searches before writing: three web searches on the conjectures and the numericalsgps
  wiki page on free semigroups, with no resolution found.
- The literature session's first round, on the conjectures: 13 arXiv API queries, 9 web searches,
  Crossref, OpenAlex (6 citing works), OpenCitations (4 citing works), Zenodo, GitHub code and
  issue search. It read the citing passages of arXiv:2504.06216, 2502.17895, 2406.00790 and
  2402.04413 and found no proof of any of the conjectures there.
- Its second round, on Theorem A: the papers on robust, generalised robust and strongly robust
  toric ideals (arXiv:1304.0603, 1309.7630, 1503.00367, 1610.07476, 2206.03121, 2305.11743,
  2204.13136), the later issues of the repository that holds issue #45835, alphaXiv, the site maps
  of isitsolved.com, and two web searches on the equality itself. None has a proof of Theorem A.
  arXiv answered only 8 of 28 queries in this round.

**Limits of the search.** Semantic Scholar refused requests. Some OpenAlex and GitHub queries were
rate-limited. File contents of repositories were searched by name only. The journal version of
the source and several works that cite it were not opened. A result in a thesis, a talk or a
repository we did not reach could exist.
