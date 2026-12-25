# What is known and what is not claimed

**No discovery is claimed.** Much of the method is known, and one earlier
manuscript that treats the general problem could not be obtained.

## The open question of priority

[Goel's dissertation](https://d-nb.info/1095666932/34) (Konstanz, 2014)
reports on page 74 that Choi, Lam and Reznick described the extreme forms among
nonnegative symmetric quartics in 1980, for four or more variables, and gave a
method to decide whether a given symmetric quartic is nonnegative. Page 81 adds
that the problem reduces to a finite set of quartic forms in two variables and
that some details of this were given in the manuscript, which the dissertation
does not repeat. Pages 77 to 81 reproduce part of the manuscript, including the
test with two values. The manuscript, *Symmetric quartic forms*, is unpublished and we have not seen it.
It may contain our criterion or make it an easy consequence.

## Closest earlier work we could read

**Two values suffice.** [Timofte, 2003](https://linkinghub.elsevier.com/retrieve/pii/S0022247X03003019),
Corollary 2.1(2), and [Riener](https://arxiv.org/abs/1001.4464), Theorem 1.3,
prove this for symmetric polynomials of degree four. Corollary 3.11 of Goel's
dissertation credits it for $n\ge4$ to the 1980 manuscript, as do
[Goel, Kuhlmann and Reznick](https://arxiv.org/abs/1505.08145), Theorem 2.3.

**An algorithm for all symmetric quartics.** [Timofte and Timofte](https://arxiv.org/abs/2011.04358),
Theorem 12 and Section 4.2, make one set of tests for each of the $n-1$ group
sizes. Our inequality could be decided in this way for each fixed $n$.

**The limit of many variables.** [Blekherman and Riener](https://arxiv.org/abs/1205.3102),
Proposition 7.1, characterize nonnegativity for all $n$ at once by a family of
forms in two variables. Step 7 of our derivation is a simple statement of this
type. [Acevedo, Blekherman, Debus and Riener](https://arxiv.org/abs/2408.04616), Theorem 3.5, give an
explicit test set for forms in power sums whose coefficients do not depend on $n$.

**Earlier bounds of this kind.** [Hunter, 1977](https://doi.org/10.1017/S030500410005386X) proved $24h\ge3U^2$ as part of a general bound.
[Baston, 1978](https://doi.org/10.1017/S0305004100054803) added a multiple of $s^4$, a refinement for a sum that is not zero. We
know that result through Remark 40 of [Aguilar, Chávez, Garcia and Volčič](https://arxiv.org/abs/2106.01976).
[Brazitikos and Pandis](https://arxiv.org/abs/2512.12254), Theorem 3.2, give the exact minimum without extra terms for even $n$ in every even degree. Their Proposition 3.1 covers odd $n$ in degree four, with the minimum at group sizes $(n-1)/2$ and $(n+1)/2$.

## What the note offers

- one group size that detects every violation, for every $n\ge3$
- a test whose number of operations does not depend on $n$, with at most one square root
- an explicit counterexample for every pair of weights that is not allowed
- a family of sharp weights, neither of which can be increased while the other is kept, with an explicit
  vector of equality
- a formal proof of these statements, apart from the counterexamples

We found no earlier statement of this criterion. Novelty is not established.

## Limits of the search

An AI system searched for positivity of symmetric quartics, cones of symmetric
forms, inequalities between moments and refinements of Hunter's inequality in
December 2026. Part II of Timofte's work, which has criteria for degrees four
and five, could not be opened. An equivalent criterion in another
normalization could have been missed.
