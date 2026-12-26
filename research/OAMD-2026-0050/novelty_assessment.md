# What is known and what may be new

**Status.** Candidate discovery. We found no earlier answer to the question. Novelty is not established.

## The source

L. Berezansky, E. Braverman and A. Domoshnitsky ask the question in
[arXiv:2601.03454v1](https://arxiv.org/abs/2601.03454v1) (6 January 2026), Section 6, second item of the list of open problems,
page 21. On 25 December 2026 the arXiv listed only version 1. We read the relevant parts of
Sections 1 to 3, and Section 6. The question does not repeat that the coefficients are nonnegative and do not fade out. We state both as assumptions.

## What belongs to others

- **One term.** The constant 3/2 is classical. The source cites T. Yoneyama (1987) for it, and V. V. Malygina (2023) and
  J. I. Stavroulakis and E. Braverman (2021) for measurable coefficients. We read the third in part, in its version arXiv:2012.10726, and the second in the Russian original. We did not open the first.
  Theorem 2 of the second holds for any number of delays, but it measures the sum of all coefficients over one common window, back to the earliest time used.
- **The pointwise condition.** The test with constant 1 for several delays is due to T. Krisztin (1991), Corollary 1.3.
  Example 3.1 there is an unbounded solution for two terms of the same type as ours for n ≥ 4: one term brings the solution close to zero, then the other acts alone and looks back to the old value.
  It already excludes every bound above 1 for n = 2. Remark 3.4 (i) there calls an integral version of such conditions interesting.
- **Terms that act one after another.** K. Chudinov (Electronic Journal of Qualitative Theory of Differential Equations 2016, No. 2, Example 3.5) used two such terms to show that the sum of integrals over each term's own delay
  fails in a test for oscillation. That paper does not treat stability.
- **Other integral tests for several terms.** Theorem 2.3 of the source (So, Yu and Chen, 1996) measures the sum of all coefficients over the longest
  delay, with constant 3/2. Theorem 3.1 of the source (Berezansky and Braverman, 2011) uses a weighted mean of integrals of this sum, with
  constant 1 + 1/e. The mean is defined only where the sum is positive. We read the first in the original (Corollary 2.4), and Lemma 7 and the statement of Theorem 1 of arXiv:0806.3234, the arXiv version of the paper behind the second. Neither measures each term by its own coefficient, as the question does.
- **One test equation for a whole family.** V. Malygina and K. Chudinov (Mathematics 11 (2023), article 4654, [doi:10.3390/math11224654](https://doi.org/10.3390/math11224654)) decide by the equation with the worst behaviour
  whether all equations of a family with several delays are stable. The total coefficient of each term is constant in time there. We read the statements, and the proofs only in part.
- **The number 1/e** is the classical oscillation threshold for one constant delay.
- Bounding the next extremum after a zero is a familiar idea for such equations.

## The candidate contribution

- The answer no for every number n ≥ 2 of terms, with an explicit example for n = 2 and the bound 4/5.
- The best constant for every n, in particular 1/(n−1) for n ≥ 4, and the fact that it tends to 0.
- The proof of the sharp estimate for several terms.

The tools are elementary. The bounds 1/n ≤ C_n ≤ 1/(n−1) for n ≥ 2 take only a few lines, and the examples behind the upper bound follow Krisztin's. The sharp
stability proof and the exact values for n = 2 and n = 3 take more work. The value of the result is that it answers the question as asked, and shows that the integral
condition behaves differently from the pointwise one.

## The search and its limits

On 25 December 2026 an AI system searched the web, arXiv, Zenodo, the arXiv page of the source and its page on alphaXiv, the search service of
isitsolved.com, and issues, pull requests, repositories and code on GitHub, for the arXiv number, the names of the authors and terms of the question.
It found no answer. Two related open-problem submissions on GitHub concern other questions (a stochastic
equation and an integral for constant delays). The comments on alphaXiv were not checked in detail. In the literature review of the same day, OpenAlex counted one work that cites the source.
Semantic Scholar listed one, by L. Berezansky and A. Domoshnitsky (J. Math. Anal. Appl. 569 (2027) 131316), on coupled second-order systems. We could not open its text. A newer paper by two of the authors, arXiv:2610.22696, does not cite the source, and a keyword search
of its text showed nothing on this question. The review also searched Crossref, DataCite and zbMATH Open. General web search was not available to it, and it could not get the lists of works that cite Krisztin or Chudinov. MathSciNet and Google Scholar were not searched. The three articles of Malygina and Chudinov (2013)
on equations with several variable delays have constant coefficients. We read only their key passages. We could not open L. Berezansky and E. Braverman, *On some constants for oscillation and stability of delay equations*
(Proc. Amer. Math. Soc. 139 (2011), 4017–4026). Its abstract announces counterexamples and open problems on the constants 1/e, 1 and 3/2. We have not contacted the authors. Unindexed work and results stated in other terminology may have been missed.
