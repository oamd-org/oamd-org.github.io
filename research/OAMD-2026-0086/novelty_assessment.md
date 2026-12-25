# What is known and what may be new

**Status.** Verified note. Conjectures 2.2, 8.1 and 12.1 (Part 1), 3.7 and 11.1 (Part 2) of the source were proved in 2012 by Kulenović and Mehuljić. We give another proof. The first version called three of them a candidate discovery. That was wrong. For the partial ranges in Conjectures 14.1, 16.1 and 19.1 we found no earlier proof, but they follow in about a dozen lines from two known theorems. Novelty is not established.

## The source

A. M. Amleh, E. Camouzis and G. Ladas, *On the dynamics of a rational difference equation*, International Journal of Difference Equations 3 (2008),
[Part 1](http://campus.mst.edu/ijde/contents/v3n1p1.pdf), 1–35, and [Part 2](http://campus.mst.edu/ijde/contents/v3n2p1.pdf), 195–225. We read the sections on the
equations treated here. The equations, their numbers, the partial results and the conjectures are theirs.

| Conjecture | Equation | Settled in the source | Here |
|---|---|---|---|
| Part 1, 12.1 | #11 | α ≤ A | A < α, not new |
| Part 2, 3.7 | #14 | α ≤ A, and A < α ≤ 2A√(A+1) | all parameters, not new |
| Part 2, 11.1 | #22 | α ≤ β, and α > β with α − β < β√(2αβ) | all parameters, not new |
| Part 1, 2.2 | #1 | α ≤ 2 | all parameters, not new |
| Part 1, 8.1 | #7 | β ≥ 2^(−2/3), through the change of variables to #1 (not stated there) | all parameters, not new |
| Part 2, 14.1 | #25 | local stability | α ≤ γ |
| Part 2, 16.1 | #27 | bounds for the solutions | βA ≤ α |
| Part 2, 19.1 | #30 | nothing in the text | β/B ≤ α/A ≤ 1 |

## What belongs to others

- **Conjectures 2.2, 8.1, 12.1, 3.7 and 11.1.** M. R. S. Kulenović and M. Mehuljić, [Global behavior of some rational second order difference equations](http://campus.mst.edu/ijde/contents/v7n2p3.pdf) (2012), Theorems 1.1 to 1.4 and Remarks 2.1 to 2.4, prove all five for all parameters.
  They write x(n+2) as a weighted mean of the three terms before it. For 2.2 and 8.1 they credit an earlier proof to G. Ladas, G. Lugo and F. J. Palladino (Sarajevo Journal of Mathematics 8 (2012), 311–321, not read by us), and for 12.1 they mention a proof by E. Drymonis.
- **Conjecture 8.1 again.** A. Anisimova, [On the second order rational difference equation x(n+1) = β + 1/(x(n)x(n−1))](https://doi.org/10.1007/978-3-662-52927-0_1) (2016).
  Only the abstract of this paper was available to us ([library record](https://fitforthem.unipa.it/rep:6533b836fe1ef96bd12a0760)). It says that the main goal is "to confirm Conjecture 8.1 and to solve Open Problem 8.2" of the source.
  It names no restriction on β and no other conjecture.
- **#24 and #25 in part.** A. Anisimova and I. Bula, [Some problems of second-order rational difference equations with quadratic terms](http://campus.mst.edu/ijde/contents/v9n1p2.pdf) (2014).
  Theorem 2.3 there covers #25 for γ ≤ α and (αB − 1 − γ)² < 4B(1 + γ).
- **Logarithmic distances** (part metric, Thompson metric) are a known tool for recurrences of this kind. Our distance is the part metric of the triples (x(n−1), x(n), x(n−1)x(n)).
- **The passage from such a distance to convergence** is a known general principle. N. Kruse and T. Nesemann, [Global asymptotic stability in some discrete dynamical systems](https://doi.org/10.1006/jmaa.1999.6384) (1999), prove global asymptotic
  stability in metric spaces under natural conditions and apply it with the part metric to a rational recurrence. We know this paper only through its review in zbMATH (0933.37016). What such a theorem does not supply is the inequality that the
  distance never grows. For the equations treated here that inequality is our contribution.

## What this study adds

- One common proof of five known theorems (Conjectures 2.2, 8.1, 12.1, 3.7 and 11.1).
- The order condition on the coefficients, and the distance with the third entry |p(n−1) + p(n)|, which works for any two positive solutions.
- The partial ranges for #25, #27 and #30. We found no earlier statement, but they also follow in about a dozen lines from Theorem 1.5 of Part 1 and the theorem of Janowski and Kulenović that the paper of 2012 quotes as its Theorem 1.6. The text shows how.

The proof is short, and an expert would find each step routine. That raises the chance that somebody has done it before.

## The search and its limits

On 25 December 2026 we looked through the titles of the papers that Semantic Scholar lists as citing Part 1; zbMATH, by author, title and phrases; Crossref; Zenodo; GitHub issues, pull
requests and repositories; and the folder names of several public collections of AI-generated results. We checked the list of equations in the program that belongs to
G. Spahn and D. Zeilberger, [arXiv:2306.11929](https://arxiv.org/abs/2306.11929). None of the equations treated here is in it. On 22 December 2026 a Lean proof for the general recurrence with a fraction of
two linear expressions was posted ([Zenodo 25543073](https://zenodo.org/records/25543073)). By its description it does not concern products of two terms.

**Papers that we could not read:**

- A. Anisimova (2016), cited above, except the abstract;
- Y. Kostrov and Z. Kudlak, [On a second-order rational difference equation with quadratic terms, Part II](https://doi.org/10.1007/978-3-030-60107-2_14) (2020). Of [Part I](http://campus.mst.edu/ijde/contents/v11n2p4.pdf) (2016) we read the opening pages. It treats a different equation;
- L.-X. Hu and H.-M. Xia, [Global asymptotic stability of a second order rational difference equation](https://doi.org/10.1016/j.amc.2014.01.177) (2014);
- E. Camouzis and G. Ladas, [Global convergence in difference equations](https://doi.org/10.1007/978-3-642-11456-4_13) (2011);
- M. DiPippo, E. J. Janowski and M. R. S. Kulenović, [Global asymptotic stability for quadratic fractional difference equation](https://doi.org/10.1186/s13662-015-0525-4) (2015), except the abstract;
- Y.-Z. Chen, [Thompson's metric and global stability of difference equations](https://doi.org/10.1007/s11117-011-0113-0) (2012), which we know through its review in zbMATH.

Two of these matter most. Two authors of the source wrote the chapter by Camouzis and Ladas, and it cites Part 1. The paper by DiPippo and coauthors treats a general fraction of quadratic expressions that contains our recurrence. Its abstract announces
"simple explicit conditions for the global stability and global asymptotic stability of the zero or positive equilibrium". We do not know whether these conditions cover some of our cases.

A separate session then searched again. It added queries in arXiv, DataCite, Zenodo and Crossref, reviews in zbMATH, two web searches, GitHub repositories and issues, and the current folder lists of several collections of AI results. Both searches overlooked the proof of
Conjectures 12.1, 3.7 and 11.1 by Kulenović and Mehuljić, which a last review found through the paper of Anisimova and Bula. The theorems on monotone functions that the source uses (Part 1, Theorems 1.2 and 1.3) do not cover all parameters: for α = 100 and A = 1, for example, their conditions fail for #11.

Not done: OpenAlex, the text search of Semantic Scholar and the list of papers citing Part 2 were not available, and the code search of GitHub did not answer for this study. We did not search Google Scholar or MathSciNet, and we have not contacted the authors.
