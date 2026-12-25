# What is known and what may be new

**Status.** Candidate discovery, for Theorem 1 only. We found no earlier proof. Novelty is not established.

## The source

H. Li, Y. Zhao and Y. Li define the constants and ask the question in
[arXiv:2611.29266v1](https://arxiv.org/abs/2611.29266v1) (22 November 2026). On 25 December 2026 the arXiv listed only
version 1.

| Item | Place in the source |
|---|---|
| Definition of the constants | Section 2, formulas (2.1) to (2.3) |
| Known side of the ℓₚ scale | Theorems 7.6 and 7.7 |
| The number Bₚ and the bounds with it | Formula (7.10), Theorem 7.8, Corollary 9.2 |
| The question | Section 11, problem (1), and Remark 7.9 |

## What belongs to others

- The constants, the question, the number Bₚ, the pair of vectors that attains it and one of the two inequalities are due to Li, Zhao and Li.
- Proposition 2 is not claimed as new. For p ≤ 2 it follows from Theorem 5 of M. Pavlović,
  [Uniform c-convexity of Lᵖ, 0 < p ≤ 1](http://elib.mi.sanu.ac.rs/files/journals/publ/63/n057p117.pdf) (1988). For p > 2 it is a short consequence of the
  complex Hanner inequality of J. Jenkins and T. Tkocz ([arXiv:2207.09122v2](https://arxiv.org/abs/2207.09122v2)) and the sharp Khinchin inequality of
  Baernstein and Culverhouse and of König and Kwapień, which we know through formula (4.2) of [arXiv:2610.16227v1](https://arxiv.org/abs/2610.16227v1).
- Problem (4) of the source, on finitely many rotations, was answered by others: a
  [public note](https://github.com/the-omega-institute/trureturing/issues/38105) and a
  [Lean proof](https://github.com/the-omega-institute/trureturing/pull/38138) on 2 December 2026, then a paper by H. Ma and W. Zhang
  ([doi:10.5281/zenodo.25474476](https://doi.org/10.5281/zenodo.25474476)). We found the same formula later and claim nothing. That paper says that problem (1) remains
  outside its arguments.

## A printed statement that conflicts with Theorem 1

After Theorem 5 in the 1988 paper, on p. 123, Pavlović writes without proof: "Note that if q ≤ 2 then Theorem 5 holds for every (non-trivial) Lᵖ-space." Read literally for q = 2 and
complex ℓₚ² with p < 2, this contradicts the second half of Theorem 1. Section 5 of the paper shows by a direct calculation for p = 1 that the literal reading is wrong: the
smallest average for unit vectors is 1 + 2/π ≈ 1.6366, and not 16/π² ≈ 1.6211. The theorem itself, which is about infinite-dimensional spaces, does not
  conflict. For q ≤ p ≤ 2 the remark is true, so "q ≤ 2" may be a misprint for "q ≤ p". This is our guess.

## The candidate contribution

- The inequality that makes Bₚ exact in complex ℓₚ²: the upper bound for 2 ≤ p < ∞ and the lower bound for 1 ≤ p ≤ 2.

The proof is short and uses standard tools. A specialist could have found it. Its value is that it settles the question as asked.

## The search and its limits

On 25 December 2026 we and a separate literature search looked at the arXiv, the general web, Crossref, zbMATH, Zenodo, alphaXiv, isitsolved.com and public GitHub repositories, under
the names used in the source and under type and cotype constants, moduli of complex convexity, and Clarkson and Hanner inequalities. OpenAlex and Semantic
Scholar did not answer our queries, and some GitHub queries were refused. We did not search MathSciNet or Google Scholar, and we have not contacted the authors.

One relevant paper could not be opened: M. Pavlović, *Moduli of c-convexity of normed spaces* (Matematički Vesnik, 1982, in Russian). It may treat
finite-dimensional ℓₚ. By the definition in the 1988 paper, a modulus of c-convexity is a smallest value over pairs of vectors, so the paper would bear on the half with p ≤ 2 and not on problem (1). The source was one month old, so
parallel work may exist that is not visible yet.
