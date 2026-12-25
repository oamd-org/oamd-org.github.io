# What is known and what may be new

**Status.** Candidate discovery. We found no earlier answer to the question. Novelty is not established.

## The source

T. Nguyen states the question in [arXiv:2612.40351v1](https://arxiv.org/abs/2612.40351v1) (24 December 2026), Section 11, item 5, "The best row factor". On 25 December 2026 the arXiv listed only version 1. We read the definitions, the main results, the related work and the list of open problems, and searched the rest of the text for the terms of the question.

## What belongs to others

- The function R and the proof that it bounds permanents: Proposition 1.1 of the source, which describes the bound as implicit in work of N. Anari and A. Rezaei, [arXiv:1811.02933](https://arxiv.org/abs/1811.02933).
- The question, and the fact that R is minimal at vectors with equal nonzero entries: the source.
- The entropy method with a random order: J. Radhakrishnan, [An entropy proof of Bregman's theorem](https://doi.org/10.1006/jcta.1996.2727) (1997). We have not read it. The source names it as an entropy proof (p. 4), and K. Henry (below, p. 2) describes how it reveals the rows in a uniformly random order.
- K. Henry, [doi:10.5281/zenodo.25527970](https://doi.org/10.5281/zenodo.25527970) (22 December 2026), studies the same function Λ. A literature reviewer of this edition read its paper. It determines the largest value of Λ at given entropy (its Theorem 3.1) and derives bounds for permanents from it (its Theorem 5.1). It does not treat row factors at a given vector, nor the question whether R is minimal, and its open problems (its Section 8) are other questions. We found no overlap.

## The candidate contribution

- Theorem 1: an explicit row factor that is smaller than R at (1,t,t) for 0 < t ≤ 1/20. This answers the question with "no".
- Theorem 2: R is minimal at vectors with two nonzero entries. The proof takes a few lines, and experts may know the fact.
- Theorem 3: the answer for every vector. It has a written proof only, which Lean does not check. Its main steps are a formula for what the entropy method loses, and the observation that two rows with a common column cannot both be free of loss unless they have two entries or equal entries.

The tools are standard: expansion along rows, entropy, compactness.

## The search and its limits

On 25 December 2026 we looked through the arXiv listings of the last days in combinatorics, spectral theory, and rings and algebras, and through a list of 150 papers from 13 to 24 December 2026 selected by terms such as permanent, determinant and conjecture. We searched GitHub issues and repositories for the arXiv number and for the terms permanent, row factor, random order, entropy, Bregman and Minc; DataCite, which includes Zenodo, for permanents with random order, entropy, bounds and Minc; Crossref for bounds on permanents by rows; and isitsolved.com for the arXiv number and for row factors. Apart from the record of K. Henry we found nothing on the question.

A code search on GitHub and searches in OpenAlex were refused by the services. We did not use a general web search, Google Scholar, MathSciNet or zbMATH. The source was one day old, so work in progress by others cannot be seen. We have not contacted the author.
