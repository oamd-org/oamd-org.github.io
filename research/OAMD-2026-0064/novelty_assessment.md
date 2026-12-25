# What is known and what may be new

**Status.** A verified note with a short proof. We claim no discovery. We found no earlier statement of the exact factor for reversible chains at a
fixed number of terms. The first step of the proof is standard, and an expert would find the case of two terms routine. Novelty is not established.

## Closest earlier work

- N. Bou-Rabee and V. H. de la Peña, *Decoupling for Markov chains*, [arXiv:2512.19351v1](https://arxiv.org/abs/2512.19351v1) (2025).
  Theorem 3.1 gives the factor 2 for every Markov chain and every number of terms. Remark 3.2 shows that 2 cannot be improved in general, by the ratio of long-run
  variances of the autoregressive process with coefficient 1/2. With normal noise that process is reversible, so 2 was already known to be best for reversible
  chains when all numbers of terms are taken together. Section 5 gives the covariances of this process and of its copies for every coefficient a. Their sums over n
  terms are our V_n(a) and D_n(a), and the paper computes the limit 2(a−1/2)²+1/2 of D_n(a)/V_n(a). It does not treat a fixed number of terms with a factor below 2.
  Proposition 6.1 uses the spectral representation of a reversible chain for a different purpose.
- V. H. de la Peña, H. Yao, D. Alemayehu and V. K. de la Peña, *Sharp decoupling inequalities for the variances and second moments of sums of
  dependent random variables*, Electronic Communications in Probability 31 (2026), 1–11, [doi:10.1214/26-ECP798](https://doi.org/10.1214/26-ECP798),
  preprint [arXiv:2512.19063v2](https://arxiv.org/abs/2512.19063v2). Theorem 3.3 is the factor 2 for arbitrary square-integrable sequences. It does not mention reversible chains.
- OAMD-2026-0011, *The sharp variance factor for tangent copies of a stationary process*. AI-generated and not peer reviewed. It gives the best factor
  1+√(1−1/n) for stationary processes with a fully known past and leaves reversible chains open.

We read the relevant sections of the first preprint and searched the text of the second on 25 December 2026. We did not compare the journal version of the second with the preprint.

## What belongs to others

- The comparison of a sum with its tangent copies, and the factor 2.
- The fact that 2 is best for reversible chains when the number of terms is not fixed.
- The representation of the covariances of a reversible chain by one measure on [−1, 1]. This is textbook material.
- The covariances of the process and of its copies for a single eigenvalue, and the limit of the ratio for long sums (Section 5 of the first preprint).

## The candidate contribution

- The exact factor for each fixed number of terms, for example 4/3 for two terms, and a chain with two states that reaches it.
- The proof that the maximum is taken at one eigenvalue only, for every number n ≥ 2 of terms.
- The complete description of equality.
- The monotonicity of the factors and the expansion 2 − 4/(3n) + O(1/n²).

The project's own unpublished notes of 21 December 2026 already contained the factor, the uniqueness and the expansion. This edition adds the description of equality for an even number
of terms, which those notes left incomplete, the identity for two terms, and the Lean proof.

## The search and its limits

On 21 December 2026 an AI system searched for stationary and reversible tangent decoupling, sharp constants, finite sample lengths and spectral comparisons, and found no earlier statement.
On 25 December 2026 we queried the arXiv interface (tangent decoupling with Markov chains and variances, tangent sequences, decoupled reversible chains, conditional expectations with
reversible chains), Crossref, Zenodo, and the pages of both preprints on alphaXiv and isitsolved.com. We saw nothing that contains the result. Several services were not available to us at that time: OpenAlex, Semantic Scholar and
the code search of GitHub refused our queries because of rate limits. A separate literature review on the same day ran three web searches, searched DataCite (which lists arXiv and Zenodo), zbMATH,
OpenCitations and GitHub issues, and looked at the file lists of eight public collections of AI-generated mathematics. It found no earlier statement either. We did not look at books on Markov chain Monte Carlo methods, where a related
statement could appear in another language, and we have not contacted the authors.
