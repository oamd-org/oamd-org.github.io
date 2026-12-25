# What is known and what may be new

**No discovery is claimed. This is a verified note.** We found no earlier statement of the result. But the whole expansion, including its constant, follows in a few lines from a density published in 1933, as explained below. What the note offers is an answer to one small case of a general request, with explicit bounds, an elementary proof and a machine check. Novelty is not established.

## The source

Ron Peled, *Simple universal bounds for Chebyshev-type quadratures*, Journal of Approximation Theory 162 (2010), 2317–2348
([doi:10.1016/j.jat.2010.08.002](https://doi.org/10.1016/j.jat.2010.08.002)). We read
[arXiv:0903.4625v2](https://arxiv.org/abs/0903.4625v2), dated 1 April 2010, not the journal version. Section 1.2 defines the
probability and says: "We would like to understand how it scales for a fixed n as ε tends to 0." This is a general
request, not a conjecture. Question 4 in the list of open questions (Section 3 there) asks in general for "quantitative theorems for random
Chebyshev-type quadratures". We work out the case of the uniform law on [−1,1], four points and
three moments. All other cases stay open here.

## What belongs to others

- The probability, its normalisation and the question are Peled's. Theorem 1.12 there treats large numbers of points, where
  the scaled moment vector has a density bounded below near the target.
- **The logarithm has a known counterpart.** For four normal observations, the sample skewness is a function of a uniform direction on the sphere, through the
  same product of three coordinates that appears in our proof. A. T. McKay found its density in
  [Biometrika 25 (1933), 204–210](https://doi.org/10.2307/2332278). S. Lawford,
  [arXiv:2609.29976v1](https://arxiv.org/abs/2609.29976v1) (24 September 2026), Corollary 2, restates it, with its range, and notes the
  logarithmic singularity at zero. We read Lawford's preprint. We know McKay's paper only through it.
- The whole expansion, including the constant log(2/√3) + 3/2, can be derived from that density by integrating it over the box. An expert would find this routine.
- The logarithm is an instance of general theory. On the sphere the product of three coordinates has six saddle points at height 0, and a saddle point in two dimensions gives a density a logarithmic singularity. See M. Kastner, O. Schnetz and S. Schreiber, [arXiv:0803.1550v2](https://arxiv.org/abs/0803.1550v2), Proposition 1. H. P. Mulholland developed such a theory for sampling distributions in [Biometrika 57 (1970), 155–174](https://doi.org/10.1093/biomet/57.1.155). We know that paper only through its abstract and through Lawford.

## What the note contains

- The expansion of the box probability for four uniform points, stated as an answer to one case of Peled's request.
- Two-sided bounds with explicit constants for every 0 < ε ≤ 1/100.
- A short proof without special functions, using coordinates in which the volume element is constant.
- A machine-checked proof of the probability statement itself, not only of its ingredients.

## The search and its limits

On 20 December 2026 an AI system searched the web for the source title, random Chebyshev-type cubature, small-ball probabilities of
empirical moments, products of coordinates on the sphere, and skewness of four observations. On 25 December 2026 we
repeated the search with other wordings. OpenAlex listed nine works citing Peled's paper. We or a second AI session searched the text of seven of them for the relevant terms: [arXiv:0903.4647](https://arxiv.org/abs/0903.4647), [arXiv:1507.01505](https://arxiv.org/abs/1507.01505), [arXiv:1705.04864](https://arxiv.org/abs/1705.04864), [arXiv:2610.15421](https://arxiv.org/abs/2610.15421) and three manuscripts on Zenodo. Only the first contains a small-ball estimate. It is a lower bound for a quantity from gravitational allocation, not this expansion. Of the other two we saw only the titles. OpenAlex also listed ten works citing McKay's paper; apart from Lawford's preprint we saw only titles. The second session also searched Zenodo, GitHub, arXiv, Crossref and zbMATH and found no earlier answer. It found recent work on singularities of the skewness density for normal samples with unequal precisions, T. Rudd, [Zenodo 25442448](https://zenodo.org/records/25442448), which does not treat uniform points.
We did not search Google Scholar or MathSciNet and have not contacted the author. Work in other terminology, for example on power sums or
volumes of sublevel sets, may have been missed.
