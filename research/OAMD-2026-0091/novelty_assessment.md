# What is known and what may be new

**Status.** This is a verified note. No discovery is claimed: the exact range follows quickly from a classical theorem, and Lean does not check the whole proof of the exact value. We found no earlier proof or disproof of the conjecture. Apart from one sentence in a survey, which looks like a slip (see below), we found no
earlier statement of the exact value. Novelty is not established.

## The source

T. F. Móri and G. J. Székely, *The Earth Mover's Correlation*, [arXiv:2009.04313v1](https://arxiv.org/abs/2009.04313v1) (9 September 2020); Annales
Universitatis Scientiarum Budapestinensis, Sectio Computatorica 50 (2020), 249–268. Conjecture 1 says that eCor of a bivariate normal pair with
correlation ϱ is √(1 − √(1 − ϱ²)). We compared
Conjecture 1 in the two versions. It is the same.

## What is already known

- The upper bound: eCor is at most √(1 − √(1 − ϱ²)) for normal pairs. This is Theorem 3.5 of the source, with the plan that keeps one coordinate.
- For equal variances the lower bound |1 − √(1 − ϱ)|. The source derives it. By our Theorem 2 it is the exact value for ϱ ≥ 0.
- Conjecture 2 of the source implies Conjecture 1 (Theorem 3.7 there). T. G. Nies, T. Staudt and A. Munk,
  [arXiv:2105.02073](https://arxiv.org/abs/2105.02073), show that Conjecture 2 fails for suitable one-to-one functions and that Conjecture 3 is false.
  They do not mention Conjecture 1. The source itself shows with four points that Conjecture 2 needs conditions (Example 3.6).
- G. Puccetti and L. Rüschendorf, *General construction and classes of explicit L¹-optimal couplings*, Bernoulli 29 (2023), 839–874
  ([doi:10.3150/22-BEJ1481](https://doi.org/10.3150/22-BEJ1481)), construct optimal plans between bivariate normal distributions for the Euclidean
  distance. We did not open the paper ourselves. A literature check by another AI session read the authors' preprint. Theorem 6.4 there covers general normal
  pairs, but only for the Euclidean distance, which the source does not allow for eCor. The Manhattan distance and eCor do not occur. For equal variances the
  optimal plan of Theorem 4.6 from correlation −ϱ to +ϱ moves parallel to the axes, so its cost is the same for the Manhattan distance. This gives only a lower
  bound for eCor that is weaker than ours.
- The conjecture is repeated as open in M. Arató and coauthors, *Rényi 100, Quantitative and qualitative (in)dependence*, Acta Mathematica Hungarica 165
  (2021), 218–273 ([accepted text](https://real.mtak.hu/132431/), Section 5). One sentence there (p. 16) says that Conjecture 2 would give equality in the
  lower bound 1 − √(1 − ϱ). Literally this is the true value for equal variances and ϱ ≥ 0. In the source Conjecture 2 gives equality in the upper bound, and
  the survey conjectures the same on p. 15. So we take the sentence for a slip.
- M. Catalano and H. Lavenant, [arXiv:2510.06034v2](https://arxiv.org/abs/2510.06034v2) (23 September 2026), Section 5.2, write that even for a Gaussian vector
  on the plane "there is no known analytical expression for the index" of the source.
- The tools are standard: Kantorovich duality, cyclical monotonicity of optimal plans, Strassen's theorem for partial orders, Šidák's inequality.

## What may be new

- The exact value below the threshold, and 1 − √(1 − |ϱ|) for equal variances. This is the main result. It has a written proof, and Lean checks only that eCor is at least this value.
- The exact range in which Conjecture 1 is true for the Manhattan distance: ϱ = 0 or |ϱ| ≥ 2σ_Xσ_Y/(σ_X² + σ_Y²). In particular the conjecture is false for equal
  variances and 0 < |ϱ| < 1. Below the threshold it is false for every distance between pairs that the source allows. This part also follows quickly from a classical duality theorem, see below.

The exact range is a routine consequence of a textbook theorem. By Kantorovich–Rubinstein duality the vertical plan is optimal only if a function with Lipschitz constant 1 rises by the full cost along every move. Take means 0, ϱ > 0 and σ_X ≥ σ_Y = 1, and put x = X/σ_X and k = (1 + √(1 − ϱ²))/ϱ. Then the function must be |Y − kx| up to a function of x, and the condition k ≤ σ_X follows at once. Section 9 of the paper gives the argument. The first draft of this study used it. Puccetti and Rüschendorf use the same criterion for normal pairs with the Euclidean distance. We did not find it applied to Conjecture 1 in the literature. We found no general theorem that gives the exact value below the threshold. Its proof has more steps, but the tools are standard.

## The search and its limits

On 25 December 2026 we searched the web, Zenodo, DataCite, GitHub (repositories and issues), alphaXiv and isitsolved.com for the title of the source, its arXiv
number and the name of the measure. We found nothing on Conjecture 1. GitHub code search was not available because of a rate limit. A separate literature review on the same day, by an AI
session with no part in the research, went through the titles of the 11 citing papers that Semantic Scholar lists and opened the near ones. None of them settles
Conjecture 1. OpenAlex counts 16 citing papers, but its list was not available. The book of Székely and Rizzo, *The Energy of Data and Distance Correlation*, was
not read. MathSciNet and Google Scholar were not searched. We have not contacted the authors, who may know the answer by now.
