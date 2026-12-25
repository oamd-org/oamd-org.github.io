# What is known and what may be new

**Status.** Verified note. No discovery is claimed. The question is our own follow-up to a study in this collection, and the lower bound is a routine step for someone who knows that study.

## What is known

- T. Zhang and Y. Xia, [arXiv:2612.34341v1](https://arxiv.org/abs/2612.34341v1) (21 December 2026), introduce the method for m convex quadratic inequalities and ask for its sharp guarantee. They note that affine
  constraints are included. They do not treat the larger ellipsoid that fits when all constraints are linear.
- OAMD-2026-0045 ([study page](https://oamd-org.github.io/research/OAMD-2026-0045/)) gives the lower bound φ*_m for m quadratic inequalities, its sharpness for m up to 15 and the limit constant κ. For two quadratic inequalities the exact
  constant was found first by Z. Wang ([preprint](https://doi.org/10.5281/zenodo.25561079) of 23 December 2026).
- The inner and outer ellipsoids at the analytic centre of a polytope, with the numbers m/(m−1) and m(m−1), are known. J. Gouveia, P. A. Parrilo and R. R. Thomas ([arXiv:1308.2162](https://arxiv.org/abs/1308.2162), Remark 3.2) state both and credit them to G. Sonnevend (1986). We did not read Sonnevend's paper. S. Boyd and L. Vandenberghe, *Convex Optimization*, Section 8.5.3, have the numbers 1 and m(m−1).
- For quadratic functions on polytopes in dimension n there is an older guarantee of 1/n². M. Fu, Z.-Q. Luo and Y. Ye (1998), p. 30, credit it to S. A. Vavasis (1993) and Y. Ye (1992). We had no access to these two papers. For polytopes with many sides in low dimension this is a better guarantee than the one studied here.

## What this study adds

- Theorem 1: m linear inequalities have at least the guarantee φ*_(m−1). The new step is the line lemma for linear inequalities, or the remark that on one line two linear slacks multiply to one concave quadratic.
- Theorem 2: systems in the plane that give an explicit upper bound for every m ≥ 4. The examples of OAMD-2026-0045 use curved constraints and do not apply to polytopes.
- Theorem 3: the limit of m²α(m), with the same constant as for quadratic inequalities.
- A Lean 4 proof of these three theorems.

## The search and its limits

On 25 December 2026 we searched Crossref (nine queries on analytic centres, polytopes, ellipsoids and approximation of indefinite quadratic programmes), DataCite with and without the restriction to Zenodo (six queries), GitHub issues, pull requests and
repositories, the file lists of three public collections of machine-found results, the index isitsolved.com, and the alphaXiv page of the source. The only related result that turned up is Wang's preprint. We found nothing on the linear case.
OpenAlex refused our requests. Semantic Scholar did not return the list of papers that cite the source. GitHub's code search mostly refused because of its rate limit. We did not use the search pages of arXiv and Zenodo, whose rules exclude scripts, and we did not search
Google Scholar, MathSciNet or zbMATH. We did not contact any of the authors.

A separate literature session on the same day also searched the file lists of nine public collections, hexagonmath.org, evidencepress.org, mathdiscoveries.org, the list of 2026 preprints by one of the authors of the source, and two web searches. It found the source for the inner ellipsoid and nothing on the three theorems.
