# What was known before this note

**Status.** Verified note. No discovery is claimed. The theorem, its proof, the worked example and the limit 1/e are in an anonymous paper published on Zenodo on 25 November 2026
([doi:10.5281/zenodo.24534721](https://doi.org/10.5281/zenodo.24534721), Theorems 3.1 and 4.1, Example 3.3). Our first search covered the web and arXiv and missed it. A separate literature
review found it on 25 December 2026 by searching Zenodo. What this note adds is a Lean check.

## The source of the question

- Y. Grunbaum and E. Yaakobi, [arXiv:2510.25305v1](https://arxiv.org/abs/2510.25305v1) (29 October 2025), define uniform ℓ-regular models and
  state three conjectures. Conjecture 2 says that the model of all ℓ-subsets has the largest expected coverage time.
- D. Barak-Pelleg and D. Berend, [arXiv:2606.28216v1](https://arxiv.org/abs/2606.28216v1) (26 June 2026), disprove Conjecture 2. On page 2 they
  call it an interesting open problem to determine the maximal expected coverage time among fair mechanisms, and whether gaps
  substantially larger than theirs can occur.

On 25 December 2026 the arXiv listed one version of each paper. We read the relevant sections of the first and the statements,
introduction and closing remarks of the second.

## What belongs to others

- **The failure of Conjecture 2 is due to Barak-Pelleg and Berend.** Their counterexample is the set of seven lines of the Fano plane, with n = 7 and
  ℓ = 3. In this project the same counterexample was found again before the literature search turned up their paper. We claim nothing for it.
- They also give exact values for the projective planes of orders 3 and 4 and the affine planes of orders 3 and 4, simulations for larger orders, and an infinite family
  with a closed formula, the star mechanism.
- **The theorem, its proof, the worked example and the limit 1/e** are in the Zenodo paper named above. It is unrefereed and was prepared with help from AI systems. Its record says that it has no formal verification.
- Random sets of coupons were studied in much greater generality by V. Falgas-Ravry, J. Larsson and K. Markström, [arXiv:1601.04455](https://arxiv.org/abs/1601.04455) (2016).
- The class of fair families, the conjecture, and the formula for the mean number of unseen points are in Grunbaum and Yaakobi (the formula is in the proof of Theorem 10).
- The opposite problem, the fastest scheme, is treated by D. Berend and T. Sher, [doi:10.1080/15326349.2026.2671340](https://doi.org/10.1080/15326349.2026.2671340)
  (we read the introduction and the main statements of the preprint [arXiv:2509.17201](https://arxiv.org/abs/2509.17201)), and by N. I. Zderzhikov and
  D. A. Shabanov, [arXiv:2611.38970v1](https://arxiv.org/abs/2611.38970v1). We read the introduction of the latter and searched its text for a result on the slowest fair scheme. We found none.
- The method, two moments of a counting variable together with convexity, is standard, and so is the way in which designs appear in the equality case.

## The search and its limits

On 25 December 2026 an AI system searched the web and the arXiv for combinations of coupon collector, group drawings, coverage time, fair mechanism, uniform regular
hypergraph, Steiner system, block design, slowest and maximal expected time. It found the papers listed above, but not the Zenodo paper and not the paper of Falgas-Ravry, Larsson and Markström. The literature review added these two. It did not search MathSciNet or
Google Scholar, and it did not follow all citations. A result stated in other words, for example about random blocks with a common point, may have been missed. We have not contacted the authors.
