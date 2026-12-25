# What is known and what may be new

**Status.** A verified note. We claim no discovery. The theorems are implied by known results. They follow in about a page from the equality relations in the source and a theorem of J. C. Wells (1973) on functions with Lipschitz gradient. We found no one who had said so, and no earlier statement of Theorems A, B or C for general functions of the class. Earlier versions of this study called them a candidate discovery. Novelty is not established.

## The source

E. de Klerk, F. Glineur and A. B. Taylor, [arXiv:1606.09365v2](https://arxiv.org/abs/1606.09365v2) (2016), published in
[Optimization Letters 11 (2017), 1185–1199](https://doi.org/10.1007/s11590-016-1087-4). We read the preprint and use its numbering. We did not
compare it with the journal version.

| Item | Place in the preprint |
|---|---|
| The class of functions | Definition 1.1 |
| The guarantee for one step | Theorem 1.2 |
| A quadratic function with equality at every step | Example 1.3 |
| The certificate, a sum of squares | inequality (10) |
| Equality in the certificate means that two slack vectors vanish | Section 4.1 |

The paper does not pose the question which functions attain equality. The question for general functions is ours.

## What belongs to others

- The guarantee and the certificate are due to de Klerk, Glineur and Taylor. They take the example from the book of Bertsekas
  (*Nonlinear Programming*, 1999, p. 69). The two slack relations in their paper are equivalent to equations
  (5) in our proof. So the source already contains the first part of our argument. Theorem C follows from (5) with little extra work, and an expert
  may regard it as a corollary.
- For quadratic functions the case of equality is known. H. Li, Z. Peng, C. Pan and D. Zhao, [arXiv:2211.16236v3](https://arxiv.org/abs/2211.16236v3), Remark 5, state it for several
  steps. Y.-K. Huang, H.-D. Qi and T. Yu, [arXiv:2407.04914v2](https://arxiv.org/abs/2407.04914v2), Remark 2.2, note that equality persists.
  T. Yu, [arXiv:2305.09140v4](https://arxiv.org/abs/2305.09140v4), Proposition 3.1, gives starting points with equality at every step.
  The guarantee for quadratic functions, with starting points that attain it, is already in H. Akaike, [Ann. Inst. Statist. Math. 11 (1959)](https://doi.org/10.1007/BF01831719), pp. 11–12.
- Theorem C was in essence known for quadratic functions, also in Hilbert space. L. Pronzato, H. P. Wynn and A. A. Zhigljavsky, [arXiv:0802.4382v1](https://arxiv.org/abs/0802.4382v1), Section 2.4, show that the ratio of
  successive function values above the minimum never decreases. It is at most $q^2$, so one worst-case step makes all later steps worst-case.
- The conditions that decide whether values and gradients at finitely many points come from a function of the class are due to A. B. Taylor, J. M. Hendrickx and
  F. Glineur, [arXiv:1502.05666](https://arxiv.org/abs/1502.05666), Theorem 4. We use them only in a numerical test.
- A. B. Taylor's [thesis (2017)](https://hdl.handle.net/2078.5/67094), Theorem 3.14, describes the lowest and the highest function of the class with given values and gradients at finitely many points of $R^n$, as solutions of small convex optimisation problems. The function is fixed
  exactly where the two agree. J. C. Wells ([J. Differential Geom. 8 (1973), 135–152](https://doi.org/10.4310/jdg/1214431488)) had already given a closed formula for the highest function with Lipschitz gradient that has given values and gradients at finitely many points. Applied also to the negative function, and after the change of variables in Section 10, it gives both functions here. We read the two formulas in E. Le Gruyer and T.-V. Phan, [arXiv:1402.4276v1](https://arxiv.org/abs/1402.4276v1), Theorems 38 and 45. For a sharp step the two functions differ at $z$ by $\frac{L-\mu}2$ times the squared distance from $z$ to the rectangle. This gives Theorem B and one half of Theorem A at once. M. J. Hirn and E. Le Gruyer, [arXiv:1211.5700](https://arxiv.org/abs/1211.5700), Lemma 10, also leads to the rectangle. We found no earlier place where this was said. A reviewing AI session had computed the rectangle numerically from these two functions for three pairs $\mu,L$.
- T. Rotaru, F. Glineur and P. Patrinos, [arXiv:2406.17506v2](https://arxiv.org/abs/2406.17506v2), Proposition 5.9, use cases of equality to derive what every worst-case function must satisfy at the iterates, for step sizes fixed in advance.
  D. Eloi's [master's thesis (2022)](https://thesis.dial.uclouvain.be/entities/masterthesis/607c2689-f89c-4d26-891d-56391d694604), p. 24, observes for fixed step sizes in one dimension that worst-case functions are not unique away from the iterates.
- C. He, W. Gao, B. Jiang, M. Udell and S. Zhang, [arXiv:2512.06231v3](https://arxiv.org/abs/2512.06231v3), study worst cases that persist for the Polyak step size. We found no statement there about exact line search.

## What this study adds

The following statements for general functions, which we did not find in print, although they are short consequences of the results above:

- The function is fixed on a whole rectangle, not only at the points of the path or on the triangle they span.
- This property characterises the worst-case steps.
- Nothing outside the rectangle is fixed.
- For functions that need not be quadratic, one worst-case step makes all later steps worst-case.

The proofs are short and elementary.

## The search and its limits

On 18 December 2026 an AI system searched the web and arXiv for the equality case, extremal functions and zigzag paths of exact line search, with no
conclusive result. On 25 December 2026 we repeated the search with terms for equality, extremal and worst-case functions, persistence and rigidity.
A reviewing AI session then searched the full text of 80 of the 99 works that OpenAlex lists as citing the source, by keyword, and of six more that only Semantic Scholar lists.
The other 19 were screened by title only. The arXiv search service answered only three queries that day. Older papers by Kantorovich, Forsythe and Motzkin, Forsythe, and Henrici were not opened. We did not search Google Scholar or MathSciNet and have not contacted the
authors. Results stated in other terms, or as remarks in papers on performance estimation, may have been missed.
