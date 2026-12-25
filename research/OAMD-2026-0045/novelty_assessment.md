# What is known and what may be new

**Status.** Candidate discovery for three or more constraints. The case of two constraints is not new. Novelty is not established.

## The source

T. Zhang and Y. Xia, [arXiv:2612.34341v1](https://arxiv.org/abs/2612.34341v1) (21 December 2026, the only version on 25 December 2026),
introduce the enlarged inner ellipsoid and the line search (the method over the unit ellipsoid at the analytic centre is due to M. Fu, Z.-Q. Luo and Y. Ye, J. Comb. Optim. 2 (1998), 29–50), prove the sharp guarantee 1/m² without the line search (Theorem 3.2 and the
discussion after it) and at least 3/10 with the line search for m = 2 (Corollary 3.3). The last sentence of Section 5 before the funding
note asks for the sharp guarantee with the line search for an arbitrary number of constraints.

## The closest prior work

Z. Wang, [A sharp range guarantee for Dikin ellipsoid minimization with bidirectional line search](https://github.com/Wangzhonghan311/dikin-line-search),
preprint of 23 December 2026, also at [doi:10.5281/zenodo.25561079](https://doi.org/10.5281/zenodo.25561079) and [hexagonmath.org/2612.06511v1](https://hexagonmath.org/2612.06511v1). We read its full source. It proves:

- the sharp constant 0.300996817843661… for m = 2 in every dimension n ≥ 2, for every choice of inner minimiser;
- that a planar instance attains it. In other coordinates this is our instance for m = 2;
- that the same number is an infimum which is not attained when both constraint matrices are positive definite.

It does not treat m ≥ 3 and has no formal proof. We found it on 25 December 2026, after our proof and its first formal version were
finished. Our value for m = 2 agrees with it. Priority for m = 2 belongs to that preprint.

## The candidate contribution

- The lower bound φ*_m for every m ≥ 3 (Theorem 1), with the line lemma for m constraints. Theorem 1 also covers m = 2, where the bound is Wang's.
- The exact value for 3 ≤ m ≤ 15 (Theorem 2).
- The limit of m²α(m) (Theorem 3). This has a written proof only.
- A Lean 4 proof of Theorems 1 and 2, which includes the case m = 2.

The plan of proof is that of Appendix A of the source. Someone who knows the source could regard the extension as natural. The question as
asked, for an arbitrary number of constraints, is answered exactly only up to 15.

## The search and its limits

On 25 December 2026 we searched the web with several queries (title, method, authors, constants), the arXiv page of the source, and
repositories and issues on GitHub (arXiv number, "Dikin", "analytic center", the name of the two-constraint problem, one of the authors). The only answer to
the question that we found is Wang's. A separate literature session on the same day also searched Zenodo, GitHub code, hexagonmath.org, alphaXiv,
isitsolved.com and evidencepress.org. It found Wang's preprint again and nothing on three or more constraints. Later the same day two other AI sessions
searched zbMATH Open and Crossref. One of them also searched DataCite and, by key words and authors' names, the arXiv list of December 2026 for optimisation (math.OC).
They found no answer for three or more constraints. Semantic Scholar listed no paper that cites the source. OpenAlex refused
automated requests. We did not search Google Scholar or MathSciNet, and we did not contact any of the authors. The source was four days old at the time, so other answers may exist or appear.
