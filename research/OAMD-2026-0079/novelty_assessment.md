# What is known and what may be new

**Status.** Candidate discovery. We found no earlier proof of the exact worst case. Novelty is not established.

## The source

PEPit is a Python library that computes worst cases of optimisation methods numerically (B. Goujaud, C. Moucer, F. Glineur, J. M. Hendrickx, A. B. Taylor, A. Dieuleveut, [Mathematical Programming Computation 16 (2024), 337–367](https://doi.org/10.1007/s12532-024-00259-7)).
Its example [online_follow_leader.py](https://github.com/PerformanceEstimation/PEPit/blob/master/PEPit/examples/online_learning/online_follow_leader.py), last changed on 9 March 2026 and read on 25 December 2026, treats follow the leader for convex M-Lipschitz losses on a bounded closed convex set
of diameter at most D. It says that the rule "is known to have a linear regret" and that "we do not compare to any guarantee here". It prints one number, 0.933013 for M = 1, D = 1/2 and two rounds.

This is a numerical value without a formula. It is not a question. No paper that we know asks for the formula in words. The question is ours.

## What was known

| Statement | Where |
|---|---|
| The regret of follow the leader can grow linearly | Classical. For example F. Orabona, [arXiv:1912.13213](https://arxiv.org/abs/1912.13213), Example 2.10, on an interval. With M = 1 and D = 2 the regret there is about nMD/2 |
| The regret is at most nMD | Immediate from the assumptions |
| Conditions under which the regret is small, and a mention of the linear worst case | R. Huang, T. Lattimore, A. György, C. Szepesvári, [arXiv:1702.03040](https://arxiv.org/abs/1702.03040) |
| Numerical worst cases of online Frank–Wolfe methods with the same technique | J. Weibel, P. Gaillard, W. M. Koolen, A. Taylor, [arXiv:2506.05855](https://arxiv.org/abs/2506.05855) |
| The worst case for two rounds as a number | the PEPit example above |

## The candidate contribution

- The exact worst case for every number of rounds, over all convex sets of diameter at most D in any dimension: MD times the sum of √((k+1)/(2k)) for k = 1, …, n.
- The games that reach it, on a regular simplex, also in a version without ties.
- The case of equality: the points of the game must be the corners of a regular simplex.

The proof is short and uses only averages, convexity and a standard identity for sums of squares. An expert may regard it as an exercise.

## Search and its limits

On 25 December 2026 we searched the arXiv search page (follow the leader together with regret, worst case, exact, performance estimation), Crossref, Zenodo, GitHub issues, and local copies of several public collections of AI-generated
mathematics. Nothing relevant was found. We looked into the texts of the papers in the table.

A separate AI session then searched the arXiv and Zenodo records in DataCite, Crossref, zbMATH Open, parts of Semantic Scholar, GitHub issues and isitsolved.com, and made two web searches. It read the passages on follow the leader in Orabona's book and in E. Hazan's book ([arXiv:1909.05207](https://arxiv.org/abs/1909.05207), version 4, Chapter 5), which have the example on an interval and no exact worst case. It found no earlier proof of the exact value. OpenAlex searches, GitHub code search and the list of papers that cite PEPit could not be used because of rate limits. A later AI session read the titles of the 79 entries that Semantic Scholar lists as citing the PEPit paper. No title names follow the leader. Most of these papers were not opened. The books of Cesa-Bianchi and Lugosi and of Shalev-Shwartz were not opened.
