# What is known and what is not claimed

**No discovery is claimed. This is a verified note.** The question treated here is the third one in Problem 4.1 of J. P. Hespanha
([doi:10.1515/9781400826155.131](https://doi.org/10.1515/9781400826155.131)): "Is g a convex function? Is it smooth (or even continuous)?" Sen Cao answered
it in a public preprint, version 4 dated 3 December 2026, [doi:10.5281/zenodo.24816076](https://doi.org/10.5281/zenodo.24816076), before this note was written.

## Already known

| Statement | Source |
|---|---|
| The gain can jump from infinity to a finite value | Cao, Theorem 2: three modes in dimension 3, jump at dwell time 1, gain at most √(3/2) there. Our Theorem 2 uses the same mechanism, the same pair of growing coordinates and, for T = 1, the same constant 2 sinh 1 |
| The gain need not be convex | Cao, Theorem 3: two modes in the plane, all controllable and observable, with a computer-assisted proof |
| The gain need not be smooth, even if every mode is observable | Cao, Theorem 4. This is stronger than our Example 5 |
| The gain is locally Lipschitz where the unforced system is uniformly exponentially stable, and continuous everywhere under uniform observability | Cao, Theorem 1 and Corollary 1. Our Proposition 3 restates this |
| The gain is continuous from the right. For uniformly observable systems it is finite exactly if the unforced system is stable | Chitour, Mason and Sigalotti, [arXiv:1509.03818v3](https://arxiv.org/abs/1509.03818v3), Proposition 32 and Theorem 27 |
| A gain can be finite at marginal stability if the marginal motion is not observed | The same article, Example 31 |
| A change of the dwell time can be traded for a scaling of the matrices | F. Wirth, [doi:10.1142/S0219493704001164](https://doi.org/10.1142/S0219493704001164), Lemma 12, for growth rates; Cao, Theorem 1, for gains |

## What this note adds

1. A planar system with two modes whose gain is exactly τ/sinh τ for every dwell time τ > 0, and 1 for τ = 0. A pocket calculator is enough to check its failure of convexity.
2. A planar system with three modes whose gain is infinite below any prescribed T > 0 and exactly 1 from T on. The dimension and the exact values are what is added. A change of the time scale moves Cao's jump to any T as well.
3. The written remark that the failure of convexity survives small changes of all matrices.
4. Lean proofs of items 1 and 2.

The proofs are short, and an expert would find each step routine. We did not find items 1 to 3 in the works listed here. Novelty is not established.

## The search and its limits

We found the examples before we knew Cao's preprint. Our first web searches missed it, and a separate literature search by another AI session found it. We then read it in
full. We saw no error in it, but we did not repeat its computer-assisted bounds. As far as we can see it is not peer reviewed.

Not read, although they are close to the topic:

- Y. Chitour, P. Mason and M. Sigalotti, *Dynamics and Stability of Continuous-Time Switched Linear Systems*, Birkhäuser, 2025. We could not obtain Chapters 6 and 7, which may comment on the question.
- G. Chesi and P. Colaneri, *Homogeneous rational Lyapunov functions for performance analysis of switched systems with arbitrary switching and dwell time constraints*,
  IEEE Transactions on Automatic Control, 2017, [doi:10.1109/TAC.2017.2681802](https://doi.org/10.1109/TAC.2017.2681802).
- M. Margaliot and J. P. Hespanha, Automatica, 2008, [doi:10.1016/j.automatica.2008.01.026](https://doi.org/10.1016/j.automatica.2008.01.026).
- J. C. Geromel and P. Colaneri, IEEE Transactions on Automatic Control, 2010, [doi:10.1109/TAC.2009.2033861](https://doi.org/10.1109/TAC.2009.2033861).
- P. Colaneri, P. Bolzern and J. C. Geromel, Automatica, 2011, [doi:10.1016/j.automatica.2011.02.035](https://doi.org/10.1016/j.automatica.2011.02.035).
- Y. Chitour, P. Mason and M. Sigalotti, IEEE Conference on Decision and Control, 2015, [doi:10.1109/CDC.2015.7402985](https://doi.org/10.1109/CDC.2015.7402985).

Papers that cite the main sources were screened by title only. The OpenAlex index could not be searched.

We have not contacted any of the authors. Unindexed work and results in other terminology may have been missed.
