# What is known and what may be new

**Status.** Verified note. No discovery is claimed. The statement for general linear methods was named as an open problem in 2009, and we found no proof of it. But it is a short consequence of a theorem of Aldous and Shepp of 1987 on random waiting times, and also of the theorem on Runge–Kutta methods, which others proved in 2026. Novelty is not established.

## The question

- D. I. Ketcheson, [PhD thesis, University of Washington, 2009](https://faculty.washington.edu/rjl/students/ketcheson/thesis.pdf), Section 6.5, p. 102: proving the bound for Runge–Kutta methods, "and its extension to general linear methods, is the most significant open problem on SSP methods". On p. 165: ongoing work "suggests that this conjecture generalizes to general linear methods". We searched the text of the thesis and read these passages.
- S. Gottlieb, Z. Grant, L. Horesh, L. Lóczi, A. Shinnar and B. Trager, [arXiv:2611.07981v1](https://arxiv.org/abs/2611.07981v1) (5 November 2026), end of Section 2.2: in numerical optimisation tests the bound holds for all known general linear methods. There is no proof for these methods in the paper.
- D. I. Ketcheson, [arXiv:1105.5798](https://arxiv.org/abs/1105.5798), Section 1.1: for many classes of implicit methods the coefficient is "known or conjectured to be no greater than twice the number of stages".

In these passages the texts do not define the order and the stage count of a general linear method. We use the usual definitions and state them in Section 1, because the bound fails under some others (Section 2).

## The closest prior work

- **Runge–Kutta methods, all of them, in three texts of 2026.** S. Shimizu, [doi:10.5281/zenodo.23496399](https://doi.org/10.5281/zenodo.23496399) (20 October), a draft without expert review by its own description. Z. Weng, H. Yu and Q. Zhu, [arXiv:2610.37425v1](https://arxiv.org/abs/2610.37425v1) (27 October), Theorem 5.1. Gottlieb and coauthors, arXiv:2611.07981v1 (5 November), Theorem 2 and Corollary 1, with a Lean proof. All three also treat the case of equality. Weng, Yu and Zhu name two-step Runge–Kutta methods as future work.
- **Diagonally implicit Runge–Kutta methods:** T. A. Kocsis and A. Németh, [arXiv:1409.8583](https://arxiv.org/abs/1409.8583) (2014). The conjectures behind this are due to Ferracina and Spijker (2008) and to Ketcheson, Macdonald and Gottlieb (2009).
- **Implicit linear multistep methods:** the bound 2 for order above one is stated as known in arXiv:1105.5798, Section 2. Section 4 there credits Lenferink, and says that Hundsdorfer and Ruuth (Mathematics of Computation 75) proved it in a more general sense. We did not open these two works.
- **Explicit methods:** the bound s for a broad class of general linear methods, by the same paper, Section 1.1.
- **The method of proof:** Appendix A of arXiv:2611.07981 proves the Runge–Kutta case with sums of squared gaps between ordered stage times as a test vector. Our Steps 1 to 3 use the same idea. We found our argument first and read that appendix afterwards. Priority belongs to that paper.

## The theorem follows from known theorems

**From Aldous and Shepp.** D. Aldous and L. Shepp, [doi:10.1080/15326348708807067](https://doi.org/10.1080/15326348708807067) (Commun. Statist. Stochastic Models 3 (1987), 467–473), proved that the time until absorption in a Markov chain with p states has a variance of at least 1/p times the square of its mean. The three texts of 2026 use this for one step of a Runge–Kutta method. Used for n steps of a general linear method together, with p = ns, it gives the bound as n → ∞. Section 8 has the details. A separate review session supplied the argument.

**From the Runge–Kutta theorem.** Start the general linear method with a fixed number of simple steps, do n steps, and correct the result with a fixed number of simple steps. The whole is one Runge–Kutta method of order two with about sn stages and a step of about nh. The Runge–Kutta theorem and n → ∞ give the bound. The session that searched the literature for this edition supplied this argument. We found neither argument in a source, but an expert would probably find them quickly.

## What this study adds

- The bound r ≤ 2s, with a proof, for every general linear method of order at least two, with any number of external values and any starting procedure (Theorem 1). Every new evaluation of the right-hand side counts as a stage, and there is no finishing procedure.
- A direct proof that uses neither the theorem of Aldous and Shepp nor the Runge–Kutta theorem, and a Lean 4 proof of Theorem 1, stated for the coefficient matrices.
- The consequence for multistep Runge–Kutta methods that reuse old derivatives (Corollary 2). This has a written proof only.

## The search and its limits

On 25 December 2026 two sessions searched arXiv listings, Zenodo, Crossref, zbMATH Open, GitHub issues, pull requests and repositories, isitsolved.com, alphaXiv, local copies of about 30 collections of AI-assisted results, and the web with a few queries. The search terms were the numbers and title words of the papers above, SSP coefficient, strong stability preserving, general linear methods, absolute monotonicity, contractivity and phase-type distributions. We found no proof for general linear methods.

GitHub code search and OpenAlex refused our requests, and DataCite answered only part of them. We did not search Google Scholar or MathSciNet. We did not open Ketcheson's paper in Mathematics of Computation (2009), the book of Gottlieb, Ketcheson and Shu (2011), whose Chapter 9 treats multistep multistage methods, or Lenferink's papers. We contacted none of the authors. The Runge–Kutta theorem was about two months old at the time, so other answers may exist or appear.
