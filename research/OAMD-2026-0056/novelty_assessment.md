# What is known and what may be new

**Status.** Candidate discovery. We found no earlier source for the exact constants. Novelty is not established.

## What belongs to others

- **The question.** M. Lin, [arXiv:1212.5690v1](https://arxiv.org/abs/1212.5690v1) (J. Math. Anal. Appl. 402 (2013), 127–132), Conjecture 3.4 and
  inequalities (3.9) and (3.10) of Proposition 3.5. The operator inequality before it (Theorem 3.1 there) is due to Bhatia and Davis (2000) and independently to Wang and Ip (1999).
- **The refutation.** The trureturing project showed in October 2026 that Conjecture 3.4 is false, with a Lean proof
  ([issue 16004](https://github.com/the-omega-institute/trureturing/issues/16004)). It uses one 4×4 example with M/m = 325. Its page also describes a family
  in which the norm and M/m both grow without bound, and notes that the example also violates the conjectured bound for ½|Γ+Γ*|. It says that bounds depending on the
  condition number are not excluded, and leaves open the symmetrised version with Zhang's hypotheses. A lean4human repository of December 2026 reuses this proof.
- **Weaker constants for isometries.** Fu and He (2015; according to its review in zbMATH, the paper of Gumus points out a gap in it), Gumus (2015), Fu and Yang (2017) for ‖Γ‖, Moradi and Omidvar (2017) for ‖Γ‖ under an extra assumption on A,
  Zhang (2015) for ½|Γ+Γ*| and for ‖Γ‖, and Liao and Wu (2017) for powers. The strongest bound for ‖Γ‖ in terms of M/m alone that we know from these papers is (M−m)²/(2(M+m)√(Mm)), due to Gumus. It is also the case p = 1 of inequality (2.14) of Zhang.

## The candidate contribution

- The best constant for ‖Γ‖ for every ratio M/m, and the threshold (M+m)/(2√(Mm)) = (1+√5)/2 up to which Lin's constant is right.
- The best constant for the numerical radius and the real part of Γ, with the threshold M+m = 4√(Mm) for (3.9) and (3.10).
- The proof that for partial isometries, at every fixed ratio M/m > 1, the norm has no bound at all.

The proof is short. Its first two steps are standard. The choice of the parameter ρ and the extremal matrices are the new part.

## The search and its limits

On 25 December 2026 we searched GitHub issues, repositories and code (Wielandt, 1212.5690, 1506.00737, the conjecture number), zbMATH, Crossref, Zenodo and the arXiv
listing search, and one general web search engine, there also for the final formula and for its form with covariance matrices. We read Lin's paper, Zhang's paper, the relevant parts of the papers of
Fu and Yang, of Liao and Wu and of Moradi and Omidvar, the trureturing page and the lean4human repository.

- We have not seen the papers of Gumus, of Fu and He, and of Bhatia and Davis. We know them through the papers above.
- The trureturing page also names a paper of Xue and Hu (J. Inequal. Appl. 2016, [doi:10.1186/s13660-016-0976-5](https://doi.org/10.1186/s13660-016-0976-5)). The
  publisher's page was not available when we tried, so we have not read it. The same holds for a paper of Wu and Yi, *Matrix spectral norm Wielandt inequalities with statistical applications*
  (J. Inequal. Appl. 2014, [doi:10.1186/1029-242x-2014-110](https://doi.org/10.1186/1029-242x-2014-110)).
- We have not read Yang and Lu, *Improving some operator inequalities for positive linear maps* (Filomat, [doi:10.2298/FIL1812333Y](https://doi.org/10.2298/FIL1812333Y)). Its abstract announces an improvement of the operator version of Wielandt's inequality.
- We did not search MathSciNet or Google Scholar. A separate review session read the titles in Semantic Scholar's list of papers that cite Lin's paper (53 entries). No title announces a sharp constant or a refutation. Most of these papers were not opened.
- We have not contacted any of the authors. The same constants may be known in another form, for example in statistics or numerical analysis.
