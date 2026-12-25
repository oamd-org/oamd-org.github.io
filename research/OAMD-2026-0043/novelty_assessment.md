# What is known and what is not claimed

**Status.** Verified note. No discovery is claimed. The question is our own and we did not find it posed
in a paper. We found no earlier statement of the results. Novelty is not established.

## Closest earlier work

- **Our note on the plane**, [OAMD-2026-0009](https://oamd-org.github.io/research/OAMD-2026-0009/). It gives the
  exact optimum for d = 2 and the strict inequality for d = 2 and b = 1. Theorem 3 here uses its frequency
  estimate. The new part of Theorem 3 is short.
- **P. K. Singh**, [Frames as Codes for Structured Erasures](https://www.math.uh.edu/analysis/Theses/2012-Pankaj-Singh.pdf)
  (2012). Chapter 2 has the same receiver and the same cyclic bursts. It mentions the operator norm as the measure
  for the worst input (PDF page 26) and then studies the mean-square error. We found no lower bound for the worst
  burst error in that chapter. For k = 2 the frame that attains Theorem 4 already appears there. Theorems 2.3.3 and
  2.3.7 (PDF pages 40, 46 and 47) show that it has the smallest mean-square error among cyclic frames when n is odd
  and L = (n−1)/2.
- **D. Kalra**, [Complex equiangular cyclic frames and erasures](https://arxiv.org/abs/math/0602342) (2006).
  Section 6 defines burst errors with the operator norm, for consecutive positions that do not run past the end of the
  list. Proposition 6.2 says that for equiangular cyclic frames the
  norm does not depend on where the burst starts. There is no optimization over frames in that section.
- **B. G. Bodmann and V. I. Paulsen**, [Frames, graphs and erasures](https://arxiv.org/abs/math/0406134) (2005), and
  **R. B. Holmes and V. I. Paulsen**, [Optimal frames for erasures](https://doi.org/10.1016/j.laa.2003.07.012) (2004).
  They treat the worst error for lost readings in arbitrary positions. We know the second paper only through others.
- **M. Vaezi and F. Labeau**, [arXiv:1205.5004](https://arxiv.org/abs/1205.5004) (2012), and **E. Hendren**,
  [Zenodo 25545200](https://doi.org/10.5281/zenodo.25545200)
  (2026), have related results on neighbouring readings of harmonic
  frames, with other objectives.

## What this note adds

- Theorem 1: with equal strengths the worst error over all cyclic bursts exceeds 1/k for all 1 ≤ b < min(k, d). The proof
  is short.
- Theorem 2: an explicit but extremely small gap.
- Theorem 3: the optimum in the plane is a lower bound in every dimension d ≥ 2.
- Theorem 4: the exact leading order of the smallest possible excess for b = 1, with d ≥ 2 and k ≥ 2 fixed and L → ∞. We
  regard this as the main content. It is a written proof only.
- Theorem 5: for b = 2, d = 3, fixed k ≥ 3 and even L → ∞ the excess can be of order n⁻⁵ or less. It is a written proof only.

Harmonic frames, sine-quotient matrices, the Cauchy–Schwarz inequality for positive forms and Ky Fan's inequality are
standard tools.

## Why it is a note

Nobody has asked this question in print, as far as we know. Theorem 1 is easy once stated. The two harder theorems
are not machine-checked.

## Limits of the search

An AI system searched the web in December 2026 for burst, consecutive and contiguous erasures, worst-case errors of
equal-norm Parseval frames, orderings of tight frames and sums of consecutive rank-one matrices. It looked at the titles
of 26 works that Semantic Scholar lists as citing Bodmann and Singh. A second AI session searched GitHub, Zenodo,
DataCite, arXiv and zbMATH for burst and consecutive erasures of frames and found no earlier statement of the results.
In sigma-delta quantization the sum of the distances between neighbouring frame vectors is called frame variation.
Benedetto, Powell and Yılmaz (IEEE Trans. Inform. Theory, 2006) bound it from above for harmonic frames. We found no
lower bound of the kind used in Step 4 of Section 8, but we did not search this literature fully. We did not have the
full texts of
[Bodmann 2007](https://doi.org/10.1117/12.730796) and
[Bodmann and Singh 2011](https://doi.org/10.1109/TIT.2011.2146150). We know them only from summaries of their abstracts, which speak of the mean-square
error. Either could contain related bounds. We did not search Google Scholar or MathSciNet, and we have not contacted the authors.
