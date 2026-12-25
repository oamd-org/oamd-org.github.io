# What is known and what may be new

**Status.** Candidate discovery for path lengths M ≥ 1. The case M = 0 was proved in 2005. For M ≥ 1 we found no earlier answer to the question.
Novelty is not established.

## The source

A. A. Ahmadi, R. M. Jungers, P. A. Parrilo and M. Roozbehani,
[Joint spectral radius and path-complete graph Lyapunov functions](https://arxiv.org/abs/1111.3427v2), arXiv version 2 of
27 February 2014, published in [SIAM J. Control Optim. 52(1) (2014), 687-717](https://doi.org/10.1137/110855272). We read the arXiv
version, not the typeset journal version. All numbers refer to arXiv version 2.

| Item | Place |
|---|---|
| Common quadratic functions (M = 0), factor equal to the square root of n | (1.6), page 3 |
| Sums of squares, a different factor | (1.7), page 3 |
| The inequalities for M = 1 and their dual | (5.1), (5.2), page 17 |
| Factor for M = 1 | Theorem 5.4, page 19 |
| "The problem of improving these bounds or establishing their tightness is open." | page 20 |
| The pair X, Y | Example 5.2, page 20 |
| Factor for every path length, with l = M + 1 | Theorem 6.1, page 25 |

M. Philippe's thesis ([UCLouvain, 2017](https://hdl.handle.net/2078.5/81434)) repeats the question for path-dependent methods in
Remark 2.46, page 51.
A separate search (see below) also found the question in the conference version of the source (HSCC 2011) and in A. A. Ahmadi's thesis
([arXiv:1201.2892](https://arxiv.org/abs/1201.2892)). We did not open these two ourselves.

## What belongs to others

- **The whole case M = 0 of Theorem 2, for every real n, with the same matrices.** L. Gurvits and A. Samorodnitsky,
  [A note on common quadratic Lyapunov functions for linear inclusions: exact results and open problems](https://doi.org/10.1109/CDC.2005.1582513),
  44th IEEE CDC and ECC 2005, 2350-2355 ([proceedings text](https://skoge.folk.ntnu.no/prost/proceedings/cdc-ecc05/pdffiles/papers/2081.pdf)).
  Proposition 1.7 uses all matrices formed from a sign vector and a unit vector, shows that n(n+1)/2 of them are enough, and treats Hadamard matrices.
  Lemma 2.6 has the same construction for complex Hadamard matrices. Theorem 3.1 shows that n real matrices suffice only if a real Hadamard matrix of order n exists.
  Parts C and D of its appendix study extremal sets and are related to Step 3 of our proof of Theorem 3(b).
- The factor and its proof, and the question: the source. The certificates are older. According to the source, the inequalities for every path length appear in J. W. Lee and P. P. Khargonekar,
  IEEE Transactions on Automatic Control 54(3) (2009), 424-437, their dual form in J. W. Lee and G. E. Dullerud, Automatica 42(2) (2006), 205-218, and the case M = 1 also in
  J. Daafouz and J. Bernussou, Systems and Control Letters 43(5) (2001), 355-359. We know these papers only through the source.
- Step 2 of our proof of Theorem 3(b), that only parallelograms have the largest distance √2 from an ellipse, is a theorem of John (1936) and Behrend (1937). We know this from
  F. Grundbacher and T. Kobos, [arXiv:2407.08829](https://arxiv.org/abs/2407.08829), p. 3.
- The certificate that we use to show that the rate is attained: the construction in the proof of Theorem 6.1 of the source.
- The pair X, Y, with its values for M = 0 and M = 1: the source, Example 5.2, which refers to earlier work.
- For the related method that uses a common quadratic function for all products of a fixed length, the pair X, Y attains the factor for every length when n = 2. This is
  in Example 5.2 of the source and in Remark 2.34 of the thesis.
- The extension of the factor to restricted switching: M. Philippe, R. Essick, G. E. Dullerud and R. M. Jungers,
  [arXiv:1503.06984](https://arxiv.org/abs/1503.06984), Corollary 3.6.

## The candidate contribution

- Adding the identity turns every certificate with path length M into a common quadratic certificate (Theorem 1).
- The factor is attained in every dimension for M ≥ 1, by one finite set for all path lengths (Theorem 2).
- For real 2 by 2 matrices and M = 1, three matrices attain the factor, and the ratios for pairs stay below a constant smaller than the factor (Theorem 3).

Theorem 1 is a short observation, and Theorem 2 is the example of 2005 combined with it. An expert may call this easy. Its value is that it answers a
question that was stated in print more than once.

## What is not settled

The bound (1.7) for sums of squares, the exact worst ratio for pairs of 2 by 2 matrices with M = 1, whether pairs of 2 by 2 matrices can attain the
factor for M ≥ 2, and the least number of matrices in higher dimensions.

## The search and its limits

On 25 December 2026 we looked at the titles of the 138 works that Semantic Scholar lists as citing the source, and searched the text of these for key words on
tightness: [1503.06984](https://arxiv.org/abs/1503.06984), [1504.03761](https://arxiv.org/abs/1504.03761), [1608.08311](https://arxiv.org/abs/1608.08311),
[1612.03983](https://arxiv.org/abs/1612.03983), [1710.01814](https://arxiv.org/abs/1710.01814), [1712.00381](https://arxiv.org/abs/1712.00381),
[1803.02070](https://arxiv.org/abs/1803.02070), [1807.03965](https://arxiv.org/abs/1807.03965), [1907.00655](https://arxiv.org/abs/1907.00655),
[2110.13474](https://arxiv.org/abs/2110.13474), [2306.11548](https://arxiv.org/abs/2306.11548), [2307.13543](https://arxiv.org/abs/2307.13543),
[2312.08190](https://arxiv.org/abs/2312.08190), [2503.18189](https://arxiv.org/abs/2503.18189), [2504.17505](https://arxiv.org/abs/2504.17505),
[2505.22468](https://arxiv.org/abs/2505.22468), [2510.21490](https://arxiv.org/abs/2510.21490), [2602.04310](https://arxiv.org/abs/2602.04310),
[2605.19709](https://arxiv.org/abs/2605.19709), [2607.00637](https://arxiv.org/abs/2607.00637), [2607.15055](https://arxiv.org/abs/2607.15055),
[2612.03890](https://arxiv.org/abs/2612.03890) and the thesis. This was a search for key words, not a full reading.

A second search by a separate AI session found the paper of 2005, which the first search had missed. It also covered the titles of the 152 works that cite
arXiv:1503.06984. It found no earlier use of the identity matrix for this purpose and no answer for M ≥ 1.

A third search by another AI session, on the same day, found an open copy of a paper that earlier versions of this page listed as unread: M. Della Rossa, M. Pasquini and D. Angeli,
[Path-complete Lyapunov functions for continuous-time switching systems](https://hal.science/hal-02971179v1), CDC 2020. The session searched its text and read the sections that matter here.
For continuous time, Lemma 2 of that paper shows that complete and co-complete graphs already give a common Lyapunov function. It is a minimum or maximum of the pieces, so it need not be quadratic.
The paper has no accuracy factor.

**Works that could not be read.** No open copy was found, or access was refused:

- T. Ando and M.-H. Shih, [Simultaneous contractibility](https://doi.org/10.1137/S0895479897318812) (1998). Only the abstract was read. The source refers to it for the
  tightness of the factor for M = 0.
- V. D. Blondel, Y. Nesterov and J. Theys, [On the accuracy of the ellipsoid norm approximation of the joint spectral
  radius](https://doi.org/10.1016/j.laa.2004.06.024) (2005), journal text.
- P.-A. Bliman and G. Ferrari-Trecate, [Stability analysis of discrete-time switched systems through Lyapunov functions with nonminimal
  state](https://doi.org/10.1016/S1474-6670(17)36452-2) (2003).
- J.-W. Lee and G. E. Dullerud, [Uniform stabilization of discrete-time switched and Markovian jump linear
  systems](https://doi.org/10.1016/j.automatica.2005.08.019), Automatica 42 (2006).
- The journal paper on path-complete Lyapunov functions in continuous time by M. Della Rossa, M. Pasquini and D. Angeli
  ([Automatica 2022](https://doi.org/10.1016/j.automatica.2021.110099)). In continuous time a mode can be held for an arbitrarily short time,
  which plays the role of the identity. So a relative of Theorem 1 may be there.
- [A complete ordering of path-complete Lyapunov functions with composition-closed templates](https://doi.org/10.1145/3801146.3805680) (2026), of which only the abstract was read.

Nobody searched Google Scholar or MathSciNet for this study, and nobody contacted the authors. Unindexed work, talks and results in other terminology may have been missed.
