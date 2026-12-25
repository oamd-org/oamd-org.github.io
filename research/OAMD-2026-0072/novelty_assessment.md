# What is known and why this is a note

**Status.** Verified note. We claim no discovery. The theorem extends our earlier study to all exponents, two of its four cases are known or standard, and the tools are standard. Novelty is not established.

## The source

H. Li, Y. Zhao and Y. Li, [arXiv:2611.29266v1](https://arxiv.org/abs/2611.29266v1) (22 November 2026), Section 11, "Open problems for this work", problem (3): "Develop p-circular constants by replacing
the square in (2.1) with a general exponent, and compare them with power-type complex convexity and smoothness."

This is a project, not a question with one answer, and the source does not say what the average should be compared with. The study chooses the denominator (‖x‖² + ‖y‖²)^(q/2) and finds extreme values on the complex
ℓₚ plane: the largest for 2 ≤ p < ∞ and the smallest for 1 ≤ p ≤ 2. **It does not settle problem (3).**

## What is known

| Part of Theorem 1 | Status |
|---|---|
| q = 2 | Our earlier study [OAMD-2026-0034](https://oamd-org.github.io/research/OAMD-2026-0034/), which answered problem (1) of the source |
| p = 2 (Hilbert space) | Elementary |
| q ≤ p ≤ 2, the value k(q) | Known. Theorem 2 of M. Pavlović, [Uniform c-convexity of Lᵖ, 0 < p ≤ 1](http://elib.mi.sanu.ac.rs/files/journals/publ/63/n057p117.pdf) (1988), with the remark after it (p. 118) that extends it to exponents up to 2, the inequality in the proof of Theorem 5 there (p. 123), and the case of one coordinate |
| q ≥ p ≥ 2, the value k(q) | Standard. Two applications of Minkowski's inequality and the case of one coordinate. For q = p also from Theorem 1 of J. Jenkins and T. Tkocz, [arXiv:2207.09122v2](https://arxiv.org/abs/2207.09122v2) |
| q < p with p > 2, and q > p with p < 2, the value H(p, q), each with q ≠ 2 | No earlier statement found. A short consequence of a classical theorem on rearrangements that goes back to Lorentz (1953). A modern form is Theorem 3.1 of G. Puccetti and R. Wang, [Extremal dependence concepts](https://arxiv.org/abs/1512.03232v3) (2015). See Section 8 of the paper |

- H. Li, Y. Zhao and Y. Li, [arXiv:2612.38658v1](https://arxiv.org/abs/2612.38658v1) (23 December 2026), Section 6, already work with averages of a q-th power, 1 ≤ q < ∞, for another constant. Their formula on p. 45 for L₄ contains the bound for p = q = 4 and
  unit vectors. Their Proposition 6.6 (p. 52) gives the smallest value of V_q for q ≥ p ≥ 2, which is not part of Theorem 1.
- Proposition 2(ii) for p ≤ 2 follows from Pavlović's Theorem 5. For p ≥ 2 its bound follows from Theorem 1 of Jenkins and Tkocz, the case of one coordinate and Jensen's inequality.
- The constants for q = 2, the number H(p, 2) and the pair (1, 1), (1, −1) are due to Li, Zhao and Li.
- The modulus in Corollary 3 is due to W. J. Davis, D. J. H. Garling and N. Tomczak-Jaegermann (1984). We know it through Pavlović's paper.
- The four-point argument extends the one in OAMD-2026-0034. Exchange arguments of this kind are standard.

## What this note adds

- The two cases with the value H(p, q) for general q, and one short proof for all four cases, checked in Lean. The extreme pair changes at q = p.
- With a written proof only: the remark printed after Pavlović's Theorem 5, read literally, fails in the plane ℓₚ² for every q with p < q ≤ 2. The earlier study showed this for q = 2.

## The search and its limits

On 25 December 2026 we searched GitHub issues and pull requests for the number of the source and for the name of the constants, and looked at the titles of the 15 newest arXiv papers that mention "von Neumann-Jordan". GitHub code search and OpenAlex refused our
queries, and the answer of Zenodo was not usable. A separate literature review then found the paper arXiv:2612.38658 and the exact place in Pavlović's paper. GitHub code search worked for that review: the number of the source gave 24 hits, 20 of them shown, none on problem (3). Two older works that may contain related inequalities were not read: the paper of Davis, Garling and Tomczak-Jaegermann (1984) and
Pavlović's paper of 1982 on moduli of c-convexity. We have not read the paper of Lorentz (1953) either and know it through Puccetti and Wang.
