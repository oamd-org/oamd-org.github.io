# What is known and what may be new

**Status.** Candidate discovery. We found no earlier answer to the question for k ≥ 5. For k = 3 the source itself contains an example that settles it. Novelty is not established, and the search had gaps (see below).

## The source

J. O'Neill, [A short note on supersaturation for oddtown and eventown](https://doi.org/10.1016/j.dam.2023.03.003), Discrete Applied Mathematics 334 (2023) 63–67,
[arXiv:2109.09925v2](https://arxiv.org/abs/2109.09925v2). Among the concluding remarks, Problem 3 (p. 7 of version 2 on arXiv) says:

> Let k ≥ 3 be odd. If F ⊂ C([n], k) is such that |F| ≥ n+1, then is op(F) ≥ 4 for k = 3 and op(F) ≥ 5 otherwise?

Here C([n], k) stands for the family of all k-element subsets of [n], and op(F) is the number of pairs in F with an odd number of common points. Version 1 on arXiv asks the same as Problem 1.

## What belongs to others

- **The bound op(F) ≥ 3** for more than n sets of odd size, and **the family with five odd pairs** for every odd k ≥ 5, are due to O'Neill.
- **The six triples in [5] with three odd pairs** are due to O'Neill too. They are the family X on p. 2 of version 2 on arXiv, and version 1 has them as well. The paper gives them as an example for the bound 3.
  They answer Problem 3 for k = 3, but the paper does not say so.
- **At least s + 2 odd pairs for n + s sets of odd size**, 1 ≤ s ≤ n − 4, and families that reach this bound: X. Wei, Y. Zhao, X. Zhang, G. Ge, [On supersaturation for oddtown and eventown](https://doi.org/10.1137/23M1586781),
  SIAM Journal on Discrete Mathematics 39(4) (2025) 2311–2327, [arXiv:2302.05586v2](https://arxiv.org/abs/2302.05586v2). The six triples are the case s = 1, n = 5 of Construction III.1 there. The paper does not mention
  the question about equal sizes.
- **The oddtown theorem** is due to Berlekamp and to Graver.
- **Sums of powers of i over a space of binary vectors** are a standard tool in coding theory and for quadratic forms with values modulo 4.
- **The classification of these forms** is due to E. H. Brown (Annals of Mathematics 95 (1972) 368–383, not read; we know it through R. Kirby and P. Melvin, [arXiv:math/0410358](https://arxiv.org/abs/math/0410358), Section 3). Steps 1 to 3 of
  the proof of Theorem A are a special case.

## What this study adds

- Theorem A: five odd pairs are forced if all sizes are 1 modulo 4.
- Theorem B for k = 7, 11, 15, ...: n + 1 sets of size k with only three odd pairs, for infinitely many n. For k = 3 only the step to infinitely many n is added, and it is easy.
- Theorem C: for k ≡ 3 (mod 4) three odd pairs are possible only if there are n + 1 sets and n ≡ 1 (mod 4).

The question is a remark at the end of a short note. For an expert in quadratic forms with values modulo 4, Theorem A is a short consequence of Brown's classification, about ten lines. So is the condition n ≡ 1 (mod 4) in Theorem C, once one knows that there are n + 1 sets and that the three odd pairs are disjoint. We found no place that states them. The families of Theorem B do not follow from it.

## The search and its limits

On 25 December 2026 an AI system looked at these places:

- **The source** in versions 1 and 2 on arXiv.
- **Eight papers that cite it**, from the list of Semantic Scholar: arXiv 2302.05586, 2312.13588, 2404.08280, 2606.03613, 2606.11139, 2607.20812, 2608.06248 and 2608.16321. We searched their text for the author's name,
  for "supersaturation" and for "uniform oddtown". None treats the question about equal sizes.
- **arXiv**: the abstracts that contain "oddtown" (12 papers).
- **GitHub issues and pull requests**: both arXiv numbers, "oddtown", "eventown supersaturation" and "oddtown supersaturation". For "oddtown" we read the first 29 of 63 titles. **GitHub code**: both arXiv numbers. Nothing on this question.
- **Public collections of AI-generated results on GitHub**: we looked through file and folder names of nine collections for words of the topic. The lists of two large ones were cut off.
- **Zenodo**: "oddtown" and "supersaturation". Nothing on this question.
- [alphaXiv](https://www.alphaxiv.org/abs/2109.09925): the text of the page showed no answer.

**Gaps.** A general web search was not available. The search of code files on GitHub for words of the topic was refused because of a rate limit. We did not search Google Scholar, MathSciNet or OpenAlex. We did not see the
journal version of the source. We have not contacted the authors.
