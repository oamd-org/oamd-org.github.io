# What is known and what may be new

**Status.** Candidate discovery. We found no earlier answer to either question for general metric spaces. Novelty is not
established.

Below, (Q) is the quadruple inequality yq² − yp² − zq² + zp² ≤ 2·qp·yz for four points in a given order.

## The sources

| Item | Place |
|---|---|
| First question: does (Q) for d imply (Q) for dᵃ, ½ < a < 1? | C. Schötz, [arXiv:1812.08037v5](https://arxiv.org/abs/1812.08037v5), Section 3.3, page 17 |
| Theorem 3 there: a bound for the same expression with other exponents and the best constant | same paper, page 16 |
| Second question: the values of four constants | C. Schötz, [arXiv:2307.01361v5](https://arxiv.org/abs/2307.01361v5), Section 5.4, page 20 |
| Intervals for the four constants | same paper, Proposition 28 |

Both questions appear in all five arXiv versions of their papers. The first paper is published in Electronic Journal of
Statistics 13 (2019). We could not open the journal's PDF, so we quote the arXiv version. The journal version of the second
paper (Mathematical Inequalities & Applications 27 (2024)) omits the second question.

## What is already known

- For a ≤ ½ the answer to the first question is yes. This is in the second paper, Section 1.3.3.
- **For CAT(0) spaces the answer to the first question already follows** from C. Schötz,
  [arXiv:2609.02284v1](https://arxiv.org/abs/2609.02284v1) (2 September 2026), Corollary 5.1, formula (44). Theorem 3.1
  there covers every quadruple, in any metric space, that satisfies (Q) and also a form of Ptolemy's inequality. For all of these the
  answer follows as well, and the constants of the whole class are 2 and 1. New here is only the case where that inequality fails. The CAT(0) case also follows from classical theorems of Gromov and Schoenberg (Section 7 of the paper).
- **For a ≤ a₀ = ln 2 / (2 ln(3/2)) ≈ 0.8548 the answer is a short consequence of the same Theorem 3.1 in every metric space**, also where that inequality fails. The same holds for K = 2 and J = 1 for powers with exponent from 1 to 2a₀ ≈ 1.7095. For larger exponents that argument fails.
  That paper does not say so. Section 7 of our paper gives the argument.
- For subsets of a Hilbert space the answer is classical and follows from Schoenberg's embedding theorem.
- The bound J ≤ 1 for powers is an inequality of the type that Enflo called roundness. Roundness does not pass to smaller exponents
  in every metric space (I. Doust, A. Weston, [arXiv:2612.22029v1](https://arxiv.org/abs/2612.22029v1), Example 4.5).
- The lower bounds for powers and the upper bounds for the class are in Proposition 28 of the second paper.
- Google DeepMind's public repository `formal-papers-2023` contains a Lean version of the second paper. For these four constants
  it proves the known intervals.

## The candidate contribution

- (Q) passes from d to dᵃ for every metric space, with no curvature assumption and no use of Ptolemy's inequality. The new part is a₀ < a < 1.
- The exact values: 2 and 1 for all powers with exponent from 1 to 2, and 4 and 2 for the whole class
  without the zero function. As in the source, (Q) is required in one given order of the points. If it is required in every order, the
  last value may be smaller than 2. The other three do not change.

The values 4 and 2 rest on a short example, four points and the Huber function. The bound for powers needs a longer argument, but
only elementary tools.

## The search and its limits

On 25 December 2026 we searched the web, Zenodo, GitHub (issues and code, by the arXiv numbers and by the name of the inequality)
and the papers that Semantic Scholar lists as citing the second paper. We found no answer for general metric spaces. Some GitHub
code searches failed because of a rate limit. A separate literature review on the same day
added zbMATH Open, OpenCitations, alphaXiv, isitsolved.com, evidencepress.org and the author's later papers. It found no answer either.
Its list of papers that cite the first paper was incomplete. A later session read the titles of all 57 entries that Semantic
Scholar lists as citing it and searched some of these papers in full text. It found no answer. A few papers are listed twice there, and others
may be missing, because OpenAlex counts 69 citing works. The separate review could not open the journal version of the first paper or the author's
thesis of 2021. MathSciNet and Google Scholar were not searched. We have not contacted the author, who may know the answers by now.
