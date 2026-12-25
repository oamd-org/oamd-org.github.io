# What is known and what may be new

**Status.** Verified note. No discovery is claimed. That the method can fail from rest in one dimension for all condition numbers from 9+4√5 on
follows by a short argument from three-point cycles that were known (Section 8 of the paper), although we found no place that says so. What this study adds is one explicit formula for all these cases and a proof checked in Lean. Novelty is not established. Convergence below 9+4√5, and three-point cycles entered
with a suitable initial momentum, were known and are not claimed as ours.

## The source

M. Hernanz, *The Optimal Rate Constant of Heavy-Ball Momentum on Smooth Strongly Convex Functions*,
[arXiv:2611.12310v2](https://arxiv.org/abs/2611.12310v2) (first version 9 November 2026, second version 30 November 2026).
Section D.4, "Polyak's tuning from rest", says after the proof of Theorem D:

> Whether Polyak's tuning fails from rest in one dimension for every κ ≥ 9+4√5 remains open.

This is a remark in an appendix of a recent preprint, not a well-known conjecture. The related-work section of the same preprint
credits convergence below 9+4√5 to Pasechnyuk-Vilensky and Takáč.

## What was known

| Statement | Where |
|---|---|
| Convergence from rest for every κ < 9+4√5, in every dimension | [Pasechnyuk-Vilensky, Takáč](https://arxiv.org/abs/2610.09912), Theorem 2.2 |
| Failure from rest in three dimensions for every κ ≥ 9+4√5 | the same theorem |
| The value 9+4√5, and a three-point cycle of a function of one variable at that value, not started at rest | [Badithela, Seiler](https://abadithela.github.io/pdf/PS_AB_ACC_2019.pdf) |
| Convergence from all starting values for every κ < 9+4√5 | stated by Badithela and Seiler, where the range below the threshold rests on numerical solutions of a matrix inequality |
| A three-point cycle of a function of one variable for every κ ≥ 9+4√5, not started at rest | follows by a short calculation from [Seiler and Carrasco](https://arxiv.org/abs/2009.02468) (2020), Proposition 1 with period three; also from [Fotopoulos and coauthors](https://arxiv.org/abs/2610.25104), Theorem 4.1, or from Hernanz, Lemma 6 with period three |
| Failure from rest in one dimension at κ = 25, by a run that approaches an attracting three-point cycle; failure is reported for all starts from rest between 3.07 and 3.46 | [Lessard, Recht, Packard](https://arxiv.org/abs/1408.3595), Section 4.6 and Appendix B |
| An interval of starts from rest attracted to a three-point cycle in one dimension at κ = 100 | [Liu and coauthors](https://arxiv.org/abs/2610.10369), Appendix H |
| Failure from rest in one dimension for every κ ≥ 100, by an exact cycle of period five; exact examples at κ = 49 and 64; numerical evidence above about 45.76 | Hernanz, Theorem D and the paragraph after Table 5 |

The literature reviewer checked the section and theorem numbers in this table against the sources.

## What this note adds

- Failure from rest in one dimension for every κ ≥ 9+4√5, including κ = 9+4√5, by one explicit formula. This answers the
  question with yes.
- Combined with the known convergence from rest below 9+4√5, it gives the sharp threshold for functions of one variable started at rest.
- A Lean proof of both halves for functions of one variable. The convergence half is not new as mathematics.

The existence of three-point cycles was known. What we add is an explicit run from rest that approaches one, for each κ in the range.
That some run from rest fails follows from the known cycles (Hernanz, Lemma 6 and the paragraph after its proof) by a short argument with the area and the rotation of the plane map behind the method. Section 8 of the paper gives it. We found
this argument nowhere in print, but a specialist in plane maps could have found it quickly.
Our failing start is delicate: in numerical tests, starts very close to it converge. The earlier examples at κ = 25 and κ = 100 fail for whole
intervals of starts from rest, so they are stronger there.
A specialist would find the individual steps routine.

## The search and its limits

All of this was done on 25 December 2026. We read the parts on starts from rest and on the threshold in arXiv 2611.12310 and
2610.09912, and the analysis and conclusions of Badithela and Seiler. In arXiv 1408.3595, 2610.10369, 2610.25104, 2611.13584 and
2609.08656 we only searched the text for the relevant words and read the passages found. In 2611.13584 the passages about cycles
approached from rest use three dimensions. We saw a blog post of ETH Zürich of July 2026 on the one-dimensional problem only
through an automatic page summary. None of these answers the question. Several web searches for the question found only the
preprint that asks it.

The arXiv search interface refused our query for the newest papers on the heavy-ball method. The separate literature reviewer could use it the
same day, went through the titles it lists for "heavy-ball" back to November 2025, and searched the text of the closest ones. The reviewer also searched
zbMATH Open, Zenodo, GitHub, the preprint server Hexagon and the papers that cite Badithela and Seiler, and found no answer to the question. A
December 2026 preprint of Pasechnyuk-Vilensky and Takáč ([hexagon:2612.02915](https://hexagonmath.org/2612.02915v1)) mentions the threshold, but a text
search found nothing in it on starts from rest. On the same day the
page of the source on alphaXiv had no comments, and searches of isitsolved.com and of the repository kolinhuang0427/open-math-results for its arXiv number found nothing. The list of papers citing the source could not be retrieved. MathSciNet and Google Scholar were not searched. We have not contacted the author of the
question, who may know an answer that is not published.

A further AI session looked once more on the same day for an earlier answer and found none. It found the paper of Seiler and Carrasco, which gives the
cycles and says nothing about starts at rest. It did not open two papers whose titles speak of cycles or counterexamples for second-order systems in discrete time:
Zvyagintseva (2020), [doi:10.1134/s106345412002017x](https://doi.org/10.1134/s106345412002017x), and Heath, Carrasco and de la Sen (2015),
[doi:10.1016/j.automatica.2015.07.005](https://doi.org/10.1016/j.automatica.2015.07.005).
