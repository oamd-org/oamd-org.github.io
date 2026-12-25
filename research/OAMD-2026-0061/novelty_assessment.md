# What is known and what may be new

**Status.** Note. It is a sequel to our own study OAMD-2026-0021 and answers questions of our own. We found no earlier statement of Theorems 1 and 2.
The mechanism behind Theorem 2 is known in the theory of piecewise-linear maps. Novelty is not established.
Theorem 3 is known below 9+4√5, where even convergence is known. Only its end point κ = 9+4√5 can be new, and it may be
implicit in earlier work.

## The source

The two questions are taken from the first version of the section on limits of our own study OAMD-2026-0021, *Polyak's heavy ball fails from rest in one
dimension from 9 + 4√5 on* (25 December 2026):

> So we do not know whether a whole interval of starts from rest can fail for every κ ≥ 9+4√5.

> The run in part (a) stays bounded. In three dimensions, for κ > 9+4√5, the distance to the minimiser can grow exponentially [5]. We do not know whether this can happen in one dimension.

Version 5 of that study no longer contains these sentences. It notes that, for κ > 9+4√5, some function fails from a whole interval of starts at rest, by a short
argument from known cycles, and for the rest it refers to the present study. The questions were not posed by others, as far as we know. OAMD-2026-0021 itself answers a question of M. Hernanz,
[arXiv:2611.12310v2](https://arxiv.org/abs/2611.12310v2), Section D.4: "Whether Polyak's tuning fails from rest in one dimension for every
κ ≥ 9+4√5 remains open."

## What was known

| Statement | Where |
|---|---|
| Failure from one start at rest in one dimension for every κ ≥ 9+4√5 | OAMD-2026-0021 |
| Failure from one start at rest in one dimension for every κ ≥ 100 | [Hernanz](https://arxiv.org/abs/2611.12310v2), Theorem D |
| Failure at κ = 25 by an attracting cycle; failure is reported for all starts at rest between 3.07 and 3.46 | [Lessard, Recht, Packard](https://arxiv.org/abs/1408.3595), Section 4.6 and Appendix B |
| An interval of starts at rest that fails, at κ = 100 | [Liu and coauthors](https://arxiv.org/abs/2610.10369), Appendix H |
| An interval of starts at rest that fails, for every κ > 9+4√5 | follows from known cycles by a short argument (OAMD-2026-0021, Sections 8 and 9) |
| Convergence from rest for every κ < 9+4√5, in every dimension | [Pasechnyuk-Vilensky, Takáč](https://arxiv.org/abs/2610.09912), Theorem 2.2 |
| Exponential growth of a run from rest in three dimensions for every κ > 9+4√5 | the same theorem |
| The value 9+4√5; convergence below it for all starting values, partly by numerical solutions of a matrix inequality | [Badithela, Seiler](https://abadithela.github.io/pdf/PS_AB_ACC_2019.pdf) |
| Cycles in two or more dimensions that survive small changes of the starting pair, the parameters and the gradients; they do not start at rest | [Goujaud, Taylor, Dieuleveut](https://arxiv.org/abs/2307.11291), Section 4 |
| A run from rest that approaches an attracting cycle, for other parameters than Polyak's | [Orvieto](https://arxiv.org/abs/2612.10227), Appendix E |
| Piecewise-linear maps of the plane that are stable on each side of a line and still have unbounded runs (*dangerous border-collision bifurcations*) | Hassouneh, Abed, Nusse, Phys. Rev. Lett. 92 (2004), 070201; Ganguli, Banerjee, [Phys. Rev. E 71 (2005), 057202](https://doi.org/10.1103/PhysRevE.71.057202); known to us only through [lecture slides of Banerjee](https://www.icts.res.in/sites/default/files/dcs2018-2018-06-17-Soumitro-Banerjee-Talk5.pdf), slides 23 to 31 |
| Growth of all runs, except from a few rays of starting pairs, for the piecewise-linear maps of a certain family that have exactly two cycles of directions; after a change of scale, the map of Theorem 2 is one of them | J. C. Lagarias, E. Rains, J. Difference Equ. Appl. 11 (2005), 1089–1108, [arXiv:math/0301294](https://arxiv.org/abs/math/0301294), Theorem 2.4(ii) |
| At κ = 9+4√5 the solution of Badithela and Seiler gives a rate of at most 1 | remark after Theorem 2.2 of Pasechnyuk-Vilensky and Takáč |

## What may be new

- For every κ ≥ 9+4√5 and every distance δ > 0, one function of one variable that fails from every start at rest at distance at least δ from its minimiser (Theorem 1).
- For Theorem 2, only the link to Polyak's parameters, the choice of the slope pq and the constant 73.0040…. Once the slope is chosen, the growth from almost every start follows from a theorem of Lagarias and Rains (see the table). The constant and the proof come from a separate AI session that checked an earlier version, in which the constant was 75.596….

Theorem 3 is not counted here. Boundedness at the end point κ = 9+4√5 is close to the remark in the last line of the table.

We do not claim that 73.0040… is the best possible number, and we do not know whether unbounded runs exist between 9+4√5 and it.
Someone who works on this topic will find the single steps elementary once the functions are known. The slopes in Theorem 2 could also be
found with the known theory of piecewise-linear maps. We have not compared the parameter regions in the two physics papers with our constant.

## The search and its limits

All of this was done on 25 December 2026. We searched the full text of arXiv 2611.12310, 2610.09912, 2610.10369, 2610.25104 and 2502.19916 for
intervals of starts, unbounded or growing runs, and boundedness at the threshold, and read the passages found. We searched GitHub
(repositories, issues, pull requests and code), Zenodo and DataCite, and found nothing on these questions. The
alphaXiv pages of the first four of these preprints had no comments. The site maps of isitsolved.com list no entry on the heavy-ball method.
A separate literature session then searched
arXiv listings, Zenodo, DataCite, GitHub, Crossref, Semantic Scholar and the web, and several collections of AI-generated mathematics. It found the
papers on robust cycles and on border-collision bifurcations named above, and no statement of Theorems 1 and 2. It could not open the
two physics papers. MathSciNet and Google Scholar were not searched. We have not contacted anyone.
