# What is known and what might be new

**The source.** [Eriksson's preprint](https://airr.science/papers/ARR-2026-378GWFZM8589MAZB/versions/v1/), version 1 of 9 December 2026, contains the question, the
block form of the second derivative, the signs of the slopes and the formula for them, the determinant factor Δ, and the values at symmetric points. The
[paragraph after Conjecture 7.1](https://github.com/lluiseriksson/hunter-conjecture-continuous-measure-odd-n/blob/2cdaf360f9bf49fb0d8c8890ac3c4f3dbc09e5d3/paper/paper.tex#L573-L579) reports two
patterns seen in numerical tests: (i) a test vector v_D gives a negative value at every tested point, and (ii) the scaled sum of reciprocal slopes is at
least −(k−2)/(k−1). Both are remarks and not numbered conjectures. The source does not define the vector e_0 that occurs in v_D. We read it as the middle coordinate vector and say why.

**An earlier announcement.** Zixuan He's preprint *Finite-dimensional minima of signed exponential moments*, dated 13 December 2026, announces Δ > 1/2 in every even degree,
hence Conjecture 7.1, and the minimum on the sphere for every odd number of variables. Zenodo has removed the record. We read the
[abstract kept by DataCite](https://api.datacite.org/dois/10.5281/zenodo.25147961) and could not obtain the proof. The [platform of the source](https://airr.science/citations/#zenodo-25147962) records that it compared He's PDF with Conjecture 7.1 on 15 December 2026,
but it keeps no copy. We claim nothing new about the sign of Δ, the saddle property or
the minimum. The abstract writes 1 plus the scaled slope sum as a nonnegative quotient, which gives the bound −1. It does not mention the constant −(k−2)/(k−1),
a case of equality, or pattern (i). The full text may contain more.

**Our own earlier study.** [OAMD-2026-0005](https://github.com/oamd-org/research/tree/OAMD-2026-0005-v1/research/OAMD-2026-0005) proved pattern (ii) in degree six when the middle value occurs once,
with a written remark that the argument also works when it occurs more often.

**Candidate contribution.**

- The bound −(k−2)/(k−1) in every degree 2k ≥ 8, for a middle value that occurs at most 2k−2 times, and the fact that only symmetric points with middle value 0 attain it.
- In degree six, a shorter proof for every middle multiplicity, now checked in Lean.
- The bound Δ ≥ k/(2(k−1)), with equality only at (−1,0,1)/√2 up to order.
- A critical point with n = 9 and 2k = 6 at which the test vector of pattern (i) fails, also after projection to the tangent space.

That symmetric points attain the constant is Eriksson's Theorem 1.4(4).

**Methods with earlier sources.** That a critical point has at most three different values, and the two identities at critical points from which our proof starts, are in
[Brazitikos and Pandis](https://arxiv.org/abs/2512.12254), Proposition 3.3 with equations (3.4) and (3.5). The first identity already occurs in Hunter's proof of 1977, as presented in
[arXiv:2403.10314](https://arxiv.org/abs/2403.10314), Section 4.1. [Brazitikos, Tang and Tkocz](https://arxiv.org/abs/2602.03058), Lemma 7 and equation (8), extend it to real exponents. Euler's and Newton's identities and Lagrange interpolation are classical. For even n
the minimum was found by [Brazitikos and Pandis](https://arxiv.org/abs/2512.12254), Theorem 3.2. A specialist will find the single steps elementary. The main idea is to combine a
first order differential equation for the quotient Q with an auxiliary function that vanishes at two of the three values.

**Search limits.** On 25 December 2026 we searched the web, Zenodo, DataCite, GitHub (repositories and issues), alphaXiv (search, and the pages of the two arXiv papers above, which had no
comments), isitsolved.com and the pages of the source. The queries used the name of the conjecture, the authors, the title of He's preprint, complete homogeneous polynomials on spheres, and
residue sums. The source had only version 1, and its repository had not changed since 9 December 2026. The arXiv search interface refused our requests, so arXiv was covered only through
web search and alphaXiv. We found no earlier proof of the bound for 2k ≥ 8 and no earlier remark on the failure of pattern (i). He's preprint did not appear in most of these searches,
which shows how easily such work is missed. Novelty is not established.
