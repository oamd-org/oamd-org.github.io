# What is known and what might be new

**The source.** [Eriksson's preprint](https://airr.science/papers/ARR-2026-378GWFZM8589MAZB/versions/v1/), version 1 of
9 December 2026, contains the question, the block form of the second derivative, the determinant factor $\Delta$,
degree four and the case of equal outer multiplicities. Conjecture 7.1 asks for $\Delta>0$ in the
remaining cases with a single middle entry. The [text after it](https://github.com/lluiseriksson/hunter-conjecture-continuous-measure-odd-n/blob/2cdaf360f9bf49fb0d8c8890ac3c4f3dbc09e5d3/paper/paper.tex#L575-L579)
reports, as numerical evidence only, that $LR\ge-(k-2)/(k-1)$ in degree $2k$. On 25 December 2026 the platform listed only version 1, and
the newest release of the repository was 1.0.1 of 9 December 2026. We found no later version that settles either statement.

**An earlier announcement of the conjecture.** Zixuan He's preprint *Finite-dimensional minima of signed exponential moments*,
dated 13 December 2026, announces $\Delta>\frac12$ for every even degree from four on, hence Conjecture 7.1, and the minimum on the sphere for every odd
number of variables. Zenodo removed the record on 18 December 2026. The removal notice gives a moderation reason and names no mathematical error. We read the [abstract kept by DataCite](https://api.datacite.org/dois/10.5281/zenodo.25147961)
and could not obtain the proof. This announcement is earlier than our work. We therefore claim nothing new about the sign of $\Delta$, the saddle
property, or the consequence that local minima have at most two values. For that consequence, Eriksson's Theorem 1.4(3) already excludes a repeated middle value.

**What the announcement does not state.** Its identity writes $1+LR$ as a nonnegative quotient, which gives $LR\ge-1$.
The abstract does not mention $LR\ge-\frac12$ in degree six, an equality case, or $\Delta\ge\frac34$. The full text may contain more.

**Candidate contribution.** In degree six, for a single middle entry:

- the sharp bound $LR\ge-\frac12$, which is Eriksson's numerical prediction for $k=3$,
- the proof that equality holds only when the middle value is zero, and that the point is then symmetric,
- the resulting bound $\Delta\ge\frac34$, with equality only at $(-1,0,1)/\sqrt2$ up to order,
- a written argument that $-\frac12$ cannot be improved for unequal outer multiplicities if the dimension is free.

Part 1 of the theorem is not new. Eriksson's Theorem 1.4 states that $L$ is positive at every critical point, and that the three slopes have the signs $+,-,+$ if there are three distinct values.

That symmetric points attain both constants is not new. Eriksson's Theorem 1.4(4) gives $LR=-(k-2)/(k-1)$ and $\Delta=\frac12+\frac r{2k-2}$ at every point with multiplicities $(r,1,r)$. In degree six these are $-\frac12$, and $\frac34$ for $r=1$.

**Methods with earlier sources.** [Brazitikos and Pandis](https://arxiv.org/abs/2512.12254), Proposition 3.3 with equations (3.4) and (3.5), show that a critical point has at most three
distinct values, and obtain the equations $h_4(z,z',x)=L$ and $H_3=0$ of Step 2. [Brazitikos, Tang and Tkocz](https://arxiv.org/abs/2602.03058), Lemma 7 and equation (8), also append
variables and take divided differences at critical points. Lagrange interpolation, Newton's identities and the
comparison of $A/(A+1)$ with $\frac12$ are standard or due to Eriksson. For even $n$ the minimum itself was found by
[Brazitikos and Pandis](https://arxiv.org/abs/2512.12254).

**Search limits.** Searches on 18, 19, 22, 23 and 25 December 2026 used the name of the conjecture, the authors, Hunter's problem in odd dimensions,
complete homogeneous polynomials on spheres, critical points and residue sums, in general web search, arXiv, DataCite,
OpenAlex and the source repository. He's preprint surfaced only in the last search. That shows how easily such work is missed.
We found no earlier proof of the bound, or of the fact that only symmetric points attain it. Novelty is not established.
