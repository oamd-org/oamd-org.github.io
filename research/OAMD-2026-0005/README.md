# A sharp residue bound for three-value critical points in degree six

**Candidate discovery** · Symmetric polynomial inequalities · OAMD-2026-0005 · version 5 · 2026-12-25

Where is the degree-six complete homogeneous polynomial smallest on the unit sphere? Critical points with three different values are the hard case. When the middle value occurs once, such a point is a saddle if one number is positive, and the uncertain part of that number is a scaled sum of three reciprocal slopes. We prove Eriksson's numerically predicted bound of -1/2 for that sum. The saddle property was announced earlier by Zixuan He. The candidate contribution is the proof of the bound and that only symmetric points attain it.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0005/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [L. Eriksson, preprint ARR-2026-378GWFZM8589MAZB, version 1 (9 December 2026), Section 7: the residue-sum prediction stated after Conjecture 7.1, in degree six.](https://airr.science/papers/ARR-2026-378GWFZM8589MAZB/versions/v1/).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 5, 2026-12-25**

- The page on Lean said that the statement main is the theorem of the paper, with part 4 in block sums. In part 2 this was false. The paper says that equality holds if and only if b = 0, and that then a = -c and A = C. The statement main says only that equality holds exactly when all three hold together. The rest is proved in two other statements of the main Lean file, and the page now says so.
- The same page said that an example covers the version without unit length. That example gives only that L is positive and the bound of part 2. The page now says this, and where the rest is proved. It also says that one statement assumes that L is positive.
- For four pairs of multiplicities the text said that a numerical search found no critical point of the kind studied here. An exact computation now shows that there is none. The text gives the argument, and the program is included.
- The one-line result did not say that the critical points are taken on the sphere. It does now.
- The page on the AI systems now says that its account is of the first version, and that other AI sessions made the later corrections.
- No theorem, proof or Lean file changed.

**Version 4, 2026-12-25**

- Part 1 of the theorem, that L is positive and the signs of the three slopes, is already in Eriksson's Theorem 1.4. On the unit sphere, that L is positive is Hunter's theorem. The text now says so.
- The text spoke of every even degree where the cited theorems need degree four or more. It now says that even degrees are at least four.
- No theorem, proof or Lean file changed.

**Version 3, 2026-12-25**

- The summary left out a factor. The bound -1/2 is for the scaled sum of three reciprocal slopes, not for the plain sum. The paper itself was right.
- Two credits went to later papers. That a critical point has at most three different values, and the method with which Step 2 begins, were already in a paper of S. Brazitikos and C. Pandis of 2025. The text and the page on earlier work now say so.
- The page on Lean said that only one statement allows weights that are not integers. This is true only among the main statements.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- One sentence said as a fact that some pairs of multiplicities have no critical point of the kind studied here. Only a numerical search supports this, and the text now says so.
- No theorem, proof or Lean file changed.

Earlier versions: [version 4](https://github.com/oamd-org/research/tree/OAMD-2026-0005-v4/research/OAMD-2026-0005), [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0005-v3/research/OAMD-2026-0005), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0005-v2/research/OAMD-2026-0005), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0005-v1/research/OAMD-2026-0005)
