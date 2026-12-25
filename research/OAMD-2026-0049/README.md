# Hunter's problem on the sphere: a sharp slope bound in every even degree, and a test vector that fails

**Candidate discovery** · Symmetric polynomial inequalities · OAMD-2026-0049 · version 2 · 2026-12-25

Where on the unit sphere is the complete homogeneous polynomial of degree 2k smallest? For an odd number of variables, critical points with three different values must be excluded. Eriksson reported two numerical patterns for those whose middle value occurs once. We prove one, a sharp bound on a sum of reciprocal slopes, in every degree 2k ≥ 6, and show that only symmetric points attain it. The other, an explicit descent direction, fails for nine variables in degree six. Zixuan He announced earlier that these points are saddles.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0049/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [L. Eriksson, preprint ARR-2026-378GWFZM8589MAZB, version 1 (9 December 2026), Section 7: the two numerical patterns reported in the paragraph after Conjecture 7.1.](https://airr.science/papers/ARR-2026-378GWFZM8589MAZB/versions/v1/).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 2, 2026-12-25**

- Section 3 said that the constant of Theorem 1 is attained in every degree and cited Eriksson's Theorem 1.4(4) for it, but gave no proof except in the example of degree eight. A short proof that the symmetric point is critical is now given, and Lean checks in every even degree from six on that this point attains the constant.
- The headline formula did not say that the middle value occurs once. It says so now. The theorems always had their conditions.
- The list of formal statements said that nothing in the Lean files covers a middle value that occurs more than 2k-2 times in degree eight and higher. This was not true. The files prove the signs of the slopes, the slope formula and the case in which the middle value is zero for these points too. Only the inequality is not proved there.
- Section 5 now says what a quotient means where its denominator is zero, and Section 3 repeats Eriksson's short proof that a point whose middle value occurs more than once is never a minimum.
- No theorem and no step of the proofs changed.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0049-v1/research/OAMD-2026-0049)
