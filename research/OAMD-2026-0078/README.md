# An old answer to a question about bisectors in normed planes

**Verified note** · Geometry of normed spaces · OAMD-2026-0078 · version 4 · 2026-12-25

In 2016 Balestro, Martini and Teixeira introduced a number c_B that estimates how far the bisectors of a normed plane are from lines. They proved c_B ≥ 1/3 and asked for the sharp lower bound and whether it is attained. The answer is 1/2, attained exactly when the unit circle is a parallelogram. This follows from work of James (1945) and Mizuguchi (2016), so we claim no discovery. We give a short direct proof and add the exact bound for vectors of prescribed lengths.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0078/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [V. Balestro, H. Martini and R. Teixeira, Geometric constants for quantifying the difference between orthogonality types, arXiv:1602.01879v1, Section 4, Open Problem 1; published in Annals of Functional Analysis 7 (2016)](https://arxiv.org/abs/1602.01879v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 4, 2026-12-25**

- The page on the AI systems said that one session wrote this text. That was not exact. Two of the reviewing sessions had written a few passages of the first version, and other sessions made the corrections of versions 2 and 3. The page now says so.
- The entry for version 3 left something out. Three places had also said that Corollary 3 is stronger than the Dunkl–Williams inequality. This is true for its second bound only: the first bound is weaker when the length of u - v is less than 0.343 times the length of u + v. Version 3 corrected these places too.
- Two comments in the Lean file called a simpler, linear bound the same bound as the one with the function φ. This was false: for some lengths the linear bound is weaker. The comments now say for which.
- No theorem, proof or Lean statement changed.

**Version 3, 2026-12-25**

- One sentence said that Corollary 3 is best possible. This is true for its second bound only. For the first bound it is false when the length of u - v is less than 0.585 times the length of u + v. The sentence, the page on the Lean files, the page on earlier work and the test program now name the second bound.
- The list of the tools used in our direct proofs left out the intermediate value theorem. It is used to show that the bisector contains suitable points.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- Two credits were missing. The example that shows that the constant 1/2 is sharp goes back to James (1945), as a later paper reports. The vectors that give equality in Theorem 1 for small r are in the proof of Example 4.1 of reference [1].
- No theorem, proof or Lean file changed.

Earlier versions: [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0078-v3/research/OAMD-2026-0078), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0078-v2/research/OAMD-2026-0078), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0078-v1/research/OAMD-2026-0078)
