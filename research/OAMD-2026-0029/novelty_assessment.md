# What is known and what may be new

**Status.** Verified note. The main result, that the three bounds are sharp for α ≤ −2 and not sharp where they are defined between −1 and 0, follows quickly from known theorems. Two smaller results may be new: equality in (9) for −2 < α < −1 and 0 < |a₂| < 2, and the answer no to the question of Elin, Jacobzon and Tuneski for 1 < β ≤ 4/3. We found no earlier proof of these two. Novelty is not established.

## The questions

- [Bravo, Carrasco, Hernández and Venegas](https://arxiv.org/abs/2606.21574v2), arXiv version 2 of 22 October 2026, prove the bounds (9), (14) and (15) for
  negative α as well. The abstract calls the first of them sharp for all α other than 0, −1 and −1/2. Remark 3 is more careful and says that sharpness of (9) is not claimed for α < 0.
  Theorem 3 there claims sharpness of (14) and (15) for α > 0 only. Remark 4 reports numerical support for (15) at negative α and says that this is not a proof.
- [Kazantsev (2018)](https://doi.org/10.1134/S199508021809041X), p. 1367, asks for which α every function with positive real part and value 1 at the origin is reached.
- [Elin, Jacobzon and Tuneski](https://arxiv.org/abs/2111.04176v1), Question 1, and the [survey of Elin and Jacobzon](https://arxiv.org/abs/2306.07375v1), Question 7, ask whether
  their Fekete–Szegö estimate is sharp in the whole range where they prove it. We read the two preprints and not the journal versions.

## Already known

- **The formulas (14), (15) and Theorem 4 (a) are in print since 2013.** [Dziok](https://doi.org/10.1186/1687-2770-2013-98), Theorem 2 (p. 5), bounds the second coefficient and the Fekete–Szegö functional for all complex α ≠ −1/2, −1
  and adds "The results are sharp." The proof says that two functions, given by the values of J, belong to the class, and does not show that they exist. For real α ≤ −2 they do, by our Theorem 1, so the claim is right.
  For −2 < α < 0 it is not correct, already for the second coefficient. The [2014 correction](https://doi.org/10.1186/1687-2770-2014-50) changes some formulas and does not address this point.
- **The estimate in Question C** is a case of the same theorem, for p(z) = (1+(1−β)z)/(1−z). The sharpness claimed there is not correct for 1 < β < 3/2 and small modulus of 1−λ. An AI system compared both formulas with ours by direct calculation and at random numerical points.
- **Univalence in Question C.** Elin, Jacobzon and Tuneski note on p. 10 that the functions in their class are starlike, hence one-to-one, for 0 ≤ β < 2. With |a₃ − a₂²| ≤ 1 this answers their question for 4/3 < β < 3/2, although they do not say so.
  The computation with Jack's lemma in our Step 7 is the one in their Lemma 3.2.
- **Lean.** A [formalization of their paper](https://github.com/google-deepmind/formal-papers-2021/tree/main/arxiv/2111.04176) by Google DeepMind (December 2026) contains a Lean proof of the sharp estimate for 0 ≤ β ≤ 1.
  It does not treat β < 0 or 1 < β < 3/2.
- **Theorem 1 for α ≥ 0** is used by [Miller and Mocanu (1975)](https://www.cs.ubbcluj.ro/journal/studia-mathematica/archive/old_issues/subbmath_1975_20_01.pdf), p. 39.
- **Theorem 1 for α < −2** is in our study [OAMD-2026-0002](https://oamd-org.github.io/research/OAMD-2026-0002/). That study also proves the restriction that excludes −2 < α < 0. For −1 < α < 0
  Kazantsev gives a function that is missed.
- **The case a₂ = 0 of Theorem 2** is a hypothesis of Kazantsev and is proved in our note [OAMD-2026-0027](https://oamd-org.github.io/research/OAMD-2026-0027/).
- **The maximum of |a₂|** for all α ≤ 0, and so all statements about γ₁, are in the same note.
- **The upper bounds** (9), (14), (15), and the estimate in Question C with its sharpness for 0 ≤ β ≤ 1, belong to the papers above.
- **Starlikeness** of alpha-convex functions for every real α is due to [Miller, Mocanu and Reade (1973)](https://doi.org/10.1090/S0002-9939-1973-0313490-3). Our proof of Lemma 1 is essentially theirs.
- **The range α > 0.** The sharp bound for |a₂| is Theorem 2 of [Miller (1973)](https://doi.org/10.1090/S0002-9939-1973-0310222-X).
- **Lemma 4 for c = 0** follows from OAMD-2026-0002 with the substitution of z² for z, which is Theorem 1 of [Coonce and Miller (1974)](https://doi.org/10.1090/S0002-9939-1974-0344440-2).
- **The Koebe function** is in the class for −2 ≤ α ≤ 0 by Miller and Mocanu (1975). Kazantsev also has z/(1−z²) for −1 ≤ α ≤ 0.

## The candidate contribution

1. A Lean proof of Theorem 1 as a whole. We found no earlier statement for α = −2, but the case α ≤ −2 follows in a few lines from the theorem of Marx and Strohhäcker on starlike functions (the paper gives the argument).
2. Equality in (9) for every possible |a₂| and every α < −1. For α ≤ −2 it follows quickly from Theorem 1. For −2 < α < −1 Theorem 1 does not help, and Lemma 4 is needed. For −1 < α < 0 the inequality is never an equality.
3. The exact maximum of |γ₂| for every α ≤ 0. It shows that (15) is sharp for α ≤ −2 and is not sharp for −2 < α < 0, contrary to the general claim of 2013. It follows quickly from Theorem 1 and classical facts.
4. The maxima in Theorem 4 (d). They follow quickly from the bound of 2013, the classical bound for starlike functions and a convexity argument. For Theorem 4 (a) the 2013 argument lacked the existence of extremal functions. For real α ≤ −2 this is again Theorem 1.
5. The answer to the question of Elin, Jacobzon and Tuneski on Mocanu's line: no for 1 < β < 3/2. For β < 0 the answer is yes. We found no earlier statement of this, but the main step is a lemma of Ruscheweyh (1977) in another form, and it also follows at once from a theorem of Suffridge (1976) on prestarlike functions.

An expert would find most single steps routine. Points 1, 3 and 4, the cases α ≤ −2 and −1 < α < 0 in point 2, and the case β < 0 in point 5 are short consequences of known theorems. We do not call these results new. For point 1 only the Lean proof is new. In point 5 the case 4/3 < β < 3/2 needs only the classical inequality |a₃ − a₂²| ≤ 1 and a remark in the source. The cases
1 < β ≤ 4/3 need more.

So the results that may be new are equality in (9) for −2 < α < −1 and 0 < |a₂| < 2, and the answer no for 1 < β < 3/2, above all for β ≤ 4/3. For |a₂| = 2 the Koebe function gives equality.

## Limits of the search

The search was automated and was made on 25 December 2026.

- Web and arXiv searches for alpha-convex functions of negative order, for answers to Kazantsev's problem and for answers to the question of Elin, Jacobzon and Tuneski gave nothing that settles these points.
- We looked at two later papers on neighbouring topics, [arXiv:2512.21405](https://arxiv.org/abs/2512.21405) and [arXiv:2406.02752](https://arxiv.org/abs/2406.02752), for an answer to that question and found none.
- GitHub, Zenodo and evidencepress.org were searched for public answers by arXiv number, author and subject. None was found. Some GitHub queries were refused by a rate limit.
- Dziok's two papers and the papers of 1973 and 1974 named above were read in copies at the Internet Archive.
- Two papers on negative α could not be opened: V. A. Zmorovich and V. A. Pokhilevich, [α-Convex functions for α < 0](https://doi.org/10.1007/BF01085676) (1979), and a paper of 1978 by V. A. Zmorovich and I. K. Korobkova, which we know
  only by its subject, the order of starlikeness for α ≤ −2. Either could contain extremal functions for the second coefficient or the end point α = −2.
- We did not read J. H. Choi, Y. C. Kim and T. Sugawa, [A general approach to the Fekete-Szegö problem](https://doi.org/10.2969/jmsj/05930707) (2007), the older papers by J. Szynal and by Z. Jakubowski and J. Kamiński on
  alpha-convex functions, or the 1974 paper of Miller, Mocanu and Reade on Bazilevič functions.
- For α < 0 the functions 1/f are also called meromorphic |α|-convex. The literature check of OAMD-2026-0027 searched under this name and found no coefficient result for its question. We made no separate search.
  One paper under this name is R. M. Ali and V. Ravichandran, [Classes of meromorphic α-convex functions](https://doi.org/10.11650/twjm/1500405962) (2010). Its Theorems 2.1 and 3.1 characterize the functions of the class, by an integral formula and by a subordination. Neither says which expressions J occur. Its coefficient bounds are for starlike functions, the case α = 0.
- Work under other names, such as Briot–Bouquet differential equations, may have been missed.
