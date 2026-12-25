# What is known and what may be new

**Status.** Verified note. We do not claim a discovery. The results extend our study OAMD-2026-0029, the proofs are short, and one half of the main theorem is close to classical theorems. Novelty is not established.

## The question

[Kazantsev (2018)](https://doi.org/10.1134/S199508021809041X), p. 1367, asks for a description of the set of expressions J_α[f] with f in M_α, for every real α, and for the α for which this set is the whole class of functions with
positive real part and value 1 at the origin.

## Already known

- **The case p = 1 of Theorem A** is Theorem 1 of [OAMD-2026-0029](https://oamd-org.github.io/research/OAMD-2026-0029/).
- **The case α ≥ 0** is known for p = 1. For general p it needs only the remark that the solution keeps the gap. We claim nothing new there.
- **The case α ≤ −2/p** follows in a few lines from the lemma of Jack, Miller and Mocanu and the Schwarz lemma. For p = 1 this is a consequence of the theorem of Marx and Strohhäcker. The paper gives the argument.
- **The main lemma** (Lemma 2) is a case of Lemmas 2.1 and 2.4 of [Ali, Nagpal and Ravichandran (2011)](https://arxiv.org/abs/1208.0150), who improve the lemma of Jack, Miller and Mocanu for functions with a prescribed first coefficient.
- **The method.** [Sharma and Ravichandran (2016)](https://doi.org/10.7153/jca-08-10) apply this lemma to the same linear equation for positive α. The condition |F_p| < ϱ of Theorem B (b) occurs in another form in a theorem of
  [Alavi, Shams and Aghalary (2024)](https://doi.org/10.24193/subbmath.2024.2.05) on given functions f. That theorem does not show that f exists.
- **The value α = −1.** That exactly the expressions with F_1 = 0 occur can also be seen directly from a classical fact on meromorphic convex functions. The paper gives the argument.
- **The substitution of z^p for z** is Theorem 1 of [Coonce and Miller (1974)](https://doi.org/10.1090/S0002-9939-1974-0344440-2). For functions of z^p, Theorem A follows from the case p = 1.
- **The functions z(1−z^p)^(−2/p)** and their range −2/p ≤ α ≤ 0 are in Kazantsev's paper, p. 1368. On p. 1367 it proves that (1+z²)/(1−z²) does not occur for −1 < α < 0. This is Theorem B (c) for p = 1, and for p = 2 it is the step from (ii) to (i) in Theorem A. The maximum of the first coefficient for p = 2 (Theorem B (a)) follows at once from Proposition 1 and a formula in that paper.
- **Starlikeness** of alpha-convex functions for every real α is due to [Miller, Mocanu and Reade (1973)](https://doi.org/10.1090/S0002-9939-1973-0313490-3).

## What this note adds

1. The exact range of α in Theorem A for p ≥ 2. So for each negative α the smallest gap is known for which every expression occurs.
2. For −2/p < α < −2/(p+1), a sufficient bound for the first coefficient, and for −2/p < α < 0 the exact maximum of this coefficient. The first is a direct application of the lemma of Ali, Nagpal and Ravichandran.
3. For α = −1 the full answer to Kazantsev's first question, as a consequence of 1 and 2.
4. A Lean proof of 1 and 2.

We found no earlier statement of 1 for α < 0, of 2 or of 3, apart from the following. For p = 2, Kazantsev's paper proves that not every expression occurs when −1 < α < 0, and the maximum in 2 follows at once from that paper. For every p, the maximum in 2 is contained in our study [OAMD-2026-0027](https://oamd-org.github.io/research/OAMD-2026-0027/) for functions f = z + a z^(p+1) + ⋯ with the same gap. There a takes exactly the values with |a| ≤ 2/p when −2/p ≤ α ≤ 0, and F_p = p(1+pα)a. So for −2/p < α < 0 these functions do not give every expression, which is a part of 1. An expert would find the proofs routine once the question is asked.

## Limits of the search

The search was automated and was made on 25 December 2026.

- Crossref, DataCite (records of Zenodo and arXiv) and zbMATH Open were searched for alpha-convex functions with negative parameter or with missing coefficients, for Briot–Bouquet equations, the open door lemma, and differential subordination
  with a fixed initial coefficient. Hits were judged by title, a few by abstract. None states these results. Several Crossref queries were refused by a rate limit.
- All OpenAlex searches were refused by a rate limit. We had no general web search. The search pages of arXiv and Zenodo may not be used by programs and were not used.
- GitHub issues were searched for five phrases without a hit. Of the searches in single collections, most were refused by a rate limit.
- The papers of Kazantsev, of Ali, Nagpal and Ravichandran (preprint), of Coonce and Miller, and of Miller, Mocanu and Reade (1973) were opened for the statements cited here.
- We know the open door lemma of Miller and Mocanu only through the papers of 2016 and 2024 named above, and the lemma of Jack, Miller and Mocanu only through the paper of Ali, Nagpal and Ravichandran.
- For negative α the function 1/f is given by an integral operator on meromorphic starlike functions. Papers on such operators for functions with missing coefficients (Mocanu and Sălăgean 1990, Al-Amiri and Mocanu 1995, Drăghici 1997 and 2015)
  are known to us only through reviews and summaries. Those do not mention the case needed here.
- Two papers on negative α could not be opened: V. A. Zmorovich and V. A. Pokhilevich, [α-Convex functions for α < 0](https://doi.org/10.1007/BF01085676) (1979), and V. A. Zmorovich and I. K. Korobkova, on the order of starlikeness for α ≤ −2 (1978).
  They may contain part of these results.
