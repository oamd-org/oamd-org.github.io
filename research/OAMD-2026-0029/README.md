# When are the bounds for alpha-convex functions of negative order sharp?

**Verified note** · Complex analysis · OAMD-2026-0029 · version 4 · 2026-12-25

Alpha-convex functions are analytic functions on the unit disk, on a scale that includes starlike and convex functions. A 2026 preprint leaves open whether three coefficient bounds are sharp for negative alpha. A 2013 paper claimed this for two, with a gap in the proof. We show that all three are sharp when alpha is at most −2, and decide each case between −2 and 0, where the 2013 claim fails. We also complete half of a 2018 problem of Kazantsev and answer a question about a related family.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0029/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Bravo, Carrasco, Hernández and Venegas, arXiv:2606.21574v2, Remarks 3 and 4](https://arxiv.org/abs/2606.21574v2).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 4, 2026-12-25**

- The section on open questions said that for α between −2 and −1 we do not know the maximum in Theorem 4 for any non-real λ with |3−4λ| < 1. This was misleading. An estimate in Step 6 of our own proof also gives the maximum for some of these λ. The section now says for which, and names only the others as open.
- The page on what may be new still listed some results that follow quickly from classical theorems, without saying that we do not call them new. It now says so and names the parts that may be new. The section on earlier work now says that the case α ≤ −2 of Theorem 2 follows quickly from Theorem 1. It called part (d) of Theorem 4 new as a whole. Its extremal functions were known, and its upper bound follows quickly from a bound of Dziok (2013), the classical bound for starlike functions and a convexity argument. The text now says so and no longer calls part (d) new.
- That page now also describes a paper of Ali and Ravichandran (2010) on a class that is related by taking reciprocals. It answers none of the questions treated here.
- The label changed from candidate discovery to verified note, because known theorems quickly give the main result. Two smaller results may be new; the page on earlier work names them.
- The statement on the AI systems now makes clear that one session wrote the first version only.
- No theorem, proof or Lean file changed.

**Version 3, 2026-12-25**

- The study presented the end point alpha = -2 of Theorem 1 and the case beta < 0 of Theorem 5 as new. A later check showed that both follow quickly from classical theorems, one of Marx and Strohhäcker and one of Suffridge. We found neither result in print, but the main step for beta < 0 is a lemma of Ruscheweyh (1977) in another form. The text now says so and gives the arguments. It also no longer calls new the maximum of |γ₂| in Theorem 3 and the existence of extremal functions in part (a) of Theorem 4, because both follow quickly from Theorem 1 and classical facts.
- The statement on the AI systems named one model for the checks of all studies. It now names the model for the checks of this study only.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The introduction in plain words spoke of any analytic function. The bounds it names hold only for functions that are one-to-one. The word is now there.
- The text said that two steps of the proof "only" give an upper bound of 1 in a range that this study leaves open. They give a little more in part of it. The word is gone.
- A proof step is now explained more precisely. The proof that certain coefficients are not zero now gives the reason.
- No theorem and no Lean file changed. The argument of the proof is the same.

Earlier versions: [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0029-v3/research/OAMD-2026-0029), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0029-v2/research/OAMD-2026-0029), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0029-v1/research/OAMD-2026-0029)
