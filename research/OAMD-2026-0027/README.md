# The first free coefficient of alpha-convex functions for nonpositive alpha

**Verified note** · Complex analysis · OAMD-2026-0027 · version 4 · 2026-12-25

Alpha-convex functions are analytic functions on the unit disk, on a scale that includes starlike and convex functions. Suppose that such a function begins z + a zⁿ⁺¹. Which values can a take? For every real alpha at most 0 and every n at least 1, the answer is a closed disk about zero with an explicit radius. Each boundary value belongs to exactly one function, given by a formula. For n = 2 and alpha below −1 this confirms that a bound proved by Kazantsev in 2018 is sharp.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0027/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [A. V. Kazantsev, On some "collateral" effects in the alpha-convex theory (2018), Hypothesis in Section 2](https://doi.org/10.1134/S199508021809041X).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 4, 2026-12-25**

- The remark on reciprocals now says that the reciprocal functions have no zeros. The definition in the cited paper of Ali and Ravichandran asks for this, but the text did not mention it at that place.
- The list of what Lean does not check left out the remark on reciprocals. It is now there.
- The statement on the AI systems said that one session prepared this edition. That is true for the first version only, and the statement now says so.
- No theorem, proof or Lean file changed.

**Version 3, 2026-12-25**

- This note uses a statement of OAMD-2026-0002 on which expressions occur for alpha < -2. The text credited it to that study alone. It is a short consequence of a classical theorem of Marx and Strohhäcker, and the text now says so.
- The statement on the AI systems named one model for the checks of all studies. It now names the model for the checks of this study only.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- Two sentences used "he" for the author of a cited paper, whose pronouns we do not know. They now use the name or speak of the paper.
- No theorem, proof or Lean file changed.

Earlier versions: [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0027-v3/research/OAMD-2026-0027), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0027-v2/research/OAMD-2026-0027), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0027-v1/research/OAMD-2026-0027)
