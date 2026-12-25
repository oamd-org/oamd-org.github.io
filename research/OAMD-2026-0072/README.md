# Circular means of any exponent in the complex ℓₚ plane

**Verified note** · Functional analysis · OAMD-2026-0072 · version 4 · 2026-12-25

Take vectors x, y of two complex numbers, with the ℓₚ norm. Rotate y through a full turn and average the q-th power of the length of x+y. How large or small is this for fixed ‖x‖²+‖y‖²? For every q>0 we give the largest value if 2≤p<∞ and the smallest if 1≤p≤2. The pair (1,1), (1,−1) is extreme on one side of q=p, and (1,0), (1,0) on the other. The second pair's cases and q=2 are known or standard; the first pair's follow quickly from a classical theorem on rearrangements.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0072/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Li, Zhao and Li, arXiv:2611.29266v1, Section 11 (Open problems for this work), problem (3), which proposes general exponents as a project; and study OAMD-2026-0034, the case q = 2](https://arxiv.org/abs/2611.29266v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 4, 2026-12-25**

- The first comment in the Lean file Audit.lean said that all statements in this file use only notions of the library Mathlib. That was false: the check audit_hilbert uses the two formulas H and K of this study. The comment now names this exception.
- The introduction of the Lean file Main.lean called two theorems max_k and min_k. Their names are max_K and min_K, and the introduction now says so.
- The list of what Lean does not check left out the remark in Section 8 that a classical theorem on rearrangements gives the two cases with the value H(p, q). This remark has a written argument only, as Section 7 says, and the list now names it.
- Section 8 and the page on earlier work now name a place where this classical theorem can be read, Theorem 3.1 of Puccetti and Wang (2015). Before, the reader had to look it up in our earlier study. They also say that we know the paper of Lorentz only through Puccetti and Wang.
- The page on earlier work left out two limits on p. The theorem gives the largest value for 2 ≤ p < ∞ and the smallest for 1 ≤ p ≤ 2, and the page now says so.
- The page on the AI systems now lists the corrections made before and after the first publication in two separate lines.
- The page on the AI systems called the reviewing models closely related to the ones that wrote and corrected this text. One of them, Claude Opus 5.6, is the same model. The page now says so.
- No theorem, proof or Lean statement changed.

**Version 3, 2026-12-25**

- Section 8 now gives a missing credit: the two cases with the value H(p, q) are a short consequence of a classical theorem on rearrangements that goes back to Lorentz (1953). The summary on the web page and the page on earlier work say so too.
- Proposition 2, the summary of the paper and the one-line description did not say that p is finite. The proofs need this condition, and it now stands there.
- Section 9 counted the smallest value for p = 2, q at least 2 and three or more coordinates among the open cases. That was false: this value is 1.
- The proof of Corollary 4 said that all pairs which attain the values in Theorem 1 have two vectors of equal length. This is false for p = 2. The proof needs it only for the two pairs named in Theorem 1, and the text now says that.
- A remark in Section 5 called the length only a quasi-norm for all p up to 2. That was false for p from 1 to 2, where it is a norm.
- Two small conditions were missing: the common factor in Section 1 must not be 0, and Corollary 3 needs a space with a nonzero vector, a positive q and an epsilon that is not negative.
- The page on the Lean proof said that the lemmas mem_H and mem_K name the pairs with the extreme values. Their statements say only that some pair has the value. The list of what Lean does not check left out the remarks in Section 9 on more coordinates. Both are repaired.
- The page on the AI systems said that one session prepared this edition. That is true for the first version only, and the page now says so.
- Theorem 1, its proof and the Lean files did not change.

**Version 2, 2026-12-25**

- The PDF of version 1 called itself version 2 in the footer. The number is now right.
- The remark on more coordinates called all other cases open. For even p with q at most p and enough coordinates, the proof in this note already gives the value. The text now says so.
- The credit to Pavlović (1988) now names the remark that extends the theorem to exponents up to 2.
- No theorem, proof or Lean file changed.

Earlier versions: [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0072-v3/research/OAMD-2026-0072), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0072-v2/research/OAMD-2026-0072), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0072-v1/research/OAMD-2026-0072)
