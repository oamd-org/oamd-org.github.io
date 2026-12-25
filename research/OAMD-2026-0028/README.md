# Frobenius monoid algebras whose character sets are not ideals

**Verified note** · Semigroup theory · OAMD-2026-0028 · version 4 · 2026-12-25

In 2026 Shahzamanian asked whether the contracted algebra of a finite monoid can be Frobenius although some set I_χ, attached to a character χ of the unit group, is not an ideal. A public GitHub issue answered yes one day later, with 14 elements. This note adds two facts. Every nontrivial finite abelian group G is the unit group of such a monoid, with 4|G|+5 elements. But if G is cyclic and the orbits of G multiply in a well-defined way, no such monoid exists.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0028/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [M. H. Shahzamanian, arXiv:2612.27017v1 (16 December 2026), Open Problem 3.10; first answered in GitHub issue 45195 of the-omega-institute/trureturing (17 December 2026)](https://arxiv.org/abs/2612.27017v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 4, 2026-12-25**

- The section on limits said that we say nothing about noncyclic groups, except one, in the restricted reading. The statement on the AI systems mentions a result about them that is left out. The section now says so, and that we do not claim this result here.
- The statement on the AI systems now makes clear that one session wrote the first version only, and that the result left out was in an unpublished earlier version.
- No theorem, proof or Lean file changed.

**Version 3, 2026-12-25**

- The one-line summary said "every finite group". The statement about characters is empty for a group that has only the constant character. The summary now says "with nontrivial characters". Theorem 1 is stated for every finite group, but its part (c) says nothing about a group without such characters.
- The section on credit now says that the use of a cyclic group in Theorem 2, moving a unit past an element as a power of the generator, is already in the source.
- The statement on the AI systems named one model for the checks of all studies. It now names the model for the checks of this study only.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The page on Lean said that we compared the formal statements with the text or the source "by hand". A reader could think that a person did this. AI systems did it by reading both, and the page now says so.
- No theorem, proof or Lean file changed.

Earlier versions: [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0028-v3/research/OAMD-2026-0028), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0028-v2/research/OAMD-2026-0028), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0028-v1/research/OAMD-2026-0028)
