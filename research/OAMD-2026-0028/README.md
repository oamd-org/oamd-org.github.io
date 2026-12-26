# Frobenius monoid algebras whose character sets are not ideals

**Verified note** · Semigroup theory · OAMD-2026-0028 · version 6 · 2026-12-26

In 2026 Shahzamanian asked whether the contracted algebra of a finite monoid can be Frobenius although some set I_χ, attached to a character χ of the unit group, is not an ideal. A public GitHub issue answered yes one day later, with 14 elements. This note adds two facts. Every nontrivial finite abelian group G is the unit group of such a monoid, with 4|G|+5 elements. But if G is cyclic and the orbits of G multiply in a well-defined way, no such monoid exists.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0028/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [M. H. Shahzamanian, arXiv:2612.27017v1 (16 December 2026), Open Problem 3.10; first answered in GitHub issue 45195 of the-omega-institute/trureturing (17 December 2026)](https://arxiv.org/abs/2612.27017v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 6, 2026-12-26**

- The page on Lean said in its table: “Elements killed by all nonunits lie in one orbit”. That was false. The zero is killed by all nonunits too, and it is an orbit of its own. The condition that the algebra is Frobenius was missing as well. The row now says: “If the contracted algebra is Frobenius, any two nonzero elements killed on the right by all nonunits lie in the same right G-orbit”. The proof of Proposition 3 and the Lean statement had both conditions already.
- Another row of this table said: “Left and right orbits agree”. Without conditions that is false, for example for the monoids of Theorem 1 if G has more than one element. The row now says: “If the contracted algebra is Frobenius and mG ⊆ Gm for every m, then Gm = mG for every m”. Theorem 2 and the Lean statement had these conditions already.
- The page on Lean also said: “Part (d) is stated as: some m * g is different from h * m for all units h.” That was false for the group with one element. The sentence now says “if G is nontrivial”, which means that G has more than one element. Theorem 1(d) and the Lean statement had this condition already.
- In the proof of Theorem 1, Step 2, the text said: “The only case in which both sides change an element is h·gs·k=(hgk)s.” That was false, because in a product of three units both sides can change the middle one too. The text now says that three units associate by the group law, and that among nonunits only elements of type s can be changed by both actions.
- After the proof of Theorem 2 the text said: “The proof uses that G is cyclic only once: conjugating by x turns a unit k into a power of k.” That was wrong, because x need not have an inverse, and then one cannot conjugate by it. The text now says that, together with Step 1, cyclicity gives for each x in M an integer t such that kx = xk^t for every k in G.
- GPT-6.3 Astra found four of these five sentences when it read the study on 25 December 2026. The session that reviewed the mathematics found the one on left and right orbits. The page on the AI systems now says so.
- No theorem and no Lean file changed.

**Version 5, 2026-12-25**

- The page on the reviews said about the review of the mathematics: “This session re-derived both theorems and the proposition for arbitrary finite groups and found no gaps.” That was wrong or not exact. It now says: “This session re-derived both theorems and the proposition and found no gaps.”
- The page on the reviews said about the review of the mathematics: “It rebuilt the smaller example of the earlier public answer and confirmed that it works.” That was wrong or not exact. It now says: “It rebuilt the 14-element example of the earlier public answer and confirmed that it works.”
- The page on the reviews said about the review of earlier work: “The study was then reduced to what the issue does not contain, credits it, and is published as a note.” That was wrong or not exact. It now says: “The study was then reduced to two theorems that the issue does not contain, credits it, and is published as a note. Its Proposition 3 is in the issue for abelian unit groups, and the study says so.”
- The page on the reviews said about the independent proof: “The first confirmed an earlier version with larger examples. The second was given the final statements and confirmed them with its own proofs for all finite groups, and checked the example by computer for 14 groups, nonabelian ones included.” That was wrong or not exact. It now says: “The first confirmed Theorem 2 and an earlier Theorem 1 with larger examples. The second proved the final Theorem 1 and Proposition 3 again for all finite groups and checked the example by computer for 14 groups, nonabelian ones included.”
- The statement on the AI systems said that the sessions that checked the study had no part in the research. That was not exact: two of them proposed wording that the text uses. The statement now says where. For the models of these sessions it now refers to the page on the reviews.
- No theorem, proof or Lean statement changed.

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

Earlier versions: [version 5](https://github.com/oamd-org/research/tree/OAMD-2026-0028-v5/research/OAMD-2026-0028), [version 4](https://github.com/oamd-org/research/tree/OAMD-2026-0028-v4/research/OAMD-2026-0028), [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0028-v3/research/OAMD-2026-0028), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0028-v2/research/OAMD-2026-0028), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0028-v1/research/OAMD-2026-0028)
