# When are the largest p-singular families of GL(n,q) Sylow translates?

**Verified note** · Finite groups · OAMD-2026-0037 · version 6 · 2026-12-25

Lindzey conjectured that the largest sets of invertible matrices whose pairwise quotients have order divisible by the characteristic p are the double translates of Sylow p-subgroups. As a description of all largest sets, this was refuted for q ≥ 3 by Javiops (December 2026). We show: for n ≥ 2 it is true exactly for q = 2, n ≤ 3. Scalar factors repair it only for n = 2, q ≥ 4. The size claim holds for n = 2 and is open in general for n ≥ 3.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0037/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [N. Lindzey, An eventown result for permutations, arXiv:2601.12613v1, Conjecture 17. Refuted for q ≥ 3 by the GitHub user Javiops on 4 December 2026](https://arxiv.org/abs/2601.12613v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 6, 2026-12-25**

- The page on the use of AI listed only the work on the first version. It did not say that other AI sessions wrote the corrections in versions 2 to 5. It now says so. It also says that the session that reviews the mathematics proposed the wording of some passages of the first version.
- In the table of what Lean checks, the row for Step 1 spoke of a central element of any finite group. As worded this was false. The Lean theorem needs a central element that is not 1 and whose order is not divisible by p, in a group whose order is divisible by p. The table now says so. The paper uses this step only for scalar matrices other than 1 with n at least 2. They always meet these conditions, so Theorem 1 is not affected.
- The list of what Lean does not check now names the same condition on the order of the central element.
- Five places in the comments of the file Main.lean left out a condition and were false as worded. The comment above the theorem for Step 1 left out that p must divide the order of the group. Another one called 1 the only scalar over the field with two elements. It is the only one that is not zero. The comment above the theorem on all other cases and one heading left out that n must be at least 2. The introduction of the file left out that p is 2 in the line on symmetric groups.
- No theorem, proof or Lean statement changed.

**Version 5, 2026-12-25**

- The PDF did not say that no human has reviewed the work. It now says so under the title. The online text always did.
- The summary at the start of the paper left out the condition that n is at least 2. For n = 1 the description is true for every q. The condition is now there. Theorem 1 always had it.
- The example with 64 matrices said that a 1 in row 1, column 2 alone makes the order of a matrix even. As a statement about all matrices this was false. It holds for the matrices of the example, which fix the first unit vector and send the second one to itself plus a multiple of the first. The text now says so. Step 2 of the proof always had this condition.
- The lists of what Lean does not check left out Lemma 2, which says that scalar factors do not matter. Lean proves only the case that Step 1 uses. The lists now name the lemma.
- No theorem, proof or Lean file changed.

**Version 4, 2026-12-25**

- The page on earlier work described the case n = 2 as a statement about all sets of permutations of the projective line. It holds only for permutations that come from PGL(2,q). The page now says so and gives an example.
- No theorem, proof or Lean file changed.

**Version 3, 2026-12-25**

- The page on the use of AI said that all reviews ran on Claude Opus 5.6. The session that proved the claims again without seeing our proof ran mostly on Claude Opus 5.5. The page now says so.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The page on Lean said that we compared the formal statements with the text or the source "by hand". A reader could think that a person did this. AI systems did it by reading both, and the page now says so.
- No theorem, proof or Lean file changed.

Earlier versions: [version 5](https://github.com/oamd-org/research/tree/OAMD-2026-0037-v5/research/OAMD-2026-0037), [version 4](https://github.com/oamd-org/research/tree/OAMD-2026-0037-v4/research/OAMD-2026-0037), [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0037-v3/research/OAMD-2026-0037), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0037-v2/research/OAMD-2026-0037), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0037-v1/research/OAMD-2026-0037)
