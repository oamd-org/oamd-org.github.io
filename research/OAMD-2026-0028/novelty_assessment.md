# What is known and what is not claimed

**No discovery is claimed. This is a verified note.** Open Problem 3.10 of
[arXiv:2612.27017v1](https://arxiv.org/abs/2612.27017v1) was first answered by the account ElonSG in
[GitHub issue 45195](https://github.com/the-omega-institute/trureturing/issues/45195) of the repository
the-omega-institute/trureturing, on 17 December 2026, one day after the paper appeared.

## Already known

- **The answer is yes**, also if the orbit product is required to be well defined. The issue gives a monoid with 14 elements,
  unit group $C_2\times C_2$, $N^4=\{0\}$ and a written proof. We rebuilt this monoid from its description and confirmed by an exact computation
  that it has the stated properties. The issue also reports a Lean proof, which we have not seen.
- **Every example with an abelian unit group has $N^3\ne\{0\}$.** This is in the same issue. For $|G|=2$ it is Proposition 3.21 of the paper. Our Proposition 3 states it for all
  finite groups.
- **Partial results for cyclic groups** of order 2 and 4 are in Section 3.3 of the paper (Corollary 3.20 and Proposition 3.21).
- **For commutative monoids** the sets $I_\chi$ are always ideals:
  [Steinberg, arXiv:2108.02166v1](https://arxiv.org/abs/2108.02166v1), Proposition 6.8.

## What this note adds

1. An example for every finite group with a nontrivial character, including all cyclic groups of order at least 2. It has $4|G|+5$ elements and works for all nontrivial characters at once.
   For $|G|=2$ it shows that the bound $N^3\ne\{0\}$ is attained by a monoid with $N^4=\{0\}$. The orbit product is not well defined in these examples.
2. A proof that a cyclic unit group gives no example if the orbit product is well defined.
3. Lean proofs of both, and of the known statement on $N^3$.

Both proofs are short. An expert would probably find them routine once the statements are known.
We found no earlier source for items 1 and 2. Novelty is not established.

## Limits of the search

The search was made on 25 December 2026 and was automated.

- It covered arXiv listings and metadata, web searches, GitHub code and issues, Zenodo, Crossref, alphaXiv, MathDB and isitsolved.com. The issue above and one follow-up issue
  were the only relevant results.
- On 25 December 2026 the arXiv listed only version 1 of the paper.
- Citation lists of the paper could not be read, and zbMATH and Google Scholar were not searched.
- Older work on semigroups with Frobenius or quasi-Frobenius algebras was read only in part. We could not open R. Wenger, *Some semigroups having
  quasi-Frobenius algebras I* (1968), or Chapter 16 of J. Okniński, *Semigroup Algebras* (1991). An older noncommutative example could be there.
- We have not contacted the author of the paper or the author of the issue.
