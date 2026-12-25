# What is known and what is not claimed

**No discovery is claimed. This is a verified note.** The conjecture, read as a characterisation, was refuted in public before this note. We complete the answer,
and an expert would find each step routine.

## The source

N. Lindzey, *An eventown result for permutations*, [arXiv:2601.12613v1](https://arxiv.org/abs/2601.12613v1) (18 January 2026), Conjecture 17. The article appeared in the
Proceedings of the American Mathematical Society 155, 1007–1022 ([doi:10.1090/proc/17883](https://doi.org/10.1090/proc/17883)). The journal's page did not let us open the
text, so we do not know its wording of the conjecture. The same sentence is in an extended abstract for the conference FPSAC 2026.

## Already known

- **4 December 2026.** The GitHub user Javiops refuted the characterisation
  ([result 17 of conjeturas-resultados](https://github.com/Javiops/conjeturas-resultados/tree/main/results/lindzey-p-singular-families-gl)). The entry contains a counterexample in GL(2,3) with a
  Lean proof, and the argument with scalar factors for every q ≥ 3 and n ≥ 2, which is Step 1 of our proof. It reports computer checks that uniqueness holds for GL(2,2) and
  GL(3,2), that GL(3,3) has largest size 27, with 1612 largest families through 1 but only 52 Sylow subgroups modulo scalars, that GL(2,q) has largest size q for q = 2, 3, 4, 5, 7, 8, 9, 11, 13, and
  that for n = 2 uniqueness modulo scalars holds for q = 2, 5, 7 and fails for q = 3. It says that the largest size stays open.
- **The bound** q^(n²−n) for all p-singular families is Theorem 15 of the source.
- **The companion Conjecture 16 on permutations** was refuted by [A. Wilms](https://github.com/8xp4jtb47i5h/eventown7-lean) (November 2026, n = 7) and
  [K. Buehler](https://doi.org/10.5281/zenodo.25544673) (December 2026, n = 5, 6 and the size for many further n).

## What this note adds

We did not find these points elsewhere:

1. The case q = 2, where there are no scalars to use: the characterisation fails for every n ≥ 4, and there is a proof for the two true cases. This gives the exact list in Theorem 1, with a formal proof.
2. Theorem 2: for n ≥ 3 the characterisation fails even up to scalar factors, except for GL(3,2), again with a formal proof.
3. A proof of Theorem 3 for every q. The small cases listed above were known by computer.
4. Proposition 4 for all n ≥ 5. For n = 8, 16, 32 and so on it gives largest families in the symmetric group that are not double translates.

We found no earlier proof of these points. Novelty is not established. For n = 2 the statement is about sets of elements of PGL(2,q), acting on the projective line, any two of which agree in exactly one point. Such sets
may have been studied under another name. For arbitrary permutations of the projective line the bound q of Theorem 3 does not hold: for q = 5 there are 10 permutations of its 6 points any two of which agree in exactly one point.

## Limits of the search

The search was made on 25 December 2026 and was automated. Our first search missed the refutation of 4 December. A second search of GitHub, for the phrase "p-singular families", found it. We searched
arXiv, Crossref, Zenodo and GitHub for the title, the author, the arXiv number and the terms "p-singular" and "eventown", and the text of three arXiv papers that cite the source
([2609.21645](https://arxiv.org/abs/2609.21645), [2610.21636](https://arxiv.org/abs/2610.21636), [2606.03613](https://arxiv.org/abs/2606.03613)). MathSciNet, zbMATH, Google Scholar and MathOverflow were not searched. We have not contacted
the authors.
