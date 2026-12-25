# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it. All names are in the namespace `UnivFree` of [lean/Main.lean](lean/Main.lean).

| Claim in the paper | Lean declaration |
|---|---|
| Arrangement freeness (3.5) and universal freeness (Section 1) | [UnivFree.FreeFor](lean/Main.lean#L303) (line 303), [UnivFree.UniversallyFree](lean/Main.lean#L309) (line 309) |
| Set form (UF) of universal freeness, and its agreement with the arrangement form (Section 1) | [UnivFree.UF](lean/Main.lean#L34) (line 34), [UnivFree.universallyFree_iff](lean/Main.lean#L403) (line 403) |
| Condition (T) (Section 2.2) | [UnivFree.Ultra](lean/Main.lean#L39) (line 39) |
| Lemma 1 (distributivity) | [UnivFree.lcm_gcd_distrib](lean/Main.lean#L45) (line 45), [UnivFree.lcm_finset_gcd](lean/Main.lean#L66) (line 66) |
| Lemma 2 (chains), the direction from (T) to divisibility | [UnivFree.chain](lean/Main.lean#L155) (line 155) |
| Theorem 1, (UF) implies (T) | [UnivFree.ultra_of_uf](lean/Main.lean#L127) (line 127) |
| Theorem 1, (T) implies (UF) | [UnivFree.uf_of_ultra](lean/Main.lean#L163) (line 163) |
| Theorem 1 for the arrangement definition | [UnivFree.universallyFree_iff_triples](lean/Main.lean#L418) (line 418) |
| Theorem 2 (normalised Conjecture 5.5) | [UnivFree.glue_of_uf](lean/Main.lean#L229) (line 229), [UnivFree.uf_of_glue](lean/Main.lean#L196) (line 196), [UnivFree.conjecture_glue](lean/Main.lean#L409) (line 409) |
| Exponent vectors, degree, support (Section 5) | [UnivFree.deg](lean/Main.lean#L432) (line 432), [UnivFree.Supp](lean/Main.lean#L435) (line 435) |
| Primitive binomials, the Graver basis | [UnivFree.Graver](lean/Main.lean#L440) (line 440) |
| Fibre graph and its edges (Section 4.4) | [UnivFree.FibreAdj](lean/Main.lean#L446) (line 446) |
| Universal Markov basis in the fibre-graph form of Lemma 3 | [UnivFree.Markov](lean/Main.lean#L452) (line 452) |
| Lemma 4 (pieces of degree N) | [UnivFree.arith](lean/Main.lean#L582) (line 582), [UnivFree.iterate_piece](lean/Main.lean#L622) (line 622), [UnivFree.claimY](lean/Main.lean#L660) (line 660) |
| Lemma 5(1) (a step inside the proof, not a separate Lean statement) and the projection argument for Case 1 | [UnivFree.proj](lean/Main.lean#L731) (line 731), [UnivFree.inside](lean/Main.lean#L741) (line 741), [UnivFree.graver_markov_aux](lean/Main.lean#L900) (line 900) |
| Lemma 5(2) (a step inside the proof, not a separate Lean statement) and Case 2 of the inclusion Gr_A ⊆ M_A | [UnivFree.cross_case](lean/Main.lean#L814) (line 814) |
| Gr_A ⊆ M_A for universally free A (Theorem A) | [UnivFree.graver_markov_aux](lean/Main.lean#L900) (line 900) |
| M_A ⊆ Gr_A for every A (Section 4.6) | [UnivFree.markov_graver](lean/Main.lean#L971) (line 971) |
| Theorem A, Gr_A = M_A, fibre-graph form | [UnivFree.graver_iff_markov](lean/Main.lean#L1057) (line 1057) |
| Sanity check: x_2^3 − x_3^2 is primitive for {2, 3} | [UnivFree.graver_two_three](lean/Main.lean#L1064) (line 1064) |
| Sanity check: sets with at most two elements are universally free (Theorem 1) | [UnivFree.universallyFree_of_card_le_two](lean/Main.lean#L1109) (line 1109) |

[lean/Audit.lean](lean/Audit.lean) restates `graver_iff_markov` (line 16), the primitivity condition of the sanity check (line 35), `conjecture_glue` (line 43) and `universallyFree_iff_triples` (line 59) with all definitions written out in Mathlib terms.

## What Lean does not check

- The converse direction of Lemma 2, from divisibility at every centre to (T). No later proof uses it.
- Lemma 3: that the fibre-graph condition `Markov` describes the universal Markov basis, the union of all minimal binomial generating sets of the toric ideal. The Lean theorem `graver_iff_markov` is about the fibre-graph form.
- Lemma 5(3), the description of the Graver basis as Gr_B ∪ Gr_C ∪ {cross binomials of degree lcm A}, and the count 170 in Section 3.
- The statement on initial ideals and the equality U_A = C_A in Theorem A.
- The deduction of Conjecture 5.4 from Theorem A, Theorem 3 and the source's Proposition 5.3(b) and (c). These two inclusions are cited, not proved in the paper. Part (c) rests on the source's Theorem 3.17, whose proof uses Proposition 4.5 of García-Marco and Tatakis.
- Theorem 3 (Conjecture 3.15), which uses results of the source and of García-Marco and Tatakis.
- Theorem B (embedding dimension four) and the remark on the five-generator example.
- The scale invariance of universal freeness, used to read "B is universally free" in Conjecture 5.5 as "B/gcd(B) is universally free", and the remark that the printed form can never hold.
- That a set A is the minimal generating set of its semigroup. The Lean theorems hold for every finite set A of positive integers that is itself universally free. For a numerical semigroup, A must be the minimal generating set.
- The numerical checks in `tests/`.
