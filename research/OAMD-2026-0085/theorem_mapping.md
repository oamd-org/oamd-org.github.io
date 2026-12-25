# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| op(F), the number of odd pairs (Section 1) | [OAMD.Oddtown.pairs](lean/Main.lean#L419) (line 419), [OAMD.Oddtown.op](lean/Main.lean#L424) (line 424) |
| **Theorem A**, for every finite ground set | [OAMD.Oddtown.five_le_op](lean/Main.lean#L460) (line 460) |
| **Theorem B**, with n as large as we like | [OAMD.Oddtown.three_odd_pairs_large](lean/Main.lean#L845) (line 845) |
| **Corollary**, for odd k: five odd pairs are forced for every n if and only if k ≡ 1 (mod 4) | [OAMD.Oddtown.uniform_iff](lean/Main.lean#L771) (line 771) |
| The question as printed in the source, with 4 for k = 3 and 5 for larger odd k: the answer is yes if and only if k ≡ 1 (mod 4) | [printed_question](lean/Audit.lean#L16) (line 16) |
| The corollary, Theorem B, the six triples and Theorem A, restated with op(F) written out | [question](lean/Audit.lean#L7) (line 7), [three](lean/Audit.lean#L35) (line 35), [six_triples](lean/Audit.lean#L42) (line 42), [five](lean/Audit.lean#L48) (line 48) |
| Section 3, the six triples in [5] | [OAMD.Oddtown.small](lean/Main.lean#L748) (line 748), [OAMD.Oddtown.small_spec](lean/Main.lean#L750) (line 750) |
| Section 4, the sets of types 1 to 5, their sizes and number | [OAMD.Oddtown.st](lean/Main.lean#L632) (line 632), [OAMD.Oddtown.fam](lean/Main.lean#L709) (line 709), [OAMD.Oddtown.st_card](lean/Main.lean#L652) (line 652), [OAMD.Oddtown.fam_card](lean/Main.lean#L718) (line 718) |
| Section 4: all intersections are smaller than k, and only two sets of type 1 can have an odd intersection | [OAMD.Oddtown.st_inter](lean/Main.lean#L666) (line 666) |
| Section 4, exactly three odd pairs | [OAMD.Oddtown.op_fam](lean/Main.lean#L728) (line 728) |
| Section 4, larger n | [OAMD.Oddtown.addBlock](lean/Main.lean#L786) (line 786), [OAMD.Oddtown.addBlock_spec](lean/Main.lean#L790) (line 790) |
| Section 5, equation (1) | [OAMD.Oddtown.card_symm](lean/Main.lean#L84) (line 84) |
| Section 5, orthogonal families | [OAMD.Oddtown.Orth](lean/Main.lean#L105) (line 105) |
| Step 1, equation (2) | [OAMD.Oddtown.gauss_base](lean/Main.lean#L153) (line 153), [OAMD.Oddtown.gauss](lean/Main.lean#L171) (line 171) |
| Step 2, equation (3) and its two consequences | [OAMD.Oddtown.count](lean/Main.lean#L202) (line 202), [OAMD.Oddtown.card_le](lean/Main.lean#L263) (line 263), [OAMD.Oddtown.perp_eq_empty](lean/Main.lean#L270) (line 270) |
| Step 3, one more set, and the completion | [OAMD.Oddtown.exists_next](lean/Main.lean#L301) (line 301), [OAMD.Oddtown.extend](lean/Main.lean#L334) (line 334) |
| Step 4 | [OAMD.Oddtown.comb](lean/Main.lean#L351) (line 351), [OAMD.Oddtown.heavy](lean/Main.lean#L379) (line 379) |
| Step 5, removing one set from each odd pair | [OAMD.Oddtown.cover](lean/Main.lean#L437) (line 437) |

The restatements in `lean/Audit.lean` use only notions of Mathlib. There op(F) is the number of two-element subfamilies P of F that contain two different sets A and B with |A ∩ B| odd.
For k = 1 the statement `question` holds for a trivial reason: n points have only n subsets of size 1.

## What Lean does not check

- Theorem C (three odd pairs for k ≡ 3 (mod 4) only if there are n + 1 sets and n ≡ 1 (mod 4)). It has a written proof, which uses O'Neill's bound op(F) ≥ 3, quoted from the source.
- The least values 5 and 3 in the corollary. They use O'Neill's bound op(F) ≥ 3, quoted from the source, and O'Neill's family with five odd pairs, checked in the text and by `tests/check.py`.
- The example with five singletons and the whole set, and the example after Step 5.
- The numbers from the exhaustive search in Section 9. They come from `tests/check.py`.
- That the formal definitions match the wording of the source. AI systems compared them with the source. No human has.
- Novelty, credit and the text itself.
