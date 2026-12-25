# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| Definitions: p-singular family, largest family, double translate (Section 1) | [OAMD.SylowTwist.IsFamily](lean/Main.lean#L38) (line 38), [OAMD.SylowTwist.IsExtremal](lean/Main.lean#L42) (line 42), [OAMD.SylowTwist.IsDoubleTranslate](lean/Main.lean#L46) (line 46) |
| The characterisation for one group: the largest families are exactly the double translates (Section 1) | [OAMD.SylowTwist.SylowExtremal](lean/Main.lean#L50) (line 50) |
| A family with as many members as a Sylow subgroup that is not a double translate (Section 3) | [OAMD.SylowTwist.HasTwist](lean/Main.lean#L55) (line 55) |
| Sylow up to scalars; the characterisation up to scalars; a family that is not Sylow up to scalars (Section 3) | [OAMD.SylowTwist.Rescales](lean/Main.lean#L653) (line 653), [OAMD.SylowTwist.ScalarSylowExtremal](lean/Main.lean#L659) (line 659), [OAMD.SylowTwist.HasScalarTwist](lean/Main.lean#L663) (line 663) |
| **Theorem 1**, the exact list of cases | [OAMD.SylowTwist.sylowExtremal_GL_iff](lean/Main.lean#L1273) (line 1273) |
| **Theorem 1**, the family in every other case | [OAMD.SylowTwist.hasTwist_GL](lean/Main.lean#L1262) (line 1262) |
| **Theorem 2** | [OAMD.SylowTwist.hasScalarTwist_GL](lean/Main.lean#L1291) (line 1291) |
| For n ≥ 3 the characterisation up to scalars is true exactly for q = 2, n = 3 (table in Section 3) | [OAMD.SylowTwist.scalarSylowExtremal_GL_iff](lean/Main.lean#L1302) (line 1302) |
| **Proposition 4** | [OAMD.SylowTwist.hasTwist_perm](lean/Main.lean#L1377) (line 1377) |
| The upper unitriangular matrices form a Sylow p-subgroup, and its order (Section 1) | [OAMD.SylowTwist.unitri](lean/Main.lean#L388) (line 388), [OAMD.SylowTwist.card_unitri](lean/Main.lean#L418) (line 418), [OAMD.SylowTwist.sylowU](lean/Main.lean#L479) (line 479), [OAMD.SylowTwist.card_sylow](lean/Main.lean#L486) (line 486) |
| The order of GL(n,q), used for the previous row | [OAMD.SylowTwist.card_gl](lean/Main.lean#L382) (line 382) |
| Lemma 1(a) | [OAMD.SylowTwist.translate_family](lean/Main.lean#L82) (line 82), [OAMD.SylowTwist.translate_card](lean/Main.lean#L69) (line 69) |
| Lemma 1(b) | [OAMD.SylowTwist.translate_one](lean/Main.lean#L95) (line 95) |
| Lemma 1(c), and the same for the version up to scalars | [OAMD.SylowTwist.HasTwist.not_sylowExtremal](lean/Main.lean#L126) (line 126), [OAMD.SylowTwist.HasScalarTwist.not_scalarSylowExtremal](lean/Main.lean#L851) (line 851) |
| Step 1, for a central element z ≠ 1 of order prime to p in any finite group whose order is divisible by p, and for scalar matrices | [OAMD.SylowTwist.hasTwist_of_central](lean/Main.lean#L138) (line 138), [OAMD.SylowTwist.hasTwist_of_three_le](lean/Main.lean#L621) (line 621) |
| Step 2, the group L and the map c | [OAMD.SylowTwist.flagStab](lean/Main.lean#L495) (line 495), [OAMD.SylowTwist.corner](lean/Main.lean#L528) (line 528) |
| Step 3, in an abstract form that also gives Proposition 4, and for matrices | [OAMD.SylowTwist.hasTwist_of_block](lean/Main.lean#L213) (line 213), [OAMD.SylowTwist.hasTwist_of_four_le](lean/Main.lean#L559) (line 559) |
| Step 4, in an abstract form, and for matrices | [OAMD.SylowTwist.rightTwist_family](lean/Main.lean#L283) (line 283), [OAMD.SylowTwist.hasScalarTwist_of_three_le](lean/Main.lean#L699) (line 699) |
| Section 7, reduction to families that contain 1 | [OAMD.SylowTwist.sylowExtremal_of_bound](lean/Main.lean#L1010) (line 1010) |
| Step 5 | [OAMD.SylowTwist.bound2](lean/Main.lean#L1205) (line 1205) |
| Step 6 | [OAMD.SylowTwist.trace_of_even](lean/Main.lean#L1130) (line 1130) |
| Steps 7 and 8: coset bound, finite search, closure under multiplication | [OAMD.SylowTwist.M3.search_ok](lean/Main.lean#L917) (line 917), [OAMD.SylowTwist.M3.core](lean/Main.lean#L948) (line 948), [OAMD.SylowTwist.bound3](lean/Main.lean#L1145) (line 1145) |

## How to read the formal statements

- `K` is any finite field of characteristic `p`, and q is `Fintype.card K`. `GL (Fin n) K` is Mathlib's group of invertible matrices, and `Sylow p G` is its type of Sylow p-subgroups.
- A family is a finite set of group elements. `IsFamily` asks that p divides the order of g h⁻¹ for any two distinct members. The empty set and single elements are families, as in the paper.
- `SylowExtremal p G` says: for every finite set F, F is a family of largest size if and only if it is a set a P b. `sylowExtremal_GL_iff` says for which n ≥ 2 and K this holds. It is not trivially
  true or false: `sylowExtremal_GL_iff` gives both answers, depending on n and q.
- In `HasTwist` and `HasScalarTwist` the size of the family is compared with the size of every Sylow p-subgroup. The families are therefore as large as Sylow subgroups, whether or not these are largest.
- `Rescales p F` says that nonzero scalars c(g) exist such that the set of all c(g) g with g in F is a double translate. `ScalarSylowExtremal` quantifies over p-singular families F only.
  Without this restriction it would fail for a trivial reason, because two proportional matrices can be scaled to the same matrix.
- `card_sylow` gives the order as q to the power 0 + 1 + … + (n−1). `lean/Audit.lean` turns the exponent into n(n−1)/2.
- `lean/Audit.lean` restates Theorems 1 and 2, the version up to scalars, the order of the Sylow subgroups and Proposition 4 in Mathlib's terms, without the definitions of this study, and derives them from
  the declarations above.

## What Lean does not check

- That the formal definitions match the wording of the source. AI systems compared them by reading both. No human has.
- Theorem 3 and all of Section 8: the largest size q and the families of that size for n = 2, and the counts for q = 3. They are written proofs. `tests/check.py` confirms them for q = 2, 3, 5, 7.
- Lemma 2 for a general matrix, and the remark after it that rescaling keeps families and their size. The case that Step 1 uses, a central element of order prime to p times a nontrivial element of a Sylow p-subgroup, is
  proved inside `hasTwist_of_central`.
- The number 21 of largest families through 1 in Step 8. `tests/check.py` confirms it.
- The entries "up to scalars" for n = 2 in the table of Section 3.
- The two examples in Section 4 as separate statements. The same program checks the first one and the 64 matrices of the second.
- The remark on symmetric groups whose degree is a power of 2 at the end of Section 9. It uses a theorem of the source.
- Section 10: the largest size for GL(4,2), which uses the same theorem, and for GL(3,3), which is a computer search (`tests/search.cpp`).
- Novelty, credit and the text itself.
