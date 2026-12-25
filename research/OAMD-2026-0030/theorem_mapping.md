# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| The operator norm for the sup norm, and the joint spectral radius as a limit (Section 1) | [OAMD.PathTight.nrm](lean/Main.lean#L30) (line 30), [OAMD.PathTight.IsJSR](lean/Main.lean#L34) (line 34) |
| A certificate with path length M and rate r, inequality (1) | [OAMD.PathTight.Cert](lean/Main.lean#L42) (line 42) |
| For M = 0 this is a common quadratic certificate, and for M = 1 it is (5.1) of the source with r = 1/γ (Section 1) | [OAMD.PathTight.common_iff](lean/Main.lean#L49) (line 49), [OAMD.PathTight.cert_one_iff](lean/Main.lean#L62) (line 62) |
| Theorem 1, adding the identity | [OAMD.PathTight.transfer](lean/Main.lean#L205) (line 205) |
| The chain of inequalities in Section 4 | [OAMD.PathTight.walk](lean/Main.lean#L98) (line 98) |
| The dual inequalities (3) and the chain for them (remark in Section 4) | [OAMD.PathTight.CertDual](lean/Main.lean#L228) (line 228), [OAMD.PathTight.walk_dual](lean/Main.lean#L234) (line 234) |
| Theorem 2: for every n ≥ 1 one finite set with joint spectral radius one attains the factor for every M ≥ 0 | [OAMD.PathTight.tight](lean/Main.lean#L578) (line 578) |
| The same for M = 1, with the inequalities (5.1) as printed in the source | [OAMD.PathTight.tight_one](lean/Main.lean#L584) (line 584) |
| Theorem 2, version with a Hadamard matrix | [OAMD.PathTight.tight_hadamard](lean/Main.lean#L604) (line 604) |
| Section 5, Step 1: the cube is invariant and the joint spectral radius is one | [OAMD.PathTight.row_list](lean/Main.lean#L306) (line 306), [OAMD.PathTight.jsr_of](lean/Main.lean#L320) (line 320), [OAMD.PathTight.jsr_one](lean/Main.lean#L341) (line 341) |
| Section 5, Step 2: the trace argument | [OAMD.PathTight.lower_core](lean/Main.lean#L158) (line 158), [OAMD.PathTight.lower](lean/Main.lean#L195) (line 195) |
| Section 5, Step 3: the certificate with the rate that is attained | [OAMD.PathTight.G](lean/Main.lean#L348) (line 348), [OAMD.PathTight.psd_of_row](lean/Main.lean#L395) (line 395), [OAMD.PathTight.telescope](lean/Main.lean#L431) (line 431), [OAMD.PathTight.upper](lean/Main.lean#L449) (line 449) |
| The set of all matrices formed from a sign vector and a unit vector, with the identity | [OAMD.PathTight.full](lean/Main.lean#L550) (line 550), [OAMD.PathTight.worst_full](lean/Main.lean#L554) (line 554) |
| The sets of Theorem 2 have no smaller rate for the dual inequalities (3) | [OAMD.PathTight.tight_dual](lean/Main.lean#L596) (line 596) |
| Theorem 3(a), for every M | [OAMD.PathTight.tight_two](lean/Main.lean#L621) (line 621) |
| The pair X, Y alone: every rate above one has a certificate for M = 1 (Section 3) | [OAMD.PathTight.pair_exact](lean/Main.lean#L641) (line 641) |
| Theorem 3(b), lower bound: the pair J, B has joint spectral radius one | [OAMD.PathTight.pair_jsr](lean/Main.lean#L682) (line 682) |
| Theorem 3(b), lower bound: r² ≥ 1.296 for each certificate of the pair J, B with M = 1 | [OAMD.PathTight.pair_lower](lean/Main.lean#L713) (line 713) |

## How to read the formal statements

- A finite set of matrices is given as a list `A : Fin m → Matrix (Fin n) (Fin n) ℝ`. In the version with a Hadamard matrix the index is
  "nothing" for the identity or a number k for the matrix built from row k. Repetitions in the list are allowed and change nothing.
- `IsJSR A ρ` says that the k-th root of the largest norm of a product of k matrices tends to ρ. The norm is the operator norm for the sup
  norm, which is the largest absolute row sum.
- `Cert A M r` has one positive definite matrix for each word of length M. A word of length M + 1 is a function `e` on `Fin (M + 1)`. `Fin.init e`
  drops its last letter, `Fin.tail e` drops its first letter, and `e (Fin.last M)` is the last letter.
- `IsLeast` says that the stated rate has a certificate and that no smaller positive rate has one.
- `lean/Audit.lean` restates the main statements using only notions of Mathlib, and derives them from the declarations above.
  The version with a Hadamard matrix is not restated there.

## What Lean does not check

- **The upper bound c < 2^(1/4) in Theorem 3(b), and so the statement that two real 2 by 2 matrices are not enough for M = 1.** This is a written proof only.
- The inequality (2), a theorem of the source. Lean proves that the examples have ratio exactly n^(1/(2(M+1))). That no set has a larger ratio is the
  theorem of the source.
- For the dual inequalities (3): that the rate is attained, and that (2) and Theorem 3(b) hold for them too. The remark in Section 4 derives this by transposing the matrices. Lean checks only that the sets of Theorem 2 have no smaller rate.
- That the joint spectral radius does not depend on the norm, that it decides stability, and that a certificate with rate r bounds it by r.
- The remark that Theorem 1 does not need quadratic functions.
- The statement in Section 5 that n(n+1)/2 matrices and the identity are enough.
- The two remarks in Section 2 on the pair X, Y without the identity: that the best rate for M = 0 is √2, and that the pair attains the factor for a common quadratic certificate of all products of two matrices.
- The certificate with r² = 1.2961 for the pair J, B and the certificates of Section 6, Step 5. The program `tests/check.py` checks the first one, and the second ones at 1001
  rational values of p, in exact arithmetic. The closed form for the pair J, B is confirmed only numerically.
- The random search for pairs, `tests/pairs.cpp`. It uses floating point numbers.
- Novelty, credit and the text itself.
