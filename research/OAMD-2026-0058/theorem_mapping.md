# Theorem mapping

All names are in `lean/Main.lean` (namespace `EBLift`); the audit restatements are in `lean/Audit.lean`.

| Claim in the text | Lean name | Main.lean line | Audit restatement (line) |
|---|---|---|---|
| Theorem A, every finite commutative ring, with Wang's index | `EBLift.ring_hasIdemSub_ind` | 326 | `audit_ring_ind` (25) |
| Theorem A with any exponents $k_M$ such that $M^{k_M}=M^{k_M+1}$ | `EBLift.ring_hasIdemSub` | 266 | `audit_ring` (11) |
| Definition of $\operatorname{Ind}$ as the least $k$ with $M^k=M^{k+1}$ | `EBLift.ind`, `EBLift.ind_spec`, `EBLift.ind_min` | 306, 309, 313 | `audit_ind` (20) |
| Step 3, Wang's lower-bound construction | `EBLift.exists_free_seq` | 436 | `audit_lower` (33) |
| Corollary B (equality case) | `EBLift.corollaryB` | 521 | `audit_corollaryB` (41) |
| Theorem A for $\mathbb Z/n$, product form | `EBLift.zmod_hasIdemSub` | 674 | `audit_zmod` (53) |
| Theorem A for products of rings in which any $k_i$ non-units multiply to $0$ | `EBLift.hasIdemSub_of_hasOneSub` | 628 | — |
| Hypothesis of Theorem A is satisfiable: every sequence of length equal to the order of a finite abelian group has a product-one subsequence | `EBLift.hasOneSub_of_card` | 697 | `audit_nonvacuous` (63) |
| Key step: an element of every $M^{\operatorname{Ind}M}$ is $0$ | `EBLift.eq_zero_of_mem_pow_all` | 219 | — |
| Key step: the unit part $xe+1-e$ agrees with $x$ modulo powers of $M$ when $x\notin M$ | `EBLift.gUnit_sub_mem` | 112 | — |

How the statements read: "every sequence of length $\ell$ over $X$ has a nonempty subsequence with product $1$" (`HasOneSub`) and "... whose product is idempotent" (`HasIdemSub`). A subsequence is a nonempty set of positions. Lean does not define the numbers $I$ and $D$. The inequality $I(R)\le D(\tilde G)$ is the case $\ell=D(\tilde G)$ of Theorem A. Corollary B is read with $L_0=D(U(R))-1$: Lean takes a product-one free sequence of $L_0$ units and does not state $D(U(R))=L_0+1$.

## Claims Lean does NOT check

* Olson's theorem on Davenport constants of $p$-groups, used for Corollary C and Corollary D(1).
* The classical value $D(C_2^3\oplus C_L)=L+3$ for even $L$, used for Corollary D(2),(3). It is cited from Chen and Savchev, Integers 14 (2014) #A23, p. 2, and also follows from Zakarczemny, arXiv:1905.07648, Remark 2.1.1(c),(d).
* The structure of $U(\mathbb Z/n)$, the identity $\sum_M(\operatorname{Ind}M-1)=\Omega(n)-\omega(n)$ for $\mathbb Z/n$, and the reduction of Corollary D to Corollaries B and C.
* The use of Kravitz–Sah, Theorem 1.6, for $2q^2rs$.
* The description of the rings in Corollary C in terms of residue fields.
* The worked example for $n=60$, and the counts of new $n$ below $1000$.
* The computer values $I(\mathbb Z/60)=7$ and $I(\mathbb Z/84)=9$. These come from exhaustive searches that are not part of this edition.
* The product decomposition (F1) used in the written proof. Lean proves Theorem A and the lower bound by a different route that does not need it.
