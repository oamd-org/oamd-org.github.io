# What is known and what may be new

**The candidate contribution.** A complete classification of the finite graphs for which the sets of two-state overlaps defined in Chapter 7 of
[arXiv:2511.16785v1](https://arxiv.org/abs/2511.16785v1) are convex:

- the set for incoherent states is convex, and equal to the event graph polytope, exactly when every edge has an endpoint of degree one (Theorem 1),
- the set for all states, and the set for pure states, is convex exactly when the graph has no $K_4$ minor (Theorem 2).

This shows that Conjectures 7.22, 7.23 and 7.39 and Corollary 7.15 there are false as stated, and it answers the first open problem on p. 200 in the negative.
We found no earlier proof. Novelty is not established.

## Closest earlier work

- **[arXiv:2604.18833v3](https://arxiv.org/abs/2604.18833v3)** (R. Wagner, 18 December 2026). It proves convexity for positive operators without the trace condition. For
  normalised states it proves only that many of the sets are star-shaped. It gives a set of incoherent values that is not convex, for a list that includes
  $\operatorname{Tr}(\rho^2)$. The point $(1,\tfrac12,1)$ used there is the same as in our path example. It also says that sets of quantum
  values need not be convex in general. For lists without repeated states, which include event graphs, it says that the polytope is what incoherent states give when shared randomness is allowed. It does not
  say whether the sets for event graphs are convex, and we found no mention of the error in Corollary 7.15 there.
- **[arXiv:2404.16107v1](https://arxiv.org/abs/2404.16107v1)**, Lemma 6 and Theorem 7. Pure states are optimal for linear functions on $Q(G)$. The proof contains our first inclusion in Section 5, Step 1.
- **Two descriptions of $C(G)$ that differ from Theorem 1.** The same paper says on p. 2 that, for any event graph, the edge weights "realizable by some set-incoherent ensemble" form the polytope $C(G)$.
  [arXiv:2605.07405v1](https://arxiv.org/abs/2605.07405v1) (R. Wagner and E. F. Galvão, May 2026) says on p. 2 that the polytope "corresponds to the points realized by sets of jointly diagonalizable normalized states",
  and gives the triangle as an example. As worded, for one fixed state at each vertex, this does not agree with Theorem 1. For the triangle, the point $r_{12}=r_{13}=\tfrac23$, $r_{23}=\tfrac13$ is in the polytope and is not realised
  by incoherent states. With shared randomness the description is correct, but we found no mention of shared randomness in these two papers. Version 3 of arXiv:2604.18833 mentions it on p. 3.
- **[arXiv:1902.11039](https://arxiv.org/abs/1902.11039)** (Galvão and Brod, 2020). The exact region for three pure states.
- **Matrix completion.** Laurent (1997) characterised the real positive semidefinite completion problem on graphs without a $K_4$ minor by angle conditions on cycles. We know the theorem
  through [arXiv:1203.6602](https://arxiv.org/abs/1203.6602), Proposition 2.1. Corollary 4 is close to it and can be derived from it. We do not present Corollary 4 as new mathematics.
  [arXiv:1204.0734](https://arxiv.org/abs/1204.0734), Theorem 1, contains the fact that three dimensions are enough exactly for these graphs.
- **Graph theory.** That graphs without a $K_4$ minor are partial 2-trees is classical.

## A part that is known

Galvão and Brod asked whether repeated use of the three-state bounds is optimal. Our Theorem 3 gives a negative answer, but this was not new when we found it:
[issue 23699](https://github.com/the-omega-institute/trureturing/issues/23699) of the repository the-omega-institute/trureturing and [pull request 23780](https://github.com/the-omega-institute/trureturing/pull/23780)
answered it on 29 October 2026 with another example of four states, in which the missing overlap must be $\tfrac14$ while the bounds allow $0$ to $\tfrac12$. They report a Lean proof. A second formal proof is in a
[repository of the account lean4human](https://github.com/lean4human/L4H-20261209-180333-7671-GalvaoBrodOverlapIntervalPropagation) (9 December 2026). We have not run either proof. Neither text treats convexity or graph minors. But the first example already excludes the average in our Section 3 for pure states: after renaming, it says that $ab=bc=cd=\tfrac12$ and $ad=bd=0$ force $ac=\tfrac14$, and the average has $ac=0$. What it does not say is that this point is an average of two possible lists, so that $Q(K_4)|_{\rm pure}$ is not convex.

## What an expert would find routine

The proofs are short. The proof of Theorem 3 is a trace estimate, the example on four states is simple once one looks for it, and the positive half of Theorem 2 glues triangles along edges, as in matrix completion.

## Limits of the search

The search was made on 25 December 2026 and was automated.

- It covered web searches, arXiv, GitHub repositories and issues (for the arXiv numbers 2511.16785, 2604.18833 and 1902.11039 and for key terms), and Zenodo (for the first of these numbers and for key terms).
- On that day the arXiv listed only version 1 of the thesis.
- We searched the text of the later papers on Bargmann invariants that we found. Citation lists were not available to us in full, and zbMATH and Google Scholar were not searched.
- Laurent (1997), Grone et al. (1984), Barrett et al. (1993), Duffin (1965) and Wald and Colbourn (1983) were not opened. We checked their bibliographic data and know the results through the papers named above.
- We have not contacted the author of the thesis. The acknowledgements of arXiv:2604.18833v3 mention a discussion of "a subtle aspect of the relation between Bargmann polytopes and incoherent realizations", so the failure for incoherent
  states may be known to specialists.
