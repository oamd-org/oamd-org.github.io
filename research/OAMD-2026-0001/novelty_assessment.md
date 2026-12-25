# What is known and what is not claimed

**No discovery is claimed.** Every ingredient of the proof is standard, and combining them is routine for a specialist. The setting is also our own: we know of no paper that asks for this rate. We publish the result as a note because the upper bound is explicit, the proof is complete and self-contained, and a machine has checked it.

## The standard ingredients

**Comparisons that miss a sequence do not guarantee stability.** [Jungers, Ahmadi, Parrilo and Roozbehani](https://arxiv.org/abs/1608.08311) (version 1, Theorem 3, page 9) prove that quadratic comparisons between modes guarantee stability only if every sequence of modes can be read along the graph of comparisons. For each graph that fails, they build unstable maps from a sequence that cannot be read. In our setting the unreadable sequences are those that contain a mode followed by its successor. So growth along the cycle is what one should expect. Their theorem does not limit the energies and gives no rate. The general framework is due to [Ahmadi, Jungers, Parrilo and Roozbehani](https://arxiv.org/abs/1111.3427v2).

**Maps of rank one.** [Ahmadi and Parrilo](https://www.mit.edu/~parrilo/pubs/files/AhmadiParrilo-Joint%20spectral%20radius%20of%20rank%20one%20matrices%20and%20the%20maximum%20cycle%20mean%20problem.pdf) (Theorem 2.2, pages 731 and 732) show that the growth rate of rank-one matrices is the best average gain over cycles. They note on page 733 that Gurvits and Samorodnitsky stated this earlier and independently, in 2005. We have not read that paper. With this formula, the lower bound takes a few lines.

**Equiangular lines.** [Van Lint and Seidel](https://pure.tue.nl/ws/files/1655945/593474.pdf) (Section 7.6, page 347) give the ten lines in five dimensions. [Fickus and Mixon](https://arxiv.org/abs/1504.00253) (Tables 1 and 3) list the known parameters for which equiangular vectors reach the Welch bound. The bound and its case of equality are stated by [Strohmer and Heath](https://arxiv.org/abs/math/0301135) (Theorem 2.3, page 6).

**The weighted Welch bound.** The inequality that brings in the dimension follows from the standard bound on the trace of a matrix by its rank, for example [Swanepoel](https://arxiv.org/abs/1210.0366v2) (Lemma 41, page 21), after scaling the columns. The same sum appears in [Viswanath, Anantharam and Tse](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1998/ERL-98-6.pdf) (Theorem 5.1, page 16 of the PDF) as a limit on the users of a radio channel.

**Passing to arbitrary sequences.** This step can also be done with cycle means. For modes $i,j$ let $T_{ij}$ be the maximum of $y^TP_jy/(2\max_{s\ne i+1}y^TP_sy)$ over unit vectors $y$. Then $(F_ix)^TP_j(F_ix)\le T_{ij}\,x^TP_ix$, and only the entries $T_{i,i+1}$ can exceed $\frac12$. Steps 3 to 6 of our proof bound the product of $T_{ij}$ along every cycle without repeated modes, and any longer path splits into such cycles and a short rest. This is a written remark. It shows how close the theorem is to known methods.

## What we did not find

We did not find the number $R_n$ in this setting, a growth rate for comparisons that miss a sequence when the energies are bounded, or the matching upper bound for maps that need not have rank one. We also found no paper that uses the Welch bound or equiangular lines to bound the growth of a switched system. The upper bound for all admissible maps may therefore be new. Novelty is not established.

## What the note does not do

Ahmadi, Jungers, Parrilo and Roozbehani [ask on page 20](https://arxiv.org/pdf/1111.3427v2#page=20) whether the known accuracy bounds for graphs along which every sequence can be read are the best possible. This note says nothing about that question. It fixes the range of the energies and uses a graph that misses a sequence.

## Limits of the search

The search was done by AI systems between 19 and 25 December 2026. It used web search, arXiv, OpenAlex and Crossref, mostly by title and keyword. MathSciNet and zbMATH were not searched. We could not open Welch's 1974 paper and cite it through Strohmer and Heath. The theorem may exist under another name, for example in work on signal design or on weighted automata.
