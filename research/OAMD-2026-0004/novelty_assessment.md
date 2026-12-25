# What might be new here?

Novelty is not established. This page records what was compared, by AI systems only.

## Closest prior work

[Fløystad and Holmsen, arXiv:2608.19686v1](https://arxiv.org/abs/2608.19686v1) (20 August 2026) is
the source of the bound and of the question. On 25 December 2026 arXiv listed no later version. We
read these parts of version 1.

* **Inequality (6).** The upper bound for the triangle density in terms of edge density and clique
  number. Our (1) is the same inequality. Their Theorem 2 proves it for graphs without an induced four-cycle whose clique complex is 2-Leray, which means that no induced subcomplex has homology in dimension two or higher, with
  coefficients in a fixed field.
* **Question 4.** Does (6) hold for every graph without an induced four-cycle? This study does
  not decide it. The companion study OAMD-2026-0015 answers it in the negative.
* **Theorem 20.** The bound survives when new vertices are attached to one clique and to nothing else.
* **The paragraph after Lemma 21.** The authors say that they do not know whether (6) survives
  gluing along a clique with an arbitrary graph without induced four-cycles, or the
  addition of universal vertices. We answer the second of these, not the first.

## What was already covered

If the clique complex of $G$ is 2-Leray, it stays so after a universal vertex is added. Every
induced subcomplex is then either an old one or a cone. A universal vertex also creates no induced four-cycle. So Theorem 2 of the source gives the weak inequality at once when $G$ has no induced four-cycle and its clique complex is 2-Leray. The source does not state this deduction, though it uses
joins of this kind as examples after Proposition 19. Credit for the 2-Leray case belongs to
Fløystad and Holmsen. Theorem 20 reaches universal vertices only when $G$ is complete.

In Theorem 1, only two things can therefore be new: the case of graphs that are not 2-Leray, such as
the graph of the icosahedron, and the strict inequality.

## The candidate contribution

1. Preservation of (6) under universal vertices when the clique complex is not 2-Leray
   (Theorem 1). The proof does not distinguish the two cases.
2. Strict inequality after the addition, for every noncomplete graph in Theorem 1.
3. The characterisation for arbitrary graphs through $4m\ge(n-\omega)^2$, and an explicit number of
   universal vertices after which the bound holds (Theorem 2 and Corollary 3).

The proof is elementary. Since (6) can fail, by the companion study OAMD-2026-0015, the assumption
of (6) in Theorem 1 is a real restriction. Corollary 3 applies to the violating graphs too: enough
universal vertices repair the bound.

## The missing-edge lemma

We do not present $4m\ge h(h+2)$ as a discovery. It combines a familiar observation, that the common
neighbours of two nonadjacent vertices form a clique, with a short induction.
[Holmsen, Section 2](https://arxiv.org/abs/1903.00245) counts missing edges along a largest family
of disjoint missing edges. Applied to a whole graph, that count gives $m\ge\binom{\mu+1}2$ with
$2\mu\ge h$, which is of order $h^2/8$. We found no earlier statement of the lemma, but it may be known,
perhaps in the language of complements, where it concerns graphs with no two edges forming an
induced matching.

For 2-Leray graphs with an edge and no induced four-cycle, Proposition 19 of Fløystad and Holmsen with $g=4$ states an estimate
that reads $4m\ge(h+1)(h+2)$ in our notation. This is stronger where it applies. As printed in
version 1, the first inequality of (28) needs a further condition for small $h$. The path on three vertices
meets the stated hypotheses, with $n=3$, $\omega=2$ and one missing edge. The left side of (28)
is then $\frac13$ and the middle term is $\frac12$. The clique bound (29) that the
authors draw from (28) appears to be unaffected. Nothing in this study uses Proposition 19.

Since $4m\le2(1-\varepsilon)n^2$, the lemma gives $\kappa\ge1-\sqrt{2(1-\varepsilon)}$ for every graph
without an induced four-cycle. Fløystad and Holmsen state this bound, (29) with $g=4$, for the 2-Leray graphs among them. It is larger than Holmsen's general bound ([Theorem 1.1](https://arxiv.org/abs/1903.00245), quoted as (2) in the source)
when $4\sqrt2-5<\varepsilon<1$, where $4\sqrt2-5\approx0.657$. This deduction from the lemma is a written argument that Lean
does not check. A short
search found no earlier statement for all such graphs, but it may be known.

## Search limits

Web and arXiv searches on 20 and 25 December 2026 used the title, authors and arXiv number of the
source, the terms universal vertex, join and triangle density, and the complementary language of
vertex covers. A separate AI review on 25 December looked for earlier results, for papers citing the
source, and through related work on Leray complexes and on large cliques. None of these searches found
another answer to the question. Recent or unindexed work and results in
different terminology may have been missed. No specialist has been consulted.
