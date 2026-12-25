# What might be new here?

This is a note. No discovery is claimed, and novelty is not established. This page records what was compared, by AI systems only.

## Closest prior work

* [Fløystad and Holmsen, arXiv:2608.19686v1](https://arxiv.org/abs/2608.19686v1) (20 August 2026) is the source of inequality (1), which is (6) there.
  Their Theorem 2 proves it for graphs without an induced four-cycle whose clique complex is 2-Leray, a topological condition. After Lemma 21 they
  say that they do not know whether the bound survives adding universal vertices. They mean graphs without an induced four-cycle.
* The study OAMD-2026-0004 in this collection answers that question. It also treats arbitrary graphs. In the notation of the
  derivation it proves that (1), once true, stays true if $4m\ge h^2$, that (1) holds for all large $r$ if
  $4m>h^2$ or if $4m=h^2$ and $b=0$, and that it fails for all large $r$ if $4m<h^2$.

## What this study adds

1. The set $R$ of repairing numbers has no gaps, for every graph that is not complete (Theorem 1).
2. In the case $4m=h^2$ with $b>0$, an exact condition for (1) to hold for all large $r$. If the condition fails, $R$ is empty (Theorem 2 and Theorem 3, Part 2).
3. Two explicit graphs: one with $4m=h^2$ and empty $R$, and one with $R=\{9,\dots,16\}$ (Theorem 4).

Nothing here improves the answer to the question of Fløystad and Holmsen. For their graphs $4m>h^2$ unless the graph is complete.

## Why this is a note

The three counts and the threshold for $b$ are already in the source, as a codimension, two Betti numbers and inequality (27).
Its Section 4 uses the point $(\frac12\ell^2,\frac12\ell^3)$ with $\ell=h/n$. To leading order this is $m=h^2/4$ and $b=h^3/12$, the critical values in Theorem 2.
OAMD-2026-0004 showed that the counts do not change when universal vertices are added. After that, everything follows from the signs of the coefficients of one polynomial of
degree four. Descartes' rule of signs is classical. An expert would find the argument routine. The interest lies in the outcome: a bound can
become true and then false again as universal vertices are added.

## Search and its limits

On 25 December 2026 we searched DataCite and Crossref for the title, the authors and the arXiv number of the source, and for combinations of
triangle density, clique number, universal vertex and join. DataCite listed only the source itself. Semantic Scholar listed no paper that cites it. In public
code on GitHub the arXiv number occurs in lists of papers and of open problems. We looked at two such lists in one project. They repeat the
question and give no answer. OpenAlex refused our requests, and part of the GitHub search was cut off by a rate limit. We did not search Zenodo's or arXiv's own search pages.
A separate AI review on the same day also searched zbMATH, the alphaXiv page of the source, and titles or file names in several public collections of
AI-generated mathematics. It found no earlier statement. It could not run a general web search.
Recent work, unindexed work and results in a different language may have been missed. No specialist has been consulted.
