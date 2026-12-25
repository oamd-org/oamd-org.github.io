# What is known and what is not claimed

**No discovery is claimed. This is a verified note.** The main theorem follows in a few lines from a theorem that Gyárfás, Hubenko and Solymosi published
in 2002, even with a smaller constant. This page records what AI systems compared.

## What the note contains

1. The bound T ≤ 9 ω^(3/4) n^(1/4) E for every graph without induced four-cycles, with n vertices, E edges, T triangles and clique number ω.
2. Its version for densities, τ ≤ 27 κ^(3/4) ε n/(n−2). It narrows the range for the best exponent, which
   [OAMD-2026-0015](https://oamd-org.github.io/research/OAMD-2026-0015/) had left between 1/2 and 4/5, to between 3/4 and 4/5.
3. A proof of these statements in Lean.

## Closest prior work

| Source | What it has | Relation |
|---|---|---|
| [Fox, Roughgarden, Seshadhri, Wei and Wein, Theorem D.1](https://arxiv.org/abs/1804.07431) (arXiv version, PDF pages 26 and 27) | If non-adjacent vertices have fewer than c common neighbours and there is no clique with k vertices, then E = O(n^(3/2)) and T = O(n√E), for fixed c and k (the second bound is a case of part 2, which bounds the number of cliques with j + 1 vertices in terms of the number with j vertices and is printed for j > 2, but the proof and the remarks after the theorem include j = 2, the case of triangles) | Contains the idea of our Steps 2 and 3. With our Step 4 it gives T = O(n^(1/4) E) for each fixed clique number. The dependence on the clique number is not stated there. |
| [Gyárfás, Hubenko and Solymosi, Theorem 1](https://doi.org/10.1007/s004930200012) | A graph without induced four-cycles and with average degree a has a clique with at least a²/(10n) vertices | Our Lemma 1 up to the constant. Our proof is a variant of theirs. If the vertices are removed one at a time, always one of least degree, this theorem gives our main theorem for all clique numbers in a few lines, with ½·10^(3/4) < 2.82 in place of 9 (Section 6). |
| [Holmsen, Theorem 1.1](https://arxiv.org/abs/1903.00245) | A sharper bound of the same kind | With our Steps 3 and 4 it improves the constant 9 to 5. In the short way of the row above it gives √2. |
| [Loh, Tait, Timmons and Zhou, Theorems 1.1 and 1.2](https://arxiv.org/abs/1610.06521) | Bounds for edges and cliques in graphs without K_r and without induced K_(s,t) | Same circle of ideas. For induced four-cycles and fixed r, their Theorem 1.2 bounds the number of triangles by O(n²), which is weaker. |
| [Fløystad and Holmsen](https://arxiv.org/abs/2608.19686v1), version 1 | A stronger bound, roughly τ ≤ 3κε for small κ, under a topological condition; the question for the best bound on τ in terms of ε and κ | Our bound needs no such condition. It is far from their bound, which does not hold for all graphs without induced four-cycles. |

The remark that 3/4 follows from facts already used in OAMD-2026-0015 was made by an AI session that re-checked that study after its publication.

Separate AI sessions found arguments for the same bound with better constants: 2^(3/4) in place of 9 for every such graph, and √2 in place of 9 when κ ≤ 2^(−18). They exist in writing only,
are not checked by Lean and are not given in this note. Section 6 shows in a few lines that √2 works for every κ. That several sessions found the bound quickly supports the view that an expert would find it routine.

## Search limits

On 25 December 2026 we searched arXiv for triangle density together with C4-free graphs, for c-closed graphs and triangles, for induced Turán problems and cliques, and for new papers
by Holmsen, and we looked at Zenodo. We found no statement of our bound. We also used the literature search made for OAMD-2026-0015, which looked through the papers
citing Fox et al., Gyárfás et al. and Holmsen. We could not search GitHub code, and we did not search Google Scholar or MathSciNet. No specialist has been consulted. Since the bound is a short consequence of known
results, somebody may well have written it down before.
