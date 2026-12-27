# What is known and what is not claimed

**No discovery is claimed. This is a verified note.** The main theorem follows in a few lines from a theorem that Gyárfás, Hubenko and Solymosi published
in 2002, even with a smaller constant. This page records what AI systems compared.

## What the note contains

1. The bound T ≤ 9 ω^(3/4) n^(1/4) E for every graph without induced four-cycles, with n vertices, E edges, T triangles and clique number ω.
2. For the same graphs with n ≥ 3, the density bound τ ≤ 27 κ^(3/4) ε n/(n−2). Here ε and τ are the fractions of pairs and triples that form edges and triangles respectively, and κ = ω/n.
3. Lean proofs of both bounds and of τ ≤ 81 κ^(3/4) ε for n ≥ 3. Thus 3/4 is admissible.

For which real exponents α does τ ≤ C κ^α ε hold for all such graphs with n ≥ 3 and a single constant C?
[OAMD-2026-0015](https://oamd-org.github.io/research/OAMD-2026-0015/) showed that 1/2 works and excluded every exponent above 4/5.
This note narrows the interval for the supremum to [3/4, 4/5]. The exclusion above 4/5 comes from Corollary 3 of that earlier study and is outside the Lean proof here.

## Closest prior work

| Source | What it has | Relation |
|---|---|---|
| [Fox, Roughgarden, Seshadhri, Wei and Wein, Theorem D.1](https://arxiv.org/abs/1804.07431v1) (printed pages 26–27, PDF pages 27–28) | If non-adjacent vertices have fewer than c common neighbours and there is no clique with k vertices, then E = O(n^(3/2)) and T = O(n√E), for fixed c and k (the second bound is a case of part 2, which bounds the number of cliques with j + 1 vertices in terms of the number with j vertices and is printed for j > 2, but the proof and the remarks after the theorem include j = 2, the case of triangles) | Contains the idea of our Steps 2 and 3. For each fixed positive integer r and graphs without induced four-cycles with ω ≤ r, part 1 gives T = O_r(n^(1/4) E) by the deletion argument in Section 6. The cited bound leaves the constant unspecified. |
| [Gyárfás, Hubenko and Solymosi, Theorem 1](https://doi.org/10.1007/s004930200012) | A graph without induced four-cycles and with average degree a has a clique with at least a²/(10n) vertices | Our Lemma 1 up to the constant. Their proof on pages 271–272 already uses the clique cover in Step 1. If the vertices are removed one at a time, always one of least degree, this theorem gives our main theorem for all clique numbers in a few lines, with ½·10^(3/4) < 2.82 in place of 9 (Section 6). |
| [Gyárfás and Sárközy, Theorem 2](https://arxiv.org/abs/1509.05857v1) | For minimum degree δ in a nonempty graph without induced four-cycles, ω ≥ δ²/(2n + δ) | The proof on page 5 adapts the argument of Gyárfás, Hubenko and Solymosi. Both count unordered pairs in a maximum independent set of size a to cover the graph by at most a(a+1)/2 cliques. Step 1 uses the weaker bound a². |
| [Holmsen, Theorem 1.1](https://arxiv.org/abs/1903.00245) | A sharper relation between edge density and clique number for graphs without induced four-cycles | With our Steps 3 and 4 it improves the constant 9 to 5. By the same deletion argument as for Gyárfás, Hubenko and Solymosi it gives √2. |
| [Loh, Tait, Timmons and Zhou, Theorems 1.1 and 1.2](https://arxiv.org/abs/1610.06521v4) | Bounds for edges and cliques in graphs without K_r and without induced K_(s,t) | For fixed r, exclude a clique of size r+1 and an induced four-cycle. Theorem 1.2 gives T = O_r(n²) directly. Theorem 1.1 gives the edge estimate on every induced subgraph and hence T = O_r(n^(1/4) E) by deletion. Equation (7) also gives the cover used in Step 1. |
| [Fløystad and Holmsen](https://arxiv.org/abs/2608.19686v1), version 1 | A stronger bound, roughly τ ≤ 3κε for small κ, under a topological condition; the question for the best bound on τ in terms of ε and κ | Our bound needs no such condition. It is far from their bound, which does not hold for all graphs without induced four-cycles. |

The remark that 3/4 follows from facts already used in OAMD-2026-0015 was made by an AI session that re-checked that study after its publication.

Separate AI sessions found arguments for the same bound with better constants: 2^(3/4) in place of 9 for every such graph, and √2 in place of 9 when κ ≤ 2^(−18). They exist in writing only,
are not checked by Lean and are not given in this note. Section 6 shows in a few lines that √2 works for every κ. That several sessions found the bound quickly supports the view that an expert would find it routine.

## Search limits

On 25 December 2026 the literature reviewer searched arXiv and Zenodo metadata through DataCite for work on triangles, cliques, four-cycles and induced Turán problems. The original study also records a search for new papers by Holmsen. The arXiv and Zenodo search interfaces were unavailable. Web searches also covered triangles in c-closed graphs. We found no statement of our bound. We also used the literature search made for OAMD-2026-0015, which examined OpenAlex lists of papers citing Fox et al., Gyárfás et al. and Holmsen. A separate OpenCitations search for the Fox paper returned 29 records, of which five titles remained unresolved. We could not search GitHub code, and we did not search Google Scholar or MathSciNet. No specialist has been consulted. Since the bound is a short consequence of known
results, somebody may well have written it down before.
