# Theorem correspondence

Line numbers refer to lean/Main.lean. The file lean/Audit.lean writes the main statements out again using Mathlib's notions of graph, tree, connectedness,
degree and distance only. It writes orthonormality as explicit sums and the golden-ratio constants with explicit square roots.

A Laplacian eigenbasis enters the statements as a list of $n$ orthonormal real vectors with their eigenvalues. The first row shows that one exists for every graph.

| Paper | Lean declaration | Scope |
|---|---|---|
| Every graph Laplacian has $n$ orthonormal eigenvectors | [OAMD.CoreEnergy.laplacianBasis](lean/Main.lean#L1870), [OAMD.CoreEnergy.eigenSystem](lean/Main.lean#L1846) | Every finite graph; the second name is the version for real symmetric matrices |
| Average eigenvalue $2-\frac2n$; Theorem 1, $k\le p$, bounds (1) and (2) | [OAMD.CoreEnergy.coreBound](lean/Main.lean#L1624) | Every tree with $n\ge2$, every core, every orthonormal eigenbasis; (2) under $n\ge6$ |
| Theorem 1, bound (3) | [OAMD.CoreEnergy.weakBound](lean/Main.lean#L1920) | The same for every $n$ |
| Theorem 2, additive term | [OAMD.CoreEnergy.sharpTree](lean/Main.lean#L2482) | For every $\varepsilon>0$ and every $M$, a subdivided star with $m\ge M$ arms; it is proved to be a tree with a one-vertex core |
| Theorem 2, coefficient of $n-t$ | [OAMD.CoreEnergy.sharpLeading](lean/Main.lean#L2522) | Every constant above $\frac{1+\sqrt5}4$ fails |
| Corollary 3, inequality (4) | [OAMD.CoreEnergy.leafBound](lean/Main.lean#L1944) | Every core without leaves, $n\ge2$ |
| Corollary 3, inequality (5) and $\ell'\ge2$ | [OAMD.CoreEnergy.diameterBound](lean/Main.lean#L2214) | Every tree with two vertices at distance at least four; no core in the statement |
| Corollary 3, choice of the core | [OAMD.CoreEnergy.stem](lean/Main.lean#L2010), [OAMD.CoreEnergy.stemConnected](lean/Main.lean#L2071), [OAMD.CoreEnergy.stemRadius](lean/Main.lean#L2082), [OAMD.CoreEnergy.stemLayer](lean/Main.lean#L2098), [OAMD.CoreEnergy.twoSecondLeaves](lean/Main.lean#L2177) | The core is connected, within distance two of every vertex, and $k=\ell'$ |
| Step 1, structure outside the core | [OAMD.CoreEnergy.exhaustOuter](lean/Main.lean#L1185), [OAMD.CoreEnergy.graphMargin](lean/Main.lean#L1533) | Counting the edges of the tree against the vertices outside the core |
| Step 2, test functions | [OAMD.CoreEnergy.branchExact](lean/Main.lean#L898), [OAMD.CoreEnergy.branchCap](lean/Main.lean#L925), [OAMD.CoreEnergy.cutEnergyControl](lean/Main.lean#L950) | The two spaces of low energy |
| Step 3, counting small eigenvalues | [OAMD.CoreEnergy.orderedCutoff](lean/Main.lean#L447), [OAMD.CoreEnergy.orderModes](lean/Main.lean#L1019), [OAMD.CoreEnergy.nearCoreMargin](lean/Main.lean#L1241) | Eigenvalues in increasing order; the last one also carries out Step 4 |
| Steps 4 and 5, adding up | [OAMD.CoreEnergy.deficit](lean/Main.lean#L283) | Pure arithmetic, given the counts |
| Step 6, small orders | [OAMD.CoreEnergy.reduceAll](lean/Main.lean#L1886) | Pure arithmetic for $n\ge2$ |
| Spectrum of the subdivided star | [OAMD.CoreEnergy.starSpectrum](lean/Main.lean#L2418), [OAMD.CoreEnergy.readLap](lean/Main.lean#L2353), [OAMD.CoreEnergy.starDiagonal](lean/Main.lean#L188) | Every orthonormal eigenbasis has the listed eigenvalues |
| The subdivided star is a tree within distance two of its centre | [OAMD.CoreEnergy.starTree](lean/Main.lean#L2312), [OAMD.CoreEnergy.starDist](lean/Main.lean#L2302) | Every $m$ |

## Claims that Lean does not check

- That $H(T)$ does not depend on the chosen orthonormal eigenbasis. This is a standard fact. The Lean statements hold for every eigenbasis, so nothing is lost.
- The displayed exact formula for $H(S_m)$ and its gap. Lean proves the inequalities that Theorem 2 needs.
- That $k=p=m$ for the subdivided star, so that (1) and (2) have the same right side there.
- The improvement to $p(1-\frac2n)+1$ when $k=0$ and $p\ge1$.
- The numerical remark on bound (2) for $2\le n\le5$.
- Corollary 4 on the path.
- The section on adding edges, which also uses a published theorem of Jacobs, Oliveira and Trevisan.
- The worked example, the table of examples, and all comparisons with earlier bounds, including the difference $\varphi(k-1)$ from the degree bound of Das and Mojallal, and bound (6) from sums of eigenvalues.
