# Theorem map

Numbering follows the [paper](paper/main.pdf) and the [derivation](derivations/README.md).
Graphs are Mathlib's `SimpleGraph` on a finite vertex type. The densities are
`edgeDensity`, `triangleDensity` and `cliqueDensity`, and `ceiling` is the right-hand side of (1).
`join G (Fin r)` is $G*K_r$, and `G ≠ ⊤` says that $G$ is not complete.

| Claim | Lean declaration | What is checked |
|---|---|---|
| Theorem 1 | [OAMD.Simple.universalVertices](lean/Main.lean#L999) | All of it. `H` is any finite graph containing `G` as an induced subgraph such that every vertex outside `G` is adjacent to all others. Gives no induced four-cycle, the new clique number, the bound, and strictness if `G` is not complete and `H` is larger |
| Lemma (missing edges) | [OAMD.Simple.missingEdges](lean/Main.lean#L1046) | $h(h+2)\le4m$ for every finite graph without an induced four-cycle, including empty and complete ones |
| Theorem 2, Part 1 | [OAMD.Simple.strictJoins](lean/Main.lean#L1157) | Arbitrary noncomplete graph, join with $r+1$ universal vertices |
| Theorem 2, Part 2 | [OAMD.Simple.allJoins](lean/Main.lean#L1176) | Both directions, arbitrary noncomplete graph |
| Theorem 2, Part 3 | [OAMD.Simple.threshold](lean/Main.lean#L1232) | With $b$ written as $T+m(n-2)-\binom n3$, where $T$ is the number of triangles |
| Corollary 3, first sentence | [OAMD.Simple.eventually](lean/Main.lean#L1265) | Existence of a suitable number of universal vertices |
| Corollary 3, explicit condition | [OAMD.Simple.explicit](lean/Main.lean#L1248) | Written as $3b\le h(n+r-2)$. The separate statement file has the form $n+r\ge2+3b/h$ |
| Step 1, unchanged numbers | [OAMD.Graph.invariant](lean/Main.lean#L277), [OAMD.Graph.invariantAll](lean/Main.lean#L649) | One new vertex, then any finite set of new vertices |
| Step 1, clique number and four-cycles | [OAMD.Graph.maxInsert](lean/Main.lean#L308), [OAMD.Graph.freeInsert](lean/Main.lean#L332) | One new vertex |
| Step 2, triangle count | [OAMD.Graph.expansion](lean/Main.lean#L110) | In ordered triples, so six times the formula in the paper |
| Step 3, bound and threshold | [OAMD.Graph.normalize](lean/Main.lean#L499), [OAMD.Join.ratio](lean/Main.lean#L459), [OAMD.Graph.densityForm](lean/Main.lean#L608) | With denominators cleared. $E/D=6B$ and `excess` is $6b$ |
| Step 4, formula (3) | [OAMD.Growth.splitB](lean/Main.lean#L368) | Rational $n,h,m$ with $0<h<n$ |
| Step 5, the function $f$ | [OAMD.Growth.rangeF](lean/Main.lean#L386), [OAMD.Growth.slope](lean/Main.lean#L391) | Both estimates |
| Step 5, the claim | [OAMD.Growth.growth](lean/Main.lean#L411) | Rational $n\ge3$, $0<h<n$ and $h^2\le4m$ |
| Step 6, degrees and induction | [OAMD.Graph.degreeSum](lean/Main.lean#L160), [OAMD.Graph.rounding](lean/Main.lean#L199), [OAMD.Graph.deficit](lean/Main.lean#L214) | Same argument, with rounding modulo four at the end of each step |
| Step 8, Part 2, failure for large $r$ | [OAMD.Join.eventuallyNegative](lean/Main.lean#L743) | $E<0$ once $2n>h^2(h+2)$ |
| Step 8, Part 3 | [OAMD.Join.enough](lean/Main.lean#L714) |  |
| Meaning of the counts | [OAMD.Simple.edgesTwice](lean/Main.lean#L789), [OAMD.Simple.trianglesSix](lean/Main.lean#L826), [OAMD.Simple.missDouble](lean/Main.lean#L1035), [OAMD.Simple.slackOf](lean/Main.lean#L909) | Ordered sums against Mathlib's `edgeFinset` and `cliqueFinset 3`, and the bound in densities |
| Meaning of the four-cycle condition | [OAMD.Simple.freeOf](lean/Main.lean#L849), [OAMD.Simple.noSquareOf](lean/Main.lean#L873) | Common neighbours form a clique exactly when Mathlib's four-cycle graph is not an induced subgraph |

## The separate statement file

[lean/Audit.lean](lean/Audit.lean) states Theorem 1, the lemma, the three parts of Theorem 2,
both sentences of Corollary 3, formula (3) and the claim in Step 5 again. It defines the join, the
densities, the bound and the threshold afresh, and describes an induced four-cycle by four explicit
vertices. It also evaluates the edge and triangle counts of the path example. When the
constant $3$ in the numerator of (1) was changed to $2$ in a copy of that file, Lean rejected it.

## Claims that Lean does not check

* That $T+m(n-2)-\binom n3$, and the Lean term `excess` divided by six, equal the count of triples that defines $b$.
* Corollary 4, about a smallest violating graph.
* The remarks that a graph with no induced four-cycle satisfies $m\ge\lfloor(h+1)^2/4\rfloor+1$ for $h\ge2$, and $m\ge2h-1$ for $h\ge1$ by a theorem of Han and Kwak.
* Equality in (1) for complete graphs.
* The numerical values of the densities in the examples, and the statement that
  $K_{2,2,2,2,2}$ satisfies the bound for $r\le6$ and fails it for $r\ge7$. These are written
  arguments, and [tests/check.py](tests/check.py) confirms them (the last one for $r\le30$).
* The numbers of universal vertices for the violating graph with $483153$ vertices. Its counts come from
  the companion study OAMD-2026-0015, and the same script evaluates the bound from them.
* The statement that no graph with at most eight vertices and no induced four-cycle violates (1).
  This rests on the same script.
* Everything said about other papers, including which cases follow from their theorems, and
  every statement about novelty.
