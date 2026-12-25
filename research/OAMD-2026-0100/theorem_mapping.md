# Theorem map

Numbering follows the [paper](paper/main.pdf) and the [derivation](derivations/README.md). Graphs are Mathlib's
`SimpleGraph` on a finite vertex type with at least three elements. `G ≠ ⊤` says that $G$ is not complete, `join G (Fin r)` is $G*K_r$, and
`triangleDensity ≤ ceiling` is (1).

| Claim | Lean declaration | What is checked |
|---|---|---|
| Theorem 1 | [OAMD.Simple.interval](lean/Main.lean#L972) | All of it, with strictness at $r_2$ |
| Theorem 2 | [OAMD.Simple.repaired](lean/Main.lean#L1080), [OAMD.Simple.infinitely](lean/Main.lean#L1088) | The first says that (1) holds strictly for all large $r$ if and only if the condition holds. The second says the same for "(1) holds for infinitely many $r$" |
| Theorem 3, Part 1 | [OAMD.Simple.upward](lean/Main.lean#L983) | All of it |
| Theorem 3, Part 2 | [OAMD.Simple.neverRepaired](lean/Main.lean#L1029) | The reverse strict inequality for every $r\ge0$ |
| Theorem 3, Part 3 | [OAMD.Simple.bounded](lean/Main.lean#L1006) | The bound $2(n+r)\le h^2(h+2)$ |
| Theorem 4, Part 1 | [OAMD.Examples.hopelessNever](lean/Main.lean#L1334) | $R$ is empty for the explicit graph `hopeless` on 35 vertices |
| Theorem 4, Part 2 | [OAMD.Examples.windowExactly](lean/Main.lean#L1355) | For the explicit graph `window` on 32 vertices: (1) holds if and only if $9\le r\le16$ |
| Counts in Theorem 4 | [OAMD.Examples.hopelessMissing](lean/Main.lean#L1254), [OAMD.Examples.hopelessTriangles](lean/Main.lean#L1259), [OAMD.Examples.hopelessClique](lean/Main.lean#L1302), [OAMD.Examples.windowMissing](lean/Main.lean#L1244), [OAMD.Examples.windowTriangles](lean/Main.lean#L1249), [OAMD.Examples.windowClique](lean/Main.lean#L1273) | Missing edges, triangles and clique number of both graphs |
| The number $b$ | [OAMD.Simple.weightMeaning](lean/Main.lean#L1202) | `weight`, which is $T+m(n-2)-\binom n3$, equals the number of triples with exactly two missing edges plus twice the number with three |
| Step 1 | [OAMD.Graph.invariantAll](lean/Main.lean#L378) | Any finite set of new universal vertices |
| Step 2 | [OAMD.Graph.expansion](lean/Main.lean#L114), [OAMD.Graph.normalize](lean/Main.lean#L318), [OAMD.Graph.densityForm](lean/Main.lean#L349), [OAMD.Simple.joinForm](lean/Main.lean#L898) | In ordered pairs and triples, with denominators cleared. `excess` is $6b$ |
| Formula (3) | [OAMD.Turn.quartic](lean/Main.lean#L630) | `F` is $P/2$ and `x` is $6b$ |
| Step 4, case $g=0$ with large $b$ | [OAMD.Turn.never](lean/Main.lean#L638) | $P<0$ |
| Theorem 3, Part 1: the threshold rises | [OAMD.Turn.level](lean/Main.lean#L520), [OAMD.Turn.riseStep](lean/Main.lean#L546) | If $4m\ge h^2$ and (1) holds for $N$ vertices, then it holds strictly for $N+1$ |
| Step 5, all large $r$ | [OAMD.Turn.always](lean/Main.lean#L674) | $P>0$ for all large $N$ under the condition of Theorem 2 |
| Step 5, Part 3 | [OAMD.Join.eventuallyNegative](lean/Main.lean#L443) | By the formula for the threshold in OAMD-2026-0004, not by the display in Step 5 |
| Second proof: change of the threshold | [OAMD.Turn.cross](lean/Main.lean#L488) | `slope` is $S$ and `drop` is $L$ |
| Second proof: the two facts | [OAMD.Turn.slopePos](lean/Main.lean#L495), [OAMD.Turn.turning](lean/Main.lean#L505) | For all integers $N>h\ge1$ |
| Second proof: no valley | [OAMD.Turn.fall](lean/Main.lean#L537), [OAMD.Turn.noValley](lean/Main.lean#L559), [OAMD.Turn.between](lean/Main.lean#L595) | The statement on sequences, and Theorem 1 for the polynomial |

## The separate statement file

[lean/Audit.lean](lean/Audit.lean) states Theorems 1 to 3 and the sets $R$ of Theorem 4 again. It defines the addition of universal vertices, the
densities, the bound and the numbers $h$, $m$ and $b$ afresh. There $b$ is the count of triples from the text. The two graphs of
Theorem 4 are given by explicit lists of their missing edges. The equality $4m=h^2$ in Theorem 4, Part 1, is not stated there or in
`Main.lean` as one formula. It follows from the counts `hopelessMissing` and `hopelessClique`.

## Claims that Lean does not check

* Step 3 of the derivation (the order of $g_1,g_2,g_3$), the use of Descartes' rule of signs in Step 4, and so the first proof of Theorem 1.
  Lean proves Theorem 1 by the second proof.
* That the two graphs on 35 and 32 vertices are the ones described in words in Theorem 4. This is read off from the lists.
* The rows of the table for the path and for $K_{2,2,2,2,2}$, and the set $R$ for the graph with 483153 vertices. The script
  [tests/check.py](tests/check.py) recounts the second and evaluates the third for $r\le30$ from the counts in OAMD-2026-0015.
* That $4m>h^2$ for noncomplete graphs without an induced four-cycle. This is quoted from OAMD-2026-0004.
* Equality in (1) for complete graphs.
* Everything said about other papers and studies, and every statement about novelty.

The part of the Lean file that translates the bound into counts is taken over from OAMD-2026-0004.
