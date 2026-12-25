# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| Definitions of connected, k-tight, k-bridge, copy, saturated (Section 1) | [OAMD.TightHosts.Connected](lean/Main.lean#L30) (line 30), [OAMD.TightHosts.Tight](lean/Main.lean#L35) (line 35), [OAMD.TightHosts.Bridge](lean/Main.lean#L41) (line 41), [OAMD.TightHosts.Contains](lean/Main.lean#L46) (line 46), [OAMD.TightHosts.Saturated](lean/Main.lean#L50) (line 50) |
| The literal reading of "edge-maximal" (Section 1) | [OAMD.TightHosts.Greatest](lean/Main.lean#L55) (line 55) |
| Edge-maximal in the literal sense implies saturated (Section 1) | [OAMD.TightHosts.greatest_saturated](lean/Main.lean#L82) (line 82) |
| The conjectured equivalence for one pair (r, k), with ordinary saturation and with the literal reading | [OAMD.TightHosts.Conjecture](lean/Main.lean#L62) (line 62), [OAMD.TightHosts.ConjectureLiteral](lean/Main.lean#L69) (line 69) |
| The ten-vertex hypergraph has eleven edges, all of size four (Theorem 1) | [OAMD.TightHosts.ten](lean/Main.lean#L481) (line 481), [OAMD.TightHosts.ten_shape](lean/Main.lean#L486) (line 486) |
| It is connected (Theorem 1, Step 1) | [OAMD.TightHosts.ten_connected](lean/Main.lean#L536) (line 536) |
| Only the division into L and R is crossed by at most one edge (Step 1) | [OAMD.TightHosts.ten_cut](lean/Main.lean#L511) (line 511) |
| The joining edge is a 1-bridge, and there is no other (Theorem 1) | [OAMD.TightHosts.ten_bridge](lean/Main.lean#L545) (line 545) |
| Every saturated host with an edge is 1-tight (Theorem 1, Steps 2 and 3) | [OAMD.TightHosts.ten_tight](lean/Main.lean#L562) (line 562) |
| A host that is not k-tight forces a set A with C(A) = {e} and r−1 vertices of e in A (Lemma 3) | [OAMD.TightHosts.forced](lean/Main.lean#L95) (line 95) |
| The construction for all r and k (Section 6) | [OAMD.TightHosts.P](lean/Main.lean#L158) (line 158), [OAMD.TightHosts.link](lean/Main.lean#L162) (line 162), [OAMD.TightHosts.H](lean/Main.lean#L168) (line 168) |
| It is r-uniform | [OAMD.TightHosts.uniform_H](lean/Main.lean#L392) (line 392) |
| It is connected (Section 6, Step 1) | [OAMD.TightHosts.connected_H](lean/Main.lean#L416) (line 416) |
| The joining edge is a k-bridge (Section 6, Step 1) | [OAMD.TightHosts.bridge_H](lean/Main.lean#L395) (line 395) |
| Case (a) of Section 6, Step 2 | [OAMD.TightHosts.block](lean/Main.lean#L182) (line 182) |
| Cases (b) to (e) of Section 6, Step 2 | [OAMD.TightHosts.no_cut](lean/Main.lean#L214) (line 214) |
| Every saturated host with an edge is k-tight (Theorem 2) | [OAMD.TightHosts.tight_H](lean/Main.lean#L448) (line 448) |
| The conjectured equivalence fails for all r ≥ 4 and 1 ≤ k ≤ r−2, ordinary saturation | [OAMD.TightHosts.conjecture_false](lean/Main.lean#L464) (line 464) |
| The same with the literal reading of "edge-maximal" | [OAMD.TightHosts.conjecture_literal_false](lean/Main.lean#L471) (line 471) |
| The construction has at least two edges (used for Section 2) | [OAMD.TightHosts.two_edges](lean/Main.lean#L456) (line 456) |
| A single edge does not refute the formal equivalence (check of the definition) | [OAMD.TightHosts.one_edge](lean/Main.lean#L614) (line 614) |
| The ten-vertex hypergraph is the case r = 4, k = 1 of the construction | [OAMD.TightHosts.ten_eq](lean/Main.lean#L492) (line 492) |
| A saturated host on at least r vertices has an edge, if the forbidden hypergraph has two edges (Section 2) | [OAMD.TightHosts.host_nonempty](lean/Main.lean#L140) (line 140) |
| A set that no edge other than the joining edge leaves contains 0, 2 or 4 of its vertices (Section 7) | [OAMD.TightHosts.ten_parts](lean/Main.lean#L588) (line 588) |

## How to read the formal statements

- A hypergraph is a finite set of finite vertex sets. The vertices are all elements of a type,
  so isolated vertices are allowed. The construction `H r k` has the vertices 0 to 2r+1.
  In `Conjecture` and `ConjectureLiteral` the forbidden hypergraph has the vertices 0 to n−1, for every n. In `forced`
  it may have any finite vertex type. In `ten_tight`, `forced` and `tight_H` the host may live on any vertex type,
  finite or not. In `Conjecture` it lives on the numbers 0 to m−1, for every m ≥ r.
- `Tight` asks for a crossing edge for each proper vertex set that contains an edge. For a host
  without edges it holds trivially, while the paper reserves the word k-tight for hosts with an
  edge. `Conjecture` therefore asks, for every saturated host on at least r vertices, that it
  has an edge and satisfies `Tight`. Section 2 explains why smaller hosts are left out.
- `lean/Audit.lean` restates the ten-vertex theorem, the general theorem and the failure of the
  equivalence in basic terms, without the definitions of this study, and derives them from the
  declarations above.

## What Lean does not check

- That the formal definitions match the wording of the source. AI systems compared them by reading both. No human has.
- That 1-tight and connected mean the same for hosts with an edge (Section 1).
- The counts 210, 200, 100 and 100 in the worked example, and the statement which added edges
  create a copy. The program `tests/check.py` checks them.
- The smaller counterexamples in Section 11. They have a written proof there and are not part of the theorems of this study.
- The remark after Lemma 3 in Section 5, that its condition is not sufficient. The criterion it uses is checked
  by Lean in the study OAMD-2026-0003 (`OAMD.Profile.existence`). Its application to this example is written.
- The case r = 3, k = 1 in Section 8. It is a written proof.
- The conclusion about plateau partitions in Section 7. Lean checks the statement about vertex sets
  in the last row, and the program lists all partitions. The step from there to the wording of the
  source is written.
- The remark in Section 11 that the literal reading leaves only complete hosts.
- The forward direction of the conjecture, which is a theorem of the source.
- Novelty, credit and the text itself.
