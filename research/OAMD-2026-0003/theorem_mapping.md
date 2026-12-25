# Statement map

| Claim | Principal declarations |
| --- | --- |
| Split criterion and budget interpretation | [OAMD.Profile.sharp](lean/Main.lean#L391), [OAMD.Profile.existence](lean/Main.lean#L405), strictSides, [OAMD.Profile.ceiling](lean/Main.lean#L462) |
| Single-deletion components and tree counts | stable, incident_count, degree_sum, incidence_identity |
| Small degree-two bags and private types | small_two, small_bound, split_selection |
| Capacity and necessary order | cover_capacity, [OAMD.Profile.host_weights](lean/Main.lean#L1718), OAMD.Count.below, host_endpoint, [OAMD.Profile.order_lower](lean/Main.lean#L1980) |
| Complete blocks and binary weights | exact_budget, digits, ordinary_attainment |
| Two connectors and one saved vertex | twin_one, twin_split, special, [OAMD.Profile.every_order](lean/Main.lean#L2754) |
| Joint threshold, attained budget and bound | [OAMD.Profile.power_index](lean/Main.lean#L2783), [OAMD.Profile.extremal_order](lean/Main.lean#L2810), [OAMD.Profile.all_uniformities](lean/Main.lean#L2832) |

The linked names are principal targets. Unqualified names above belong to OAMD.Profile. Lean proves the counting
identities without requiring a separate graph-theoretic tree object.
Audit.lean states the threshold and the upper bound $m(H)\le2h-2(r+1)$ again for all $r\ge4$ and $h>r$, and checks
three numerical pairs, where it also shows that the bound is attained. That it is attained at every feasible order is stated in Main.lean only, in
every_order and extremal_order. The opening example and final literature comparison are in prose. See the definitions
of Copy, Sat, Closed, Host, Admissible, Attains and Limit for the exact
scope. Host uses at most the given budget. The statement about one
separating edge in the exposition is a written observation.

The exact count of separating edges in the exceptional construction
and the classification of members of Behague's Theorem 3 family are written deductions.
The checked existence and budget assertions do not classify the examples.
