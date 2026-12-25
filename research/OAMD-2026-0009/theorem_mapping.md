# From the paper to Lean

All names are in the namespace `OAMD.Burst`. A direction is a unit complex
number whose real and imaginary parts are the two coordinates. `CanDo n L B`
says that some equal-power planar Parseval frame with `n` vectors satisfies
$x^TW_jx\le B|x|^2$ for every start $j$ and every real signal $x$. The first
statement in [Audit.lean](lean/Audit.lean) spells this out without any
definition from the proof file.

| Claim in the paper | Lean name | Line |
|---|---|---|
| Theorem, all lengths, both cases | [full_value](lean/Main.lean#L814) | 814 |
| Theorem for coprime $1<L<n-1$ | [optimum](lean/Main.lean#L687) | 687 |
| Theorem when a valid $r\ge2$ is given | [sharp_planar](lean/Main.lean#L657) | 657 |
| Theorem when $L$ and $n$ share a factor (Step 2) | [shared_factor](lean/Main.lean#L754) | 754 |
| Lengths $L=1$ and $L=n-1$ (Step 2) | [endpoint](lean/Main.lean#L788) | 788 |
| The expanded and the short form of the problem agree | [real_inputs](lean/Main.lean#L713) | 713 |
| Reading identity (Step 1) | [measurement](lean/Main.lean#L593) | 593 |
| Burst identity (Step 1) | [lost_formula](lean/Main.lean#L607) | 607 |
| Cap on one burst means a cap on $\lvert w_j\rvert$ (Step 1) | [cap_equiv](lean/Main.lean#L622) | 622 |
| Parseval means total zero (Step 1) | [parseval_equiv](lean/Main.lean#L639) | 639 |
| Existence of $r$ (Step 3) | [short_inverse](lean/Main.lean#L197) | 197 |
| Energy identity for the frequencies (Step 3) | [parseval](lean/Main.lean#L438) | 438 |
| Frequencies of the burst sums (Step 3) | [block_coef](lean/Main.lean#L472) | 472 |
| Size of $G_m$ (Step 3) | [gain](lean/Main.lean#L270) | 270 |
| Some burst has $\lvert w_j\rvert\ge\rho$ (Step 3) | [peak](lean/Main.lean#L527) | 527 |
| $y\cot y$ decreases (Step 4) | [cot_order](lean/Main.lean#L15) | 15 |
| $q$ decreases on the first arch (Step 4) | [first_lobe](lean/Main.lean#L38) | 38 |
| $q$ is largest at the left end (Step 4) | [envelope](lean/Main.lean#L85) | 85 |
| Smallest frequency factor and where it occurs (Step 4) | [spectral](lean/Main.lean#L313) | 313 |
| Attainment (Step 5) | [realize_peak](lean/Main.lean#L542) | 542 |
| Equality in the energy bound (first sentence on the last case of Step 6) | [energy](lean/Main.lean#L502) | 502 |
| $E_*>1/k$ for $n=kL+1$ with $k,L\ge2$ (Step 7) | [strict_cost](lean/Main.lean#L694) | 694 |
| Worked example, value $(3+\sqrt5)/10$ | third statement of [Audit.lean](lean/Audit.lean#L47) | 47 |

## Claims Lean does not check

- That the smallest admissible $B$ is the operator norm of the largest $W_j$. This is the usual description of the largest eigenvalue of a symmetric matrix.
- That $\sum_jv_jv_j^T=I$ is equivalent to $\sum_j(v_j^Tx)^2=|x|^2$ for all real $x$. Lean uses the second form.
- That $r$ is unique. Lean proves that a suitable $r$ exists.
- The explicit angles of the optimal frames. Lean builds the frame from the same squares $z_j$ but picks the signs of the directions in its own way.
- The complete list of optimal frames in Step 6, apart from the equality condition on frequencies.
- The worst error $(5+\sqrt5)/10$ for the five lines in order of angle. [The numeric check](tests/check.py) confirms it.
- The value $1/k$ for unequal power in Step 7 and its construction. The numeric check confirms it for small cases.
- The example in the section on limits, with bursts that stay inside the list. The numeric check confirms it.
- For which lengths fixed but different weights can do better (section on limits), apart from the bound $E_*>1/k$ above.
- Every statement about earlier work, including the second route to the theorem through the literature.
