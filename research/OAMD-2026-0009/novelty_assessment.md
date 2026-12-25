# What is known and what is not claimed

**No discovery is claimed.** The theorem follows by short deductions from
published results. We publish it because the statement is explicit, the proof
is short and self-contained, and a machine has checked it.

## Closest earlier work

**Singh, dissertation, 2012.** [Frames as Codes for Structured Erasures](https://www.math.uh.edu/analysis/Theses/2012-Pankaj-Singh.pdf)
uses the same decoder and cyclic bursts. PDF page 26 mentions the operator
norm as the worst-case measure and then turns to the mean-square error.
Proposition 2.3.5 (PDF page 44) expresses that error, for cyclic frames, as a
sum over pairs of frequencies. In the plane with a fixed burst length it
reads $(L^2+|G_m|^2)/n^2$. Theorems 2.3.3 and 2.3.7 (PDF pages 40 and 46)
together settle which pairs are best for $L=(n-1)/2$ with $n$ odd and for
$L=n/2$ with $n$ even. The dissertation does not state the optimum for a
general fixed length, and we found no statement of the worst-case value.

**Xiong and Wen, 2013.** [Theorem 1 on page 2](https://arxiv.org/abs/1208.1512)
is the spiral theorem. A translation-invariant quadratic energy of unit
vectors is minimized by a single frequency. The authors note that this case
was known earlier. Applied to $\sum_j|w_j|^2$ it reduces every equal-power
planar frame to a single frequency. For a single frequency all bursts are
equally bad, so the best root mean square and the best worst value coincide.

**Fabris, 2024.** [Theorems 3.1 and 3.2, pages 145 and 146](https://ijpam.uniud.it/online_issue/202451/11%20Fabris.pdf), give the
Laplacian eigenvalues of ring lattices and state that the smallest nonzero one has index $1$. In the
[preprint](https://arxiv.org/abs/2304.11602) these are Theorems 3 and 4. Summed over the neighbourhood sizes $1,\dots,r-1$ this
identifies the best frequency. We use only the inequality in equation (17). The proof in both versions also asserts that the inequality
is strict for every index from $2$ to $\lfloor N/2\rfloor$. That is not so in general: for $N=8$ and $m=3$ the eigenvalues with index
$1$ and $3$ are both $6$. Equation (17) is unaffected, and our own proof does not use it.

## What this note adds

- the explicit worst-case value for cyclic bursts and all $1\le L<n$, with an elementary proof in one place
- the list of all optimal frames
- the exact comparison with frames of unequal power when $n=kL+1$ with $k,L\ge2$
- a formal proof of the value

Each item is short once the sources above are combined.

## Limits of the search

An AI system searched for work on burst and contiguous erasures, cyclic and
Parseval frames, moving sums, circulant matrices and ring lattices in
December 2026. We could read only the abstracts of two closely related papers,
[Bodmann 2007](https://doi.org/10.1117/12.730796) and
[Bodmann and Singh 2011](https://doi.org/10.1109/TIT.2011.2146150).
The first says that finding the best cyclic frame is reduced to a discrete
optimization problem and that upper and lower bounds coincide for a family of
frames. Chapter 2 of Singh's dissertation has the same title as the 2011 paper. We read it, and it treats only the mean-square error (PDF page 35).
This suggests, but does not prove, that the two papers do not state the worst-case value.
