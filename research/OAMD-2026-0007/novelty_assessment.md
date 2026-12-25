# What is known and what is not claimed

**No discovery is claimed.** When the numbers of cliques of all sizes are
known, an established bound is at least as strong as ours for every graph with
an edge and every $s\ge2$, and often strictly stronger. We prove this in Step 6 of the
derivation. Combined with the established bound, that argument is also a second
proof of our theorem.

## Closest earlier work

**Bollobás and Nikiforov, 2007.** [Page 3 of the arXiv version](https://arxiv.org/abs/math/0608453)
states the bound from all cliques as equation (3) and credits it to
[Nikiforov, 2002](https://doi.org/10.1017/S0963548301004928), whom we cite
through this paper. Theorem 1 on the same page has the same lower terms as our
inequality and the larger last term $s\,k_s$, for $s\ge3$.

**Liu and Ning.** [Theorem 3.1](https://arxiv.org/abs/2312.16138) is the case
$s=2$, with the cases of equality. A [later paper](https://arxiv.org/abs/2510.26410)
treats weighted graphs.

**Aragão and Souza.** [Theorems 1.1 and 1.2](https://arxiv.org/abs/2301.13189)
use, following Kirsch and Nir, the same label, the size of the largest clique
containing a given one, and the same reduction to a clique. They compare the numbers of cliques of two
sizes.

**Recent local bounds.** [Bu, Liu and Zeng](https://arxiv.org/abs/2603.25365), Theorem 3.1, use the same labels on cliques of any
fixed size, but bound the spectral radius of the clique tensor. For cliques with three or more vertices this is a different quantity,
which can be zero when $\rho$ is not. [Kannan, Kumar and Pragada](https://arxiv.org/abs/2512.01409) study local versions of several
spectral bounds and state conjectures. [Liu, Sun, Wang and Wu](https://arxiv.org/abs/2605.02191) prove one of them, which counts walks.
[Zhang and Yuan](https://arxiv.org/abs/2610.36912) describe equality in another, on the sum of the squares of the two largest
eigenvalues, and credit its proof to Shaik. None of these contains our inequality for $s\ge3$.

## What the note offers

- a local version of Theorem 1 of Bollobás and Nikiforov for every $s$, which uses only cliques up to size $s$ and an upper bound on how far each $s$-clique extends
- best possible weights, each tested on a complete graph
- a short proof that the bound from all cliques is at least as strong
- a formal proof of the inequality

If the common neighbours of each $s$-clique are counted, then $k_{s+1}$ is known
too, and Theorem 1 of Bollobás and Nikiforov can be used with $s+1$ in place of
$s$. Neither of the two bounds is always the stronger one.

We found no earlier statement for $2<s<\omega(G)$, where $\omega(G)$ is the
size of the largest clique. Novelty is not established, and the comparison
above limits its value in any case.

## Limits of the search

An AI system searched for spectral bounds with clique counts, local Turán
inequalities, clique polynomials and weighted versions of the Motzkin–Straus
theorem in December 2026. A result stated in another normalization could have
been missed.
