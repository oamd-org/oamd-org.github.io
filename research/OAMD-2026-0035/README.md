# Edge-count counterexamples to an Ore-type conjecture on Berge cycles stop at nine vertices

**Verified note** · Extremal hypergraph theory · OAMD-2026-0035 · version 2 · 2026-12-25

Li, Lu and Luo conjectured that a hypergraph on n ≥ 6 vertices, with edges of size at most three, has a Hamiltonian Berge cycle if non-adjacent vertices have shadow degree sums at least n+1. The open-math-results project refuted this for n = 6 and 7 in November 2026, with fewer than n edges. We add examples for n = 8 and 9. By an elementary count, for n ≥ 10 the condition forces at least n edges, so this obstruction disappears. For n ≥ 10 the conjecture stays open.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0035/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Li, Lu and Luo, An Ore-type theorem for [3]-graphs, arXiv:2505.12035v1, Conjecture 7](https://arxiv.org/abs/2505.12035v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 2, 2026-12-25**

- The headline formula left out that every edge has at most three vertices. Without this condition it was false for every n ≥ 10: the hypergraph whose only edge contains all n vertices satisfies the degree condition. The formula now names the condition. Theorems 1 and 2 always had it.
- The sentence that joins the two theorems, the page on Lean and the page on earlier work now name the same condition.
- The introduction quoted Ore's theorem without its condition that the graph has at least three vertices. The condition is now there.
- No theorem, proof or Lean file changed.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0035-v1/research/OAMD-2026-0035)
