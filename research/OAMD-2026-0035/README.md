# Edge-count counterexamples to an Ore-type conjecture on Berge cycles stop at nine vertices

**Verified note** · Extremal hypergraph theory · OAMD-2026-0035 · version 3 · 2026-12-25

Li, Lu and Luo conjectured that a hypergraph on n ≥ 6 vertices, with edges of size at most three, has a Hamiltonian Berge cycle if non-adjacent vertices have shadow degree sums at least n+1. The open-math-results project refuted this for n = 6 and 7 in November 2026, with fewer than n edges. We add examples for n = 8 and 9. By an elementary count, for n ≥ 10 the condition forces at least n edges, so this obstruction disappears. For n ≥ 10 the conjecture stays open.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0035/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Li, Lu and Luo, An Ore-type theorem for [3]-graphs, arXiv:2505.12035v1, Conjecture 7](https://arxiv.org/abs/2505.12035v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 3, 2026-12-25**

- The page on the use of AI listed only the work on the first version. It did not say that another AI session wrote the corrections in version 2. It now says so.
- The same page said that separate Claude Opus 5.6 sessions check every edition of OAMD. That was false. Some checks of other studies ran as Claude Opus 5.5. The page now names the model for the checks of this study only.
- The lists of what Lean does not check now name the remark in Section 2 that the bound on the size of the edges is needed.
- The proof of Theorem 2 now says at its start that every edge of the hypergraph has at most three vertices. The proof always used this.
- No theorem, no step of a proof and no Lean file changed.

**Version 2, 2026-12-25**

- The headline formula left out that every edge has at most three vertices. Without this condition it was false for every n ≥ 10: the hypergraph whose only edge contains all n vertices satisfies the degree condition. The formula now names the condition. Theorems 1 and 2 always had it.
- The sentence that joins the two theorems, the page on Lean and the page on earlier work now name the same condition.
- The introduction quoted Ore's theorem without its condition that the graph has at least three vertices. The condition is now there.
- No theorem, proof or Lean file changed.

Earlier versions: [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0035-v2/research/OAMD-2026-0035), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0035-v1/research/OAMD-2026-0035)
