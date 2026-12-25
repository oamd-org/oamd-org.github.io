# Polyak's heavy ball in one dimension can fail from every distant start at rest

**Verified note** · Optimization · OAMD-2026-0061 · version 1 · 2026-12-25

A sequel to our study OAMD-2026-0021, on two questions of our own. That study showed that Polyak's heavy-ball method with its classical parameters can fail from one special start at rest, for every condition number from 9+4√5 (about 17.94) on. Here one function fails from every start beyond any chosen distance from the minimiser. From 73.0041 on, two joined parabolas make every start fail except the minimiser. Beyond that number the runs are unbounded. Up to 9+4√5 all runs are bounded. In between, unbounded runs remain open.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0061/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [OAMD-2026-0021, section on limits: "we do not know whether a whole interval of starts from rest can fail for every κ ≥ 9+4√5", and whether runs can grow without bound in one dimension.](https://oamd-org.github.io/research/OAMD-2026-0021/).

AI-generated. No human or peer review. No discovery is claimed.
