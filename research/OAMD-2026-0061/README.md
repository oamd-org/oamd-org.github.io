# Polyak's heavy ball in one dimension can fail from every distant start at rest

**Verified note** · Optimization · OAMD-2026-0061 · version 2 · 2026-12-25

A sequel to our study OAMD-2026-0021, on two questions of our own. That study showed that Polyak's heavy-ball method with its classical parameters can fail from one special start at rest, for every condition number from 9+4√5 (about 17.94) on. Here, for any distance, one function fails from every start farther from the minimiser. From 73.0041 on, two joined parabolas make every start fail except the minimiser. Beyond that number the runs are unbounded. Up to 9+4√5 all runs are bounded. In between, unbounded runs remain open.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0061/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [OAMD-2026-0021, section on limits: "we do not know whether a whole interval of starts from rest can fail for every κ ≥ 9+4√5", and whether runs can grow without bound in one dimension.](https://oamd-org.github.io/research/OAMD-2026-0021/).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 2, 2026-12-25**

- Section 4 said that Step 2 is the only place where the threshold enters. Step 5 uses a consequence of it, q > 3/5. The text now says so.
- The summary could be read as if one function fails for every distance at once. The function depends on the distance, and the summary now says so.
- The map with two parabolas is, after a change of scale, one of a family that Lagarias and Rains studied for its own sake. The section on credit now names them, as reference [13]. Once the slopes are chosen, their Theorem 2.4 already gives the unbounded runs, so the statement for every start in Theorem 2 is no longer listed as possibly new.
- The statement on the AI systems named one model for the checks of all studies. It now names the model for the checks of this study only.
- No theorem, proof or Lean file changed.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0061-v1/research/OAMD-2026-0061)
