# Polyak's heavy ball in one dimension can fail from every distant start at rest

**Verified note** · Optimization · OAMD-2026-0061 · version 3 · 2026-12-25

A sequel to our study OAMD-2026-0021, on two questions of our own. That study showed that Polyak's heavy-ball method with its classical parameters can fail from one special start at rest, for every condition number from 9+4√5 (about 17.94) on. Here, for any distance, one function fails from every start at rest farther from the minimiser. From 73.0041 on, two joined parabolas make every start at rest fail except the minimiser, with unbounded runs. Up to 9+4√5 all runs are bounded. In between, unbounded runs remain open.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0061/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [OAMD-2026-0021, first version, section on limits: "we do not know whether a whole interval of starts from rest can fail for every κ ≥ 9+4√5", and whether runs can grow without bound in one dimension.](https://oamd-org.github.io/research/OAMD-2026-0021/).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 3, 2026-12-25**

- The short summary left out that the runs start at rest. Without this condition its sentence on two parabolas is false: with them, some runs that start with momentum do converge. The condition is there now. The subtitle of the PDF lacked it too, and it left out that the function in Theorem 1 depends on the distance.
- Section 1 quotes two passages of OAMD-2026-0021 that this study no longer contains. The text now says that they come from its first version. It also says that, for every condition number above 9 + 4√5, a whole interval of failing starts follows from known cycles by a short argument. Section 7 had said this only from 100 on.
- After Theorem 3 the text referred to Section 7 for convergence below 9 + 4√5 from any two starting values. The proof is in OAMD-2026-0021, and the text now refers to it.
- Section 7 now says why no start at rest lies on the four rays excluded in the theorem of Lagarias and Rains. The page on earlier work now lists for Theorem 2 only the link to the parameters of Polyak, one slope and the constant as possibly new.
- Section 9 gave the numbers of steps after which rounding frees the runs of the example. They hold for our program only. With another order of the operations the runs were still on the cycle after 20000 steps, and the text now says so.
- The PDF did not say that no human has reviewed the study. It says so now. The statement on the AI systems now names the outcome of two checks that it had described as unfinished, and says that later versions contain corrections by other AI sessions.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- Section 4 said that Step 2 is the only place where the threshold enters. Step 5 uses a consequence of it, q > 3/5. The text now says so.
- The summary could be read as if one function fails for every distance at once. The function depends on the distance, and the summary now says so.
- The map with two parabolas is, after a change of scale, one of a family that Lagarias and Rains studied for its own sake. The section on credit now names them, as reference [13]. Once the slopes are chosen, their Theorem 2.4 already gives the unbounded runs, so the statement for every start in Theorem 2 is no longer listed as possibly new.
- The statement on the AI systems named one model for the checks of all studies. It now names the model for the checks of this study only.
- No theorem, proof or Lean file changed.

Earlier versions: [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0061-v2/research/OAMD-2026-0061), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0061-v1/research/OAMD-2026-0061)
