# Equal-power planar frames under burst erasures

**Verified note** · Signal processing · OAMD-2026-0009 · version 5 · 2026-12-25

A sensor measures a planar signal along n equally strong directions. An equally weighted sum rebuilds it. A burst sets L consecutive readings to zero, where the first counts as following the last. Which directions, in which order, keep the worst error smallest? We give the exact optimum for 1≤L<n, relative to signal size. It is L/n when L and n share a factor above 1, larger by at most 1/n otherwise. Repeated turns by one well-chosen angle attain it. This follows quickly from known work. No discovery is claimed.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0009/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [The burst-erasure model in Chapter 2 of P. K. Singh, Frames as Codes for Structured Erasures (University of Houston, 2012), which treats the mean-square error.](https://www.math.uh.edu/analysis/Theses/2012-Pankaj-Singh.pdf).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 5, 2026-12-25**

- The page on the reviews said about the review of earlier work: “… mainly from Singh's dissertation of 2012 and a theorem on planar spin systems.” That was wrong or not exact. It now says: “… mainly from Singh's dissertation of 2012 and a theorem on spin systems.”
- The page on the reviews said about the review of earlier work: “It asked for a journal reference and for credit to the authors who introduced the worst-case measure, and both were added.” That was wrong or not exact. It now says: “It asked for a journal reference and for credit to earlier authors for the worst-case measure, and both were added.”
- The page on the reviews said about the review of earlier work: “Version 2: a new session checked the changed statements about earlier work, as far as it could open the sources, and passed them.” That was wrong or not exact. It now says: “Version 2: a new session compared the changes. No statement about earlier work had changed.”
- The page on the reviews said about the independent proof: “This session was given only the statement, not our proof.” That was wrong or not exact. It now says: “This session read the statement, the summary and the section headings, not our proof.”
- The page on AI systems now says that later versions contain corrections by other AI sessions. It also names a passage in the worked example that came from the session that checked the mathematics.
- No theorem, proof or Lean statement changed.

**Version 4, 2026-12-25**

- The short summary, the one-line result and the introduction did not say that bursts are cyclic: a burst may run past the last reading and continue with the first. The theorem, its proof and the Lean statements count readings in this way. Without this condition the stated value is false, for example for 5 readings and bursts of 3. All these places now have the condition.
- The section on limits has a new example that shows this. For 5 readings and bursts of 3 that stay inside the list, an error of 0.7 is possible, while the best value for cyclic bursts is about 0.724. A numerical check of the example is new too.
- The limits said that fixed but different weights can do better. We had shown this only when n is kL+1 with k and L at least 2. The text now says so, and it names cases in which no choice of weights does better.
- No theorem, proof or Lean file changed.

**Version 3, 2026-12-25**

- The summary, the one-line text and the introduction did not say that the receiver gives all readings the same weight. With fixed but different weights, five readings can do better than the stated optimum. The condition was always part of the theorem, and these texts now say it too.
- Two sentences spoke of the best mean value. This is right for the root mean square of the sums, not for their ordinary mean. The text now says so.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The formula at the top of the page left out the range of r, which is 1 ≤ r ≤ n/2. Without it the congruence has further solutions, and some of them give a wrong value. The theorem always had the range.
- No theorem, proof or Lean file changed.

Earlier versions: [version 4](https://github.com/oamd-org/research/tree/OAMD-2026-0009-v4/research/OAMD-2026-0009), [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0009-v3/research/OAMD-2026-0009), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0009-v2/research/OAMD-2026-0009), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0009-v1/research/OAMD-2026-0009)
