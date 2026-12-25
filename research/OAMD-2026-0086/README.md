# One distance behind several convergence theorems for rational recurrences

**Verified note** · Difference equations · OAMD-2026-0086 · version 3 · 2026-12-25

In 2008 Amleh, Camouzis and Ladas studied recurrences in which each new number is a fraction built from the last two. They conjectured for many of them that all solutions settle down to a limit. We give an order condition on the coefficients under which a simple logarithmic distance between any two positive solutions never grows. It gives one common proof of five of the conjectures, which Kulenović and Mehuljić had proved in 2012, and settles part of the parameters in three more.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0086/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Amleh, Camouzis and Ladas, On the dynamics of a rational difference equation, Parts 1 and 2, International Journal of Difference Equations 3 (2008): Conjectures 12.1, 3.7 and 11.1 (also 2.2, 8.1, 14.1, 16.1, 19.1)](http://campus.mst.edu/ijde/contents/v3n2p1.pdf).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 3, 2026-12-25**

- The short formula at the head of the page left out the condition that the six coefficients are not negative. Without it the formula is false. The theorem in the text and in Lean always had this condition.
- The convergence results for part of the parameters in Conjectures 14.1, 16.1 and 19.1 follow in about a dozen lines from two published theorems, one of Camouzis and Ladas and one of Janowski and Kulenović. The text now says so and shows how.
- The last section listed these three conjectures as open outside our ranges. That was too strong. Theorems in the source settle some of the rest, and the text now gives an example.
- The text and the page on the Lean file said more about seven of the eight equations than Lean checks. For these Lean checks that each solution has a positive limit. That it is the same limit for all solutions, and that it is stable, follows from the general theorem.
- The summary now says that the distance shrinks within two steps unless it is zero, and the subtitle speaks of positive solutions.
- A comment at the top of the Lean file still says that equation 11 is treated for all parameters. That is wrong: the theorem there needs A to be smaller than α, as the text and the Lean statement say.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- Version 1 was wrong about what is new. It called the proofs of three conjectures a candidate discovery, and a paper of 2016 the probable proof of two more. M. R. S. Kulenović and M. Mehuljić had proved all five in 2012. We had overlooked their paper, although a paper that we cite names it.
- The study is now called a note. The title, the summary, the text and the page on earlier work say that the five conjectures were settled before. This study gives another proof of them, with one distance for all.
- For part of the parameters in three more conjectures we still found no earlier proof.
- No theorem, proof or Lean file changed.

Earlier versions: [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0086-v2/research/OAMD-2026-0086), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0086-v1/research/OAMD-2026-0086)
