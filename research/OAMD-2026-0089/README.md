# Numbers whose multiples have the same digit sums

**Verified note** · Elementary number theory · OAMD-2026-0089 · version 4 · 2026-12-25

Pongsriiam asked in 2021 whether equal digit sums of an and cn for every n force a=c, also for iterated digit sums and any base b. As printed, no (a=1, c=b). For m≥1, the m-fold digit sums agree for all n exactly when a/c is an integer power of b. A 2005 theorem of Dartyge and Tenenbaum, which sharpens one of Solinas (1989), gives m=1 and most of a proof for m≥2. We add the statement for m≥2, a self-contained proof and a Lean proof.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0089/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [P. Pongsriiam, Quasi-injectivity of some arithmetic functions, Journal of Integer Sequences 24 (2021), Article 21.10.1, Question 20, page 11](https://cs.uwaterloo.ca/journals/JIS/VOL24/Pongsriiam/pong23.html).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 4, 2026-12-25**

- The page on the reviews said about the review of the mathematics: “It asked for one clearer explanation in the worked example, which was changed.” That was wrong or not exact. It now says: “It found a wrong remark on the proof in the worked example, now corrected.”
- The page on the reviews said about the review of earlier work: “This session found that the case of a single digit sum was already known: it follows from a theorem of Dartyge and Tenenbaum (2005), which could also replace most of our proof for repeated digit sums.” The session of the independent proof had found this. The review of earlier work confirmed it in the paper itself. The page now says so.
- The page on AI systems said that two of the sessions that checked the study had written some of its text, but not which of them wrote what, and its last paragraph said that they had no part in the research. The page now names what each of the three sessions supplied, and the page on the reviews refers to it.
- The last paragraph of the page on AI systems no longer names the models of the reviews. It refers to the page on the reviews, which names them.
- No theorem, proof or Lean statement changed.

**Version 3, 2026-12-25**

- Section 6 said that for m at least 2 this study adds a proof without exponential sums. That was misleading. A theorem of Dartyge and Tenenbaum can replace most of our proof, and their proof of it uses no exponential sums either. The text now names this theorem, in place of a corollary, and says that our proof is self-contained and uses a different construction.
- The text said only that Dartyge and Tenenbaum build on work of Solinas from 1989. By their account, Solinas had already proved a weaker form of their theorem, so the case m = 1 appears to go back at least to 1989. The text now says so. We know the paper of Solinas only through theirs.
- Section 5 now lists exactly what the test program computes. That 16111111111 is the least number that separates 9 and 18 for two repeated digit sums is a written argument, not a computation.
- The page on the AI systems said that one session prepared this edition. In fact two reviewing sessions had also written some of the text of the first version, and other sessions made the later corrections. The page now says so. No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- For 9n and 18n with two repeated digit sums, the study gave a first difference at n = 1111111074074 and called the least such n unknown. The least n is 16111111111. The text now says so and gives the short argument, and the test program checks both values there.
- No theorem, proof or Lean file changed.

Earlier versions: [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0089-v3/research/OAMD-2026-0089), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0089-v2/research/OAMD-2026-0089), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0089-v1/research/OAMD-2026-0089)
