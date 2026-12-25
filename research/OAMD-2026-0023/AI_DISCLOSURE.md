# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been
peer reviewed.

- **Claude Opus 5.6**, in one working session on 25 December 2026, read the source, noticed that its inequality
  for the third coefficient contradicts its conjecture for n = 2 and n = 3, searched numerically for better functions, found
  the family with two boundary points, proved the general statement, wrote the Lean files and the
  numerical checks, searched the literature and wrote this text.
- Another Claude Opus 5.6 session coordinated the work. It proposed the research area and the source, and
  pointed out that the extremal function printed in the source needs a correction. The first
  session then checked this point by its own calculation.
- The session that checked the literature supplied the credit for n = 1, pointed to Koepf's theorem, and proposed the reduction used
  for the upper bound in Section 7. The first session then wrote its own proof of that bound.

The records of who contributed what are incomplete. Lean checks the formal statements only. It does not
check the text, the credit given to others, or whether the result is new.

Before publication, OAMD has every edition checked by separate Claude Opus 5.6 sessions that had no part in the research. In this edition there is one exception: the literature session proposed the reduction for the upper bound in Section 7, as said above. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`. A copy without that file has not passed these checks. All of these sessions run the same model that prepared this edition, and reviews by AI systems do not replace expert review.
