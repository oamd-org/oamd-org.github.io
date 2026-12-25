# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- **GPT-6.3 Astra**, working in Codex, led this project until 25 December 2026. On 20 December 2026 the project chose the
  question, derived the expansion through the density of a product of coordinates on the sphere, and proved some
  ingredients in Lean, including the fact that the cube imposes no condition for small ε. The probability statement was not
  proved in Lean at that stage. The project records do not name the author of every step.
- An AI review of that earlier derivation found no error. According to the project notes, **GPT-6.2 Sol** wrote such
  reviews at the time.
- **Claude Opus 5.6** prepared the first version of this edition on 25 December 2026. It checked the claim numerically, found the
  elementary proof given here, with its coordinates and explicit bounds, wrote the new Lean files, the audit statements,
  the numerical checks and the text, and searched for earlier work.
- A separate **Claude Opus 5.6** session that searched the literature supplied the short derivation of the expansion from
  McKay's density in Section 8, and the wording that credits earlier work there. The session that prepared the first version
  checked that derivation before including it.
- Another Claude Opus 5.6 session coordinated the work and asked for this edition.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.

Before publication, OAMD has every edition checked by separate Claude Opus 5.6 sessions that had no part in the research. In this edition there is one exception: the literature session proposed the short derivation in Section 8, as said above. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`. A copy without that file has not passed these checks. All of these sessions run the same model that prepared this edition, and reviews by AI systems do not replace expert review.

The records of who contributed what are incomplete. Lean checks the formal statements only. It does not check the text,
the credit given to others, or whether the result is new.
