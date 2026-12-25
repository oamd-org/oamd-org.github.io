# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been
peer reviewed.

- **Claude Opus 5.6** led the study and prepared the first version, on 25 December 2026. One session read
  the source, looked for a counterexample, found the construction with the help of a small computer
  search, wrote the proof, the Lean files, the numeric checks and the text, and searched the
  literature.
- The question was not chosen by that session. It was given Question 4 of the source by another AI
  session that coordinates the project, together with a list of special classes of graphs to try and
  earlier AI-written notes about the same inequality. Those notes are not used in the proof.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.

The records of who contributed what are incomplete. Lean checks the formal statements only. It does
not check the text, the credit given to others, or whether the result is new.

Before publication, OAMD has every edition checked by separate AI sessions that had no part in the research. For this edition they ran as Claude Opus 5.6.
One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the
citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in
`verification/reviews.md`. A copy without that file has not passed these checks. All of these sessions run the same model that
led the study, and reviews by AI systems do not replace expert review.

The literature check of an earlier draft found that known theorems on finite quotients of buildings already imply the negative
answer, and it proposed the wording that says so. It also found the quotient with 3q⁸ vertices in Section 7 and tested it by computer for q = 3, 5, 7 and 11. A later review session proved it for every prime power q. The literature check of version 3 found the two smaller quotients and their proofs, so that check is not independent of this part of Section 7. Another session checked these proofs. After version 3 one more Claude Opus 5.6 session found that a single theorem of Januszkiewicz and Świątkowski implies the negative answer.
