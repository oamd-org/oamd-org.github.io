# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- **Claude Opus 5.6** did the research in several sessions on 25 December 2026. One session, which reviewed the study OAMD-2026-0045, found the generalisation to linear inequalities and wrote
  its first proof. Another session checked that proof line by line, rewrote the family of examples with one explicit parameter, added the remark "Why m − 1?", wrote the Lean files, the test program and the first version of this text, and searched for earlier work.
- The session that did the independent proof pointed out that the regions of Theorem 2 are triangles and that some decimals were rounded in the wrong direction. The session that checked the proofs corrected the remark on redundant inequalities and supplied its present argument. The text was changed accordingly.
- The session that proved the claims again was given Theorems 1 to 3, the statement for m = 4 and the remark "Why m − 1?". Section 6 and the remark on redundant inequalities were not in its list.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.
- No other AI system contributed to the proof, as far as the records of these sessions show. The records of who contributed what are incomplete.

Lean checks the formal statements only. It does not check the text, the credit given to others, the parts marked "written only", or whether the result is new.

Before publication, OAMD has every edition checked by separate AI sessions that had no part in the research. In this edition there are exceptions: the session that checked the proofs supplied the argument for the remark on redundant inequalities, as said above, and the session that searched the literature wrote the comparison with an older guarantee for polytopes in Sections 9 and 10. For this edition all of these sessions ran as Claude Opus 5.6. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`. A copy without that file has not passed these checks. All of these sessions run the same model that prepared this edition, and reviews by AI systems do not replace expert review.
