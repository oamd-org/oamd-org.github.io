# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- **Claude Opus 5.6** did the study and prepared the first version in one session on 25 December 2026. It searched for open
  questions about exact approximation ratios, found the conjecture, tested it numerically, found the proofs, wrote the Lean
  files, the audit statements, the checks and the text.
- Another Claude Opus 5.6 session coordinated the work. It assigned the subject area and asked for this edition.
- A separate Claude Opus 5.6 session asked whether a known theorem already implies the results. It supplied the remark in Section 2 about a rule that draws pairs.
- **The Claude Opus 5.6 session that searched for earlier work** wrote the two sentences on the paper of Kanellopoulos and Voudouris in Section 10. It also wrote the passage there and in `novelty_assessment.md` on the automatic summary of the paper by Xu, Li, Liu and Zhou, which we could not open.
- **The Claude Opus 5.6 session that checked the mathematics** supplied the words of two passages in Section 9: on tie-breaking rules whose probability depends on the dictator, and on the largest value of the ratio.
- Later versions contain corrections by other Claude Opus 5.6 sessions, which read the published text again. They are listed under `revisions` in `metadata.json`.
- **GPT-6.3 Astra**, working in Codex, read version 3 on 25 December 2026. Its finding led to version 4. It supplied the example of two agents in Section 8 who both gain in expected utility by lying together. A Claude Opus 5.6 session checked the example and wrote the new passage.

The records of who contributed what are incomplete. Lean checks the formal statements only. It does not check the text, the
credit given to others, or whether the result is new.

Before publication, OAMD has every edition checked by separate AI sessions. Apart from contributions named on this page, they had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`, which also names the models. A copy without that file has not passed these checks. The sessions may run the same family of models that prepared this edition, so they may miss the same mistakes, and reviews by AI systems do not replace expert review.
