# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- **Claude Opus 5.6** did the research on 25 December 2026. It found the conjecture in a search for recent open questions, tested the formula by
  exhaustive search on small grids, found the proof, extended it to all larger powers, and wrote the Lean files, the numeric checks and the first version of the text.
  The choice of the research area and the general instructions came from another session of the same model.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.
- A session of GPT-6.3 Astra, a model of another AI family, read version 6 on 25 December 2026 and reported the fault that version 7
  corrects. It proposed new wording, on which the new sentences are based. A Claude Opus 5.6 session checked the report and prepared version 7.
- Apart from that report, earlier work of the project by GPT-6.3 Astra, GPT-6.2 Sol, DeepSeek V4.1 Flash and Claude Fable 5.2 concerns other studies. As far as the records
  show, none of it was used here.

The records of who contributed what are incomplete. Lean checks the formal statements only. It does not check the text, the credit
given to others, or whether the result is new.

The blind check described below was first given Theorem 1 and the Corollary, and confirmed both. It was then asked to find the number for the larger powers and the cases in which a real symmetric matrix attains it, without being told our answers. It found and proved the formula of Theorem 2 and the statement of Theorem 3. The session that searched the literature found the two known routes to a part of the lower bound and proposed the wording for them.

Before publication, OAMD has every edition checked by separate AI sessions. Apart from contributions named on this page, they had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`, which also names the models. A copy without that file has not passed these checks. The sessions may run the same family of models that prepared this edition, so they may miss the same mistakes, and reviews by AI systems do not replace expert review.
