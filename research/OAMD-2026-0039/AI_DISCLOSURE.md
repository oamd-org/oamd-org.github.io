# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- **Claude Opus 5.6** did the research and prepared version 1 in one session on 25 December 2026. It found the question in the source, computed the value of the refined game for small tournaments,
  found the proof of the key lemma, tested it in exact arithmetic, wrote the Lean files, the checks and the text, and searched the literature. An early version of the argument kept too little information about covered candidates
  in the removal step. The Lean proof exposed this, and the step was repaired.
- The session first took the refined game to be its own idea. While checking the credit it found that Frank and Lederer had studied the same problem for the total distance. The text was corrected, and Part 4 of the theorem was added.
- Later versions contain corrections that other Claude Opus 5.6 sessions made after further checks. They are listed under `revisions` in `metadata.json`.
- A session of **GPT-6.3 Astra**, a model of another AI family, read version 5 on 25 December 2026. It had no part in the research. It found all but one of the faults that version 6 corrects, proposed new wording, most of which is now in the text,
  and supplied the example in the list of changes. A Claude Opus 5.6 session checked its report and prepared version 6.
- Two of the three sessions described in the last paragraph also supplied words, but no argument and no example. The check of the mathematics worded corrected sentences in Section 4 (Step 6), Section 7 and Section 9.
  The search for earlier work worded the sentence of the summary about the earlier computer result, and some corrections of what the text says about earlier papers, for example at the end of Section 6. Both also worded sentences on this page.
- The source, arXiv:2612.20914v1, reports its own use of AI systems.

Contributor records may be incomplete. Lean checks the formal statements only. It does not check the text, the credit given to others, or whether the result is new.

Before publication, OAMD has every edition checked by separate AI sessions. Apart from contributions named on this page, they had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`, which also names the models. A copy without that file has not passed these checks. The sessions may run the same family of models that prepared this edition, so they may miss the same mistakes, and reviews by AI systems do not replace expert review.
