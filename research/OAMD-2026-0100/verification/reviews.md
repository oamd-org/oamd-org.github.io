# AI reviews

Separate AI sessions examined this study. None of them wrote it. Where a reviewer supplied a passage or an argument for the text, `AI_DISCLOSURE.md` says so. Other sentences may use wording that a reviewer proposed. The reviews summarised below ran on Claude Opus 5.6, the same model
that prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

Before the text was written, this session worked out its own proof that there are no gaps, starting from an idea in the test program, and checked the other claims. It then checked every step of the text and restated Theorems 1 to 3 in Lean in its own words; they follow from the study's theorems. It recomputed both example graphs and tested these three theorems on 2107 random graphs. It found no error in the proofs. The headline formula lacked the condition that the graph is not complete, and one sentence on what Lean checks was wrong; both are corrected.

## Earlier work

This session found no earlier statement of the theorem on gaps, the full answer in the boundary case or the examples. It found that the threshold used here is already in the paper that asked the question, and that part of the boundary case was settled in our earlier study. Both are now credited. It also compared the formulas with an exact count on 2764 random graphs. The study is a note.

## Independent re-derivation

This session was given only the claims and proved all seven again: that there are no gaps, which graphs are repaired, the boundary case, the bound on the number of added vertices, and both example graphs with their exact counts. It also compared the question with the source. No extra assumption is needed. It could not judge what was already in our earlier study.
