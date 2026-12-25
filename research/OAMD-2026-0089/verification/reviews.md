# AI reviews

Three separate AI sessions examined this study. None of them wrote the proofs, but two of them also wrote text that is in the study: most of Section 6 on earlier work, and a few sentences in Sections 3 and 7. Some sentences may use wording that they proposed.
The review of the mathematics ran mostly on Claude Opus 5.5, and the other two reviews ran on Claude Opus 5.6.
This is the family of models that also prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session checked every step of the proof line by line, compared the Lean statements with the question in the source and tested the theorem with its own program. It found no error in the proof. It asked for one clearer explanation in the worked example, which was changed.

## Earlier work

This session found that the case of a single digit sum was already known: it follows from a theorem of Dartyge and Tenenbaum (2005), which could also replace most of our proof for repeated digit sums. The summary and the section on earlier work now say so. It found no earlier statement for repeated digit sums.

## Independent re-derivation

This session was given only the claims and proved them in its own way, for one digit sum and for any number of repetitions, with a large computer test. It also found published theorems from which the case of a single digit sum follows. The study now credits them.
