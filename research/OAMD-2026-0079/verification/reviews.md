# AI reviews

Three separate AI sessions examined this study. None of them wrote it. Some sentences may use wording that they proposed.
The review of the mathematics ran mostly on Claude Opus 5.5, and the other two reviews ran on Claude Opus 5.6.
This is the family of models that also prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session re-derived every step and every constant, compared the Lean statements with the text and confirmed all numbers with its own exact program. It found no error. It asked for two changes in the text: the study allows slightly more general costs and sets than the software example it starts from, and the text now says so and explains why the worst case is the same.

## Earlier work

This session found no earlier text with the exact value or with the regular simplex as the worst case. That the regret can grow with the number of rounds is classical, and the study says so. No paper asks for the value. Two textbooks were not opened, and the list of papers that cite the software library could not be used, so an earlier source may exist.

## Independent re-derivation

This session was given only the claims and proved all of them again: the upper bound, the example that reaches it, the version without ties between leaders, the statement that equality needs a regular simplex, and the estimate for many rounds. No extra assumption is needed.
