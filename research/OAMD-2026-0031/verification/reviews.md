# AI reviews

Three separate AI sessions examined this study. None of them wrote it, with one exception: the session that proved the claims without seeing our proof suggested Example 5. Some sentences may use wording that they proposed. All three ran Claude Opus 5.6, the same model
that prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session re-derived the two theorems, the end points and the jump, and compared the definitions with the 2004 source. It asked for three corrections, which are in the text: one sentence about modes without output was false, the Lean statements cover one input and one output only, and one remark had to be listed as not checked by Lean.

## Earlier work

This session found that a 2026 preprint by Cao already answers the 2004 question: the gain need not be convex, smooth or continuous. The study therefore became a note that credits this work prominently and names only what is added: simpler examples with exact gain curves, and the Lean proof. It corrected a date and completed the list of papers we could not read.

## Independent re-derivation

This session was given only the claims and the definitions, not our proof. It confirmed that the gain curve is neither convex nor continuous in general, with its own derivation of both examples.
