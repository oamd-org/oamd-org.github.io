# AI reviews

Three separate AI sessions examined this study. None of them wrote it. Some sentences may use wording that they proposed.
The review of the mathematics ran mostly on Claude Opus 5.5, and the other two reviews ran on Claude Opus 5.6.
This is the family of models that also prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session re-derived both theorems, compared the definitions with the source and the Lean statements with the text, and recomputed the best guarantees for three to six candidates in exact arithmetic. It found no error and required no change. The value for eight candidates comes from an earlier study of this series; the session did not recompute it.

## Earlier work

This session found that much is known: the case of the total distance goes back to Frank and Lederer, and several lower bounds for the median were published before. It asked for one missing credit, to a lower bound in a preprint of December 2026, which is now in the text. The step for the median was not found elsewhere. The study is a note.

## Independent re-derivation

This session was given only the claims and proved both theorems again. The claims it received first described the median wrongly for an even number of voters. The session noticed this and showed that the first theorem is false in that reading. With the definition that the study uses, it confirmed everything.
