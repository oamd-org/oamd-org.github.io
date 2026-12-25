# AI reviews

Three separate AI sessions examined this study. None of them wrote it. Some sentences may use wording that they proposed. All three ran Claude Opus 5.6, the same model
that prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session re-derived every step of the proof and compared the text with the Lean statements. It restated both theorems with matrices and derived them from the study's Lean code. It also proved in Lean that the condition on n and d cannot be dropped. It asked for three wording changes, including one false line in the theorem table. All were made and it then passed the final text.

## Earlier work

This session searched for earlier versions of the bound. It found the ingredients in the literature but no earlier statement of the general bound. It asked for credit to Gurvits and Samorodnitsky, and it noticed that the short public summary left out the limit on the energies, without which the claim is false. Both were corrected. It could not open Welch's 1974 paper or that of Gurvits and Samorodnitsky.

## Independent re-derivation

This session was given only the statement, not our proof. It confirmed the upper bound and the exact values, and judged the proof a routine combination of known tools. That is why this study is a note. It also stressed that the bound need not be the exact value when no suitable equiangular lines exist.
