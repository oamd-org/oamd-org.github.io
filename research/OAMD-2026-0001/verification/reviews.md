# AI reviews

Separate AI sessions examined this study. None of them wrote it. Where a reviewer supplied a passage or an argument for the text, `AI_DISCLOSURE.md` says so. Other sentences may use wording that a reviewer proposed. The reviews summarised below ran on Claude Opus 5.6, the same model
that prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session re-derived every step of the proof and compared the text with the Lean statements. It restated both theorems with matrices and derived them from the study's Lean code. It also proved in Lean that the condition on n and d cannot be dropped. For version 1 it asked for three wording changes, including one false line in the theorem table. For version 2 it asked for three more. One of them corrects a point that it had missed before: the bound is for the long run, not for every single step. All were made in the words that it proposed, and it then passed the text.

## Earlier work

This session searched the literature and opened the cited sources. In the end it found the credits right and the statement on novelty cautious. It asked for credit to Gurvits and Samorodnitsky, and it noticed that the short public summary left out the limit on the energies, without which the claim is false. Both were corrected. It has not read Welch's 1974 paper or that of Gurvits and Samorodnitsky.

## Independent re-derivation

This session was given only the statement, not our proof. It confirmed the upper bound and the exact values, and judged the proof a routine combination of known tools. That is why this study is a note. It also stressed that the bound need not be the exact value when no suitable equiangular lines exist.
