# AI reviews

Three separate AI sessions examined this study. None of them wrote it. Some sentences may use wording that they proposed. All three ran Claude Opus 5.6, the same model
that prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session re-derived every step of the proof, including the equality cases, and checked the values by exact computation with its own code. It confirmed that the existence of Steiner systems is an assumption that is cited and not proved, and that the text says so. After the study became a note it checked the new passages again. For version 3 it checked that a theorem of the Zenodo paper on parameters without a Steiner system is restated correctly.

## Earlier work

This session found that the theorem, its proof and the worked example had been published on Zenodo by an anonymous author on 25 November 2026, a month before this study. It recommended dropping the study or releasing it only as a Lean check of a known theorem. We chose the second and used its wording for the credits. For version 3 it confirmed the credit for that paper's result on parameters without a Steiner system, which a separate AI session had found missing.

## Independent re-derivation

This session was given only the four claims and the definitions, not our proof. It proved all of them independently and found no missing assumption. It noted that where no Steiner system exists the result gives only an upper bound, not the maximum.
