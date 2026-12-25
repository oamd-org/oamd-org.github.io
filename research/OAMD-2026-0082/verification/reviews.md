# AI reviews

Separate AI sessions examined this study. None of them wrote it. Where a reviewer supplied a passage or an argument for the text, `AI_DISCLOSURE.md` says so. Other sentences may use wording that a reviewer proposed.
The review of the mathematics ran on Claude Opus 5.5 and 5.6, and the other two reviews ran on Claude Opus 5.6.
This is the family of models that also prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session derived every step again, compared the Lean statements with the text, and the bounds also with its own Lean version, and tested the lower bounds on 1086 functions with exact arithmetic. It found an incomplete reason in one step, a wrong sentence about how Lean proves the bounds, and a missing credit to work of 1973. All three are corrected.

## Earlier work

This session found no earlier proof for matrices of every size. It found that one step, a formula for the coefficients, follows from a theorem of 1973, and that the proofs combine known theorems, apart from a short argument on the cases of equality that it did not find elsewhere. The study is therefore a note and claims no discovery, and it credits that theorem. The session did not read the paper of 1973 itself.

## Independent re-derivation

This session was given only the claims and proved them again. For the lower bounds and the cases of equality it found a different proof, by comparing measures instead of using Oppenheim's inequality. All claims were confirmed, and no further condition was needed.
