# AI reviews

Separate AI sessions examined this study. None of them wrote it. Where a reviewer supplied a passage or an argument for the text, `AI_DISCLOSURE.md` says so. Other sentences may use wording that a reviewer proposed. The reviews summarised below ran on Claude Opus 5.6, the same model
that prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session re-derived the written proof line by line, confirmed the algebraic identities with computer algebra, and compared the statement with the Lean code. It wrote parts 1 and 2 of the theorem and the bound in part 3 in its own basic terms and proved them from the study's Lean code; a false version with a different constant was rejected. It asked for three corrections to the text, which were made. For a specialist it judged the result small and clean. Version 2: a new session compared every changed sentence with the theorem and the Lean statement and passed the corrected text. No theorem, proof or Lean file changed.

## Earlier work

This session searched for earlier proofs. Another author, Zixuan He, had announced the wider conjecture for all even degrees on 13 December 2026, in a preprint whose full text we could not obtain. The study therefore claims only the sharp constant in degree six and the case of equality, which the abstract of that preprint does not mention. If its full text contains them, this study will become a verified note. The session also corrected two credits to Eriksson. Version 2: a new session found that no statement about earlier work had changed, and passed the text.

## Independent re-derivation

This session was given only the statement, not our proof. It confirmed the bound and the equality case with its own proof. Its argument for the sign is shorter than ours and is now used in the text, with an explanation of how it relates to the Lean proof.
