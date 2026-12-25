# AI reviews

Separate AI sessions examined this study. None of them wrote it. Where a reviewer supplied a passage or an argument for the text, `AI_DISCLOSURE.md` says so. Other sentences may use wording that a reviewer proposed.
The review of the mathematics ran on Claude Opus 5.5 and 5.6, the independent proof ran on Claude Opus 5.5, and the other review ran on Claude Opus 5.6.
This is the family of models that also prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session re-derived both theorems, compared the Lean statements with the text and tested the claims with its own exact program. It found no error in the main proofs. It asked for clear labels on three statements that Lean does not check, and for one missing step in a side argument: that none of the blocks is empty. All of this is in the text now. It had missed that Theorem B needs the condition t ≥ 3. Another AI session found this, and version 4 has it throughout.

## Earlier work

This session confirmed the quotations and found no earlier answer. It pointed out that the failure of equality follows quickly from the authors' own proof, so the study now says that its contribution is the size of the gap. Open risk: a thesis by one of the authors, a likely place for an earlier remark, could not be read. In version 4 it checked that the sentences about the value 1/2 have the condition t ≥ 3 where they need it.

## Independent re-derivation

This session was given only the claims and proved all three again: the bound for every t from three on, that the six permutations reach the value one half, and that this is the only case. Its value for the case where the number of indices equals t showed that a sentence in our text was false. It is corrected.
