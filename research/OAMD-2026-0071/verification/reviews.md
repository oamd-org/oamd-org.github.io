# AI reviews

Three separate AI sessions examined this study. None of them wrote it. Some sentences may use wording that they proposed.
The review of the mathematics ran mostly on Claude Opus 5.5, and the independent proof ran on Claude Opus 5.5, and the other review ran on Claude Opus 5.6.
This is the family of models that also prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session re-derived both theorems, compared the Lean statements with the text and tested the claims with its own exact program. It found no error in the main proofs. It asked for clear labels on two statements that Lean does not check, and for one missing step in a side argument: that none of the blocks is empty. All of this is in the text now. For version 3 it checked the condition t ≥ 3, which another AI session had found missing in the statement of Theorem B.

## Earlier work

This session confirmed the quotations and found no earlier answer. It pointed out that the failure of equality follows quickly from the authors' own proof, so the study now says that its contribution is the size of the gap. Open risk: a thesis by one of the authors, a likely place for an earlier remark, could not be read. For version 3 it checked the corrected sentences.

## Independent re-derivation

This session was given only the claims and proved all three again: the bound for every t from three on, its decay when the number of indices grows, and that the six permutations are the only case with the value one half. It also found a false sentence in our text about the case where the number of indices equals t. That sentence is corrected.
