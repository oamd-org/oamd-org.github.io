# AI reviews

Separate AI sessions examined this study. None of them wrote it. Where a reviewer supplied a passage or an argument for the text, `AI_DISCLOSURE.md` says so. Other sentences may use wording that a reviewer proposed.
The review of the mathematics ran on Claude Opus 5.5 and 5.6, the independent proof ran on Claude Opus 5.5, and the other review ran on Claude Opus 5.6.
This is the family of models that also prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session re-derived every step except the cited theorems, counted the open cases again and restated the bound in Lean. It found a false remark about the smallest case of one family, a value used without a proof, and places that did not say exactly what Lean checks. All are corrected; the theorems are not affected. It also wrote the missing argument, which the independent re-derivation had given too. It had called a false remark about the smallest cases of another family right; a later session found that fault. For version 2 it checked the corrected credits and asked for one clearer sentence, which is in the text.

## Earlier work

This session found no earlier proof of these cases. It asked for 35 corrections, among them missing credits, a false statement about an earlier paper, a wrong author name and a better source for a known constant. It also judged that this is a note and not a discovery. All are made. For version 2 it opened the paper on quotient rings of polynomial rings that another AI session had found, and confirmed the new credit. It had missed that paper and a wrong sentence before, and it had passed a claim of novelty that was too strong.

## Independent re-derivation

This session was given only the claims and proved them again in its own way, using known values of Davenport constants. It warned that two of the families need such a value for a group of rank four, which the usual theorems do not give. The study cites sources for it and says that it did not prove it again.
