# AI reviews

Separate AI sessions examined this study. The mathematics reviewer for version 4 supplied wording. A literature reviewer of a draft of version 5 pointed out the earlier clique cover and a consequence of the edge bound of Loh and coauthors. The session counts below cover the reviews that passed the published versions. Other sessions examined drafts. Where a reviewer supplied a passage or an argument for the text, `AI_DISCLOSURE.md` says so. Other sentences may use wording that a reviewer proposed.
The review of the mathematics took two sessions, the first on Claude Opus and the second on GPT-6.3 Astra, the review of earlier work took two sessions, the first on Claude Opus and the second on GPT-6.3 Astra, and the independent proof ran on Claude Opus. This edition was prepared with Claude Opus and GPT-6.3 Astra. Reviews that ran on the same family of models may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

I rederived the triangle bound and checked how the density and clique bounds follow. Lean accepted my formulation using common neighbours and rejected a strict inequality that fails for graphs without edges. I reproduced the numerical examples and tested every labelled graph through six vertices. The upper limit on the exponent relies on the cited earlier study.

## Earlier work

I independently checked the seven cited works, the earlier study’s construction and the distinction between fixed and uniform constants. The 2002 theorem already implies a stronger bound, so the note label is justified. I found no necessary correction in version 5. Some publisher links, historical search records and the earlier study’s online publication date remained independently unverified.

## Independent re-derivation

This session was given only the main inequality and proved it again with a shorter argument. Its proof gives a constant below 1.7 in place of 9. The note mentions this, but the proof that Lean checked is the one with 9.
