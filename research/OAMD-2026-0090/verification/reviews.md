# AI reviews

Separate AI sessions examined this study. None of them did the research, but some of them supplied parts of the text. Two short arguments in Section 7 came from the session that reviewed earlier work. Where a reviewer supplied a passage or an argument for the text, `AI_DISCLOSURE.md` says so. Other sentences may use wording that a reviewer proposed.
The review of the mathematics ran on Claude Opus 5.5 and 5.6, and the other two reviews ran on Claude Opus 5.6.
This is the family of models that also prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session checked the whole proof, compared the Lean statements with the text and tested the formulas. It found no error in the mathematics. It asked for the exact condition on the Kreiss constant in the summary and for one step that had been left out in the remark on Lyapunov certificates.

## Earlier work

This session did not find the constant 2 or the formula for the Kreiss constant in earlier work. It found that a public theorem on powers already implies a factor below 4, that LeVeque and Trefethen treated the exponential in 1984, and that one number in the formula belongs to known theory. The study now credits all this.

## Independent re-derivation

This session was given only the claims and proved them again in its own way, including three that Lean does not check, one of them the closed formula. It tested three of them on 400 to 60,000 random matrices each. It found no error and needed no extra assumption.
