# AI reviews

Separate AI sessions examined this study. None of them wrote it, with two exceptions: the session that proved the claims without seeing our proof found the stronger loss term in Section 10, and the session that reviewed earlier work found the route through entropy inequalities and wrote the passage about it at the end of Section 5. Where a reviewer supplied a passage or an argument for the text, `AI_DISCLOSURE.md` says so. Other sentences may use wording that a reviewer proposed. The reviews summarised below ran on Claude Opus 5.6, the same model
that prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session re-derived all three theorems and tested the third one exhaustively in small cases with its own program. It found that the text claimed more for our computer check than the program does. The sentence is corrected; the theorem is not affected.

## Earlier work

This session found that the main results can be deduced in half a page from published entropy inequalities of Chao and Yu. The study is therefore a note, and it explains this shorter route.

## Independent re-derivation

This session was given only the claims and proved each of them again. It confirmed that one condition in the second theorem is needed, because the statement is false without it. The study states the condition.
