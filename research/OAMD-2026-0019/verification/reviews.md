# AI reviews

Three separate AI sessions examined this study. None of them wrote it, with one exception: the session that reviewed earlier work also worded several passages on earlier work, in Section 10 and in `novelty_assessment.md`. Some sentences may use wording that they proposed.
The independent proof ran on Claude Opus 5.5, and the other two reviews ran on Claude Opus 5.6.
This is the family of models that also prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session re-derived every step of the proof and found no gap. Its own programs agreed with the table of exceptional cases for edge sizes 4 to 72 and 127 to 130, and with all tested least orders for sizes 2 to 20. It wrote its own version of the main statements in Lean and proved them from ours; a deliberately false version failed. Version 1 needed no changes. For version 3 it checked the changed credit for the degree conditions.

## Earlier work

This session found that a thesis and other earlier work cover part of the setting. It advised a note because the question is our own and the main term repeats our study 0003. It asked for more credit in several places and corrected one of its own sentences about the thesis. It lists the searches it could not make. For version 3 it checked the credit to Liu, Meng and Tian, whose paper nobody here has opened.

## Independent re-derivation

This session was given only the four claims and the definitions, not our proof. It proved all four for every edge size, including the table of exceptional cases, and an exhaustive computation for edge sizes up to 129 agreed. It found no hidden assumption.
