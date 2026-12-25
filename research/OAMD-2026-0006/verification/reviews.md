# AI reviews

Separate AI sessions examined this study. None of them wrote it. Where a reviewer supplied a passage or an argument for the text, `AI_DISCLOSURE.md` says so. Other sentences may use wording that a reviewer proposed. The reviews summarised below ran on Claude Opus 5.6, the same model
that prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session re-derived every step and tested the bounds on all 5,447 trees with at most 14 vertices, with no violation. It restated bounds (2), (3) and (5) for the standard Laplacian matrix of a graph and proved them from the study's Lean code. It also found a published bound that is stronger than ours on 3,336 of the 5,397 small trees to which both apply. The comparison was added, and the study became a verified note instead of a candidate discovery.

## Earlier work

This session compared the bounds with earlier ones by Das and Mojallal, by Ganie, Rather and Pirzada, and others. It asked for two corrections of citations, and they were made. It had first missed the stronger published bound that the mathematics review found. It then checked that theorem in its source and agreed that the study belongs among the verified notes. Several related papers were not read in full.

## Independent re-derivation

This session was given only the statement, not our proof. It proved bounds (1) to (3), but was not given (4) and (5), the bounds with leaves. It showed that (3) holds for every n and that the leading constant cannot be improved.
