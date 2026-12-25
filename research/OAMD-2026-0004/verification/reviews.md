# AI reviews

Separate AI sessions examined this study. None of them wrote it. Where a reviewer supplied a passage or an argument for the text, `AI_DISCLOSURE.md` says so. Other sentences may use wording that a reviewer proposed. The reviews summarised below ran on Claude Opus 5.6, the same model
that prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session re-derived every step, tested most statements on all graphs with 3 to 5 vertices and on 1,500 random larger ones, and restated Theorem 1 in basic terms and proved it from the study's Lean code. It found that the headline formula had been displayed without its condition, and asked for a clearer account of what the numerical test does. All changes were made. Like the review of earlier work, it passed four sentences on the source that left out a condition. Version 2 repairs them. It also tested the counterexample of the companion study OAMD-2026-0015 with its own program, but for triangles and four-cycles only at about one in a hundred of its vertices.

## Earlier work

This session searched for an earlier answer to the question about universal vertices and found none. It confirmed that one inequality printed in the source paper fails for a path on three vertices, which does not affect this study. It passed four sentences on the source that left out a condition. Version 2 repairs them, two at its request.

## Independent re-derivation

This session was given only the statements, not our proof. For graphs without induced four-cycles it proved in its own way that the inequality survives when universal vertices are added, that it becomes strict unless the graph is complete, and the bound on missing edges. It also gave a number of universal vertices that repairs the inequality.
