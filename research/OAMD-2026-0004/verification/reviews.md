# AI reviews

Three separate AI sessions examined this study. None of them wrote it. Some sentences may use wording that they proposed. All three ran Claude Opus 5.6, the same model
that prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session re-derived every step, checked the statements on all graphs with 3 to 5 vertices and on 1,500 random larger ones, and restated Theorem 1 in basic terms and proved it from the study's Lean code. It found that the headline formula had been displayed without its condition, and asked for a clearer account of what the numerical test does. All changes were made. It also tested the counterexample of the companion study OAMD-2026-0015 with its own program.

## Earlier work

This session searched for an earlier answer to the question about universal vertices and found none. It checked every statement about the source paper and noticed that one inequality printed there fails for a path on three vertices, which does not affect this study. It asked for corrections to the summary and to the credit for one bound, and they were made.

## Independent re-derivation

This session was given only the statements, not our proof. It proved that the inequality survives when universal vertices are added, that it becomes strict unless the graph is complete, and the bound on missing edges, all with its own arguments. It also showed that enough universal vertices always repair the inequality, with an explicit number.
