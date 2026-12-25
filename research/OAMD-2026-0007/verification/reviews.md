# AI reviews

Three separate AI sessions examined this study. None of them wrote it. Some sentences may use wording that they proposed. All three ran Claude Opus 5.6, the same model
that prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session re-derived the proof and compared it with the Lean statement. It wrote its own version of the theorem for ordinary graphs and proved it from the study's Lean code, and showed in Lean that a slightly stronger version is false. It found that two sentences overstated what the bound offers; these and several smaller points were corrected. It judged the result a small refinement with a narrow practical range.

## Earlier work

This session searched for earlier versions of the inequality and found none for clique sizes strictly between 2 and the largest. It asked for credit to several recent papers on labelled cliques and to the authors who introduced the labels, and all of it was added. It could not read Nikiforov's paper of 2002 in full, and very recent preprints may have been missed.

## Independent re-derivation

This session was given only the statement, not our proof. It proved every part of it independently and tested the bound on all 1,252 graphs with up to seven vertices. It pointed out that the weights are best possible for each clique size, on complete graphs, and not for every single graph.
