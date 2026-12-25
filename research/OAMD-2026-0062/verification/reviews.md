# AI reviews

Three separate AI sessions examined this study. None of them wrote it, with one exception: the session that proved the claims without seeing our proof supplied the two examples in Section 2 and the second argument in Section 8. Some sentences may use wording that they proposed. All three ran Claude Opus 5.6, the same model
that prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session re-derived every line of the proof, recomputed the examples with exact fractions and compared the Lean statements with the text. It found no error in them. It asked for three short additions, among them that the measured size must be convex and that one step from the matrices to averages is written only.

## Earlier work

This session found a third proof of the Runge–Kutta case, and the question itself as an open problem in a thesis of 2009. It also found that the theorem follows from the Runge–Kutta theorem in half a page. The study now gives this argument, says so in its summary and calls its result small. No earlier proof was found. For version 3 it corrected a sentence on two proofs in the paper of Gottlieb and coauthors that it had suggested itself.

## Independent re-derivation

This session was given only the claim and proved it in a different way, with random walks and a variance argument. It showed by two examples that the bound fails if some evaluations are not counted, or if a finishing formula is allowed. The study now states both conventions in the theorem and prints both examples.
