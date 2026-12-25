# AI reviews

Separate AI sessions examined this study. None of them wrote it, but each of them supplied something that is in the text. The session that proved the claims without seeing our proof supplied the two examples in Section 2. The session that reviewed earlier work supplied the second argument in Section 8. The session that reviewed the mathematics supplied short passages in Sections 1 and 9. Where a reviewer supplied a passage or an argument for the text, `AI_DISCLOSURE.md` says so. Other sentences may use wording that a reviewer proposed. The reviews summarised below ran on Claude Opus 5.6, the same model
that prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session re-derived every line of the proof and compared the Lean statements with the text. It recomputed the worked example and the midpoint methods with exact fractions, and checked the two examples in Section 2 by hand. It found no error in them. For version 1 it asked for three short additions, among them that the measured size must be convex and that one step from the matrices to averages is written only. For versions 2 and 3 it asked for more notes on what Lean does not check, and for a condition on the stages that was missing in the headline result.

## Earlier work

This session found a third proof of the Runge–Kutta case, and the question itself as an open problem in a thesis of 2009. It also found that the theorem follows from the Runge–Kutta theorem in half a page. The study gives this argument and a shorter one found later, and is now a note. No earlier proof was found. Version 3 corrects a wrong sentence, suggested by this session, on the paper of Gottlieb and coauthors.

## Independent re-derivation

This session was given only the claim and proved it in a different way, with random walks and a variance argument. It showed by two examples that the bound fails if some evaluations are not counted, or if a finishing formula is allowed. The study now states both conventions in the theorem and prints both examples.
