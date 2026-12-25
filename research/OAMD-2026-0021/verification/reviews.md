# AI reviews

Three separate AI sessions examined this study. None of them wrote it. Some sentences may use wording that they proposed. All three ran Claude Opus 5.6, the same model
that prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session re-derived both proofs and checked the Lean statements. It found that the failing start is delicate: in numerical tests, starts extremely close to it converge. The text now says so in the summary and in Section 9, with a test program. After the literature changes it also proved the short argument about earlier examples for condition numbers from 100 on, and confirmed it in exact arithmetic.

## Earlier work

This session found that convergence below the threshold and three-point cycles entered with a push were already known. For version 4 it confirmed that failure from rest follows from those cycles by a short argument, which it found nowhere in print. On its advice the study is a note now. It adds an explicit formula.

## Independent re-derivation

This session was given only the two claims and the source, not our proof. It proved both independently, with its own explicit function for every condition number in the range, end point included. It also noted that the second claim was already known.
