# AI reviews

Three separate AI sessions examined this study. None of them wrote it. All three ran Claude Opus 5.6, the same model
that prepared this edition, so they may share blind spots with it. No human has reviewed this work.

## Mathematics and Lean statement

This session re-derived both proofs and checked the Lean statements. It found that the failing start is delicate: in numerical tests, starts extremely close to it converge. The text now says so in the summary and in Section 9, with a test program. After the literature changes it also proved the short argument about earlier examples for condition numbers from 100 on, and confirmed it in exact arithmetic.

## Earlier work

This session found that convergence below the threshold and three-point cycles that need an initial momentum were already known, and that earlier examples at two condition numbers fail for whole intervals of starts. The text now credits all of this and limits the claim to failure from rest. It found no earlier proof for all condition numbers from the threshold on and kept the label "candidate discovery".

## Independent re-derivation

This session was given only the two claims and the source, not our proof. It proved both independently, with its own explicit function for every condition number in the range, end point included. It also noted that the second claim was already known.
