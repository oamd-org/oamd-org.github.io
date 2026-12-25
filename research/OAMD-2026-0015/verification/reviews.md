# AI reviews

Three separate AI sessions examined this study. None of them wrote it. All three ran Claude Opus 5.6, the same model
that prepared this edition, so they may share blind spots with it. No human has reviewed this work.

## Mathematics and Lean statement

This session re-derived the whole proof, confirmed that it works for every odd prime power, including powers of 3, and rebuilt the graphs for q = 3, 5, 7, 9 and 11 with its own program. It checked the comparison with the source's inequality exactly at q = 9, where the excess is small. It asked for one correction: one inequality holds for every graph in the family but is checked in Lean only for arbitrarily large primes, and the text now says so.

## Earlier work

This session found no earlier paper that answers the question. It did find that the negative answer already follows from known theorems on finite quotients of buildings, published by 2007, although nobody seems to have said so. The study now states this prominently and claims only the small explicit family, its elementary proof and the exponent 4/5. The session also corrected the credit for the matrices we started from and added known upper bounds.

## Independent re-derivation

This session was given only the statements and the source paper, not our proof. It proved for all odd prime powers that the graphs have no induced four-cycle and that the source's inequality fails exactly from q = 9 on, and it checked small cases with its own program, completely for q = 3, 5, 7 and 9.
