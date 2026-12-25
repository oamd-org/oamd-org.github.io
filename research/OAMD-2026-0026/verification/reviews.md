# AI reviews

Three separate AI sessions examined this study. None of them wrote it, with one exception: the session that reviewed earlier work supplied the short derivation in Section 8 and the wording there that credits earlier work. Some sentences may use wording that they proposed. All three ran Claude Opus 5.6, the same model
that prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session re-derived every step of the proof and the short derivation from the 1933 density. It also computed the probability with its own numerical integration for five values of ε, in agreement with the formula. It checked that the Lean statement concerns the true probability. It asked for two corrections of wording, one about a set of volume zero and one about the list of parts not covered by Lean, and confirmed them.

## Earlier work

This session found that the expansion follows in a few lines from a density published by McKay in 1933, and supplied that short derivation. The study therefore became a note that credits the earlier work and names only what is added. Because this session proposed the derivation, the mathematics reviewer checked it separately.

## Independent re-derivation

This session was given only the two claims and the definitions, not our proof or the source. It proved both by a different route and found that the bounds hold with a smaller constant than the one we state.
