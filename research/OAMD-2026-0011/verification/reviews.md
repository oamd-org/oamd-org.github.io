# AI reviews

Separate AI sessions examined this study. None of them wrote it. Where a reviewer supplied a passage or an argument for the text, `AI_DISCLOSURE.md` says so. Other sentences may use wording that a reviewer proposed. The reviews summarised below ran on Claude Opus 5.6, the same model
that prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session re-derived every step, tested the constants in exact arithmetic for many cases, and proved its own versions of the two main theorems from the study's Lean code. The formulas needed no change. It found one definition that was wrong as worded for processes with hidden states: the copies must be conditioned on the process and its information, not on the process alone. The text was corrected; the Lean definition was already right. Versions 2 to 5: a new session checked the changes and passed the text. One Lean file got a new comment and two examples; no theorem or proof changed.

## Earlier work

This session found no earlier statement of the constant for stationary processes. It confirmed that the constant 2 is published and sharp and, as our notes said, that the exact constants follow in a few lines from classical prediction theory. The study says so. The session called the label "candidate discovery" fair but a close call. Version 2: a new session checked the changed statements about earlier work, as far as it could open the sources, and passed them. Another session later found that a formula published in 2021 gives the constant for finite memory. The study has been a note since version 3.

## Independent re-derivation

This session was given only the statements, not our proof. It proved the bound, its strictness and its optimality independently, and derived the exact constant for finite memory by itself. A variant it also looked at, memory of any m lags with gaps, stayed unproved; this study does not claim it.
