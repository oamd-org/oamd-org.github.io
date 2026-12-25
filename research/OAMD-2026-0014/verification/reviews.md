# AI reviews

Three separate AI sessions examined this study. None of them wrote it. Some sentences may use wording that they proposed. All three ran Claude Opus 5.6, the same model
that prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session re-derived the theorems and compared them with the Lean statements. The mathematics needed no change. It proved in Lean that one of our remarks about a hypothesis was wrong, and found that the example with equality at every step should be credited to a book of Bertsekas, as the source paper itself says. Both were corrected. Version 2: a new session compared every changed sentence with the theorem and the Lean statement and passed the corrected text. No theorem, proof or Lean file changed.

## Earlier work

This session found no earlier characterisation for general functions, but it found that the statement about quadratic functions follows from a paper of Pronzato, Wynn and Zhigljavsky (2006), and that the rectangle can be computed from a formula in Taylor's thesis. The study now credits both and claims only the result for general functions. The session called the label "candidate discovery" defensible, but only narrowly. Version 2: a new session checked the changed statements about earlier work, as far as it could open the sources, and passed them. Another session later showed that the theorems follow in about a page from known results. The study has been a note since version 3.

## Independent re-derivation

This session was given only the statements, not our proof. It proved all of them independently and tested them numerically. It found one boundary case: the sentence about N steps fails if the method starts at the minimum itself, where nothing moves. The condition was added to the text; the Lean statement already had it.
