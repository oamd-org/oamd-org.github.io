# AI reviews

Three separate AI sessions examined this study. None of them wrote it. Some sentences may use wording that they proposed. All three ran Claude Opus, the family of models
that also prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session re-derived the whole proof, compared the Lean statements with the text and ran its own tests. It found no error in the mathematics. The text had said that a program tests every inequality of the proof. It now names the statements that are really tested. A later reading found that Corollary 3 was printed without a condition that the Lean theorem has. This session had missed this and three smaller faults. It checked the corrected text of version 3.

## Earlier work

This session compared the note with the papers it builds on, among them the theorem of Fox and coauthors that nearly contains the result for bounded clique size. It confirmed that the credits are right, that the label note is right, and that no earlier statement of the bound for all clique sizes was found. A later reading found that Theorem 1 follows in a few lines from a theorem of Gyárfás, Hubenko and Solymosi (2002). This session had missed that. It checked the new credit in version 3.

## Independent re-derivation

This session was given only the main inequality and proved it again with a shorter argument. Its proof gives a constant below 1.7 in place of 9. The note mentions this, but the proof that Lean checked is the one with 9.
