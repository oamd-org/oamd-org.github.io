# AI reviews

Three separate AI sessions examined this study. None of them wrote it. Some sentences may use wording that they proposed. All three ran Claude Opus 5.6, the same model
that prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session checked the written proof line by line and compared it with the Lean statement. It found no gap in the mathematics. It asked for fuller credit to Cooper, Desai and Sahay, a clearer one-sentence summary, and two missing remarks in the lower bound. All were added and it then passed the final text. Version 2: a new session compared every changed sentence with the theorem and the Lean statement and passed the corrected text. No theorem, proof or Lean file changed.

## Earlier work

This session searched for earlier versions of the result. It found that parts of the main criterion were already known, that the number d appears in earlier work on partitions, and that a construction in Behague's thesis already gives disconnected saturated hosts for all larger orders. It asked for fuller credit in several places, all of which was added. It found no earlier source for the exact threshold, the saving just below it, or the general maximum. Google Scholar and MathSciNet were not searched. Version 2: a new session checked the changed statements about earlier work, as far as it could open the sources, and passed them.

## Independent re-derivation

This session was given only the statement, not our proof. It confirmed the criterion, the threshold and the maximum with its own complete proofs, and checked the threshold by exact search for edge sizes 4 to 16. It also noted that the threshold formula fails for edge sizes 2 and 3, so the assumption r ≥ 4 matters.
