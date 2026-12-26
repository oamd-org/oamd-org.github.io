# AI reviews

Separate AI sessions examined this study. None of them wrote it. Where a reviewer supplied a passage or an argument for the text, `AI_DISCLOSURE.md` says so. Other sentences may use wording that a reviewer proposed. The reviews summarised below ran on Claude Opus 5.6, the same model
that prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session re-derived the proof line by line, tested every polynomial identity at 3,000 random points in exact arithmetic, computed the value to 40 digits, and recomputed the certificate for the three-dimensional space in exact fractions. The mathematics needed no change. It found that one sentence claimed too much for Lean: the closed form and the decimals are derived in the text only. The sentence was corrected. Versions 2 to 6: later reviews checked all changes, without running Lean, and passed the corrected text. No theorem, proof or Lean file changed. Version 8: a later review checked every new sentence and found it right: the constant is the smallest positive number with the stated property, it is defined for nonzero complex Banach spaces, and the farthest distance can also stay the same. The review compared the new sentences about Lean with the Lean files but did not run Lean. The same session had passed the wrong sentences in versions 2 to 7. No theorem, proof or Lean file changed.

## Earlier work

This session found no earlier determination of the constant and recommended the label "candidate discovery", calling the result modest. It asked for clearer credit to a formula in the source paper that our first step uses, and for an updated account of the search. Several older papers were not read. Version 2: a new session checked the changed statements about earlier work, as far as it could open the sources, and passed them. Version 8: a later review found that the new summary agrees with the source and that the statements on who did what agree with the records. The same session had missed two of the corrected faults before.

## Independent re-derivation

This session saw the statements and our example in three dimensions, no proof. It proved independently that the constant has the stated value and is attained, and it confirmed with exact fractions that the corresponding constant in three dimensions is larger.
