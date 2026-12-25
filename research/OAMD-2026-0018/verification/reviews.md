# AI reviews

Three separate AI sessions examined this study. None of them wrote it. Some sentences may use wording that they proposed. All three ran Claude Opus 5.6, the same model
that prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session re-derived every step of the proof and confirmed the bound, the graphs that attain it and the uniqueness statement. A brute-force computation up to 10 vertices agreed, and three deliberately false versions of the Lean statements failed. It found no mathematical error. It asked for one change: a quotation had become attached to the wrong source file. The change was made and checked. Version 2: a new session compared every changed sentence with the theorem and the Lean statement and passed the corrected text. No theorem, proof or Lean file changed. Version 4 changes one sentence on the page about earlier work, which it checked.

## Earlier work

This session found that others had already refuted the conjecture in June 2026 and posted a formula for the exact maximum on 2 December 2026, and that the bound itself goes back to a paper of 2002. The study is therefore a note and claims no discovery. It supplied the wording for these credits and checked that it was used. Version 2: a new session checked the changed statements about earlier work, as far as it could open the sources, and passed them. Version 4 adds a missing condition to one sentence on the page about earlier work, which this session had passed before; it repeated the comparison of the two formulas.

## Independent re-derivation

This session was given only the claims and the definitions, not our proof. It proved all five independently, including the 14-vertex example with 28 edges where the conjecture allows 26. It pointed out that the printed formula also has a sign that disagrees with the source's own construction.
