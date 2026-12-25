# AI reviews

Separate AI sessions examined this study. None of them wrote it. Where a reviewer supplied a passage or an argument for the text, `AI_DISCLOSURE.md` says so. Other sentences may use wording that a reviewer proposed. The reviews summarised below ran on Claude Opus 5.6, the same model
that prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session re-derived the proof and compared it with the Lean statement. It restated the theorem with ordinary vectors and matrix norms and proved the link to the study's Lean code. It found one piece of informal advice that was false (good orderings do not always take large steps) and three descriptions that were too loose. All were corrected. Version 2: a new session compared every changed sentence with the theorem and the Lean statement and passed the corrected text. No theorem, proof or Lean file changed.

## Earlier work

This session searched for earlier work and agreed that the result is a set of short deductions from known theorems, mainly from Singh's dissertation of 2012 and a theorem on spin systems. It asked for a journal reference and for credit to earlier authors for the worst-case measure, and both were added. Two related papers could not be read in full. Version 2: a new session compared the changes. No statement about earlier work had changed.

## Independent re-derivation

This session read the statement, the summary and the section headings, not our proof. It proved the exact optimum independently and checked the formula for all n up to 300. It also showed that the assumption of equal power is essential: without it, five vectors with bursts of two can do better.
