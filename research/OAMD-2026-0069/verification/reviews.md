# AI reviews

Separate AI sessions examined this study. None of them wrote it. Some sentences may use wording that they proposed.
The review of earlier work ran mostly on Claude Opus 5.5, and the independent proof took two sessions, the first mostly on Claude Opus 5.5 and the second mostly on Claude Opus 5.5, and the other review ran on Claude Opus 5.6.
This is the family of models that also prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session re-derived all three theorems step by step, tested them with its own exact and numerical programs and compared the Lean statements with the text. It found no mathematical fault. It asked us to say more exactly what Lean covers: Lean proves Theorems 1 and 2, and nothing about rows of a general form. Theorem 3 has a written proof only.

## Earlier work

This session found no earlier answer to the question, which was one day old, and corrected several credits. For version 2 it checked a later finding in the sources: the bound behind Theorem 1 follows from MacMahon's Master Theorem, and the source already has part of the method. It supported the change to a note.

## Independent re-derivation

Two sessions worked on this. The first was given only the claims. It proved Theorem 1 and the statement that the entropy bound is best possible for rows with at most two nonzero entries or with equal ones. It did not reach a proof of the converse in Theorem 3. The second session was given that statement and a short reduction from the first report. It proved the converse, with the uniform gap, by another route.
