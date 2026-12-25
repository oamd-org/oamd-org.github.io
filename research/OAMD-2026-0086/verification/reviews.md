# AI reviews

Three separate AI sessions examined this study. None of them wrote it. Some sentences may use wording that they proposed.
The review of the mathematics ran mostly on Claude Opus 5.6, and the independent proof ran on Claude Opus 5.5, and the other review ran on Claude Opus 5.6.
This is the family of models that also prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session derived the theorem again step by step, expanded both inequalities as exact polynomials with its own program and compared every Lean statement with the text. It found no error in the theorem or its proof. The headline formula that it wrote for version 1 was false, because it left out that the coefficients are not negative. It also accepted that version 1 was called a discovery, and overlooked two faulty comments in the Lean file. Versions 2 to 4 correct these points.

## Earlier work

For version 1 this session found no earlier proof of three of the conjectures. That was wrong: Kulenović and Mehuljić had proved all five in 2012. Another session found their paper, and the study has been a note since version 2. This session had also read the abstract of a paper of 2016 that says it confirms another one. It added credit for a theorem of 1999 behind the last step, and named a related paper of 2015 of which only the abstract could be read.

## Independent re-derivation

This session was given only the claims, without the names of the papers, and proved all of them again: that the distance never grows, that it shrinks within two steps, the limits for all eight equations, and that this distance needs the three order conditions. Its proof uses derivatives instead of our products.
