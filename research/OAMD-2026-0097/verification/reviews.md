# AI reviews

Three separate AI sessions examined this study. None of them wrote it, with two exceptions: the session that reviewed the mathematics supplied the argument for the remark on redundant inequalities, and the session that reviewed earlier work wrote the comparison with an older guarantee for polytopes in Sections 9 and 10. Some sentences may use wording that they proposed. All three ran Claude Opus 5.6, the same model
that prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session checked every step, restated the guarantee in Lean with plain sums and derived it from the study's theorem, and ran its own simulation, which agrees with the upper bounds. It found no error in the three theorems. A remark on redundant inequalities was wrong in one special case with four inequalities; the session supplied the argument that is now in the text.

## Earlier work

This session found no earlier version of the three theorems and agrees that the study is a note: the lower bound follows quickly from the proof in our earlier study. It found that both ellipsoids are in print, credited to Sonnevend (1986), and that an older guarantee for polytopes, which depends only on the dimension, is better when there are many inequalities. It also corrected a wrong citation. All of this is now in the text.

## Independent re-derivation

This session was given only the claims and proved the three theorems again, together with the statement for four inequalities and the remark on why m−1 appears. It found that the regions behind the upper bound are always triangles, not polygons with m sides, and that some decimals were rounded in the wrong direction. Both are corrected. The section on the method without a line search was not in its list.
