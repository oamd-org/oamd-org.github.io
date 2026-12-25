# AI reviews

Three separate AI sessions examined this study. None of them wrote it, with one exception: the session that reviewed the mathematics also wrote the comparison with the setting of PEPit in Section 1 and two explaining sentences in the proofs in Section 5. Some sentences may use wording that they proposed.
The review of the mathematics ran mostly on Claude Opus 5.6, and the other two reviews ran on Claude Opus 5.6.
This is the family of models that also prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session re-derived every step and every constant, compared the Lean statements with the text and confirmed all numbers with its own programs. It found no error in the mathematics. It asked for two changes in the text. The study allows slightly more general costs and sets than the software example it starts from; the text now says so and explains why the worst case is the same. The summary now says that the value is the largest over all dimensions. Two explaining sentences in the proofs also come from this session. Other sessions later found smaller faults that it had missed, for example that the rule may have no point to play if the set is not closed.

## Earlier work

This session found no earlier text with the exact value or with the regular simplex as the worst case. That the regret can grow with the number of rounds is classical, and the study says so. No paper asks for the value. Two textbooks were not opened, and of the 79 entries in the list of papers that cite the software library mostly only the titles were read, so an earlier source may exist.

## Independent re-derivation

This session was given only the claims and proved all of them again: the upper bound, the example that reaches it, the version without ties between leaders, the statement that equality needs a regular simplex, and the estimate for many rounds. No extra assumption is needed.
