# AI reviews

Separate AI sessions examined this study. None of them wrote it. Where a reviewer supplied a passage or an argument for the text, `AI_DISCLOSURE.md` says so. Other sentences may use wording that a reviewer proposed.
The review of the mathematics ran on Claude Opus 5.5 and 5.6, and the other two reviews ran on Claude Opus 5.6.
This is the family of models that also prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session re-derived every step, compared the Lean statements with the text and the source, and tested all three bounds with its own exact program on every tree with at most 16 vertices. It found no error in the result. In two places the text spoke of a largest set where only a maximal one is sure to exist; this is corrected. It also asked to remove a remark on equality that the study does not prove.

## Earlier work

This session found no earlier proof of the odd case and recommended to list the study as a discovery. It read the note by Blake Stone in full. That note proves the other parts of the conjecture and names the odd case as open; the study credits it for those parts and for the recursion that both proofs use. The session also asked for the reference to a formal statement of the conjecture by Google DeepMind.

## Independent re-derivation

This session was given only Theorem 1, for trees of odd order, and proved it in another way, with Legendre polynomials. It found that equality holds exactly for stars and double stars. Beyond its task it also proved the case of even order and the bound by the path. It was not given the sharper bounds for trees of even order.
