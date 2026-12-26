# AI reviews

Separate AI sessions examined this study. None of them wrote it, with two exceptions. The session that first reviewed earlier work also wrote the sentences on the paper of Reams in Sections 5 and 7 and in `novelty_assessment.md`. The GPT-6.3 Astra session that reviewed earlier work for version 5 proposed the wording on which the new sentences in Sections 1 and 7 and in `novelty_assessment.md` are based. Where a reviewer supplied a passage or an argument for the text, `AI_DISCLOSURE.md` says so. Other sentences may use wording that a reviewer proposed.
The review of the mathematics took two sessions, the first mostly on Claude Opus 5.5 and the second on Claude Opus 5.6, the review of earlier work took two sessions, the first on Claude Opus 5.6 and the second on GPT-6.3 Astra, and the independent proof ran on Claude Opus 5.6. This edition was prepared with Claude Opus 5.6 and GPT-6.3 Astra. Reviews that ran on the same family of models may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session checked every step and first found a proof of its own for the even orders, by another route. It compared the Lean statements with the source, which defines the property by similarity, just as Lean does. It found no error. It asked that one remark, on which entries are positive in the odd case, be listed among the statements that Lean does not check, and suggested clearer words in three places. Version 5: the same session checked the changes and read the main sources again. It proved anew that three places are too few for a counterexample, and it checked the new remarks on point sets, on the five-cycle and on an incorrect theorem in the original preprint. It found no error in the new text. It had overlooked two of the corrected points when it reviewed the earlier versions.

## Earlier work

This session found that large parts were known: the conjecture was refuted in September 2026, irreducible counterexamples for odd order were announced in November, and the question on graphs was answered on 16 December. The study was rebuilt around what is left, above all the even orders and order four. The session also wrote the sentences that credit a 2002 paper by Reams, whose construction gives twice the hexagon matrix. The study is a note. Version 5: a GPT-6.3 Astra session checked the literature again and found missing credit and a wrong name in our text. The first session then checked the changed statements against the sources. It read the cited passages on frames, on Turán graphs and in the 2013 preprint of Mourad and Abbas, and confirmed by exact calculation that the example with six vertices contradicts Theorem 2.14 of that preprint. It had passed the earlier versions without noticing these faults. It has not read the papers of He, Hong, or Ma and Ren, and it made no new search for earlier work.

## Independent re-derivation

This session was given only the claims and proved them all again: both families of matrices, the conclusion for every order from four on, the statements on graphs, and the description of all matrices with the spectrum in question. The family for even order, and the largest value of the parameter for odd order, the case known before, were added to its task later and are confirmed too. It pointed out that the family for even order needs a lower bound on its parameter.
