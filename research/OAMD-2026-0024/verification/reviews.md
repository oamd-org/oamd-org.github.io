# AI reviews

Separate AI sessions examined this study. None of them wrote it. Where a reviewer supplied a passage or an argument for the text, `AI_DISCLOSURE.md` says so. Other sentences may use wording that a reviewer proposed. The reviews summarised below ran on Claude Opus 5.6, the same model
that prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session re-derived the proofs of Theorems 1, 2 and 3 and found no gaps. Its own brute-force computation of the zero forcing number agreed in 150 cases, and it checked the matrices in 95 small cases. It confirmed that Lean covers Theorems 1 and 2 and the corollary but not Theorem 3, as the text says. It required no changes. Version 2: a new session checked the changed sentences against the theorems and the source and passed the corrected text. No theorem, proof or Lean file changed. Version 7: a later review checked the corrected definition of the polynomials in Section 5 and found it right. It went through the proof of Lemma 2 again with it. In 1,841 small cases computed exactly, the definition in the text and the one in Lean gave the same good sequences. The review did not run Lean. The same session had passed the wrong definition in versions 2 to 6. No theorem, proof or Lean file changed.

## Earlier work

This session found that the printed conjecture had already been refuted publicly in October 2026, which the text now credits, and that two known routes give part of the lower bound. It found no earlier proof of the corrected conjecture and kept the label "candidate discovery". Several databases and one preprint text were not consulted. Version 2: a new session checked the changed statements about earlier work, as far as it could open the sources, and passed them. For version 5 it confirmed that known theorems give more of the lower bound than the text had said. Version 7: a later review found that no credit changed and that the statements on the AI systems agree with the records.

## Independent re-derivation

This session was first given only Theorem 1 and its corollary, not our proof, and proved both independently. It was then asked for the larger powers and for the matrix question without being told our answers. It found the same formula, after 477 exact computations, and proved it.
