# AI reviews

Separate AI sessions examined this study. None of them wrote it. Where a reviewer supplied a passage or an argument for the text, `AI_DISCLOSURE.md` says so. Other sentences may use wording that a reviewer proposed. The reviews summarised below ran on Claude Opus 5.6, the same model
that prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session first stopped the release. The mathematics was right, but our Lean version of the conjecture left out a convention of the source, so a pattern with a single edge refuted it for a trivial reason. It wrote a repaired version and checked that the counterexample still refutes it and a single edge does not. It then checked the corrected files and passed them. Because it wrote the repair itself, a different session checked the repaired statement as well. Version 2: a new session checked every changed sentence and passed the corrected text. No theorem, proof or Lean file changed.

## Earlier work

This session found no earlier disproof of the conjecture, also not in the citing papers that it opened. It pointed out that the ten-vertex hypergraph already appears in work of Behague for another purpose, that our argument for edge size 3 resembles the authors' construction, and that hosts with too few vertices need a stated convention. All of this was added. One citing paper was seen only as a reference list, and Google Scholar and MathSciNet were not searched. Version 2: a new session checked the changed statements about earlier work, as far as it could open the sources, and passed them.

## Independent re-derivation

This session was first given only the conjecture and the claimed answer, not our proof. It proved that the conjecture fails for the same edge sizes and values of k, confirmed our ten-vertex example, and found counterexamples with fewer edges. It could not settle the case k = r−1, which this study does not claim. Afterwards it read the repaired Lean statement and proved in Lean that anything refuting it is a genuine counterexample.
