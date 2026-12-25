# AI reviews

Three separate AI sessions examined this study. None of them wrote it. Some sentences may use wording that they proposed. All three ran Claude Opus 5.6, the same model
that prepared this edition, so they may share blind spots with it. No human has reviewed this work.

This version corrects points that these reviews had passed in an earlier version. `metadata.json` lists them under
`revisions`. The reviews of the mathematics and of earlier work then checked the corrected text. The independent
re-derivation was done before the first version was published.

## Mathematics and Lean statement

This session first stopped the release. The mathematics was right, but our Lean version of the conjecture left out a convention of the source, so a pattern with a single edge refuted it for a trivial reason. It wrote a repaired version, under which the counterexample still works, and tried to break the new statement. It then checked the corrected files and passed them. Because it wrote the repair itself, a different session checked the repaired statement as well. Version 2: a new session compared every changed sentence with the theorem and the Lean statement and passed the corrected text. No theorem, proof or Lean file changed.

## Earlier work

This session looked for an earlier disproof of the conjecture and for papers citing it, and found none. It pointed out that the ten-vertex hypergraph already appears in work of Behague for another purpose, that our argument for edge size 3 repeats the authors' own construction, and that hosts with too few vertices need a stated convention. All of this was added. One citing paper was seen only as a reference list, and Google Scholar and MathSciNet were not searched. Version 2: a new session checked the changed statements about earlier work, as far as it could open the sources, and passed them.

## Independent re-derivation

This session was first given only the conjecture and the claimed answer, not our proof. It proved that the conjecture fails for the same edge sizes and values of k, confirmed our ten-vertex example, and found smaller counterexamples of its own. It could not settle the case k = r−1, which this study does not claim. Afterwards it read the repaired Lean statement and proved in Lean that anything refuting it is a genuine counterexample.
