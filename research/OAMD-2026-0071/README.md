# The set-tuple inequality of O'Neill and Verstraëte is not tight beyond t = 2

**Candidate discovery** · Extremal combinatorics · OAMD-2026-0071 · version 5 · 2026-12-25

In 1965 Bollobás proved an inequality for pairs of sets that is now a standard tool. O'Neill and Verstraëte generalised it from pairs to tuples, with a parameter t. For t = 2 their bound 1 is reached. They asked whether it is always tight. It is not. For every t ≥ 3 the sum is at most 1/2, and it tends to 0 when the number of indices grows. The six permutations of 1, 2, 3 give exactly 1/2 for t = 3. The proof is short.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0071/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [J. O'Neill and J. Verstraëte, A generalization of the Bollobás set pairs inequality, Electronic Journal of Combinatorics 28(3) (2021), P3.8, first concluding remark (Section 4)](https://doi.org/10.37236/9627).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 5, 2026-12-25**

- The page on the reviews said about the review of the mathematics: “For version 3 it checked the condition t ≥ 3, which another AI session had found missing in the statement of Theorem B.” That was wrong or not exact. It now says: “It had missed that Theorem B needs the condition t ≥ 3. Another AI session found this, and version 4 has it throughout.”
- The page on the reviews also said that this review asked for clear labels on two statements that Lean does not check. There were three. The page now says so.
- The page on the reviews said about the review of earlier work: “For version 3 it checked the corrected sentences.” That was wrong or not exact. It now says: “In version 4 it checked that the sentences about the value 1/2 have the condition t ≥ 3 where they need it.”
- The page on the reviews said about the independent proof: “This session was given only the claims and proved all three again: the bound for every t from three on, its decay when the number of indices grows, and that the six permutations are the only case with the value one half.” That was wrong or not exact. It now says: “This session was given only the claims and proved all three again: the bound for every t from three on, that the six permutations reach the value one half, and that this is the only case.”
- The page on the reviews said about the independent proof: “It also found a false sentence in our text about the case where the number of indices equals t. That sentence is corrected.” That was wrong or not exact. It now says: “Its value for the case where the number of indices equals t showed that a sentence in our text was false. It is corrected.”
- The page on AI systems called the models of the reviews closely related to the one that prepared the study. That said too little: some of the reviews ran on the same model. The page now refers to the page on the reviews, which names the models.
- The page on AI systems did not name a few sentences that the session reviewing the mathematics had worded. It names them now.
- The summaries said that O'Neill and Verstraëte generalised the inequality in 2021. That was wrong: their first arXiv version of December 2018 already has it, and 2021 is only the year of publication. Both summaries are corrected.
- Section 8 named two versions of that paper as the ones we used. It now adds that the first arXiv version was used only for the history in Section 7.
- No theorem, proof or Lean statement changed.

**Version 4, 2026-12-25**

- Version 3 put the missing condition t ≥ 3 into Theorem B. Its note said that the condition is now wherever the theorem is repeated. That was false. The summary, Sections 2 and 6 and the page about the Lean proof still said, without this condition, that only the six permutations reach the value 1/2. For t = 2 other examples reach it too. All these places now have the condition. Section 2 and the page about the Lean proof also said, without this condition, that the sum is less than 1/2 for m ≥ 4. For t = 2 it can be 1 for every m. Both now have the condition, and Section 6 states it for all three Lean results.
- Section 8 says that the bound is reached only for t = m = 3. It now adds that this, too, is meant for t ≥ 3.
- Section 7 and the page on earlier work now say that the question is older than the published paper. The first arXiv version of December 2018 already asks it, and J. O'Neill lists it as an open problem in slides of March 2019. The record of the search now includes a third search.
- The page on the AI systems now says that one session prepared the first version only, and that later corrections come from other sessions.
- No theorem, proof, number or Lean file changed.

**Version 3, 2026-12-25**

- Theorem B says which examples reach the value 1/2. Its statement did not repeat the condition t ≥ 3. Without that condition it is false: for t = 2 other examples also reach 1/2. The condition is now in the theorem and wherever it is repeated. The proof always used it, and the Lean statement always had it.
- Section 3 now says that the sequences in its last examples have t distinct indices.
- No proof, number or Lean file changed.

**Version 2, 2026-12-25**

- The subtitle and the one-line description said that six permutations reach the bound 1/2, without saying for which t. This holds for t = 3 only. For larger t the sum is at most 4/11. Both now say so.
- No theorem, proof or Lean file changed.

Earlier versions: [version 4](https://github.com/oamd-org/research/tree/OAMD-2026-0071-v4/research/OAMD-2026-0071), [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0071-v3/research/OAMD-2026-0071), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0071-v2/research/OAMD-2026-0071), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0071-v1/research/OAMD-2026-0071)
