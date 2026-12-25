# Further cases of the Hao–Wang–Zhang conjecture, such as n = 60: a Davenport bound for Erdős–Burgess constants

**Verified note** · Combinatorial number theory and finite rings · OAMD-2026-0058 · version 4 · 2026-12-25

The Erdős–Burgess constant of a finite commutative ring is the least length at which every sequence has a nonempty subproduct that is idempotent. Hao, Wang and Zhang conjectured its value modulo n; it was known for squarefree n, for at most two distinct primes, and for twice an odd n of these kinds. We bound it, for every such ring, by the Davenport constant of a larger group. Known Davenport constants then prove the conjecture for n = 60, 240, 340 and others, including 12q for primes q ≥ 5.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0058/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Hao, Wang and Zhang, On the modular Erdős–Burgess constant, arXiv:1807.07266v1, Conjecture 3.2 (Open J. Discrete Math. 9 (2019)); Kravitz and Sah, J. Number Theory 210 (2020), Conjecture 1.4 and Section 6; G. Wang, arXiv:2002.11489v2, closing Problem](https://arxiv.org/abs/1807.07266).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 4, 2026-12-25**

- The page on AI systems called the models of the reviews closely related to the one that prepared the study. That said too little: some of the reviews ran on the same model. The page now refers to the page on the reviews, which names the models.
- That page also said that the sessions that checked the study had no part in the research. That was not exact. The argument for one value in the proof of Corollary D, item 2, came from the reviews, and the session that checked the literature wrote most of the passages with the further credits. The page now says so.
- The page on the reviews said about the review of the mathematics: “This session re-derived every step, counted the open cases again and restated the bound in Lean.” That was wrong or not exact. It now says: “This session re-derived every step except the cited theorems, counted the open cases again and restated the bound in Lean.”
- It also said there: “All are corrected; the theorems are not affected.” It now adds: “It also wrote the missing argument, which the independent re-derivation had given too. It had called a false remark about the smallest cases of another family right; a later session found that fault.”
- The page on the reviews said about the review of earlier work: “It had missed that paper and a wrong sentence before.” That was wrong or not exact. It now says: “It had missed that paper and a wrong sentence before, and it had passed a claim of novelty that was too strong.”
- No theorem, proof or Lean statement changed.

**Version 3, 2026-12-25**

- The title said "from n = 60 on". This could be read as if the conjecture were proved for every n from 60 on. This note proves it only for the values described in Corollary D, and other cases were known before. The first value that stays open is 120. The title now says "such as n = 60".
- Corollary D, item 1, called a case new exactly under a certain condition. That was too strong, because novelty is not established. The text now says which cases the earlier results quoted in Section 1 do not cover.
- Corollary D, item 3, in the README said that the smallest cases are 495 and 990. That was false: 525 and 735 lie between them. These two are the smallest cases of the two forms, and the text now says so.
- The short summary now says that the ring is finite and commutative, as in all theorems.
- The summary in the PDF left out 204 in its list of the first cases.
- Step 6 of the README said that known cases have at most two prime factors. It now says at most two distinct prime factors.
- Section 5 of the PDF did not say that the exponent of the idempotent power must be at least 1. It says so now.
- Section 5 of the README said that the Lean file has no axioms. It adds none of its own, but it uses standard axioms of Lean, among them the axiom of choice.
- One row of the table of Lean statements spoke of a finite group. It now says finite abelian group, as the Lean statement does.
- The statement on the AI systems said that one session researched and wrote the edition. This is true only of the first version, and the statement now says so.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The lower bound was credited only to the papers on the integers modulo n and on general rings. For quotient rings of polynomial rings H. Wang, J. Hao and L. Zhang proved it in a paper of 2019, where they also stated the analogous conjecture. The text, the page on earlier work and the references now say so.
- The page on earlier work said that no other paper has a case of the conjecture with three distinct primes. That was wrong: the case of squarefree n was known, for example n = 105. It also named the wrong authors for one paper. Both are corrected.
- No theorem, proof or Lean file changed.

Earlier versions: [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0058-v3/research/OAMD-2026-0058), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0058-v2/research/OAMD-2026-0058), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0058-v1/research/OAMD-2026-0058)
