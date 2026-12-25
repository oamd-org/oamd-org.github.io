# What is known and what may be new

**Status.** Note. We claim no discovery. The question is printed only in a self-published monograph, the answer concerns 2×2 matrices only, and the analogous result for powers of matrices was public before our work. Novelty is not established.

## The source

A. Kaupp, *The Non-Normal Paradigm: Physics of Collapse*, [doi:10.5281/zenodo.24524962](https://doi.org/10.5281/zenodo.24524962), Zenodo, 25 November 2026. The author published it without peer review. Item 4 of Section 12.7 asks for the supremum of M/Kr over the stable 2×2 matrices, and the table in Section 13.8 repeats the question as O12.4. We read the definitions, the parts on the Kreiss constant in Chapters 3 and 12, and the lists of questions, and not the whole monograph.

## What belongs to others

- The question, the values of M and Kr for the matrices A_c and the limit 4/e of their ratio: the monograph, Proposition 12.1(e). Its Table 3.1 has the numerical values that we compare with our formula.
- The Kreiss matrix theorem with the factor e·n: Kreiss, LeVeque and Trefethen, and Spijker. LeVeque and Trefethen also prove a form for the exponential, with the factor 2e·n (Theorem 2 of their paper of 1984, read as a NASA report of 1983). We know the papers of Kreiss and Spijker only through the works we cite.
- The exact constant for **powers** of 2×2 matrices, 2(K + √(K² − 1)): the truth-mines project, [QuadraticKreissPowerBounds](https://github.com/tomato414941/truth-mines/tree/main/TruthMines/QuadraticKreissPowerBounds), with a Lean proof, public since 7 December 2026. We found the same formula on 25 December 2026, then found that project, and claim nothing about powers. A limit argument (Section 7 of the paper) derives from their theorem that the ratio for the exponential is below 4. So the improvement from 2e to 4 follows from known work, and the exact value 2 is what we add.
- The largest norm of f(A) over all holomorphic functions f from the half-plane to the unit disc: for 2×2 matrices this is known theory. M. Crouzeix ([arXiv:1601.06159](https://arxiv.org/abs/1601.06159), page 21) says that there is an explicit formula for the disc. The number h in our Theorem 3 is this norm for the half-plane.
- The general wish for sharp constants for powers of matrices: N. Chalmoukis, G. Tsikalas and D. Yakubovich, [arXiv:2512.10025v2](https://arxiv.org/abs/2512.10025v2), page 1.
- The remark that the factor in the Kreiss matrix theorem seems conservative: P. Apkarian and D. Noll, [arXiv:1910.12572](https://arxiv.org/abs/1910.12572).
- The tools: singular values of 2×2 matrices, the Cauchy-Schwarz inequality and the Schwarz-Pick lemma.

## The candidate contribution

- For the exponential of 2×2 matrices, the exact largest peak K + √(K² − 1) for each value K of the Kreiss constant, and the supremum 2 of the ratio, which answers the first half of the quoted question.
- A closed formula for the Kreiss constant of a stable 2×2 matrix (written proof only).
- The same bound, in terms of the Kreiss constant, for all holomorphic functions from the left half-plane to the unit disc (written proof only). Only the link to the Kreiss constant may be new.

The proof is short and uses standard tools. An expert may find it routine. The second half of the question, on the factor e·n for larger matrices, stays open here.

## The search and its limits

On 25 December 2026 an AI system searched

- GitHub (issues and pull requests) for "Kreiss". Only truth-mines was relevant. The search in GitHub code gave no answer because of a rate limit;
- the folder names of a public collection of AI-generated mathematics, and the site isitsolved.com for "Kreiss", without a result;
- Zenodo and DataCite. We read 15 titles and 4 abstracts on Zenodo. One record there, [doi:10.5281/zenodo.25547313](https://doi.org/10.5281/zenodo.25547313), treats a stronger resolvent condition in large dimension. We read only its abstract;
- arXiv abstracts with the words "Kreiss" and "constant". None treats 2×2 matrices in continuous time;
- the web, with one query.

A second AI session, which had no part in the research, then searched on the same day. It went through the titles of the papers that Semantic Scholar lists as citing Mitchell, Apkarian and Noll, and Crouzeix's paper of 2004 on functions of matrices, through DataCite and Crossref, and through two later volumes by the author of the monograph. It searched the full text of 20 papers on the Kreiss matrix theorem, on transient growth and on spectral sets. It did not find the constant 2 or the formula for the Kreiss constant. The volumes state the theorem with the factor e·n and do not answer the question.

Not searched: MathSciNet, zbMATH and Google Scholar. The search in OpenAlex was not available. Not opened: the book *Spectra and Pseudospectra* by Trefethen and Embree (2005), which is the standard reference and has a chapter on the Kreiss matrix theorem, and Crouzeix's paper *Bounds for analytical functions of matrices* (2004), which according to its abstract gives explicit formulas in some two-dimensional cases. The result may be there or in older work in other terminology. We have not contacted the author of the monograph.
