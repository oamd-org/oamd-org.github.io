# What is known and what may be new

**Status.** Candidate discovery. We found no earlier answer to the question. Novelty is not established, and the search had clear gaps (see below).

## The source

J. O'Neill and J. Verstraëte, [A generalization of the Bollobás set pairs inequality](https://doi.org/10.37236/9627), Electronic Journal of Combinatorics 28(3) (2021), #P3.8,
[arXiv:1812.00537v2](https://arxiv.org/abs/1812.00537v2). After Theorem 2 (p. 2) the paper says:

> We show in Section 2.1 that this inequality is tight for all k ≥ t = 2, but do not have an example to show that this inequality is tight for any t > 2.

The first concluding remark (Section 4, p. 11) says:

> It would be interesting to generalize this example to 2 < t ≤ k to determine whether Theorem 2 is tight in general. The first open case is t = k = 3.

Both passages are also in version 2 on arXiv. This is a remark in the conclusions, not a numbered conjecture.

The question is older than the published paper. The [first arXiv version](https://arxiv.org/abs/1812.00537v1), of 3 December 2018, already has the inequality (Theorem 4) and the second passage, with other theorem and section numbers (p. 15). On the last page of [slides of 12 March 2019](https://mathweb.ucsd.edu/~jmoneill/setktuples_slides.pdf) O'Neill lists as an open problem: "Show that the Bollobás type Inequality is tight in any case where t ≥ 3."

## What belongs to others

- **The notion of a Bollobás (k,t)-tuple, inequality (1), its tightness for t = 2 and the reduction to k = t** are due to O'Neill and Verstraëte.
- **The case k = t = 2** is the inequality of B. Bollobás (1965).
- **That equality fails for t ≥ 3** is easy from the proof in the source. There the sum is the share of all orderings of the ground set that are covered by certain disjoint sets of orderings, so equality
  needs every ordering to be covered. For the six permutations only 360 of the 720 orderings are covered. The end of Section 4 of the text gives a short argument for all t ≥ 3. We count this
  step as a consequence of the work of O'Neill and Verstraëte.
- **The LYM inequality** (Lubell, Meshalkin, Yamamoto) and **Sperner's theorem** are classical. They do most of the work in the proof of the bound.

## What this study adds

- Theorem A: for t ≥ 3 the sum is at most m/((m−1)²+2). So it is at most 1/2, and it tends to 0 when m grows. This answers the question in the negative for every t ≥ 3, with a bound for the gap.
- The six permutations of 1, 2, 3 give exactly 1/2. So 1/2 is the best constant in the first open case t = k = 3.
- Theorem B: for t ≥ 3 no other example reaches 1/2. This has a written proof only, except for the statement t = m = 3.

The proof is short. An expert would probably call it routine once the question is taken up. The authors or readers of the paper may have noticed the answer without publishing it.

## The search and its limits

Two AI sessions searched on 25 December 2026: the one that did the research, and a second one that had no part in it. They looked at these places:

- **The source**, in the journal version and in version 2 on arXiv. The remark is the same in both. No erratum or reply was found.
- **Papers that cite it.** The second session searched the full text of these papers for the authors' names and read the places found:
  J. O'Neill and J. Verstraëte, [arXiv:2011.09402](https://arxiv.org/abs/2011.09402); E. Yue, [arXiv:2405.17639v2](https://arxiv.org/abs/2405.17639v2) and
  [arXiv:2411.17192v3](https://arxiv.org/abs/2411.17192v3); E. Yue, B. Lv, P. Sziklai and K. Wang, [arXiv:2408.05630](https://arxiv.org/abs/2408.05630);
  Y. Fang, X. Wang and T. Feng, [arXiv:2409.11907](https://arxiv.org/abs/2409.11907); A. Calbet, [arXiv:2302.13389](https://arxiv.org/abs/2302.13389);
  and work of A. Shapira and M. Tyomkyn on weak saturation, [arXiv:2111.02373](https://arxiv.org/abs/2111.02373).
  None of these places says whether the inequality is tight for t ≥ 3.
- **zbMATH Open, OpenCitations, Zenodo and DataCite**: nothing on this question.
- [alphaXiv](https://www.alphaxiv.org/abs/1812.00537): the page of the paper showed no comments. [isitsolved.com](https://isitsolved.com/) and Evidence Press: nothing on this question.
- **GitHub**: issues, pull requests and code files that contain the arXiv number, and the file names of several public collections of AI-generated mathematics. Apart from chance matches, only work on
  the classical inequality for pairs and its skew version was found. For two of the collections GitHub cuts off the list of files.

A third AI session searched again later that day and found the slides quoted above. Semantic Scholar gave it a list of citing papers, and it read the places in three more: M. Marty, [arXiv:2608.27145](https://arxiv.org/abs/2608.27145); B. Patkós, [arXiv:1903.08056](https://arxiv.org/abs/1903.08056); A. Scott and E. Wilmer, [arXiv:1907.06019](https://arxiv.org/abs/1907.06019). None of them says whether the inequality is tight for t ≥ 3.

**Gaps.**

- J. O'Neill's thesis is unread, because the repository refused the download. We cannot say whether it returns to the question.
- OpenAlex counts 11 works that cite the source, but its list was not available. Some of them may be unseen.
- Semantic Scholar refused every query of the first two sessions. The search of code files on GitHub was refused several times because of a rate limit and then worked for one query, the arXiv number.
- General web search was available for one query on this question only. Google Scholar and MathSciNet were not searched.
- We have not contacted the authors.
