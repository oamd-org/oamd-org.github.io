# What is known and what may be new

**Status.** Verified note. No discovery is claimed. We found no earlier text that states the equality cases for k ≥ 3. But the source's own proof
gives them with little extra work, and Theorems A and B also follow in about half a page from published entropy inequalities (see below).

## The source

J. Snellman, [A Maclaurin inequality on the faces of a simplex](https://arxiv.org/abs/2612.38604v1), arXiv:2612.38604v1,
23 December 2026. On 25 December 2026 the arXiv listed only version 1. Theorem 1 (p. 2) is the inequality. Remark 7 (p. 8) says:

> Every inequality in the proof is an equality when u is constant, as it must be. We have not determined the equality cases
> in general.

This is an unlabelled remark: the paper does not present it as a problem, a question or a conjecture.

## What belongs to others

- **The inequality and the induction** are Snellman's. The paper also reports a Lean proof of the inequality.
- **The equality case for k = 2** is Example 2 of the paper. Theorem A adds something only for k ≥ 3, and for k = 2 the loss term is only an
  identity. For k = 3 the paper's second proof, with eigenvalues, leads to the equality cases with little extra work.
- **The theorem on clique weights** and the description of the set where an extremal weight is positive are due to V. T. Sós and
  E. G. Straus, [Extremals of functions on graphs with applications to graphs and hypergraphs](https://real.mtak.hu/110470/) (1982),
  Theorems 1.2 and 3.2. We read this paper. It does not say that equal weights are the only extremal ones on a clique.
- **The equality cases for weights of product form** on the cliques of any graph are due to V. Nikiforov,
  [An extension of Maclaurin's inequality](https://arxiv.org/abs/math/0608199v3), Theorem 3. Theorem B agrees with it.
- **A route from known entropy inequalities.** The entropic Turán theorem of T.-W. Chao and H.-H. H. Yu, [When entropy meets Turán](https://arxiv.org/abs/2412.08075v3),
  Theorem 1.2, applied to a random clique one vertex at a time, gives the inequality of Snellman, the theorem of Sós and Straus, Theorem A and Theorem B in about half a page.
  For a complete graph, the proof of inequality (4.1) in their earlier paper [Kruskal–Katona-type problems via the entropy method](https://arxiv.org/abs/2307.15379) is enough.
  We did not find this deduction in print. A separate AI session that checked the literature pointed it out after our proofs were written. The end of Section 5 of the paper has a sketch.
- **The equality case of the Loomis–Whitney inequality** is known. See [arXiv:2610.18693](https://arxiv.org/abs/2610.18693v1), which refers to earlier papers.

## What this note adds

- Theorem A for k ≥ 3: only constant weights give equality.
- Theorem A′: an explicit loss term. It depends only on the parts of the sum at the vertices.
- Theorem B: every extremal weight in the theorem of Sós and Straus has product form, for 1 ≤ l < ω. Written proof only.
- Theorem C: a list of all extremal families in the shadow bound for coloured families. Written proof only.

The proof of Theorem A is short and follows the induction of the source. The equality case can also be read off the source's own Lemma 5.
An expert would probably call it routine once the inequality is known. The author may well have found it too.

## The search and its limits

On 25 December 2026 an AI system searched for the title, the arXiv number, equality cases, extremal weights in the theorem of Sós and Straus,
and weighted forms of the Kruskal–Katona theorem. It looked at these places:

- The web and the arXiv: nothing on Remark 7 besides the paper itself.
- [alphaXiv](https://www.alphaxiv.org/abs/2612.38604): the page of the paper showed no comments.
- [isitsolved.com](https://isitsolved.com/): the search for the author's name gives one entry, about a different paper (arXiv:2611.26110). The searches for
  Maclaurin, Motzkin–Straus and faces of a simplex give nothing on this question. The arXiv number gives no match in the site's long list of problems, and it does not
  occur in the public copy of the site's journal on GitHub.
- [open-math-results](https://github.com/kolinhuang0427/open-math-results): the arXiv number does not occur in the files of the repository.
- The list of open problems of the [trureturing](https://github.com/the-omega-institute/trureturing) project: the arXiv number does not occur.
- Zenodo: nothing on this question. The author's deposit there, [exterior-convex](https://zenodo.org/records/24288405), is dated 17 November 2026. The paper says that
  the work on it was done on 6 December 2026. We looked only at the description of the deposit.
- GitHub repositories and issues: no hit for the arXiv number or for the author's name together with Maclaurin.

The author's repository for the paper, [exterior-convex](https://gitlab.liu.se/jansn19/exterior-convex), is public. A separate AI session looked at its last commit (b5b3bb9, 23 December 2026). The paper there has the same
Remark 7, and the Lean files prove the inequality but no statement on when it is an equality. That session also read the titles of the 30 works that Semantic Scholar lists as citing Sós and Straus, and opened four of them.
It found no description of the extremal weights beyond Nikiforov's result for product form. We did not search Google Scholar or MathSciNet. We have not contacted the author.
