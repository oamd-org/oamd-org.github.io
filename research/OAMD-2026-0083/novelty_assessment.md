# What is known and what may be new

**Status.** Candidate discovery. We found no earlier answer to Remark 3 of the source and no example with fewer than eight integers. Novelty is not established.

## The source

E. Abbe, J. Li and M. Madiman, *Entropies of weighted sums in cyclic groups and an application to polar codes*, [arXiv:1512.00135v4](https://arxiv.org/abs/1512.00135v4) (21 April 2016), published in
[Entropy 19 (2017), no. 9, article 235](https://doi.org/10.3390/e19090235). We read Section 2.1 of the preprint and found the same two remarks in the web version of the journal article.

## What belongs to others

- The question, in Remarks 2 and 3 of the source, and the word "MSTD" for such random variables.
- The fact that there is no example in the group with three elements (Theorem 1 of the source). Its proof also starts from the equality of the sums of squares. The second half
  is a special case of a theorem of P. Harremoës and F. Topsøe (IEEE Transactions on Information Theory 47 (2001), 2944-2960) on the largest entropy for a given sum of squares, which we read in the form of
  Y. Sakai and K. Iwata, [arXiv:1601.07678](https://arxiv.org/abs/1601.07678), Theorem 2. Our direct proof is not new in substance.
- The statement, in the introduction of the source, that every cyclic group of order at least 21 has an example.
- Examples with eight integers and an example with six values in the remainders modulo 12 (Section 2.1 of the source). They are uniform on sets. The first of the two sets with eight integers is due to Conway, as the source reports.
- For uniform choices from a set, the *number* of sums and differences has a large literature. The source cites P. V. Hegarty for the fact that seven integers never have more sums than differences.
- That $H(X-Y)$ can exceed $H(X+Y)$ by an arbitrarily large amount for integers is Theorem 1 of A. Lapidoth and G. Pete, On the entropy of the sum and of the difference of independent random variables (2008).
- The bound $2\sqrt{p(1-p)}$, in bits, for the entropy of a biased coin is well known.

## The candidate contribution

- The answer to Remark 3: the smallest modulus is 4, and every modulus from 4 on has an example (the source already had 12 and every modulus from 21 on).
- The list of all abelian groups with an example (Theorem 1).
- An example with five integers, where the source has eight, and a written proof that three integers are not enough. This does not settle Remark 2: the smallest number is 4 or 5.
- Over all abelian groups the smallest number of values is exactly three.

The examples were found by a computer search. Anyone who searches among non-uniform distributions can find the example modulo 4 quickly. So it is possible that it is known to somebody or was
published in a place that we did not search.

## The search and its limits

All searches were made by an AI system on 25 December 2026.

- Semantic Scholar listed 16 works that cite the preprint. We read all the titles. We searched the full text of [arXiv:1710.00812](https://arxiv.org/abs/1710.00812), [arXiv:1712.00913](https://arxiv.org/abs/1712.00913) and
  [arXiv:1809.10421](https://arxiv.org/abs/1809.10421) for "MSTD" and for statements about the difference, and found no answer to the remarks.
- The search page of the arXiv, with several queries on the entropy of sums and differences: only the source itself was relevant.
- Zenodo (seven queries), GitHub (code and issues, for the number of the preprint and for "MSTD" with "entropy"), the page of the preprint on alphaXiv (no comments), and the file names of several public
  collections of AI-generated mathematics. Nothing on this question. GitHub refused some of the queries because of its rate limit.
- The author session made no general web search and did not use Google Scholar, MathSciNet or zbMATH for this question. We have not contacted the authors.
- A separate AI session then checked the literature. It read parts of the newest arXiv version of the source and searched the three older ones for certain words. It read the titles, and some abstracts, of papers that cite the source or the paper of Lapidoth and Pete, and made one general web search for the exact question. It found no earlier answer.
- A later AI session read all three pages of the paper of Lapidoth and Pete and Sections 3.1 and 3.2, up to page 60, of the doctoral thesis of J. Li, [Some topics in probability theory, combinatorics and information theory](http://udspace.udel.edu/handle/19716/19957) (University of Delaware, 2016).
  Page 57 of the thesis has the three examples of the source and says again that the smallest support in the integers is not known. It found no smaller example in either work.
- **Not read:** A. S. Cohen and R. Zamir, Entropy amplification property and the loss for writing on dirty paper, [IEEE Transactions on Information Theory 54 (2008), 1477-1487](https://doi.org/10.1109/TIT.2008.917675). According to Lapidoth and Pete, it shows the existence of i.i.d. X, Y
  for which |H(X+Y) − H(X−Y)| is as close to 1 bit as desired. We do not know which of the two entropies is larger there, or whether the paper contains small examples. The source cites it and still asks both questions.
