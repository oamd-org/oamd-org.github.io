# What is known and what may be new

This edition is a note. It claims no discovery, and novelty is not established.

**What the note contains.**

- A list of overlaps for five states that is on the boundary of $Q(K_5)$ and that no pure states realise (Theorem 1), and the same for every graph with five pairwise adjacent vertices (Theorem 2). So Conjecture 7.21 of [arXiv:2511.16785v1](https://arxiv.org/abs/2511.16785v1) is false as stated, and so is the belief stated there on p. 165 that $Q(G)|_{\rm pure}=Q(G)$ for any $G$.
- The equality $Q(G)=Q(G)|_{\rm pure}$ for graphs in which every vertex has at most three neighbours (Theorem 3). So five is the smallest number of vertices of a counterexample.

We found no earlier answer to Conjecture 7.21.

## What is known

- **Lemma 4 is a known theorem:** the joint numerical range of three Hermitian matrices of size at least three is convex. [arXiv:1603.06569v3](https://arxiv.org/abs/1603.06569v3) states it on p. 1 and cites Y. H. Au-Yeung and Y. T. Poon (1979). We have not read the paper of 1979. W. Ai, Y. Huang and S. Zhang (Mathematical Programming 128, 2011, Theorem 2.3) have a form very close to Lemma 4 with a method that computes the vector. We know it through Lemma 2.3 of [arXiv:2304.04174v1](https://arxiv.org/abs/2304.04174v1). Theorem 3 follows from either in a few lines.
- **The impossibility for pure states follows from a known bound:** $\mathbb C^2$ has at most three mutually unbiased bases. Section 8 gives the short argument.
- **Pure states on graphs without a $K_4$ minor.** The abstract of a Zenodo record of Zixuan He, *The graph boundary for pure-state overlap compatibility* (doi:10.5281/zenodo.24666499, 30 November 2026), says that conditions on cycles decide which lists pure states realise exactly for the graphs without a $K_4$ minor. It does not mention mixed states. Zenodo removed the record on 18 December 2026. We read only the abstract, which is still listed at DataCite.
- **Study [OAMD-2026-0038](https://oamd-org.github.io/research/OAMD-2026-0038/)** proves $Q(G)=Q(G)|_{\rm pure}$ for graphs without a $K_4$ minor and refutes Conjectures 7.22 and 7.23 of the thesis. Its Section 10 says that these results follow in a few lines from earlier work, which it cites. It leaves Conjecture 7.21 open for the other graphs. The inequality (1) and its proof are close to the four-state inequality there.
- **[arXiv:2404.16107v1](https://arxiv.org/abs/2404.16107v1)**, Lemma 6 and Theorem 7: pure states are optimal for linear functions on $Q(G)$. This does not decide whether single lists are realised by pure states.
- **One trace instead of a list.** A record of Zixuan He on Zenodo, *All boundary realizations of Bargmann invariants* ([doi:10.5281/zenodo.24666417](https://doi.org/10.5281/zenodo.24666417), 30 November 2026), is about the values of a single trace $\operatorname{Tr}(\rho_1\cdots\rho_n)$ of $n\ge3$ states. Its abstract says that certain boundary values are obtained only from pure states. Zenodo removed this record too on 18 December 2026, and we read only the abstract at DataCite. It concerns a different set, and Theorem 1 does not contradict it.

## What an expert would find routine

All steps. The five states are simple once one looks for them, and the impossibility for pure states is a short calculation. Theorem 3 is a quick consequence of a known theorem.

## Limits of the search

The search was made on 25 December 2026 and was automated. This is what the session that wrote the note searched:

- the arXiv interface for "two-state overlaps" and for "Bargmann invariants" (titles of the 22 newest papers), and Crossref for the references,
- the GitHub interface for the number of the thesis (issues only), for "two-state overlaps" (code) and for related words. Several other GitHub queries were refused because of rate limits,
- the DataCite interface, restricted to Zenodo, for the number of the thesis and for three combinations of key terms,
- the site maps of mathdiscoveries.org and evidencepress.org.

It did not use Google Scholar, zbMATH or lists of citing papers. For study OAMD-2026-0038 a wider search for the same thesis had been made on the same day, and it had found no answer to the conjectures. We have not contacted the author of the thesis.
