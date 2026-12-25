# What was known before this note

**Status.** Verified note. No discovery is claimed. The refutation of the conjecture under one reading is a
short consequence of spectra that other authors published. The proof under the other reading uses standard
rank arguments. We found no earlier version of the statements listed under "What this note adds" below,
but novelty is not established.

## The source

X. Zhao and L. You state the conjecture as Conjecture 1 on page 19 of
[arXiv:2409.07198v1](https://arxiv.org/abs/2409.07198v1) (11 September 2024). On 25 December 2026 the
arXiv listed only this version, and we found no journal version. We read the abstract, the
introduction and the conclusion, not the proofs in between.

The words "for a large enough n" leave open whether one bound must serve all i or each i may have
its own. The stated range of i depends on n, which suggests the first reading. The abstract recalls a
result on adjacency matrices for a fixed i, which suggests the second. We answer both and do not say
which one the authors had in mind.

## Already known

| Item in this note | Where it is known | What we read |
|---|---|---|
| The eccentricity matrix and the eigenvalues of the rook's graph (Theorem 1) | S. Surya and P. Ramachandran, TWMS J. App. Eng. Math. 16(4) (2026), [Theorem 3.3 and Corollary 3.1, page 526](https://jaem.isikun.edu.tr/web/images/articles/vol.16.no.4/08.pdf) | the statements |
| The rule that turns the adjacency eigenvalue λ of a regular graph of diameter 2 into −2(1+λ) | quoted as Lemma 2.9 in [arXiv:2411.12599v1](https://arxiv.org/abs/2411.12599v1), from J. Wang, M. Lu, M. Brunetti, L. Lu and X. Huang, Adv. Appl. Math. 139 (2022), [doi:10.1016/j.aam.2022.102358](https://doi.org/10.1016/j.aam.2022.102358), which we did not open | the quotation |
| The product formula (Section 5, Step 1) | A. Arora and R. Mishra, [arXiv:2309.06338v1](https://arxiv.org/abs/2309.06338v1), Corollary 1, page 9 | the section on products |
| Graphs with eigenvalue 4 on more than half of the spectrum | they follow from A. Ashokan and A. V. Chithra, [arXiv:2404.19537v1](https://arxiv.org/abs/2404.19537v1), Theorem 3.2, posted before the conjecture | the statement |
| Graphs with eigenvalue 3 on more than half of the spectrum | they follow from A. Ashokan and A. V. Chithra, [arXiv:2411.12599v1](https://arxiv.org/abs/2411.12599v1), Theorem 3.1 | the statement |
| The eigenvalue −d of antipodal graphs of diameter d | F. Tura, [arXiv:2002.07140v1](https://arxiv.org/abs/2002.07140v1), Theorem 4 | the statement |
| The rank argument in Theorem 3 | B. Bukh, [arXiv:1508.00145v5](https://arxiv.org/abs/1508.00145v5), Lemma 10 and Proposition 1, who writes that they have been rediscovered several times | the statements |

None of these papers mentions the conjecture in the parts we read or searched. J. Wang, X. Lei, M. Lu, S. Sorgun and
H. Küçük ([arXiv:2102.09292v2](https://arxiv.org/abs/2102.09292v2), 2021) determined the connected graphs with all but at most two
eigenvalues equal to −2 or 0 (Theorem 1.2). They also give the multiplicity n − 4 of the eigenvalue 0 for paths (page 18), which
Section 5 uses as an example. A later review by a separate AI session found this paper. The eigenvalue −2 is treated by X. Gao, Z. Stanić and J. Wang, [doi:10.1016/j.disc.2024.114038](https://doi.org/10.1016/j.disc.2024.114038)
(2024). In an [open copy](https://research.matf.bg.ac.rs/bitstream/123456789/1276/3/eccmat-2REV.pdf) we read
the abstract and the introduction and searched the rest for a bound like Theorem 3. We found none.
They quote the bound for the adjacency matrix from a book of D. Cvetković, P. Rowlinson and S. Simić,
which we did not open.

## Papers that could not be opened

- **S. Balamoorthy and T. Kavaskar, Discrete Math. 349(7) (2026) 115015,**
  [doi:10.1016/j.disc.2026.115015](https://doi.org/10.1016/j.disc.2026.115015), on the irreducibility and
  spectra of the eccentricity matrix of graph products. It probably covers the spectra of Hamming graphs, the products of complete graphs: a zbMATH search for
  "eccentricity matrix" together with "Hamming" returns only this paper.
  In that case it contains the spectrum in Theorem 1 and one of the two families in Theorem 2.
- **K. Arathi Bhat and S. Hanif, Asian-European J. Math. (2026),**
  [doi:10.1142/s1793557126500105](https://doi.org/10.1142/s1793557126500105), on the eccentricity energy of graph products. We saw
  only the abstract.

## What this note adds

- The remark that the conjecture is false if i may grow with n. The examples are known graphs with known
  spectra.
- Theorem 2 for every integer a with |a| ≥ 2. It is a short consequence of the product formula.
- Theorem 3, the bound n ≤ (i+1)⁴, which proves the conjecture for each fixed i, and Theorem 5, a
  sharper bound for most values. This is the part for which we found nothing comparable.
- Theorem 4, a counterexample for every n ≥ 13.
- A Lean proof of the statements listed in the theorem table.

An expert would find each step routine.

## The search and its limits

Our first search missed the papers of Surya and Ramachandran and of Ashokan and Chithra. A separate
literature review found them on 25 December 2026, and we then opened them. The searches covered
the web, arXiv, Crossref, zbMATH, Zenodo, GitHub (issues, repositories and commits, not code), and the citation lists in Semantic Scholar and OpenAlex, which show no paper
citing the source. The keyword search of OpenAlex was not available. Google Scholar and MathSciNet were not
searched. We have not contacted the authors.
