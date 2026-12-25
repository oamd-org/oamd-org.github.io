# What is known and what this note adds

**Status.** Verified note. No discovery is claimed. The answer to the open problem follows from published results.

## What belongs to others

- **The question.** V. Balestro, H. Martini, R. Teixeira, [arXiv:1602.01879v1](https://arxiv.org/abs/1602.01879v1) (Ann. Funct. Anal. 7 (2016), 656–671), Open Problem 1.
  They define $c_B$, prove $\frac13\le c_B\le1$ and compute $c_B=\frac12$ for parallelograms (Example 4.1). The vectors that give equality in Theorem 1 for $r\le2-\sqrt2$ are in the proof of that example.
- **The bound ½.** R. C. James proved in 1945 that $\|z+kx\|>\frac12\|z\|$ for isosceles orthogonal vectors. This gives $c_B\ge\frac12$ at once. By Mizuguchi's Example 3.3, James also had the example in the plane with the maximum norm that shows that $\frac12$ is sharp. James also proved the bound with $2(\sqrt2-1)$ for $\|x\|\le\|z\|$.
- **The equality case.** H. Mizuguchi (Filomat 30 (2016), 2761–2770) proved that the related constant $IB(X)$ equals $\frac12$ exactly for the spaces that are not uniformly non-square. In a plane these are the
  spaces whose unit circle is a parallelogram. Since $IB(X)\le c_B$, this settles the equality case.
- **Length one.** The bound $2(\sqrt2-1)$ for unit vectors is the lower bound for the constant $D(X)$ of D. Ji and S. Wu (2006).

We found no text that connects these results with the open problem.

## What this note adds

- The connection, and a direct proof of both parts, checked by Lean.
- Theorem 1, the exact bound $\varphi(r)$ for every length $r=\|z\|$. We found it neither as a result nor as a question. It is elementary. An expert may find it routine or know it.
- Corollary 3, whose second bound is a sharper form of the Dunkl–Williams inequality. It is the same bound in other variables. One of the two inequalities behind it is Maligranda's refinement of the Dunkl–Williams inequality (2006), which we know through [arXiv:1108.1470](https://arxiv.org/abs/1108.1470).

## The search and its limits

On 25 December 2026 we searched the arXiv records at DataCite for the names of the constants and for isosceles orthogonality, Birkhoff orthogonality, Radon planes and normed planes. We downloaded the sources of about 60 papers
and searched them by keyword. We also looked at Crossref, Zenodo, the alphaXiv page of the source, isitsolved.com, GitHub issues and repositories, and the file names in several collections of AI-generated results. We read the relevant sections of the source and of Mizuguchi's paper.

- **Hao and Wu, *Homogeneity of isosceles orthogonality and related inequalities* (J. Inequal. Appl. 2011:84) is not read.** The publisher's page did not open. By its title it is a natural place for Theorem 1. Its abstract, read in the Semantic Scholar index, announces results on homogeneous directions and another constant, $NH_X$, and does not mention a bound like Theorem 1.
- Two more papers with related titles are not read: M. Baronti and C. Franchetti, *The isosceles orthogonality and a new 2-dimensional parameter in real normed spaces* ([doi:10.1007/s00010-014-0255-9](https://doi.org/10.1007/s00010-014-0255-9)), and P. L. Papini and S. Wu, *Measurements of differences between orthogonality types* ([doi:10.1016/j.jmaa.2012.07.059](https://doi.org/10.1016/j.jmaa.2012.07.059)).
- We have not read James (1945), Ji and Wu (2006), Jiménez-Melado, Llorens-Fuster and Mazcuñán-Navarro (2008), or the survey of Alonso, Martini and Wu (2012). We know the first three through Mizuguchi's paper.
- We read the source in its arXiv version and did not compare it with the journal version.
- A separate AI session read the Semantic Scholar list of papers that cite the source (14 entries, by title), searched zbMATH Open and made one web search. It found neither an answer to the open problem nor a bound like Theorem 1. GitHub code search, the arXiv search interface and OpenAlex searches could not be used. We did not search MathSciNet or Google Scholar.
- We have not contacted any of the authors.
