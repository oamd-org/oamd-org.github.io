# What was known before this note

**Status.** Verified note. No discovery is claimed. The existence of a third independent first integral was announced by Zixuan He on 4 December 2026 (Zenodo, concept DOI 10.5281/zenodo.24808672). He's integral is minus the lower limit of the sequence. He's abstract gives its value max{x − w, z}, its continuity along the orbits of the open cell 0 < z < y < w < x, and the dense
return map that also yields the first sentence of our part (c). Zenodo removed the record on 18 December 2026. We read the abstract in [DataCite](https://api.datacite.org/dois/10.5281/zenodo.24808672), not the full text. Our V₃ agrees with He's integral on that cell and its orbits. The return map itself is due to Linero Bas, Mañosa and Nieves Roldán.

## The source of the question

A. Linero Bas, V. Mañosa and D. Nieves Roldán, [arXiv:2306.12061v1](https://arxiv.org/abs/2306.12061v1) (2023), published in Journal of Mathematical Analysis and Applications 531 (2024), 127895. Section 5 reports simulations that fit exactly three functionally independent first integrals
(page 25) and leaves open the possibility of finding a new one (page 27). We read the arXiv version and could not open the journal version.

## What belongs to others

- **Existence, value and independence of a third integral** are in He's abstract, as described above. The abstract also says that the limit set of every sequence that is not periodic is a simple closed polygon.
- **The value of V₃ on the region R** is also in Theorem A of the source. That theorem says that a sequence that is not periodic accumulates in the interval [min{w − x, −z}, x], and the lower end is −max{z, x − w}. So for these sequences a third conserved quantity could be read off from the source.
- **The main ingredients of the proof of (c)** are in the source: the transitions in its Table 1, which it takes from Linero Bas and Nieves Roldán (2021), the fact that a sequence comes back to R again and again with three of the four entries unchanged, and the density of the remaining entry. The first sentence of (c) follows from these, or from He's abstract, in a few lines.
- **The first integral V₁** is credited in the source to Barbeau and Tanny (1996). **The integral V₂** is Proposition 4 of the source.
- **Period 11 for decreasing starts** is known. The source credits it to Golomb (1992).
- **Earlier Lean proofs.** An AI-generated [formalisation of the source](https://github.com/google-deepmind/formal-papers-2023/tree/b88130070ffb844bc77a5c0ce553e87c8954dea7/arxiv/2306.12061) in a repository of Google DeepMind covers V₁, V₂, their independence, period 11 and Theorem A. We read its description, which mentions no third first integral. We did not check its files.

## What we did not find elsewhere

- The formula for V₃ as the largest, over eleven consecutive blocks of three terms, of the smallest term in the block. It gives a first integral that is continuous and piecewise linear on all of ℝ⁴. The new part is the formula. He's abstract already states continuity on the open set where the integral matters most, and a continuous extension may
  also follow from general theorems.
- The explicit statement that on R no continuous first integral is independent of the three.
- A Lean proof of these two statements.

Novelty is not established.

## The search and its limits

On 25 December 2026 AI systems searched the web, the arXiv, Zenodo, DataCite, Crossref, OpenAlex and GitHub for the recurrence, for max-type difference equations, for first integrals of the map, and for the names of the authors of the source. The title of He's record turned up only after our proof was finished, and the abstract only in a separate check of the literature.

- The doctoral thesis of D. Nieves Roldán, *Dynamical aspects of k-order difference equations* (Universidad de Murcia, 2024), may treat this question. We could not open it, because the university's repository refused our automated requests.
- The search did not cover MathSciNet or Google Scholar, and it did not follow all citations of the source.
- The papers of Golomb (1992), Barbeau and Tanny (1996) and Cima, Gasull and Mañosa (2006) are known to us only through the source.
- We have not contacted any of the authors.
