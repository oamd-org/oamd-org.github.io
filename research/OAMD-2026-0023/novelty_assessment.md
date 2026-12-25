# What is known and what may be new

**Status.** Note. No discovery is claimed. Known theorems already contradict the conjecture for n = 1, 2
and 3. For n ≥ 4 we found no earlier disproof, but an expert would find the method routine. Novelty is not
established.

## The source

V. Bravo, P. Carrasco, R. Hernández and O. Venegas, *Sharp coefficient, logarithmic and Schwarzian
estimates for α-convex functions on the real line*, [arXiv:2606.21574v2](https://arxiv.org/abs/2606.21574v2)
(22 October 2026). The conjecture is on page 11, at the end of the discussion of the α-Koebe function,
and has no number. Version 1 (19 June 2026) contains the same formula. On 25 December 2026 version 2
was the latest. We read the TeX source of version 2 and compared the conjecture with version 1.

## What belongs to others

- The class is due to Mocanu. Its integral representation, and the theorem that its members are
  univalent and starlike, are due to Miller, Mocanu and Reade. We know these works through the source.
- The conjecture, the formula for the norm of the α-Koebe function for n = 1 to 9 and the numerical evidence for
  n below 50 are due to the authors of the source.
- They also proved the inequality of Fekete–Szegő type (Theorem 2 there) from which the failure for
  n = 2 and n = 3 follows by looking at the origin. That inequality and the conjecture are not
  connected in the source.
- They proved upper bounds for the Schwarzian norm (Theorem 5 there). Our result does not contradict them.
- The case n = 1 is classical. M_1 is the class of convex functions, and their largest Schwarzian norm is 2, by a
  theorem of Nehari (1976), which we have not read. Chuaqui, Duren and Osgood give a short proof in
  [a paper of 2011](https://doi.org/10.5186/aasfm.2011.3628) that the source cites. Two authors of the source
  also state the value 2 in [arXiv:2211.13563](https://arxiv.org/abs/2211.13563) (Theorem A and Example 1). The
  conjectured formula gives 0.
- The upper bound 6 − 4α in Section 7 of the text follows from a sharp bound of W. Koepf (1987,
  [doi:10.1007/BF01194100](https://doi.org/10.1007/BF01194100)) for close-to-convex functions. We know that theorem only through its
  review, Zbl 0635.30020. The text contains its own proof, which Lean does not check. We did not find the bound stated for M_α.
- For α = 1 our functions with two boundary points are, up to rotation, the maps onto parallel strips. By Theorem 3 of Chuaqui, Duren
  and Osgood only such maps, among convex functions, reach the value 2 at a point of the disc. Using two
  boundary points for α < 1 is a natural step from there.

The remark after Theorem 2 of the source prints an extremal function that does not give equality when
its parameter is 0 and it is used in the stated integral. We give the explicit function that does.
The inequality itself is not affected.

## What this study adds

- The remark that known theorems contradict the conjecture for n = 1, 2 and 3, with the explicit function
  z/√(1−z²) for n = 2.
- The proof that the conjectured value is too small for every n ≥ 4, by an argument that covers every real
  α with 0 < α ≤ 1.
- The check in Lean that the conjecture fails for every n ≥ 1.
- The lower bounds V(c), and the explanation that separating the two boundary points increases the value.

An expert would find the single steps routine. The representation of the class, the first-order argument
at a boundary point and the comparison of derivatives are standard tools. The true supremum remains open.

## The search and its limits

On 25 December 2026 we queried the arXiv for papers in complex analysis with the terms alpha-convex, Mocanu,
Schwarzian norm, and univalent together with conjecture, and made two web searches. One query, for alpha-convex, was refused
by the server. Among the later papers we searched the TeX source of
[arXiv:2608.30595](https://arxiv.org/abs/2608.30595) and [arXiv:2609.27563](https://arxiv.org/abs/2609.27563), and found no mention
of the source or of alpha-convex functions. A lookup of citing papers in Semantic Scholar was refused.

On the same day a separate session searched arXiv, Crossref, zbMATH Open, Zenodo, GitHub issues and repositories
(including google-deepmind/formal-conjectures) and the web. It searched the text of 18 related arXiv papers, among
them the two above, and found none that cites the source. It found no disproof and no better lower bound for
0 < α < 1. OpenAlex and Semantic Scholar refused its queries, so there is no check of citing papers.

One related paper could not be opened: S. Bhargava and S. Nanjunda Rao,
[*On a class of functions unifying the classes of Paatero, Robertson and others*](https://doi.org/10.1155/S0161171288000304)
(1988). Its class includes the α-convex functions, and its abstract announces estimates of Schwarzian
derivatives for a related class. We did not search MathSciNet or Google Scholar. We have not contacted the authors.
Unindexed work and talks may have been missed.
