# What is known, and what might be new

**The question.** [Bravo, Carrasco, Hernández and Venegas](https://arxiv.org/pdf/2606.21574v2#page=12)
(arXiv:2606.21574, version 2, 22 October 2026, p. 12) conjecture a formula for the
maximum of $|a_2a_4-a_3^2|$ over $\alpha$-convex functions, for every real $\alpha$ except $-1$, $-1/2$ and $-1/3$. We study only $\alpha\le0$.
Version 2 was the latest version when we checked on 25 December 2026. We compare with that version only.

## Already known

- **The value 1 on $[-2,0]$ is an easy consequence of classical facts.** Every $\alpha$-convex
  function is starlike ([Miller, Mocanu and Reade, 1973](https://doi.org/10.1090/S0002-9939-1973-0313490-3)),
  starlike functions satisfy the bound 1 (Janteng, Halim and Darus, 2007), and the Koebe
  function reaches it. [Miller and Mocanu (1975, pp. 35–36)](https://www.cs.ubbcluj.ro/journal/studia-mathematica/archive/old_issues/subbmath_1975_20_01.pdf)
  already use the Koebe function in this class for exactly $-2\le\alpha\le0$. They also record that every function in
  the class is bounded when $|\alpha|>2$, so the change at $-2$ was known in that form. The disproof on $(-2,0)$ is a
  short observation, not a deep theorem.
- **The obstruction on $(-1,0)$ is Kazantsev's.** [Kazantsev (2018)](https://doi.org/10.1134/S199508021809041X)
  showed that the input $z^2$ cannot occur there, and asked which inputs do occur.
- **For $\alpha\ge0$ every such input occurs.** Miller and Mocanu (1975, p. 39) use this, citing Miller, Mocanu and
  Reade (1974). They left a theorem that relies on it open for $\alpha<0$.
- **The value below $-2$ was proposed by Bravo and coauthors,** who report strong numerical evidence and say that they
  do not have a proof (version 2, pp. 12–13).
- **The upper bound below $-2$ may follow from classical coefficient bounds.**
  They are due to Carlson (1940) and restated by
  [Zaprawa (2023)](https://doi.org/10.1007/s40840-023-01538-7). Maximizing over all coefficients allowed by these bounds gave the same
  maximum in our numerical tests.
- **The same rational expression is a known bound for $0<\alpha\le1$.** Later papers credit it to two 2012 papers, one by
  Shanmugam and Stephen and one by Shanmugam, Stephen and Subramanian. We have not seen either. It also appears in
  Shanmugam, Stephen and Babalola (2014), Deekonda and Thoutreddy (2015) and Sokół and Thomas (2018).
- **The phase problem** is of the type treated by [Choi, Kim and Sugawa (2007)](https://doi.org/10.2969/jmsj/05930707).

## Candidate contribution

1. **Main result.** The conjectured value is correct for every $\alpha<-2$, with a function that attains it.
2. For $\alpha<-2$ every normalized input with positive real part comes from an $\alpha$-convex function.
   This answers the image question on that range, and it is why the formula works there.
3. The conjectured equality is false at every point of $(-2,0)$ where the formula is defined.

We found no earlier proof of these three statements. Novelty is not established. The search was
automated and limited. It can miss work under other names, unindexed papers and later corrections. In particular we could not open
the 1973 paper of Miller, Mocanu and Reade, or the textbook chapters on these functions.
