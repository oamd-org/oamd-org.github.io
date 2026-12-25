# What is known and what is not claimed

**No discovery is claimed. This is a verified note.** For $\alpha<-1$, functions that reach Kazantsev's bound follow quickly from the study
[OAMD-2026-0002](https://oamd-org.github.io/research/OAMD-2026-0002/). It proves that for $\alpha<-2$ every analytic function with positive real
part and value 1 at the origin occurs as the expression $J$ of an $\alpha$-convex function. Use it with $n\alpha$ in place of $\alpha$ and replace $z$ with $z^n$. An expert would find this step, and the proof as a whole, routine. The statement taken from that study is itself a short consequence of a classical theorem of Marx (1932) and Strohhäcker (1933), as version 3 of the study explains.

**The question.** [Kazantsev (2018)](https://doi.org/10.1134/S199508021809041X), Section 2, p. 1368, states as a hypothesis that the
bound $|a_3|\le1/|2\alpha+1|$ is sharp for $\alpha<-1$ among $\alpha$-convex functions with $a_2=0$. We read the
[full text on the author's university page](https://kpfu.ru//staff_files/F1420029638/Kazancev_LJM_2018_Collateral.pdf).

## Already known

- **The bound for n = 2.** The 2018 paper proves $|a_3|\le\min\{1,|2\alpha+1|^{-1}\}$ when $a_2=0$, for every real $\alpha$.
- **Sharpness for $-1\le\alpha\le0$ and n = 2** is Proposition 1 there. The paper also gives the functions $z(1-z^n)^{-2/n}$ for
  general $n$ and states that they lie in the class exactly for $-2/n\le\alpha\le0$. So for $-2\le n\alpha\le0$ our theorem adds little.
- **Passing from $z$ to $z^n$** is Theorem 1 of [Coonce and Miller (1974)](https://doi.org/10.1090/S0002-9939-1974-0344440-2), for every real $\alpha$.
- **The range $\alpha>0$.** Theorem 3 of the same paper gives $|a_{n+1}|\le2/(n(1+n\alpha))$, sharp, for functions with $n$-fold symmetry. The paper also gives the
  extremal functions by the hypergeometric formula that we use for $n\alpha<-2$. The case $n=1$ is in [Miller (1973)](https://doi.org/10.1090/S0002-9939-1973-0310222-X), Theorem 2.
- **The sharpness claim for n = 2 was printed in 2013.** [Dziok (2013)](https://doi.org/10.1186/1687-2770-2013-98), Theorem 2, states a sharp bound that contains Kazantsev's
  for all complex $\alpha\ne-1/2,-1$. The proof takes for granted that the extremal function exists. For $-1<\alpha<0$ it does not, and the claim is false there.
  For $\alpha<-1$ our note supplies the missing step in the case $a_2=0$. The [2014 correction](https://doi.org/10.1186/1687-2770-2014-50) does not address it.
- **The case $\alpha=-1$, $n\ge2$** follows from Clunie's bound for meromorphic starlike functions (1959), quoted by
  [Pommerenke (1963)](https://doi.org/10.2140/pjm.1963.13.221), p. 229. The reason is that $1/f$ is then a convex function with a pole at the origin.
- **Starlikeness** is due to [Miller, Mocanu and Reade (1973)](https://doi.org/10.1090/S0002-9939-1973-0313490-3). Our proof of Lemma 1 is essentially theirs.
- **The case n = 1.** [Bravo, Carrasco, Hernández and Venegas (2026)](https://arxiv.org/abs/2606.21574v2), Theorem 3, prove
  $|a_2|\le2/|1+\alpha|$ for real $\alpha\ne-1,-1/2$. They claim sharpness for $\alpha>0$ only. Their Theorem 2 with $a_2=0$ is again Kazantsev's bound.

## What this note adds

1. A proof that the hypothesis is true for every $\alpha<-1$.
2. The exact set of values of the first free coefficient for every $n\ge1$ and every real $\alpha\le0$: a closed disk with an explicit radius.
3. Uniqueness of the function for each boundary value.
4. A short direct proof that the known hypergeometric formula gives functions of the class when $n\alpha<-2$. It does not need the general result of the earlier study.

Apart from the cases listed above, we found no earlier proof of these statements. Novelty is not established.

## Limits of the search

The search was made on 25 December 2026 and was automated.

- OpenAlex and Semantic Scholar list no paper that cites the 2018 paper.
- We checked the reference lists of nine other papers by Kazantsev from 2018 to 2023 in Crossref, and that of a tenth on its journal page. None cites the
  2018 paper. We did not read those papers in full.
- zbMATH and arXiv searches for alpha-convex functions since 2018 gave no result on this question for negative $\alpha$.
- Two papers on negative $\alpha$ could not be opened: V. A. Zmorovich and V. A. Pokhilevich, [α-Convex functions for α < 0](https://doi.org/10.1007/BF01085676)
  (1979), and V. A. Zmorovich and I. K. Korobkova, on the order of starlikeness for $\alpha\le-2$ (Kiev 1978, pp. 63–66, in Russian). zbMATH has no review of the first,
  and we know the second only from its title. Either could contain the extremal functions for $n=1$. We also could not open the 1974 paper of Miller, Mocanu and
  Reade on Bazilevič functions.
- For $\alpha<0$ the functions $1/f$ are called meromorphic $|\alpha|$-convex. We searched under this name and found no coefficient result for this question, but some may have been missed.
