# Novelty assessment

**Verified note. We claim no discovery.** We found no earlier proof of the cases below. But the main step is short, an expert may find it routine, and the conjecture itself stays open.

## What was known
* Hao, Wang and Zhang (arXiv:1807.07266v1; Open J. Discrete Math. 9 (2019) 11–16) proved $I(\mathbb Z/n)\ge D((\mathbb Z/n)^\times)+\Omega(n)-\omega(n)$ for every $n$. They proved equality for prime powers and for squarefree $n$, and conjectured it for all $n$ (Conjecture 3.2).
* Kravitz and Sah (J. Number Theory 210 (2020) 373–388; arXiv:1808.06031) proved equality when $n$ has at most two distinct prime factors, and $I(\mathbb Z/2m)=I(\mathbb Z/m)$ for odd $m$. For $n=sp^k$ with $s>1$ squarefree and $p\nmid s$, their Theorem 1.5 gives an upper bound that is $\varphi(s)-1$ more than the conjectured value. Their Section 6 names two approachable open cases: three distinct prime factors, and a squarefree number times a prime power. All our new cases are of the second kind.
* G. Wang (arXiv:2002.11489v2) proved the lower bound $I(R)\ge D(U(R))+\sum_M(\operatorname{Ind}M-1)$ for every finite commutative ring, with equality when $R$ is local or every index is $1$, and asked when equality holds in general. For the quotient rings of $\mathbb F_q[x]$ the lower bound was proved before by H. Wang, J. Hao and L. Zhang (Int. J. Number Theory 15 (2019) 131–136; arXiv:1805.02166), who for $q>2$ also conjectured equality.
* Olson's theorem gives the Davenport constant of $p$-groups. The values $D(C_2^3\oplus C_M)=M+3$ for even $M$ are classical. F. Chen and S. Savchev, Integers 14 (2014) #A23, state them on p. 2 and call them well known on p. 28. They also follow from M. Zakarczemny, arXiv:1905.07648, Remark 2.1.1(c),(d).

## What this note adds
* Theorem A: the counter lift $x\mapsto(\text{unit part},\text{non-unit counters})$ gives $I(R)\le D\big(U(R)\oplus\bigoplus_M C_{\operatorname{Ind}M}\big)$ for every finite commutative ring.
* Corollaries B and C: an equality criterion for Wang's Problem, and an explicit class of rings that satisfy it.
* Corollary D: new cases of the Hao–Wang–Zhang conjecture with three or more distinct primes. These are $n=2^a m$ with $a\ge2$ a power of $2$ and $m$ a product of at least two distinct Fermat primes (from $n=60$), $n=4qr$ with $\gcd(q-1,r-1)=2$ (including $12q$; the first case outside the first family is $n=84$), and $n=q^2rs$, $2q^2rs$ under a gcd condition (from $n=495$). Below $1000$ these are 42 of the 115 previously open values.

## What an expert would find routine
The lift is a two-line idea once one thinks of recording non-units by a counter. The corollaries are direct applications of known Davenport values. The value of the note lies in noticing that the idea settles cases that the literature describes as open.

## Search performed (25 December 2026)
* We read [HWZ], [KS], [W], C. Deng's paper on Davenport constants of rings (arXiv:1602.03445), the paper of J. Hao, H. Wang and L. Zhang on quotient rings of $\mathbb F_q[x]$ (arXiv:1805.02166), and several papers by G. Wang and coauthors on Erdős–Burgess and Davenport constants of semigroups (arXiv:1802.08791, 2202.11887, 2509.18724, and AIMS Math. 5 (2020) 2992–3001). None contains the counter lift, or a case of the conjecture with three or more distinct primes other than squarefree $n$ and the doubling family.
* Web searches combined "Erdős–Burgess constant" with "three primes", "p-group", "Fermat" and recent years. GitHub code and issue searches covered the same terms and the arXiv numbers, including the formal-conjectures and open-math-agents collections. Zenodo searches covered "Erdős–Burgess" and "Davenport constant". None found a proof of these cases.

## Limits of the search
A separate literature check on the same day used Semantic Scholar, zbMATH, Crossref, DataCite, Zenodo, arXiv and GitHub issue searches. Semantic Scholar lists three papers that cite [KS]: arXiv:2002.11489, 2202.11887 and 2509.18724. None proves these cases. One web query was in Chinese. The check could not use MathSciNet, CNKI, Google Scholar or OpenAlex, so a thesis or a paper in another language may have been missed.
