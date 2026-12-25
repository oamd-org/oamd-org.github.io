# What is known and what may be new

**Status.** Note. The case $m=1$ is not new: it follows in a few lines from C. Dartyge and G. Tenenbaum,
Sommes des chiffres de multiples d'entiers, Ann. Inst. Fourier 55 (2005), 2423–2474, Theorem 2.3(i), and by their account it
appears to go back at least to J. A. Solinas (1989). The same theorem could replace Steps 2 to 4 of our proof for every $m$. Then only the two short block arguments, Lemma D and
Step 1, remain. We found no earlier statement for $m\ge2$. Novelty is not established.

## The source

**[1]** P. Pongsriiam, Quasi-injectivity of some arithmetic functions, Journal of Integer Sequences 24
(2021), Article 21.10.1 ([abstract page](https://cs.uwaterloo.ca/journals/JIS/VOL24/Pongsriiam/pong23.html)).
The journal has no DOI. We read Definition 1, Section 4 and parts of the introduction, in the published PDF
and in the LaTeX source. We did not check the proofs of [1].

| Item | Place |
|---|---|
| Definition of quasi-injective and of quasi-injective of order ℓ | [1], Definition 1, page 2 |
| The Olympiad problem on the number of divisors that started the paper | [1], Section 1 |
| Open questions | [1], Section 4, Questions 16 to 20 |
| The digit-sum question | [1], Question 20, page 11 |

**How open was the question?** It is stated as an open question in the last section of [1]. As printed
it has a trivial negative answer ($a=1$, $c=b$), which we point out. We answer the corrected question,
which pairs $(a,c)$ occur, for every base and every number of iterations.

## What belongs to others

- The question, the notion of quasi-injectivity and the idea of looking at iterates are Pongsriiam's [1].
- The case $a=1$ (if $S_b(cn)=S_b(n)$ for all $n$, then $c$ is a power of $b$) follows at once from $n=1$.
- The case $m=1$ in every base is contained in Dartyge and Tenenbaum (2005): Theorem 2.3(i), page 2430, with
  $r=2$, coefficients $1$ and $-1$ and modulus $b$, or Corollary 2.2, page 2428. For $b=2$ it is also contained in
  J. Schmid, Acta Arith. 43 (1984), 391–415, Theorem 1.2, page 393. For prime $b$ it also follows from M. Drmota
  and C. Krattenthaler, Proc. Amer. Math. Soc. 147 (2019), Theorem 1 (read in arXiv:1803.02178v2).
- Dartyge and Tenenbaum say on page 2430 that J. A. Solinas, J. Number Theory 33 (1989), 132–151, had already shown the following: under
  the same condition on the coefficients and the modulus, some $n$ makes the combination of digit sums not divisible by the modulus. Coefficients $1$ and
  $-1$ and modulus $b$ give the case $m=1$. We know this result only through them, and they do not repeat all its hypotheses.
- Additivity of digit sums over separate blocks of digits, and the use of repeated blocks, are standard.

## What an expert would find routine

Probably the whole argument. The only steps that need some care are the construction of the multipliers
$n_r$ in Step 2 and the comparison of exponents in Step 1. The reduction from iterated digit sums to a
single digit sum (Lemma D) is a one-line trick once noticed.

## The search and its limits

On 25 December 2026 we did the following.

- zbMATH Open: the record of [1] (zbMATH 7471002) and the list of documents that cite it. It lists one,
  P. Noppakaew and P. Pongsriiam, Product of some polynomials and arithmetic functions, J. Integer
  Sequences 26 (2023), Article 23.9.1. We searched its LaTeX source and read its open questions. It cites
  [1] as a general reference and studies products such as $n\,S_b(n)$. Question 20 of [1] is not among its
  open questions.
- zbMATH Open, four more queries about digit sums and multiples. The nearest result is C. Dartyge, F. Luca
  and P. Stănică, On digit sums of multiples of an integer, J. Number Theory 129 (2009), 2820–2830. We read
  only its review. It says that every $n$ except the powers of the base has the same digit sum as $kn$ for some $k$
  that is not a power of the base. There $n$ is fixed and $k$ varies, so this is a different question.
- Crossref: two bibliographic queries ("Pongsriiam quasi-injectivity arithmetic functions", "quasi-injective
  sum of digits"). The journal is not indexed there, and nothing relevant appeared.
- arXiv (search interface of the API): abstracts containing "quasi-injective"; abstracts containing "sum of
  digits" and "multiples"; abstracts containing "digit sum" and "multiples"; titles containing "digits of
  multiples". Nothing relevant appeared.
- GitHub issues and repositories, including public collections of AI-generated mathematics: "Pongsriiam",
  "quasi-injective", "Quasi-Injectivity of Some Arithmetic Functions", "Pongsriiam digit", "Pongsriiam sum
  of digits", "quasi-injective sum of digits". We found claimed answers to Questions 17 and 19 of [1], and
  nothing on Question 20.
- Zenodo (four queries) and DataCite (three queries) about quasi-injectivity, digit sums and multiples. We read
  only the first eight or ten titles of each result list. None is about this question.
- The file names of nine public GitHub repositories with AI-generated or formal mathematics, among them
  trureturing, open-math-agents, open-math-results, loose-ends, kiwi-math-slopdrop, the isitsolved journal
  and formal-conjectures. We found nothing on Question 20. The lists of three of them were cut off by GitHub.

Not done: Semantic Scholar and OpenAlex refused our requests (rate limits), so the list of citing works is
zbMATH's only. The GitHub code search was refused for the same reason. We read the
statements quoted above from Dartyge and Tenenbaum, Schmid, and Drmota and Krattenthaler. Of their proofs we read only that of
Theorem 2.3(i) of Dartyge and Tenenbaum. We did not open the paper of Solinas or the papers of Stolarsky. Two AI reviewers remembered the case $m=1$, $b=10$ as a competition problem, but neither could
name or open a source. The Art of Problem Solving forum and Mathematics Stack Exchange bar automated readers and were
not searched. We did not use Google
Scholar or MathSciNet, and we have not contacted the author. Because the argument is short, an unpublished
or unindexed answer is quite possible.
