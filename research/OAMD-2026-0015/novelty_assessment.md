# What is known and what may be new

**Status.** Verified note. No discovery is claimed. The bare negative answer to the question already follows from a theorem of Januszkiewicz and Świątkowski (2006), although we found no place where this is said. The exponent 4/5 of Corollary 3 also follows from quotients of a published group (Section 7). What this study adds is one explicit family with only 3q⁵ vertices for every odd prime power q, and an elementary proof checked in Lean. Novelty is not established. This page records what AI systems compared.

## The source

[Fløystad and Holmsen, arXiv:2608.19686v1](https://arxiv.org/abs/2608.19686v1) (20 August 2026). On
25 December 2026 arXiv listed no later version. We read the
relevant sections of version 1.

- **Inequality (6).** The upper bound for the triangle density. Our (1) is the same inequality.
- **Theorem 2.** It proves (6) for graphs without induced four-cycles whose clique complex is 2-Leray.
  Our result does not affect it.
- **Question 4.** Does (6) hold for every graph without an induced four-cycle? The authors write that
  they know of no violation. Our answer is no.
- **The last section.** It states a weaker bound for graphs without induced four-cycles whose clique complex is 3-Leray.
  Our graphs are of this kind and satisfy that bound.
- **After Theorem 20.** The authors say that they do not know whether (6) survives gluing along a clique
  with an arbitrary graph without induced four-cycles, or adding universal vertices. Our remark on
  gluing settles only a literal reading of the first of these, for a trivial reason.

## The companion study

OAMD-2026-0004 answers the second of those questions: (6) survives when universal vertices are added,
that is, vertices joined to everything. It also shows that every graph without induced four-cycles
satisfies (6) after enough universal vertices are added. So the counterexamples here stop being
counterexamples after enough universal vertices are added. The proofs of the two studies do not depend on each other, and the results are consistent.

## What belongs to others

- The bound, its proof in the 2-Leray case and the question are due to Fløystad and Holmsen.
- The idea of local structure without short cycles is classical. Triangle buildings have clique number
  three, no induced four-cycle and many triangles on each edge. See [Przytycki and
  Schwer](https://arxiv.org/abs/1310.5525) for the general fact that systolic complexes have no induced
  cycles of length four or five.
- The matrices from which the search for our equations started are an example of [Grave de Peralta and
  Valentiner-Branth, Section 5.3](https://arxiv.org/abs/2401.05197). [Kaufman and
  Oppenheim](https://arxiv.org/abs/1710.05304) used a similar family before them.
- For fixed clique number, [Fox, Roughgarden, Seshadhri, Wei and Wein, Theorem
  D.1](https://arxiv.org/abs/1804.07431) bound the number of triangles by O(n^(7/4)). [Illingworth, Theorem
  17](https://arxiv.org/abs/1912.07970) has O(n^(27/14)) under similar hypotheses.
- The upper estimate in Section 8 follows in a few lines from [Holmsen, Theorem
  1.1](https://arxiv.org/abs/1903.00245), which improves a theorem of [Gyárfás, Hubenko and
  Solymosi](https://doi.org/10.1007/s004930200012).

**The negative answer is implied by known results.** [Januszkiewicz and Świątkowski, Theorem H](https://www.numdam.org/item/10.1007/s10240-006-0038-5.pdf) (p. 5; Proposition 19.1, p. 77) construct finite 6-large complexes in which the number of triangles on each edge can be prescribed. In dimension two their graphs have clique number three, no induced four-cycle and, if we choose so, m triangles on each edge. They violate (6) for m ≥ 9 and rule out every bound τ ≤ Cκε. Versions 1 to 3 of this study missed this theorem, although they cited the paper. There is also a second way. [Lubotzky, Samuels and
Vishne](https://arxiv.org/abs/math/0406217) give explicit finite quotients of triangle buildings of every
prime power order q. By [Lubotzky and Meshulam, Proposition 3.3](https://doi.org/10.1112/blms/bdm003) and
[Januszkiewicz and Świątkowski, Corollary 1.5](https://www.numdam.org/item/10.1007/s10240-006-0038-5.pdf),
these can be chosen without induced four-cycles. They have clique number three and q+1 triangles on each
edge, so they violate (6) for q ≥ 8 and rule out every bound τ ≤ Cκε. We found no place where this was said.

## What this note adds

1. An explicit family with only 3q⁵ vertices that answers Question 4, with an elementary written proof that is also checked in Lean. The negative answer alone follows from the known results above.
2. No bound of the form constant times κ^α ε with α > 4/5 holds for all graphs without induced four-cycles,
   even with clique number three. We did not find this exponent stated elsewhere, but it also follows, with a short matrix argument (Section 7), from finite quotients of the group in Section 5.3 of Grave de Peralta and Valentiner-Branth. They have 3q⁶ vertices for every prime power q (α > 5/6) and 3q⁵ vertices when q is a power of 3 (α > 4/5). The quotients are not in that paper. Review sessions of this project found them.
3. The remark that "2-Leray" cannot be replaced by "3-Leray" in Theorem 2 of the source. This also follows
   from the known results.
4. The remark that G_q is a 3-closed graph with (n/3)^(8/5) maximal cliques, while Fox et al. have examples
   of order n^(3/2). We found no earlier example above n^(3/2). When q is a power of 3, the quotient with 3q⁵ vertices in item 2 has equally many.

## Search limits

On 25 December 2026 we searched the web and arXiv for the title, authors and number of the source, for
its question, for triangle density together with induced four-cycles and clique number, for complexes
without empty squares, and for triangle buildings and coset complexes in connection with large
cliques. We found no answer to the question and no paper citing the source.
We also looked through the lists of papers that OpenAlex gives as citing Gyárfás, Hubenko and
Solymosi, Holmsen, Illingworth, Loh et al. and Fox et al. Crossref listed no journal
version. We did not search Google Scholar or MathSciNet, and we have not contacted the authors.
Unindexed work, talks and results in other terminology may have been missed. No specialist has been
consulted.
