# Conserved quantities of a fourth-order max recurrence

**Verified note** · Difference equations · OAMD-2026-0046 · version 2 · 2026-12-25

Each new term is the largest of the last three and zero, minus the one before them. Two conserved quantities were known; a 2023 paper left open a third. Zixuan He announced one in December 2026, with its value and continuity inside the key region. Zenodo removed the record; we read its abstract. We add a closed formula, continuous everywhere, and the statement that on the region x₁ ≥ x₄ ≥ x₂ ≥ x₃ ≥ 0 no continuous conserved quantity is independent of the three. Elsewhere there can be four.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0046/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Linero Bas, Mañosa and Nieves Roldán, On the accumulation points of non-periodic orbits of a difference equation of fourth order, arXiv:2306.12061v1, Section 5, pages 25 and 27](https://arxiv.org/abs/2306.12061v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 2, 2026-12-25**

- One sentence on earlier work was false. It said that x, z and w are unchanged each time a sequence returns to the region R. If z = 0 or x = w, a sequence can also meet R with other values of z and w: (5, 2, 0, 3) reaches (5, 4, 2, 5) after 8 steps. The text and the page on earlier work now say what the source shows. The proof does not use the false sentence.
- The subtitle of the paper said that there is no independent fourth quantity on one region. We show this only for continuous quantities, and the subtitle now says so. The text now also says that part (c) covers only quantities that are continuous on the whole space, while the source and Zixuan He allow others.
- The summary said that the abstract of Zixuan He gives the value of the third quantity on the key region. It gives it only inside this region, and the summary now says so.
- An earlier paper by M. Csörnyei and M. Laczkovich, which the source names, was missing. The text now credits it.
- Some statements on open sets left out the word nonempty or open. The four relations in Section 6 now say which state becomes which. The page on Lean now says that some comments in the Lean files are too strong.
- No theorem, proof or Lean file changed.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0046-v1/research/OAMD-2026-0046)
