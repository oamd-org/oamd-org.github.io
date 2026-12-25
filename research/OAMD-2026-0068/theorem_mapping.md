# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| The place of the facility for a threshold and a report (Section 1) | [OAMD.Obnoxious.out](lean/Main.lean#L34) (line 34) |
| The kernel, with the integral over the threshold (Section 4) | [OAMD.Obnoxious.util](lean/Main.lean#L38) (line 38) |
| The expected social utility (Section 4) | [OAMD.Obnoxious.SU](lean/Main.lean#L42) (line 42) |
| For a fixed threshold the selected agent gets the farther place (Section 1) | [OAMD.Obnoxious.out_sp](lean/Main.lean#L46) (line 46) |
| **No agent gains in expectation by a false report** (Section 1, due to the source) | [OAMD.Obnoxious.util_report](lean/Main.lean#L520) (line 520), [OAMD.Obnoxious.strategyproof](lean/Main.lean#L541) (line 541) |
| Lemma 1, the uniform part U | [OAMD.Obnoxious.hasDeriv_absmul](lean/Main.lean#L69) (line 69), [OAMD.Obnoxious.int_abs](lean/Main.lean#L95) (line 95), [OAMD.Obnoxious.piece](lean/Main.lean#L111) (line 111), [OAMD.Obnoxious.KU_eq](lean/Main.lean#L134) (line 134) |
| Lemma 1, the part H | [OAMD.Obnoxious.atom_eq](lean/Main.lean#L189) (line 189) |
| Step 1, the reflection | [OAMD.Obnoxious.reflect](lean/Main.lean#L464) (line 464) |
| Step 2, the function G and its form in Step 3 | [OAMD.Obnoxious.G](lean/Main.lean#L354) (line 354), [OAMD.Obnoxious.G_eq](lean/Main.lean#L356) (line 356) |
| Step 2, inequality (2) | [OAMD.Obnoxious.key_le](lean/Main.lean#L395) (line 395), [OAMD.Obnoxious.key](lean/Main.lean#L429) (line 429) |
| Step 2, from (2) to (1) | [OAMD.Obnoxious.right_half](lean/Main.lean#L436) (line 436) |
| Step 3, the function g | [OAMD.Obnoxious.gL](lean/Main.lean#L198) (line 198), [OAMD.Obnoxious.gR](lean/Main.lean#L199) (line 199), [OAMD.Obnoxious.row](lean/Main.lean#L373) (line 373) |
| Step 3, case 1, concavity in the product and the three polynomials | [OAMD.Obnoxious.concave_step](lean/Main.lean#L203) (line 203), [OAMD.Obnoxious.LL1](lean/Main.lean#L218) (line 218), [OAMD.Obnoxious.LL2](lean/Main.lean#L285) (line 285) |
| Step 3, case 2 | [OAMD.Obnoxious.pos_sq_ge](lean/Main.lean#L366) (line 366), [OAMD.Obnoxious.LR1](lean/Main.lean#L247) (line 247), [OAMD.Obnoxious.LR2](lean/Main.lean#L314) (line 314) |
| Step 3, case 3 | [OAMD.Obnoxious.RR1](lean/Main.lean#L264) (line 264), [OAMD.Obnoxious.RR2](lean/Main.lean#L331) (line 331) |
| Steps 1 to 3 together, against every place y | [OAMD.Obnoxious.guarantee](lean/Main.lean#L495) (line 495) |
| **Part (a) of the theorem** | [OAMD.Obnoxious.ratio_21_25](lean/Main.lean#L583) (line 583) |
| **Part (b) of the theorem** | [OAMD.Obnoxious.ratio_93_100](lean/Main.lean#L588) (line 588) |
| **Part (c) of the theorem**, with the profile | [OAMD.Obnoxious.bad](lean/Main.lean#L550) (line 550), [OAMD.Obnoxious.bad_mem](lean/Main.lean#L592) (line 592), [OAMD.Obnoxious.family_floor](lean/Main.lean#L596) (line 596) |
| The expected social utility of this profile is positive | [OAMD.Obnoxious.bad_pos](lean/Main.lean#L600) (line 600) |

## How to read the formal statements

- A profile is a function `x : Fin n → ℝ` with values in [0,1]. The guarantees assume n ≥ 1.
- `out T z` is the place chosen for the threshold T if the selected agent reports z. `util l x z` is the expected distance of an agent at x. It is written as λ times an integral over T from 0 to 1
  plus 1 − λ times the value at T = 1/2. `SU l x` averages over the selected agent and adds over all agents.
- The guarantees say β · Σ|xᵢ − y| ≤ SU for every y in [0,1]. The largest value of the sum over y is OPT(x), so this is the same as OPT(x) ≤ SU/β.
- Part (c) compares with the place y = 0. OPT is at least the value there, so the ratio is at least 1.4303.
- `strategyproof` compares the truthful report of agent i with any other report r in [0,1], for any reports of the others.
- `lean/Audit.lean` restates all this with its own definitions of the mechanism, first for one agent and arbitrary reports, then summed over the agents. It proves the statements from the declarations
  above and prints the axioms used. The restated part (c) also says that the expected social utility is positive.

## What Lean does not check

- The formula OPT(x) = max(Σxᵢ, n − Σxᵢ) as a separate statement.
- The two profiles with fifty agents in Section 2. The program `tests/check.py` evaluates them with exact fractions.
- The worked example and the decimals. The same program checks the ratios.
- The remark on completing the square in Step 2.
- That the formal definitions match those of the source. AI systems compared them. No human has.
- Novelty, credit and the text itself.
