# What Lean checks

Each row gives a claim of the paper and the Lean declarations that state or prove it.

| Claim in the paper | Lean declaration |
|---|---|
| Definitions of Section 1, restated from scratch: Latin square, E, t, N, R, the four types, the signed count | [Audit.Latin](lean/Audit.lean#L27) (line 27), [Audit.weight](lean/Audit.lean#L29) (line 29), [Audit.E](lean/Audit.lean#L31) (line 31), [Audit.t](lean/Audit.lean#L33) (line 33), [Audit.N](lean/Audit.lean#L36) (line 36), [Audit.R](lean/Audit.lean#L39) (line 39), [Audit.Typ](lean/Audit.lean#L46) (line 46), [Audit.Epm](lean/Audit.lean#L53) (line 53) |
| The same definitions in the file with the proof | [OAMD.LatinParity.IsLatin](lean/Main.lean#L1377) (line 1377), [OAMD.LatinParity.symbols](lean/Main.lean#L1381) (line 1381), [OAMD.LatinParity.E](lean/Main.lean#L1385) (line 1385), [OAMD.LatinParity.t](lean/Main.lean#L1391) (line 1391), [OAMD.LatinParity.N](lean/Main.lean#L1397) (line 1397), [OAMD.LatinParity.Rs](lean/Main.lean#L1402) (line 1402), [OAMD.LatinParity.W](lean/Main.lean#L1413) (line 1413), [OAMD.LatinParity.Esgn](lean/Main.lean#L1407) (line 1407) |
| Theorem 1, all congruences for the counts | [OAMD.LatinParity.main](lean/Main.lean#L1488) (line 1488), [Audit.congruences](lean/Audit.lean#L134) (line 134) |
| Theorem 1, the four types are equally frequent modulo 2, and Conjecture 2.13 (15 in the preprint) | [OAMD.LatinParity.conjecture_15](lean/Main.lean#L1611) (line 1611), [Audit.conjecture_2_13](lean/Audit.lean#L144) (line 144) |
| Conjecture 4.13 (44 in the preprint) for n divisible by 4, with (17) | [OAMD.LatinParity.conjecture_44_zero](lean/Main.lean#L1664) (line 1664), [Audit.conjecture_4_13](lean/Audit.lean#L161) (line 161) |
| Conjecture 4.13 for n ≡ 2 mod 4 | [OAMD.LatinParity.conjecture_44_two](lean/Main.lean#L1712) (line 1712), [Audit.conjecture_4_13](lean/Audit.lean#L161) (line 161) |
| For order two (Section 3): E_1, E_2, one t_ij and one N_r | [Audit.order_two](lean/Audit.lean#L175) (line 175) |
| Pairing a set with its complement (Section 4) | [OAMD.LatinParity.half](lean/Main.lean#L37) (line 37), [OAMD.LatinParity.half_univ](lean/Main.lean#L45) (line 45) |
| Exchange of rows and symbols, and transpose (Section 4) | [OAMD.LatinParity.Lat.sw](lean/Main.lean#L253) (line 253), [OAMD.LatinParity.Lat.tr](lean/Main.lean#L263) (line 263) |
| Lemma 3 (1) | [OAMD.LatinParity.det_lines](lean/Main.lean#L164) (line 164) |
| Lemma 3 (2) | [OAMD.LatinParity.det_F_compl](lean/Main.lean#L199) (line 199) |
| Lemma 3 (3) | [OAMD.LatinParity.det_C_compl](lean/Main.lean#L211) (line 211) |
| Display (4) (Section 6) | [OAMD.LatinParity.Lat.Hs_F](lean/Main.lean#L406) (line 406) |
| t and H have the same parity (Section 6) | [OAMD.LatinParity.Lat.T_eq](lean/Main.lean#L410) (line 410) |
| Display (5), inclusion and exclusion over the rows (Section 7, Step 1) | [OAMD.LatinParity.Lat.per_incl](lean/Main.lean#L642) (line 642) |
| The symmetries of p (Section 7, Step 2) | [OAMD.LatinParity.Lat.p_compl_left](lean/Main.lean#L616) (line 616), [OAMD.LatinParity.Lat.p_compl_right](lean/Main.lean#L623) (line 623), [OAMD.LatinParity.Lat.p_odd](lean/Main.lean#L633) (line 633) |
| Display (6) (Section 7, Step 2) | [OAMD.LatinParity.Lat.Hs_p](lean/Main.lean#L699) (line 699), [OAMD.LatinParity.Lat.two_x](lean/Main.lean#L757) (line 757) |
| The sum of signs that gives p (Section 7, Step 3) | [OAMD.LatinParity.Lat.sum_char'](lean/Main.lean#L810) (line 810), [OAMD.LatinParity.Lat.a_v](lean/Main.lean#L848) (line 848) |
| The cancelling sums (Section 7, Step 3) | [OAMD.LatinParity.Lat.vanish](lean/Main.lean#L820) (line 820) |
| The free action and a ≡ b mod 4 (Section 7, Step 4) | [OAMD.LatinParity.Lat.w_v](lean/Main.lean#L865) (line 865), [OAMD.LatinParity.Lat.a_sw](lean/Main.lean#L895) (line 895) |
| Proposition 4 | [OAMD.LatinParity.Lat.Hs_sw](lean/Main.lean#L908) (line 908), [OAMD.LatinParity.Lat.Hs_tr](lean/Main.lean#L1156) (line 1156) |
| N_r = 2 H_r(L') (Section 8) | [OAMD.LatinParity.Lat.Nr_eq](lean/Main.lean#L1273) (line 1273) |
| The signed count modulo 4 (Section 8) | [OAMD.LatinParity.Lat.Epm_mod](lean/Main.lean#L487) (line 487) |
| The sum of the four counts is a multiple of 4 (Section 8) | [OAMD.LatinParity.Lat.four_types](lean/Main.lean#L1133) (line 1133) |
| The number of transversals modulo 4 (Section 8) | [OAMD.LatinParity.Lat.E_top](lean/Main.lean#L1168) (line 1168) |
| Display (7) (Section 9) | [OAMD.LatinParity.Lat.E_even](lean/Main.lean#L1024) (line 1024), [OAMD.LatinParity.Lat.E_odd](lean/Main.lean#L1036) (line 1036), [OAMD.LatinParity.Rs_sum](lean/Main.lean#L1469) (line 1469) |
| The bracket modulo 4 (Section 9) | [OAMD.LatinParity.Lat.bracket](lean/Main.lean#L943) (line 943) |
| The even sum modulo 4 (Section 9) | [OAMD.LatinParity.Lat.E_sum](lean/Main.lean#L1051) (line 1051) |
| E_(n−2) modulo 2 (Section 9) | [OAMD.LatinParity.Lat.E_two](lean/Main.lean#L538) (line 538) |

## How to read the formal statements

- Rows, columns and symbols are the numbers 0 to n−1. A Latin square is a function `L` with entry `L i j` in row `i` and column `j`. All statements are for every n of the stated kind and every Latin square, with no bound.
- `lean/Audit.lean` defines everything again from Mathlib notions only, proves that its counts agree with those of `lean/Main.lean`, and derives the two conjectures in the form of the source.
- A diagonal is a permutation `σ` with the cells `(i, σ i)`. In `Audit.t` the transversals of the array without row `i` and column `j` are bijections from the other rows to the other columns. `Main.lean` counts the same objects as permutations with `σ i = j`; the row `i` is then ignored.
- In `Audit.Typ` the three permutations row to column, column to symbol and symbol to row appear explicitly, with their signs. Sign 1 is parity 0 and sign −1 is parity 1. So `Typ L 1 1 1`, `Typ L 1 (-1) (-1)`, `Typ L (-1) 1 (-1)` and `Typ L (-1) (-1) 1` are the numbers w, x, y and z.
- Theorem 1 speaks of the parity h of the numbers t. In Lean the number `t L i j` itself takes the place of h. This is equivalent, since only its remainder modulo 2 matters in each congruence.
- Counting starts at 0, and `n - 1` and `n - 2` are natural numbers. The theorems need a row, so n is at least 1, and as n is even it is at least 2.
- The equality N_r = 2 H_r(L') is stated for every order, as in the paper.
- The auxiliary quantity H of the paper is `Lat.Hs`. In `Main.lean` diagonals are often written as maps from columns to rows, and `Lat` is a Latin square together with the two functions that find a row or a column from the other two data.

## What Lean does not check

- That the formal definitions match the wording of the source. We compared them when writing this edition.
- The example of order eight in Section 3. The program `tests/check.py` counts it.
- The two consequences after Corollary 2: that an odd t forces a transversal when 4 divides n, which follows at once from the checked statement, and the statement about (n−1) × n rectangles, which also uses Lemma 3.10 of the source.
- The statement that all four combinations of the parities of h and w occur for order eight. The program finds an example of each.
- Novelty, credit and the text itself.
