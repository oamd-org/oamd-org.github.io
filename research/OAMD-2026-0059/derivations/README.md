# Counting transversals of Latin squares of even order modulo four

AI-generated research · No human or peer review · Verified note, no discovery claimed

**Summary.** Best and Wanless proved that the number of transversals of a Latin square is a multiple of four when the
order leaves remainder two on division by four. For all even orders they conjectured a set of congruences that connect
the number of transversals, the parities of the transversals and the number of diagonals that just fail to be
transversals. Both conjectures were proved before this note: the GitHub user burgerge published Lean proofs on 13 December 2026 [7]. We found our proof
separately and later, on 25 December 2026, and learned of [7] when it was complete. This note claims no discovery. It gives a complete written proof and a second proof in Lean, by a partly different route.
For a square of even order, one bit decides the remainders modulo four of the number
of transversals and of the number of diagonals that miss exactly one symbol: whether the array left after deleting one row and one column has an even or an odd number of transversals.

## 1. The question

A **Latin square** of order $n$ is an $n\times n$ grid filled with $n$ symbols so that every symbol occurs exactly once in
each row and exactly once in each column. A solved sudoku is a Latin square of order nine. A **diagonal** is a choice of
$n$ cells with one cell in each row and one in each column. There are $n!$ diagonals. A **transversal** is a diagonal on
which all $n$ symbols are different.

Transversals are hard to control. Some Latin squares have none, for example the addition table modulo $n$ when $n$ is even.
A conjecture of Ryser says that every Latin square of odd order has one. But the *number* of transversals obeys simple rules.
Balasubramanian [2] proved in 1990 that it is even when $n$ is even. Best and Wanless [1] proved in 2020 that it is a multiple
of $4$ when $n\equiv2\pmod4$. When $n$ is a multiple of $4$ the number can leave remainder $0$ or $2$ on division by $4$. What decides
between the two?

Best and Wanless found by computation that the answer can be read off from many other counts. We need their notation. Let $L$ be a Latin square
of order $n$ with entry $L_{ij}$ in row $i$ and column $j$.

- $E_k$ is the number of diagonals with exactly $k$ different symbols. So $E_n$ is the number of transversals.
- $t_{ij}$ is the number of transversals of the array left when row $i$ and column $j$ are deleted, that is, the number of choices of
 $n-1$ cells, one in each other row and one in each other column, with $n-1$ different symbols.
- $N_r$ is the number of diagonals with exactly $n-1$ symbols on which the symbol in row $r$ also occurs in another row.
- $R_k$ is the sum, over all sets $S$ of $k$ symbols, of the number of diagonals whose symbols all lie in $S$. In other words, it is the sum of the permanents of the
 zero-one matrices that mark the cells with a symbol in $S$.
- A transversal gives three permutations: $\sigma_r$ sends each row to the column of its cell, $\sigma_c$ sends each column to the
 symbol of its cell, and $\sigma_s$ sends each symbol to the row of its cell. Applied one after the other they give the identity, so an even number of them are odd. The
 transversal has type $T^{000}$, $T^{011}$, $T^{101}$ or $T^{110}$, where the superscript lists the parities of $\sigma_r,\sigma_c,\sigma_s$.
- $E_n^{\pm}$ is the number of transversals with $\sigma_r$ even minus the number with $\sigma_r$ odd.

The two conjectures read as follows in the journal version of [1]. In the preprint, arXiv:1912.11230v1, they have the numbers 15 and 44.

> **Conjecture 2.13.** Let $L$ be a Latin square of even order $n$. Let $w$, $x$, $y$ and $z$ be the number of transversals in $L$ of types
> $T^{000}$, $T^{011}$, $T^{101}$ and $T^{110}$, respectively. Then (a) $E_n(L)\equiv E_n^{\pm}(L)$ mod $4$ and (b) $w\equiv x\equiv y\equiv z$ mod $2$.

> **Conjecture 4.13.** Let $L$ be a Latin square of order $n$. The following holds for all $i$, $j$ and $r$. If $n\equiv0$ mod $4$, then
> $E_n\equiv E_{n-1}\equiv2E_{n-2}\equiv2t_{ij}\equiv N_r$ mod $4$, (17) $R_1+R_3+\cdots+R_{n-1}\equiv0$ mod $4$ and $R_2+R_4+\cdots+R_n\equiv E_n$ mod $4$.
> If $n\equiv2$ mod $4$, then $E_{n-1}\equiv2t_{ij}\equiv N_r$ mod $4$.

**What was known.** Best and Wanless proved Conjecture 2.13 for $n\equiv2\pmod4$ (Theorems 2.10 and 2.11 and Corollary 2.12), and that its two parts are
equivalent for even $n$ (Lemma 2.14). They proved that all $t_{ij}$ of one square have the same parity (Corollary 3.8), that $N_r$ is even (Corollary 3.13), and that (17)
is equivalent to $E_{n-1}\equiv2E_{n-2}$ when $4$ divides $n$. That $E_{n-1}$ is even is due to Akbari and Alipour [3].

**The earlier proof.** The repository *latin-square-transversal-parity* by burgerge [7], published on 13 December 2026, states and proves both conjectures in Lean for every positive even order. It also states that one shared bit, the parity of $t_{ij}$,
fixes the remainders of $E_n$, $E_{n-1}$, $N_r$ and the odd sum in (17) modulo $4$. So the results of this note are not new. Section 11 compares the two proofs.

## 2. The theorem

**Theorem 1.** Let $L$ be a Latin square of even order $n=2m\ge2$. All the numbers $t_{ij}$ have the same parity. Let $h\in\{0,1\}$ be this
parity, so $h=1$ if they are odd. Then for every row $r$
$$
N_r\equiv E_{n-1}\equiv2h,\qquad E_n\equiv E_n^{\pm}\equiv(n+2)h\pmod4,\qquad E_{n-2}\equiv(m+1)h\pmod2,
$$
and the numbers $w,x,y,z$ of transversals of the four types are all even or all odd.

**Corollary 2** (proved earlier in [7]). Conjectures 2.13 and 4.13 are true.

*Proof of the corollary from the theorem.* Conjecture 2.13 is part of the theorem. If $4$ divides $n$, then $(n+2)h\equiv2h\pmod4$ and
$m+1$ is odd, so $E_n$, $E_{n-1}$, $2E_{n-2}$, $2t_{ij}$ and $N_r$ are all $\equiv2h\pmod4$. The two congruences in (17) are proved at the end of Section 9.
If $n\equiv2\pmod4$, the second half of Conjecture 4.13 is the first congruence of the theorem, since $2t_{ij}\equiv2h\pmod4$.

Two consequences, both for $n$ divisible by $4$:

- If one $t_{ij}$ is odd, then $E_n\equiv2\pmod4$, so $L$ has a transversal. One can thus infer that a transversal exists without finding one.
 Best and Wanless proved a statement of this kind for odd $n$ (Theorem 3.12).
- As they note, Conjecture 4.13 implies that the number of transversals of every $(n-1)\times n$ Latin rectangle is a multiple of $4$. Such a rectangle is a Latin square without one row $r$, and by their Lemma 3.10
 its number of transversals is $E_n+N_r\equiv2h+2h\equiv0\pmod4$.

The bit $h$ does not determine the common parity of $w,x,y,z$. For order $8$ all four combinations occur. Best and Wanless report this for the orders $8$, $10$ and $12$.

## 3. Worked examples

**Order two.** The only squares have rows $01$ and $10$, up to the names of the symbols. Deleting a row and a column leaves one cell, which is one transversal, so every
$t_{ij}=1$ and $h=1$. The two diagonals carry one symbol each, so $E_1=2$, $E_2=0$ and $N_1=N_2=2$. The theorem predicts $E_1\equiv N_r\equiv2$, $E_2\equiv4\equiv0\pmod4$ and
$E_0\equiv2\equiv0\pmod2$, as is the case.

**Order eight.** Take the square with the rows

```
0 1 2 3 4 5 6 7
1 7 5 2 0 6 4 3
2 6 4 5 3 7 0 1
3 0 7 4 6 1 2 5
4 3 6 7 1 2 5 0
5 2 1 0 7 4 3 6
6 4 3 1 5 0 7 2
7 5 0 6 2 3 1 4
```

It has $E_8=42$ transversals. The array left after deleting the first row and the first column has $67$ transversals, so $h=1$. The theorem says that all $64$ numbers $t_{ij}$ are odd and that
$$
E_8=42\equiv2,\qquad E_7=1994\equiv2\pmod4,\qquad E_6=10575\equiv1\pmod2 .
$$
The numbers $N_r$ are $510,490,466,534,518,494,490,486$, all $\equiv2\pmod4$. The four types occur $7$, $9$, $17$ and $9$ times, all odd, and
$E_8^{\pm}=7+9-17-9=-10\equiv2\pmod4$. The program `tests/check.py` counts all this directly from the definitions.

## 4. Plan of the proof and conventions

The proof counts one more kind of diagonal. For a symbol $y$ let $H_y=H_y(L)$ be the number of diagonals whose set of symbols consists of all symbols except $y$. We show
that $H_y$ has the parity $h$ (Section 6), that this parity does not change when rows, columns and symbols exchange their roles (Section 7), and that it fixes the remainders of
$N_r$, $E_{n-1}$, $E_n$, $E_n^{\pm}$ and $E_{n-2}$ in Theorem 1 (Sections 8 and 9). It does not fix the common parity of $w,x,y,z$. The exchange of roles is the main step. It explains why so many different counts agree.

Throughout $n=2m$ is even. The letters $R$, $C$ and $S$ denote sets of rows, columns and symbols, and $R^c$, $C^c$, $S^c$ their complements. Because $n$ is even, $|S|$ and $|S^c|$ have the
same parity. We often use the following remark.

**Pairing.** Let $g$ be an integer function on the sets of symbols with $g(S^c)\equiv g(S)$ modulo some number, and let $y$ be a symbol. Exactly one of $S$ and $S^c$ does not contain $y$. So
the sum of $g(S)$ over all $S$ is congruent to $2\sum_{S\not\ni y}g(S)$. The same holds if $S$ runs only through sets of even size, or only through sets of odd size. It also holds for sets of rows or columns.

Let $A_S$ be the zero-one matrix whose entry in row $i$ and column $j$ is $1$ exactly if $L_{ij}\in S$. Every row and column of $A_S$ has sum $|S|$, and $A_{S^c}=J-A_S$, where $J$
has all entries $1$. The permanent of $A_S$ is the number of diagonals with all symbols in $S$. Modulo $2$ it equals the determinant.

Rows, columns and symbols play the same role in a Latin square: the set of triples (row, column, symbol) of its cells determines each of the three from the other two. So exchanging roles gives a Latin square again, called a
**conjugate** of $L$. We write $L'$ for the conjugate in which rows and symbols are exchanged, and $L^T$ for the transpose. All conjugates are obtained by repeating these two operations.

## 5. Two determinants

Let $M$ be an $n\times n$ integer matrix, $n$ even, and fix a row $i$ and a column $j$. Let $C(M)$ be the determinant of the matrix obtained from $M$ by changing row $i$ and column $j$ as follows: the
entry at $(i,j)$ becomes $1$, and the other entries of the row and of the column become $0$. Let $F(M)$ be the determinant when the entry at $(i,j)$ becomes $0$ and the other entries of the row and of the
column become $1$.

**Lemma 3.** (1) If all row and column sums of $M$ equal $k$, then $\det M=k\,(n\,C(M)+k\,F(M))$. For every $M$, (2) $F(J-M)=F(M)$ and (3) $C(J-M)=-C(M)-F(M)$.

*Proof.* (1) Replace row $i$ by the sum of all rows, which is $k$ times the row of ones. So $\det M=k\det M_1$, where $M_1$ is $M$ with row $i$ replaced by ones. Now replace column $j$ of $M_1$ by the sum of all
its columns. The new column has the entry $n$ in row $i$ and $k$ elsewhere. Write it as $n$ times a unit column plus $k$ times the column with $0$ in row $i$ and $1$ elsewhere, and split the determinant. The first part is $n\,C(M)$, because with a unit column in place
the other entries of row $i$ do not matter. The second part is $k\,F(M)$.

(2) In the matrix that defines $F(J-M)$ subtract column $j$ from every other column. This gives the matrix that defines $F(M)$, except that in the other $n-1$ columns the entries outside row $i$ have the opposite sign. Changing the sign of these $n-1$ columns
and then of row $i$ gives exactly the matrix of $F(M)$. The number of sign changes is $n$, which is even.

(3) Let $G$ be the determinant of $M$ with all entries of row $i$ and column $j$ replaced by ones. Splitting column $j$ into a unit column and the rest gives $G=C(M)+F(M)$. On the other hand, subtract column $j$ from every other column. Row $i$ becomes a unit row, so
column $j$ outside row $i$ no longer matters, and the other entries are those of $M-J$. So $G=C(M-J)=(-1)^{n-1}C(J-M)=-C(J-M)$.

We write $C(S)$ and $F(S)$ for the values at $M=A_S$. By (2) and (3), $F(S^c)=F(S)$ and $C(S^c)=-C(S)-F(S)$. As $n$ is even, (1) gives $\det A_S\equiv|S|F(S)\pmod2$.

## 6. The numbers $t_{ij}$ and $H_y$ have the same parity

Fix $i$, $j$ and $y$. For a set $I$ of symbols, the number of sets $S$ with $I\subseteq S$ and $y\notin S$ is odd exactly if $I=\{y\}^c$. Summing the number of diagonals with symbols in $S$ over all $S\not\ni y$ therefore counts modulo $2$ just the diagonals with set of symbols
$\{y\}^c$, and
$$
H_y\equiv\sum_{S\not\ni y}\det A_S\equiv\sum_{S\not\ni y}|S|\,F(S)\pmod2. \qquad(4)
$$

Modulo $2$, $C(S)$ is the number of ways to choose one cell in each row except $i$ and each column except $j$, a different column for each row, so that all symbols lie in $S$. Let $I$ be the set of symbols of such a choice and let $u=|I^c|$. As $|I|\le n-1$, we have $u\ge1$. In the sum of $|S|\,C(S)$ over all $S$ this choice contributes
$$
\sum_{S\supseteq I}|S|\equiv\sum_{T\subseteq I^c}|T|=u\,2^{u-1}\pmod2,
$$
where $T=S^c$. This is odd exactly if $u=1$, that is, if the $n-1$ cells carry $n-1$ different symbols. So $t_{ij}\equiv\sum_S|S|\,C(S)$. Combine the terms of $S$ and $S^c$ and use (3):
$$
t_{ij}\equiv\sum_{S\not\ni y}|S|\,(C(S)+C(S^c))\equiv\sum_{S\not\ni y}|S|\,F(S)\equiv H_y\pmod2 .
$$
The left side does not depend on $y$ and the right side does not depend on $i$ and $j$. So all $t_{ij}$ and all $H_y$ have one common parity, which is $h$.

## 7. The parity does not change when roles are exchanged

**Proposition 4.** For every row $i$ and symbol $y$ we have $H_i(L')\equiv H_y(L)\pmod2$. All conjugates of $L$ have the same parity $h$.

Here $H_i(L')$ is the number of ways to choose $n$ cells of $L$, one in each column and one with each symbol, that use every row except row $i$.

*Proof.* **Step 1. Inclusion and exclusion.** Let $N(R,S,j)$ be the number of cells in column $j$ with row in $R$ and symbol in $S$. Let $p(R,S)=1$ if $N(R,S,j)$ is odd for every column $j$, and $p(R,S)=0$ otherwise. Ryser's formula for
the permanent [5] says that the number of diagonals with all symbols in $S$ is
$$
\operatorname{per}A_S=\sum_R(-1)^{|R|}\prod_jN(R,S,j). \qquad(5)
$$
(The sign is $(-1)^{n-|R|}$, and $n$ is even.) As in Section 6, summing over $S\not\ni y$ gives $H_y(L)\equiv\sum_{S\not\ni y}\sum_Rp(R,S)\pmod2$. Exchanging the roles of rows and symbols gives $H_i(L')\equiv\sum_{R\not\ni i}\sum_Sp(R,S)\pmod2$.

**Step 2. Symmetries of $p$.** We have $N(R^c,S,j)=|S|-N(R,S,j)$ and $N(R,S^c,j)=|R|-N(R,S,j)$, and the sum of $N(R,S,j)$ over $j$ is $|R||S|$. Hence:

- If $|S|$ is even, then $p(R^c,S)=p(R,S)$. If $|R|$ is even, then $p(R,S^c)=p(R,S)$.
- If $|R|$ and $|S|$ are both odd, then $p(R,S)=0$, because $n$ odd numbers have an even sum.

Fix $R$. If $|R|$ is odd, then $p(R,S)=0$ for all $S$ of odd size. If $|R|$ is even, then by pairing the sum of $p(R,S)$ over the sets $S$ of odd size is even, and so is the sum over the sets $S$ of even size. So modulo $2$ only the pairs with $|R|$ odd and $|S|$ even matter, and
$$
2H_i(L')\equiv2\sum_{R\not\ni i,\ |R|\text{ odd}}\ \sum_{|S|\text{ even}}p(R,S)=a\pmod4,\qquad a=\sum_{|R|\text{ odd}}\ \sum_{|S|\text{ even}}p(R,S). \qquad(6)
$$
The equality is again pairing, now of $R$ with $R^c$. In the same way $2H_y(L)\equiv b\pmod4$, where $b$ is the sum of $p(R,S)$ over $|R|$ even and $|S|$ odd. It remains to show that $a\equiv b\pmod4$.

**Step 3. Signs.** For sets $R,C,S$ let $\varepsilon(R,C,S)$ be $+1$ or $-1$ according to whether the number of cells with row in $R$, column in $C$ and symbol in $S$ is even or odd. This is symmetric in the three roles. Let $T_{eee}$ be the sum of $\varepsilon(R,C,S)$
over all triples of sets of even size, let $T_{oee}$ be the sum with $|R|$ odd and $|C|,|S|$ even, and so on; the order of the letters is rows, columns, symbols. For fixed $R$ and $S$
$$
\sum_C(-1)^{|C|}\varepsilon(R,C,S)=\prod_j\bigl(1-(-1)^{N(R,S,j)}\bigr)=2^n\,p(R,S).
$$
Summing over $|R|$ odd and $|S|$ even gives $2^na=T_{oee}-T_{ooe}$. But $R\times C$ has $|R||C|$ cells, so $\varepsilon(R,C,S^c)=(-1)^{|R||C|}\varepsilon(R,C,S)$. If $|R|$ and $|C|$ are odd, the terms of $S$ and $S^c$ cancel, so $T_{ooe}=0$ and $2^na=T_{oee}$. In the same way, exchanging rows and symbols, $2^nb=T_{eeo}$.

**Step 4. A free action.** Add the sums for $|R|$ even and $|R|$ odd:
$$
T_{eee}+T_{oee}=\sum_{|C|,|S|\text{ even}}\ \sum_R\varepsilon(R,C,S)=\sum_{|C|,|S|\text{ even}}\ \prod_i\bigl(1+(-1)^{M_i(C,S)}\bigr)=2^nq,
$$
where $M_i(C,S)$ is the number of cells in row $i$ with column in $C$ and symbol in $S$, and $q$ is the number of pairs $(C,S)$ of sets of even size for which all $M_i(C,S)$ are even. Since $M_i(C^c,S)=|S|-M_i(C,S)$ and $M_i(C,S^c)=|C|-M_i(C,S)$, replacing $C$ by $C^c$ or $S$ by $S^c$
leads from such a pair to another. The four pairs $(C,S)$, $(C^c,S)$, $(C,S^c)$, $(C^c,S^c)$ are different, so $q$ is a multiple of $4$. Hence $T_{oee}\equiv-T_{eee}\pmod{4\cdot2^n}$. Exchanging rows and symbols, $T_{eeo}\equiv-T_{eee}\pmod{4\cdot2^n}$. So $2^na\equiv2^nb\pmod{4\cdot2^n}$, which means $a\equiv b\pmod4$.

**Step 5. All conjugates.** This proves the first claim. Transposing a square does not change the sets of symbols on its diagonals, so $H_y(L^T)=H_y(L)$. As every conjugate arises from $L$ by exchanging rows and symbols and by transposing, repeatedly, all have the same parity $h$.

## 8. The numbers $N_r$, $E_n^{\pm}$, $E_n$ and the four types

**The number $N_r$.** We show $N_r=2H_r(L')$, so that $N_r\equiv2h\pmod4$. This equality holds for every order, odd or even.

$H_r(L')$ counts sets of $n$ cells with one cell in each column, one with each symbol, none in row $r$ and at least one in every other row. Exactly one row contains two of the cells. Choose one of these two cells, remove it, and add the cell of row $r$ in the same column. The result has one cell in every
row and column, so it is a diagonal. The new cell carries a symbol different from that of the removed cell, since both lie in the same column. So the symbol of the new cell occurs a second time, the symbol of the removed cell is missing, and $n-1$ symbols occur. This is a diagonal counted by $N_r$.

Conversely, take a diagonal counted by $N_r$. The $n-1$ cells outside row $r$ carry different symbols, namely all but one missing symbol. Remove the cell in row $r$ and add, in the same column, the cell with the missing symbol. It does not lie in row $r$. This undoes the first construction. So the diagonals counted by $N_r$
correspond to the pairs of a set counted by $H_r(L')$ and one of two cells in it.

**The signed count.** For a set $I$ of symbols the sum of $(-1)^{|S|}$ over all $S\supseteq I$ is $1$ if $I$ contains all symbols, and $0$ otherwise. Hence $E_n^{\pm}=\sum_S(-1)^{|S|}\det A_S$. Let $k=|S|$, $C=C(S)$ and $F=F(S)$. By Lemma 3
$$
\det A_S+\det A_{S^c}=k(nC+kF)+(n-k)(-nC-nF+(n-k)F)=(2k-n)(nC+kF).
$$
We claim that $(-1)^k(2k-n)(nC+kF)\equiv(n+2)kF\pmod4$. If $k$ is even, all of $2k-n$, $nC+kF$, $n+2$ and $kF$ are even, so both sides are $\equiv0$. If $k$ is odd, then $n(2k-n)\equiv0\pmod4$ removes the term with $C$, and the left side is $\equiv(n-2k)kF$. The difference to the right side is $2k(k+1)F$ up to sign, which is a multiple of $4$.
Now add over the pairs, that is, over the $S$ that do not contain a fixed symbol $y$. Since $n+2$ is even, (4) gives
$$
E_n^{\pm}\equiv(n+2)\sum_{S\not\ni y}|S|\,F(S)\equiv(n+2)h\pmod4 .
$$

**The number of transversals.** This step is from [1]. For a transversal let $\alpha$, $\beta$, $\gamma$ be the signs of $\sigma_r$, $\sigma_c$, $\sigma_s$. Then $\alpha\beta\gamma=1$, so $\beta=\alpha\gamma$ and $1+\alpha+\beta+\gamma=(1+\alpha)(1+\gamma)$ is $4$ for type $T^{000}$ and $0$ for the others. Let $X_r$, $X_c$, $X_s$ be the sums of $\alpha$, $\beta$, $\gamma$ over all transversals. Then
$$
E_n+X_r+X_c+X_s=4w .
$$
Each of the three sums is the signed count $E_n^{\pm}$ of a conjugate of $L$. By Proposition 4 each is $\equiv(n+2)h\pmod4$. So $E_n\equiv-3(n+2)h\equiv(n+2)h\pmod4$, and in particular $E_n\equiv E_n^{\pm}\pmod4$.

**The four types.** Since $(n+2)h$ is even, $E_n+X_r$, $E_n+X_c$ and $E_n+X_s$ are all $\equiv2(n+2)h\equiv0\pmod4$. They are twice the number of transversals with $\alpha=1$, $\beta=1$ and $\gamma=1$, that is, $2(w+x)$, $2(w+y)$ and $2(w+z)$. So $w+x$, $w+y$ and $w+z$ are even. This proves Conjecture 2.13.

## 9. The numbers $E_{n-1}$ and $E_{n-2}$, and the sums of the $R_k$

**From $R_k$ to $E_k$.** Consider a diagonal with set of symbols $I$ and let $u=|I^c|$. The number of sets $S\supseteq I$ of even size is $1$, $1$, $2$ for $u=0,1,2$, and the number of those of odd size is $0$, $1$, $2$. For $u\ge3$ both numbers are $2^{u-1}$, a multiple of $4$. With $R_0=0$ this gives
$$
\sum_{k\text{ even}}R_k\equiv E_n+E_{n-1}+2E_{n-2},\qquad\sum_{k\text{ odd}}R_k\equiv E_{n-1}+2E_{n-2}\pmod4. \qquad(7)
$$

**The even sum.** We show that $\sum_{k\text{ even}}R_k\equiv2h\pmod4$. Let $k=|S|$ be even and fix a row $i$. Write $N_j$ for $N(R,S,j)$. Combining $R$ and $R^c$ in (5) gives
$$
\operatorname{per}A_S=\sum_{R\not\ni i}(-1)^{|R|}\Bigl(\prod_jN_j+\prod_j(k-N_j)\Bigr).
$$
The bracket is $\equiv2p(R,S)\pmod4$:

- If some $N_j$ is even, then at least two are, because $n$ is even and $\sum_jN_j=|R|k$ is even. The numbers $k-N_j$ have the same parities. So both products are multiples of $4$, and $p(R,S)=0$.
- If all $N_j$ are odd and $4$ divides $k$, then $k-N_j\equiv-N_j$, and the products agree modulo $4$ because $n$ is even. If all $N_j$ are odd and $k\equiv2\pmod4$, then $k-N_j\equiv2-N_j\equiv N_j\pmod4$, and the products agree again. So the bracket is twice an odd number, and $p(R,S)=1$.

As $2p\equiv-2p\pmod4$, the sign $(-1)^{|R|}$ does not matter. Summing over the sets $S$ of even size and using Step 2 of Section 7, by which the sets $S$ of odd size contribute an even number for each $R$,
$$
\sum_{k\text{ even}}R_k\equiv2\sum_{R\not\ni i}\ \sum_{|S|\text{ even}}p(R,S)\equiv2H_i(L')\equiv2h\pmod4 .
$$

**The number $E_{n-2}$.** For a set $X$ with $u$ elements the sum of $\binom{|T|}2$ over all $T\subseteq X$ is $\binom u2\,2^{u-2}$ if $u\ge2$, and $0$ if $u\le1$. It is odd exactly if $u=2$. So $E_{n-2}\equiv\sum_S\binom{|S^c|}2\det A_S\pmod2$. The terms with $|S|$ even vanish modulo $2$. If $k=|S|=2a+1$ is odd, then $|S^c|=2b+1$ with $a+b=m-1$, and $S$ and $S^c$ together
contribute
$$
\Bigl(\tbinom{2b+1}2+\tbinom{2a+1}2\Bigr)F(S)\equiv(a+b)F(S)\equiv(m+1)F(S)\pmod2 .
$$
By (4) the sum over the pairs is $E_{n-2}\equiv(m+1)h\pmod2$.

**The number $E_{n-1}$ and the end of the proof.** From (7) and the even sum
$$
E_{n-1}\equiv2h-E_n-2E_{n-2}\equiv2h-(2m+2)h-2(m+1)h=2h-4(m+1)h\equiv2h\pmod4 .
$$
This completes the proof of Theorem 1. If $4$ divides $n$, then $E_{n-1}\equiv2E_{n-2}\equiv E_n\equiv2h$, so by (7) the odd sum is $\equiv4h\equiv0$ and the even sum is $\equiv2h\equiv E_n\pmod4$. This is (17).

## 10. What Lean checks and what is only written

The Lean files state and prove Theorem 1 and both conjectures for all positive even orders. The conjectures are stated with the definitions of Section 1, with rows, columns and symbols numbered from $0$ to $n-1$. For order two in Section 3, Lean also checks $E_1$, $E_2$, one of the numbers $t_{ij}$ and one of the numbers $N_r$ directly.

Not checked by Lean: the example of order eight, which a program counts; the two consequences after Corollary 2; the remarks about which combinations of parities occur; and the comparison with the literature. The formal proof follows the steps above, with small differences in the order of the arguments. It was written without knowledge of [7] and shares no code with it.

The program `tests/check.py` runs through all diagonals of 2, 200, 300 and 40 pseudorandom squares of orders 2, 4, 6 and 8 and finds no violation. A test is not a proof. It guards against misreading a definition.

## 11. Credit, comparison and limits

**Earlier work.** The conjectures, the parity of a transversal, the four types, and the step from signed counts to $E_n$ are from [1]. The method of pairing a set of symbols with its complement and comparing determinants modulo $2$ comes from Balasubramanian [2], and was developed
by Akbari and Alipour [3] and in [1]. Lemma 3 refines determinant identities of Newman [4] that are used in [1], and an expert would find it routine. We know [2], [3], [4] and [5] only through [1].

**The proof in [7].** The first proof of both conjectures that we know of is the Lean proof [7]. We read its description, its main statements and several of its proof files. We did not run Lean on it. The two proofs have much in common. Both apply inclusion and exclusion to sets of rows or columns and
sets of symbols at the same time, both pair sets with their complements, both compare determinants of complementary symbol sets for the signed count, both exchange the three coordinates for the four types, and both reduce the congruences to one parity. They differ in the middle. In [7] the products are expanded modulo $4$, and the terms that remain are summed with the help of linear maps over the field
with two elements. Here this parity is that of the auxiliary numbers $H_y$, the identity $N_r=2H_r(L')$ is used, and the exchange of roles is proved with sums of signs and a free action (Section 7).

**What this note adds.** A proof that can be read without Lean, a worked example, and a second formal proof, written separately. The congruence for $E_{n-2}$ when $n\equiv2\pmod4$ is not stated in [7], but it follows at once from the congruences given there.

**A third conjecture** of [1], Conjecture 3.15 (31 in the preprint), says that $t_{ac}+t_{bc}+t_{ad}+t_{bd}\equiv0\pmod4$ for every order. A Lean proof of it was published on 28 November 2026 in the open project [6]. We do not use it.

**Limits.** The results are only about even orders. Best and Wanless note that Conjecture 2.13 fails for many squares of odd order. We did not look at moduli larger than $4$, at squares in which only the rows are permutations, or at Latin cubes. We do not know a simple description of the squares with $h=1$, or of those with $w$ odd.

## References

[1] D. Best and I. M. Wanless, *Parity of transversals of Latin squares*, Algebraic Combinatorics 3 (2020), no. 2, 539–557, [doi:10.5802/alco.103](https://doi.org/10.5802/alco.103). Preprint: [arXiv:1912.11230v1](https://arxiv.org/abs/1912.11230v1).

[2] K. Balasubramanian, *On transversals in Latin squares*, Linear Algebra and its Applications 131 (1990), 125–129, [doi:10.1016/0024-3795(90)90378-P](https://doi.org/10.1016/0024-3795(90)90378-P).

[3] S. Akbari and A. Alipour, *Transversals and multicolored matchings*, Journal of Combinatorial Designs 12 (2004), no. 5, 325–332, [doi:10.1002/jcd.20014](https://doi.org/10.1002/jcd.20014).

[4] M. Newman, *Combinatorial matrices with small determinants*, Canadian Journal of Mathematics 30 (1978), no. 4, 756–762, [doi:10.4153/CJM-1978-065-8](https://doi.org/10.4153/CJM-1978-065-8).

[5] H. J. Ryser, *Combinatorial mathematics*, Carus Mathematical Monographs 14, 1963.

[6] open-math-agents, [pull request 24556](https://github.com/lefttosolve2/open-math-agents/pull/24556), Lean proof of Conjecture 31 of arXiv:1912.11230, 28 November 2026.

[7] burgerge, *Parity of Transversals of Latin Squares — Lean 4 proofs of Best–Wanless Conjectures 2.13 and 4.13*, version 1.0.0, 13 December 2026, [github.com/burgerge/latin-square-transversal-parity](https://github.com/burgerge/latin-square-transversal-parity), commit 5bd3ad12b2.
