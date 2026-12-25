# General linear methods of order two: the SSP coefficient is at most twice the number of stages

AI-generated research · No human or peer review · Novelty not established

**Summary.** Some time-stepping methods for differential equations inherit the stability of small forward Euler steps. The *SSP coefficient* of a method says how much larger its own steps may be. For Runge–Kutta methods with $s$ stages and order at least two it is at most $2s$. That was conjectured in 2009 and proved in 2026 by others, in three texts [1, 2, 10]. The extension to general linear methods was called an open problem in Ketcheson's thesis of 2009 [11]. We give a direct proof for every general linear method of order at least two whose stages and external values approximate the solution, however many external values it has, and check it in Lean. The bound is a short consequence of known theorems: of a theorem of Aldous and Shepp of 1987 on random waiting times [12], applied to many steps at once, and also of the Runge–Kutta theorem. Section 8 gives both arguments. Here every new evaluation of the right-hand side counts as a stage, and the order is that of the values which the method carries from step to step, without a finishing procedure. Both conventions matter.

## 1. The question

**Why Euler steps.** We solve $u'=F(u)$ step by step. Often some size $\|u\|$ of the solution, for example a norm, must not grow. We assume that the size is convex: the size of an average is at most the same average of the sizes. Suppose that this is known for short forward Euler steps: $\|u+\tau F(u)\|\le\|u\|$ for $0\le\tau\le\tau_E$. Euler's method has only order one. A better method keeps the property if everything it computes is an average of earlier values and of forward Euler steps of size at most $\tau_E$. Such a method is called **strong stability preserving**, or SSP. If its Euler steps have size $h/r$ when its own step has size $h$, then $h\le r\,\tau_E$ is allowed. So $r$ should be large.

**General linear methods.** A general linear method carries $k\ge1$ *external values* $x_1,\dots,x_k$ from step to step and computes $s\ge1$ *stages* $Y_1,\dots,Y_s$ in each step:
$$
Y_i=\sum_{l=1}^kU_{il}x_l+h\sum_{j=1}^sA_{ij}F(Y_j),\qquad
x_l^{+}=\sum_{m=1}^kV_{lm}x_m+h\sum_{j=1}^sB_{lj}F(Y_j).
$$
**Every value at which $F$ is newly evaluated in the step is a stage and counts in $s$.** This includes an evaluation at an old solution value, such as $F(u_n)$, if it was not computed before. The matrices $A,U,B,V$ are real, and $A$ may be full. We assume $U\mathbf 1=\mathbf 1$ and $V\mathbf 1=\mathbf 1$, where $\mathbf 1$ is the vector of ones. So every stage and every external value approximates the solution at some time. The paper [3, eq. (2.5)] makes the same assumption and says that it is no loss of generality, with a reference to Spijker [4]. Runge–Kutta methods are the case $k=1$. Methods that use several old solution values have $k>1$.

**SSP at $r$.** Let $r>0$ and $N=I+rA$. The method is SSP at $r$ if $N$ is invertible and the four matrices
$$
q=rN^{-1}A,\qquad d=N^{-1}U,\qquad Q=rBN^{-1},\qquad D=V-QU
$$
have no negative entry. Then
$$
Y=d\,x+q\left(Y+\tfrac hrF(Y)\right),\qquad x^+=D\,x+Q\left(Y+\tfrac hrF(Y)\right),
$$
and these are averages, because the rows of $(d,q)$ and of $(D,Q)$ sum to one (Section 4). The **SSP coefficient** $C$ is the supremum of all such $r$, and $C=0$ if there is none. This is the number $C(S,T)$ of [3, Section 2.2], for the block matrices $S$ with rows $U,V$ and $T$ with rows $(A,0),(B,0)$.

**Order at least two.** The external values may approximate the solution at different times and with different accuracy. A starting procedure says how. We say that the method has order at least two if there are real numbers $T_l$ and $\sigma_l$ with the following property for every smooth $F$. If the step starts from
$$
x_l=u+T_l\,hF(u)+\tfrac12\sigma_l\,h^2F'(u)F(u)+O(h^3),\qquad l=1,\dots,k,
$$
then $x_l^+$ is given by the same formula up to $O(h^3)$, with $u$ replaced by the exact solution one time step later. So $x_l$ belongs to the time $t+T_lh$. If it is the exact solution at that time up to $O(h^3)$, then $\sigma_l=T_l^2$. We allow any starting procedure of this form. **The condition is on the external values themselves.** We do not allow a finishing procedure, that is, a final formula that combines them into a better approximation.

**Who asked.** Ketcheson's thesis of 2009 [11, Section 6.5, p. 102] says about the Runge–Kutta bound:

> Proving the implication that $C_{\mathrm{eff}}\le2$ for Runge-Kutta methods, and its extension to general linear methods, is the most significant open problem on SSP methods.

Here $C_{\mathrm{eff}}=C/s$. On p. 165 the thesis adds that ongoing work "suggests that this conjecture generalizes to general linear methods". The Runge–Kutta part was proved in 2026 [1, 2, 10]. For the extension, Gottlieb, Grant, Horesh, Lóczi, Shinnar and Trager report a numerical observation in Section 2.2 of arXiv:2611.07981v1 [1]:

> Furthermore, in numerical optimization tests we found that this bound holds not only for all known Runge–Kutta methods, but also for all known general linear methods.

They give no proof for general linear methods. In these passages neither text says how the order and the number of stages of a general linear method are defined. The definitions above are the usual ones, but they are our choice.

## 2. The result

**Theorem 1.** Consider a general linear method with $k$ external values, $U\mathbf 1=\mathbf 1$ and $V\mathbf 1=\mathbf 1$. Let $s$ be its number of stages, where every new evaluation of $F$ counts. Let its order be at least two for the external values themselves, for some starting procedure and without a finishing procedure. If it is SSP at $r$, then $r\le2s$. So its SSP coefficient is at most $2s$. For every $s\ge1$ some method attains $2s$.

The case $k=1$ with $T_1=\sigma_1=0$ is the known result for Runge–Kutta methods [1, 2, 10]. The method that attains the bound is also known. It consists of $s$ implicit midpoint steps of size $h/s$.

**Why the two conventions matter.** Without them the bound is false. Both examples come from the separate session that checked the claims of this edition without seeing our proof, and we thank it for them.

*A finishing procedure.* Carry two values $a$ and $b$ from the same start. In each step advance $a$ by one implicit Euler step of size $h$, and $b$ by two of size $\frac h2$. This has three stages, and it is SSP at every $r>0$, so $C=\infty$. Both values have order one. But the combination $2b-a$ is a better approximation, with an error of size $h^2$ at a fixed time. This does not contradict Theorem 1, because the order equation for $a$ would need $2(T+1)=2T+1$. The combination $2b-a$ is not an average, and it need not inherit the stability property.

*An evaluation that is not counted.* Let $\gamma=\sqrt2$, $r=2+\sqrt2$ and
$$
Y=u_n+\tfrac hr\left(F(u_n)+\gamma F(Y)\right),\qquad u_{n+1}=u_n+\tfrac hr\left(F(u_n)+(1+\gamma)F(Y)\right).
$$
With $G(y)=y+\frac hrF(y)$ this says $Y=\frac1{1+\gamma}G(u_n)+\frac\gamma{1+\gamma}G(Y)$ and $u_{n+1}=G(Y)$. So the method is SSP at $r=2+\sqrt2\approx3.41$. It has order two. Both $F(u_n)$ and $F(Y)$ are new in each step, so $s=2$ and the bound is $4$. Someone who does not count $F(u_n)$ would say $s=1$, and then $3.41$ exceeds $2s$.

**What is not assumed.** We do not assume that $A$ is triangular or that the method is irreducible. We also do not assume zero-stability. It follows: Section 5 shows that $U$ and $V$ have no negative entry when the method is SSP at some $r$. As $V\mathbf 1=\mathbf 1$, all powers of $V$ are then bounded.

**Corollary 2 (multistep Runge–Kutta methods; written proof only, not checked by Lean).** Consider a method that computes $u_{n+1}$ from $u_n,\dots,u_{n-k+1}$ with $s$ new stages per step. It may also use values $F(u_m)$ that were computed as stage derivatives in earlier steps. If it has order at least two, then its SSP coefficient is at most $2s$.

The exact form of these methods is in Section 6. For $s=1$ the corollary contains the known bound $C\le2$ for implicit linear multistep methods [5, Section 2].

## 3. A worked example

The two-step method
$$
u_{n+1}=\tfrac45u_n+\tfrac15u_{n-1}+h\left(\tfrac25F(u_{n+1})+\tfrac45F(u_n)\right)
$$
is implicit. It needs one new value of $F$ per step, because $F(u_n)$ is known from the step before. So $s=1$.

Carry the external values $x_1=u_n$, $x_2=u_n+hF(u_n)$ and $x_3=u_{n-1}$. The only stage is $Y=u_{n+1}=\frac45x_2+\frac15x_3+\frac25hF(Y)$, and the new external values are $Y$, $Y+hF(Y)$ and $x_1$. Hence
$$
A=\left(\tfrac25\right),\quad U=\left(0,\tfrac45,\tfrac15\right),\quad
B=\begin{pmatrix}2/5\\7/5\\0\end{pmatrix},\quad
V=\begin{pmatrix}0&4/5&1/5\\0&4/5&1/5\\1&0&0\end{pmatrix}.
$$
*Order.* The external values have $T=(0,1,-1)$ and $\sigma=(0,0,1)$. The two order equations of Section 4 hold.

*SSP at $r=1$.* Here $N=\frac75$, and
$$
Y=\tfrac47x_2+\tfrac17x_3+\tfrac27\left(Y+hF(Y)\right)
$$
is an average. The new value $Y+hF(Y)$ is itself an Euler step. So the method is SSP at $r=1$. For general $r$ one carries $u_n+\frac hrF(u_n)$ instead. Then the weight of $u_n$ in $Y$ is a positive multiple of $1-r$, so $r=1$ is the largest possible value. The theorem allows $r=2$ for one stage.

This method even has order three, since it is exact for $u=1,t,t^2,t^3$. We return to this in Section 9.

## 4. From the method to averages

**The order equations.** Put $c=UT+A\mathbf 1$. Then $Y_i=u+c_ihF(u)+O(h^2)$, so the step gives
$$
x^+=u+(VT+B\mathbf 1)\,hF(u)+\left(\tfrac12V\sigma+Bc\right)h^2F'(u)F(u)+O(h^3).
$$
The exact solution one step later is $u+hF+\frac12h^2F'F+O(h^3)$. Order at least two requires
$$
x_l^+=u+(1+T_l)\,hF+\left(\tfrac12+T_l+\tfrac12\sigma_l\right)h^2F'F+O(h^3).
$$
For the system $u_1'=1$, $u_2'=u_1$ at $u=0$ the vectors $F$ and $F'F$ are linearly independent. So we may compare coefficients:
$$
VT+B\mathbf 1=T+\mathbf 1,\qquad V\sigma+2Bc=\sigma+2T+\mathbf 1.
$$
The proof uses only these two equations. For $u'=\lambda u$ they are the coefficients of $h\lambda$ and $(h\lambda)^2$, so order two for linear problems is enough.

**Averages.** Let the method be SSP at $r$. We have $U=Nd$, $rA=N-I=Nq$, $rB=QN$ and $V=D+QU$. Hence $d\mathbf 1+q\mathbf 1=N^{-1}(\mathbf 1+rA\mathbf 1)=\mathbf 1$ and $D\mathbf 1+Q\mathbf 1=V\mathbf 1-Q\mathbf 1+Q\mathbf 1=\mathbf 1$.

Let $w=U\sigma+2Ac$. From $Nc=UT+rA\left(c+\frac1r\mathbf 1\right)$ and $Nw=U\sigma+rA\left(w+\frac2rc\right)$ we get
$$
c=d\,T+q\left(c+\tfrac1r\mathbf 1\right),\qquad w=d\,\sigma+q\left(w+\tfrac2rc\right).
$$
The order equations become, with $V=D+QU$ and $rB=QN$,
$$
T+\mathbf 1=D\,T+Q\left(c+\tfrac1r\mathbf 1\right),\qquad \sigma+2T+\mathbf 1=D\,\sigma+Q\left(w+\tfrac2rc\right).
$$

**Units.** Put $H=\frac r2$ and
$$
t_l=HT_l,\qquad g_l=H^2\sigma_l,\qquad a_i=H\left(c_i+\tfrac1r\right),\qquad v_i=H^2\left(w_i+\tfrac2rc_i\right).
$$
So $a_i$ is the time that belongs to the Euler step $Y_i+\frac hrF(Y_i)$. Then $a_i-\frac12=Hc_i$ and $v_i-a_i+\frac12=H^2w_i$. For all $i$ and $l$ we now have
$$
\begin{aligned}
&(1)\quad \sum_md_{im}+\sum_jq_{ij}=1, & &\sum_mD_{lm}+\sum_jQ_{lj}=1,\\
&(2)\quad a_i-\tfrac12=\sum_md_{im}t_m+\sum_jq_{ij}a_j, & &t_l+H=\sum_mD_{lm}t_m+\sum_jQ_{lj}a_j,\\
&(3)\quad v_i-a_i+\tfrac12=\sum_md_{im}g_m+\sum_jq_{ij}v_j, & &g_l+2Ht_l+H^2=\sum_mD_{lm}g_m+\sum_jQ_{lj}v_j.
\end{aligned}
$$
We must show $H\le s$.

## 5. Proof of Theorem 1

**The idea.** Follow the averages backwards in time, from a new value to the stages and on to old values. Each stage on the way moves the mean by only $\frac12$. Order two limits the mean of the squared jumps. There are only $s$ stage times, so a long step $H$ would need long jumps, and their squares would be too large.

**Step 1 (a test function).** Let $E$ be the union of the $s$ intervals $(a_i-\frac12,a_i]$. For real $y$ let $G(y)=2y-2\,|E\cap(-\infty,y]|$, where $|\cdot|$ is total length. Then $G$ is non-decreasing with slope at most $2$, it is constant on each $[a_i-\frac12,a_i]$, and, as $|E|\le\frac s2$,
$$
2y-s\le G(y)\le2y\qquad\text{for all real }y.
$$
For every $i$ and every real $y$ we have
$$
(4)\qquad G(a_i)-G(y)\le(a_i-y)^2 .
$$
If $y\ge a_i-\frac12$, then $G(y)\ge G(a_i-\frac12)=G(a_i)$ and the left side is at most $0$. If $y\le a_i-\frac12$, then the left side is $G(a_i-\frac12)-G(y)\le2(a_i-y)-1\le(a_i-y)^2$.

**Step 2 (the stages).** Let $m$ be the minimum of $g_l-t_l^2-t_l$ over the external values, and let
$$
X_i=v_i-a_i^2+a_i-G(a_i).
$$
Fix $i$. By (4) with $y=a_j$,
$$
v_j=X_j+a_j^2-a_j+G(a_j)\ \ge\ X_j+(2a_i-1)a_j+G(a_i)-a_i^2 .
$$
By (4) with $y=t_l$ and $G(t_l)\le2t_l$ we have $t_l^2+t_l\ge(2a_i-1)t_l+G(a_i)-a_i^2$, so
$$
g_l\ \ge\ m+t_l^2+t_l\ \ge\ m+(2a_i-1)t_l+G(a_i)-a_i^2 .
$$
Insert both estimates into the first equation of (3), and use (1) and (2):
$$
v_i-a_i+\tfrac12\ \ge\ m\sum_ld_{il}+\sum_jq_{ij}X_j+(2a_i-1)\left(a_i-\tfrac12\right)+G(a_i)-a_i^2 .
$$
After rearranging, this says $X_i\ge m\sum_ld_{il}+\sum_jq_{ij}X_j$. By (1) this is the same as
$$
X_i-m\ \ge\ \sum_jq_{ij}(X_j-m)\qquad\text{for all }i.
$$

**Step 3 (a minimum principle).** *If a vector $W$ satisfies $W\ge qW$ in every entry, then $W\ge0$.* The vector $z=N\mathbf 1$ satisfies $z=\mathbf 1+qz$, because $qN=rA$. Let $\varepsilon>0$ and let entry $p$ of $W+\varepsilon z$ be the smallest one. Suppose that it is negative. The row sums of $q$ are at most $1$, so
$$
W_p+\varepsilon z_p\ \ge\ \varepsilon+\sum_jq_{pj}(W_j+\varepsilon z_j)\ \ge\ \varepsilon+(W_p+\varepsilon z_p),
$$
which is impossible. So $W+\varepsilon z\ge0$ for every $\varepsilon>0$, and $W\ge0$ follows.

With $W_i=X_i-m$ we get $X_i\ge m$ for every stage. By $G(a_j)\ge2a_j-s$,
$$
v_j\ \ge\ m+a_j^2+a_j-s .
$$

**Step 4 (the extremal external value).** Choose $l$ with $g_l-t_l^2-t_l=m$ and put $x=t_l+H$. Since $y^2\ge2xy-x^2$ for all real $y$, Step 3 and the definition of $m$ give
$$
v_j\ge m-s-x^2+(2x+1)a_j,\qquad g_{l'}\ge m-s-x^2+(2x+1)t_{l'}
$$
for all $j$ and $l'$. Insert this into the second equation of (3), and use (1) and (2):
$$
g_l+2Ht_l+H^2\ \ge\ m-s-x^2+(2x+1)x\ =\ m-s+x^2+x .
$$
The left side equals $m+t_l+t_l^2+2Ht_l+H^2=m+t_l+x^2$. So $t_l\ge x-s=t_l+H-s$, that is, $H\le s$ and $r\le2s$. ∎

**The bound is attained.** Take $k=1$, $U=\mathbf 1$, $V=1$, and
$$
A_{ij}=\begin{cases}1/s,&j<i,\\1/(2s),&j=i,\\0,&j>i,\end{cases}\qquad B_{1j}=\frac1s,\qquad r=2s .
$$
These are $s$ implicit midpoint steps of size $h/s$. With $T=\sigma=0$ the order equations read $\sum_jB_{1j}=1$ and $\frac2s\sum_{i,j}A_{ij}=1$. The second holds because $A_{ij}+A_{ji}=\frac1s$ for all $i,j$. The matrix $N$ has entries $2$ for $j\le i$ and $0$ otherwise. Its inverse is $\frac12(I-S)$, where $S$ has ones directly below the diagonal and zeros elsewhere. So $q=I-N^{-1}=\frac12(I+S)$, $d$ is $\frac12$ in the first entry and $0$ elsewhere, $Q=(0,\dots,0,1)$ and $D=0$. No entry is negative.

**Zero-stability.** Let the method be SSP at $r$. For a unit vector $e_j$, the vector $W=Ne_j$ satisfies $W-qW=N^{-1}Ne_j=e_j\ge0$. By Step 3, $N\ge0$. So $U=Nd\ge0$ and $V=D+QU\ge0$. This is written only.

## 6. Multistep Runge–Kutta methods

**The class.** The stages and the new value have the form
$$
\sum_{l=0}^{k-1}\left(\alpha_l\,u_{n-l}+h\beta_l\,F(u_{n-l})\right)+h\sum_{j=1}^s\gamma_jF(Y_j),\qquad\sum_l\alpha_l=1,
$$
with separate coefficients for each stage and for $u_{n+1}$. An old derivative is free only if it was computed before. So we assume one of the following.

- (a) Some stage has the same coefficients as $u_{n+1}$. Implicit linear multistep methods are of this kind, with $s=1$.
- (b) Some stage equals $u_n$, and $F(u_n)$ enters only through that stage. So $\beta_0=0$ in every formula.
- (c) No old derivative is used. All $\beta_l$ are zero.

The method is SSP at $r$ if $I+rA$ is invertible, with $A$ the matrix of the coefficients $\gamma_j$ of the stages, and all stages and $u_{n+1}$ are averages, with non-negative weights, of the values $u_{n-l}$, $v_{n-l}=u_{n-l}+\frac hrF(u_{n-l})$ and $Y_j+\frac hrF(Y_j)$. Order at least two means: exact values $u(t_{n-l})$ give $u(t_{n+1})$ up to $O(h^3)$.

**Proof of Corollary 2.** Let the method be SSP at $r$. Carry as external values the $u_{n-l}$ and those $v_{n-l}$ that occur: all in case (a), those with $l\ge1$ in case (b), none in case (c). This is a general linear method with $s$ stages. In one step the old $u$ and $v$ are shifted. A shift has a single weight $1$ in $D$ and a zero row in $Q$. The new $u$ has non-negative weights by assumption. The new $v$ is $Y_j+\frac hrF(Y_j)$ for the stage $j$ in (a) or (b). Its row in $Q$ has a single $1$ and its row in $D$ is zero. So the general linear method is SSP at $r$. If the values $u_{n-l}$ are exact, then $u_{n-l}$ has $T=-l$, $\sigma=l^2$, and $v_{n-l}$ has $T=-l+\frac1r$, $\sigma=l^2-\frac{2l}r$. One step reproduces these numbers one time step later, by the order of the method and because $Y_j=u_{n+1}$ or $Y_j=u_n$. So Theorem 1 applies. ∎

## 7. What Lean checks

The Lean 4 proof covers Theorem 1 as a statement about the matrices $A,U,B,V$: if the row sums are one, the two order equations of Section 4 have a solution $T,\sigma$, and the method is SSP at $r>0$, then $r\le2s$. It also covers the Runge–Kutta case, the fact that the midpoint method satisfies all hypotheses with $r=2s$ for every $s\ge1$, and the fact that the two-step method of Section 3 satisfies them with $r=1$. In Lean, Step 1 builds the function $G$ by induction over the set of stage times, without lengths of sets.

Written only: the two arguments in Section 8 that derive Theorem 1 from the theorem of Aldous and Shepp and from the Runge–Kutta theorem; the two examples in Section 2 that show why the conventions matter; that order at least two, as defined in Section 1, implies the two order equations; Corollary 2; the remark on zero-stability; the statement that $r=1$ is the largest value in Section 3, and that this method has order three; the statements in Section 9, among them the one on order three; the two formulas of Section 1 that write a step as averages (Lean takes the signs of the four matrices as the definition of SSP at $r$); and the meaning of SSP for a size $\|u\|$.

The program `tests/check.py` checks the examples of Sections 3 and 5 in exact arithmetic, and those of Section 2 partly in floating point. For the two-step method it also builds the composite method of Section 8 and checks its order and its signs. It also tests, on 400 random sets of averages, a slightly stronger inequality that the same proof gives when the second order equation is violated.

## 8. Prior work and credit

- **The Runge–Kutta case is not ours.** Ferracina and Spijker [6] conjectured the bound $2s$ for singly diagonally implicit methods. Ketcheson, Macdonald and Gottlieb [7] conjectured it for all implicit Runge–Kutta methods. (We know [6] and [7] through [1], [2] and [8].) Kocsis and Németh [8] proved it for diagonally implicit methods, with uniqueness of the optimal method. The general case was proved in three texts of autumn 2026: a manuscript by S. Shimizu [2] of 20 October, which describes itself as a draft without expert review, a paper by Weng, Yu and Zhu [10, Theorem 5.1] of 27 October, and the paper [1] of 5 November, which has a Lean proof. All three also treat the case of equality. The proofs in [2] and [10] and both proofs in the main text of [1] use a theorem of Aldous and Shepp on random waiting times.
- **The main step for the stages is in [1].** Appendix A of [1] gives an elementary proof. It uses the sums of squared gaps between the ordered stage times as a test vector. Our Steps 1 to 3 use the same idea with a different test function. We found our argument before we read that appendix, but priority for the idea belongs to [1].
- **What we add.** The statement for general linear methods is a short consequence of the theorem of Aldous and Shepp of 1987 [12], once a method is read as a random walk as in [1], [2] and [10]. It is also a short consequence of the Runge–Kutta theorem. Both arguments are shown below. We found neither of them in the literature, and no other proof of the statement. Our own contribution is a direct proof that uses neither theorem, and its Lean version. The external values belong to different times $T_l$ and have different second-order coefficients $\sigma_l$. So the direct proof needs a test function with bounds at every real $y$, not only at the stage times, and the choice of the extremal external value in Step 4.
- **Other known bounds.** For implicit linear multistep methods of order above one, $C\le2$ is stated as known in [5, Section 2]. Section 4 there credits Lenferink, and says that Hundsdorfer and Ruuth proved the bound in a more general sense. We did not open these two works. For explicit methods the bound is $s$ in a broad class of general linear methods [5, Section 1.1]. The paper [5] also says that the coefficient "for many classes of implicit methods" is "known or conjectured to be no greater than twice the number of stages".
- The bound cannot be proved from the stability function alone. The thesis [11, pp. 101–102] says so and gives a rational function with degree $3$ in numerator and denominator for which the corresponding number is at least $6.77$, which is more than $2\cdot3$. Lóczi and Ketcheson [9, Section 4.3] later gave a simpler function of this kind and showed how to verify it.
- Weng, Yu and Zhu [10, Section 6] name two-step Runge–Kutta methods as a direction for future work.
- We found no earlier proof for general linear methods. Novelty is not established.

**Theorem 1 from the theorem of Aldous and Shepp.** This argument comes from a separate review session. It is written only. The theorem [12, pp. 470–471] concerns a continuous-time Markov chain with $p$ states and one more state that is absorbing. If $X$ is the time until absorption from a fixed start, then $\mathrm{Var}(X)\ge\frac1p(\mathbb EX)^2$, that is, $\mathbb EX^2\ge(1+\frac1p)(\mathbb EX)^2$. By averaging over the start, this also holds for a random start, which may be the absorbing state.

Let the method be SSP at $r$, let $T,\sigma$ solve the two order equations, do $n$ steps, and fix $l$. Follow $x_l$ backwards. From an external value go to an external value of the step before or to a stage, with the probabilities in its row of $(D,Q)$. From a stage use its row of $(d,q)$. Stop at a starting value $x_e$. The walk ends with probability one, because $q\ge0$ and $(I-q)^{-1}=N\ge0$. Let $K$ be the number of visits to stages. For $u'=\lambda u$ and $z=h\lambda$ each visit gives the factor $1+\frac zr$. So order two says
$$
\mathbb E\left[\left(1+\tfrac zr\right)^K\left(1+T_ez+\tfrac12\sigma_ez^2\right)\right]=e^{nz}\left(1+T_lz+\tfrac12\sigma_lz^2\right)+O(z^3).
$$
The coefficient of $z$ gives $\mathbb EK=r(n+T_l-\mathbb ET_e)$. With the coefficient of $z^2$ we get, for $n\to\infty$,
$$
\mathrm{Var}(K)=\mathbb EK-2r\,\mathrm{Cov}(K,T_e)+O(1)\le rn+O(\sqrt n),
$$
because $|\mathrm{Cov}(K,T_e)|\le\max_m|T_m|\sqrt{\mathrm{Var}(K)}$. Now give each visit an independent exponential waiting time with mean $1$, and let $X$ be their sum. This is the time until absorption of a chain with $ns$ states, the stages of the $n$ steps. We have $\mathbb EX=\mathbb EK$ and $\mathrm{Var}(X)=\mathbb EK+\mathrm{Var}(K)$. The theorem gives
$$
(rn+O(1))^2\le ns\left(2rn+O(\sqrt n)\right).
$$
Divide by $n^2$ and let $n\to\infty$. This gives $r^2\le2rs$, that is, $r\le2s$. ∎

**Theorem 1 from the Runge–Kutta theorem.** This argument comes from the separate session that searched the literature for this edition. It is written only. Let the method satisfy $U\mathbf 1=\mathbf 1$, $V\mathbf 1=\mathbf 1$ and the two order equations with $T,\sigma$, and let it be SSP at $r$. If a value has the form
$$
y=u+\theta\,hF(u)+\tfrac12\rho\,h^2F'(u)F(u)+O(h^3),
$$
call $\theta$ its *time* and $\rho-\theta^2$ its *defect*. Apply to $y$ a Runge–Kutta step whose result from $u$ has time $a$ and defect $\alpha$. Then the time grows by $a$ and the defect by $\alpha$. Three one-stage steps are SSP at $r$, measured with the step $h$ of the given method:

- forward Euler of size $ah$ with $0<a\le\frac1r$ has time $a$ and defect $-a^2$;
- backward Euler of size $ah$ with any $a>0$ has time $a$ and defect $a^2$;
- implicit midpoint of size $ah$ with $0<a\le\frac2r$ has time $a$ and defect $0$.

*Start.* Let $\tau$ be large. From $u$ we make each $x_l$ with time $T_l+\tau$ and defect $\sigma_l-T_l^2$. We use Euler steps of one kind, whose squared sizes add up to the size of the defect, and then midpoint steps for the remaining time. Let $s_0$ be the number of stages used for all $l$ together.

*Middle.* Do $n$ steps of the given method. Because of $U\mathbf 1=\mathbf 1$ and $V\mathbf 1=\mathbf 1$, the order equations also hold with $T_l+\tau$ and $\sigma_l+2\tau T_l+\tau^2$ in place of $T_l$ and $\sigma_l$. So after $n$ steps $x_1$ has time $n+T_1+\tau$ and still the defect $\sigma_1-T_1^2$.

*Finish.* Cancel this defect with Euler steps whose defects add up to the opposite number. Let them have $s_1$ stages and total time $\tau'$.

The whole computation is one Runge–Kutta method with $s_0+sn+s_1$ stages and step $\Lambda h$, where $\Lambda=n+T_1+\tau+\tau'$. Its defect is $0$, so it has order at least two. Averages of averages are averages, and the matrix $I+rA$ of the whole method is block triangular with invertible blocks. So the whole method is SSP at $r$ with respect to $h$, and at $r\Lambda$ with respect to its own step. The Runge–Kutta theorem in the form of [1, Theorem 2], which does not need irreducibility, gives
$$
r\,(n+T_1+\tau+\tau')\le2\,(s_0+sn+s_1).
$$
The numbers $T_1,\tau,\tau',s_0,s_1$ do not depend on $n$. Divide by $n$ and let $n\to\infty$. This gives $r\le2s$. ∎

An expert who knows either of these theorems and the link between SSP methods and random walks may find Theorem 1 routine.

## 9. Limits

- The result assumes row sums one. External values that are not approximations of the solution, for example scaled derivatives, are allowed only after a change of variables that gives this form.
- The result depends on the two conventions in Section 2: every new evaluation of $F$ counts as a stage, and there is no finishing procedure.
- $C$ is defined here by the signs of matrices. It always guarantees the stability property of Section 1: with $M=\max_l\|x_l\|$, Step 3 for $W_i=M-\|Y_i\|$ gives $\|Y_i\|\le M$, and then $\|x_l^+\|\le M$. That no larger step is allowed is known for irreducible representations [3, Lemma 1], after Spijker. In a reducible method one first merges equal stages. This does not raise $s$, so the bound $2s$ still holds.
- Methods that also use downwind-biased operators are not covered. For them the bound fails [5, Theorem 2.3].
- We do not describe all methods with $C=2s$.
- For order at least three, [1] and [10, Theorem 5.2] prove the smaller bound $s-1+\sqrt{s^2-1}$ for Runge–Kutta methods. It does not carry over. For $s=1$ it is $0$, but the two-step method of Section 3 has order three, one stage and $r=1$. If the number of external values is free, even order three allows no bound below $2s$. The thesis [11, Table 5.2, p. 58] lists optimal implicit $k$-step methods of order three, with one new stage per step. It says that Lenferink had computed those with up to 20 steps. Their coefficients agree with $2-\frac1{k-1}$, which tends to $2$. An example with this coefficient is $u_{n+1}=\alpha\,(u_{n+1}+\tau hF(u_{n+1}))+\beta\,(u_n+\tau hF(u_n))+\gamma\,u_{n-k+1}$ with $\tau=\frac{k-1}{2k-3}$, where $\alpha,\beta,\gamma$ have sum one and are proportional to $\frac{k-1}k$, $1$ and $\frac1{k^2(2k-3)}$. It is exact for $u=1,t,t^2,t^3$, and for positive $\tau,\alpha,\beta,\gamma$ this fixes all four numbers. For $k=2$ it is the method of Section 3. With $s$ such steps of size $h/s$ one gets $s$ stages and $s$ times the coefficient. We do not know the best bound for a given number of external values.

## References

1. S. Gottlieb, Z. Grant, L. Horesh, L. Lóczi, A. Shinnar, B. Trager, *A stability order barrier and SSP bound for Runge–Kutta methods with non-negative coefficients: AI-assisted proofs*, [arXiv:2611.07981v1](https://arxiv.org/abs/2611.07981v1), 5 November 2026.
2. S. Shimizu, *An upper bound 2s for the absolute monotonicity radius of second-order implicit Runge–Kutta methods*, version 0.1.1, Zenodo, 20 October 2026, [doi:10.5281/zenodo.23496399](https://doi.org/10.5281/zenodo.23496399).
3. D. I. Ketcheson, S. Gottlieb, C. B. Macdonald, *Strong stability preserving two-step Runge–Kutta methods*, SIAM Journal on Numerical Analysis 49 (2011), 2618–2639, [arXiv:1106.3626](https://arxiv.org/abs/1106.3626).
4. M. N. Spijker, *Stepsize conditions for general monotonicity in numerical initial value problems*, SIAM Journal on Numerical Analysis 45 (2007), 1226–1245. We know it through [3].
5. D. I. Ketcheson, *Step sizes for strong stability preservation with downwind-biased operators*, SIAM Journal on Numerical Analysis 49 (2011), 1649–1660, [arXiv:1105.5798](https://arxiv.org/abs/1105.5798).
6. L. Ferracina, M. N. Spijker, *Strong stability of singly-diagonally-implicit Runge–Kutta methods*, Applied Numerical Mathematics 58 (2008), 1675–1686.
7. D. I. Ketcheson, C. B. Macdonald, S. Gottlieb, *Optimal implicit strong stability preserving Runge–Kutta methods*, Applied Numerical Mathematics 59 (2009), 373–392.
8. T. A. Kocsis, A. Németh, *Optimal second order diagonally implicit SSP Runge–Kutta methods*, [arXiv:1409.8583](https://arxiv.org/abs/1409.8583), 2014.
9. L. Lóczi, D. I. Ketcheson, *Rational functions with maximal radius of absolute monotonicity*, LMS Journal of Computation and Mathematics 17 (2014), 159–205, [arXiv:1303.6651](https://arxiv.org/abs/1303.6651).
10. Z. Weng, H. Yu, Q. Zhu, *Phase-type representations for strong stability preserving Runge–Kutta methods*, [arXiv:2610.37425v1](https://arxiv.org/abs/2610.37425v1), 27 October 2026.
11. D. I. Ketcheson, *High order strong stability preserving time integrators and numerical wave propagation methods for hyperbolic PDEs*, PhD thesis, University of Washington, 2009, [copy at the university](https://faculty.washington.edu/rjl/students/ketcheson/thesis.pdf).
12. D. Aldous, L. Shepp, *The least variable phase type distribution is Erlang*, Communications in Statistics. Stochastic Models 3 (1987), 467–473, [doi:10.1080/15326348708807067](https://doi.org/10.1080/15326348708807067). We read the [scan on the page of D. Aldous](https://www.stat.berkeley.edu/~aldous/Papers/me32-scan.PDF).
