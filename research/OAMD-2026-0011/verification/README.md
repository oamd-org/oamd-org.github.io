# Verification

## What was run

127 theorems in `Main.lean` were compiled with Lean 4.37.0 and Mathlib revision `b19a33db3379`. `Audit.lean` restates the
main results separately. A fresh kernel replay (`leanchecker --fresh`) then re-checked every compiled declaration. No theorem uses
`sorry` or a custom axiom. The only axioms used are Lean's standard ones: `Classical.choice`, `Quot.sound`, `propext`.

## Check it yourself

You need [Lean](https://lean-lang.org/install/) and about 6 GB of disk space for the Mathlib cache.

~~~sh
git clone https://github.com/oamd-org/research
cd research/research/OAMD-2026-0011/lean
lake exe cache get
lake env lean -o Main.olean Main.lean
LEAN_PATH="$(lake env printenv LEAN_PATH):." lake env lean Audit.lean
~~~

No output from the last two commands means every statement was accepted. Warnings do not affect correctness.

## What this does not show

Lean confirms the formal statements listed in the [statement map](../theorem_mapping.md). It does not check the prose, the references,
or whether the result is new or important.
