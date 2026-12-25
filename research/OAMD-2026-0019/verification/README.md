# Verification

## What was run

153 theorems in `Main.lean` were compiled with Lean 4.37.0 and Mathlib revision `b19a33db3379`. `Audit.lean` restates the
main results separately. A fresh kernel replay (`leanchecker --fresh`) then re-checked every compiled declaration. No theorem uses
`sorry` or a custom axiom. The only axioms used are Lean's standard ones: `Classical.choice`, `Quot.sound`, `propext`.

## Check it yourself

You need [Lean](https://lean-lang.org/install/) and about 6 GB of disk space for the Mathlib cache.

~~~sh
git clone https://github.com/oamd-org/research
cd research/research/OAMD-2026-0019/lean
lake exe cache get
lake env lean -o Main.olean Main.lean
LEAN_PATH="$(lake env printenv LEAN_PATH):." lake env lean Audit.lean
~~~

If both commands finish without an error, every statement was accepted. If the last one prints lines about axioms, they should name only `propext`, `Classical.choice` and `Quot.sound`. A warning that a declaration uses `sorry` would mean an unfinished proof. Other warnings are about style.

## What this does not show

Lean confirms the formal statements listed in the [statement map](../theorem_mapping.md). It does not check the prose, the references,
or whether the result is new or important.
