"""Where does the vector v_D fail? Floating point search over all types (A,1,C) with A != C and
A+1+C <= 13, in degrees 6 to 14. Standard library only, about one minute. A search on a grid can
miss critical points, so the list of failures may be incomplete."""
import io
from contextlib import redirect_stdout

with redirect_stdout(io.StringIO()):       # check.py runs its own tests on import
    from check import points, facts, v_D, form

for k in (3, 4, 5, 6, 7):
    seen = 0; bad = []; least = 9
    for A in range(1, 12):
        for C in range(1, 12):
            if A == C or A + C + 1 > 13:
                continue
            for vals in points((A, 1, C), k, 100):
                x, L, s, LR, fac, err = facts(vals, (A, 1, C), k)
                n = len(x); M = 2 * k - 2
                least = min(least, LR + (k - 2) / (k - 1), fac - k / (2 * (k - 1)))
                seen += 1
                a, b, c = vals
                val = 1 * M * M + (A * (A + 1) * s[0] + 2 * (n + M - 1) ** 2 * s[1] + C * (C + 1) * s[2]) / L
                if val > 0:
                    v = v_D((A, 1, C), k); q = form(x, L, k, v) / L
                    t = sum(p * r for p, r in zip(x, v)) / sum(p * p for p in x)
                    w = [p - t * r for p, r in zip(v, x)]
                    assert abs(q - val) < 1e-6 * (1 + abs(q))
                    bad.append(f"({A},1,{C}): {q:.3f} L, tangent part {form(x, L, k, w) / L:.3f} L")
    print(f"degree {2*k}: {seen} critical points with h_1 > 0; bounds of Theorems 1 and 2 hold: {least > 0}; v_D fails at", "; ".join(bad) or "none")
