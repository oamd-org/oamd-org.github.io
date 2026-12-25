"""Exact check, in whole numbers, of the examples in Section 4 (independent of the Lean file).
The gap H(X+Y) - H(X-Y) = log(prod D^D / prod S^S) / T^2 is printed in natural units."""
from math import log
def run(name, pts, w, add, sub):
    s, d = {}, {}
    for a, x in zip(pts, w):
        for b, y in zip(pts, w):
            u, v = add(a, b), sub(a, b)
            s[u] = s.get(u, 0) + x*y; d[v] = d.get(v, 0) + x*y
    T = sum(w); A = B = 1
    for c in s.values(): A *= c**c
    for c in d.values(): B *= c**c
    assert sum(s.values()) == sum(d.values()) == T*T and A < B
    gap = (sum(c*log(c) for c in d.values()) - sum(c*log(c) for c in s.values()))/T**2
    print(f"{name:10} weights {w}/{T}  sums {[s[k] for k in sorted(s)]}  differences {[d[k] for k in sorted(d)]}  gap {gap:.6f}")
z = lambda m: (lambda a, b: (a+b) % m, lambda a, b: (a-b) % m)
i = (lambda a, b: a+b, lambda a, b: a-b)
P = (0, 1, 3, 4, 5); W = (3, 3, 1, 4, 1)
run("Z", P, W, *i)
run("Z/4", (1, 2, 3), (1, 3, 2), *z(4))
run("Z/5", (0, 1, 2, 3, 4), (1, 1, 2, 7, 5), *z(5))
run("Z/6", (0, 1, 2, 3), (1, 3, 2, 2), *z(6))
run("Z/7", (0, 1, 2, 4), (5, 1, 3, 7), *z(7))
for m in (8, 9, 10): run(f"Z/{m}", P, W, *z(m))
run("(Z/3)^2", ((0,0),(1,0),(0,1),(1,1),(2,1),(1,2),(2,2)), (2,1,1,8,2,2,5),
    lambda a, b: ((a[0]+b[0]) % 3, (a[1]+b[1]) % 3), lambda a, b: ((a[0]-b[0]) % 3, (a[1]-b[1]) % 3))
