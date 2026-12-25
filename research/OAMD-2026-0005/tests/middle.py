"""Middle value occurring more than once: equal outer multiplicities do not force equality.

Floating point search with c = 1. Standard library only. Slopes come from the definition.
"""


def h(blocks, top=6):
    out = [1.0] + [0.0]*top
    for z, m in blocks:
        for _ in range(m):
            for j in range(1, top+1):
                out[j] += z*out[j-1]
    return out


def solve(A, B, C, grid=1500):
    def enlarged(a, b):
        return h([(a, A+1), (b, B+1), (1.0, C+1)], 5)

    def root(b):
        lo, hi = -60.0, 60.0
        for _ in range(70):
            mid = (lo+hi)/2
            lo, hi = (lo, mid) if enlarged(mid, b)[3] > 0 else (mid, hi)
        return (lo+hi)/2

    def second(b):
        a = root(b)
        H = enlarged(a, b)
        return a, H[5] - (a+b+1)*H[4]

    found, prev = [], None
    for i in range(grid):
        b = -3 + 4*(i+.5)/grid
        a, k = second(b)
        if a < b and prev and prev[1]*k < 0:
            lo, hi, up = prev[0], b, prev[1] > 0
            for _ in range(60):
                mid = (lo+hi)/2
                lo, hi = (mid, hi) if (second(mid)[1] > 0) == up else (lo, mid)
            a = root(lo)
            x = h([(a, A), (lo, B), (1.0, C)])
            L = 6*x[6]/(A*a*a + B*lo*lo + C)
            slopes = [5*z**4 + 4*x[1]*z**3 + 3*x[2]*z*z + 2*x[3]*z + x[4] - L for z in (a, lo, 1.0)]
            found.append((a, lo, L*sum(1/q for q in slopes)))
        prev = (b, k) if a < b else None
    return found


for sizes in [(1, 1, 1), (1, 2, 1), (2, 3, 1), (1, 9, 1)]:
    print(f"multiplicities {sizes}")
    for a, b, value in solve(*sizes):
        assert value > -0.5 - 1e-9
        print(f"   a={round(a, 6)+0.0:+.6f}  b={round(b, 6)+0.0:+.6f}  c=1  LR={value:+.6f}")
