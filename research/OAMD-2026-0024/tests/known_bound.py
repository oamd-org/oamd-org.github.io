"""The lower bound for Z that follows from known results (Section 10 of the text): pathwidth plus isoperimetry in grids.

The first m vertices in the simplicial order have the fewest outside neighbours among all sets of m vertices, and adding
these neighbours gives another initial segment. So Z of the k-th power is at least the largest value, over m, of
(size of the k-fold neighbourhood of the first m vertices) - m. The program computes this value.
"""


def bounds(b, l):
    order = sorted(((r, t) for r in range(b) for t in range(l)), key=lambda v: (v[0] + v[1], -v[0]))
    pos = {v: i for i, v in enumerate(order)}
    grow, far = [0], -1
    for r, t in order:
        for w in ((r, t), (r + 1, t), (r - 1, t), (r, t + 1), (r, t - 1)):
            far = max(far, pos.get(w, -1))
        grow.append(far + 1)
    size, out = list(range(len(grow))), []
    for k in range(1, l):
        size = [grow[c] for c in size]
        out.append(max(c - m for m, c in enumerate(size)))
    return out


n = 0
for b in range(2, 15):
    for l in range(b, 34):
        for k, g in enumerate(bounds(b, l), 1):
            assert g <= b * k and (g == b * k) == (b <= 3 or k <= l - b + 2), (b, l, k, g)
            n += 1
print(f"{n} cases with 2 <= b <= 14, b <= l <= 33, 1 <= k < l:")
print("the known bound equals bk exactly when b <= 3 or k <= l-b+2")
print("b = l = 4, k = 1, 2, 3:", bounds(4, 4), "while bk =", [4, 8, 12])
