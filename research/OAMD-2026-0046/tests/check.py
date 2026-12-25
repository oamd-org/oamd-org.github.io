"""Exact checks for the study. Integers and fractions only, no floating point. Runs in well under a minute."""
import random
from fractions import Fraction as Q
random.seed(46)
F = lambda p: (p[1], p[2], p[3], max(0, p[1], p[2], p[3]) - p[0])
def seq(p, n):
    s = list(p)
    while len(s) < n: s.append(max(s[-1], s[-2], s[-3], 0) - s[-4])
    return s
V1 = lambda p: max(0, *p) + sum(max(0, -t) for t in p)
V2 = lambda p: max(0, *p, p[0]+p[3]) + max(0, p[0], p[1]) + max(0, p[1], p[2]) + max(0, p[2], p[3]) - sum(p)
def blocks(p, k=11): s = seq(p, k+2); return [min(s[j:j+3]) for j in range(k)]
V3 = lambda p: max(blocks(p))

# worked example
p = (5, 2, 1, 3)
print("example", seq(p, 15), "block minima", blocks(p), "V1,V2,V3 =", V1(p), V2(p), V3(p))
def orbit(p):
    o = [p]; q = F(p)
    while q != p: o.append(q); q = F(q)
    return o
a, b = orbit(p), orbit((Q(5), Q(5, 2), Q(1), Q(3)))
print("orbit lengths of (5,2,1,3) and (5,5/2,1,3):", len(a), len(b), "disjoint:", not set(a) & set(b))

# eleven blocks are needed
q = (90, 100, 40, 0); print("start (90,100,40,0):", seq(q, 13), "block minima", blocks(q))
print("maximum over ten blocks, at this state and at the next one:", max(blocks(q, 10)), max(blocks(F(q), 10)), " with eleven:", V3(q), V3(F(q)))
bad = {k: 0 for k in range(1, 14)}
for _ in range(20000):
    u = tuple(random.randint(-9, 9) for _ in range(4))
    for k in bad: bad[k] += max(blocks(u, k)) != max(blocks(F(u), k))
print("number of failures among 20000 starts, by number of blocks:", bad)
assert all(bad[k] for k in range(1, 11)) and not any(bad[k] for k in (11, 12, 13))

# the tables in Step 2
main = 0
for _ in range(400000):
    R = random.choice([3, 6, 50, 10**6]); a, b, c = [random.randint(1, R) for _ in range(3)]
    m = min(a, b, c); d = random.randint(-m, m-1); s = seq((a, b, c, d), 14)
    if min(s[3:8]) <= -m: continue
    main += 1
    if c >= b and b <= a: t = [c-a, c-b, d-c, c-b-d, a-b, max(-d, a-c), a-b+c-d, a, b, min(a+d, c)]
    elif c >= b: t = [c-a, c-b, d-c, c-a-d, max(a-b, -d), b-c, c-d, a, min(b, a+d), max(a, min(b, a+d))+c-b]
    elif b <= a: t = [b-a, c-b, d-c, -d, a-b, a-c, a-d, a, b, c]
    else: t = [b-a, c-b, max(d, b-a)-c, b-a-d, -min(d, b-a), max(b-a-d, 0)+b-c, b-d, a, b, max(b-d, b)-max(b-a-d, 0)-b+c]
    assert s[4:] == t, (a, b, c, d, s[4:], t)
    assert t[7] >= m and t[8] >= m and (t[6] >= m or t[9] >= m)
print("Step 2 tables agree in", main, "cases")

# invariance, values, periodic decreasing starts, transitions of Section 6
for _ in range(60000):
    R = random.choice([2, 5, 40, 10**5]); p = tuple(random.randint(-R, R) for _ in range(4))
    assert V1(F(p)) == V1(p) and V2(F(p)) == V2(p) and V3(F(p)) == V3(p)
    x, w, y, z = sorted((random.randint(0, R) for _ in range(4)), reverse=True)
    q = (x, y, z, w); assert (V1(q), V2(q), V3(q)) == (x, x+w-z, max(z, x-w))
    s = seq((x, w, y, z), 15); assert s[11:] == [x, w, y, z]
    c = w-z
    assert seq(q, 26)[22:] == [x, z, w, y]
    t = random.randint(0, w); s = seq((x, z, w, t), 15)
    if t >= c: assert s[11:] == [x, z, w, t-c]
    if t <= c: assert s[10:14] == [x, x+t-c, z, w]
    X = random.randint(w, x); assert seq((x, X, z, w), 15)[11:] == [x, X-c, z, w]
print("invariance, values, period 11, Section 6 transitions: ok")

# the two open sets in (b), and the pairs with equal integrals in different halves of R
assert [V(u) for u in [(10, 4, 3, 9)] for V in (V1, V2, V3)] == [10, 16, 3] and [V(u) for u in [(10, 2, 1, 3)] for V in (V1, V2, V3)] == [10, 12, 7]
for _ in range(20000):
    x, w, z = sorted((random.randint(0, 99) for _ in range(3)), reverse=True); u, v = (x, z, z, w), (x, x-w, x-w, x-z)
    assert (V1(u), V2(u), V3(u)) == (V1(v), V2(v), V3(v))
    x, y, z, w = sorted((random.randint(0, 99) for _ in range(4)), reverse=True); assert V1((x, y, z, w)) == V2((x, y, z, w)) == x
assert seq((5, 2, 0, 3), 12)[8:] == [5, 4, 2, 5]
u, v = (5, 2, 1, 3), (5, 3, 2, 4); assert [V(u) for V in (V1, V2, V3)] == [V(v) for V in (V1, V2, V3)] == [5, 7, 2] and not set(orbit(u)) & set(orbit(v))
print("examples for R1 and R2, equal values in the two halves, V1 = V2 on decreasing starts: ok")

# the smallest term of the orbit
def low(p, n): return min(seq(p, n))
for _ in range(3000):
    x, w, y, z = sorted((random.randint(0, 12) for _ in range(4)), reverse=True)
    assert -low((x, y, z, w), 13) == max(z, x-w) == -low((x, y, z, w), 900)
print("on the region, -(smallest term) = max(z, x-w): ok")
print("start (3,2,2,1): -(smallest term) =", -low((3, 2, 2, 1), 200), " V3 =", V3((3, 2, 2, 1)))
for k in (2, 10, 100, 1000):
    e = Q(1, k); p = (Q(3), Q(2), 2+e, Q(1)); print("start (3,2,2+1/%d,1): -(smallest term) =" % k, -low(p, 40*k+60), " V3 =", V3(p))
