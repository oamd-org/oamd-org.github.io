"""Independent numerical checks (Python standard library only). They illustrate the theorems and prove nothing."""
import itertools
import math
import random


def lam(p):
    """Lambda(p), directly from the definition: the average over all orders of the coordinates."""
    total, count = 0.0, 0
    for order in itertools.permutations(range(len(p))):
        tail = 0.0
        for j in reversed(order):
            tail += p[j]
            if p[j] > 0:
                total += p[j] * math.log(tail / p[j])
        count += 1
    return total / count


def log_r(a):
    """log R(a) for positive a, by a pattern search over p (the target function is concave)."""
    r = len(a)

    def value(x):
        top = max(x)
        w = [math.exp(v - top) for v in x]
        s = sum(w)
        p = [v / s for v in w]
        return lam(p) + sum(q * math.log(b) for q, b in zip(p, a))
    x = [2 * math.log(b) for b in a]
    best, step = value(x), 0.5
    while step > 1e-8:
        moved = False
        for i in range(1, r):
            for d in (step, -step):
                y = list(x)
                y[i] += d
                v = value(y)
                if v > best:
                    x, best, moved = y, v, True
                    break
        if not moved:
            step /= 2
    return best


def per(rows):
    state = {0: 1.0}
    for row in rows:
        new = {}
        for mask, v in state.items():
            for j, x in enumerate(row):
                if x and not mask >> j & 1:
                    new[mask | 1 << j] = new.get(mask | 1 << j, 0.0) + v * x
        state = new
    return state.get((1 << len(rows)) - 1, 0.0)


def arrangements(a, n):
    return sorted(set(itertools.permutations(list(a) + [0] * (n - len(a)))))


def best(a, n):
    """Largest per(A)^(1/n) over all n x n matrices whose rows are rearrangements of a with zeros."""
    return max(per(c) for c in itertools.combinations_with_replacement(arrangements(a, n), n)) ** (1 / n)


def climb(a, n, tries, rng):
    """The same by random local search, for sizes where a full list is too long."""
    rows, top = arrangements(a, n), 0.0
    for _ in range(tries):
        m = [rng.choice(rows) for _ in range(n)]
        cur, idle = per(m), 0
        while idle < 60:
            i, old = rng.randrange(n), None
            old, m[i] = m[i], rng.choice(rows)
            new = per(m)
            if new > cur:
                cur, idle = new, 0
            else:
                m[i], idle = old, idle + 1
        top = max(top, cur)
    return top ** (1 / n)


def g(t):
    return math.exp(t * t + 4 * t ** 3 / (1 - 2 * t))


rng = random.Random(1)
print("1. The bound G(t) of Theorem 1, the best small matrices, and R(1,t,t)")
for t in (0.01, 0.02, 0.05, 0.1, 0.15, 0.25):
    a = (1, t, t)
    small = max(best(a, 3), best(a, 4), climb(a, 5, 6, rng), climb(a, 6, 4, rng))
    r = math.exp(log_r(a))
    assert small <= g(t) + 1e-12
    if t <= 0.05:
        assert g(t) < r and log_r(a) >= 2 ** (1 / 3) * t * t - 8 / 3 * 2 ** (2 / 3) * t ** 4 - 1e-12
    print(f"   t={t:<5} best matrix (n=3..6) {small:.7f}   G {g(t):.7f}   R {r:.7f}   G<R: {g(t) < r}")

print("2. The new row factor on random matrices with some rows of the form (1,t,t)")
for _ in range(3000):
    n, t = rng.randint(3, 6), rng.choice((0.05, 0.1, 0.25))
    special, rows, bound = arrangements((1, t, t), n), [], 1.0
    for _ in range(n):
        if rng.random() < 0.7:
            rows.append(rng.choice(special))
            bound *= g(t)
        else:
            row = [rng.random() if rng.random() < 0.6 else 0 for _ in range(n)]
            rows.append(row)
            bound *= sum(row)
    assert per(rows) <= bound * (1 + 1e-12)
print("   3000 matrices, no violation")

print("3. R bounds the permanent (known): random matrices up to 4 x 4")
for _ in range(60):
    n = rng.randint(2, 4)
    rows = [[rng.random() ** 2 + 1e-3 for _ in range(n)] for _ in range(n)]
    assert per(rows) <= math.exp(sum(log_r(r) for r in rows)) * (1 + 1e-9)
print("   60 matrices, no violation")

print("4. Two entries: R(a,b) = sqrt(a^2+b^2); equal entries: R = (k!)^(1/k)")
for a in ((1, 0.5), (1, 0.01), (3, 2)):
    assert abs(math.exp(log_r(a)) - math.hypot(*a)) < 1e-7
for k in (2, 3, 4):
    assert abs(math.exp(log_r((1,) * k)) - math.factorial(k) ** (1 / k)) < 1e-7
print("   agree to 7 digits")

print("5. Other vectors with three or four entries (Theorem 3 says that the supremum over all n is below R)")
for a in ((1, .5, .5), (1, .5, .25), (1, 1, .5), (3, 1, 1), (1, .5, .5, .5), (1, 1, 1, .5)):
    sizes = range(len(a), 5)
    top = max(best(a, n) for n in sizes)
    r = math.exp(log_r(a))
    assert top < r - 1e-4
    print(f"   a={a}: best with n<=4 {top:.6f}   R {r:.6f}")
