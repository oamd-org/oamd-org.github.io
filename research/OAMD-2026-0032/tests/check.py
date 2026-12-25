"""Independent exact checks for the edition (pure Python, runs in well under a minute).

1. On random sets of positive integers built from the primes 2, 3, 5, 7, compare four conditions:
   universally free (all arrangements free), the triple condition (T), the gluing condition,
   and "every circuit lies in the universal Markov basis" (fibre-graph test).
2. Lemma 4 (pieces of degree N, used for the Graver basis) on random universally free sets.
3. The fibre of 30030 for A = {390, 546, 770, 1155}: two components, 12 x 14 = 168 Markov elements of that
   degree, and 170 in all with the two lower Betti degrees (the paper reports |M_A| = |Gr_A| = 170).
"""
import itertools, math, random
from functools import reduce

gcd = lambda s: reduce(math.gcd, s)
lcm = math.lcm

def in_monoid(x, T):
    ok = [True] + [False] * x
    for i in range(1, x + 1):
        ok[i] = any(t <= i and ok[i - t] for t in T)
    return ok[x]

def minimal(A):
    return all(not in_monoid(a, [b for b in A if b != a]) for a in A)

def free_for(arr):
    return all(in_monoid(lcm(arr[i], gcd(arr[i + 1:])), arr[i + 1:]) for i in range(len(arr) - 1))

def universally_free(A):
    return all(free_for(list(p)) for p in itertools.permutations(A))

def triple(A):
    for x, y, z in itertools.combinations(A, 3):
        L = lcm(x, y, z)
        if [lcm(x, y), lcm(x, z), lcm(y, z)].count(L) < 2:
            return False
    return True

def gluing(A):
    n, L = len(A), lcm(*A)
    for m in range(1, 2 ** (n - 1)):
        B = [A[i] for i in range(n) if m >> i & 1]
        C = [A[i] for i in range(n) if not m >> i & 1]
        if lcm(gcd(B), gcd(C)) == L and universally_free(B) and universally_free(C):
            return True
    return False

def factorizations(D, A):
    if len(A) == 1:
        return [(D // A[0],)] if D % A[0] == 0 else []
    return [(k,) + f for k in range(D // A[0] + 1) for f in factorizations(D - k * A[0], A[1:])]

def components(F):
    comps = []
    for f in F:
        s = {i for i, v in enumerate(f) if v}
        merged = [c for c in comps if c[0] & s]
        new = (s.union(*[c[0] for c in merged]), [f] + sum([c[1] for c in merged], []))
        comps = [c for c in comps if c not in merged] + [new]
    return comps

def circuits_in_markov(A):
    for i, j in itertools.combinations(range(len(A)), 2):
        comps = components(factorizations(lcm(A[i], A[j]), A))
        if any(i in c[0] and j in c[0] for c in comps):
            return False
    return True

def subsums(u, C):
    s = {0}
    for c, k in zip(C, u):
        s = {a + j * c for a in s for j in range(k + 1)}
    return s

def claim_y(C, N):
    for u in itertools.product(*[range(N // c) for c in C]):
        du = sum(a * c for a, c in zip(u, C))
        free = [C[i] for i in range(len(C)) if u[i] == 0]
        for t in (1, 2):
            r = du - t * N
            if r < 0:
                break
            if (r == 0 or (free and in_monoid(r, free))) and N not in subsums(u, C):
                return False
    return True

random.seed(2026)
sets, circuit_sets = set(), set()  # the samples contain repetitions; these count the different sets
pool = [d for d in range(2, 421) if all(p in (2, 3, 5, 7) for p in range(2, d + 1)
        if d % p == 0 and all(p % q for q in range(2, p)))]
stats = {True: 0, False: 0}
tested = markov_tested = 0
while tested < 600:
    n = random.choice([3, 3, 4, 4, 5])
    A = sorted(random.sample(pool, n)); g = gcd(A); A = [a // g for a in A]
    if len(set(A)) < n or not minimal(A):
        continue
    tested += 1; sets.add(tuple(A))
    uf = universally_free(A)
    vals = [uf, triple(A), gluing(A)]
    if n <= 4 and lcm(*A) <= 3000:
        vals.append(circuits_in_markov(A)); markov_tested += 1; circuit_sets.add(tuple(A))
    assert len(set(vals)) == 1, (A, vals)
    stats[uf] += 1
print("random sample: %d runs on minimal sets (n = 3..5), %d universally free, %d not; all conditions agree"
      " (circuit test in %d of the runs)" % (tested, stats[True], stats[False], markov_tested))

# Second sample, in the unique form a_i = f_i * prod_{j != i} d_j, which gives many universally free sets.
primes = [2, 3, 5, 7, 11, 13]
stats = {True: 0, False: 0}
tested = markov_tested = 0
while tested < 300:
    n = random.choice([3, 4, 4])
    d = random.sample(primes, n)
    f = [random.choice([1, 1, 2, 3, 4, 5, 6]) for _ in range(n)]
    if any(gcd([f[j] for j in range(n) if j != i]) != 1 or math.gcd(f[i], d[i]) != 1 for i in range(n)):
        continue
    A = sorted(f[i] * math.prod(d[j] for j in range(n) if j != i) for i in range(n))
    if len(set(A)) < n or not minimal(A):
        continue
    tested += 1; sets.add(tuple(A))
    uf = universally_free(A)
    vals = [uf, triple(A), gluing(A)]
    if lcm(*A) <= 3000:
        vals.append(circuits_in_markov(A)); markov_tested += 1; circuit_sets.add(tuple(A))
    assert len(set(vals)) == 1, (A, vals)
    stats[uf] += 1
print("unique-form sample: %d runs on minimal sets (n = 3, 4), %d universally free, %d not; all conditions agree"
      " (circuit test in %d of the runs)" % (tested, stats[True], stats[False], markov_tested))
print("both samples together: %d different sets, %d of them with the circuit test" % (len(sets), len(circuit_sets)))

# Embedding dimension four: condition (a) [c_i = gcd(A minus a_i)] together with "every pairwise lcm is a
# Betti degree" (the half of (d) that the proof uses) should force universal freeness.
def cond_a(A):
    for i, a in enumerate(A):
        R = A[:i] + A[i + 1:]
        c = next(k for k in range(1, max(R) + 1) if in_monoid(k * a, R))
        if c != gcd(R):
            return False
    return True

def lcms_are_betti(A):
    return all(len(components(factorizations(lcm(x, y), A))) >= 2 for x, y in itertools.combinations(A, 2))

hits = [0, 0]
hit_sets = set()
tested = 0
while tested < 400:
    d = random.sample(primes, 4)
    f = [random.choice([1, 1, 1, 2, 3, 4, 6]) for _ in range(4)]
    if any(gcd([f[j] for j in range(4) if j != i]) != 1 or math.gcd(f[i], d[i]) != 1 for i in range(4)):
        continue
    A = sorted(f[i] * math.prod(d[j] for j in range(4) if j != i) for i in range(4))
    if len(set(A)) < 4 or not minimal(A) or lcm(*A) > 6000:
        continue
    tested += 1
    if cond_a(A):
        hits[0] += 1
        if lcms_are_betti(A):
            hits[1] += 1; hit_sets.add(tuple(A))
            assert universally_free(A), A
print("n = 4: %d runs, %d satisfy (a), %d of these (%d different sets) have every pairwise lcm a Betti degree; all "
      "those are universally free" % (tested, hits[0], hits[1], len(hit_sets)))

ok = 0
by_size = {2: 0, 3: 0, 4: 0}
while ok < 150:
    n = random.choice([2, 3, 3, 4])
    C = sorted(random.sample(pool, n)); g = gcd(C); C = [c // g for c in C]
    if len(set(C)) < n or 1 in C or not minimal(C) or not triple(C):
        continue
    N = lcm(*C) * random.choice([1, 2, 3])
    if math.prod(N // c for c in C) > 60000:
        continue
    assert claim_y(C, N), (C, N)
    ok += 1; by_size[n] += 1
print("Lemma 4: holds in %d random runs on universally free sets (%d with two elements, %d with three, %d with four)"
      % (ok, by_size[2], by_size[3], by_size[4]))

A = [390, 546, 770, 1155]
F = factorizations(30030, A)
comps = components(F)
sizes = sorted(len(c[1]) for c in comps)
print("fibre of 30030:", len(F), "factorizations, component sizes", sizes,
      "-> Markov elements of degree 30030:", sizes[0] * sizes[1])
low = [len(components(factorizations(b, A))) - 1 for b in (2310, 2730)]
print("Betti degrees 2310, 2730 give", low, "elements; total", sizes[0] * sizes[1] + sum(low))
