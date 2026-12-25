# Numerical checks, standard library only. (1) PEPit's printed value, (2) the simplex run in exact order of play,
# (3) random linear-loss runs never exceed the value.
import math, random
V = lambda n: sum(math.sqrt((k+1)/(2*k)) for k in range(1, n+1))
print("M=1, D=1/2, n=2: formula", .5*V(2), " PEPit prints 0.933012716710238")
print("values for M=D=1:", [round(V(n), 6) for n in range(1, 7)], " numerical search (search.py): 1, 1.866025, 2.682522, 3.473091")
dot = lambda a, b: sum(x*y for x, y in zip(a, b))
for n in (1, 2, 3, 5, 10):
    pts = [[(i == j)/math.sqrt(2) for j in range(n+1)] for i in range(n+1)]          # side 1; pts[n] = u
    F = [0.0]*(n+1); R = 0
    for t in range(n):
        assert F[t] <= min(F)+1e-12                                                   # x_t is a leader
        m = n-t; c = [sum(p[j] for p in pts[t+1:])/m for j in range(n+1)]
        g = [a-b for a, b in zip(pts[t], c)]; s = math.sqrt(dot(g, g)); g = [a/s for a in g]
        R += dot(g, pts[t])-dot(g, pts[n]); F = [f+dot(g, p) for f, p in zip(F, pts)]
    print("simplex run, n =", n, " regret", R, " value", V(n))
random.seed(2); worst = 0
for _ in range(60000):
    n = random.choice([2, 3, 4]); d = random.choice([1, 2, 3, 4]); N = random.randint(n+1, n+3)
    P = [[random.gauss(0, 1) for _ in range(d)] for _ in range(N)]
    D = max(math.dist(a, b) for a in P for b in P); F = [0.0]*N; loss = 0
    for t in range(n):
        i = random.randrange(N) if t == 0 else min(range(N), key=F.__getitem__)
        if random.random() < .7:                                                      # push the leader up against the others
            j = min((k for k in range(N) if k != i), key=lambda k: F[k]+random.random()); g = [a-b for a, b in zip(P[i], P[j])]
        else: g = [random.gauss(0, 1) for _ in range(d)]
        s = math.sqrt(dot(g, g)); g = [a/s for a in g]; loss += dot(g, P[i]); F = [f+dot(g, p) for f, p in zip(F, P)]
    worst = max(worst, (loss-min(F))/(D*V(n)))
print("largest regret / value over 60000 random runs:", worst)
