#!/usr/bin/env python3
"""Exact checks for the edition (standard library only, about 20 seconds)."""
import math, random
from fractions import Fraction as F

random.seed(20261225)

def evaluate(agents, prob):
    """agents: list of (position, approves1, approves2). prob: chance of facility 1 on a tie.
    Returns (best possible welfare, expected welfare of random dictatorship)."""
    def w(j, y):
        return sum(1 - abs(a[0] - y) for a in agents if a[1 + j])
    total = F(0)
    for x, one, two in agents:
        if one and two: total += prob * w(0, x) + (1 - prob) * w(1, x)
        else: total += w(0, x) if one else w(1, x)
    best = max(w(j, a[0]) for j in (0, 1) for a in agents)  # a best place is always at an agent
    return best, total / len(agents)

def proportional(agents):
    n1 = sum(1 for a in agents if a[1]); n2 = sum(1 for a in agents if a[2])
    return F(n1, n1 + n2)

print("1. Worked example: at 0, 15 agents want only facility 1 and 15 want both; at 1, 10 want only 1 and 10 want only 2")
ex = [(F(0), 1, 0)] * 15 + [(F(0), 1, 1)] * 15 + [(F(1), 1, 0)] * 10 + [(F(1), 0, 1)] * 10
for name, p in (("p = 1/2", F(1, 2)), ("proportional, p = " + str(proportional(ex)), proportional(ex)), ("p = 0", F(0))):
    o, e = evaluate(ex, p); print(f"   {name}: best {o}, expected {e} = {float(e):.4f}, ratio {o/e} = {float(o/e):.5f}")

print("2. Six agents without ties")
six = [(F(0), 1, 0)] * 3 + [(F(1), 1, 0), (F(0), 0, 1), (F(1), 0, 1)]
o, e = evaluate(six, F(1, 2)); print(f"   best {o}, expected {e}, ratio {o/e}")

print("3. The identities of the proof, at 3000 random rational points each")
r = lambda: F(random.randint(-20, 20), random.randint(1, 7))
for _ in range(3000):
    a0, a1, b0, b1, c0, c1, t = (r() for _ in range(7))
    n = a0+a1+b0+b1+c0+c1; W = a0+c0; D = n+c0+c1; K = c0*(a0-b0)+c1*(a1-b1)
    S0 = a0*a0+a1*a1+b0*b0+b1*b1+c0*c0+c1*c1+c0*(a0+2*b0)+c1*(a1+2*b1)
    Z = (a1-b1)**2/2+c1**2/2+(a1+b1+c1-t*W)**2/2
    q = 2*t*t+4*t-3
    assert S0+q*K-t*n*W == Z+q*a1*c1+(1-q)*b1*c1+(1-q-t*t)/4*(a0-c0)**2+(b0-t*(a0-c0)/2)**2+(2-q-2*t)*b0*c0
    assert S0+K-t*n*W == Z+a1*c1+(1-t-F(3, 4)*t*t)*W**2+(b0-t*W/2)**2+b0*c0
    L = D*S0+(a0+a1+c0+c1)*K-F(2, 3)*D*n*W
    G = c1*((a0+a1+c0+c1)*a1+(b0+b1+c0+c1)*b1)
    assert L == D*((a1+c1/2-W/3)**2+(b1+c1/2-W/3)**2+(b0-W/3)**2+c1**2/2+b0*c0)+(b0+b1+c0+c1)*c0*(b0-a0)+G
    M = F(2, 3)*W; e = a0-b0; s = c0; d = b1-a1; h = a1+b1+2*c1-M; E = M-e
    assert D == 4*M-e+h
    assert L == D*(d*d/2+h*h/4+E*(E-s/2))+s*e*(e-d)/2+D*(a1+b1-M)**2/4+G
    assert (M/2+E)*(F(15, 32)*(M-E)**2-2*M*E)+4*M*E*E == M*(F(15, 64)*M*M-M*E+F(83, 64)*E*E)+F(15, 32)*E**3
print("   all hold")

print("4. Random instances with 1 to 9 agents and rational positions")
rho = lambda p: 1/(math.sqrt((5+min(p, 1-p))/2)-1)
worst = F(0); seen = {}
for _ in range(40000):
    L = random.choice([1, 2, 3, 7])
    ag = [(F(random.randint(0, L), L),) + random.choice([(1, 0), (0, 1), (1, 1)]) for _ in range(random.randint(1, 9))]
    o, e = evaluate(ag, proportional(ag)); assert 2*o <= 3*e; worst = max(worst, o/e)
    p = F(random.randint(0, 6), 6); o, e = evaluate(ag, p); x = float(o/e)
    assert x <= rho(float(p))+1e-12; seen[p] = max(seen.get(p, 0), x)
print("   proportional rule, exact: no ratio above 3/2, largest", worst)
print("   fixed p, floating point: largest ratio seen and the bound")
for p in sorted(seen): print(f"      p = {p}: {seen[p]:.5f} <= {rho(float(p)):.5f}")

print("5. Strategyproofness of the proportional rule: 6000 random misreports, exact")
def expected_utility(true, reports):
    n1 = sum(1 for a in reports if a[1]); n2 = sum(1 for a in reports if a[2]); p = F(n1, n1+n2); u = F(0)
    for x, one, two in reports:
        for j, pr in ((1, (p if two else 1) if one else 0), (2, ((1-p) if one else 1) if two else 0)):
            if true[j]: u += pr*(1-abs(true[0]-x))
    return u/len(reports)
gain = 0
for _ in range(6000):
    ag = [(F(random.randint(0, 6), 6),) + random.choice([(1, 0), (0, 1), (1, 1)]) for _ in range(random.randint(1, 7))]
    lie = [(F(random.randint(0, 6), 6),) + random.choice([(1, 0), (0, 1), (1, 1)])] + ag[1:]
    gain += expected_utility(ag[0], lie) > expected_utility(ag[0], ag)
print("   profitable misreports found:", gain)

print("6. The two examples of Section 2: expected welfare of the random pair (agent, approved facility) and of the proportional rule")
def random_pair(agents):
    pairs = [(x, j) for x, one, two in agents for j, a in ((0, one), (1, two)) if a]
    return F(1, len(pairs)) * sum(sum(1 - abs(a[0] - x) for a in agents if a[1 + j]) for x, j in pairs)
for ag in ([(F(0), 1, 1), (F(0), 1, 1), (F(1), 0, 1)], [(F(0), 1, 0), (F(0), 1, 1)]):
    print(f"   {random_pair(ag)} and {evaluate(ag, proportional(ag))[1]}")
