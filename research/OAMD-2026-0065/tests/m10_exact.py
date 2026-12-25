"""exact treatment of the exceptional 10-vertex tournaments listed by ten.c"""
import sys
from fractions import Fraction as F
from upper_exact import solve
from gen import canon
m = 10; N = 2**(m-1); L = 4-3/(m-1+F(4*(N+1), 5*N+2)); print('L(10) =', L, float(L))
Ts = sorted({canon([int(x, 16) for x in l.split()[2:]], m) for l in open(sys.argv[1])}); print('exceptional classes', len(Ts))
for T in Ts:
    stat = {'nodes': 0, 'max': 0, 'tight': 0}; solve(T, m, L, stat); print(list(T), 'bounded by L(10):', stat)
