from fractions import Fraction

def projector(rows):
    """
    Return (indices, P) for the m-by-n rational matrix `rows`.

    Columns are scanned left to right, and `indices` records those that
    increase rank. Exact Gram-Schmidt produces orthogonal spanning vectors v,
    giving the orthogonal projector P = sum(v v^T / (v^T v)).
    """
    if not isinstance(rows, list) or len(rows) == 0:
        raise ValueError("rows must be a nonempty list")

    n = None
    for row in rows:
        if not isinstance(row, list) or len(row) == 0:
            raise ValueError("each row must be a nonempty list")
        if n is None:
            n = len(row)
        elif len(row) != n:
            raise ValueError("rows must be rectangular")
        for x in row:
            if isinstance(x, bool) or not isinstance(x, (int, Fraction)):
                raise ValueError("entries must be int or Fraction")

    m = len(rows)
    zero = Fraction(0)
    one = Fraction(1)
    basis = []
    indices = []

    for j in range(n):
        v = [Fraction(rows[i][j]) for i in range(m)]
        for q, qq in basis:
            dot = zero
            for i in range(m):
                dot += v[i] * q[i]
            if dot:
                coeff = dot / qq
                for i in range(m):
                    v[i] -= coeff * q[i]
        if any(x != zero for x in v):
            qq = zero
            for x in v:
                qq += x * x
            basis.append((v, qq))
            indices.append(j)

    P = [[zero for _ in range(m)] for _ in range(m)]
    for q, qq in basis:
        inv = one / qq
        for i in range(m):
            qi = q[i]
            if qi:
                factor = qi * inv
                Pi = P[i]
                for j in range(m):
                    Pi[j] += factor * q[j]

    return indices, P
