"""Reference evaluation oracle for the two SpectralGames reductions.

Python 3.10+, integer and Fraction arithmetic only. Inputs must be explicit
valid menus. A single evaluation is not a fixed-point search. See REVIEW.md.
"""
from fractions import Fraction as Q
from math import ceil, factorial, floor


def exp_grid(x, m):
    """Approximate exp(x), x >= 0, with absolute error <= 2^(-m-4)."""
    x = Q(x)
    n = max(6 * ceil(x), m + 6)
    term = acc = Q(1)
    for j in range(1, n):
        term *= x / j
        acc += term
    grid = 1 << (m + 6)
    return Q(floor(grid * acc), grid)


def log_grid(x, m):
    """Approximate log(x), x >= 1, after binary range reduction."""
    x = Q(x)
    r = x.numerator.bit_length() - x.denominator.bit_length()
    if x < (1 << r):
        r -= 1
    n = m + 6 + (r + 1).bit_length()

    def series(v):
        t = (v - 1) / (v + 1)
        t2, term, total = t*t, t, Q(0)
        for j in range(n):
            total += term / (2*j + 1)
            term *= t2
        return 2*total

    return r * series(Q(2)) + series(x / (1 << r))


def dot(row, x):
    return sum((a * b for a, b in zip(row, x, strict=True)), Q(0))


def entropy(A, B, s):
    """Rows are integer menus after clearing denominators. s is scaled too."""
    U = max((v for menu in A for row in menu for v in row), default=0)
    V = max((v for menu in B for row in menu for v in row), default=0)

    def F(x):
        y = [max(dot(row, x) for row in menu) for menu in B]
        return [min(dot(row, y) for row in menu) for menu in A]

    return Query(len(A), s, len(B)*U*V, F)


def branching(is_max, actions, D, W):
    """actions[i][a] lists pairs (positive mass, count vector), masses sum to D."""
    n = len(actions)
    E = D * 8 * factorial(n) * (D + D*W + 1)**n
    s = D * E

    def rows(outcomes):
        numer = [sum(p * k[j] for p, k in outcomes) for j in range(n)]
        return [[(E-1)*a + D*b for a, b in zip(numer, k, strict=True)]
                for _, k in outcomes]

    menus = [[rows(outcomes) for outcomes in menu] for menu in actions]

    def F(x):
        return [(max if owner else min)(
            min(dot(row, x) for row in options) for options in menu)
            for owner, menu in zip(is_max, menus, strict=True)]

    return Query(n, s, s*W, F)


class Query:
    def __init__(self, n, s, U, F):
        if n < 1 or s < 1 or U < 0:
            raise ValueError("Expected positive dimension and threshold, nonnegative bound")
        self.n, self.F = n, F
        self.b = b = (s+U).bit_length()
        a = 3+n*n+b*n
        self.H = 1+a*(n+1)
        self.C = self.H+n*(b+1)+2
        self.k = 2+a+b+self.C
        self.rate = s - Q(2, 8*factorial(n)*(s+U+1)**n)

    def evaluate(self, z, m):
        """Return integer numerators with denominator 2^m for a dyadic cube query."""
        z = tuple(map(Q, z))
        if m < 0 or len(z) != self.n or any(abs(v) > 1 or
                (v.denominator & (v.denominator-1)) for v in z):
            raise ValueError("Expected a dyadic point in the cube and m >= 0")
        scale = 1 << m
        x = [exp_grid((v+1)*self.C/2, m) for v in z]
        ans = []
        for f in self.F(x):
            ell = log_grid(max(Q(1), f / self.rate), m)
            y = 2*min(Q(self.C), ell)/self.C - 1
            ans.append(max(-scale, min(scale, floor(y*scale + Q(1, 2)))))
        return tuple(ans)

    def decode(self, z, starts):
        """The integer test on an externally supplied valid answer."""
        return all(self.C*(z[i].numerator + z[i].denominator)
                   < 2*self.H*z[i].denominator for i in starts)
