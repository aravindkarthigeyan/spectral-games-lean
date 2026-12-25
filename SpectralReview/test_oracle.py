"""Regression tests only. The Decimal comparison uses a separate numerical path."""
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from itertools import product

from oracle import branching, entropy, exp_grid, log_grid


def dec(q):
    return D(q.numerator) / D(q.denominator)


def verify(game, z, m):
    u = game.evaluate(z, m)
    x = [((dec(v)+1)*game.C/2).exp() for v in z]
    # Make the very accurate exponential samples rational for the integer row scan.
    f = game.F(list(map(Q, x)))
    for a, v in zip(u, f, strict=True):
        reference = 2 * min(D(game.C), max(D(1), dec(v)/dec(game.rate)).ln())/game.C - 1
        assert abs(a) <= 2**m
        assert abs(D(a)/(2**m)-reference) <= D(2)**(-m), (game.C, z, m, a, reference)


def main():
    count = inner = 0
    for m in [0, 1, 8, 31, 63]:
        for x in map(Q, [0, Q(1, 4), 1, Q(31, 2), 50, 144]):
            assert abs(dec(exp_grid(x,m)) - dec(x).exp()) <= D(2)**(-m-4)
            inner += 1
        for x in [Q(1), Q(9,8), Q(2), Q(3), Q(2**200+3,5)]:
            assert abs(dec(log_grid(x,m)) - dec(x).ln()) <= D(2)**(-m-4)
            inner += 1

    # Strict threshold, including equality and a nonzero rectangular example.
    for c in [0, 1, 2]:
        g = entropy([[(c,)]], [[(1,)]], 1)
        z = (Q(-1 if c == 0 else 1),)
        assert g.decode(z,[0]) == (c == 0)
        assert g.evaluate(z,g.k) == (int(z[0]) * 2**g.k,)
        verify(g,z,g.k)
        count += 1
    h = entropy([[(2,), (3,)], [(0,), (1,)]], [[(1,0), (0,2)]], 3)
    assert h.F([Q(2),Q(3)]) == [12,0]

    # Two actions, both of mean one. Only the second extinguishes.
    line = [(2, (1,))]
    split = [(1,(0,)), (1,(2,))]
    for owner in [False,True]:
        g = branching([owner], [[line,split]], 2, 2)
        z = (Q(1 if owner else -1),)
        assert g.decode(z,[0]) == (not owner)
        assert g.evaluate(z, g.k) == (int(z[0]) * 2**g.k,)
        verify(g,z,g.k)
        count += 1

    # Disconnected split and immortal classes. A global radius test would lose start 0.
    disconnected = branching([False,True],
        [[[(1,(0,0)),(1,(2,0))]], [[(2,(0,1))]]], 2, 2)
    z = (Q(-1), Q(1))
    assert disconnected.decode(z,[0]) and not disconnected.decode(z,[1])
    assert disconnected.evaluate(z,disconnected.k) == (-2**disconnected.k,2**disconnected.k)
    verify(disconnected,z,disconnected.k)
    count += 1
    for game in [h,disconnected]:
        for z in product([Q(-1), Q(-3,8), Q(0), Q(1)], repeat=2):
            for m in [0, 7, 27, 52]:
                verify(game,z,m)
                count += 1
    print(f"PASS {inner} exp/log checks and {count} cube oracle queries")
    print("PASS strict equality, rectangular rows, both owners, critical and disconnected starts")


if __name__ == "__main__":
    with localcontext() as ctx:
        ctx.prec = 260
        main()
