"""Independent exact two-type regression for the branching perturbation.

Each row has two equally likely offspring vectors with entries in {0,1,2}.
Every row law is an unordered pair with repetition. An outcome repeated
twice represents a deterministic row. All comparisons below use integers.
"""
from itertools import combinations_with_replacement, product
from collections import Counter
from math import factorial
from oracle import branching

n, D, W = 2, 2, 2
E = D * 8 * factorial(n) * (D + D * W + 1)**n
threshold = D * E
rows = list(combinations_with_replacement(product(range(W+1), repeat=2), D))


def criterion(law, mean, start):
    # Extinction via the unperturbed two-type classification, independently
    # of the selector. All mean entries use denominator D.
    (a, b), (c, d) = mean
    if b and c:
        # r = (a+d+sqrt((a-d)^2+4bc))/(2D)
        gap = 2*D-a-d
        square = (a-d)**2+4*b*c
        singular = all(sum(o)==1 for row in law for o in row)
        return gap >= 0 and square <= gap*gap and not singular
    reach = [start] + ([1-start] if mean[start][1-start] else [])
    return all(mean[i][i] <= D and any(o[i]!=1 for o in law[i]) for i in reach)


def below(M, start):
    # Test via principal minors on the reachable restriction after perturbation.
    (a, b), (c, d) = M
    if not M[start][1-start]:
        return M[start][start] < threshold
    return a < threshold and d < threshold and (threshold-a)*(threshold-d) > b*c


def main():
    metrics = Counter()
    for law in product(rows, repeat=2):
        mean = [tuple(map(sum,zip(*row))) for row in law]
        matrices = []
        for choice in product(*law):
            M = [[(E-1)*mean[i][j] + D*choice[i][j] for j in range(n)] for i in range(n)]
            assert all(bool(M[i][j]) == bool(mean[i][j]) for i,j in product(range(n),repeat=2))
            matrices.append(M)
        actions = [[[(1,o) for o in row]] for row in law]
        g=branching([False, True],actions,D,W)
        x=(3,5)
        assert g.F(x)==[min(sum(a*b for a,b in zip(M[i],x)) for M in matrices) for i in range(n)]
        metrics['laws']+=1
        for i in range(n):
            expected = criterion(law, mean, i)
            actual = any(below(M,i) for M in matrices)
            assert actual == expected, (law,i,actual,expected)
            metrics['extinction' if actual else 'survival']+=1
            metrics['starts']+=1
            metrics['unreachable_other_type']+=int(not mean[i][1-i])
    for key in sorted(metrics):
        print(key,metrics[key])
    print('PASS two-type criticality, support preservation and selector tests')


if __name__ == '__main__':
    main()
