"""Deterministic, exact cross-checks for model K. Not a thermal sampler."""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import factorial


def orbits(p):
    seen = set()
    for i in range(len(p)):
        if i not in seen:
            x, orbit = i, []
            while x not in seen:
                seen.add(x)
                orbit.append(x)
                x = p[x]
            assert x == i
            yield orbit


def windows():
    tests = perms = 0
    for n in range(8):
        u_range = range(1, n + 2)
        c = {u: 0 for u in u_range}
        d = {(u, v): 0 for u in u_range for v in u_range}
        for p in permutations(range(n)):
            perms += 1
            lengths = list(map(len, orbits(p)))
            assert sum(lengths) == n
            for u in u_range:
                for i, j in enumerate(lengths):
                    if j >= u:
                        c[u] += j
                        for l, k in enumerate(lengths):
                            if l != i:
                                for v in range(1, k+1):
                                    d[u, v] += j * k
        for u in u_range:
            assert c[u] == factorial(n) * (n + 1 - u)
            for v in u_range:
                m = max(0, n + 2 - u - v)
                assert 2 * d[u, v] == factorial(n) * m * (m-1)
                tests += 1
    print(f"permutations={perms} orders=0..7 ordered_thresholds={tests} ok")


def seam():
    # Three orbitals. The third one is a spectator. For every possible
    # multiplicity and placement, close an empty path or an out-and-back
    # move. Count each compatible permutation of names explicitly.
    checks = paths = 0
    for n in range(6):
        mass = Counter()
        back = Counter()
        for x in product(range(3), repeat=n):
            counts = tuple(x.count(z) for z in range(3))
            a, b, c = counts
            ways = Counter(tuple(x[p[i]] for i in range(n)) for p in permutations(range(n)))
            matches = factorial(a)*factorial(b)*factorial(c)
            assert len(ways)*matches == factorial(n)
            assert set(ways.values()) == {matches}
            mass[counts] += Fraction(ways[x], factorial(n))
            for i in range(n):
                if x[i] != 0:
                    continue
                middle = list(x)
                middle[i] = 1
                for j in range(n):
                    if middle[j] != 1:
                        continue
                    y = middle.copy()
                    y[j] = 0
                    assert ways[tuple(y)] == matches
                    directed = Fraction(1, a)*Fraction(1, b+1)
                    # The ratio of the placement counts for the first hop
                    # converts the squared 1/a to the symmetric amplitude squared.
                    placements = factorial(n)//(factorial(a-1)*factorial(b+1)*factorial(c))
                    assert Fraction(placements, len(ways)*a*a) == directed
                    back[counts] += directed * ways[tuple(y)] / factorial(n)
                    paths += ways[tuple(y)]
        assert len(mass) == (n+2)*(n+1)//2 and set(mass.values()) == {1}
        assert back == Counter({k: 1 for k in mass if k[0] > 0})
        checks += len(mass)
    print(f"three_sites counts={checks} orders=0..5 sewn_return_paths={paths} ok")


def example(L, axis):
    # A=B=C=0, all spins initially +, hence q=0 and n=4. A positive
    # finite contribution, with no claim of typicality in the Gibbs law.
    sites = [(i, j) for i in range(L) for j in range(L)]
    labels = [(x, k) for x in sites for k in range(4)]
    here = dict(enumerate(x for x, k in labels))
    seat = {s: i for i, s in enumerate(labels)}
    displacement = [[0, 0] for _ in labels]
    n = dict.fromkeys(sites, 4)
    steps = 0
    net = dict.fromkeys(((x, a) for x in sites for a in (0, 1)), 0)

    def tip(x, a):
        y = list(x)
        y[a] = (y[a] + 1) % L
        return tuple(y)

    def exchange(x, a, k, l):
        nonlocal steps
        y = tip(x, a)
        i, j = seat[x, k], seat[y, l]
        # g=1 -> 0 -> 1. Each move flips the first spin on the same edge.
        for r, u, v, sign in [(j, y, x, -1), (i, x, y, 1)]:
            assert here[r] == u and 0 < n[u] and n[v] < 21
            here[r] = v
            n[u] -= 1
            n[v] += 1
            net[x, a] += sign
            assert n[x] + net[x, a] == n[y] - net[x, a] == 4
            displacement[r][a] += sign
            steps += 1
        assert net[x, a] == 0
        seat[x, k], seat[y, l] = j, i

    for _ in range(L+1):
        for x in sites:
            for k in (0, 1):
                exchange(x, axis, k, 2+k)
        # Relabel local seat indices, leaving the physical names in place.
        for x in sites:
            for k in (0, 1):
                seat[x, k], seat[x, 2+k] = seat[x, 2+k], seat[x, k]
    for a in (0, 2):
        for r in range(L-1):
            x = (0, r) if axis == 0 else (r, 0)
            exchange(x, 1-axis, a, a)
            exchange(x, 1-axis, a+1, a+1)
        # The final sewing includes a within-site transposition.
        x = (0, 0)
        seat[x, a], seat[x, a+1] = seat[x, a+1], seat[x, a]
    p = [0] * len(labels)
    for i, s in enumerate(labels):
        j = seat[s]
        assert here[j] == labels[i][0]
        p[j] = i
    result = sorted((len(c), sum(displacement[j][axis] for j in c))
                    for c in orbits(p))
    size, w = 2*L*L, 2*L*(L+1)
    assert result == [(size, -L*w), (size, L*w)]
    assert all(v == 0 for v in net.values())
    print(f"L={L} axis={axis} hops={steps} N={len(labels)} lengths={size},{size} W=-{w},+{w} ok")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    windows()
    seam()
    for L in (5, 6, 11):
        for a in (0, 1):
            example(L, a)
