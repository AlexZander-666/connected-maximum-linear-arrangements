"""Exact designated controls only. No search over graph sizes or optimizers."""
from itertools import combinations
from math import comb


def connected(n, edges):
    assert all(1 <= x < y <= n for x, y in edges)
    reached = {1}
    while True:
        last = len(reached)
        for x, y in edges:
            if x in reached or y in reached:
                reached.update((x, y))
        if last == len(reached):
            return last == n


def weight(edges):
    return sum(y - x for x, y in edges)


def reflect(n, edges):
    return frozenset((n+1-y, n+1-x) for x, y in edges)


def layer(n, i):
    return frozenset((j, j+n-i) for j in range(1, i+1))


def rule(n, m):
    assert n >= 2 and n-1 <= m <= comb(n, 2)
    k = m-n+1
    r = q = 0
    for i in range(1, n):
        newr = min(n, 2*i) - 1
        newq = i*(i+1)//2 - newr
        d = newr-r
        take = d+min(k, newq)-min(k, q)
        assert 0 <= d <= take <= i
        ends = frozenset(((1, n-i+1), (i, n)))
        yield i, take, d, ends, newr+min(k, newq)
        r, q = newr, newq


def approved(n, m, edges):
    return len(edges) == m and all(
        len(edges & layer(n, i)) == take and len(edges & ends) >= d
        for i, take, d, ends, bound in rule(n, m)
    )


def check(n, m, edges):
    assert len(edges) == m
    assert connected(n, edges)
    assert approved(n, m, edges)
    bounds = [b for i, t, d, e, b in rule(n, m)]
    raw = [sum(y-x >= n-i for x, y in edges) for i in range(1, n)]
    assert raw == bounds and weight(edges) == sum(bounds)
    return weight(edges)


def fmt(edges):
    return ','.join(str(x)+str(y) for x, y in sorted(edges))


def main():
    assert check(2, 1, frozenset({(1, 2)})) == 1
    assert check(5, 10, frozenset(combinations(range(1, 6), 2))) == 20
    print('boundaries K2 = 1, K5 = 20')
    base = frozenset({(1, 5), (1, 4), (2, 5)})
    ties = ((1, 3), (2, 4), (3, 5))
    assert base == layer(5, 1) | layer(5, 2)
    assert set(ties) == layer(5, 3)
    trees, five = set(), set()
    for count, family in ((1, trees), (2, five)):
        for choice in combinations(ties, count):
            edges = base.union(choice)
            raw = connected(5, edges)
            assert raw == approved(5, len(edges), edges)
            print('fixed', fmt(edges), 'weight', weight(edges), 'connected', raw)
            if raw:
                assert check(5, len(edges), edges) == 10+2*count
                family.add(edges)
    assert len(trees) == 2 and len(five) == 3
    assert {reflect(5, e) for e in trees} == trees
    quot = {min(tuple(sorted(e)), tuple(sorted(reflect(5, e)))) for e in trees}
    assert len(quot) == 1
    print('mutation reflection quotient', len(trees), '->', len(quot))
    cross = {e for e in five if (2, 4) in e}
    triangle = base.union({(1, 3), (3, 5)})
    assert len(cross) == 2 and five - cross == {triangle}
    print('mutation cross-leaf only', len(five), '->', len(cross),
          'lost', fmt(triangle))
    multiplicity = sorted(sum(t <= e for t in trees) for e in five)
    assert multiplicity == [1, 1, 2]
    print('mutation pay per optimal-tree witness', len(five), '->',
          sum(multiplicity), multiplicity)
    arbitrary = sorted(sum(connected(5, e - {a}) for a in e) for e in five)
    assert arbitrary == [3, 4, 4]
    print('mutation pay per spanning tree', len(five), '->',
          sum(arbitrary), arbitrary)
    wrong5 = base.union({(2, 4)})
    assert not connected(5, wrong5) and not approved(5, 4, wrong5)
    assert weight(wrong5) == 12
    print('mutation omit midpoint condition: same length 12, isolated 3')
    six = frozenset({(1, 6), (1, 5), (2, 6)})
    even_good = six.union({(1, 4), (3, 6)})
    even_bad = six.union({(1, 4), (2, 5)})
    assert check(6, 5, even_good) == weight(even_bad) == 19
    assert not connected(6, even_bad) and not approved(6, 5, even_bad)
    print('mutation require one of the two even ends: same length 19, isolated 3')
    top = frozenset({(1, 7), (1, 6), (2, 7), (1, 5), (2, 6), (3, 7)})
    assert top == frozenset((x, y) for x, y in combinations(range(1, 8), 2)
                            if y-x >= 4)
    correct = (top - {(2, 6)}) | {(1, 4)}
    assert len(top) == 6 and not connected(7, top) and weight(top) == 28
    assert check(7, 6, correct) == 27
    print('mutation drop connectivity: top six 28, isolated 4, connected optimum 27')
    print('PASS designated controls only')


if __name__ == '__main__':
    main()
