"""Recheck the boundary examples, with no enumeration of candidate graphs."""
from pathlib import Path
from sys import path
path.insert(0, str(Path(__file__).resolve().parent))
from math import comb, prod
import controls
from solve import solve, layers, complete


def from_cases(i, t, d):
    if i == 1:
        return 1
    if d == 2:
        return comb(i-2, t-2)
    if d == 1:
        return comb(i, t)-comb(i-2, t)
    return comb(i, t)


def main():
    controls.main()
    for n, m, expected in ((2, 1, (1, 1)), (5, 4, (12, 2)), (5, 5, (14, 3)),
                           (5, 10, (20, 1)), (6, 5, (19, 1)), (7, 6, (27, 2))):
        rows = tuple(layers(n, m))
        witness = complete(n, m)
        assert solve(n, m) == expected
        assert controls.check(n, m, witness) == expected[0]
        assert all(a.ways() == from_cases(a.index, a.take, a.required) for a in rows)
        assert sum((n-a.index)*a.take for a in rows) == expected[0]
        assert prod(a.ways() for a in rows) == expected[1]
        assert complete(n, m, witness) == witness
        assert all((a.index, a.take, a.required, a.upper) == (i, t, d, u)
                   for a, (i, t, d, _, u) in zip(rows, controls.rule(n, m), strict=True))
        print((n, m), expected, 'reconstructed', controls.fmt(witness))
    prefix = {(1, 5), (1, 4), (2, 5)}
    left, middle, right = (1, 3), (2, 4), (3, 5)
    assert complete(5, 4, prefix | {middle}) is None
    assert complete(5, 4, prefix, {left, right}) is None
    assert complete(5, 4, prefix, {left}) == prefix | {right}
    assert complete(5, 4, prefix, {right}) == prefix | {left}
    assert complete(5, 5, prefix | {left, right}) == prefix | {left, right}
    assert complete(5, 5, prefix | {middle}, {left}) == prefix | {middle, right}
    assert complete(5, 5, prefix | {left}, {left}) is None
    assert complete(6, 5, {(1, 4)}, {(3, 6)}) is None
    assert complete(7, 6, {(2, 6)}) is None
    print('PASS values, two count formulas, direct witnesses, prefix decisions')


if __name__ == '__main__':
    main()
