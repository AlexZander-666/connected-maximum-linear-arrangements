"""Threshold solution on the fixed positions 1,...,n. Standard library only."""
from argparse import ArgumentParser
from collections import defaultdict
from dataclasses import dataclass
from decimal import Decimal
from math import comb, prod


@dataclass(frozen=True)
class Layer:
    index: int
    upper: int
    take: int
    required: int

    def ways(self):
        ends = min(self.index, 2)
        return sum(comb(ends, j) * comb(self.index-ends, self.take-j)
                   for j in range(self.required, min(self.take, ends)+1))


def layers(n, m):
    if type(n) is not int or type(m) is not int or n < 2 or not n-1 <= m <= n*(n-1)//2:
        raise ValueError('need integer n >= 2 and n-1 <= m <= n*(n-1)/2')
    previous, rank = 0, 0
    for i in range(1, n):
        upper = min(i*(i+1)//2, m-max(0, n-2*i))
        new_rank = min(n, 2*i)-1
        yield Layer(i, upper, upper-previous, new_rank-rank)
        previous, rank = upper, new_rank


def solve(n, m):
    rows = tuple(layers(n, m))
    return sum(row.upper for row in rows), prod(row.ways() for row in rows)


def complete(n, m, include=(), exclude=()):
    """One extremal edge set under the indicated constraints, or None if impossible."""
    rows = tuple(layers(n, m))
    must, forbidden = defaultdict(set), defaultdict(set)
    for edges, target in ((include, must), (exclude, forbidden)):
        for a, b in edges:
            if type(a) is not int or type(b) is not int or not 1 <= a < b <= n:
                raise ValueError('use integer endpoints 1 <= a < b <= n')
            target[n-(b-a)].add(a)
    result = set()
    for row in rows:
        i = row.index
        ends = {1, i}
        chosen, blocked = must[i].copy(), forbidden[i]
        spare = row.take-len(chosen)
        need = max(0, row.required-len(chosen & ends))
        candidates = sorted(ends - chosen - blocked)
        if chosen & blocked or not need <= spare <= i-len(chosen)-len(blocked):
            return None
        if len(candidates) < need:
            return None
        chosen.update(candidates[:need])
        for j in range(1, i+1):
            if len(chosen) == row.take:
                break
            if j not in blocked:
                chosen.add(j)
        result.update((j, j+n-i) for j in chosen)
    return frozenset(result)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int)
    parser.add_argument('m', type=int)
    parser.add_argument('--witness', action='store_true', help='display one optimum')
    args = parser.parse_args()
    try:
        value, count = solve(args.n, args.m)
    except ValueError as exc:
        parser.error(str(exc))
    # Decimal(int) is exact even for counts with thousands of digits.
    print('maximum', Decimal(value))
    print('edge_sets', Decimal(count))
    if args.witness:
        print('positions', sorted(complete(args.n, args.m)))
