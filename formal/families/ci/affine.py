"""Check the affine certificates independently, in exact rational arithmetic."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import re


def require(ok, details):
    if not ok:
        raise ValueError(details)


def value(expr, data):
    if expr == '0':
        return 0
    terms = expr.split('+')
    require(all(re.fullmatch(r'\d+\*[kxyz]', s) for s in terms), expr)
    return sum(int(s[:-2])*data[s[-1]] for s in terms)


def extract(block):
    rows = re.findall(r'obtain ⟨u?([xyzabc]\d),\w+⟩ := rnd(\d+) \(([^)]+)\) \(([^)]+)\)', block)
    require(len(rows) == block.count(' := rnd'), rows)
    return rows


def labels(q, masks):
    return [q] if len(masks) == 1 else [f'{q}{i+1}' for i in range(len(masks))]


def check(name, points, masks):
    block = source.split(f'theorem weights{name} ', 1)[1].split('all_goals grind', 1)[0]
    cuts = extract(block)
    which = 'I' if name == 'I' else 'II'
    placement = bins.split(f'theorem place{which} ', 1)[1].split('  refine ⟨[L0', 1)[0]
    for j in range(6):
        actual = re.search(rf'let L{j} := (.+)', placement).group(1).lower().split(' ++ ')
        expected = [s for q, group in zip(parts, masks)
                    for s, m in zip(labels(q, group), group) if m & (1 << j)]
        require(actual == expected, (name, j, actual, expected))
    for i, j in [(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)]:
        require(all(a & b for a, b in product(masks[i], masks[j])), (name, i, j))
    changes = [sum((a ^ b) >> j & 1 for m in masks for a, b in zip(m, m[1:]))
               for j in range(6)]
    require(max(changes) <= 4, changes)
    vertices = sorted({(x, y, z) for y, z in points for x in (0, y)})
    for x, y, z in vertices:
        data = dict(k=46, x=x, y=y, z=z, a=46-y-z, b=46-x-z, c=46-x-y)
        prefix = {q: Fraction(value(p, data)-value(n, data), int(d)) for q, d, p, n in cuts}
        require(len(prefix) == sum(map(len, masks))-6, (name, prefix))
        loads = [Fraction(0)]*6
        for q, group in zip(parts, masks):
            pos = [0] + [prefix[s] for s in labels(q, group)[:-1]] + [data[q]]
            require(pos == sorted(pos), (name, q, data, pos))
            for a, b, m in zip(pos, pos[1:], group):
                for j in range(6):
                    if m & (1 << j):
                        loads[j] += b-a
        require(max(loads) <= 33, (name, data, loads))
    print(f'{name} passed for {len(vertices)} vertices. Bit changes by bin {changes}.')


parts = 'xyzabc'
source = Path('Loads.lean').read_text()
bins = Path('Bins.lean').read_text()
first = [[50], [28], [10, 37], [2, 16, 32], [4, 16, 8], [9, 3, 34, 6, 12]]
second = [[7, 35], [44, 52], [25, 26, 50], [1], [4, 32], [3, 16, 40]]
check('I', [(0, 0), (0, 24), (13, 13), (13, 24)], first)
check('IIa', [(13, 13), (13, 23), (18, 23)], second)
check('IIb', [(13, 13), (18, 23), (20, 20)], second)
