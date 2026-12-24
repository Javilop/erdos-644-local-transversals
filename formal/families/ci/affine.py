"""Check the affine certificates independently, in exact rational arithmetic."""
from fractions import Fraction
from itertools import combinations, product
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

# Independent checks of all the cells used for eight and ten edges.
# Each half-space is represented by (a,b,c,d), meaning ax+by+cz <= d.

def determinant(a, b, c):
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3))


def corners(region):
    points = set()
    for rows in combinations(region, 3):
        x, y, z, t = zip(*rows)
        den = determinant(x, y, z)
        if not den:
            continue
        p = (Fraction(determinant(t, y, z), den), Fraction(determinant(x, t, z), den),
             Fraction(determinant(x, y, t), den))
        if all(a*p[0]+b*p[1]+c*p[2] <= d for a, b, c, d in region):
            points.add(p)
    require(points, region)
    return points


def data_at(scale, x, y, z):
    return dict(k=scale, x=x, y=y, z=z, a=scale-y-z, b=scale-x-z, c=scale-x-y)


def plane(scale, test):
    pos, neg = test.split(' ≤ ')
    def diff(x, y, z):
        data = data_at(scale, x, y, z)
        return value(pos, data) - value(neg, data)
    d = -diff(0, 0, 0)
    return (diff(1, 0, 0)+d, diff(0, 1, 0)+d, diff(0, 0, 1)+d, d)


def piecewise(stem, name, scale, bound, count, region, masks):
    src = Path(stem + 'Loads.lean').read_text()
    table = Path(stem + 'Bins.lean').read_text()
    actual = table.split('theorem place'+name+' ', 1)[1].split('  refine ⟨[L0', 1)[0]
    for j in range(count):
        assigned = re.search(rf'let L{j} := (.+)', actual).group(1).lower().split(' ++ ')
        expected = [s for q, group in zip(parts, masks)
                    for s, m in zip(labels(q, group), group) if m & (1 << j)]
        require(assigned == expected, (stem, name, j, assigned, expected))
    for i, j in [(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)]:
        require(all(a & b for a, b in product(masks[i], masks[j])), (stem, name, i, j))
    region = [(-1,0,0,0), (1,-1,0,0), (0,1,-1,0), (0,1,1,scale)] + region
    blocks = re.findall(r'private theorem sizes'+name+r'([LR]*) (.*?)all_goals grind', src, re.S)
    pending = {''}
    tests = {}
    paths = sorted([path for path, _ in blocks])
    for path in paths:
        for i in range(len(path)):
            if path[:i] in pending:
                pending.remove(path[:i])
                pending.update([path[:i]+'L', path[:i]+'R'])
        require(path in pending, (stem, name, path))
        pending.remove(path)
    require(not pending, (stem, name, pending))
    cut_labels = [v for part, group in zip(parts, masks) for v in labels(part, group)[:-1]]
    for suffix, block in blocks:
        ref = stem + ' ' + name + suffix
        poly = region.copy()
        local = re.findall(r'\(_s\d : (.+)\)', block)
        require(len(local) == len(suffix), ref)
        for t, (expr, side) in enumerate(zip(local, suffix)):
            require(expr.startswith('¬ (') == (side == 'R'), (ref, expr, side))
            inequality = expr[3:-1] if side == 'R' else expr
            require(tests.setdefault(suffix[:t], inequality) == inequality, ref)
            poly.append(tuple((-1 if side == 'R' else 1)*u for u in plane(scale, inequality)))
        cuts = re.findall(r'obtain ⟨u?([xyzabc]\d),\w+⟩ := (rnd|up|down) \(([^)]+)\) \(([^)]+)\)', block)
        require([v for v, _, _, _ in cuts] == cut_labels, ref)
        denom = int(re.search(r'∃ n : Nat, (\d+)\*n\+q', block).group(1))
        direction = {v: mode for v, mode, _, _ in cuts}
        # Twice the maximum possible increase from rounding each internal boundary.
        extra = [0]*count
        for part, group in zip(parts, masks):
            modes = [direction[v] for v in labels(part, group)[:-1]]
            require(len(set(modes)) <= 1, (ref, modes))
            for a, b, mode in zip(group, group[1:], modes):
                for j in range(count):
                    change = ((a >> j) & 1) - ((b >> j) & 1)
                    extra[j] += abs(change) if mode == 'rnd' else 2*max(
                        0, change if mode == 'up' else -change)
        require(max(extra) <= 4, (ref, extra))
        vertices = corners(poly)
        for point in vertices:
            data = data_at(scale, *point)
            prefix = {v: Fraction(value(p, data)-value(n, data), denom) for v, _, p, n in cuts}
            loads = [Fraction(0)]*count
            for part, group in zip(parts, masks):
                pos = [0] + [prefix[v] for v in labels(part, group)[:-1]] + [data[part]]
                require(pos == sorted(pos), (ref, point, part, pos))
                for start, stop, m in zip(pos, pos[1:], group):
                    for j in range(count):
                        if (m >> j) & 1:
                            loads[j] += stop-start
            require(max(loads) <= bound, (ref, point, loads))
        print(f'{ref} passed for {len(vertices)} vertices. Twice the rounding budget {extra}.')


piecewise('Eight', 'I', 43, 34, 5,
          [(1,0,0,12), (1,0,1,34), (0,1,1,41), (0,0,1,22), (1,1,1,52)],
          [[17], [22,28], [11,13], [1,16], [4,16], [1,8,6]])
piecewise('Eight', 'II', 43, 34, 5,
          [(-1,0,0,-12), (1,1,0,31), (0,0,1,21)],
          [[21,24], [9,21], [14,26], [16], [1], [2,8]])
ten = [(0,0,1,101), (1,1,1,199)]
piecewise('Ten', 'I', 150, 101, 7, ten + [(0,1,0,50)],
          [[11], [38], [49,76], [1,2,8], [2,4], [9,80,36]])
piecewise('Ten', 'II', 150, 101, 7, ten + [(0,-1,0,-50), (-1,1,0,58), (2,9,0,771)],
          [[81,104], [13,35], [26,100], [48,64], [1,6,36], [12,20,72,80]])
piecewise('Ten', 'III', 150, 101, 7, ten + [(0,-1,0,-58), (0,1,0,65), (1,-1,0,-58), (0,1,2,199)],
          [[7], [58,106], [28,81], [1,4], [2,32,8], [5,16,72]])
