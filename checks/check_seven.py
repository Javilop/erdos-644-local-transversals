"""Enumerate transversal-pair incidences for the local covers of Section 2.

This checks the masks, including every simultaneous split choice on two
different regions. The inequalities and capacity arguments are in the paper.
The test does not use a solver or third-party packages.
"""
from itertools import product


def require(ok, *data):
    if not ok:
        raise ValueError(data)


def patterns(letters):
    return [frozenset(c for c, bit in zip(letters, bits) if bit)
            for bits in product([False, True], repeat=len(letters))]


def check(name, letters, rules):
    all_edges = frozenset(letters)
    cases = {}
    for p in patterns(letters):
        masks = rules(p)
        if masks is not None:
            cases[p] = [set(m) for m in masks]
            require(cases[p], name, p)
    n = 0
    for p, q in product(cases, repeat=2):
        if p | q != all_edges:
            continue
        require(p != q, name, p)
        for u, v in product(cases[p], cases[q]):
            require(u & v, name, p, q, u, v)
            n += 1
    require(n > 0, name)
    print(name, n, 'ordered tests')
    return n


def triple(p, row):
    # The first three fields are doubles opposite A, B and C respectively.
    parts = ['BC', 'AC', 'AB', 'A', 'B', 'C']
    if len(p) == 3:
        return None
    if not p:
        return ['']
    return row.split()[parts.index(''.join(sorted(p)))].split('/')


def four(p, row, forbid_h=False, forbid_c=False):
    # In order H, P2, P3, A', A'', B', C', P1 minus H.
    xyz = ''.join(sorted(p))
    if (len(p & set('ABC')) == 3 or xyz in ('ACD', 'ABD')
            or forbid_h and xyz == 'BCD' or forbid_c and xyz == 'CD'):
        return None
    parts = ['BCD', 'AC', 'AB', 'AD', 'A', 'BD', 'CD', 'BC']
    if xyz not in parts:
        return ['']
    return row.split()[parts.index(xyz)].replace('-', '').split('/')


def region(p):
    t = ''.join(sorted(p & set('BCE')))
    return {'BE':'X', 'BC':'Y', 'CE':'Z', 'B':'D',
            'C':'U', 'E':'V', '':'O', 'BCE':'bad'}[t]


def fixed(*values):
    return ''.join(str(i+1) for i, bit in enumerate(values) if bit)


def strong(p, step):
    r = region(p)
    g, f = 'G' in p, 'F' in p
    if r == 'bad' or f and r == 'Y':
        return None
    if step == 1:
        if g and (r in 'YD' or f and r in 'XZ'):
            return None
        if r == 'D' and f:
            return ['1','2']
        return [fixed(r in 'XU' or r == 'Z' and (g or f),
                      r == 'Y' or r == 'V' and g and f or r == 'Z' and g)]
    if step == 2:
        return [fixed(r == 'Y' or r in 'XZV' and f,
                      r in 'ZD' or r == 'X' and f,
                      r in 'XU' or r == 'Z' and f)]
    if r == 'Y':
        return ['12','13']
    if r == 'D' and not f:
        return ['1','2','3']
    return [fixed(r in 'VZ' and f,
                  r == 'Z' or r in 'DX' and f,
                  r in 'XU' or r == 'Z' and f)]


def charge(p, split):
    r = region(p)
    g, w = 'G' in p, 'W' in p
    if (r == 'bad' or g and r in 'YD'
            or w and (r in 'XU' or r == 'Z' and g)):
        return None
    if w and r == 'D':
        return ['1','2'] if split else ['1']
    return [fixed(r == 'Y' or r in 'VZ' and g,
                  r in 'YZ' and w or r == 'X' and g or split and r == 'Z' and g)]


def pivot(p):
    b, e, a, w = [s in p for s in 'BEAW']
    if b and e:
        return None if a or w else ['2','13']
    outside = a and not b and not e and w
    base = fixed(e and a or b and not a,
                 b and a or outside or e and a and w,
                 b and a or outside)
    if e and not (a and w):
        return [base+'2',base+'3']
    return [base]


def colours(p):
    t = p & set('ABC')
    if len(t) == 3:
        return None
    if not t:
        return ['']
    # Each allowed colour is indexed by a missing edge.
    masks = []
    for c in set('ABC') - t:
        if 'H' not in p:
            masks.append(c)
        masks.append(set('ABC') - {c})
    return masks


if __name__ == '__main__':
    total = 0
    for name, row in [
            ('Half splits', '12/34 13/24 14/23 13/24 14/23 12/34'),
            ('Star', '123/14 123/24 123/34 1 2 3')]:
        total += check(name, 'ABC', lambda p: triple(p, row))
    for name, row in [
            ('I', '123 1 2 3 1/2/3 1 2 3'),
            ('II', '12 13 1 2 1/2 1/3 1 2'),
            ('III', '12 13/23 1 2 1/2 3 1 2'),
            ('Separate', '- 2 3 1/23 - 2 3 12/13'),
            ('Middle-1', '123 1 2 12/3 1/2/3 1 2 13/23'),
            ('Middle-2', '123 1 2 2/3 1/2/3 1 2 23'),
            ('Minimum', '123 1 1/2/3 2/3 1/2/3 1 - 23')]:
        total += check(name, 'ABCD', lambda p: four(
            p, row, name == 'Separate', name == 'Minimum'))
    for t in (1, 2, 3):
        total += check('Strong-'+str(t), 'BCEGF' if t == 1 else 'BCEF',
                       lambda p: strong(p, t))
    for split in (False, True):
        total += check('Charge split='+str(split), 'BCEGW',
                       lambda p: charge(p, split))
    total += check('Pivot', 'BEAW', pivot)
    total += check('Colours', 'ABCH', colours)
    print('All', total, 'ordered incidence tests passed.')
