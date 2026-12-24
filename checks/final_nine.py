"""Independent checks for the revised argument with 46 units."""
from fractions import Fraction as F
from itertools import product, combinations


def must(value):
    if not value:
        raise ValueError("check failed")


def masks():
    # The low four bits are the B_i. The high bit is membership of A.
    all_masks = {}
    for y in range(32):
        b = y & 15
        if b == 15:
            continue
        mandatory = b if y & 16 else 0
        all_masks[y] = {mandatory | (1 << j) for j in range(4) if not b & (1 << j)}
    checks = 0
    for x, y in product(all_masks, repeat=2):
        if x | y != 31:
            continue
        must((x & 15) and (y & 15))
        for u, v in product(all_masks[x], all_masks[y]):
            must(u & v)
            checks += 1
    print("Final masks passed", checks, "ordered tests")


def gap():
    # On each interval the tested inequalities are affine, so endpoint
    # checks suffice. Later steps use the open gaps from the earlier ones.
    for i, (lo, hi) in enumerate(((19, 21), (21, 23), (13, 19), (11, 24))):
        for p in (lo, hi):
            q, r = (19, 40-p) if i == 0 else (F(59-p, 2),)*2
            must(0 <= q <= 46-p and 0 <= r <= 46-p and q+r == 59-p)
            if i == 0:
                must(max(p,q,r) <= 21)
                must(all(a+b <= 40 for a,b in combinations((p,q,r), 2)))
            elif i == 1:
                must(q == r <= p and 3*q + 2*p <= 100)
            elif i == 2:
                must(max(p,q,r) <= 23)
            else:
                must(max(p,q,r) <= 24)
    print("Gap endpoint tests passed")


if __name__ == "__main__":
    gap()
    masks()
