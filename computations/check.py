"""Finite sanity checks for the lattice and finite-action parts of the proof."""
from itertools import combinations, product
from math import gcd

import finite_action


def wedge(x, y):
    return {(i, j): x[i] * y[j] - x[j] * y[i]
            for i, j in combinations(range(len(x)), 2)
            if x[i] * y[j] != x[j] * y[i]}


def test_lattice(p, exps):
    # Basis order U_0,...,U_(r-1), Z_0,...,Z_(r-1).
    r = len(exps)
    basis = [[int(i == j) for j in range(2 * r)] for i in range(2 * r)]
    vertical = [[p**e * z - u for u, z in zip(basis[i], basis[r + i])]
                for i, e in enumerate(exps)]
    touched = set()
    invariants = []
    for i, j in combinations(range(r), 2):
        relation = wedge(vertical[i], vertical[j])
        for key, a in wedge(basis[i], basis[j]).items():
            assert relation.pop(key) == a
        assert len(relation) == 3 and touched.isdisjoint(relation)
        touched.update(relation)
        divisor = gcd(*relation.values())
        assert divisor == p**min(exps[i], exps[j])
        invariants.append(divisor)
    return invariants


def families():
    count = 0
    for p in (2, 3, 5):
        for r in range(2, 6):
            for exps in product(range(4), repeat=r):
                test_lattice(p, exps)
                count += 1
    assert test_lattice(2, [1, 2, 3]) == [2, 2, 4]
    print(f"Exterior-square lattice checks {count}, example divisors 2, 2, 4")


def grid():
    # Check isolating a coordinatewise maximal index on a small formal grid.
    count = 0
    for modulus in (2, 3, 4, 5, 8, 9):
        for terms in product(range(modulus), repeat=4):
            if not any(terms):
                continue
            values = {xy: c for xy, c in zip(product((1, 2), repeat=2), terms) if c}
            for j, k in values:
                if any(x >= j and y >= k and (x, y) != (j, k) for x, y in values):
                    continue
                observed = {(x - j + 1, y - k + 1): v for (x, y), v in values.items()
                            if x >= j and y >= k}
                assert observed == {(1, 1): values[j, k]}
                count += 1
    print(f"Formal two-by-two grid isolations {count}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    grid()
    families()
    for case in [(2, 3), (2, 4), (3, 2), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1)]:
        finite_action.check(*case)
