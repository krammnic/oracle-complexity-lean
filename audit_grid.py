"""Enumerate the conditional one-level law, independent of the Lean implementation.

The two-coordinate model has 256 atoms per coordinate. Queries are integer
in units of r/(1024m). The sum tests below use integer arithmetic throughout.
Run under Python 3.10+ without optimization. This is a finite regression test.
"""
from collections import defaultdict
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O so that all checks execute.")

M = 2
N = 128*M
BASE = 192*M
atoms = tuple(product((-1, 1), range(64*M)))


def run(sets, q, width):
    assert all(4*len(a) > 3*N for a in sets)
    size = len(sets[0])*len(sets[1])
    score = [{a: BASE + a[0]*h + a[1] for a in support}
             for h, support in zip(q, sets)]
    cuts = {}
    groups = defaultdict(list)
    direct = removed = ties = passed = forced = credit = 0
    for world in product(*sets):
        xs = tuple(s[a] for s, a in zip(score, world))
        peak = max(xs)
        if peak not in cuts:
            cuts[peak] = tuple(frozenset(a for a in s if f[a] < peak-width)
                               for s, f in zip(sets, score))
        group = tuple(i for i, x in enumerate(xs) if x >= peak-width)
        ties += xs[0] == xs[1]
        passed += peak < BASE
        direct += len(group)
        msg = []
        for i in range(M):
            old = len(sets[i])
            new = len(cuts[peak][i])
            # Units of credit are 1/N.
            if i in group:
                msg.append(('direct', world[i]))
                credit += N - 4*(N-old)
            else:
                removed += old-new
                if 4*new <= 3*N:
                    msg.append(('forced', world[i]))
                    forced += 1
                    credit += N - 4*(N-old)
                else:
                    msg.append(('hidden', None))
                    credit += 4*(old-new)
        if peak < BASE:
            assert all(t != 'hidden' for t, _ in msg)
        groups[(peak, tuple(msg))].append(world)
    for (peak, msg), bucket in groups.items():
        posterior = [cuts[peak][i] if t == 'hidden' else (a,)
                     for i, (t, a) in enumerate(msg)]
        # Every compatible input must give precisely this record and vice versa.
        assert set(bucket) == set(product(*posterior))
    assert direct <= 2*size
    assert removed <= 2*size*N
    assert 0 <= credit <= direct*N + 4*removed
    assert credit <= 10*size*N
    if all(len(a) == N for a in sets):
        assert passed * 2**M <= size
    return size, len(groups), ties, forced, passed


if __name__ == "__main__":
    total = [0]*5
    for width in (0, 16):
        for sets in ((atoms, atoms), (atoms[37:], atoms[:-63])):
            for q in ((0, 0), (101, -26), (-600, 600)):
                row = run(sets, q, width)
                print(width, tuple(map(len, sets)), q, row)
                total = [a+b for a, b in zip(row, total)]
    print("worlds, transcript fibers, tied maxima, forced reveals, passes")
    print(*total)
