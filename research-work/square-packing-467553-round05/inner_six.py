"""Verify strict rational witnesses for all 28 six-of-eight interior label sets.

The 24 vertex lists come from the existing vendored Lean file. Every assigned
point is strictly inside a triangle of three vertices of its own label, and
every squared distance is strictly larger than one. Only exact arithmetic is
used. These witnesses concern centers and impose no orientations on squares.
"""

from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import sys


PREVIOUS = Path(__file__).resolve().parents[1] / "square-packing-467553-rounds02-04"
sys.path.insert(0, str(PREVIOUS))
from upstream_cell_audit import FRAME, symmetries, vertex_lists


INNER = tuple(range(16, 24))
# Key: two unoccupied labels. The integer points are in increasing order
# of the six occupied labels and are measured in thousandths.
REPRESENTATIVES = {
    (22, 23): [(1411, 1725), (1675, 3265), (2160, 2388),
               (2673, 1529), (2675, 3246), (3246, 2425)],
    (21, 23): [(1411, 1727), (1675, 3265), (2160, 2390),
               (2441, 1430), (2678, 3246), (3265, 1997)],
    (20, 22): [(1436, 1436), (1997, 3265), (1430, 2441),
               (2299, 1943), (3246, 2265), (3265, 3265)],
    (20, 21): [(1860, 1411), (1743, 3265), (1430, 2315),
               (2433, 2242), (2991, 1411), (2757, 3265)],
    (19, 20): [(1997, 1411), (1411, 3265), (1430, 2247),
               (2422, 2422), (3011, 1411), (2971, 3265)],
    (17, 22): [(1665, 1411), (1430, 2383), (2676, 1469),
               (1998, 3246), (3246, 2292), (3011, 3265)],
}


def inside_triangle(p, a, b, c):
    def left(u, v):
        return (v[0]-u[0])*(p[1]-u[1]) - (v[1]-u[1])*(p[0]-u[0])

    signs = [left(a,b), left(b,c), left(c,a)]
    return min(signs) > 0 or max(signs) < 0


def slightly_interior(p, vertices):
    # Move the original rational point one millionth of the way to the
    # arithmetic mean of the vertices. The checks below directly re-test it.
    return tuple((F(t, 1000)*999999 + sum(v[k] for v in vertices)/len(vertices)) / 1000000
                 for k, t in enumerate(p))


def prove():
    source = (PREVIOUS / "Frozen24Cells.lean").read_text(encoding="utf-8")
    polys = vertex_lists("def vertices :" + source.split("def vertices : Fin 24", 1)[1])
    perms = symmetries(polys)
    if len(polys) != 24 or len(perms) != 8:
        raise ValueError("Unexpected input polygons or symmetry group")
    checked = set()
    minimum = None
    for holes, raw in REPRESENTATIVES.items():
        labels = tuple(i for i in INNER if i not in holes)
        if len(raw) != len(labels):
            raise ValueError("Missing point in a representative")
        original = [(i, slightly_interior(p, polys[i])) for i, p in zip(labels, raw)]
        orbit = set()
        for (swap, fx, fy), perm in zip(product((False, True), repeat=3), perms):
            points = {}
            for i, (x, y) in original:
                if swap:
                    x, y = y, x
                q = (FRAME-x if fx else x, FRAME-y if fy else y)
                j = perm[i]
                if not any(inside_triangle(q, *t) for t in combinations(polys[j], 3)):
                    raise ValueError(f"Point outside the open polygon for label {j}")
                points[j] = q
            case = tuple(sorted(points))
            if len(case) != 6 or case in checked:
                raise ValueError("Invalid assignment or repeated symmetry class")
            orbit.add(case)
            d2 = min((x-u)**2 + (y-v)**2 for (x,y), (u,v) in combinations(points.values(), 2))
            if d2 <= 1:
                raise ValueError(f"Center separation failed in labels {case}")
            minimum = d2 if minimum is None else min(d2, minimum)
        checked.update(orbit)
        print(f"omitted labels {holes}: {len(orbit)} six-label sets")
    if checked != set(combinations(INNER, 6)):
        raise ValueError("Some central six-label sets lack witnesses")
    slack = minimum - 1
    parts_per_billion = int(slack * 10**9)
    print(f"Strict witnesses: {len(checked)} of 28; minimum squared separation "
          f">= 1 + {parts_per_billion} / 1000000000")


if __name__ == "__main__":
    prove()
