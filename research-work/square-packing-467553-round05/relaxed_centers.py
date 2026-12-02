"""Exact witnesses for the center-distance relaxation of the frozen packing problem.

All centers are integer multiples of 1/1000. The 24 polygons are read from
the already-vendored Lean module. Polygon containment uses integer half-planes.
The matching only has to produce witnesses, so none of these counts is an upper
bound on relaxed feasibility.
"""

from functools import cache
from hashlib import sha256
from itertools import combinations, product
from math import lcm
from pathlib import Path
import sys


PREVIOUS = Path(__file__).resolve().parents[1] / "square-packing-467553-rounds02-04"
sys.path.insert(0, str(PREVIOUS))
from upstream_cell_audit import symmetries, vertex_lists

SOURCE_HASH = "c92f9bcfb2844f851f67490b3c53e22c653cb42ba14658d5b94b74eb44eab75a"
FRAME = 4676
LOW, HIGH = 501, 4175  # symmetric in the template and within the frozen walls


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def cross(o, a, b):
    return (a[0]-o[0])*(b[1]-o[1]) - (a[1]-o[1])*(b[0]-o[0])


def convex_hull(vertices):
    def boundary(points):
        stack = []
        for p in points:
            while len(stack) >= 2 and cross(stack[-2], stack[-1], p) <= 0:
                stack.pop()
            stack.append(p)
        return stack[:-1]
    points = sorted(set(vertices))
    return boundary(points) + boundary(reversed(points))


def integer_edges(vertices):
    hull = convex_hull([(1000*x, 1000*y) for x, y in vertices])
    out = []
    for (x, y), (u, v) in zip(hull, hull[1:]+hull[:1]):
        coeff = (y-v, u-x, x*v-u*y)
        den = lcm(*(t.denominator for t in coeff))
        out.append(tuple(int(t*den) for t in coeff))
    return out


def matching(options):
    # owner[label] gives the unique point assigned to that label.
    owner = {}
    def augment(i, seen):
        for label in options[i]:
            if label in seen:
                continue
            seen.add(label)
            if label not in owner or augment(owner[label], seen):
                owner[label] = i
                return True
        return False
    for i in range(len(options)):
        augment(i, set())
    return owner


def offsets(last):
    if last < LOW:
        return []
    return sorted({LOW, last, (LOW+last)//2, *range(LOW, last+1, 20)})


def grid_family():
    for step, dy in product((1000, 1010, 1020, 1040), (868, 875, 885, 895, 905, 915)):
        for shift in (460, 480, 500, 520, 540):
            if min(shift, step-shift)**2 + dy**2 < 1000**2:
                continue
            for x0, y0 in product(offsets(HIGH-3*step-shift), offsets(HIGH-4*dy)):
                yield [(x0+j*step+(r%2)*shift, y0+r*dy)
                       for r in range(5) for j in range(4)]


def removed_subsets(mask):
    labels = [i for i in range(24) if mask & (1 << i)]
    for dropped in combinations(labels, len(labels)-17):
        yield mask ^ sum(1 << i for i in dropped)


def main():
    source = (PREVIOUS / "Frozen24Cells.lean").read_bytes()
    check(sha256(source).hexdigest() == SOURCE_HASH, "unexpected vertex source")
    block = source.decode("utf-8").split("/- Sq17Lean.ExactCellCoverData -/", 1)[1]
    polygons = vertex_lists(block)
    check(len(polygons) == 24, "incorrect polygon count")
    edges = [integer_edges(p) for p in polygons]
    permutations = symmetries(polygons)
    check(LOW+HIGH == FRAME and LOW >= 500 and 100*HIGH <= 467553-50000,
          "symmetric window must satisfy the actual frozen wall constraints")

    @cache
    def owners(p):
        x, y = p
        return tuple(i for i, lines in enumerate(edges)
                     if all(a*x+b*y+c >= 0 for a, b, c in lines))

    witnesses = {}
    tested = 0
    for points in grid_family():
        tested += 1
        candidates = [owners(p) for p in points]
        assigned = matching(candidates)
        if len(assigned) < 17:
            continue
        mask = sum(1 << i for i in assigned)
        if mask in witnesses:
            continue
        centers = {i: points[j] for i, j in assigned.items()}
        check(len(set(centers.values())) == len(assigned), "point reused")
        for i, (x, y) in centers.items():
            check(LOW <= x <= HIGH and LOW <= y <= HIGH and i in owners((x, y)),
                  "invalid center or polygon assignment")
        for (x, y), (u, v) in combinations(centers.values(), 2):
            check((x-u)**2+(y-v)**2 >= 1000**2, "invalid distance")
        witnesses[mask] = centers

    # Every symmetry fixes the restricted center box and permutes the true
    # polygons (symmetries verifies this on their rational vertex sets).
    # Recheck every transformed coordinate, assignment and wall bound as well.
    covered = set()
    for centers in witnesses.values():
        for (swap, fx, fy), perm in zip(product((False, True), repeat=3), permutations):
            mask = 0
            for idx, (x, y) in centers.items():
                if swap:
                    x, y = y, x
                x, y = (FRAME-x if fx else x), (FRAME-y if fy else y)
                check(LOW <= x <= HIGH and LOW <= y <= HIGH and perm[idx] in owners((x,y)),
                      "transformed point outside its claimed region")
                mask |= 1 << perm[idx]
            covered.update(removed_subsets(mask))
    seen = set()
    orbits = 0
    for mask in sorted(covered):
        if mask in seen:
            continue
        labels = [i for i in range(24) if mask & (1 << i)]
        check(len(labels) == 17 and sum(i >= 16 for i in labels) <= 6, "central capacity")
        orbit = {sum(1 << p[i] for i in labels) for p in permutations}
        check(orbit <= covered, "missing a transformed witness")
        seen.update(orbit)
        orbits += 1
    largest = max(witnesses.values(), key=len)
    print(f"rational grids checked = {tested}")
    print(f"distinct matched templates before symmetries = {len(witnesses)}")
    print(f"largest witnessed set of distinct labels = {len(largest)}")
    print("one assignment (label: center in thousandths) =", sorted(largest.items()))
    print(f"witnessed 17-label sets = {len(covered)}")
    print(f"witnessed D4 orbits = {orbits}")
    print("witnessed 17-label sets by number of interior labels =",
          {k:sum((m >> 16).bit_count() == k for m in covered) for k in range(7)})

    # A real packing just above the frozen side tests the use of the 4.676
    # frame. The larger frame must retain this assignment even with true
    # rotations, wall constraints and nonoverlap.
    from near_endpoint import poses, verify
    near = poses()
    verify(near)
    options = [owners((1000*x,1000*y)) for x,y,_,_ in near]
    check(all(len(o) == 1 for o in options), "non-unique near-endpoint cell assignment")
    actual = [o[0] for o in options]
    check(len(set(actual)) == 17, "near-endpoint label repeated")
    print("real packing just above the frozen side, actual labels in square order =",actual)


if __name__ == "__main__":
    main()
