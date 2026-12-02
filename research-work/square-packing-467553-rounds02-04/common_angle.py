"""Exclude complete intervals of common orientations using a finite exact test.

Angles are represented by t = tan(theta/2). A reference direction is (a,b).
For actual direction (c,e), an inner square parallel to the reference axes
can be taken to have side 1/q, where q bounds |ac+be|+|ae-bc|. Over each
listed interval all deviations are less than 45 degrees, so the largest
cos(delta)+sin(|delta|) occurs at an endpoint. The minimum actual world-axis
projection c+e also occurs at an endpoint, by concavity in the angle.

In reference coordinates scaled by q, the centers of two disjoint squares
must have sup distance at least 1. Multiplying by m, adding a fixed grid
offset, and rounding down after adding a half gives integer points at sup
distance at least m. The axes of the container and grid give four bounds
on possible indices. Each comparison used to construct the grid is rational.
Coloring the finite compatibility graph inside a backtracking search bounds
its clique number. An independent set in the coloring can contribute at most
one vertex to a clique. An entire listed interval is excluded exactly when
the graph has no 17-clique. The angle parameters can even be chosen
independently within the same listed interval, because only the uniform
projection and inscribed-square bounds are used.
"""

from fractions import Fraction as F
from time import perf_counter


S = F(467553, 100000)
# Endpoints and reference tangent parameter in ten-thousandths, grid scale,
# and two grid offsets in eighths.
BANDS = [
    (873, 877, 875, 4, 0, 4),
    (1723, 1803, 1763, 4, 3, 4),
    (1894, 1994, 1944, 3, 4, 4),
    (2640, 2720, 2680, 4, 0, 1),
    (2910, 2920, 2915, 2, 4, 4),
    (3990, 4090, 4040, 3, 4, 4),
]


def rotation(t):
    return (1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)


def vertices(lo, hi, ref, m, tx, ty):
    a, b = rotation(ref)
    ends = [rotation(lo), rotation(hi)]
    world_width = min(c + e for c, e in ends)
    q = max(a * c + b * e + abs(a * e - b * c) for c, e in ends)
    half = (S - world_width) * q / 2
    along_walls = m * half + (a + b) / 2
    along_grid = m * half * (a + b) + F(1, 2)
    pts = []
    for x in range(-int(along_grid) - 2, int(along_grid) + 3):
        for y in range(-int(along_grid) - 2, int(along_grid) + 3):
            u, v = x - tx, y - ty
            if max(abs(u), abs(v)) <= along_grid and max(
                abs(a * u - b * v), abs(b * u + a * v)
            ) <= along_walls:
                pts.append((x, y))
    return pts


def search(pts, m, target=17):
    def compatible(p, q):
        return max(abs(p[0] - q[0]), abs(p[1] - q[1])) >= m

    pts = sorted(pts, key=lambda p: sum(not compatible(p, q) for q in pts))
    adj = [sum(1 << j for j, q in enumerate(pts) if compatible(p, q)) for p in pts]
    nodes = 0

    def expand(candidates, need):
        nonlocal nodes
        nodes += 1
        remaining = candidates
        order, bounds = [], []
        color = 0
        while remaining:
            available = remaining
            color += 1
            while available:
                bit = available & -available
                i = bit.bit_length() - 1
                remaining ^= bit
                available = (available ^ bit) & ~adj[i]
                order.append(i)
                bounds.append(color)
        for i, bound in zip(reversed(order), reversed(bounds)):
            if bound < need:
                break
            if need == 1 or expand(candidates & adj[i], need - 1):
                return True
            candidates ^= 1 << i
        return False

    found = expand((1 << len(pts)) - 1, target)
    return found, nodes


def main():
    start = perf_counter()
    for left, right, ref, m, tx, ty in BANDS:
        pts = vertices(F(left, 10000), F(right, 10000), F(ref, 10000), m, F(tx, 8), F(ty, 8))
        found, nodes = search(pts, m)
        print(f"t in [{left}/10000,{right}/10000], {len(pts)} vertices, "
              f"{nodes} nodes, 17-clique = {found}", flush=True)
        if found:
            raise ArithmeticError("This grid cannot exclude its interval")
    print(f"All intervals certified in {perf_counter()-start:.2f} seconds")


if __name__ == "__main__":
    main()
