"""Check whether two rotating unit squares can replace a single corner-array unit.

The container side is S = 467553/100000. Each corner carries a 2 by 2 block
of axis-parallel unit squares. Remove any one of the sixteen squares and keep
the other fifteen fixed. This program calculates an upper bound on the
diameter of the set of all possible centers of one additional unit square.
Two disjoint unit-square interiors require center distance at least one,
since each contains its open incircle of radius one half.

To cover the continuous variables, round each true center coordinate to the
nearest multiple of 1/200. The Euclidean rounding error is at most sqrt(2)/400.
All center coordinates lie in [1/2, S-1/2], so their rounded indices lie
between 100 and 835 inclusive. Choose a direction theta in [-pi/4, pi/4]
using the quarter-turn symmetry of a square. Set t = tan(theta/2) and round
64*t to the nearest integer m. Since |t| <= sqrt(2)-1, |m| <= 27. The angle
2*atan(m/64) differs from theta by at most 1/64 radian, since atan is
1-Lipschitz. A square of side lambda = 122/125 at the rounded center and
direction lies strictly inside the original square. In either original local
coordinate its full width plus twice the possible center shift is at most

    lambda * (1 + 1/64) + sqrt(2)/200
    < (122/125) * (65/64) + 3/400 < 1.

The program retains each rounded center admitting such a smaller square for
at least one of the 55 directions. These conditions are necessary for the
original square. Distances and projections below use integer arithmetic,
including the four separating axes and all boundary comparisons. Each finite
set's diameter equals its convex hull's diameter. For any two convex
combinations the triangle inequality bounds their distance by the maximum
distance between vertices. Reflections and swapping the axes reduce the
sixteen possible vacancies to the three enumerated positions.

Run with Python 3, using only its standard library. The conclusion concerns
the specified fifteen fixed obstacles. Allowing them to move is a separate
problem.
"""

from collections.abc import Iterator
from math import isqrt
from time import perf_counter


UNIT = 100_000
SIDE = 467_553
SMALL_SIDE = 97_600
GRID_STEP = 500
FIRST_INDEX = 100
LAST_INDEX = 835

Point = tuple[int, int]
Direction = tuple[int, int, int, int, int, int]


def obstacles(vacant_row: int, vacant_column: int) -> list[Point]:
    """Return the fifteen fixed centers in units of 1/100000."""
    left_edges = (0, UNIT, SIDE - 2 * UNIT, SIDE - UNIT)
    return [
        (left + UNIT // 2, bottom + UNIT // 2)
        for row, bottom in enumerate(left_edges)
        for column, left in enumerate(left_edges)
        if (row, column) != (vacant_row, vacant_column)
    ]


def directions() -> list[Direction]:
    result = []
    for m in range(-27, 28):
        # The exact cosine and sine are a/d and b/d.
        a, b, d = 64**2 - m**2, 128 * m, 64**2 + m**2
        h = abs(a) + abs(b)
        projection = SMALL_SIDE * h
        world_threshold = projection + UNIT * d
        local_threshold = SMALL_SIDE * d + UNIT * h
        result.append((a, b, d, projection, world_threshold, local_threshold))
    return result


def candidate_rows(x: int, fixtures: list[Point]) -> Iterator[int]:
    """Skip centers whose small open incircle penetrates a fixed unit square."""
    forbidden = []
    for u, v in fixtures:
        gap = max(0, abs(x - u) - UNIT // 2)
        remaining = (SMALL_SIDE // 2) ** 2 - gap**2
        if remaining <= 0:
            continue
        # Squared distance must be strictly less than the squared radius.
        vertical_limit = UNIT // 2 + isqrt(remaining - 1)
        lo = max(FIRST_INDEX, -((vertical_limit - v) // GRID_STEP))
        hi = min(LAST_INDEX, (v + vertical_limit) // GRID_STEP)
        if lo <= hi:
            forbidden.append((lo, hi))

    next_row = FIRST_INDEX
    for lo, hi in sorted(forbidden):
        yield from range(next_row, lo)
        next_row = max(next_row, hi + 1)
    yield from range(next_row, LAST_INDEX + 1)


def has_pose(x: int, y: int, fixtures: list[Point], poses: list[Direction]) -> bool:
    wall_distance = min(x, SIDE - x, y, SIDE - y)
    nearby = []
    for u, v in fixtures:
        dx, dy = x - u, y - v
        max_gap = max(abs(dx), abs(dy))
        # Half the sum of any two world-axis projection lengths is at most
        # (UNIT + SMALL_SIDE * sqrt(2))/2, strictly less than 5*UNIT/4.
        if max_gap < 5 * UNIT // 4:
            nearby.append((dx, dy, max_gap))

    for a, b, d, projection, world_threshold, local_threshold in poses:
        if 2 * d * wall_distance < projection:
            continue
        for dx, dy, max_gap in nearby:
            if 2 * d * max_gap >= world_threshold:
                continue
            local_gap = max(abs(a * dx + b * dy), abs(-b * dx + a * dy))
            if 2 * local_gap < local_threshold:
                break
        else:
            return True
    return False


def possible_centers(fixtures: list[Point], poses: list[Direction]) -> list[Point]:
    points = []
    for i in range(FIRST_INDEX, LAST_INDEX + 1):
        x = GRID_STEP * i
        for j in candidate_rows(x, fixtures):
            if has_pose(x, GRID_STEP * j, fixtures, poses):
                points.append((i, j))
    return points


def turn(a: Point, b: Point, c: Point) -> int:
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def convex_hull(sorted_points: list[Point]) -> list[Point]:
    """Andrew's monotone chain, with collinear interior points omitted."""
    if len(sorted_points) <= 1:
        return sorted_points.copy()

    def half(points: Iterator[Point]) -> list[Point]:
        vertices = []
        for point in points:
            while len(vertices) >= 2 and turn(vertices[-2], vertices[-1], point) <= 0:
                vertices.pop()
            vertices.append(point)
        return vertices[:-1]

    return half(iter(sorted_points)) + half(reversed(sorted_points))


def squared_diameter(vertices: list[Point]) -> int:
    return max(
        ((x - u) ** 2 + (y - v) ** 2 for x, y in vertices for u, v in vertices),
        default=0,
    )


def main() -> None:
    start = perf_counter()
    poses = directions()
    worst = 0
    for row, column in [(0, 0), (0, 1), (1, 1)]:
        points = possible_centers(obstacles(row, column), poses)
        vertices = convex_hull(points)
        # Independently check that every enumerated center lies on or inside
        # every oriented hull edge. This also checks the ordering of the hull.
        for a, b in zip(vertices, vertices[1:] + vertices[:1]):
            if any(turn(a, b, p) < 0 for p in points):
                raise ArithmeticError("Hull failed its containment check")
        diameter = squared_diameter(vertices)
        print(f"vacancy ({row},{column}), {len(points)} centers, hull {vertices}")
        print(f"maximum squared distance in grid-index units = {diameter}")
        worst = max(worst, diameter)

    if worst > 2 * 139**2:
        raise ArithmeticError("The diameter required for the exclusion was exceeded")
    print("True center distance <= (139*sqrt(2) + sqrt(2))/200 = 7*sqrt(2)/10.")
    print("Its square is at most 49/50, excluding a pair of disjoint unit interiors.")
    print(f"Elapsed {perf_counter() - start:.2f} seconds")


if __name__ == "__main__":
    main()
