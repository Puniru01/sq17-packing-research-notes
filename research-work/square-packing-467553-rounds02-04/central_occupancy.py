"""Exclude seven unit-separated centers from a closed square of side 1.854.

Coordinates below are measured in thousandths. All variables inside the
rectangles are real. Integer endpoints always enclose the entire real range.
The default check is offline. Pass --cells to check the eight polygons and
count symmetry orbits from Fitzharding's pinned 24-cell data. --source-dir
can point to a local copy of that repository for the same check offline.
"""

import argparse
from fractions import Fraction
from itertools import combinations
from math import comb, isqrt
from pathlib import Path


SIDE = 1854
GAP = 1000
THIRD = SIDE // 3
assert SIDE == 3 * THIRD and 2 * THIRD**2 < GAP**2


def contract(boxes):
    """Narrow closed rectangles. Return False only after a forced contradiction."""
    changed = True
    while changed:
        changed = False
        for first, second in combinations(boxes, 2):
            for axis in (0, 2):
                other = 2 - axis
                # No difference on the other axis is larger than this bound.
                transverse = max(first[other + 1] - second[other],
                                 second[other + 1] - first[other])
                residual = GAP**2 - transverse**2
                if residual <= 0:
                    continue
                forward = second[axis + 1] - first[axis]
                reverse = first[axis + 1] - second[axis]
                can_go_forward = forward >= 0 and forward**2 >= residual
                can_go_back = reverse >= 0 and reverse**2 >= residual
                if not (can_go_forward or can_go_back):
                    return False
                if can_go_forward and can_go_back:
                    continue
                left, right = (first, second) if can_go_forward else (second, first)
                # The real directed gap is >= sqrt(residual). Rounding it down
                # weakens the requirement and retains boundary contact.
                step = isqrt(residual)
                new_min = max(right[axis], left[axis] + step)
                new_max = min(left[axis + 1], right[axis + 1] - step)
                if new_min > right[axis + 1] or new_max < left[axis]:
                    return False
                if new_min > right[axis] or new_max < left[axis + 1]:
                    right[axis], left[axis + 1] = new_min, new_max
                    changed = True
    return True


def exclude(boxes, depth, stats):
    stats["nodes"] += 1
    stats["depth"] = max(stats["depth"], depth)
    if not contract(boxes):
        stats["excluded_leaves"] += 1
        return
    # Fix the tie order so that the short branch count is reproducible.
    width, index, axis = max(
        ((b[a + 1] - b[a], i, a) for i, b in enumerate(boxes) for a in (0, 2)),
        key=lambda candidate: candidate[0],
    )
    if width <= 1:
        raise ArithmeticError(f"Undecided real box at depth {depth}: {boxes}")
    midpoint = (boxes[index][axis] + boxes[index][axis + 1]) // 2
    # Two closed halves cover all real points, including the split point.
    for bound in (axis, axis + 1):
        child = [box.copy() for box in boxes]
        child[index][bound] = midpoint
        exclude(child, depth + 1, stats)


def central_square():
    stats = {"layouts": 0, "nodes": 0, "excluded_leaves": 0, "depth": 0}
    for holes in combinations(range(9), 2):
        boxes = []
        for cell in range(9):
            if cell in holes:
                continue
            x, y = cell % 3 * THIRD, cell // 3 * THIRD
            boxes.append([x, x + THIRD, y, y + THIRD])
        # Every cell has diameter less than GAP. Seven separated points must
        # occupy seven distinct cells, even when centers sit on grid lines.
        stats["layouts"] += 1
        exclude(boxes, 0, stats)
    return stats


def subset_counts(permutation, pool):
    """Coefficient list of the fixed-subset generating polynomial."""
    if {permutation[i] for i in pool} != set(pool):
        raise ArithmeticError("The symmetry did not preserve the interior/exterior labels")
    counts = [1] + [0] * len(pool)
    seen = set()
    for i in pool:
        if i in seen:
            continue
        j, size = i, 0
        while j not in seen:
            seen.add(j)
            size += 1
            j = permutation[j]
        for n in range(len(pool), size - 1, -1):
            counts[n] += counts[n - size]
    return counts


def check_cells(directory):
    from upstream_cell_audit import Sources, symmetries, vertex_lists

    source = Sources(directory)
    cells = vertex_lists(source.read("Sq17Lean.ExactCellCoverData"))
    if len(cells) != 24:
        raise ArithmeticError("Unexpected number of polygons")
    lo, hi = Fraction(1411, 1000), Fraction(3265, 1000)
    if hi - lo != Fraction(SIDE, GAP):
        raise ArithmeticError("Scale mismatch")
    # Every convex hull stays within its vertices' coordinate ranges.
    if not all(lo <= z <= hi for cell in cells[16:] for point in cell for z in point):
        raise ArithmeticError("An interior vertex is outside the central square")
    fixed_bad, fixed_all = [], []
    for symmetry in symmetries(cells):
        inside = subset_counts(symmetry, range(16, 24))
        outside = subset_counts(symmetry, range(16))
        bad = sum(inside[k] * outside[17 - k] for k in (7, 8))
        total = sum(inside[k] * outside[17 - k] for k in range(1, 9))
        fixed_bad.append(bad)
        fixed_all.append(total)
    if sum(fixed_bad) % 8 or sum(fixed_all) % 8:
        raise ArithmeticError("Orbit count was not integral")
    excluded, all_orbits = sum(fixed_bad) // 8, sum(fixed_all) // 8
    print(f"D4 fixed excluded subsets: {fixed_bad}")
    print(f"D4 orbits: {excluded} excluded, {all_orbits - excluded} surviving, {all_orbits} total")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cells", action="store_true")
    parser.add_argument("--source-dir", type=Path)
    args = parser.parse_args()
    stats = central_square()
    total = comb(24, 17)
    bad = comb(8, 7) * comb(16, 10) + comb(8, 8) * comb(16, 9)
    print(f"Seven separated real centers are impossible: {stats}")
    print(f"Sets of 17 occupied cell labels: {bad} excluded, {total - bad} surviving, {total} total")
    if args.cells or args.source_dir:
        check_cells(args.source_dir)


if __name__ == "__main__":
    main()
