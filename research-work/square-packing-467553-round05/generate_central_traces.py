"""Generate the finite interval witnesses for CentralCertificate.lean.

The output is a data table. Lean checks every proposed step on real points.
Only the table between the two markers is replaced.
"""
from itertools import combinations
from math import isqrt
from pathlib import Path


GAP = 1000


def trace(boxes, labels):
    moves = []
    while True:
        changed = False
        for i, j in combinations(range(7), 2):
            for a in (0, 2):
                transverse = 2 - a
                v = max(boxes[i][transverse + 1] - boxes[j][transverse],
                        boxes[j][transverse + 1] - boxes[i][transverse])
                residual = GAP**2 - v**2
                if residual <= 0:
                    continue
                forward = boxes[j][a + 1] - boxes[i][a]
                reverse = boxes[i][a + 1] - boxes[j][a]
                f = forward >= 0 and forward**2 >= residual
                r = reverse >= 0 and reverse**2 >= residual
                if not f and not r:
                    return moves, ("dead", labels[i], labels[j])
                if f and r:
                    continue
                l, h = (i, j) if f else (j, i)
                step = isqrt(residual)
                upper = min(boxes[l][a + 1], boxes[h][a + 1] - step)
                lower = max(boxes[h][a], boxes[l][a] + step)
                assert upper >= boxes[l][a] and lower <= boxes[h][a + 1]
                if upper != boxes[l][a + 1] or lower != boxes[h][a]:
                    moves.append((labels[l], labels[h], a // 2, step, upper, lower))
                    boxes[l][a + 1], boxes[h][a] = upper, lower
                    changed = True
        if not changed:
            break
    _, i, a = max(((box[a + 1] - box[a], i, a)
                    for i, box in enumerate(boxes) for a in (0, 2)), key=lambda v: v[0])
    mid = (boxes[i][a] + boxes[i][a + 1]) // 2
    children = []
    for edge in (a + 1, a):
        child = [box[:] for box in boxes]
        child[i][edge] = mid
        children.append(trace(child, labels))
    return moves, ("fork", labels[i], a // 2, mid, *children)


def print_tree(tree):
    moves, ending = tree
    if ending[0] == "dead":
        res = f".dead {ending[1]} {ending[2]}"
    else:
        _, i, a, mid, left, right = ending
        axis = "true" if a else "false"
        res = f".fork {i} {axis} {mid} ({print_tree(left)}) ({print_tree(right)})"
    for l, h, a, step, upper, lower in reversed(moves):
        axis = "true" if a else "false"
        res = f".move {l} {h} {axis} {step} {upper} {lower} ({res})"
    return res


def main():
    lines = ["private def witness (a b : Fin 9) : Cert :=", "  match a.val, b.val with"]
    for a, b in combinations(range(9), 2):
        labels = [i for i in range(9) if i not in (a, b)]
        boxes = [[618*(i % 3), 618*(i % 3 + 1), 618*(i // 3), 618*(i // 3 + 1)]
                 for i in labels]
        tree = print_tree(trace(boxes, labels))
        # Keep generated lines short while keeping them dependency-free.
        tree = tree.replace(" (.move", " (\n    .move").replace(" (.fork", " (\n    .fork")
        lines.append(f"  | {a}, {b} => {tree}")
    lines.append("  | _, _ => .dead 0 0")
    target = Path(__file__).with_name("CentralCertificate.lean")
    old = target.read_text(encoding="utf-8")
    before, middle = old.split("-- BEGIN GENERATED CERTIFICATES\n")
    _, after = middle.split("-- END GENERATED CERTIFICATES\n")
    target.write_text(before + "-- BEGIN GENERATED CERTIFICATES\n" +
                      "\n".join(lines) + "\n-- END GENERATED CERTIFICATES\n" + after,
                      encoding="utf-8")


if __name__ == "__main__":
    main()
