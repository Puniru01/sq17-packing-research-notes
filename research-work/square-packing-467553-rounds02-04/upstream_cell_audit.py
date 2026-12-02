"""Replay the rational checks underlying the 24-cell reduction for 17 squares.

With Python 3.10 or later, run python upstream_cell_audit.py. By default it
reads four small Lean source files at the fixed upstream revision below.
For an offline replay use --source-dir PATH, where PATH contains Sq17Lean/.
--closure inspects the project's transitive source imports, and --registry
checks the platform's current public module index. No files are written.
The computations use Python's Fraction. They do not compile a Lean theorem.
"""

import argparse
import hashlib
import json
import re
import urllib.request
from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path


COMMIT = "0a7167efa8dcae7fa73855890630fb7e2de550ed"
BASE = f"https://raw.githubusercontent.com/ofitzharding/sq17-lean/{COMMIT}/"
REGISTRY = "https://www.goldbach.tech/verified-imports.json"
FRAME = F(1169, 250)
NUMBER = r"-?\d+(?:/\d+)?"
PAIR = re.compile(rf"\(({NUMBER}),\s*({NUMBER})\)")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def fetch(url, cap):
    request = urllib.request.Request(url, headers={"User-Agent": "square-packing-cell-audit/1"})
    with urllib.request.urlopen(request, timeout=30) as response:
        data = response.read(cap + 1)
    require(len(data) <= cap, f"size limit exceeded for {url}")
    return data


class Sources:
    def __init__(self, directory):
        self.directory = directory
        self.files = {}
        self.digests = {}
        self.byte_sizes = {}

    def read(self, name):
        if name in self.files:
            return self.files[name]
        require(re.fullmatch(r"Sq17Lean(?:\.[A-Za-z0-9_]+)+", name), "unexpected module name")
        path = name.replace(".", "/") + ".lean"
        raw = (self.directory / path).read_bytes() if self.directory else fetch(BASE + path, 150_000)
        require(len(raw) <= 150_000 and sum(self.byte_sizes.values()) + len(raw) <= 1_500_000,
                "source size limit exceeded")
        self.files[name] = raw.decode("utf-8")
        self.byte_sizes[name] = len(raw)
        self.digests[name] = hashlib.sha256(raw).hexdigest()
        return self.files[name]


def points(text):
    return [(F(x), F(y)) for x, y in PAIR.findall(text)]


def vertex_lists(source):
    block = source.split("def vertices :", 1)[1].split("]]", 1)[0]
    return [points(line) for line in block.splitlines() if line.lstrip().startswith("[(")]


def vector(source, name):
    match = re.search(rf"^def {name} [^\n]*:= !\[([^\]\n]*)\]", source, re.M)
    require(match, f"missing {name}")
    return [F(s.strip()) for s in match[1].split(",")]


def validate_slabs(source, cells):
    breakpoints = source.split("def xBreaks", 1)[1].split("private def tri", 1)[0]
    xs = [F(s.strip()) for s in re.search(r"\(\[([^\]]+)\]", breakpoints)[1].split(",")]
    block = source.split("def slabs :", 1)[1].split("set_option", 1)[0]
    slabs = re.split(r"-- slab \d+\s*", block)[1:]
    require(len(xs) == 23 and len(slabs) == 22, "unexpected number of slabs")
    require((xs[0], xs[-1]) == (F(1, 2), FRAME - F(1, 2)), "wrong covered interval")
    band_count = witness_count = 0
    tri = re.compile(rf"tri (\d+) (\d+) (\d+) (\d+) \(({NUMBER})\) \(({NUMBER})\) \(({NUMBER})\)")
    for index, slab in enumerate(slabs):
        header = re.match(rf"⟨({NUMBER}),\s*({NUMBER}),\s*\[([^\]]+)\]", slab)
        require(header, f"malformed slab {index}")
        left, right = F(header[1]), F(header[2])
        levels = points(header[3])
        require((left, right) == tuple(xs[index:index + 2]) and left < right, "slabs do not join")
        require(levels[0] == (xs[0], xs[0]) and levels[-1] == (xs[-1], xs[-1]),
                "vertical interval not covered")
        bands = re.findall(r"⟨(\d+),\s*(tri [^⟩]+)⟩", slab)
        require(len(bands) == len(levels) - 1 > 0, "vertex levels and band count disagree")
        for j, (owner, body) in enumerate(bands):
            triangles = tri.findall(body)
            require(len(triangles) == 4, "expected four trapezoid corners")
            band_count += 1
            for k, (table, a, b, c, alpha, beta, gamma) in enumerate(triangles):
                require(table == owner, "wrong owner")
                vertices = [cells[int(owner)][int(i)] for i in (a, b, c)]
                weights = [F(w) for w in (alpha, beta, gamma)]
                require(min(weights) >= 0 and sum(weights) == 1, "invalid barycentric weights")
                actual = tuple(sum(w * p[d] for w, p in zip(weights, vertices)) for d in (0, 1))
                expected = ((left, right)[k % 2], levels[j + k // 2][k % 2])
                require(actual == expected, "wrong barycentric point")
                witness_count += 1
    require((band_count, witness_count) == (114, 456), "unexpected certificate dimensions")
    return {"slabs": len(slabs), "trapezoids": band_count, "barycentric_corners": witness_count}


def squared_distance(p, q):
    return sum((a - b) ** 2 for a, b in zip(p, q))


def check_interior(source, cells):
    interior = vertex_lists(source)
    require(len(interior) == 8 and interior == cells[16:], "interior cell indices disagree")
    maxima = [max(squared_distance(p, q) for p in cell for q in cell) for cell in interior]
    require(max(maxima) == F(29377, 31250) < 1, "diameter claim failed")
    return {"ordered_vertex_pairs": sum(len(c) ** 2 for c in interior),
            "max_squared_diameter": str(max(maxima))}


def symmetries(cells):
    table = {frozenset(cell): i for i, cell in enumerate(cells)}
    require(len(table) == 24, "non-distinct cells")
    result = []
    for swap, flip_x, flip_y in product((False, True), repeat=3):
        permutation = []
        for cell in cells:
            transformed = set()
            for x, y in cell:
                if swap:
                    x, y = y, x
                transformed.add((FRAME - x if flip_x else x, FRAME - y if flip_y else y))
            permutation.append(table[frozenset(transformed)])
        require(sorted(permutation) == list(range(24)), "symmetry not bijective")
        result.append(permutation)
    return result


def occupied_orbits(permutations):
    fixed = []
    for permutation in permutations:
        visited = set()
        counts = [1] + [0] * 24
        for start in range(24):
            if start in visited:
                continue
            length = 0
            pos = start
            while pos not in visited:
                visited.add(pos)
                length += 1
                pos = permutation[pos]
            require(pos == start, "invalid cycle")
            for k in range(24, length - 1, -1):
                counts[k] += counts[k - length]
        fixed.append(counts[17])
    require(sum(fixed) % 8 == 0, "invalid orbit count")
    return {"fixed_seventeen_subsets": fixed, "symmetry_orbits": sum(fixed) // 8}


def wall_polynomial(w, d, b):
    return (1 - (d + F(1, 2)) * b + b * b / 2) ** 2 - (w - b / 2) ** 2 * (1 - b * b)


def check_walls(data, proof, cells, permutations):
    names = ("corner", "outer", "middle")
    widths = vector(data, "wallWidth")
    depths = vector(data, "wallDepth")
    starts = vector(data, "wallStart")
    representatives = [int(x) for x in vector(data, "wallCanonical")]
    require(representatives == [0, 4, 8], "wall representatives changed")
    images = {p[i] for p in permutations for i in representatives}
    require(images == set(range(16)), "some wall cells unaccounted for")
    specs = {}
    circle_slacks = {}
    for n, i, w, d, x, pieces in zip(names, representatives, widths, depths, starts, (2, 4, 4)):
        require(all(x <= u <= x + w and F(1, 2) <= v <= F(1, 2) + d for u, v in cells[i]),
                "canonical cell outside its wall rectangle")
        require(F(1, 2) <= w < 1 and F(1, 2) <= d < 1, "invalid wall dimensions")
        slack = F(1, 4) - (w - F(1, 2)) ** 2 - (d - F(1, 2)) ** 2
        require(slack > 0, "nonpositive circle slack")
        circle_slacks[n] = str(slack)
        specs[n] = (w, d, pieces)
    seen = set()
    coefficients = []
    blocks = re.split(r"(?=private theorem (?:corner|outer|middle)_\d)", proof)[1:]
    for block in blocks:
        name, idx = re.match(r"private theorem (corner|outer|middle)_(\d+)", block).groups()
        j = int(idx)
        require((name, j) not in seen, "repeated polynomial piece")
        seen.add((name, j))
        w, d, pieces = specs[name]
        payload = block.split("have h := bernstein_pos", 1)[1].split("ht0 ht1", 1)[0]
        coeff = [F(int(a), int(b)) for a, b in re.findall(r"\(\s*(\d+)\s*/\s*(\d+)\s*\)", payload)]
        require(len(coeff) == 5 and min(coeff) > 0, "nonpositive Bernstein coefficient")
        coefficients.extend(coeff)
        # Both sides are polynomial in x of degree at most 4, so equality
        # at the five distinct rational points proves the polynomial identity.
        for x in (F(i, 4) for i in range(5)):
            b = (j + x) / pieces
            value = sum(c * m * x ** k * (1 - x) ** (4 - k)
                        for k, (c, m) in enumerate(zip(coeff, (1, 4, 6, 4, 1))))
            require(value == wall_polynomial(w, d, b), "invalid quartic identity")
    require(seen == {(n, j) for n, (_, _, k) in specs.items() for j in range(k)},
            "quartic interval coverage incomplete")
    return {"wall_cells": len(images), "quartic_pieces": len(seen),
            "positive_coefficients": len(coefficients), "smallest_coefficient": str(min(coefficients)),
            "circle_slacks": circle_slacks}


def seven_disk_check():
    # Reflect at the central horizontal/vertical axes to reduce to [0,40]².
    # For 20 ≤ x ≤ 40 reflect x about 20, using the middle-row site at 40
    # in place of the site at 0. The bisector splits the remaining rectangle.
    p, q = (F(20), F(9)), (F(0), F(40))
    a, b = (F(0), F(1119, 62)), (F(20), F(1919, 62))
    require(0 < a[1] < b[1] < 40, "bisector intercepts outside rectangle")
    require(all(squared_distance(z, p) == squared_distance(z, q) for z in (a, b)),
            "invalid bisector")
    r = F(1361, 62)
    for center, corners in ((p, ((0, 0), (20, 0), a, b)), (q, ((0, 40), (20, 40), a, b))):
        require(all(squared_distance(z, center) <= r * r for z in corners), "cover too small")
    radius = r * F(91, 50) / 80
    require(radius < F(1, 2), "scaled radius is too large")
    return {"covered_square_side": "91/50", "scaled_radius": str(radius),
            "distance_to_wall_cutoff": str((F(467553, 100000) - F(91, 50)) / 2)}


def source_closure(sources):
    root = "Sq17Lean.PackingCellReduction"
    pending = [root]
    visited = set()
    flags = Counter()
    kernel = 0
    while pending:
        name = pending.pop()
        if name in visited:
            continue
        visited.add(name)
        require(len(visited) <= 65, "source closure unexpectedly large")
        plain = re.sub(r"/-.*?-/|--[^\n]*", "", sources.read(name), flags=re.S)
        pending.extend(re.findall(r"^import (Sq17Lean\.[\w.]+)", plain, re.M))
        kernel += len(re.findall(r"decide\s*\+kernel", plain))
        flags.update(re.findall(r"\b(native_decide|bv_decide|sorry|axiom|unsafe|opaque)\b", plain))
    return {"project_modules": len(visited), "source_bytes": sum(sources.byte_sizes[n] for n in visited),
            "explicit_kernel_checks": kernel, "flagged_source_terms": dict(flags)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-dir", type=Path, help="local upstream root containing Sq17Lean/")
    parser.add_argument("--closure", action="store_true", help="also inspect the transitive source files")
    parser.add_argument("--registry", action="store_true", help="also read the live community module index")
    args = parser.parse_args()
    sources = Sources(args.source_dir)
    data = sources.read("Sq17Lean.ExactCellCoverData")
    cells = vertex_lists(data)
    require(len(cells) == 24, "unexpected number of cells")
    perms = symmetries(cells)
    audit = {
        "upstream_commit": COMMIT,
        "cover": validate_slabs(data, cells),
        "interior": check_interior(sources.read("Sq17Lean.InteriorCellCapacity"), cells),
        "wall": check_walls(sources.read("Sq17Lean.ExactWallCapacity"),
                            sources.read("Sq17Lean.WallCapacityBounds"), cells, perms),
        "occupancy": occupied_orbits(perms),
        "seven_disk_cover": seven_disk_check(),
        "geometry_source_sha256": dict(sources.digests),
    }
    if args.closure:
        audit["source_closure"] = source_closure(sources)
    if args.registry:
        registry = json.loads(fetch(REGISTRY, 7_500_000))
        require(isinstance(registry, dict) and len(registry) > 100, "unexpected index shape")
        audit["live_registry"] = {"entries": len(registry),
                                  "exact_module_listed": "Sq17Lean.PackingCellReduction" in registry,
                                  "listed_sq17lean_modules": sum(k.startswith("Sq17Lean.") for k in registry)}
    print(json.dumps(audit, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
