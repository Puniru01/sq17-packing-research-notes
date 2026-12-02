"""A rational near-endpoint regression case with six distinct blue rotations."""

from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import sys

PREVIOUS = Path(__file__).resolve().parent.parent / "square-packing-467553-round05"
sys.path.insert(0, str(PREVIOUS))
from near_endpoint import FROZEN, T, UPPER, direction, margin, poses
from relaxed_centers import PREVIOUS as POLYGON_DIR, integer_edges, vertex_lists


SIDE = F("4.67553010")
BLUE = tuple(range(8,14))
OFFSETS = (30,18,6,-6,-30,-18)


def need(test, message):
    if not test:
        raise ValueError(message)


def direction_distance(d1,d2):
    a,b = d1
    c,d = d2
    return min(max(abs(a-n),abs(b-m)) for n,m in ((c,d),(-d,c),(-c,-d),(d,-c)))


def main():
    base = poses()
    squares = [(x*SIDE/UPPER,y*SIDE/UPPER,a,b) for x,y,a,b in base]
    for i,offset in zip(BLUE,OFFSETS,strict=True):
        squares[i] = (*squares[i][:2],*direction(T+F(offset,10**10)))
    need(all(a*a+b*b == 1 for _,_,a,b in squares), "non-unit direction")
    wall = min(h-(abs(a)+abs(b))/2 for x,y,a,b in squares for h in (x,SIDE-x,y,SIDE-y))
    gap = min(margin(p,q) for p,q in combinations(squares,2))
    need(wall > F(6,10**10) and gap > F(5,10**11), "insufficient strict separation")
    move = max(abs(p[k]-q[k]) for p,q in zip(base,squares) for k in (0,1))
    need(move < F(6,10**9), "center neighborhood exceeded")

    # An axis shared to componentwise tolerance eta would force every pair
    # in that subset to agree to 2*eta after suitable quarter turns.
    min_spread = min(max(direction_distance(squares[i][2:],squares[j][2:])
                         for i,j in combinations(sub,2)) for sub in combinations(BLUE,5))
    need(min_spread > F(65,10**10), "a subset of five is too tightly aligned")
    four = (8,9,11,13)
    four_spread = max(direction_distance(squares[i][2:],squares[j][2:])
                      for i,j in combinations(four,2))
    need(four_spread > F(65,10**10), "the four anchor directions are too tightly aligned")
    three = (9,11,13)
    three_spread = max(direction_distance(squares[i][2:],squares[j][2:])
                       for i,j in combinations(three,2))
    need(three_spread > F(48,10**10), "the three anchor directions are too tightly aligned")
    source = (POLYGON_DIR / "Frozen24Cells.lean").read_text(encoding="utf-8")
    cells = vertex_lists(source.split("/- Sq17Lean.ExactCellCoverData -/",1)[1])
    polygons = [integer_edges(cell) for cell in cells]
    def labels(config):
        out = []
        for x,y,_,_ in config:
            owned = [i for i,edges in enumerate(polygons)
                     if all(a*1000*x+b*1000*y+c >= 0 for a,b,c in edges)]
            need(len(owned)==1, "non-unique cell label")
            out.append(owned[0])
        return out
    assigned = labels(squares)
    need(assigned == labels(base) and len(set(assigned))==17, "cell assignment changed")
    print("container:",SIDE,"excess above the frozen side:",SIDE-FROZEN)
    print("17 unit directions; 68 strict wall inequalities; 136 strictly separated pairs")
    print("minimum wall clearance > 6e-10; minimum separating margin > 5e-11")
    print("center coordinates move < 6e-9; all 17 original cell labels retained")
    print("every five of the six blue squares contain two directions > 6.5e-9 apart")
    print("the four anchors 8, 9, 11, 13 also have a pair > 6.5e-9 apart")
    print("the three anchors 9, 11, 13 have a pair > 4.8e-9 apart")
    print("direction distance uses the best match over all four choices of a square edge")


if __name__ == "__main__":
    main()
