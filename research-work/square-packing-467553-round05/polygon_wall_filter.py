"""Finite-domain geometric exclusions for specified sets of occupied cells.

All coordinate intervals are closed enclosures of real center coordinates.
The script never rounds a center to a representative point.
"""

from argparse import ArgumentParser
from itertools import combinations
from math import ceil, floor
from pathlib import Path
import sys

OLD = Path(__file__).resolve().parents[1] / 'square-packing-467553-rounds02-04'
sys.path.insert(0, str(OLD))
from upstream_cell_audit import symmetries, vertex_lists

UNIT = 1000
FRAME = 4676
CIRCLE = UNIT // 2


def cells():
    text = (OLD / 'Frozen24Cells.lean').read_text(encoding='utf-8')
    text = 'def vertices :' + text.split('def vertices : Fin 24', 1)[1]
    data = vertex_lists(text)
    assert len(data) == 24
    return data


def hull(vertices):
    def cross(p, q, r):
        return (q[0]-p[0])*(r[1]-p[1]) - (q[1]-p[1])*(r[0]-p[0])
    vertices = sorted(set(vertices))
    def half(points):
        acc = []
        for p in points:
            while len(acc) >= 2 and cross(acc[-2], acc[-1], p) <= 0:
                acc.pop()
            acc.append(p)
        return acc[:-1]
    return half(vertices) + half(reversed(vertices))


def domains(poly, mesh):
    points = hull([(x*UNIT, y*UNIT) for x,y in poly])
    facets = []
    for p, q in zip(points, points[1:]+points[:1]):
        a, b = q[1]-p[1], p[0]-q[0]
        c = a*p[0] + b*p[1]
        m = a.denominator * b.denominator * c.denominator
        facets.append(tuple(int(t*m) for t in (a,b,c)))
    xx = [x for x,y in points]
    yy = [y for x,y in points]
    left, right = floor(min(xx)), ceil(max(xx))
    base, top = floor(min(yy)), ceil(max(yy))
    result = []
    for l in range(left, right, mesh):
        r = min(l+mesh, right)
        for d in range(base, top, mesh):
            u = min(d+mesh, top)
            if any(a*(l if a >= 0 else r)+b*(d if b >= 0 else u)>c for a,b,c in facets):
                continue
            # For a true square of angle theta, h=|sin|+|cos| controls its
            # axis-aligned circumscribing box, of side h. Thus h <= 2*wall.
            # 1415/1000 is a rigorous upper bound for sqrt(2).
            wall = min(r,FRAME-l,u,FRAME-d)
            h_upper = min(1415,2*wall)
            inner = UNIT**2 // (2*h_upper)
            result.append((l,r,d,u,inner))
    return result


def compatible(p,q):
    x = max(p[1]-q[0],q[1]-p[0]); y = max(p[3]-q[2],q[3]-p[2])
    if x*x + y*y < UNIT**2 or max(x,y) < p[4]+q[4]:
        return False
    # Intersecting the open axis-parallel inner square of one region with
    # the open incircle of the other certifies interior overlap.
    for w in (p[4], q[4]):
        if max(x-w,0)**2 + max(y-w,0)**2 < CIRCLE**2:
            return False
    return True


def bits(num):
    while num:
        bit = num & -num
        yield bit.bit_length()-1
        num ^= bit


class Filter:
    def __init__(self, mesh):
        self.polys = cells()
        self.domains = [domains(poly,mesh) for poly in self.polys]
        self.support = {}

    def pair(self,i,j):
        key = i,j
        if key not in self.support:
            pi, pj = self.domains[i], self.domains[j]
            # Far cells need no binary constraint.
            if max(min(p[0] for p in pi)-max(q[1] for q in pj),
                   min(q[0] for q in pj)-max(p[1] for p in pi),
                   min(p[2] for p in pi)-max(q[3] for q in pj),
                   min(q[2] for q in pj)-max(p[3] for p in pi)) >= UNIT:
                self.support[i,j] = self.support[j,i] = None
            else:
                a = [0] * len(pi); b = [0] * len(pj)
                for u,p in enumerate(pi):
                    for v,q in enumerate(pj):
                        if compatible(p,q):
                            a[u] |= 1 << v; b[v] |= 1 << u
                self.support[i,j] = a; self.support[j,i] = b
        return self.support[key]

    def solve(self,labels,cap):
        labels=tuple(sorted(labels)); nodes=0
        sup = {(i,j):self.pair(i,j) for i in labels for j in labels if i!=j}
        neighbors = {i:[j for j in labels if i!=j and sup[i,j] is not None] for i in labels}

        def search(doms,queue):
            nonlocal nodes
            nodes+=1
            if nodes>cap:
                return None
            while queue:
                j = queue.pop()
                for i in neighbors[j]:
                    dom = doms[i]; dj = doms[j]
                    allowed = sup[i,j]
                    narrow = sum(1<<u for u in bits(dom) if allowed[u] & dj)
                    if not narrow:
                        return False
                    if narrow != dom:
                        doms[i] = narrow
                        if i not in queue:
                            queue.append(i)
            active = [i for i in labels if doms[i].bit_count()>1]
            if not active:
                return True
            i = min(active, key=lambda a:(doms[a].bit_count(),-sum(doms[j].bit_count()>1 for j in neighbors[a]),a))
            for u in bits(doms[i]):
                child = doms.copy(); child[i] = 1<<u
                outcome=search(child,[i])
                if outcome is not False:
                    return outcome
            return False

        doms = {i:(1<<len(self.domains[i]))-1 for i in labels}
        return search(doms,list(labels)),nodes


if __name__=='__main__':
    ap=ArgumentParser(); ap.add_argument('--mesh',type=int,default=100); ap.add_argument('--cap',type=int,default=10000)
    ap.add_argument('--geometry',action='store_true')
    ap.add_argument('--output',type=Path)
    ap.add_argument('labels',nargs='*',type=int); args=ap.parse_args()
    if args.geometry:
        import json
        geometry = json.dumps({'mesh':args.mesh,'polygons':[domains(p,args.mesh) for p in cells()]})
        if args.output:
            args.output.write_text(geometry,encoding='utf-8')
        else:
            print(geometry)
        raise SystemExit
    targets = [args.labels] if args.labels else [list(range(16)),[0,1,2,4,6,8,10,12,14], [0,2,4,5,6,8,9,10,14,16,17,18,19,20], list(range(16))+[16]]
    f=Filter(args.mesh)
    for t in targets:
        print(t, f.solve(t,args.cap),flush=True)
