"""Endpoint mode contacts and a rational interval check of the rest of the packing.

The 21 exact pair and 15 exact wall equalities are the named public theorems
in Sq17Lean/EndpointContacts.lean at 0a7167efa8dcae7fa73855890630fb7e2de550ed.
Pass --contacts <file> to compare every tuple with the pinned upstream source.
"""

import argparse
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import re

from dual_center_boxes import OLD, A, B
from dual_mode import check


class I:
    def __init__(self, lo, hi=None):
        if isinstance(lo,I):
            self.lo,self.hi = lo.lo,lo.hi
        else:
            self.lo,self.hi = F(lo),F(lo if hi is None else hi)

    def __add__(self, other):
        w=I(other)
        return I(self.lo+w.lo,self.hi+w.hi)

    __radd__=__add__

    def __neg__(self):
        return I(-self.hi,-self.lo)

    def __sub__(self, other):
        return self+-I(other)

    def __rsub__(self, other):
        return I(other)+-self

    def __mul__(self, other):
        w=I(other)
        products=[x*y for x in (self.lo,self.hi) for y in (w.lo,w.hi)]
        return I(min(products),max(products))

    __rmul__=__mul__

    def __truediv__(self, other):
        w=I(other)
        check(w.lo>0 or w.hi<0,'unbounded inverse')
        return self*I(1/w.hi,1/w.lo)


AXES=('x','y','v','u','q','z')
MODE={(i,j,AXES.index(k)) for i,j,k in OLD+A+B}
CONTACTS=MODE|{(8,10,3),(2,1,0)}
WALL={(0,0),(0,2),(1,2),(2,0),(3,0),(3,3),(4,2),(6,1),(7,1),(7,3),
      (8,0),(14,3),(16,1),(4,1),(5,2)}


def public_source(path):
    text=path.read_text(encoding='utf-8')
    pairs=re.findall(r'theorem pair_contact_\d+_\d+ : pairGap (\d+) (\d+) (\d+)=0',text)
    walls=re.findall(r'theorem wall_contact_\d+_\d+ : wallGap (\d+) (\d+)=0',text)
    check({tuple(map(int,p)) for p in pairs}==CONTACTS,'public pair list mismatch')
    check({tuple(map(int,p)) for p in walls}==WALL,'public wall list mismatch')


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--contacts',type=Path)
    args=ap.parse_args()
    if args.contacts:
        public_source(args.contacts)
    mt=F('0.362043893314323383453621978739944164218293243036741520638379')
    mb=F('0.330948674722739910429808533282915634174672003999685385633441')
    r=F(1,10**12)
    t,b=I(mt-r,mt+r),I(mb-r,mb+r)
    c,s=(1-t*t)/(1+t*t),2*t/(1+t*t)
    d,e=(1-b*b)/(1+b*b),2*b/(1+b*b)
    S=(6+4*t)/(1+2*t-t*t)
    h=(c+s)/2
    half=I(F(1,2))
    X=half+(2+c*s+3*s-s*S)/c
    Y=3*half+(2+3*c-c*S)/s
    a=d*(X+half)-e*(S-1)+half
    bb=(d+e)*(S-1)-half
    u10,v10=3*half+c*s+2*s,c*(S-1)-s-half
    u11,v11=c+2*s+half,2*c+(c*c-s*s)/2-1
    u13=2*c+s+half
    slack=c*(c+4-S)
    def rotate(u,v): return c*u-s*v,s*u+c*v
    xy=[(half,half),(3*half,half),(half,3*half),(half,S-half),
        (S-half,half),(S-3*half-slack/(3*s),half),(S-half,3*half),
        (S-half,S-half),(h,2+h),rotate(u10,v10),rotate(u11,v11),
        rotate(u11+1,v10-1),rotate(u13,v11-1-slack/3),rotate(u13+1,v10-2),
        (X,S-half),(d*a+e*bb,-e*a+d*bb),(S-half,Y)]
    k,m=c*d-s*e,c*e+s*d
    check(k.lo>0 and m.lo>0,'support sign missing')
    g=(d+e)/2
    cross=(k+m)/2
    support=[[half,h,g],[h,half,cross],[g,cross,half]]
    family=lambda i: 1 if 8<=i<=13 else 2 if i==15 else 0
    axes=[(1,0),(0,1),(c,s),(s,-c),(d,-e),(e,d)]
    touching={frozenset((i,j)) for i,j,_ in CONTACTS}
    free_wall,free_pair=[],[]
    for i,(x,y) in enumerate(xy):
        for z,wall in enumerate((x,S-x,y,S-y)):
            if (i,z) not in WALL:
                free_wall.append((wall-support[family(i)][0]).lo)
    for i,j in combinations(range(17),2):
        if frozenset((i,j)) in touching:
            continue
        dx,dy=xy[j][0]-xy[i][0],xy[j][1]-xy[i][1]
        gaps=[(sg*(nx*dx+ny*dy)-support[family(i)][z//2]-support[family(j)][z//2]).lo
              for z,(nx,ny) in enumerate(axes) for sg in (1,-1)]
        free_pair.append(max(gaps))
    check(len(MODE)==19 and len(touching)==21 and len(free_pair)==115 and len(free_wall)==53,
          'coverage count mismatch')
    check(min(free_pair)>0 and min(free_wall)>0, 'uncovered endpoint constraint')
    # The additional geometric shape restrictions in dual_geometric_mode.txt.
    vx,vy=xy[9][0]-xy[8][0],xy[9][1]-xy[8][1]
    check((vx*vx+vy*vy).hi<F(20,17)**2 and (S-xy[14][1]).hi<F(47,74)
          and (S-xy[16][0]).hi<F(47,74), 'endpoint does not meet position restrictions')
    print('19/19 mode equalities in the public 21 directed contacts; 15 exact wall equalities')
    print('remaining 115 pair margins >',int(min(free_pair)*10**6),'/10^6')
    print('remaining 53 wall margins >',int(min(free_wall)*10**6),'/10^6')
    print('all three optional center conditions hold strictly at the endpoint')


if __name__=='__main__':
    main()
