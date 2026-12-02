"""Produce and verify a rational packing just above the frozen side.

The layout and starting half-angle parameters are from Oscar Fitzharding,
sq17-lean v1.0.0, Sq17Lean/EndpointGeometry.lean and EndpointRootData.lean
(MIT, commit 0a7167efa8dcae7fa73855890630fb7e2de550ed). Checking the
result requires only arithmetic on the displayed rational poses.
"""

from fractions import Fraction as F
from itertools import combinations

UPPER = F("4.675530093604552")
FROZEN = F("4.67553")
GRID = 10**22
T = F("0.36204389331432338345")
BETA = F("0.33094867472273991043")


def clean(value):
    return F(round(value*GRID), GRID)


def direction(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


def poses():
    c, s = direction(T)
    d, e = direction(BETA)
    side = (6+4*T)/(1+2*T-T*T)
    h = (c+s)/2
    half = F(1,2)
    X = half+(2+c*s+3*s-s*side)/c
    Y = 3*half+(2+3*c-c*side)/s
    A = d*(X+half)-e*(side-1)+half
    B = (d+e)*(side-1)-half
    u10, v10 = 3*half+c*s+2*s, c*(side-1)-s-half
    u11, v11 = c+2*s+half, 2*c+(c*c-s*s)/2-1
    u13 = 2*c+s+half
    slack = c*(c+4-side)

    def rotate(u, v):
        return c*u-s*v, s*u+c*v

    centers = [
        (half,half),(3*half,half),(half,3*half),(half,side-half),
        (side-half,half),(side-3*half-slack/(3*s),half),(side-half,3*half),
        (side-half,side-half),(h,2+h),rotate(u10,v10),rotate(u11,v11),
        rotate(u11+1,v10-1),rotate(u13,v11-1-slack/3),rotate(u13+1,v10-2),
        (X,side-half),(d*A+e*B,-e*A+d*B),(side-half,Y)]
    directions = [(F(1),F(0))]*8+[(c,s)]*6+[(F(1),F(0)),(d,-e),(F(1),F(0))]
    return [(clean(x*UPPER/side),clean(y*UPPER/side),a,b)
            for (x,y),(a,b) in zip(centers,directions, strict=True)]


def radius(a,b,n,m):
    return (abs(a*n+b*m)+abs(a*m-b*n))/2


def margin(i,j):
    x,y,a,b = i
    u,v,c,d = j
    return max(abs((x-u)*n+(y-v)*m)-radius(a,b,n,m)-radius(c,d,n,m)
               for n,m in [(a,b),(-b,a),(c,d),(-d,c)])


def verify(config):
    if len(config) != 17 or any(a*a+b*b != 1 for x,y,a,b in config):
        raise ValueError("invalid unit-square direction or number of squares")
    walls = [v-(abs(a)+abs(b))/2 for x,y,a,b in config
             for v in (x,UPPER-x,y,UPPER-y)]
    gaps = [margin(first,second) for first,second in combinations(config,2)]
    if min(*walls,*gaps) <= 0:
        raise ValueError("some containment or strict separation failed")
    return min(walls), min(gaps)


if __name__ == "__main__":
    config = poses()
    wall, gap = verify(config)
    print("container side =", UPPER, "= 4.675530093604552")
    print("excess above frozen =", UPPER-FROZEN)
    print("unit directions = 17, strict wall inequalities = 68, strictly separated pairs = 136")
    print("wall slack > 1e-18:", wall > F(1,10**18))
    print("pair slack > 1e-18:", gap > F(1,10**18))
    print("coordinate denominator divides", GRID)
