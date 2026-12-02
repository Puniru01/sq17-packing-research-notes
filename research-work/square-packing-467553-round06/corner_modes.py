"""Local separating-axis certificate with free common blue and red orientations.

Reference coordinates are the round-05 rational upper witness. Every true
center may move independently by RHO in each coordinate. All modes retain
boundary contact. Numeric bounds and exclusions here use rational arithmetic.
"""

from fractions import Fraction as F
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "square-packing-467553-round05"))
from near_endpoint import T, direction, poses, radius
from corner_bernstein import BMID, GAP, TMIN, MAX


RHO = F(1,100)
NOISE = F(13,10**10)
DIVISIONS = 2000
GAMMA = F(1,DIVISIONS)+NOISE
TOL = F(17,500)
RED = 15
NONRED = (
    (0,1,"x"), (0,2,"y"), (2,8,"y"), (8,9,"v"), (9,14,"v"),
    (2,10,"v"), (10,11,"v"), (1,12,"v"), (12,13,"v"), (13,16,"v"),
    (3,9,"u"), (9,11,"u"), (11,13,"u"), (13,6,"u"), (4,6,"y"))
# Each index in the last column identifies a *signed axis of a specific
# square*. Axis order is first local basis of i, second of i, first of j,
# second of j. The sign is +1 in the displayed pair directions.
RED_PAIRS = ((14,15,2), (15,16,0), (15,7,1), (11,15,0))


def check(test, message):
    if not test:
        raise ValueError(message)


def options(p, q):
    x,y,a,b = p
    u,v,c,d = q
    for axis,(w,z) in enumerate(((a,b),(-b,a),(c,d),(-d,c))):
        center = w*(u-x)+z*(v-y)
        support = radius(a,b,w,z)+radius(c,d,w,z)
        for sign in (-1,1):
            n,m = sign*w,sign*z
            gap = sign*center-support
            yield (axis,sign),(n,m),gap


@cache
def permitted(p,q):
    return frozenset(axis for axis,_,g in options(p,q) if g>=-TOL)


def intervals(cut):
    grid = sorted({F(i,DIVISIONS) for i in range(DIVISIONS+1)} | {cut})
    return zip(grid,grid[1:])


def main():
    base = poses()
    c,s = direction(T)
    expected = {"x":(1,0), "y":(0,1), "v":(c,s), "u":(s,-c)}
    for i,j,_ in (*NONRED,*RED_PAIRS):
        dxy = abs(base[i][0]-base[j][0])+abs(base[i][1]-base[j][1])
        check(dxy <= 2, "reference displacement exceeds the bound")
    check(F(283,200)**2>2 and 2*F(283,200)*RHO+10*GAMMA<TOL,
          "directed support perturbation not covered")
    allowed_ids = [frozenset(axis for axis,n,_ in options(base[i],base[j]) if n==expected[label])
                   for i,j,label in NONRED]
    check(all(allowed_ids), "missing selected axis in reference")
    blue = []
    n_blue=0
    all_pose = list(base)
    for left,right in intervals(TMIN):
        n_blue+=1
        t=(left+right)/2
        c,s=direction(t)
        check(right-left+NOISE<=GAMMA, "blue direction enclosure too wide")
        for i in range(8,14):
            all_pose[i]=(*base[i][:2],c,s)
        opts = []
        for i,j,_ in NONRED:
            row=permitted(all_pose[i],all_pose[j])
            if not row:
                break
            opts.append(row)
        else:
            check(all(row<=wanted for row,wanted in zip(opts,allowed_ids)),
                  f"competing blue or white axis on {(left,right)}")
            check(right<=MAX,"higher blue branch survived")
            blue.append((left,right,all_pose[11]))

    stats = {"no_white_axis":0,"low_b":0,"high_b":0}
    red=[]
    for left,right in intervals(BMID):
        d,e = direction((left+right)/2)
        # Exact unit-circle chord length is at most twice the parameter change.
        check(right-left <= GAMMA, "red direction enclosure too wide")
        all_pose[RED] = (*base[RED][:2],d,-e)
        choices=[permitted(all_pose[i],all_pose[j]) for i,j,_ in RED_PAIRS[:3]]
        if any(not row for row in choices):
            stats["no_white_axis"] += 1
            continue
        if right <= BMID:
            required = (1,2)  # 15->16, 15->7; 11->15 is checked below.
            stats["low_b"] += 1
        else:
            check(left >= BMID, "uncertified interval straddles the algebraic split")
            required = (0,1)    # 14->15 and 15->16
            stats["high_b"] += 1
        for j in required:
            check(choices[j] == {(RED_PAIRS[j][2],1)},
                  f"unresolved red mode in interval {(left,right)} for {RED_PAIRS[j]}")
        red.append((left,right,all_pose[RED]))

    mixed=0
    mixed_empty=0
    for lower_t,upper_t,blue11 in blue:
        if upper_t<=TMIN:
            continue   # The earlier oblique chain already contradicts this range.
        check(lower_t>=TMIN, "blue split not aligned")
        for lower_b,upper_b,red15 in red:
            if lower_b>=BMID:
                continue   # High-beta residual does not use 11->15.
            check(upper_b<=BMID,"red split not aligned")
            axes=permitted(blue11,red15)
            check(axes <= {(0,1)},
                  f"other 11->15 axis on {(lower_t,upper_t,lower_b,upper_b)}")
            mixed+=1
            mixed_empty+=not axes

    pair_loss = (4+4*RHO)*NOISE
    allowance = 11*NOISE+15*pair_loss
    check(allowance < GAP and pair_loss < F(14,10**9),
          "mode gaps do not absorb perturbations")
    print("free common blue angle:",n_blue,"closed intervals;",len(blue),"survived;",
          "hull:",blue[0][0],blue[-1][1],"; every surviving interval forces the 15 nonred modes")
    print("free red angle:",sum(stats.values()),"closed intervals;",stats,
          "preliminary hull:",red[0][0],red[-1][1])
    print("mixed angle boxes for 11->15:",mixed,"empty:",mixed_empty,"wrong axes: 0")
    print("center coordinate radius:",RHO,"independent nonred direction noise:",NOISE)
    print("geometric residual allowance:",allowance,"strictly below",GAP)


if __name__=="__main__":
    main()
